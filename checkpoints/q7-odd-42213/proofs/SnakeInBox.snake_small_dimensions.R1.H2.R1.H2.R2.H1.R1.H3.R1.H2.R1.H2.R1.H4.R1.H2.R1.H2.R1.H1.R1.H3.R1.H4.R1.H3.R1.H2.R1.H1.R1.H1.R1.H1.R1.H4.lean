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
private def s2671198 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 8486466157489704943750) (lf 679987)) (node (node (lf 7379454313395251101828) (lf 13422362691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234829) (lf 5704933395) (lf 3383707)) (node (node (lf 117110136283269) (lf 1966187) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579116744491030) (lf 1826911) (lf 3375445)) (node (lf 10404369013426501148690) (lf 4228309023) (lf 128108608430249) (lf 16107307024))) (node (node (node (lf 4630618117) (lf 1966115) (lf 4630618117) (lf 4630618117)) (lf 56628540137479) (lf 1695949) (lf 2023543)) (node (node (lf 113810124955783) (lf 2031811) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 12544308436063486623764) (lf 3490077)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 15101321377) (lf 3391845)) (node (lf 86441664369572614550798358) (lf 680003) (lf 1007723) (lf 125354526933016))) (node (node (node (lf 10134560903) (lf 11275165736) (lf 10134560903) (lf 10134560903)) (lf 10920940888539839889416) (lf 1695823) (lf 136905708339384)) (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (lf 132503030800529) (lf 1108007568553951430) (lf 3277107)) (node (lf 118209782145171) (lf 94905178124558541550665754) (lf 1044961022799544484) (lf 3285391)) (node (lf 2214846481) (lf 125908377215173) (lf 9298226494919463764140) (lf 116558702215196))) (node (node (node (lf 22541666230281) (lf 16107601972) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 132505178595529) (lf 7449862207)) (node (node (lf 46732801155093) (lf 1835115) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 14698569883) (lf 3408193)) (node (lf 88520954929289) (lf 103916399665309) (lf 9076843046387410583718) (lf 85771570872336)) (node (lf 417827) (lf 56630687948871) (lf 1085498367919587504) (lf 109961766567966)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 57729259970569) (lf 2023635)) (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (lf 12684992677) (lf 14430150867) (lf 3391763)) (node (node (lf 1237015) (lf 2064491) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 52232641437727) (lf 3490133)) (node (lf 981871590655615122) (lf 105015844192414) (lf 136904835899593) (lf 86871619387416))) (node (node (node (lf 9463472261) (lf 2064419) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 1794243) (lf 7986798679)) (node (node (lf 114908697059465) (lf 117661166649416) (lf 114908697059465) (lf 114908697059465)) (lf 16040583343) (lf 14295802005) (lf 3178789)) (node (lf 84022336846697872777953286) (lf 101717107875993) (lf 6913040483) (lf 3359079)) (node (lf 87421577519247) (lf 1728707) (lf 2056427) (lf 16107372568))) (node (node (node (lf 11208351879) (lf 16912810024) (lf 11208351879) (lf 11208351879)) (lf 101716168335525) (lf 14027448519) (lf 8255135803)) (node (node (lf 14161240211) (lf 16644735060) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 1108007568553853078) (lf 3473717)) (node (lf 118209782145159) (lf 12819325083) (lf 57731273252903) (lf 3539315)) (node (lf 88521357631641) (lf 125907840311429) (lf 13503516619794991923246) (lf 126454307012636))) (node (node (node (lf 79790579942186610048679940) (lf 13087719478) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532077) (lf 123709085556937) (lf 3195139)) (node (node (lf 46732801122309) (lf 2064608) (lf 46732801122309) (lf 46732801122309)) (lf 11363716796102272647188) (lf 16980336853) (lf 3522881)) (node (lf 101715094446217) (lf 139100905971885) (lf 57731273498697) (lf 92368640737296)) (node (lf 1466531) (lf 118211393167559) (lf 1085497268139327664) (lf 125354929586206)))) (node (node (node (node (lf 1335443) (lf 1835043) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 99135754527527676485861384) (lf 2056371)) (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 14430134419) (lf 3408153)) (node (node (lf 17044108140551) (lf 2064632) (lf 17044108140551) (lf 17044108140551)) (lf 100617327796375) (lf 123710025162959) (lf 3473751)) (node (lf 10478020867438799962132) (lf 4228358177) (lf 136905372803241) (lf 98966247473176))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 7315497029) (lf 16712130775)) (node (node (lf 7674638256168252850316) (lf 13422649416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703017) (lf 52232641372183) (lf 3408169)) (node (lf 87421443301511) (lf 136901614280873) (lf 1876069) (lf 3506535)) (node (lf 8191210140627843104918) (lf 55530505183301) (lf 132507057823949) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (lf 101716168319113) (lf 13893165199) (lf 1135045110511911098)) (node (node (lf 46730922074131) (lf 126458199326806) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 48934106505241) (lf 3408183)) (node (lf 7896026205551422750854) (lf 9224227824150620029082) (lf 108203214755541699262988326) (lf 3219847)) (node (lf 123705863954585) (lf 8412670170696942895236) (lf 131407143362735) (lf 16644276252))) (node (node (node (lf 110511187370119) (lf 15033876534) (lf 110511187370119) (lf 110511187370119)) (lf 1925307) (lf 132505178579089) (lf 3293443)) (node (node (lf 86321931657349) (lf 16107995236) (lf 86321931657349) (lf 86321931657349)) (lf 101716973625493) (lf 15101239453) (lf 3227975)) (node (lf 828750302635278484) (lf 516155) (lf 132506789404901) (lf 13087408144)) (node (lf 55528357437477) (lf 118210990497927) (lf 958515) (lf 16644292638)))) (node (node (node (node (lf 872488965) (lf 15435874339) (lf 872488965) (lf 872488965)) (lf 30239321546759) (lf 1044945627757707400) (lf 1126035161941164210)) (node (node (lf 113809185431687) (lf 1925187) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 48933972254741) (lf 3244315)) (node (lf 47830433718279) (lf 9076653869361651925158) (lf 122609976598687) (lf 3318163)) (node (lf 103914386137229) (lf 1441185969645944864) (lf 1925227) (lf 109961363914776))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 8486322024707295297670) (lf 1712333) (lf 16577650871)) (node (node (lf 1812127763) (lf 16913072200) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 103367511405016791359471638) (lf 3162411)) (node (lf 118207768879239) (lf 1116994424628641944) (lf 107598678076773038304034852) (lf 3309933)) (node (lf 1318945) (lf 55531042086981) (lf 139104127590605) (lf 100066027552796))) (node (node (node (lf 40134925950983) (lf 125356405981236) (lf 40134925950983) (lf 40134925950983)) (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 139105000063164)) (node (node (lf 29139004497941) (lf 16644751446) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 1827035) (lf 3359035)) (node (lf 10330573011789929414664) (lf 4094074925) (lf 131407143297191) (lf 3441023)) (node (lf 123705863905425) (lf 56630151028807) (lf 132507192107217) (lf 98966650126366))) (node (node (node (lf 92919001325701) (lf 15772074038) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 132506252353681) (lf 3482023)) (node (node (lf 117108257235077) (lf 15772467302) (lf 117108257235077) (lf 117108257235077)) (lf 828761849185206420) (lf 16980287693) (lf 3162443)) (node (lf 1269787) (lf 516143) (lf 132506789404873) (lf 15033565200)) (node (lf 55528894341157) (lf 127007486173319) (lf 1007699) (lf 12080021539))))) (node (node (node (node (node (lf 1106053) (lf 1597603) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 1646665) (lf 111830139851395718072385586)) (node (node (lf 7379454317793297612932) (lf 13423370312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686309) (lf 6107619411) (lf 3178761)) (node (node (lf 6641530511650192507012) (lf 1966315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437512784544503578662) (lf 6376087639) (lf 3391829)) (node (lf 87421711769747) (lf 105015911309471) (lf 136905372803301) (lf 16644177936))) (node (node (node (lf 2483200005) (lf 1966243) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 1679555) (lf 974951)) (node (node (lf 783713206245908614) (lf 2064451) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819226791) (lf 102762974708232082422267924) (lf 3522845)) (node (lf 47830836371463) (lf 101717107974313) (lf 15101206689) (lf 3457381)) (node (lf 86441664369572614550765582) (lf 811075) (lf 1941739) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 15771959336) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929608) (lf 6375989319) (lf 16712007864)) (node (node (lf 12013723795) (lf 14227955796) (lf 12013723795) (lf 12013723795)) (lf 797232803100295312) (lf 999917328870719638) (lf 3375413)) (node (lf 100615985488007) (lf 12819341499) (lf 1062975421309026468) (lf 3482023)) (node (lf 2214830105) (lf 117111478853765) (lf 1957999) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 16644472884) (lf 40133852274697) (lf 40133852274697)) (lf 876603) (lf 132506252353743) (lf 14093861976347205419070)) (node (node (lf 29139004465157) (lf 1925344) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 15101288661) (lf 3440961)) (node (lf 101715631349911) (lf 139100906021045) (lf 9076870068535266164902) (lf 86871082516496)) (node (lf 811043) (lf 56630687883271) (lf 8892402629997261095088) (lf 116558836432926)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 99135754527527676485877828) (lf 2023603)) (node (node (lf 42333143965709) (lf 14362894422) (lf 42333143965709) (lf 42333143965709)) (lf 11611185293) (lf 14698586323) (lf 3490067)) (node (node (lf 17044108140563) (lf 2064619) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730988573316399126) (lf 6376054815) (lf 3539285)) (node (lf 981886983818403986) (lf 105015844126878) (lf 136904835899561) (lf 10200834072))) (node (node (node (lf 10000343173) (lf 2064547) (lf 10000343173) (lf 10000343173)) (lf 100616656707719) (lf 1053962173398220994) (lf 7986798647)) (node (node (lf 97317584773257) (lf 15034024008) (lf 97317584773257) (lf 97317584773257)) (lf 1450033) (lf 117112082825364) (lf 3309861)) (node (lf 87421443301523) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 105014031999119) (lf 1859779) (lf 1941613) (lf 16644243480))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (lf 101716705222823) (lf 16040730831) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 16913170516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 9076798001593970114710) (lf 3506485)) (node (lf 6715326495144419672198) (lf 16845889723) (lf 61029808365607) (lf 3252619)) (node (lf 88521357631633) (lf 125908377182341) (lf 132507192058063) (lf 10469859356))) (node (node (node (lf 84122371432583) (lf 109963377180726) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 132505178579145) (lf 3227907)) (node (node (lf 99516071190675) (lf 126459138850916) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025196665124454420) (lf 16980336797) (lf 3547567)) (node (lf 101715631349897) (lf 139100905971869) (lf 57731273498665) (lf 98965710602256)) (node (lf 1859747) (lf 127007486189767) (lf 974965) (lf 126454441230366)))) (node (node (node (node (lf 1597587) (lf 1835171) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 114912455614661) (lf 1859795)) (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 14698569875) (lf 3473689)) (node (lf 30238650343447) (lf 135802505322663) (lf 123710025162911) (lf 3490135)) (node (lf 10478020867438799912972) (lf 516157) (lf 132506789159081) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 5167947789) (lf 16712130743)) (node (node (lf 7674638256168252850312) (lf 15772221512) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702993) (lf 103367511432038939215151174) (lf 3424553)) (node (lf 100615985504407) (lf 136901614280857) (lf 107598678076773038304280644) (lf 3539303)) (node (lf 8191210140627843104910) (lf 55531042054213) (lf 132507057823917) (lf 10940022812))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 128104447385737) (lf 16040845519) (lf 139105067180221)) (node (node (lf 46731190509587) (lf 14362173526) (lf 46731190509587) (lf 46731190509587)) (lf 92484965266054652776169490) (lf 48933972287513) (lf 3473719)) (node (lf 1253401) (lf 1548349) (lf 108203214782563847118569510) (lf 3416479)) (node (lf 123705863954577) (lf 8412670172895966150788) (lf 1080995317913600174) (lf 16912711708))) (node (node (node (lf 110512261111943) (lf 125356540198966) (lf 110512261111943) (lf 110512261111943)) (lf 1053944579064430754) (lf 132506252353737) (lf 3326211)) (node (node (lf 99516339658901) (lf 16644866148) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 16980385997) (lf 3408201)) (node (lf 828746454143238280) (lf 4228309039) (lf 136904835916005) (lf 109960827043856)) (node (lf 29139809902597) (lf 127007083520135) (lf 974931) (lf 16912728094)))) (node (node (node (node (lf 1409359877) (lf 15436374118) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 1044949476249747592) (lf 7852564565)) (node (node (lf 96217938927759) (lf 1966147) (lf 96217938927759) (lf 96217938927759)) (lf 7449600047) (lf 64327403610133) (lf 3375389)) (node (lf 47832447000599) (lf 9076653869361651925142) (lf 1008928926708908190) (lf 3514795)) (node (lf 6936696433977169445004) (lf 1597507) (lf 893035) (lf 116558433779736))) (node (node (node (lf 2617434119) (lf 15033761832) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 1679557) (lf 16712122600)) (node (node (lf 82814444134824463330082835) (lf 117661971955796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390276241) (lf 103367511432038939215052822) (lf 3244331)) (node (lf 118209782161559) (lf 1116994424494424216) (lf 128108474179749) (lf 3342701)) (node (lf 18144022470673) (lf 55531042021381) (lf 139104127590573) (lf 10469531676))) (node (node (node (lf 13745036271621) (lf 126455917625396) (lf 13745036271621) (lf 13745036271621)) (lf 8560081976655523119240) (lf 1712209) (lf 1007727)) (node (node (lf 46731190542357) (lf 16913186902) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 1794259) (lf 3391803)) (node (lf 10330573015638421454856) (lf 4094074909) (lf 9076870068535266394310) (lf 3506559)) (node (lf 725166411895472272) (lf 56630687899719) (lf 132507057856689) (lf 100066161770526))) (node (node (node (lf 110511187370117) (lf 16107618358) (lf 110511187370117) (lf 110511187370117)) (lf 3020201997) (lf 1728595) (lf 3514795)) (node (node (lf 117110136316053) (lf 16108011622) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 16980287645) (lf 3244363)) (node (lf 17044376608787) (lf 516127) (lf 132506789404841) (lf 125353990062096)) (node (lf 55528894275589) (lf 127008023044231) (lf 1007667) (lf 12080930868))))) (node (node (node (node (node (lf 1204357) (lf 13422362659) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 40136939708425) (lf 2056439)) (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 12685025453) (lf 5839151123) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 2031723) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437512784544503578646) (lf 52232909938719) (lf 3424597)) (node (lf 102815008792731) (lf 105015642808479) (lf 132506789388489) (lf 16912613392))) (node (node (node (lf 4630683653) (lf 2031651) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 1695939) (lf 974935)) (node (node (lf 927837190414786694) (lf 2064579) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 12544308434414017740820) (lf 3359007)) (node (lf 47832447049751) (lf 101717107974297) (lf 123709957996704) (lf 3506533)) (node (lf 88521357582479) (lf 1614019) (lf 1958123) (lf 10201423896))) (node (node (node (lf 13355786375) (lf 16107503656) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331913224) (lf 7449731143) (lf 1007707)) (node (node (lf 14161207443) (lf 15772319828) (lf 14161207443) (lf 14161207443)) (lf 1080961229026328744) (lf 1108007568553951382) (lf 3391797)) (node (lf 118208171532423) (lf 12685107355) (lf 1062977070777794724) (lf 3359091)) (node (lf 2214830097) (lf 125907571875973) (lf 7449927759) (lf 15033663516))) (node (node (node (lf 40134926016521) (lf 16912908340) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 123709085573265) (lf 3162371)) (node (node (lf 46731190509573) (lf 1966304) (lf 46731190509573) (lf 46731190509573)) (lf 11363716799950764785700) (lf 16980386011) (lf 3473729)) (node (lf 101715094462601) (lf 139100906021021) (lf 9076870067985174806694) (lf 9663963152)) (node (lf 1351843) (lf 98530627489893313900199942) (lf 1085498367919390896) (lf 117658348077086)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 99135754527523827993837576) (lf 2056419)) (node (node (lf 9887797121270329483268) (lf 1835075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 14295916691) (lf 3211543)) (node (node (lf 30238247673875) (lf 2031856) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091751) (lf 123710025195735) (lf 3359063)) (node (lf 1286173) (lf 105015575691422) (lf 128108474212521) (lf 10939990040))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 1679437) (lf 7986667575)) (node (node (lf 6493974569610265067656) (lf 125357748158536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719401) (lf 1761367) (lf 3309863)) (node (lf 100615582834835) (lf 136901614297241) (lf 15504023779) (lf 3424615)) (node (lf 7010483411371519295630) (lf 1613893) (lf 1639370194860736556) (lf 16912678936))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (lf 128104984289447) (lf 14966972615) (lf 16980598971)) (node (node (lf 1220629) (lf 15034138710) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 48934106603593) (lf 3522869)) (node (lf 7896026205551489900690) (lf 12550824091) (lf 108203214782563847118798918) (lf 3449251)) (node (lf 123705863954589) (lf 7822338331541218279556) (lf 132507192058031) (lf 15771861020))) (node (node (node (lf 92918464454791) (lf 116560447045686) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 132506252353741) (lf 3252619)) (node (node (lf 99516339626131) (lf 15301697636) (lf 99516339626131) (lf 99516339626131)) (lf 11363716799950764670996) (lf 15101239501) (lf 3178821)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 57731273269289) (lf 100065222246416)) (node (lf 1351717) (lf 113812943986823) (lf 958563) (lf 15771877406)))) (node (node (node (node (lf 873787397950718084) (lf 15301640227) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 1044949476249747652) (lf 1859763)) (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 4228259887) (lf 8043744303020015894674) (lf 3490073)) (node (lf 47830836387863) (lf 135801968320663) (lf 123710025097375) (lf 3539287)) (node (lf 86322065875085) (lf 516145) (lf 136904835670185) (lf 10201096216))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 8486322024707362447522) (lf 7315496973) (lf 16577781975)) (node (node (lf 7674638256168252833928) (lf 16107765832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 103366625961301253300994070) (lf 3457321)) (node (lf 118208171548823) (lf 136901614182553) (lf 107598678076773038304280612) (lf 3178861)) (node (lf 8191210140627843072142) (lf 46734143692805) (lf 139104396091597) (lf 92369446043676))) (node (node (node (lf 22541666164743) (lf 117659824472116) (lf 22541666164743) (lf 22541666164743)) (lf 101716705222793) (lf 14966972559) (lf 16980598973)) (node (node (lf 46732801122323) (lf 15772336214) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 6376087635) (lf 3506487)) (node (lf 10330320810210796666888) (lf 4094124085) (lf 128108608643271) (lf 3359103)) (node (lf 123705863938201) (lf 1630279) (lf 1076488969238724782) (lf 10940039198))) (node (node (node (lf 84122371432581) (lf 126456051843126) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 123709085524113) (lf 3350935)) (node (node (lf 117108525703317) (lf 16913301604) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163571364) (lf 15101173917) (lf 3457353)) (node (lf 828750302635278472) (lf 4228309023) (lf 128108608659625) (lf 116557896908816)) (node (lf 55528894308389) (lf 127008023109831) (lf 974899) (lf 11274616867)))) (node (node (node (node (lf 2483101701) (lf 1925155) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 1044949476249731208) (lf 7852564533)) (node (node (lf 113810124972175) (lf 1966275) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 12544308436063486623812) (lf 3391773)) (node (lf 30238650327059) (lf 9076626847213796245654) (lf 1004422578034032798) (lf 3342691)) (node (lf 1302559) (lf 565315) (lf 909419) (lf 117657945423896))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 15906480325) (lf 136905708339384)) (node (node (lf 10134659219) (lf 15034122324) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 103367511432038389123694614) (lf 3309867)) (node (lf 100615985488019) (lf 4228358203) (lf 1062977070778040516) (lf 3211631)) (node (lf 2214846493) (lf 97926090784102505085681668) (lf 8855504637150434525356) (lf 13087506460))) (node (node (node (lf 40133852209157) (lf 12080472116) (lf 40133852209157) (lf 40133852209157)) (lf 8560118005452542083208) (lf 44535388905489) (lf 909407)) (node (node (lf 29138736029701) (lf 15302656100) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 2056411) (lf 3350935)) (node (lf 10330573015638421438472) (lf 4094009373) (lf 9076870068535266394278) (lf 3539327)) (node (lf 303139) (lf 47833655336967) (lf 132506789224625) (lf 10603749406))) (node (node (node (lf 110511187435657) (lf 16644489270) (lf 110511187435657) (lf 110511187435657)) (lf 7315234853) (lf 5839167571) (lf 3522821)) (node (node (lf 99516339626117) (lf 16644882534) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163456660) (lf 16980222109) (lf 3293515)) (node (lf 32437673631771) (lf 4228341815) (lf 136904835915977) (lf 126453501706256)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 811091) (lf 12214255651))))) (node (node (node (node (node (lf 1335429) (lf 13423108168) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 57729259986953) (lf 2023651)) (node (node (lf 15944059559941) (lf 14228676692) (lf 15944059559941) (lf 15944059559941)) (lf 15906250925) (lf 6107586579) (lf 3326221)) (node (node (lf 7822230220957683957892) (lf 2031851) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437512780695877238806) (lf 6376054863) (lf 3473749)) (node (lf 120407194837147) (lf 105015844192430) (lf 132506789388457) (lf 85772107743256))) (node (node (node (lf 78582687194285503361908741) (lf 2031779) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 96218610196615) (lf 1794255) (lf 974903)) (node (node (lf 26939175837705) (lf 116561655005256) (lf 26939175837705) (lf 26939175837705)) (lf 16040452263) (lf 12544308436063486509076) (lf 3490079)) (node (lf 47832446984199) (lf 136901614297269) (lf 1859683) (lf 3539301)) (node (lf 105014166282391) (lf 1630403) (lf 1925347) (lf 15771828248))) (node (node (node (lf 10134610055) (lf 16644374568) (lf 10134610055) (lf 10134610055)) (lf 97318121824421) (lf 7449862223) (lf 1007675)) (node (node (lf 12013756563) (lf 16107864148) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 1108003719927611542) (lf 3424565)) (node (lf 118209782210711) (lf 16845873339) (lf 1892455) (lf 3391859)) (node (lf 2214797329) (lf 125908377247941) (lf 7449927727) (lf 125354795368476))) (node (node (node (lf 40134926082057) (lf 12214362166) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 132505178595473) (lf 3187075)) (node (node (lf 46732801187861) (lf 2031840) (lf 46732801187861) (lf 46732801187861)) (lf 11363716799950764785684) (lf 15101288605) (lf 3506497)) (node (lf 101715631349909) (lf 103915996946589) (lf 1908841) (lf 10939924496)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 1085498367650955440) (lf 15033679902)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 99135754527527676485877768) (lf 2056403)) (node (node (lf 86321394720901) (lf 1835203) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 14698602707) (lf 3375385)) (node (node (lf 47830433718291) (lf 2064624) (lf 47830433718291) (lf 47830433718291)) (lf 101717107859607) (lf 123710025195679) (lf 3408215)) (node (lf 33537051025429) (lf 4228358193) (lf 136905372803273) (lf 92369177608216))) (node (node (node (lf 13221568645) (lf 100066832859176) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 7315529805) (lf 16712130791)) (node (node (lf 7674566190327676371080) (lf 126457259802696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719377) (lf 48934106488855) (lf 3375401)) (node (lf 118207768879251) (lf 101716973658265) (lf 8634112179769926238370) (lf 3457383)) (node (lf 8191075032088930599054) (lf 46734412161093) (lf 139104396091621) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 101716705222821) (lf 16040714439) (lf 16846119099)) (node (node (lf 15944596496403) (lf 125358687682646) (lf 15944596496403) (lf 15944596496403)) (lf 3959873587) (lf 48934106603545) (lf 3359031)) (node (lf 7896026205551489900678) (lf 16845856923) (lf 108203214782563847118798886) (lf 3187075)) (node (lf 88521357598865) (lf 8412634141899923931268) (lf 132507191861423) (lf 16107405340))) (node (node (node (lf 92919001325703) (lf 117659958689846) (lf 92919001325703) (lf 92919001325703)) (lf 1925295) (lf 123709085556881) (lf 3260675)) (node (node (lf 117110136283283) (lf 15772450916) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447589) (lf 16980386005) (lf 3211591)) (node (lf 720660063086346376) (lf 851282596235411612) (lf 57731139051561) (lf 9664225296)) (node (lf 29140078370853) (lf 127008023060679) (lf 958547) (lf 16107421726)))) (node (node (node (node (lf 1089541) (lf 15302156388) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 936859236700815496) (lf 1728691)) (node (node (lf 87420906365063) (lf 15436636262) (lf 87420906365063) (lf 87420906365063)) (lf 7449485359) (lf 1744981) (lf 3522841)) (node (lf 30238247673863) (lf 7010591510958326464662) (lf 122610245099679) (lf 3359067)) (node (lf 10537361549) (lf 499761) (lf 8855486620552901755048) (lf 13087473688))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 14027432133) (lf 16577781943)) (node (node (lf 1543675923) (lf 16644636744) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 103367511432038939215151126) (lf 3522857)) (node (lf 100615582834823) (lf 833265998702641304) (lf 107598678058756990325784612) (lf 3195245)) (node (lf 8191210140077751713934) (lf 55530236715013) (lf 139104396091565) (lf 98966515908636))) (node (node (node (lf 40133852209159) (lf 15033860148) (lf 40133852209159) (lf 40133852209159)) (lf 6789194545579406164104) (lf 16040714383) (lf 16980484285)) (node (node (lf 15944596496389) (lf 16107880534) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 12765696389844703002650) (lf 3522871)) (node (lf 10330573015638421454868) (lf 4094124061) (lf 128108608413863) (lf 3383707)) (node (lf 123705863938193) (lf 47834058006599) (lf 132507192107241) (lf 92369580261406))) (node (node (node (lf 110510650499205) (lf 12214689846) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 132505178546321) (lf 3416479)) (node (node (lf 99516071190661) (lf 15435915366) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163571348) (lf 16980385949) (lf 3490121)) (node (lf 828750302635262088) (lf 516151) (lf 136905372803303) (lf 117657408552976)) (node (lf 55528088969221) (lf 118211393151111) (lf 1007715) (lf 11275624488)))) (node (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 12175328519692063703106) (lf 7852433461)) (node (node (lf 113811198713999) (lf 2031683) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 12544182333624451366932) (lf 3440925)) (node (lf 47830836371475) (lf 9076653869361651826838) (lf 15101321425) (lf 3375461)) (node (lf 86440483642843358226989070) (lf 581699) (lf 876643) (lf 15033630744))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929636) (lf 1941709) (lf 16712122552)) (node (node (lf 10403094675) (lf 125358553464916) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 118211661586583) (lf 3326251)) (node (lf 118208171532435) (lf 8254906427) (lf 1062977070778040484) (lf 3244399)) (node (lf 2214846489) (lf 125907840344261) (lf 9298240007368015970476) (lf 109961632350236))) (node (node (node (lf 40134925950981) (lf 15772057652) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 123709085573321) (lf 8255168575)) (node (node (lf 46730922074117) (lf 15436873830) (lf 46730922074117) (lf 46730922074117)) (lf 6863008549520194945170) (lf 1794203) (lf 3375425)) (node (lf 88520954929301) (lf 33538661785629) (lf 8781695141208057757862) (lf 83572547584016)) (node (lf 319523) (lf 56629748359175) (lf 1085498367919587536) (lf 13087522846))) (node (node (node (lf 110512261243017) (lf 16912924726) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 6107603027) (lf 3547567)) (node (node (lf 117110136348821) (lf 16913317990) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 1135026967093543068) (lf 3342667)) (node (lf 50029859676187) (lf 4228309039) (lf 136904835915945) (lf 15771762704)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 811059) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc5e18b860b063d 0x3f4104836705f9 0xc7e16a831a8413 0x1c82489c47d096d) (w 0x17cc25a47218ea6 0x1a0438684b58976 0xb9a25dc15b0d1e 0xb2430f891581c2)) (q (w 0x24663ab870c922f 0x1b542a885ff060d 0x1c4c33c867b0e5e 0x15b410d84b50e22) (w 0x1b3a33cc62d07b6 0x2476347891b8eae 0x3841648157060a 0xdfc10a8302923f))) (q (q (w 0x1aa435d81ff04ca 0x199433586670cda 0x1572354c6270002 0x55a490c60b0c2a) (w 0x1a3a491c11b099e 0x56c25b89259232 0x12da493c06309a2 0xc12494c5f50c02)) (q (w 0x1282495c1250592 0x1d52496c47d099a 0x49425c47558eae 0x11f431684cd125f) (w 0x130c30484c89263 0x132628883e90987 0x24ce0e180db02a9 0xb9a49ac3c30955)))) (q (q (q (w 0x17bc49bc35b01b2 0x16bc42c49398c02 0x22fa49dc86110ca 0x24f646388cb0b5e) (w 0x5d249fc3310c81 0x1d4c34e494183a2 0x250e19986428d3b 0xcd44a2c5950c85)) (q (w 0x218c428882d128f 0x1c343ab87009293 0x11f4259849f1297 0x253e3a986e0929b) (w 0x12cc4a8c94b0945 0x1a043a2860292a7 0xcbc19988468e8b 0x255e2be863a92ab))) (q (q (w 0x1d3436349598c5e 0x1cbc3a187108d8f 0x257648d86c292b7 0x21f44afc94510d5) (w 0x1d4c3814961905e 0x1e842c487aa92c7 0x16bc29e49658f32 0xe644a786c492cf)) (q (w 0x1c124b4c2e3129f 0x64c252869f0e9a 0x1c1628984c48d3f 0x2554416833510c5) (w 0x25b61f884c292d7 0x1b7a4b7c3311289 0x1a3409449718eae 0x1a3648d86de8253))))) (q (q (q (q (w 0x17c437186c705d9 0x190a363c9690732 0xcd43da49698b1e 0x3ec3e049738fa2) (w 0x182c17b49758f6e 0x25e60e481ae92ef 0xba2367c6cf0605 0x17c4171497b8592)) (q (w 0x18cc32042e385da 0x19ec35042ed8b2a 0x1af438c86fc8cf7 0x18fa350c265083e) (w 0x22dc454897d8c62 0x2606319863e92ff 0x19024c1c2d905ed 0x17bc25349858b2a))) (q (q (w 0x19d435f449f893e 0x8ac18b44a784ca 0x1afe0e4816e8bdf 0x25d407980f510a5) (w 0x25d6141827281eb 0x524c3c7530d89 0x21f2450c8271142 0x1b2a4c4c329066a)) (q (w 0xba44c5c7090e36 0xb244c7c4a3131b 0x1d0c38349918c3e 0x14dc25189938e46) (w 0x265e16e8014932b 0xc5a4ccc36b05ed 0x1c6c384499b844a 0x7540e487e68e13)))) (q (q (q (w 0x7940f3825c8393 0x267e286896c933b 0x1ca24d0c5130985 0x269638f89a38eae) (w 0xc724d3c5af0bbd 0x15424d4c6090c2e 0x180425149ab934a 0x1af635e8264935b)) (q (w 0x26be41d833511cd 0x177a4d8c44f0ba9 0x265c18e49b3887a 0x265e116863707e6) (w 0x113426c843b0855 0x13dc3c349b58a4a 0x16dc15e85e8936f 0x1f543ef80149373))) (q (q (w 0x26ee31c831c8fbf 0x26f60f381e90ffe 0x18ea4ccc2d51331 0x155e2ab89bf8c5e) (w 0x27063cd833310a5 0x270e3c883270f25 0x270c19683331095 0x27161bb83029387)) (q (w 0x271e36287530d61 0x1ace359874d0dc5 0x1b5c25e867f0e29 0x27261e085408dc7) (w 0xb9a4e5c64f0c31 0x1943af49cd8c02 0x27463a5866a939f 0x9ca4e9c0010d76)))))) (q (q (q (q (q (w 0x1bea4eac36306d2 0x274620f800113a2 0x1bca4ebc2d505f1 0x14f24ecc7030ea6) (w 0xb2418149db8b72 0x9ca4efc62713bb 0xe1a1b6c36506da 0xe1e0da81af0692)) (q (w 0x32a339c6750ce5 0xa24139467585b2 0xc7c17c82f70706 0xb6c30c49e185aa) (w 0x12741d6853c93c7 0x279e38d871293cb 0x3b44c149e98daa 0x27ae0fa823e9307))) (q (q (w 0x277a4f6c2db04e5 0x17f425149df86ee 0x27c607384a093df 0x15bc29b49f38c3e) (w 0x18b425949f583ea 0xa1c2ef49f788fa 0x18b449549f98bce 0x177c4fc85c09257)) (q (w 0x27ee4f4830693f3 0x1a5a4fec71b0ded 0x27fe0ae86978cfe 0x1eda500c3b30939) (w 0x19ac0004a0381b6 0x1a04367466b8cda 0x1a06348815c8cdb 0x1032367c45b0bbd)))) (q (q (q (w 0x6140d84a058ade 0x272e24789ca8363 0x2162502c0671409 0x21aa503c8510766) (w 0xc6a504c8730766 0x27b60f3822f13da 0x1ada505c2d505e9 0x19fc36b46b78cfe)) (q (w 0x283611482728daf 0x1b324bdc0e112f5 0x274c132467f8cfe 0x274e1058a0a8d9b) (w 0x992507c32713ad 0x1bec20f46bb8d76 0xd9c1b082728df7 0x284e029815c9423))) (q (q (w 0x1b1636287530d21 0x1ac250ac0db0f7d 0xcc17b4a178e42 0x286e14482f69433) (w 0x287630f80e105d1 0x247a4e2c6271389 0x189c089891f8702 0x1bd63a186f4943f)) (q (w 0xb7a501c0e11405 0x276425140c7818e 0x19dc381849e85bf 0x27661938a0a8cef) (w 0x14fa510c327063d 0xeb425145bb8b76 0x189c08983089447 0x289e317863c944b))))) (q (q (q (q (w 0x1a42514c91d02b5 0x19940004a2b92c6 0xc9c31e46658cce 0x1ad63a186b48ccf) (w 0x249425c4a2d8d26 0x11f4316811b1246 0x28c64fd84b8945f 0x55a519c67f1439)) (q (w 0x287251ac4a11456 0xc2250ec1dd03c2 0xc0251bc62d06ea 0x1c32180c3090bea) (w 0xf2c2a0430992e2 0x25c604880b08beb 0x32a51cc2bf0161 0x1d5c3574a3b8306))) (q (q (w 0x28c63168a30947b 0x131251fc3350c85 0xd3430c4a418912 0x1fc0bb434f869e) (w 0x29164f484b89487 0x1902523c62d0616 0x133c42a4a498666 0xb9a525c79110a6)) (q (w 0x10f429f4a4d92ba 0x70c5174a4f8a82 0x1adc11f4a5181b6 0x295624484aa94a7) (w 0x1c7a528c4cf14a1 0x17fc29a4a578eae 0x28a45124a5985d2 0x28ba514c3770226)))) (q (q (q (w 0x19c1214a2f899e 0x15342fb866294b7 0x12e42fe854c94bb 0x298606d87b894bf) (w 0xbd2531c0bd0209 0xa1c32c86110506 0x5f40bf86a0850f 0x18bc2bb863c94cb)) (q (w 0x99c134838a94cf 0x15cc296856094d3 0x14442604a6b8c5e 0xb5450c89d894db) (w 0x123c28684c09433 0x29c60a088a094df 0x244c539c94b0941 0x19c030877294eb))) (q (q (w 0x29e638d873094ef 0x190253dc61b0945 0x29e437b4a7d8b12 0x29e63a9872a8def) (w 0x29fe02780510639 0x282c05e80331141 0x174a540c2d505ee 0x171c3504a83889e)) (q (w 0x17f42a84a858b8a 0x2a26296855c950f 0x5d22bec57d0c81 0x252c25c4a8b8086) (w 0x18a41ed84cd125a 0xb417c4a8d88fa 0x12f2547c0f702ee 0x1b4c388830b0c02))))))) (q (q (q (q (q (q (w 0x198c2fd830a9523 0x1d343a187590da6 0x1542185c72d0e5e 0x1c4c2ff871b0e62) (w 0x1c4e31484b9148e 0xe04092850b1521 0xc2e185854e8e5b 0x240a26bc17f09ad)) (q (w 0x14ca3a6c8b30b1e 0x16ac32c47599326 0x1c5c3ab869a9167 0x120c0bf84d70322) (w 0x1a6e3a1872e89af 0x1492381ca790e05 0x144c292471788c6 0x118c28885248e5f))) (q (q (w 0x1ca651e8728948f 0x28f6453858f118d 0x29e646d850b0fe5 0x1c8a548c98b0949) (w 0xac0b847238e86 0x15cc320474382ea 0x22cc29c4a938c5e 0xbf417b81ed0c22)) (q (w 0x2a5e1ea8550952b 0x2a66015802d05f9 0x22d254dc5af0cb1 0x1c3254ec8d707b6) (w 0xecc25c853714ae 0x25d252bc52907b6 0x1142b04975853e 0x2a8607d84aa953f)))) (q (q (q (w 0x2551c61505e9 0x22453246738ce6 0x2260dd81910326 0x1fba552c3db0e25) (w 0x6d2553c87b024a 0xd0c1c54aa98136 0x2ab610682f89557 0x1c343ab87010939)) (q (w 0x13341d9870d896e 0xc72557c61b08fa 0x2ac616a831f0546 0x2ace302864d04e6) (w 0xc7a55ac5290a9d 0x2ac45554ab78c6e 0x286c17c4aab863e 0x1400181509437))) (q (q (w 0xb7e16f840c82a3 0x186255cc2b50f01 0x1bac3744abb868e 0xc5c15281b48dd3) (w 0xa7418b4abd870a 0xf6c2948550957f 0x2b0e32b85e49583 0x2aaa562c2830589)) (q (w 0xb5417b8ab113c2 0x2b063148ac093c3 0x2b1e23985790835 0x2b2602180490159) (w 0x5360a7800b0299 0x244a0a7c04d0631 0x11f42504acb899a 0x16c41df853c959b))))) (q (q (q (q (w 0x2b46296855a959f 0x12ca53ac47d14e9 0xfcc5634ad387b6 0x1fcc092887e958f) (w 0x2b5e306854295ab 0x2b663f5812510e9 0x2b6e45c83b311e9 0x794018828b0421)) (q (w 0x8d60f382348063 0x1752145c5a90ca1 0xe9c20045d58b4a 0xffe1d383fe8803) (w 0xff2297c3ab0a5d 0xea424a43fd874e 0xf4e1d283d2892b 0xf3a1e6c3a50799))) (q (q (w 0xe941e843cf874a 0x8ce0f3823287a3 0x8da11cc1e70471 0x16942e9423783ce) (w 0x16f62d185bc8ba7 0x17022dfc5a30b7d 0x79410845c18b46 0x83e0f2820e8423)) (q (w 0x2882328c5a51361 0x18c431d49b18c66 0x31e1a680c69443 0x25d21a6c6330ccd) (w 0x1694541466783ca 0x16b62cd85ac92eb 0xb4a111c1df0445 0xe7c1f242d383c2)))) (q (q (q (w 0xf9e1cf83e687cb 0xef20fec1dd03f9 0x16742e443bd873a 0x14ae2cf852a8b93) (w 0x25ea0ffc1dd03fd 0xc9c50c497b8c3e 0x15f6317857c9433 0xbb2541c5691581)) (q (w 0x18744fa42ed8656 0x28de0928a3693eb 0x1cb2143c369050d 0xe944da472d8c4e) (w 0x27b631b89ec936b 0x265a560c1bf1451 0x188c52e4997874e 0x135e28284d694bb))) (q (q (w 0xc2a542c59d1509 0x18a452b430b8c56 0x1aa60ee86a894af 0x2338c6710001) (w 0x19bc00046698cd2 0x9e33e80268003 0x2ea337c6890175 0x1ae413240bb8d16)) (q (w 0xb4e36082d284cb 0xd0233ec6d90681 0x1be420f43418db6 0x1a2e37e841e8d13) (w 0x14aa20fc6ff083d 0x1d1c301452b8e3a 0x180e3a486028d73 0x19f2352c7570d49)))))) (q (q (q (q (q (w 0x1d4c337467d8eae 0xd063a983408cdf 0x1a5235cc7530d71 0x1c6c35346958e36) (w 0x2ee38d80ba8d4f 0x9a351c6eb0d45 0x1d3c13240278dd6 0x1a263a7868884cb)) (q (w 0x19a2360c7510e6d 0x1d2c37846698ea2 0x63a080008db3 0x1a2a338c7190ce1) (w 0x1b74343468b8e32 0x109621280148d0f 0x521d4c3a90029 0xe6c00a43a5874a))) (q (q (w 0xe9e1d380148737 0x521d5c3ab0029 0x10a400a44238846 0x1b6e41980148853) (w 0x5236ec8930029 0x221c00a46eb9106 0x1be645280148de3 0x5237ec89d0029)) (q (w 0x21a400a46ff9116 0x1c6e44b80148e33 0x5238ec7970029 0x213c00a4737911e) (w 0x1d1e3b880148e83 0x10aa00ac7bd0029 0x200c21540138026 0x26004842a8e93)))) (q (q (q (w 0x1d22007c00f0855 0x7ac297442b903e 0x31e0f480c68a5f 0xeaa1cdc8010735) (w 0x78c29543ab83d6 0x1b6e3fb86da8a57 0x1baa36ec8170db9 0x202c37846eb900e)) (q (w 0x1be641586f88de3 0x1bfa37ec8230df9 0x1ffc38c46ff901e 0x1c6e40d871a8e33) (w 0x1cda38ec78d0e39 0x1fec3a047379026 0x1d1e3b387468e83 0xc5a00ac7b30029))) (q (q (w 0x15a452b474993da 0x1d3e0fa8a588e97 0xdd4495868d0731 0x1d460388ac68d1b) (w 0x1b323a9c35b0fa5 0xb9c0f982cd0596 0xf0420e475785c6 0x8423b3c4730b0a)) (q (w 0x1dc617c8a1b005a 0x2400780131141 0xf1420e4797920e 0x22823dec58508e6) (w 0xc12400c137025a 0x1582401c375024a 0x205e11688078c6e 0x106a40fc6d70609))))) (q (q (q (q (w 0x216a419c4730b26 0x19aa427c85107b6 0x12dc25a848507ba 0x220e10182f890d3) (w 0x21c34f488785aa 0x1a32043c61b0776 0x2934495468d86b6 0xbd2445c3750592)) (q (w 0x1bb41de488f8066 0x1bb606d849e877b 0x574449ca2b093d 0x10fc14685bc912f) (w 0x1814305865905ea 0x258c4d682e68b7b 0x874366489d930e 0x4343354217842e))) (q (q (w 0x26b630784c6914b 0x8fa4f6c21b1569 0x32a52bc1df03ba 0x60c16c8491027e) (w 0xb44182418381da 0xc12086c10d14b3 0x246c25086010be6 0x55c348868f12c6)) (q (w 0xa0c10845f38226 0x2b7610d8550958f 0xfb420b4adf8a52 0x146428b879695c3) (w 0x2b96067867095c7 0x2b9e04b80910159 0x25b2452c1171149 0x514450496d828a)))) (q (q (q (w 0x5245384ae9827e 0x1a2439a85ac94e3 0x9dc2d646898b36 0x169415389d495d7) (w 0x17fc2a84aed83ce 0xf601e855095df 0xa4e14b82931569 0xf214bc4470a99)) (q (w 0x14a4299403b8076 0x111e0338240807b 0x572578c0370749 0x16dc1084af380ce) (w 0x8e011824095eb 0x24009800f0db9 0x1a4c35a824295ef 0x2bc60f28af095f3))) (q (q (w 0x14ca57dc1470641 0x2c257ec59b0b3e 0x146423381af032e 0x65e0a28097001e) (w 0x2bfe04e84670161 0x1af2580c013074d 0x1572581c2ad0562 0x1bfa582c5cd045e)) (q (w 0x23540098009001e 0x2ba457184c2960f 0x2ba631589ec95c7 0x902394c7290485) (w 0x14a410d8537142e 0x2c2e10d82409613 0x15ac4f684450aa1 0x111610d862b0a52)))))))) (q (q (q (q (q (q (q (w 0x4244f6c3d50985 0x2c3e2e58796961b 0x198a588c3ef0835 0x11ac3cb4b138b86) (w 0x268c54b4b1588c2 0x2c5e193897c952f 0x12ac58cc43b079d 0x2c7600280ef1637)) (q (w 0x84258fc64d0cb1 0x2c861938a0b1432 0x1a4c35a83950485 0x27542db8658872b) (w 0x29a45904b2384e6 0xf3a555c9b11556 0x2c96255843b0012 0xc0c593c6d70e65))) (q (q (w 0x56c48e83009653 0x19b633686ae923b 0x90c359c6b30731 0x2cb62bb863a9657) (w 0x1542597c72115f9 0x14a4315821b0e52 0x1a540aa47298ad6 0x56a599c6d51663)) (q (w 0x2ba516c243145a 0xbd20d3c1ab034e 0x15820d5c1e903ca 0x2c0259ac4cb0c26) (w 0x2b72580c3e907e2 0xae40584b378c56 0x4c00786fc9673 0x3bc1d34b3b9206)))) (q (q (q (w 0x156c1538232967b 0x11dc20d4b3f8ac2 0x14be2d3852e9683 0x2d0e20d802f0829) (w 0xc025a2c3d30829 0x223c17b4b479236 0x2d260848300911f 0xa2a459c3531165)) (q (w 0x52426144dd89ba 0x12441d44b4b87e2 0xae404d80b0969b 0x3fc50882f6969f) (w 0x223c57a82f496a3 0x2bd6302860b0cb2 0x2d4e08983750609 0x1c9639287090939))) (q (q (w 0x18ac1b9821f0605 0xdce1108306843f 0xa605980290161 0x2c608983750601) (w 0xa2a2abc5570ab9 0x117c2924b558696 0x2ca5acc51516af 0x9b41c64b5b812a)) (q (w 0x113420043898712 0x1ec07b8176871b 0x2d7e24a861896bb 0x2d86083800b0101) (w 0x5da5b1c0370421 0x11241fe4b658ee2 0x2a7e0218a9e96cf 0xffa5b4c07502ed))))) (q (q (q (q (w 0x131c5b5c4c5089a 0x5d25b6c6310922 0x73e03581cf0262 0x84257acaf50b79) (w 0x5da29dc0370a76 0x8425b7c1710082 0x14fa5b8c2f91436 0x2b2a5b9c5b30416)) (q (w 0x155c2ad4b759232 0x280630d8a008aaf 0x18f25bbc52d0a7d 0xa740564b798b06) (w 0x12242634b7b8136 0x2dfe314891296fb 0xb54319814f1361 0x16ac22d85e4829f))) (q (q (w 0x1bb61d986ec9703 0x8da5c1c3db0969 0x4643394b85809a 0x1bec20f8869021e) (w 0x2e1e4ad855090d3 0x14ea5c4c62514e9 0xecc4ca453b9436 0x186c29485691717)) (q (w 0x2e3e0bc8190971b 0x297e48c89a314bd 0x17a25c8c29d046d 0x1d642514b9388e6) (w 0xd9e1b389d2972b 0x2df2376c4d30dd9 0x144c55549d38292 0xb5453f81490986)))) (q (q (q (w 0x11cc2924b978c66 0x135626a84a09733 0x12e25cdc11b0971 0x162431d495192a2) (w 0x224e4498156973b 0x24ba5cfc98b05cd 0x156a497c3a1073e 0x241cd4ba187d6)) (q (w 0x10e4231839b8026 0x13bc4424ba39132 0x2e9e07382e6974b 0x5ca5d4c28d041d) (w 0xe7c56e4bab80fe 0xf042554add8746 0x2d165a18b44975b 0x2ebe5c984730b6a))) (q (q (w 0x1c9a40fc81f0e29 0x11942924a5394a6 0x2ece33f87269763 0x2ed6262844d098d) (w 0x28ba5dbc6310989 0x1b0c1734bb981b6 0x44c1824bbb8e8a 0x2a441734bbd8592)) (q (w 0xe741d0861f01ce 0x294652887ba9523 0x2b725dfc43b0955 0x2cb25e0c62b0ada) (w 0x15cc4df4b2d8c5e 0xe7c08d84bc9787 0xe045de4bc58742 0x2f1e4fe840c977b)))))) (q (q (q (q (q (w 0x1f745e4c1d30a49 0x1b5c3b780b108f2 0x1ca42cb8733056a 0xe7c2a38add0436) (w 0x1dbe448823b0ace 0x2b76260804f0989 0x2b721fbc3f70985 0x132a5e5c6310912)) (q (w 0x16bc29f4bcd828a 0x2f461e68540979f 0x2f4e1ba81c10341 0x14fa5eac3770609) (w 0x181c32c8bd785de 0x16bc31d86430c0a 0x13dc528879497b3 0x29461cf86430666))) (q (q (w 0x2e925edc9630939 0x144c4b64a5194a2 0x11a41df841692db 0x2e8e0078ba288d3) (w 0x267e264899f001d 0x24bc3ca81d10fb9 0x24be1d0839f1736 0x2c7a1cdc00f0735)) (q (w 0x22645d14b1f8b5e 0x2e9621c8ba388c6 0x22243ee81250979 0xe841cf8a470a2a) (w 0x22641cd4bdd8a02 0xe6c5ee85248737 0x13bc4514ba5974a 0xfde09c83f697bb)))) (q (q (q (w 0x1ec3de4bdf8a22 0xfc4234899e8f7b 0x15021f8c0710272 0x70c0ab44698a5a) (w 0x2e7e5cf84a2933f 0x2f8628685110735 0x24aa5f1c4f31145 0x1f741c081250dc6)) (q (w 0xe841cf850f0dc7 0x14543714be58a02 0xe841cf8be50736 0xe6e5f088890a02) (w 0x1b5c1d0c3770601 0x86c08d8bc50e2a 0xcc419988310f2a 0x2f84444839b109a))) (q (q (w 0x22021cdc62b0a02 0x163c2c1876f00ce 0x294445146e38c56 0x1e543718a211112) (w 0x1b8e19883331062 0x3845178a211111 0xe7c3ca8bdd110a 0x219c42681b9113e)) (q (w 0xd6c54888848edf 0x1dbc0ea87bb17ba 0x1dbe433884d0592 0x20c45e089a513e9) (w 0x160c2c888811122 0x1b8c426876f0b1e 0xe8c1ce839b0a4a 0x2f8c44d8b2d112a))))) (q (q (q (q (w 0x1e521cdc867113e 0x1b8e49781d109a2 0x1b8c292850f1749 0x25f4444872d0fba) (w 0x86c398869b13ce 0x164444088311782 0x18ac1cd864312d2 0xe7c44d8b2d112a)) (q (w 0xe6e5f1889f10ce 0x226c5d184e51145 0x11b444d46e38736 0x25f21cdc39b0dc6) (w 0x163c51046e3866a 0x1eee03f87708edf 0x5621cdc39b1119 0x112c2f047dd9456))) (q (q (w 0xf0420a484d8bd2 0xfa4230858510cf 0x22460f685449113 0x130244ac5cf0bc1) (w 0x424183492f87fe 0x2946196864093eb 0x1752548c48f0989 0x2ea429e4ba38542)) (q (w 0x11cc20e4ba58a82 0x2f06116825c9753 0x2f1609b807102e9 0x19025eec6390641) (w 0xad41224be18b1e 0x2f96116831c97c7 0x5ca5f3c0fb05f1 0x26025f4c02f006a)))) (q (q (q (w 0xe6c44f8beb865a 0x2fbe3198a5097db 0x29425f8c6391481 0xe62528c6330b12) (w 0x3ac17c4bf3856a 0x1fc0ba4bf5840a 0x1eee3dd817297ef 0x275a5fcc32305ed)) (q (w 0x105a4ebc323040a 0x13344654bfb80ee 0xf4a5fec8b911b6 0x2ffe20a8b43087a) (w 0x1bc2600c0e11245 0x231400780090026 0x3ac07b86f09807 0x13141fd8b4c980b))) (q (q (w 0xbd25a6c6350986 0x97a603c20505ae 0x1002604c229056e 0x105420e844f008a) (w 0xd425483d29817 0xf6c11e840c981b 0x18dc4f14c0f9506 0xdf41bf86a093c7)) (q (w 0x83e01b820e8d43 0xa2629f853d0512 0x15342a882990445 0x304629688168447) (w 0x17ae2f885eb0609 0x2400780130e39 0x3bc33a4c138f4e 0xd240c54c15891a))))))) (q (q (q (q (q (q (w 0x18b449483048317 0xd2648c891b0236 0x24a648180091675 0x6ba35fc1310d7d) (w 0x4ec261418b8316 0x30462ba8c109677 0x188431589571031 0x271260bc3270ffa)) (q (w 0x208260cc6af1236 0x2d043b24c1b8b1e 0xad402983d51042 0x1a6c52b82410aa2) (w 0x27142b586d30d6a 0x306c31d862f1032 0x7740f081df182e 0x1fd419387fd03c6))) (q (q (w 0x11f43a54b418662 0x305e19389808e97 0x154260ec28504ad 0x78c0ef862907b6) (w 0x308609d84c6983f 0x14da441c1011105 0x78c0ee8c238766 0xc8c07b8886984b)) (q (w 0x80c015825c984f 0x2a261178a889853 0x572615cc171049 0x25f44124c2d80c2) (w 0x30c61998824985f 0x16bc5bb4c2f985e 0x307c60d88049867 0x186c6124c1f8ace)))) (q (q (q (w 0x13bc40a88051012 0x20842b385830b1e 0x206460f872b0e42 0x203431f86430c5e) (w 0x13bc4044c1f985e 0x30c460f8824985f 0x15b44df8818983f 0x190c19887f5100a)) (q (w 0x2082618c8250ace 0x18ec40a86051536 0x159c3218c311682 0x16bc4104c31904a) (w 0x18ec40a86070a7e 0x190c61882ef1682 0x20525a0c8250ace 0x15bc40c88211866))) (q (q (w 0xbbc5a088050ada 0x190c19887f51862 0x9025a0c8250ace 0x7740f081df1832) (w 0x190c19887f51682 0x30664128c2b0ffa 0x20340dc8bb90f61 0x18c41ea89b509ee)) (q (w 0x18ec20d841d1012 0x20143b2847509de 0x3064029806700c2 0x207432183310fea) (w 0x307c3c58c2b0ffa 0x306c4124765904a 0x7844e2481d8eca 0x19c12086af1236))))) (q (q (q (q (w 0x77c5a0881d100a 0x1ff460f878b03ba 0x11f4617481d9856 0x134439889e71736) (w 0x20343158a8307b6 0x25f440288151032 0xcc42ca858b0afe 0x20943b2881d0fea)) (q (w 0x1ff40ef8c1f0f16 0x82c2dd47659856 0x1d963b28810903b 0xd4219cc23b0671) (w 0xccc4be4b41817e 0x306e2c8863c9833 0x20a260fc43d0799 0x113c1fe47658eca))) (q (q (w 0x77c2234c2b8aba 0x2694612444783ba 0x201440a88191506 0x77c2c785830aee) (w 0xcac32049a58ace 0x309440a4c318c66 0x264c5004c33900a 0x39c27b87b0986b)) (q (w 0x187c0ee81e105d2 0x277a61bc7650ff2 0x30dc61cc6c31236 0x20a43b287f903be) (w 0x26944104c379022 0x18ec3b287f90c3e 0x209461b87fd0c66 0x20464088829185e)))) (q (q (q (w 0x2a223d8c4fb0f61 0x262c25049a58c6e 0x30962b78c249513 0xcac50e8c390ff9) (w 0x1644371863d0f16 0x18c43b287f903be 0x30ca617c811101a 0x18ec2b385830b1e)) (q (w 0x203431886c90e46 0x1d943fc861f1022 0x27741c78a569867 0x18ac39386d70d6e) (w 0x20544028819184a 0x160c2c785770ffa 0x25f431d832d0ace 0x30cc1728a1d0f16))) (q (q (w 0x18c40ee81e103be 0x1fd430f8811101a 0xe3e3b287f9185e 0xcb42a8862b0ff9) (w 0x111c29b878b080a 0x268c35a87230482 0x7740ef86c30d92 0x1d943fc861d03c6)) (q (w 0x20a41ad87b083bf 0x206430e81df05ca 0x163c2bb8815100a 0x25f451085670b06) (w 0x1d943fc81dd03c2 0x2044406838f1012 0x77e2c88a2083bb 0x204440681dd0fea)))))) (q (q (q (q (q (w 0x112c2ea41dd9042 0xf320f0c5e10bd2 0x77441241e3806e 0x16d423685e883bb) (w 0x111e4f68550871f 0x112e0ec84790a49 0x31c0c3828b0c31 0x2fb43ca40c7869e)) (q (w 0xe8e1d1852a8517 0x53a295c43b1819 0x12245db414f864e 0x1e2e07d8c048ecb) (w 0x155a3cac323110d 0x18c438245578c5e 0x1ec631c89d28e0b 0x2fd23fac57b1811))) (q (q (w 0x18b440147f9865e 0x1a360de868c8ffb 0x2e6a401c00b16d9 0x13343a548058c5a) (w 0x202630f889c8e97 0x1d3a406c62914bd 0x394043474f8c3a 0x20462b58b08810f)) (q (w 0x65a40ac3271555 0x181c2b141978396 0xb643fc455f8abe 0x1fe62b58ae88ac7) (w 0x1d2a40cc48d1639 0x18cc40a474b8c36 0x20861938b96902b 0x1ce42380731141)))) (q (q (q (w 0x14a40fa861d0a6d 0x77406b8ae4904b 0x29dc4e7879881af 0x2dc01d86cc9053) (w 0xba41728295067a 0x19fc4ee8307047e 0x18ac16486d70d6e 0xb9214ac1dd0436)) (q (w 0x19fc14a823f04ea 0x9d610d82c90d6e 0xa4c14d866d047d 0x1fe410d862b0ad6) (w 0xec05b86708527 0xba429b8307004a 0x1abc4c387211236 0xe6c164861d0d62))) (q (q (w 0x7d4315852905fe 0xa560ee821b0ad6 0x19fc13a801b05d1 0x9d617f839b0592) (w 0x14dc29a843115d5 0x90411f82750e4e 0x1af41328735052a 0x14a410d856b0c3a)) (q (w 0x16740fa82c90526 0x180a132c1dd0ff2 0x1a22149c649090e 0x11fc1de42958862) (w 0x192414986030cca 0x10c413b8265052a 0x1c9c29b8535080a 0xbfc1cd861d04ea))))) (q (q (q (q (w 0x8fc3fc859d088a 0x15ac2a882410072 0x774294862b0436 0x9de1d1874484eb) (w 0x15610e80550481 0x8762db82bf0bd1 0x1284149c98b05c5 0x186214ac65906a6)) (q (w 0x1c0c541429b8a5e 0x1c8c6078536867b 0x1c0438389a30dea 0x14a4266847d1402) (w 0x14ec5f343bd8c36 0x18fc304860b1542 0x78a218c33301f6 0x78e29e853f0876))) (q (q (w 0x43c25c44878b5e 0x18a41ed84d1090a 0x14d41558b80890b 0x1bd43918245081e) (w 0x1644618440f8d6a 0xba45d985368a77 0x249448946498c3a 0x18a447e466d82ae)) (q (w 0x15361ed854c8d13 0x46c0ac46cd8a52 0x221e4778af68e07 0x41e0058003020d) (w 0x12cc08783e113a1 0x12e244ec1dd16fe 0x2cf2492c62907b6 0x3dc5b449cf8202)))) (q (q (q (w 0x21f431688d893a3 0x27b613e85ac93a7 0x130a50ec2d517f1 0x29ba52bc041008a) (w 0x2fea52fc63507de 0x74c0d743c38786 0x245616589149557 0x2b9623784650011)) (q (w 0x2ba608a81bf02b5 0x222532c1dd14c9 0x774542408983ba 0x1d5e0ee8756950b) (w 0x199210bc1dd042d 0x774000466583ba 0x19a60ee86688003 0x19aa339c1dd0ce5))) (q (q (w 0x774338466b83ba 0x1af60ee86bc8ce3 0x1aea253c1dd094d 0x77458146bb83ba) (w 0x22960ee88a495d7 0x1a82434c1dd10d1 0x8ac12f41dd83ba 0x136428d46a180de)) (q (w 0x2bde33886bc8a37 0x15fc2ca8a9d11f5 0x15d42ae4a9d8b22 0x20e2581c52d045a) (w 0x9ca584c8cf03ea 0x1844326831d044a 0x19c435546118c0a 0x2e2a59ec1ff163b))))))))) (q (q (q (q (q (q (q (q (w 0x46c3364b698a52 0x3c39b4b6d8c5a 0x2e0647180130012 0x2e2e2da846b0bbd) (w 0x13125cbc673083d 0x2e6e24886390282 0x9625dbc1f505d1 0x20d25f3c25f005a)) (q (w 0x23225f6c83709a6 0x3643e04bf589a6 0x79c5064bf981c2 0xc945584a0d8abe) (w 0x2fc609d8bf097f7 0x130a602c4cf1225 0x4a2604cb4d07fe 0x45433641298cd2))) (q (q (w 0x9b41b74c0d837e 0xc8c5054c0f84ce 0x3dc1928aac984b 0x187c1ad8ba6985f) (w 0x30ce1d78b96974f 0xc125f2c63717c9 0x30de164862d0236 0x30ee2d185a90cb1)) (q (w 0xff2581c6371605 0x7d41224c3d808a 0x1bec36c83e6987f 0x1b661fd8bcc87cf) (w 0x1c4a5e6c13b0639 0x30ec4854c41824a 0x5d405e81769887 0x311e10d89dc988b)))) (q (q (q (w 0x562512c21b1449 0x18c453e4c498d2e 0x2f2c244892e94fb 0x1624321492f8c62) (w 0x31362ff854c9897 0xb941be827f04c9 0x261c31182c9188e 0x14d435789a31236)) (q (w 0x14a40fa86b10e42 0x2e1418d4c4f8ad6 0x294c29a4b858632 0x31461d983bc94a7) (w 0x1862629cc4f047d 0x169c2d484890c72 0x31564e382448b53 0x14f262bc0350799))) (q (q (w 0x2a2a107c53f041e 0x11e42ef404d809a 0x169c2d285569517 0x15dc4834557920e) (w 0x9bc13582c50aae 0x310e1a98c428aaf 0x15fc2ae824b144d 0x169c2d289070c5e)) (q (w 0x26a426245578aae 0x1fc09989408b4f 0xca409983169353 0x9e413f853498b3) (w 0x30ec27b836e98b7 0x190c471890b0662 0x30ee483827104d6 0x86c0fa861d18a5))))) (q (q (q (q (w 0x11e44714c538ad6 0x168c2d28c5d8bbe 0x9bc13582c50586 0xecc4124c3b9876) (w 0x2bbe577830298bf 0x21a2630c6d71346 0x120c1db83b10b8a 0x268c25985370d9a)) (q (w 0x1ac435787110e42 0x18740fa8245081e 0xc9c3d3885f00ce 0x22642cc85a5065a) (w 0x210c31185670556 0xf6c2c188ef0a52 0x9bc13582c50e9a 0xede2ab88f91876))) (q (q (w 0x217c03383330f4d 0x23e41558c530e52 0x74c3f6440f8aae 0xedc280850b0a4a) (w 0x21e419687a709a2 0x17741618843081e 0x1d341ed858311de 0x30ec137826b058a)) (q (w 0x5d21dbc55711f2 0x1e9c36b81d91692 0x2a0c02980670e66 0x21e410d83770e52) (w 0x210c15583b71302 0xf6c2c188ef0586 0x9bc13582c50e9a 0x238c2ab88f91876)))) (q (q (q (w 0xcb409d8316876f 0x144c629838b10f2 0x9c460c844b10be 0x210c2ab88f90556) (w 0x238c2c188ef0586 0x30ec137826b058a 0xb92138c3b711aa 0x231462185a9058e)) (q (w 0x1ac44c3872118be 0x18740fa8879048a 0x155c47c82ab18a6 0x23542c188ef0ace) (w 0x9c43d38067076e 0x9ac162874d1086 0x26821c5cc3b04de 0x289418087ed0212))) (q (q (w 0x90c1ea86af1236 0x21e410d83770e52 0xe2c42f863f064e 0x238c13887a700ce) (w 0x23bc1db88d50c62 0x210c16285830e9a 0x23e4155826f04d6 0x9c661d85670aae)) (q (w 0x9c41c5c5911205 0x182c17a42719876 0x103e0338244876f 0x1ec2138c271120d) (w 0x166611b823500a2 0x9341258643120d 0x285c4f5424b84e2 0x160c3a688ef18be)))))) (q (q (q (q (q (w 0x155c47c82ab0ace 0x210c48382710426 0x92c137826b058a 0x16a62b683bc849b) (w 0x9bc1258beb0469 0x1776483855704e2 0x23141268b1710bd 0x268c54188d50b32)) (q (w 0x17743d38a5b0d5e 0x159c2c1874d11de 0x241c10988f90556 0x155c13882351086) (w 0x9bc135824b058a 0x92c16182c518ba 0x168c13785a504d6 0x8d42f08902846b))) (q (q (w 0xb8a125c5a30b4a 0xe2c125424d83da 0x260443c426b9086 0x1dfc03282b50e52) (w 0x23541ed88e308f2 0x15dc47c874d04d6 0x1794125858311de 0x8d42d189030b4a)) (q (w 0x2574172423592fa 0x7d430e82e484d7 0x12e02583fe84df 0x9ae0fa861d04d5) (w 0xecc138c4d3112d 0x13bc0e188c501b6 0x238c48584f70f9a 0x1644421874d00ce)))) (q (q (q (w 0x92c481858311de 0x310c164826a858b 0x217c1bb862b188e 0x1e9c196833310f2) (w 0x210c47c88ef058a 0x240c2c885770b06 0x1aea11ac24b046a 0xecc404424b914a)) (q (w 0x140c259426b81c2 0xe2e10b8550858b 0x9122abc67115d5 0x14da2ccc1f10562) (w 0x241a2d1c1f70776 0x19c2084235846a 0x1aec10c866a8823 0x43c08c86728b4b))) (q (q (w 0x1d3602783fc8bbb 0xdc61bc83710d79 0x95a1bcc1270cd5 0x28ea3bfc21303da) (w 0x7c435e47a785ba 0x19cc1f184b88f9b 0xee424e47ed8bba 0x98c16987449087)) (q (w 0xf8414b42638b42 0x258c5664297913a 0x98c14b86fa85a7 0x246423e80010cd6) (w 0x11f450040019346 0x7d41ad82e284c7 0xd640fc82e2852f 0x15e423984148b43))))) (q (q (q (q (w 0x21a64b184a090bf 0x21e62d785850bd1 0x226607983251331 0x22761da83d7172d) (w 0x1582452c2351565 0x6c01148c58462 0xb8c13f85ac8037 0x1f1a011c1f50e9e)) (q (w 0x235646e827f89ee 0x22ac471c4f70f7d 0x23e627b87ce91df 0x13dc3dc490391ca) (w 0xe62485c871120f 0xcfc3a2418f831e 0x13dc3e5433f8606 0xf7444e474591c2))) (q (q (w 0x7443d7489d875e 0x85e10b854e93d7 0xb8a2a7c0530485 0x154a1afc1ef06be) (w 0x198610d8c470cc2 0xc1410d865f04ed 0x13dc46f4277860e 0x103250bc7c90cbf)) (q (w 0x177a02cc3dd00b2 0x15c429e4a3b889e 0x29660908a589567 0x2184559c52d1565) (w 0x2c5e42c885b1276 0x26d2139c23504e5 0x8d43a449b5846a 0xdb611a836c8e93)))) (q (q (q (w 0x27e2508c2351421 0x8d433349f9846a 0x275611a89d48ccf 0x224f0c23513c1) (w 0x8d40074009846a 0x4e11a8012801f 0x65a591c2351645 0x8d45924197846a)) (q (w 0x2d4611a8b50964b 0xfc2580c2351601 0x8d457243f1846a 0x283611a8a0c95cb) (w 0xcfa11ac2350c21 0x2dc094433f859e 0x243a040b78516 0x18460a183168253))) (q (q (w 0x30ee00480130e31 0x1f32621c0130df1 0x3c38d47cd8ce2 0x2492629c0090026) (w 0x164c5d4494b9296 0x3c0944c5d80fe 0x4c36d41298026 0x14a429a4c638012)) (q (w 0x2840c581b498cb 0xec11140a18262 0x319e01c84b88317 0x310a234c57508d1) (w 0x215a2bac009001e 0x20ca621c79f01c2 0x16bc2a24c6980fe 0x12e2636c58718d7))))))) (q (q (q (q (q (q (w 0x1fc4a04c6f87ba 0x7a40f282f898e3 0x89e113825c98e7 0x1e4263ac4750a49) (w 0x31de501878701ce 0x31e642c80e10f41 0x1f12637c12718dd 0x2e4a0e4c1c913d6)) (q (w 0x14c5e349eb8b26 0x4dc2f74bc78e62 0xadc15e82728bdf 0x31d663a876098f7) (w 0x9ca63ec2051849 0x2da63fc3850706 0xa844ea40b781d2 0x2e2c32c85e91903))) (q (q (w 0x1e4a2dac5b508d6 0x3f438e4a6194c2 0x179a5c5c78701da 0xb92641c4730b26) (w 0x318a0fcc35903f2 0x32162798c63801e 0x2f92643c00f1875 0x185440b4c8985aa)) (q (w 0x322e2c0881797ca 0x1842646c5ab0a69 0x31fc4cd46118456 0x1782647c36913aa) (w 0x218442c893b0b0e 0x324631b8bfa9277 0x1cda619c3b51865 0x3162649c13d0286)))) (q (q (q (w 0xe144cd4c5998fe 0x275414f8256992b 0x210e4b18842992f 0x6c663f81b104e5) (w 0x322a40bc57b102d 0x9e40ff4997932e 0x5c20ffc2e905ce 0x209a13cc13303a2)) (q (w 0x1fee0f287fb141e 0x322e0a1813d1141 0x256e492895b1505 0x1eaa615cc2b0ac1) (w 0x1e7a64cc7d101b6 0x1e2264dc7c501b6 0xeda64ec7af01b6 0x325a1dbc201183a))) (q (q (w 0x22c34f42f385e6 0x4dc0824c1d8772 0x2dfa64bc0bd0006 0x30f412f4c9f93ce) (w 0x1cc05e8316987b 0x30a412c825d053e 0x8144eb823b0b1a 0x15fc5134c29844a)) (q (w 0x31f461489d49943 0x209c48888f3116e 0x4ac09888a09853 0x7b406689948257) (w 0x1572651c2f505ee 0x139c3cb4ca58b9a 0x149427a8463194f 0x1f763ee84a29953))))) (q (q (q (q (w 0x32ae232846f0f2d 0x11f42518a2b1245 0x164c15b82609457 0x2e1e5c38804995b) (w 0x1eac0e88b5d0255 0x4ae45b8c71116e 0x256a5aec5150f2d 0x1fd447e874b0efe)) (q (w 0x179a3bfc2b708fa 0x23f42e68a0d16ce 0xbe40f682530e96 0x1bc45082d901d6) (w 0xd8c15b877f00f2 0x22dc41384ad13aa 0xb5c12382f484a7 0x28342f3855f04a6))) (q (q (w 0x23f42bd85cb1372 0x246425c892507aa 0x2e6445b8a010e02 0x13cc3cb851508c6) (w 0x91e0e8847d09ca 0x1792095c1530255 0x195c15b877f8b9e 0x28445047f593aa)) (q (w 0x2a54506c0eb01ee 0x1e5c28a84630fea 0x13dc41384e509e6 0x28d25b3c91103a2) (w 0x1f4464c8c718386 0x2bb412f4caf8f56 0xadc03f85931906 0x94e41389d504a6)))) (q (q (q (w 0x252e23e894b1401 0x2b9a169c2d30da1 0x161c29f406d80da 0xa7c0da4ae78b5e) (w 0x32c62dd827295db 0xf4a659c43b0799 0x32c265acc5d09e6 0xa744ea8c071546)) (q (w 0x1634658c25d04c2 0x28ba65bc20500fe 0x1cc1134cb987b6 0xb6401a83a504e6) (w 0x2a8c17a85410b76 0x209c11d8c0705fa 0x190a039c58d040a 0x284417e42278b22))) (q (q (w 0x14c4a045bb81e6 0x249420681090fde 0x301e23e83b307b6 0x2a5630d87251529) (w 0x1c9630d87250a6d 0x2676102899d1961 0x2e52658c2271169 0x170c3674b958c36)) (q (w 0x1b3e1ed86cd0816 0x1c5265dc6d10609 0x1a5c5094c499892 0x7b438581c304c2) (w 0xd8c5b484a318f6 0x13dc6518a610f72 0x11f42c88c1b0c16 0x1e4c3ff83b30c36)))))) (q (q (q (q (q (w 0x21ec65088750a52 0x36c0e18a2a9427 0x238e06d88e2997b 0x307a65fc0db04fd) (w 0x307e2a0853f006a 0x3306303860b05f2 0x8861f182210e25 0xbf416b820104e5)) (q (w 0xaec0364cc385ee 0xaee3ac849c80db 0x12723acc22710c1 0xfc180449d8c36) (w 0x249e0e38926807f 0x3316347891b0bd5 0x84c1ea8a6b109d 0x1b5c48c8301100a))) (q (q (w 0x213e08d870b0e02 0x279c34d875b14b9 0x141c2e284b30e22 0xecc39245c587c2) (w 0xbe447981ed0a52 0x275e19182d513ae 0x142c47983b31299 0x316417987f118fa)) (q (w 0x8ac037831d076e 0x33407588a10bde 0x209c23e83db13ae 0x200464488fd05aa) (w 0x32d2179c323184e 0xbcc61488b70a62 0x24446138625121a 0x21f43d588e70646)))) (q (q (q (w 0x89c43d42f3892e 0xcc42f7c981076f 0x42455889d4929b 0xbce4a682f293af) (w 0x42408a8c8f0fe1 0x32324a6c323104e 0x23f432c87230a52 0x128464488a50e0e)) (q (w 0x804082861b017a 0x309444788f303da 0x209c24b8c7d143a 0x309664c832305aa) (w 0x24343fac4630fe9 0x13942798797184a 0x209c473891109ee 0x30960a9847d10fa))) (q (q (w 0x2ac406d810912a1 0x328c1b589d50f9e 0x23c430d85290766 0x208c47d8a9d116a) (w 0x11f42568625121e 0xb5429d83311942 0xd342ca858b0c66 0x814660893e92a3)) (q (w 0x284c4398a9d8b16 0x21c443f894510d6 0x54c612833112a2 0x2432179c49705e6) (w 0x309c65b8951996a 0x239c45b83231222 0x284e43e88270f56 0xcc431f863312c1))))) (q (q (q (q (w 0xbcc26784cd1426 0xaea179c23b092e 0xecc29486cf0b56 0x1c1c37a87011346) (w 0x94a367c47d1402 0x142c386425386d2 0x186c23e82470fe2 0x1fc461a8b66848f)) (q (w 0x186c1d98247024a 0x1c36488862d08fa 0x2b9c03c806f0755 0x8142b18587133a) (w 0x158c38688f28ac7 0x13dc3e8470d9222 0x186c1d98cbd12c3 0xbc27983cc9427))) (q (q (w 0x8142c3899d18da 0x1c343d58a1311e6 0x1c364888497116e 0x494129852b1529) (w 0x4ac1d688f30fe2 0x100c23e8c5d0ac6 0x11f427b8cae84a7 0x1eac08d891111ce)) (q (w 0x13dc488499d8c36 0x11f430d8cae9427 0x2e4a5b3c7ab0236 0x1cc2d7836318f6) (w 0x94c5098b6711e6 0x239c413870d0b26 0x5445f440739222 0x158c0958253996a)))) (q (q (q (w 0x13343d588b718ba 0x12b424b8073099e 0x243448888e705fe 0x13d4653407385e6) (w 0xeb42f58cbc8e1b 0x1a3c1028c6d1236 0x2d9c0e1892311e6 0x243450987d11932)) (q (w 0x46c26788e706ee 0x25ac5b3c9110f56 0x1ce179823b00e6 0x243a612c2b70bcd) (w 0xcc43214c29844e 0x31b61988226986b 0x1bd46034c8d80e6 0x49438087071232))) (q (q (w 0x162c478894b1402 0x251445a8643099a 0x11f464688e511f6 0xbcc03983311942) (w 0x301e1028ae69403 0x23c2131c4cf04c5 0x1c3c4b18263153a 0x133c08d88b5124a)) (q (w 0x31b447d87a9128a 0x328423e84971402 0x98e17980730662 0x2a72179c1c31971) (w 0x98c4324a018662 0x32361138862953b 0x186c65e84f70f6d 0x14ec4258859140e)))))))) (q (q (q (q (q (q (q (w 0x125c525879110c6 0x249c3b54ca3895a 0x170c32e893b0582 0x1a6c6268304924f) (w 0x249438a87110dae 0xe3c1e6493b8c5a 0x14b4573824f040e 0x249c49d885b162e)) (q (w 0x11f44288ca30a62 0x125c525862d0b22 0x25ac3c8811b095a 0x212c1bb823b191a) (w 0x31c2493c8630a76 0x186c27b87b71406 0x292c3c8811b10b2 0x125c11d8c8d12d6))) (q (q (w 0x2a7429d884b095a 0x1ede23e826310c6 0x16bc573824f1725 0x249c31d86070f6e) (w 0x2a7464688630b22 0x93e131885704c6 0x4a627284f30251 0x93e131824f10c1)) (q (w 0xb743508be71141 0x4cc62c8be5057a 0x30f2131c22d104e 0xb6c490844f18f6) (w 0x1a861168be5102e 0x10023dbc1fb1321 0x106620c841d0892 0x163410383c50a89)))) (q (q (q (w 0x249e2838c329243 0x280e36587091599 0x81c1e28bc10831 0x16341948801026e) (w 0x181c2a0441980fe 0x8b454188fc953b 0x29fc1d34acd8426 0x2c5e4c58ba694ff)) (q (w 0x8e24f9c2c913e6 0x1b5c61b4239853a 0x31a44da8c5c9727 0x187c5cf4be588e6) (w 0x30f61c28320973f 0x313665485150e19 0x245a62cc335044d 0x31c6070861f1406))) (q (q (w 0x30da4ffc9ff0e15 0x21fc1bb8c8d85a6 0x1eb4070861f0a76 0x328e127891118b2) (w 0x30c2653c987174d 0x18b443a4ca98b16 0x27a43fe4cb98c52 0xe445c947fd9262)) (q (w 0x31c42518a2b0e16 0x38430f847d0766 0x247e0df891e9263 0x23ea5c9cca3121d) (w 0x1e82638c5910afe 0xf845cb4ca398b2 0x251c3d643e187c6 0x24445c984cf17fa))))) (q (q (q (q (w 0x10325c9c4ad092e 0x1b5c37a86a9003a 0x1c2c383835906aa 0x187c4c884a3173e) (w 0x329c36843598592 0xf541d689528d53 0x264630f886892a7 0x1b42653c9e91225)) (q (w 0xeec3db4cc190d2 0x207e40f89128f6f 0x1a443878c6702b1 0x304447e4c678232) (w 0x331e25c892507aa 0x98c664c50b0fe1 0x246449288fd0af6 0x22dc1d984a30e02))) (q (q (w 0x3322665c32908fa 0x332e1948ccb1352 0x187c4ca85ff05d5 0xddc4c88cba85d7) (w 0x258265dc2c908fa 0x2e4c1278ccd81ce 0x13cc3cb4ccf91ce 0x332c4864cd189ca)) (q (w 0x239c3d5824f0c3e 0x274c65d4ccb999e 0x12b46678ccb10fa 0x262c17549d3849e) (w 0x19cc1dd81fb0946 0x1424091811f083e 0x1fc41ad8c1d0a0a 0x7640e887d10f06)))) (q (q (q (w 0x187c23e81b903aa 0xd0c32c4505913e 0xaf463d85db046a 0xbac0f6825704ba) (w 0x243427b87d106b6 0x2b34206831700a6 0x1c1c33f89a30dea 0xecc251870b0e02)) (q (w 0x11f41948bf7116e 0x12c408488270c3e 0x8d63d588e7199a 0x239c5cf835b12c1) (w 0x2d64272879684af 0xecc175c8b709e6 0xb2409287f104ae 0x3334282823510fa))) (q (q (w 0x93c23e88e713a6 0x2f5211ac7ab1726 0x317448645058592 0xeb41d988b70a13) (w 0x1c3c4b184a30bb7 0x187c23e86251226 0x13cc473498b849e 0x16062c08bc093a7)) (q (w 0x8d43d58ccf1315 0x205c486498b91ce 0x12cc1ea83db11fa 0xecc25187011232) (w 0x243240bc62508fa 0x246425983d518d2 0x187c23e84a30e02 0x1422566c625049e)))))) (q (q (q (q (q (w 0x205c45b8acd075a 0x424127861f0652 0x2b3627b88e68a13 0x1f441ad85db173d) (w 0x142443e82c9159a 0x1eac5c9824f08fa 0x333c4c588e7046a 0x21f40998cc8846b)) (q (w 0x176e3168cba8a13 0x29cc66345098a12 0x2fdc45b847d0c4a 0x33224c5c98910fa) (w 0x187c4c58bc183a2 0x8d447987ab049e 0x93c66785090bb6 0x6d2284c8e70f56))) (q (q (w 0x26e42ef8c7f08ae 0x262e2c385af08c6 0x13942798797121a 0x23cc413850b0fe2) (w 0x42443e8bc10a02 0x1eac0e882ea9783 0x135449342eb91ce 0x1aac0ff86cb0e12)) (q (w 0x95c17583b50ce2 0x49c09087f1199e 0x14245e082c9024a 0x93c30f823b08fa) (w 0x2e4c11a87ab113e 0xf6c45b425791ce 0x246463488fd0966 0x177c380844f0b96)))) (q (q (q (w 0x1e5c07384630942 0x13dc27284f30fa2 0x189448685870b5e 0x239c3d5861f08fa) (w 0x14265448ba689ab 0x187c27b87d101ce 0x13525e0c2c91513 0x8d4479824f04ae)) (q (w 0x31ec44a42359726 0x213212bc36506da 0x16bc12b8b1f18f6 0x73462642578b0e) (w 0x1356473890d06cb 0x2136312850b1819 0x38426a88958fe2 0xe6226ac24f046a))) (q (q (w 0x24541b884a7055e 0x1a544c386e70b42 0xd6c070861f0d22 0x16c2ee49158386) (w 0x1a2c48a815702ba 0x187c23e8c1d083e 0x141c0e1835b01c2 0x2e3c555405b8a06)) (q (w 0x424385809d0d46 0x13cc65784a10f2e 0x140402d878309ca 0x54c44f861f08fa) (w 0x1f440e1835b01c2 0x1e5c28a87168bbb 0xe62345c4e509e6 0x16840c980a706e2))))) (q (q (q (q (w 0x1a5c33f86a302ba 0x21c38586710dd2 0xd6c070861f0942 0x1a2c0e987830386) (w 0x43c08c890d010f 0x11f431285dd0cda 0x239c070889f1726 0x13543e881c3049e)) (q (w 0x8d40708895046a 0x329413940a7849e 0x31fc190861505b6 0x11f465743718c6e) (w 0x1a622d0c1530c3e 0x64400c81810cd6 0x1a5c351815d0326 0x2a2425082cb0e16))) (q (q (w 0x140c2d0810f0232 0x38444f861f08fa 0x1f440e1824f06b6 0x2e4c0ce823509aa) (w 0x9ec59e401991ce 0x5741718193003a 0x1c2c34b867f0d46 0x19b408781190942)) (q (w 0x8ec23e86250032 0x29c070889f0c3e 0x1f440e1824f06b6 0x38444a823509aa) (w 0x245a00cc24f046a 0x207c1c887150cfe 0x18b40708b6d180a 0x3002053c11b0592)))) (q (q (q (w 0xb240e18ba70d8a 0x8d656687d08303 0x46c2ed427b8302 0x1c5436b85048723) (w 0x1e4c62c887a89ab 0x1a6619589808b43 0x11f42828bdb0da1 0x1a642d086250c3e)) (q (w 0x7240b8471781c2 0x72607380cd066a 0x72448ac9b71885 0xb8438b81090393) (w 0x3845c9850b01ce 0x135238bc019049e 0x1c5c6198c6f024e 0xa2c06a862508fa))) (q (q (w 0x1a642d085030a0e 0x35600c824f01c2 0x135619a89471961 0x2e4c17080d5122a) (w 0x93c07380e10032 0x1c5e5f5887481ab 0x207c08481250391 0x1a642d082c906ee)) (q (w 0x189400c8b9305c2 0x35412780e701c2 0x7264a388ee81ab 0x24566388c3110e9) (w 0x1034205845d00d1 0x19cc3798683083e 0xd643db89910cca 0x12c4034c28b1866))))))) (q (q (q (q (q (q (w 0x140c2ed81270242 0x93c11d847d0a0e 0x31c451f435981aa 0x198c2a589de88bb) (w 0x191436b875b0d72 0x1a438a870f13ce 0x1a61ed85c513ee 0x207c093812108ba)) (q (w 0xb241bb8cb106b2 0x54c19a89470bde 0x93c30f823b08fa 0x152e06a86250032) (w 0x6434c83590b41 0x176e0e1890686b3 0x25c61d45ef82ae 0x2cc1c784e50b96))) (q (q (w 0x1db40e982c10bce 0x103422d805300c6 0x43c2588c330816 0x1a443798c670bde) (w 0x21ec43887db1322 0x31c448a8c310736 0x18945c9801908fa 0x140c283850b01aa)) (q (w 0x2a322f7c24f06b2 0x14a40ff46838c3e 0x1aac35682230bfe 0x1bd4206805d0ce2) (w 0x1c04383867f1346 0x187c61984a30e16 0xe6c29d889a83ff 0x43c08c81fe8447)))) (q (q (q (w 0x11f42f783db0d06 0x354312824f0476 0x140c28380190446 0x93c1ac839106b2) (w 0xd6c4db41ff81aa 0x1e7c6198b9f06b3 0x19cc1d145ef8592 0x2e7c5dd83b50766)) (q (w 0xd6632283590c3e 0x17bc1eb8a7313ed 0x2e4c30f847d06b2 0x484093879f01aa) (w 0xddc31282c9103e 0x49c0908069049e 0x16841648377103e 0x187c11d847d0d32))) (q (q (w 0x88c06a8625049e 0x1a60ff854b0032 0x2d420280850d3d 0x1db40e982c108f2) (w 0x70c0ae805300c6 0x12cc27b87b906b6 0x1f6c4c886910e1e 0x31c4618887b10e2)) (q (w 0x216053861f08fa 0x12cc053c9910e1d 0x1a4426808507b6 0x2e4c127847d03fe) (w 0x1a606a86250032 0x1e240e685090f0d 0x11f4280850b1732 0xe3c1e940858c3e))))) (q (q (q (q (w 0x1054128825515ce 0x2d623988331686 0x2d41ea80a713ed 0x18ec1648607010a) (w 0x1e642d08591044e 0x125c34c879f0f52 0x6406a824f08fa 0x7fe034854b1726)) (q (w 0xd6663889bf1229 0x14ec31989851169 0x93457343a38656 0x16c38588730cfe) (w 0x1ee43b6835b0942 0x14045cc84f703a6 0x21343ed861f08fa 0x16e2c8863b0c0e))) (q (q (w 0x107460582550bcd 0x1c3c4b184a3075a 0x2d41ea805b0966 0x1644239863b0c0e) (w 0x21ec438895f10d6 0x12b424b83590a8e 0x88c312861f08fa 0x7fc1c8805b8746)) (q (w 0x6406a824f00d2 0x251c45740699726 0x258c24e40d58f46 0x1cac356818a83ff) (w 0x7fc08781190ce2 0xecc294894b03f6 0x38430f847d16d2 0x7fa0c5c3db0c52)))) (q (q (q (w 0x268c13a41ff8766 0x192436183bb0447 0x7d42948c4f05d2 0x12da126c2c90c3e) (w 0x181454d435993f6 0x268c33084b28747 0x1016312891b1232 0x187c0fa83b3131d)) (q (w 0x14264c684a0893b 0xf7610c83dd1461 0x18f4513863310e9 0x16864ac886a8a97) (w 0x160c47545ef90ea 0x160c43d46618aee 0x1adc111468390e6 0x7d429a87270e3e))) (q (q (w 0xcfa111c2c90a52 0xecc54a433f9236 0x216450383bc8a6b 0x86c38943bd8806) (w 0x1a7e422887b154e 0x1aae11b80bd0639 0x127624e85ff1329 0x1ab6070861f1919)) (q (w 0x25ec34b823d02b1 0x244c50183590e2a 0x187c23e811b0592 0x3124489435981c2) (w 0x56413b868e8d73 0x25ec0f7823d094e 0x280c1be837f060e 0x46c16486ad05a6)))))) (q (q (q (q (q (w 0x38430f862508fa 0x7d41d9849c84ef 0x9dc1ac42d38c3e 0x312449242778c4a) (w 0x12762728c6286b3 0x207a253c39d1865 0x1d3a356c50b0702 0x1c2c383867f0e46)) (q (w 0x1ede30f8b888e9f 0x23b43edc3b31729 0x241e2e5855e903f 0x214248ac6450cc5) (w 0x179a4bdc86112d2 0x49435649858b96 0x263611888a08d5b 0x15024fdc2c90d59))) (q (q (w 0x11a2501c3c5041a 0x27c2103c3c5040e 0x9d21e2c96308fa 0x1c8435a869b0b46) (w 0x14a430d86d10da6 0x1fc2234c2c903ea 0x22c0444a2785d6 0x18344f240898326)) (q (w 0x21e2045c5af1536 0x3c375487988e6 0xb8a4f2c0130012 0x15bc16946c58d8a) (w 0xfae1f58906951b 0x276a483c2c10bd1 0x11844c249db877e 0x2a561ea8bfe930b)))) (q (q (q (w 0xaac38785e90966 0x39c1ad86c71322 0x1f4428581bd06f6 0x7d427b84730fe2) (w 0x26fc43188e705d6 0x2cf6312847d092e 0x1d2427b8109195d 0x16de41385b718fe)) (q (w 0x177c27984e5161d 0x9ec239887d0b6e 0x38442687f111ce 0x11f44ac88630676) (w 0x16de59e81530c36 0x23bc250835b0525 0x1d264df88b68527 0x15e445b45b78b6e))) (q (q (w 0x25644794b0f8aee 0x2c3c3a48b0f0b6e 0x1d262e58ba08b6f 0x18ea2f0c29d0bc1) (w 0x1cec0114b3d8c66 0xb3433f87230fda 0x1284284870b0e0e 0x14a44ca83b90776)) (q (w 0x38423e861f03ea 0x38414940238ad6 0x22b40fa8beb0f32 0x187c23e8b3d0b1e) (w 0x1fb62348c468527 0x1e8c5b4c3770ad6 0x15ac43a4b898f26 0x1284284874f0592))))) (q (q (q (q (w 0x1fb2284c1f50c3e 0x2da4435474f86ee 0x242a5c7c8ad115e 0x3a450b856b0446) (w 0x19642d5850901ce 0x257462345098c3e 0x23541648377174e 0x181428488eb10e6)) (q (w 0xa4c5c7858f0c76 0xa4e31285b708fa 0x2ea2284c58f1679 0x11341d68b9902d6) (w 0x16ac5ff81290576 0x11cc19b86050cb2 0x142442b897b0c76 0x163c30d856b0a52))) (q (q (w 0xa4c428885910b6 0x5ae2db847d092e 0x1c8c149c56b18c9 0xb8c14a86c90b56) (w 0x177a5c9c61f03ea 0xa9c2f04b958b9e 0xe7448c8022854f 0x14a417189950d86)) (q (w 0xd4c23e81f50ad6 0x1e6407086250c3e 0x163c19688ad115e 0x16dc319863b0c7e) (w 0x27c43e4439d82d6 0xb9436584f70e12 0x11f443a88df0592 0x242a172c1f50c3e)))) (q (q (q (w 0x15ac5c980e70e9e 0xb9665c847d05ca 0x13dc36883c50f8d 0x21cc46e8377188e) (w 0x18ec30282e511d6 0xe7465c8b8f0b1e 0x5ac1a985b70c3e 0xb96284885082d7)) (q (w 0x7441cecb590251 0x49464f86d4878b 0xf143ec850b146e 0x86c42b897b066e) (w 0x214442d82e51096 0x8a0b5c5b702d6 0x8e23e89910e1e 0x47c1f0864509ad))) (q (q (w 0xd6c0de87b70966 0x13dc3f887d10a16 0xeec1dc802305d6 0x11f44c889950e1e) (w 0x7d430f889f120a 0x333447385290ad6 0x16dc47e868911ce 0x5ae0b5886311e6)) (q (w 0x2a6a172c2830bd1 0x16bc30286070512 0x70c3e242898b06 0x1426144863a89af) (w 0x17860b585b78b06 0x2c5410782e50a7d 0x16bc32c84eb0c1a 0xa0c29f42e58b0a)))))))))) (q (q (q (w 0x112c19d420f841e 0xdbc1618343170a 0x175427b828508a6 0x183430a852d1536) (w 0x177c150820f0c0e 0x16bc473887908e6 0x1784107c8b70b0a 0x2e543cb433b82d6)) (q (w 0xdb427e84eb162a 0x161441385af05ca 0xdb644587f085cb 0x21f417289f30fa1) (w 0x22dc0b5847d0676 0x12720b5c5e110c6 0x1f5c0e88b5909e6 0x20bc19b89fb05cb))) (q (q (w 0x25a431d86210c66 0x20d441d858f105a 0x1f1a0b5c16b108e 0x1e8a19dc7c918a2) (w 0x142c05b45e18e2e 0x1bcc38780590966 0x17841ed894b03fe 0xecc0708b3d0aee)) (q (w 0xbfc23e856f05a6 0x2c1413940b78c4a 0x27fa30ac60d0c9a 0x1c5e49686458386) (w 0x1e8463c806711aa 0x2de30f80b717d6 0x12e42598119124d 0x1d3e44e862508fa)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1391855794901880760644471231527439391342803314363532880884645738102788),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,74959636293042663672438869),(13,10920940888539839766533),(17,160630393045869959259582211348180720885780),(19,130868728892618215167950853),(20,7674638256168252850309),(24,125355601207437),(29,108203214755541699262603271),(30,107598678076773038438522948),(31,11437301115362016935943),(37,1035941177416278159),(38,828754151395762311),(42,89464348038143194538647559),(44,812120101089538250969568321543),(45,2821383216933668646391956961831210289664827412),(52,6235476935654840655957),(54,52292277418492987725455495),(57,74960079298627209158893620),(66,2687546083953105488763144491983486531479470100),(67,12706374328357345001114407768147095094263393242791540921876486),(68,386578382675321619935310031556661039235089),(69,56497321867245873553575525976501821522),(80,4503234736435614099234905578946695),(83,12654862798066708553748),(88,1396146123605008409),(90,42041724001884935372369450474998800553),(91,2821383228899195297664560422033523236430848041),(93,129660319644891343849947155),(99,5111776354931606614421562975297691),(106,9187514469537230159896),(107,14942159953224739758086),(122,689132662241525788),(131,954862087519248519),(134,11437512784544503373843),(148,1139534414608760884),(149,614086268352119002818116001864),(166,963870386419859607),(167,1121500773102297223),(168,963870386419851397),(181,626470504300618720163920519240),(192,3210116305033915244569),(193,968373436358566035),(197,1159778963442052344263747705768728910748778521),(199,96716353181625850207100949),(203,4888600521324470866560491344502919),(211,62871189992352237745176712),(213,103366442524835),(216,4503148070659668846165739286274198),(228,9335173990523249164316),(231,828749752879423623),(238,262470492037476332793527459884),(239,136905372655785),(240,8892393620598848618670),(241,8707908163813708038344),(252,11363716822490753155117),(254,10773132750418941878276),(255,15385039469420347015241),(259,1040457421494231173),(260,828761848849604741),(263,626472622171580594567855276104),(264,1026915284316102788),(267,32702415028987521927355516847590045967915260461060),(270,9335137996364538290321),(271,1396172513025081391),(272,2109625641027444646747068654862343),(273,2353026940507951205470604561293316),(275,136905372401833),(281,819750800968704134),(282,16980574236),(283,1035923583082487942),(284,1035927981732978822),(291,1551071085004558749997048188429268604529658762353787306006),(293,2150098843603716468584700197396484),(294,257522661737839312978049310740),(295,761165517469425716),(297,23112682190466232844422253422806894451038830706841),(299,76473450452706948768088221),(305,5030634338930770580604913735426201),(306,886396201694690895436865437737),(309,1032472521387962221729939890201),(311,11363649245956354228265),(312,25692367197708000082165768),(313,102266259734690),(314,59488956659663841706005026728650768388),(315,2150183032594512288820264220041241),(316,8301863596116719902868),(317,76473708067545755754602521),(319,1139536065150615580),(323,1139511872942645421),(324,76473745681695617137934504),(325,548888),(329,107598678076772488547999780),(330,42041906553441638036667007117381894164),(331,11363649242107258052628),(333,9224480048822248685746),(339,1085497268139057319),(349,2353026940507877405001654930653252),(354,103367511418528140333039686),(361,2109620689267213718255721400049684),(367,19275915527383199544317861489042161672),(369,1387141674136010772),(370,76472860030774358944579614),(373,1139547055837478936),(374,136902688039081),(377,255041945365640240355707396116),(384,1396149973036613654),(388,2810177),(389,2231322579063310946018978504687638),(395,855785096552431766),(399,9076653869361651949718),(412,1116994424628510761),(413,4665518756649742610510992921403420),(414,12581143384562709635110),(415,1022574140041488761575365337126),(416,126035017979635242799349786),(420,124825059259460919809728537),(422,136904768413877),(423,1108009767241474203),(428,2089306092920198452017740214599688),(431,11363433064927097757716),(434,1117025213839827101),(435,8449437548707872874653),(438,614066016335459865459603972116),(440,4888635188480499354405059534512278),(441,93696104915636158038458375),(444,119989097627488584571437060),(451,67102098387169056237207694),(452,12819284126),(453,32702415023542671729326757736682564768141433520132),(454,1035950524204638342),(455,9335137996365679403184),(456,26599578147826875758747668),(458,10367538578423382589448),(461,1491011),(462,76472860030780956485083188),(464,170427993604118),(465,1139546511585878204),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(475,1121497474500206646),(478,4624835079482595324678381412712489),(481,7859249834636969386117),(482,76472860030780956417925172),(486,954875284611965060),(487,1026932878649892996),(488,1026937276696404100),(489,1026937276964839556),(494,1785067471473855427935320284512263),(496,2150190460839210870385628521054212),(498,12027664488512367419398),(499,2150187984958800258232302042628102),(501,8892375605649040023718),(504,8449622213886123122823),(507,999917328669024391),(510,963883583378350214),(511,1035941177416278150),(512,1035945575865442438),(514,68623504908037309383305790953674416169),(519,89464347903039054343864345),(520,812120101089506725772176728089),(524,614087478384833341559663698071),(527,15053020595190753755202),(529,923326993851793540),(530,932334193106534532),(532,986377388634980484),(533,119860593524899),(536,9187528004530670469273),(546,13208332683068297371689),(547,7261652348470038079605539724869670),(549,1085491220153835665),(558,136900540309606),(564,770030140307300700825265283113),(578,12618036865012607426579),(579,76473450466229846103720136),(586,981902380739747986),(590,9335065924476580724776),(591,1531272257522401300),(595,262470492295739760873408970758),(602,12617996333166656798742),(605,232759326963731751916120752136),(609,122060220711062),(612,1013428127551529110),(618,136900540309576),(619,123155771564057),(622,16913490106),(642,1396180759362314262),(644,76473745654669071571386536),(653,123160269275294),(661,15302434965),(663,15436906723),(666,344396995914302216648169711273231369519177),(669,136905372393641),(677,1121523862912942134),(678,886400735498763035597200875593),(679,10921089541962830520358),(683,262463237744567271133242507268),(687,1071984270166769830),(689,76473450452694305189732505),(698,138553096519884),(702,136904701452472),(704,69822882502625414171885704),(716,10920940921525658525704),(720,1121523313022664758),(721,881448370657337264749968433157),(722,17613609726801645310645872814238875652),(723,74357129229043508522041494),(724,31133566489239492303028265),(726,200118431744044),(730,626473226634503924777362038946),(731,9335174030110768922792),(733,55617266207344130883035289),(734,76473671863186975331123381),(735,1135039063399170220),(736,1135037413527748780),(738,292185285143085369020371296318),(740,1648378493358686254),(745,131957436039342),(746,131407076245678),(749,9335065911272373755929),(750,23112760238980071990944531153274453261093597257753),(752,1121522757897994264),(757,1396180210076278806),(759,1121496369619075126),(761,2352977417162469306897847113949204),(762,8560320698775009263749),(769,130568490055422470280331314),(776,7010591510957722427527),(778,5132071149981424160061995609325730),(802,12581075790981719293960),(804,257522057164172478927826354196),(808,131407076188334),(815,139103657238630),(816,1121528814003601508),(818,1751936540138848260),(819,105015844151461),(820,1769950938648330244),(821,1787965337157812228),(822,2393557092557860909331686183059476),(823,126033542186047456325828627),(824,1823994134176776196),(825,1842008532686258180),(826,7748447747163028619411),(827,1878049428829929492),(828,255044061096568090691153240086),(829,3514653),(830,124826092160020613624643610),(831,3547445),(832,15348087403687419478024),(833,1121524412534521910),(835,3350797),(836,136354877857879),(837,9335169526510872952991),(838,3209981195945246973981),(842,3514649),(843,3547417),(844,16711606441),(845,3481959),(846,3416349),(847,326701315588841065662714731759269378048062),(848,40047699464041620919487005549399392406),(849,3547421),(850,3383583),(851,3514655),(852,1400666216913584157),(853,40878426280212252357081494363776901254),(854,35666558697448434051727391),(857,1337603178216423456),(858,3481897),(859,3547433),(860,2393557092557860909327837691019272),(861,1783483730447679532),(862,1819512527466643500),(863,5866771764703707332743),(864,3219821),(866,1265544484197007380),(867,18740564052032768300023828),(870,886400735498763035597402202185),(871,328070751717274008094890444390014359609417),(875,3547447),(876,74357461301979076927676551),(877,756685010740740136),(878,1026900988382969956),(881,136903627448473),(884,3547457),(885,900800198816596040),(886,12544240880419002884121),(888,954843394345042004),(890,3481929),(891,2941257),(892,138548264091780),(893,14610298737421724516418),(894,131951194325124),(895,963850593599782998),(897,84628054391824420939399176),(898,9187491976835109216406),(900,3514709),(902,136354543026333),(905,17282053251296826546188019068156821526),(907,2352977417767780847995695963209736),(908,819735405523927094),(909,1035908187637710950),(910,684627416702812184),(912,3416421),(913,3481957),(914,257522057164262568514707554340),(916,31133566412661804285370376),(918,15643230826159879274527),(919,1013428127618302111),(923,123155101302916),(928,810728206269186100),(929,828750302635278469),(930,16979419164),(931,657604719426961424),(932,74357830281905344559571145),(933,31133566489239492302766102),(934,963883583378350231),(935,465523892044422736226049855405268041670674),(936,8892371098750474723463),(937,138548934582325),(938,3383679),(939,419247152002633912475140212974033521770502),(940,1121497474365988916),(946,1121518367436087446),(947,8892362091552025682056),(951,136905372655817),(952,68915560935102388437680265),(959,8892393607403165581487),(965,815235655193903188),(970,824258248953725061),(971,136354073264332),(979,63475357754257671850197139),(984,968391031162069127),(989,564561413225786108994502443156),(990,8892362091551219982469),(998,17614319630945720442027993338986151940),(1005,2190757759251544668354817846485012),(1006,2352977417163207235203741757112328),(1007,711649014467035166),(1014,2393581855892634949342602126073897),(1018,626470505961001382714893738146),(1020,13208364209366676987945),(1021,100616253898804),(1022,26297272851911974570049567),(1024,1116993323170717828),(1025,9187514494832574906515),(1026,103366404595866019574505497),(1027,8560329705973257527462),(1028,126033763704625420093005844),(1030,1022571721747150195846537592854),(1032,287233222680611878381157646344),(1034,75264044810566526567694486),(1035,22655327296302035619672720961898877353838273699860),(1036,1026937826452086931),(1038,9335097462319832539309),(1039,37885188645057900852503848657112080404),(1040,616563056637840618469367021703),(1042,107598235332395619655786537),(1044,900803498021822473),(1049,8892344063958369771656),(1057,126034796794362138660061261),(1062,3247018816871787077652),(1063,3802616015640132807290410403423033117676830745),(1071,8892371098750475092164),(1075,8560320691627848442054),(1076,15385107023414757572628),(1084,9335137994716411928752),(1089,7859141737249454235781),(1091,1026940575633997924),(1092,8892362086054467592393),(1093,35062058772539289297477652),(1095,846777897163571333),(1096,1062977070777794597),(1097,26599504284276740992450580),(1098,74959230383598902718963732),(1099,26599504284276740992434184),(1100,1139511323186667673),(1102,2150158273491421285300415744196626),(1104,136349240836228),(1106,626473526762809314453939830934),(1113,139104999022653),(1122,74357498236005667501957255),(1130,139103522553884),(1137,76472860026225124148715541),(1143,139101643276316),(1148,139104328884252),(1153,16980508700),(1155,8892393620597372166289),(1157,139100435169308),(1161,103367511432038939215175702),(1162,14093843957549575659582),(1163,11363577188362450542617),(1164,3383639),(1165,3383607),(1166,217896187293743957622208512008),(1167,292180448775575486367304720406),(1168,1062975419631083653),(1169,84628017489329074735357972),(1170,103366958002694580072947734),(1172,131956026753228),(1173,11437373172956055117855),(1174,12544308435513730736148),(1175,75264118773201901591314632),(1176,250090487513794652301120938009),(1177,10330559503190271901704),(1178,959382182840926341),(1179,11363716796102272589849),(1180,1387154318519672857),(1181,18278994567683620697074100195293585430),(1182,130306355789908),(1183,1121531562716209321),(1184,8301863582922177691784),(1185,136904768397465),(1186,136902688047273),(1187,136902687924377),(1188,810732050398478376),(1190,5132063705111855466241657867018263),(1191,1391646373744869408),(1192,5132063716900431873615670061244548),(1193,33068542322030613306058537814301753364),(1194,101716973527080),(1195,136905708331209),(1196,16711999689),(1197,255046176716752421241219235862),(1198,2548021),(1199,9187307311105692991542),(1200,139104865755164),(1201,3416405),(1202,1049422282772512792),(1203,9335137996365948010692),(1204,136905372541112),(1205,101715093651496),(1206,1013428127148531847),(1207,136902688022697),(1208,62870636653085369849487502),(1209,833251703238492188),(1210,131957435981998),(1211,1112492474403037332),(1212,67101249760377172994998414),(1214,16711868600),(1215,109963511513160),(1216,16711614647),(1217,846777897163399315),(1218,8892375605649040023728),(1219,3416373),(1220,101716168220726),(1221,2821372337869551083295031648471874688030859414),(1222,9150625492690382504068),(1223,2352977417163207235219136799080468),(1224,15384980920975722192916),(1225,2924885),(1226,19275915559573569796066474858350149652),(1227,571989053461507392895953584260),(1228,9334881264245931221140),(1229,7010591510958125162646),(1230,74959009081217363250683959),(1231,10330573013989154013204),(1232,1013428126947205270),(1233,3383655),(1234,8781695141208258961583),(1235,9335137999664684245200),(1236,68009493773203470409785497),(1237,107900983300638041969311782),(1238,1130538760830238870),(1239,123157718704168),(1240,1121500773102297238),(1241,8892402627796627202245),(1242,1013424278723928224),(1243,1139534410983637016),(1244,9335137996364538290345),(1245,7932928714643804045462),(1246,968375085894385718),(1247,16712007911),(1248,9187433413538822389784),(1249,1121498015665127448),(1250,170427993702438),(1251,2531625),(1252,8560320698775009566884),(1253,9076816018191838306482),(1254,11363716812595618291732),(1255,7859209291242790887558),(1256,6789217058628868120709),(1257,16980574413),(1258,1139514621721690274),(1259,626472015790006741604309942295),(1260,1121499673590669476),(1261,9335097462319832735945),(1262,11437512784544503603238),(1263,170427993727014),(1264,74355727132377067843403924),(1265,9224412492627606724791),(1266,981897982156275784),(1267,3514711),(1268,2810167),(1269,8892393616748611764393),(1270,200118431744037),(1271,102762974757773327792111636),(1274,11437661434118532382758),(1275,103366625961301253502320695),(1276,76171219038349435975893196),(1277,35666558697448434051751967),(1278,3514697),(1280,9187509989583680348329),(1281,8560320698774204096645),(1282,812119194395110487953636663321),(1283,8412616116498780954676),(1284,8412616117598292582454),(1285,846777897297813668),(1286,41210571104068828448885010119166992533),(1287,1121496924677243028),(1288,851279847053607069),(1289,16644841629),(1290,7379400237759766667285),(1291,139103656787996),(1292,1121499673590669445),(1293,828761849185280148),(1294,846777347407683732),(1295,26599504225741491178561561),(1296,16712007895),(1297,102765963206874462404886548),(1298,93695551328666361425813529),(1299,1139547049998663704),(1300,26598397344524330000916488),(1301,2352977417767780825491991947321364),(1302,2109588490735310590562870363340808),(1303,26297272838392927807021076),(1304,217903744076384856869003640854),(1305,15975263202941212065817),(1306,287228688618555550912372457492),(1307,1396163716931960863),(1308,72845455256526777146785932),(1309,8892393620597372477639),(1310,1121524414547656776),(1311,136904768299161),(1312,1108007568553975958),(1313,7416419872882147139732),(1314,93998336303003415255498774),(1315,1085491219684516000),(1316,1121531562716209305),(1317,7896161325634938413108),(1318,11474397264393022095380),(1319,1044961022799618212),(1320,1121522214787014809),(1321,2353026940507877404979661744947236),(1322,118211795779732),(1323,122060220211335),(1324,11437512798288868728851),(1325,89464347903039054343880729),(1326,945894392933638166542572634174),(1327,1040455223679312073),(1328,6715317487940734992405),(1329,7822122132367738052740),(1330,2150128559605231334346751075393563),(1331,136905372786872),(1332,12819210398),(1333,1121523316177813670),(1334,9076811512392852299974),(1335,1108009218089869510),(1336,1117010917370028164),(1337,12654988900505743933460),(1338,292188911588502819581324345364),(1339,900799093062967305),(1340,138552827691103),(1341,102762421305909871135719444),(1342,1121522215726686392),(1343,609126650177158998776142250116),(1344,74960337620641672521244806),(1345,13208332683068834390054),(1346,33551491928950896100589612),(1347,108203214755541698256355366),(1348,626472621580649722779043012658),(1349,8892402629997261234321),(1350,250090487439994165207266304020),(1351,6789217068524942598277),(1352,1108007568822427798),(1353,136904701681848),(1354,71637415128354257066598471),(1355,124828933210833736237334566),(1356,846777897163235461),(1357,1139548160853319868),(1358,1112516666678870180),(1359,9076843046387410083975),(1360,959382182505652377),(1361,1022420481855627428),(1362,17282053251296826546201529867038933014),(1363,1080963976730959895),(1364,67102393539577835217404049),(1365,68010268423848631332905102),(1366,8449437547608159715461),(1367,35667038344320649416744982),(1368,9076626847213997645974),(1369,1085497268072390852),(1370,108203214782563847118823462),(1371,8523251547150365401238),(1372,131951059410985),(1373,9076816013242291151026),(1374,67102172214685994126139542),(1375,7010591510958259429526),(1376,3246874675845187969032),(1377,9335137999663073304752),(1378,1080961229026295973),(1379,1026918033095172228),(1380,6494006103054195196039),(1381,103367511432038389325045782),(1382,16980574365),(1383,8892375604550803497161),(1384,9076870068535266418886),(1385,846786653983331405525146026057),(1386,1135007172259405847),(1387,1130533264211607716),(1388,8486322015906839584791),(1389,1135032463845400645),(1390,1108007568553951367),(1391,886400735277397602011667947561),(1392,7674777890300112208007),(1393,9150553446643297149060),(1394,1013429776952729733),(1395,9335137994716478775460),(1396,10330573045875393896456),(1397,1819512527466668073),(1398,67101913924231918769062030),(1399,7261870196598804012851694345314342),(1400,108312969494662),(1401,84628054328766330044620820),(1402,76473671809121789301661864),(1403,262463237744553761983627837444),(1404,10367538570177045381128),(1405,74356870862035935812698271),(1406,13134604256868827963460),(1407,72845418376549429549342860),(1408,65894390187793823386845316),(1409,1071983720276615337),(1410,74357830281905344559374511),(1411,981902380337037398),(1412,8412679160296561352741),(1413,89464348038150891455676424),(1414,122060219670551),(1415,132506789404744),(1416,8560329699926614810760),(1417,14094388899703167893566),(1419,1535774205734699037),(1420,125357748953220),(1421,8412674679794329354372),(1422,1319590975911280644),(1423,1139543212245352635),(1424,75264044833085625088704680),(1425,76473782548131927001776290),(1426,68916815457832183499653268),(1427,2941239),(1428,13245293703768039637030),(1429,257510268735388608101024530440),(1430,16712081639),(1431,15385107033861393260612),(1432,15827450544176243048456),(1433,11474018942780788867080),(1434,609136625549340423124380074134),(1435,108202698242201285109932073),(1436,72845455265533976401526924),(1437,999917328065290393),(1438,16712007863),(1439,609136625549358428175966994566),(1440,75564874335441879278198931),(1441,1044949476249747589),(1442,70126110207823587592184006),(1443,1860020734655774742),(1444,1396198901773951014),(1445,999917328266616967),(1446,8523395679379461947524),(1447,72845455265533977341075596),(1448,64382089111547529435299997),(1449,11437512780695877181465),(1450,138555311210687),(1451,1013431975842226336),(1452,1013423729102028959),(1453,7674638256168252801039),(1454,9150598493086273863839),(1455,619044376919506660841263349906),(1456,4300366066397728973297321344311428),(1457,1026929028479910053),(1458,564556275180358766082282168468),(1459,74960079298653597437960247),(1460,35667112162821040121487401),(1461,609136020496080754009288392838),(1462,232759326963799318555384815636),(1463,828750302635262087),(1464,68915560935102388437680260),(1465,8892375604550803300525),(1466,124825944730198057176080406),(1467,1062977070912282788),(1468,1121531563320582328),(1469,52896666541324006669254792),(1470,1108003720128938134),(1471,103366958029716727928627222),(1472,123159933731020),(1473,103366958029716727928528918),(1474,609136019573626447386241253544),(1475,160630559239959010684460686724348699263001),(1476,4665404864957719107795530335723544),(1477,6678405983748827086872),(1478,255046176716743414041964478484),(1479,4665518769950804457959000914698281),(1480,1035925232349929606),(1482,8892393620597372477615),(1483,262470492037476332790507159556),(1484,1085491220154228896),(1485,122060220588179),(1486,136905708314825),(1489,131407076245681),(1490,70126147164355531113824388),(1491,1387155418031472669),(1492,8892375602350102446216),(1493,7416419872881677353108),(1494,1031441426750709908),(1495,5132046386948918436923737523142832),(1496,1013431975841890449),(1497,2924853),(1498,1108003719927685270),(1499,93091568209844249846685716),(1500,26297272838392927807053849),(1502,11437512780696078508057),(1503,117112082899092),(1504,626472621580649722779043029045),(1505,16711999717),(1506,7416419880578728534151),(1507,108506147186711909504696388),(1508,1013431975908991121),(1509,1121518367436087431),(1510,74356870835014338048475289),(1511,9335137996365948010660),(1512,574473397570472581674774593668),(1513,86441664338046867067813905),(1515,71335183677961894706487477),(1516,9335174030110970650805),(1518,7932955736241568268438),(1519,1013428127551135879),(1520,1121531563320352952),(1521,10920940888539705516040),(1522,8892344063956423540889),(1523,8560118009301034123397),(1524,887310291930628229),(1525,16711606425),(1526,7822320299543273734169),(1527,136904768413849),(1528,999917329071923353),(1529,11806195463339110563857),(1530,1117009261793714201),(1531,7416419872882147139734),(1532,954848886466486293),(1533,9076622342514455814294),(1534,1135024768070254681),(1535,71637415128354257066598598),(1537,981901280825409620),(1538,103367511432038389324652566),(1539,9335137994716478873769),(1540,549710364806472495737670254724),(1541,72241878047169870420320452),(1543,103915929854108),(1544,1040457421293019305),(1545,981897982155882520),(1546,959366236768223379),(1547,16711606453),(1548,136903627546777),(1549,1121531563320213673),(1551,70126147164364328548991125),(1552,9076766473646994022553),(1553,881448370657337264749968695332),(1554,8892402627796626956457),(1555,824258248953766021),(1556,138555176714409),(1557,609136625549358436973267959942),(1558,84628054184646193696636945),(1559,8449433044008532385925),(1560,136904768413865),(1562,136904768397481),(1563,11437373172956055117849),(1564,169878237913126),(1566,74355690216367624021074070),(1567,89464348029142593159110664),(1568,17282053251296826546188019068156821535),(1569,1008905282778734613),(1570,828750302635253896),(1571,93696104915640006664953897),(1573,136904567234744),(1575,89767022214937607485693993),(1577,1035947774888738918),(1578,11400556238304780255240),(1579,954875284611965077),(1580,136905372278937),(1581,107598678058756990325727277),(1582,8892344063958235553945),(1583,881444743842984925567394422825),(1584,8783305932520772082984367411355686),(1588,8892344063958369771673),(1589,9335137996365947764900),(1590,136905372377257),(1591,846786653429897554816993255431),(1593,101167217795220),(1594,68010268613003114619043856),(1595,810733705034899477),(1597,1085469776657326242),(1598,1031427681043259561),(1599,860288145685758111),(1600,9335128965523971645602),(1601,8892402623947866505385),(1602,9335065931073784709160),(1603,981897982156128310),(1604,8523224525002711048342),(1605,1116993323573371012),(1607,5131917626676062516850938336239766),(1608,8523220020303169265814),(1609,1008906932516479108),(1610,6789226074075533926550),(1611,7822243731756700311687),(1612,1116978479696093205),(1613,1008892088639201301),(1614,5829873772402676318229),(1616,136904701313193),(1617,9187564041573220778008),(1618,74357830281905344559308966),(1619,93998336330025563111202838),(1620,136904567087273),(1621,1117016417277452433),(1622,72845197051657589062140040),(1623,614065413200846251236474372118),(1624,1121506270727446600),(1625,116561655931012),(1626,5132046385739881878291821473505412),(1627,626466878297995236099029745817),(1630,287228688692356057799315398681),(1631,76472970819287804299911189),(1632,11474397279788332630036),(1633,56826302738953897734586516),(1634,1265575820882534422),(1638,9335169517705383813141),(1640,139104865755342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2671198,get4 s2671198 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2671198 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb43dbcb2d11bd 0x15bc312887106ee 0x26fc3678a168fdb 0xb4c07386250c3e) (w 0xcea367c47d0ade 0x1b3c2bb833b89ee 0xb4c07380b70fda 0xb4e0b5847d0ade)) (q (w 0x10143618ba711a9 0x159c33086cf87b6 0x1b3a3f6c2c908fa 0x1fb44df88eb0ada) (w 0x2dc16988730592 0x216a05bc16b08fa 0x21642b78b2d077a 0x78a05bc16b016e))) (q (q (w 0x160c2d78a9b0c1a 0xb4e2c1863a83c7 0x62a05bc5b7016d 0x2cb441f418b8ad2) (w 0xbfc5f5878f0316 0x1404292418b9062 0x102c25981d108b6 0x1ff4379870f0fae)) (q (w 0x20fc2b483db03fe 0x24c43c7883b165a 0x62c417862d0592 0x62e416847d0766) (w 0x2dc0c585b71079 0x39c11a40b782d6 0x239a0c5c47d151a 0x171c2a641ff816e)))) (q (q (q (w 0x15c402c88fd0eae 0x150c29f83ad0ace 0x1bd41af82e303da 0x1c04383867f1346) (w 0x39c1ad84a10e16 0x13dc31285ff0fa2 0x11f454d860d1512 0x16bc30f889f120a)) (q (w 0x7fa02cc18b11e6 0x15c45bb435f89ee 0x15b41ed838a877b 0x7cc4d183bd11fa) (w 0xa5438081ed03de 0x12842ff82cd0596 0x241423e8a890caa 0x23cc2d7861f113e))) (q (q (w 0x1f4407380590316 0x7fc1af862510c6 0x1660b580b7108e 0x21ea05bc9591155) (w 0x62e3d4816b97d6 0x9320f7c05911c9 0x2da40c541ff8ad6 0x255c45a424d91f6)) (q (w 0x8c12642cb8c5e 0x8e312889b11f6 0x23c20f7c4f703dd 0x8e02c82cb0046) (w 0x8c07381ef0f9d 0x8e02c884500b2 0x7be196813302e9 0x16e421d88910529))))) (q (q (q (q (w 0x264436842958c3e 0x2e74319887a8597 0x9de298890104ee 0x2e746258633066d) (w 0x9de13b88b486bf 0x23ec1bb82cb188d 0x26fc312847d0316 0x8c45a82770b12)) (q (w 0x2d6424e427780b2 0x20bc4fd87d703a2 0xd7c3028633052a 0x20d441d8589173a) (w 0x1894011847d04ee 0x8c07389028047 0x27a425b402380b2 0x8c02c886084ef))) (q (q (w 0xa5607388f88047 0x2b4a1c5c6b70a9d 0xd0c1b7449d8c52 0x15361178c3c86df) (w 0x11f45468bc311e1 0x1ea403387168b73 0x2e9a32ac61f0f9e 0xf6c16484050d86)) (q (w 0x23ec3e7887b0ada 0xb245d3440588fa 0x19545f584048d9f 0xa5447285b909ee) (w 0x8c430884511ca 0x164486429580b2 0x18dc2a64059852a 0x3242708494880b)))) (q (q (q (w 0xb6c4f183510193 0xf7609383dc89c3 0x32222a6c2d5185d 0x15e41f545b98646) (w 0x19562b5882487d7 0x26a2379c62d14b1 0x189c282470f8652 0x1c5e31b8b048a0b)) (q (w 0x1b323a4c5790e91 0x15bc62f46cd8c52 0x1fb631a8b348eaf 0x311a2d3c6390b4d) (w 0x186c2d147fd8c56 0x7e630e81f88b47 0x32da412c62d18dd 0xcbc2b14891865e))) (q (q (w 0x6ae0d58cc28ac7 0xf9a481c4cf16d9 0x134c13543e7873e 0x22761cf889c84d7) (w 0x4aa050c00b0141 0xe7c1f0412b865e 0xf86089891e873f 0x1712093c1270441)) (q (w 0x160c24342218c46 0x171631686ac890f 0x2782356c62513f5 0x21e45d7491f98e6) (w 0x19b6267866c924f 0x28aa498c61b1329 0x186c15d494b899e 0x88e2b582228577)))))) (q (q (q (q (q (w 0x1a821acc4d106b1 0x7d413a46a18af6 0x255e2138a0c84eb 0x1b2366c5690d99) (w 0xecc2d4406d8396 0x25ee30e8c4e8b53 0x11a2050c4270141 0x187411144698ad6)) (q (w 0x255e07989568447 0xe6205ac5930169 0x19c3814995837a 0x26a6199863e8e07) (w 0xc6a4f0c3b314f5 0x82c0828c7f017a 0xc9c5058a1905ee 0x2ac24f1c2d50c66))) (q (q (w 0x305c14a49e98212 0xdac079897693e3 0x19c08d835893e7 0x2de4303848693f7) (w 0x11f419e89e0890f 0x27fe1ba8c40867b 0x414133800b0d55 0xc9c50c82f71642)) (q (w 0x2355c2d50c66 0xeec1dc8919058a 0xf5408781190e02 0x2ffc51a84a10576) (w 0x11f424b86590b56 0x6294861b0c4a 0x139432b8b95190d 0x18142da800113aa)))) (q (q (q (w 0xb842c784730c76 0x1ee40e187ff0736 0x15ac43d887309ee 0x2f5c54d400190e6) (w 0x181c43d82c58b5e 0x16245ce8c4b0c0a 0x25a443d40018002 0x21d443880011386)) (q (w 0x6170886b0b42 0x140c48d803f07cd 0x240c22183b90d1e 0x70c5dc8cbd1246) (w 0xfe30d811b06ee 0x86c30d8cc10601 0xddc23e88df11ba 0xfc3e443e78236))) (q (q (w 0x31d201fc8f711d6 0x6e40e381c30a02 0x1a544f3892316fe 0xfc10d83010daa) (w 0x46c1bb83e709ee 0x177c1508272807f 0x8741b58b1f0bd2 0x1de43e285af08ee)) (q (w 0x248c0e381c311ca 0x86c18086d50d2a 0x46c1bb88df1026 0x11d420d43e78b12) (w 0x70c02983d50ec2 0x248c0ac8805038e 0xc0436a869513ce 0x13dc16288fb0436))))) (q (q (q (q (w 0x2e7462586050c0e 0x256401f858907ce 0x408d837708fa 0x246c2f58a34807f) (w 0x23bc0e189230d1e 0xddc23e811b007e 0x171c57b403f8002 0xe6455a85a318b6)) (q (w 0x1ba44d1833f0e46 0x1c2c3808707056a 0x6e40e984a10ebe 0x1e242728c1316b2) (w 0x1e9431281250242 0x49c294861b0436 0x5661bb847d0ad6 0xf544b18a230829))) (q (q (w 0x56418087130da2 0x18ec23986050b6a 0x1e8430d856b0f3e 0x1e341bb839b08fa) (w 0x163c4a187a30436 0x27c4000803f12b2 0xa542c78bd9052a 0xcfe0e88b5882b3)) (q (w 0x1b5c51b87ef1252 0x11f430d84a10e16 0x13cc47d88f10436 0xf9e3d488e509ca) (w 0xf9c2c489430f51 0x401f895902b2 0x2caa0acc29513e2 0x14c1f3c1c5056a)))) (q (q (q (w 0x4c40e789410ee6 0x84417c80eb0dd6 0x28da221c1d1151e 0x1f84092850b194e) (w 0x1efc1a983690886 0x18fc27b860b15ea 0x22b410d856b1156 0x125c5338487115e)) (q (w 0xccc00083770c4a 0x27c401f81590f32 0x60ac88b5052a 0x16d416283d51689) (w 0x181430381c31772 0x11cc27b863b0f6a 0xd34417883b12d2 0x21143fb84970b1e))) (q (q (w 0x5662c78942807f 0x20d401f878f108a 0x21d2000c2950002 0x305c438403f937e) (w 0x27544f487dc88eb 0x198440d83b30c36 0xc9c533834d0c66 0xc740f389d488ef)) (q (w 0x11dc1ac81091562 0x299c24384f70d56 0x125c193863305aa 0x11de0a9840308fa) (w 0x1c2c34b85db02b9 0x1686033887313c2 0x16bc0f182ef0779 0x125c53385a10bb7))))))) (q (q (q (q (q (q (w 0x186c16f45a18806 0x1ffe20188731412 0x70c40dc3ad112d 0x13dc17787b90a8a) (w 0x121c2d781e30b06 0x21d41ed856d0ffe 0x125c23a84770b42 0x11d6033840308fa)) (q (w 0x23c43e7864513c1 0x19c23e857309ee 0x11de23a88e5069a 0x1fbc1ac89d713c5) (w 0xc9c0a988fb1046 0x11dc2cb84f70c66 0x100c23e8497069a 0x11d4472884d00ce))) (q (q (w 0x23da23ac47510f6 0xf5444e88ed14d6 0x17ac40282130946 0x24644f083010de6) (w 0x1a3c28189631236 0x1c0c4fd86b90d22 0x19c23a83770236 0xcf223ac62508fa)) (q (w 0x11de23e8b8d047a 0x186c23b83db05bd 0x299c3d085e10766 0x100c23e8497090e) (w 0x2fac1a685670f52 0x168623a82e11386 0x121c34184770ffd 0x159c201847d092e)))) (q (q (q (w 0x190c43a887b07b6 0x270c2d0863f0c5e 0x237223bc47505c2 0x299c46f821b067a) (w 0x125c3cf8333090e 0x11dc23a88e50806 0x24c410a87cc8b43 0x17dc32389c50b46)) (q (w 0x2a2c41445e18bf6 0x84c3ed82430b56 0x170c2ad855f0a4e 0x18944fb866307aa) (w 0x1c2c35b856f0806 0x278438087551232 0x8f44e245f788fa 0x10bc3ed85390bfe))) (q (q (w 0x102c02f8673083e 0x186c2b783b305be 0x1c8c37a870b0dae 0x196211ec9e10e0e) (w 0x173430685ab13aa 0x17fc2af85610fb6 0x12c418083050426 0x140c283823d07aa)) (q (w 0x1b5c379856f0c4a 0x246441283770e16 0x102e23e89e10e02 0xad42f384790ebd) (w 0x198c2fb85c30556 0x1bcc41285e10816 0x1b5c48c87550e46 0x278438587010e0e))))) (q (q (q (q (w 0x189423e83b30ade 0x1e943c683770516 0x102e2bb862f1492 0x292420585db0f41) (w 0x125c3178a670aee 0x86c19e440b8806 0x10be3d187a1083f 0x1c6c0e281cf0ef9)) (q (w 0x127425b8ad90f92 0x1df40e2833a8bef 0x140432e844b0d9a 0x84417c80eb0bee) (w 0x11f41cc81b9151e 0x2b0a19dc4f70c4a 0x198c3be85c308f2 0x1df22fbc625093a))) (q (q (w 0x141c225823d07b6 0xad42fb85010a06 0x2bf42f0833b0556 0x1d5439186f3104a) (w 0x1ba436b89191346 0x278438587010e0e 0xbfc23e83b30c36 0xcee1b4835306ee)) (q (w 0x1b740e783e70ef5 0x5c4547805301d6 0x1fa408481d11282 0x86c1ed89ff0e26) (w 0x159c19d86610f8e 0x182c57a864306a6 0x10bc199863f09ee 0x102c1bb828b08fa)))) (q (q (q (w 0xcee23a84770b42 0xeb42a886770e55 0x86c1ed856d0a4e 0xbbc3d1853f0a8a) (w 0x160c2d781e30666 0x125c205833b090e 0x11dc23a84030c4a 0x165c321433b8b42)) (q (w 0x1ea4199863f0c5e 0xf9e19d84750806 0x18bc2b98a490f51 0xf9e1f3833b08ea) (w 0x1c54084838b1281 0xf6c24e86790d3e 0x11f417f88fb0436 0x129c5e3440b86ee))) (q (q (w 0x424090855302ea 0x86c1ed812703a2 0x240447d87ef1276 0x142c28185070cba) (w 0xddc312847d0816 0x5c407586fc8817 0x1c4c34f8109039e 0x7644e8821b07b6)) (q (w 0x159c2058ab911f6 0xf9c3d483330c86 0xbfc1bb85a10676 0xcee23a847d08ee) (w 0x21121f3c56d11f5 0xcec417832714ce 0xda463f83188817 0x13dc19e86ab0426)))))) (q (q (q (q (q (w 0xc9c3fb8497107a 0x2fac41f82d50c66 0x10be2438844867b 0x1e3c42687d7067a) (w 0xc9c205883b17d6 0xcec2018497105e 0x102e19d883a867b 0x32f423ac4f70f69)) (q (w 0x20f223bc3b30c36 0xccc3c784770bb6 0xcec201849714ce 0xcec422840b067a) (w 0x28bc0e184748817 0x102c41f83db067a 0x7f223ac33b1076 0x1b5c13e86f3163a))) (q (q (w 0xb7c385801d0fb6 0x186c4f08b8d0a52 0x11f409383db0766 0x74217883c803b) (w 0x1e3c19986430ace 0xddc205883f08ea 0x100c19d8831067a 0x125c14a82e10002)) (q (w 0x165445880688003 0x21dc02d401d8ace 0xcd419587931096 0x16c618895e80b7) (w 0x2d1a02dc001003a 0x248c517868f0a92 0x93c42d839d0372 0x215c42887d912b2)))) (q (q (q (w 0xddc08d884d0722 0x152416589dc824f 0x1e9403480a713ee 0x2143d440a788fa) (w 0x1e7c4ac80d5014e 0xddc31283350f32 0x49c00e86430592 0x1d62042c00100b6)) (q (w 0x49c0428791066a 0x7461a800100b6 0x167c40f405b8002 0x1a2042c0690b36) (w 0x201420380a795fa 0x1c0438389190e46 0xecc30d89e10fba 0x1e4a06ac11b08fa))) (q (q (w 0x572093c3350656 0xfa0fec1c700c6 0x152c03485690656 0x241a01fc0690ad2) (w 0x7f43b682cb88f2 0x21ec4c885af0d22 0xcac425887310e2 0xeda16fc03f08fa)) (q (w 0x121c43d433b9862 0xfc16f8c3110e6 0x21da01fc403092e 0x21201fc03f1862) (w 0x21623e85670b16 0x102436b85eb0945 0x11f449283590e2a 0x26fc42d42df8236))))) (q (q (q (q (w 0x93c42c884f05be 0xfc1c880d506ee 0xfe042840308fa 0xb7e04285690a95) (w 0xfc09380850675 0x1e7c2b4845c8677 0x1c1c39180a7007e 0x11f41d9861b13c2)) (q (w 0xfc19a879e867b 0x328a1acc00100b6 0x100c4728497090e 0x16c1ac803f067a) (w 0x2e9c4db433d8002 0x28fc33f87910592 0x21423e89e10e16 0x24b21acc33b007e))) (q (q (w 0xb9c36583918e12 0xb2430f81e306a6 0x125c3c887a10f52 0xcf451f83590806) (w 0x16c042803f0676 0x299c472403f8002 0x29c198856911be 0x186c4f087070e46)) (q (w 0x280446e847d0766 0x1e8a19dc4970806 0x29c16f856901aa 0x186c4f087070e46) (w 0x1f1a053c47d0766 0x21cc3d088eb05e6 0x28fc65084f7014e 0xcc4500833b069a)))) (q (q (q (w 0x16c2018085007e 0x237a000c4970002 0x2fbc4388b69137e 0xfe267879f0c4a) (w 0x22ac01f858f11c9 0x16244df403f899a 0x2a741d684a480b7 0x258c17481ed0c76)) (q (w 0x2163fe86d1130e 0xddc164805b11be 0x2374528858910e2 0x215c3cf861f007e) (w 0x133423e883b1156 0x163c3d4403f899e 0x25645c486330c76 0x125c525878f0f32))) (q (q (w 0x189426784cd095a 0x13cc2728c5280b7 0x141456c81d116b2 0xb2417486c31236) (w 0x2fac41f85ef03ea 0x302c2ef40a792b2 0x195414983ad0b56 0xd6c17186c90e46)) (q (w 0x62c0fa890b08e6 0x25645f584ad105e 0xb9206ac61b014e 0x13dc4b9835b1116) (w 0x29c06a8b6905bf 0x186c31284cf099a 0x1542053c0010c86 0x170c34d85df152a)))))))) (q (q (q (q (q (q (q (w 0x142c51b830b0da6 0xf1423987d9024a 0x218406ac3770c4a 0x216c2b5821b0a52) (w 0x190c053882d1386 0x16c29884cf092e 0x29e000803f12b2 0x21144ac86250499)) (q (w 0x133c053858f10c2 0x2cb445a40a78002 0x29c41a8851171e 0x1334298805b17d6) (w 0x1e8202dc0010c4a 0x23ea053c79906be 0x1ff2126c8eb0512 0xb2417382e592ba))) (q (q (w 0x1f1c439835b06ee 0xba65f584f70512 0x62c1bb82c90109 0x187c23e82e911e2) (w 0x29c4ac863b049a 0x21416f882e810b 0x16c0538beb0c3e 0xfc32184cd099e)) (q (w 0xa24430403f8002 0x16c31d803f10b2 0x163c2c488f0807f 0x23ba01fc05b007e) (w 0x1ff43688987174e 0xb241bb8bc3115e 0x20d4428886b115a 0x16c0538beb007e)))) (q (q (q (w 0xfe00084cf099a 0x16e4d186b504e9 0x2ea2042c6df0731 0x90c2528053075a) (w 0x179c35b89630556 0x154422787330e56 0x2ffc27283d51826 0x186c29884970cb2)) (q (w 0x29e239856b0a52 0x1cac18084af0aa1 0x177a126c6290da2 0x139460985cf0cae) (w 0x29c16fc9d508e6 0x18a43c6847d0b6a 0x163c31d86050436 0x1e644ac87a30f52))) (q (q (w 0x1e7c60b8793099a 0xb143d440a7899e 0x312c5ce86050c0e 0x29c3d082e992ca) (w 0x426784cd0f32 0xfc00084cf0f1e 0xbce0ac88e4814f 0x154219dc4cd1156)) (q (w 0x1a6c0bd817f073e 0xc040de86d30322 0x168c55387ef0772 0x258c390833f094a) (w 0x240449487cf0d3a 0x11f430d8529049a 0x23ec478821b06ee 0x18845f584cf0316))))) (q (q (q (q (w 0x139432185670c5e 0x2114625863f09e6 0x56462585bd06a6 0xccc19d863f13e6) (w 0xb441f1855682b3 0x180c2a88399059e 0x1b5c32d869b0dbe 0x28dc18586d31236)) (q (w 0x168c092850b037a 0x93422187210fc2 0x186c294835306d2 0xa2c23e88ad15ea) (w 0x22c4310860b099e 0x86c1bb89f30f7e 0x22d20c5c4cd106a 0x22bc0c5828b890e))) (q (q (w 0x133424b815910d6 0x159c31f862f17d6 0x29c199833b0c86 0xe6201fc001007e) (w 0x320c5cc82ab0372 0x261c227844d0dc2 0x13cc1ad8ba71826 0xb2427b878709ca)) (q (w 0x125c05a8945024e 0x16541bb863b0c0e 0x1e7c3d48945024e 0x12b424b8a4b0f32) (w 0xfc00084cf099a 0xfc00084cd09aa 0x49e4a28798814f 0xcc40acc96f1961)))) (q (q (q (w 0x4266803f014e 0x23ca01fc8e70003 0x70c33682070bba 0xdc43e881091916) (w 0x189442687f106ca 0x159c23989b9104e 0x9ec43e822d0032 0xfc3d584cf120a)) (q (w 0x46404340a78002 0x11f42ee866d021e 0x70c3448905113e 0x21343f883650fa2) (w 0x443187ab099e 0x2c7c1a281b6810f 0x1e5c645845708a6 0x13cc49085df18f6))) (q (q (w 0x23cc2d7887909ca 0x21343f88c7f010e 0x159c23989b9104e 0x241413d887d0032) (w 0x1eac2678059007e 0x164053800110c6 0x443187ab099e 0x2d72043c001121a)) (q (w 0x4241b840a78a1e 0x11e410e81c30cda 0xd943c187d10bba 0x243434b822d03fa) (w 0x27842b4870b11fa 0x642b3882708fa 0x189448287ab099e 0x7f43c1410f8002)))))) (q (q (q (q (q (w 0x1c2c4c5869703a6 0x24b405387970212 0xd9427284f3195e 0xfc08788f3121a) (w 0x218c30f882708fa 0x22dc3d584cf00b2 0x9ea043c001010e 0x21c44a410f8002)) (q (w 0x1eac087887d099e 0x2432043c00110c6 0x159c2b488fd04c6 0x262c3cb410f8652) (w 0x243427284f3014e 0x1c3c45b810f11e6 0x209c099803f03a2 0x241402c8019010e))) (q (q (w 0x2f0443e410f8002 0xfc23e8863021e 0x254c62e410f8002 0x2dd208cc47d18d2) (w 0x278440b87010212 0x24320c5c62508fa 0xfc0c588b70232 0x218c30f887d1312)) (q (w 0x142c3128059010e 0x6de000810f0fe2 0x3044350844f0e99 0x29cc24e42639606) (w 0x46445b826311fa 0x187c413847d095a 0x262443e850b0c4a 0x6dc4798059010e)))) (q (q (q (w 0x218c08787f10d5a 0x4486803f0002 0x31fc270827280b3 0x101440e89d50c2a) (w 0x21e16a852d0c6e 0x62a087c8fd0ae2 0x29c292418b8c36 0x21a434841b789e6)) (q (w 0x74c3c1806102ba 0x211c42687f1036e 0x186c01f847308fa 0x4120dbc0010f56) (w 0x28744478b231682 0x4244a688a51336 0xc8c3d582d5104e 0x98c63f87f084c7))) (q (q (w 0x284c4dc8a75022a 0x209c24b81b70b26 0x11cc43e862500b2 0x43d5861b007e) (w 0x1eac0e18960822b 0x1845e48782836f 0x1284385869702ba 0x186c239847d108e)) (q (w 0x142c3f885010f56 0x401f81b7022a 0xadc5f38c8a84c7 0x209c4ea8c8f044a) (w 0xd44591427b8646 0x414452899b017e 0x9ec50e888f1502 0x164c4dc8c7f0c22))))) (q (q (q (q (w 0x1fc427b82630646 0x125c0db81150a16 0x443e82d5104e 0x2fe01f847300b2) (w 0x22841ea80710835 0x246407580f70966 0x128408487010f76 0x11cc02c847d14ea)) (q (w 0x10b44f641058002 0xeb41e982bb0e4a 0x19940388735082e 0x12cc2d188a107aa) (w 0x246439180eb01ee 0x48c38087070f76 0x29d42508109023e 0x14c444f847d092e))) (q (q (w 0x15e447e85290c36 0x46442381050ace 0xc9417587f10a16 0x14c430d80bf02a6) (w 0x443e82d50c4a 0xfc239840300b2 0x9cc306881c817f 0xa844ea8b1f1536)) (q (w 0x21e42d785850bbe 0x11cc05f810591e6 0xfc02c8001104e 0x4565798846817f) (w 0x1fc4645827b111d 0x62c47e850b0b72 0x6419185670ad2 0x16416a8001120a)))) (q (q (q (w 0x1eac0db81148233 0x223c075898c822b 0x18dc4ea891f063a 0x127408488fd1922) (w 0xb543128827096e 0x255c668411f864a 0x74455e89d50a6a 0x140428587f10266)) (q (w 0x15bc08a8325023e 0x1a5c48c8119108e 0x11f44f0870b0e02 0xfc43e8059104e) (w 0x46600080bf116e 0x12dc24e8109021d 0x209c23e8497095a 0x12143a7840c821f))) (q (q (w 0x47e03383db0ada 0x8342b88c8b010d 0x140c08f88fd077a 0x1fc448c86f5021e) (w 0x454426868f0d26 0x241424b84ad108e 0x189402c8827113e 0x2fc45b803f10fa)) (q (w 0x1eac08c88f30b5e 0x1fd466840878002 0x2292087c82718fa 0xb5454d82f50416) (w 0x17943338abe822b 0x1e5c2a184630b9e 0x181c27984e5079a 0x4544ea836317f6))))))) (q (q (q (q (q (q (w 0x21c192854d1002 0x46447985af021e 0x1644138497017e 0x243401f800110fa) (w 0x2aa40d840878002 0x6dc48140bf98fe 0x404387ab11ce 0x44ce8086821f)) (q (w 0x27542f5808a8233 0x1a3c15089631236 0x16bc49185df0d22 0x11cc43c8585036e) (w 0xddc02c882708fa 0x21c3d5811b11ce 0x2434000811911e6 0x17c453a408b8002))) (q (q (w 0x1fc428581250b8a 0x54c201862505d6 0x22e04380010116 0x17ac086874f1295) (w 0x248c347891b1232 0x43c0db811b0a06 0x189444f89050f56 0x22c45b808706ee)) (q (w 0x32ca087c03f0002 0x14b41de853d041a 0x1c0208cc5af0ae2 0x1e5a08fc70b18c2) (w 0xbec27280a712ae 0xa442d689d5085a 0x19c433586bb0e72 0x1f6c2d181ed03e2)))) (q (q (q (w 0xb1c2ff82cf0a6e 0x1c8c413889f120a 0xecc4f087070ade 0x10d42d6412383a2) (w 0x7dc01385990a72 0x1adc360866900be 0x48c18140278ade 0xf5c2e487f10532)) (q (w 0x12dc4fb8663024a 0x43c01f862500b2 0x24142b785e10eaa 0x246441280270e7a) (w 0xddc36b86f30e02 0x1c2c3838723010e 0x22dc1d9847d13c2 0x9e000889f0116))) (q (q (w 0x8f425881230609 0x142c28385030fe2 0x16444f8905004e 0x1b5c379810f0c4a) (w 0x246441283770e16 0x11f44f080870e02 0x404588b7007e 0x22c45b8087083e)) (q (w 0x30940d540278002 0x118c3fa85cb12ae 0x13cc27280a70f2e 0x49447e87f103a2) (w 0x91c2b3856900bf 0x9c42389550032 0x16441389050766 0x22c45b80870c4a))))) (q (q (q (q (w 0x4486810f007e 0x86c08f84a0804f 0x211c47e83db0ada 0x9c47985630232) (w 0x189402c847d092e 0x22c45b808706ee 0x9e000890d021e 0xc0c01fcb270aa1)) (q (w 0x23f41ed856d0436 0x23cc2b18119108e 0x9c2f885ed0c36 0x16424b890d021e) (w 0x22dc04383770c4a 0x91a013c0010116 0x23cc1d9856900be 0x642b388270ac6))) (q (q (w 0x16144d34059920a 0x49408d8a2680bf 0x22e25384a2810f 0x274c26c84550f2d) (w 0x1f40ec844b0166 0x43e15582b50f06 0xdec47981f50d8e 0x1fc41ad81bd041e)) (q (w 0x21c17587d110fa 0x22dc3d5847309ee 0x243443188e7108e 0x401384cd099e) (w 0x14ac57087968247 0x228403884e509e6 0x14c43dd80eb01ee 0x62e19282d508e6)))) (q (q (q (w 0x21e408a8c810bbd 0x62c47985850b5e 0x21c43e83250317 0x133c3d5882708e6) (w 0x426688b711ce 0x243409180270212 0x7645ad40878002 0x1a943c181a300fa)) (q (w 0x1b1c36182ab056a 0x83c47981f505c6 0x187c1ad888b10fa 0x6f4239884710c6) (w 0x22dc3d584f70fa2 0x133c47382eb0fe2 0x48e0008027099a 0xf541cc83090979))) (q (q (w 0xdc3c18417056a 0x2a3c17c835303b2 0x211c03d80f7111e 0x62a0d1c32505aa) (w 0x11f419281a31002 0x6f42398625104e 0x22dc3d584f70fa2 0x1fc4285837b0246)) (q (w 0x133426788e705d6 0x62e0438001004e 0xfac4c2829d0465 0x6ae3a88cd10af2) (w 0x133c47388b70f56 0x62c0008027099a 0x5f40bd8af68363 0x15440d081f10072)))))) (q (q (q (q (q (w 0x1a6c353823f0486 0x1b542e385a30d6a 0x28dc18587210da6 0x86c294856b049a) (w 0x227c48281b111fa 0x6f40438625108e 0xdec28584f70fa2 0x133c47382eb0fe2)) (q (w 0x62c43e8027099a 0x11cc087418b8002 0x43c0c58104821f 0x1fc4285837b0246) (w 0x1eac413847305d6 0x133445b88e7099e 0x21c0008847004e 0x105a043c001121a))) (q (q (w 0x8d2082c1770a56 0x2f94486412386b6 0x1eac45b808711ce 0x401384cd099e) (w 0x109c3268b5e8317 0x1004188831504e6 0x160412e8cad0a5e 0xdc002800317d2)) (q (w 0x11cc62e8cb51372 0x243403f85931066 0xd6c445887d1312 0x1fc40c581d50fa2) (w 0x209c24b84ad05d6 0x133445b808711ce 0x187c01384cf0f56 0x62e298800110c6)))) (q (q (q (w 0x6c6194841917ed 0x187c175812306d9 0x62c47981b110fa 0x1eac26688b7010e) (w 0x218c2568027099e 0x81c4cb41238002 0x16bc51d84008363 0x24342c6883308e6)) (q (w 0x10645d581070362 0xd6c445887d1312 0x7440ea87f10fa2 0x187c0c588f30246) (w 0x209c24b84ad10c6 0x22dc043807f11ce 0x9c26787ab099a 0x94c62e41238002))) (q (q (w 0xcbc095890d0317 0x125c26688b71122 0x133c3d58123095a 0x21c413802711ce) (w 0x309c4a841b18002 0x125c09188910362 0x239c26787ab104e 0x401384cd116e)) (q (w 0x2f844724001810e 0x100c0118633064e 0x21e2e78272804f 0x279c1cf8503096d) (w 0xc0436886d51086 0x48e10d856b0e26 0x23744ac861b11be 0xddc31688e108fa))))) (q (q (q (q (w 0x2e1c2ff8a308363 0x1e7a0dbc11b0c5a 0xe8c31d41f1899e 0xdac438858f0362) (w 0x37c068811b11ca 0x1e7c64d883b10e2 0x42018023004e 0x86c4ad402383e2)) (q (w 0x78c59688dd11be 0x2394455847d092e 0x20ec438836b0236 0xa5460b879f1936) (w 0x8e00081f10046 0xbcc14a402797d6 0x2da446e41b18046 0x2dc31d88df0512))) (q (q (w 0x215c41d84030b1e 0xcec438862511ca 0x9e01180270362 0x23720d8c4cd1155) (w 0x299c24388df0b52 0x23944558333092e 0x9c0d882951076 0x1eca011c8e70046)) (q (w 0x1e82013c78d01b6 0x27c453041b1997e 0x7c6000802309ee 0x5cc10881d102a1) (w 0x1dc417c8a1b02ee 0xccc5f5863f0c16 0x83e50a8798840f 0x8d63d480db0f9d)))) (q (q (q (w 0x13dc2568207165a 0x36c3da423d819a 0x186c09142538f1e 0x46c3e587c70f92) (w 0x11f406f80db01a2 0x16ac52940d18c5a 0x181417d865903da 0x1d7c15a82df0c16)) (q (w 0x13946098b5903a6 0x163c31d86050b6a 0x49413b8a3681bf 0x1ea2091c62d0a16) (w 0x1e640918c9d01be 0x15ac294821b0b52 0x3443d087a30c36 0x7c41bb8253047a))) (q (q (w 0x12b427b8207004e 0x8c00080cd08fa 0x305c53040d1852a 0xb143e741f189ee) (w 0x2e742c486050c0e 0x15b4552423d9896 0x4643e742638436 0x8f410782630f92)) (q (w 0x11f424b80db0236 0xba43cc423d86ee 0x181c31d42778a62 0x160c24382ef0a7e) (w 0x100c3d485af03c6 0x13dc129823d04ee 0x8c000849703e2 0x1a0a0f8c0d1052a))))))))) (q (q (q (q (q (q (q (q (w 0x2a9a11ec64317d6 0x9ee084817103a2 0x11f413d826311f5 0x22d44228377019a) (w 0x312c2438a93047a 0x14c40f8833317d6 0x8c000849701a2 0x13dc63b40d1852a)) (q (w 0x212c07387b883e3 0x1efc0738850847b 0x216c07387c884f7 0x14a45b480d48523) (w 0x86c31684970ad6 0x216407387c681ab 0x8f42c780d4852b 0xa544ac829117d6))) (q (q (w 0x18b45b4886081ab 0xa445f5823d01aa 0xa54266827b12b2 0x1ed4073894881ab) (w 0x40f884f701aa 0x35606884cd0046 0x4942ef85c30615 0x14cc64e85ab0a16)) (q (w 0x1c84239858f01be 0x126c1bb824d0f52 0x14a406680270932 0x15ac60b87930436) (w 0x133410789590f46 0x81c12987a1099e 0x33425680d509ee 0x406884cf0046)))) (q (q (q (w 0x218407387ce804f 0x13dc13d8b9d0512 0x8c0138001099a 0x312c14540d581a2) (w 0x9c06a82770666 0x125c06884cf099a 0x46668862804f 0x8a068c0270046)) (q (w 0x2bb41c340d589ee 0x84408481a281bf 0xb5417c8a1b0f76 0xd741cc41a3864a) (w 0x19ac37486bb03e3 0x12dc10c82150e2a 0x17140928123059e 0x6f41bd81a310fa))) (q (q (w 0x11cc08787f10a16 0x33423e88b705d6 0x211c44f89050046 0x39406d8c9901a2) (w 0x406a87d101a6 0x1a2a069c0270c4a 0x1dc40b940e583a2 0x49443e832505aa)) (q (w 0x1fc42858aaf0212 0x8c06680d301ca 0x35464c80d111e6 0x243401386250002) (w 0xdec0d140d3804e 0x68e285887d037a 0x1a9c36f818f0341 0x63e0de86d51236))))) (q (q (q (q (w 0x28dc10d81ab11f9 0x22dc423810f031e 0xe0409282ff0a16 0x11cc31281a3021f) (w 0xbac3f888b7019a 0x11f406984cd121a 0x36c64c80d10046 0x401380d50fa2)) (q (w 0x427b8c9881a7 0x2bba06ac0270046 0x1c5438886d70d36 0x9c0728022831f) (w 0x396013890d01aa 0xc9415089d50229 0x11cc43e85df1002 0x43c2c288790f7a))) (q (q (w 0x1f442d78827116e 0x118c2f2410f89ee 0xd4c1cc82ab19a2 0x16bc19282d505ee) (w 0x21f410d8122822b 0x1d6c52e85c3022a 0x1c444f386e90d36 0x15b41ed849d0e2a)) (q (w 0x43c201811911fa 0x1f440de850b06f6 0x33423e849709ee 0x34c42380230002) (w 0x9c07287f101aa 0x456013890d01a2 0x34c011810f0001 0x34407287f101aa)))) (q (q (q (w 0x24340138115099a 0x310c0004023804e 0x9e0008c7709ee 0x159c073874500d1) (w 0xcd40008a3f0eb2 0x722068c023004e 0x344266894901ce 0x8c11d8001004e)) (q (w 0x23940118c6d004f 0x238c51f812681a3 0xcc44a28001003a 0x7601180d1004e) (w 0x34e3d180db0f91 0x1d2c034811b0f49 0x7b406981b10ad2 0x182c27b82f914c2))) (q (q (w 0x33451f893f1862 0x251424b8a010002 0x9c19880d11942 0x1caa068c01d0046) (w 0x1b3430d83b3165e 0x1a42ce88f711da 0x328400e80d10ace 0xcc424b89451402)) (q (w 0x56200ec023004e 0x9c198801d099a 0x89412f401d8046 0x28741b189d518f6) (w 0x1a600e88e6804f 0x34638a86d70a09 0x740008ccd00d1 0x21f206ac01d10c6)))))) (q (q (q (q (q (w 0x8ec4aa832316ce 0x39606a801d0046 0x62a087c4f700d1 0x22dc095807f004e) (w 0x16e2013c563104e 0x164123887d0212 0x15a447e83b30c4a 0x159c03480e5004e)) (q (w 0x642568497019a 0x8c2b188f3120a 0x354000810f1932 0x6600e890d003a) (w 0x1cc2b380271219 0x7543e880e710c6 0x239c45b80e51486 0x6426784cd0f56))) (q (q (w 0x40668023003a 0xf32000c497095a 0x266200cc413086e 0x1f0200ec7871716) (w 0x9e45e802389ee 0x13bc02cc4fb0f89 0x1ce4ac88c880d3 0x1fe0f481e70639)) (q (w 0x61c0d48ae5015d 0x145404e81b481ab 0x13942798c0281cb 0x45614f8272821f) (w 0x352011c4ef0045 0x1af206ac08f039a 0x2eda08cc35706ba 0x246c28241238c3a)))) (q (q (q (w 0xcda093c11b0d1e 0x4c1d2412b8afe 0xf2c1e3842b001e 0xdfc10a89dc82b3) (w 0x68604b80ae8317 0x9ba0d1c9c705c5 0x10c432141a98592 0x48c07182748357)) (q (w 0x1b4c4c386b50d36 0x22da071c2c90da2 0x48a0d8c78300c6 0x1c9c35b867f0036) (w 0x15ac0fa82230526 0x72610d82c90c3a 0x2a6a0f4c58f0c75 0x22cc13742118c1a))) (q (q (w 0x9ba0e4c2c90392 0x1b5c33f87fd0726 0x1b140ae42238592 0xfa11ec35b01b2) (w 0xfe51883070bfa 0x24720d5c3330355 0xfa123c15b072a 0x1fe201fc1b70c02)) (q (w 0x2ecc17141b7964e 0x9de22985e4849b 0x239a13dc06102a9 0x86c541428b89de) (w 0x13a427c8b808523 0x5fc0bd8b96852b 0x1a3c32e880c8533 0xfa15dc15b0976))))) (q (q (q (q (w 0xfe10d83db0236 0x2ba216fca4d186d 0xa42174c3490d1e 0x237c111c2230e66) (w 0xa2c0d58b2d10ae 0x197425a42eb9076 0x1b4c34d83db0d9a 0x30dc3db86d513ce)) (q (w 0x46c268828b10ae 0x55a179c3770f3e 0x46c0e180d9024e 0xa2c62c82ea824f) (w 0xec40ee830485d7 0x201450286010906 0x172c2cc855f07aa 0x246435a86f50aee))) (q (q (w 0x1a3c34988df1236 0x91c0ad82130436 0x2384446828b00ce 0x46c268862d0882) (w 0x215a0eec2eb0f3e 0xbac3cf84d1024e 0x70c0ee883b18da 0xa5414582eb0f3e)) (q (w 0x8f20eec4fb0f8a 0x215a11ec1c303ea 0x19c268823d182e 0x14ec5f5883b0f3e) (w 0x237414581dd10e2 0x22ac47284fb0f8a 0x91c10d87b683bb 0x13440e180670236)))) (q (q (q (w 0x6ac1a6879f10e2 0x20ec27d87c50b6e 0xa2c0ee85831156 0x301c303893e848f) (w 0x1f14268812710ae 0x316443882570f3e 0x160c123853b052a 0x77445588130516)) (q (w 0x30e40e441dd91ca 0x86c47281e90c0a 0x6ac41d887110ae 0x153a123c94717d6) (w 0x11842f3841b0556 0x15442e183d5052a 0x1b4c35a869b156a 0x14a42c783770602))) (q (q (w 0x20ec08d88e50436 0x237c31482470f3e 0xa2c0ee88dd12b2 0x18cc0f488e485d7) (w 0xa2c0ee82eb10e2 0x13ec49b87c485d7 0xb2428286d1130e 0xc1e42b811b0c3a)) (q (w 0xbac176896f10e2 0x237c46e82470f3e 0x91e14581dd12b2 0xbae29e85af11c9) (w 0xf042c4863b0c0e 0x77614581dd048e 0x316419882f310e1 0x237c41d853b14ce))))))) (q (q (q (q (q (q (w 0xa2c2b4856f11ca 0x2cb4472424783ba 0x20ec2b688df05e7 0x204c12b82948613) (w 0x2b9a12bc30911ca 0x81449f88e50c0e 0x95c3e2812710ae 0x21c451f879f09a2)) (q (w 0x91c46e83091952 0x49e0ee85670516 0x26bc4b783070f3d 0x21c4321856b1076) (w 0x91e2b3863b0c66 0x91c46e83c105d5 0x2dc31d88df0c0e 0x7742b381271156))) (q (q (w 0xf9c45a40b78516 0x2de27780b6824f 0x23220eec001117a 0xfa123c001016e) (w 0x230201fc4d10c5a 0x20dc1118257965a 0x2fca111c0b70002 0x2bd43ba8353038a)) (q (w 0x18fc3f180f5039e 0x1ba439682070f16 0x1ccc34d879b1382 0xf6c148821b007e) (w 0xddc41b856f095a 0x22fc463822310a6 0x231c12b8001016e 0x2dc0008247114e)))) (q (q (q (w 0x8f401140f583ba 0x1e6c268883700ce 0x77407a886d17d6 0x405b88bf114e) (w 0x42415d4207848e 0x1aac1ed89d51562 0x70c4638a671182 0x214c19384f70f82)) (q (w 0x1e6c2688067040e 0x3d44368beb0c66 0x229c40588370ade 0x77400080b7117e) (w 0x293428240f5848e 0x46c013835b01b2 0x3164436879b0592 0x2dc45f861d0a76))) (q (q (w 0x405b88c70002 0x214c63688c6804f 0x3d400080b7004e 0x15b401f4027848e) (w 0xa844ea8508807f 0x43c23185e90bbe 0x202c2d7858303c6 0x412381dd004e)) (q (w 0x405b88c7016e 0x81e49c802281eb 0xf541de824914d5 0x81c49284b91182) (w 0x1b54243898713ce 0x1414463893d0da2 0x1e6c31684d10236 0x32a44298a3f10da))))) (q (q (q (q (w 0x3d44648a010b16 0x229c013853103ba 0x722013c0b70002 0x2ffc2ef40f585ca) (w 0x1fe42a885c307aa 0x46c18086d30d36 0x18ec30280f51382 0x231c51e847312d2)) (q (w 0x15ac294821b06ee 0x18b446480731182 0x77441b80270806 0x3d600080b7117e) (w 0x23243198a3d0c75 0x9c20180f510da 0xa2207ac0b70002 0x181430388c7058a))) (q (q (w 0x23242c48b9d1896 0x9c05b800101ea 0x261c49b802281eb 0xddc30e8c370da2) (w 0x25bc43688530592 0x251c2ca879b1862 0x2dc00088bf1192 0x72607a81dd004e)) (q (w 0x312c32886070169 0xadc4648073173a 0x11cc2d788790bbe 0x3d40e488c70b1a) (w 0x405b802703ba 0x1ce0328be2804f 0xde205bc2b904e5 0x16344e440f58242)))) (q (q (q (w 0x77633881188393 0x462103c11b0a09 0x11ac00440d781ae 0x1804498411988c2) (w 0x7d42b783b30c92 0x2414196897c8447 0x13bc461424790ee 0x28842c788b109a6)) (q (w 0x241448488e11202 0x19c11e87448493 0x163c2c188b111da 0x18ec420885d1202) (w 0x18e44be832b064e 0x24143d289090492 0x95e1d98afc8493 0x128215dc5cb15a1))) (q (q (w 0x91c12442c5939a 0x1692123c87711a6 0x10d40464249842a 0x23d43b388b885cb) (w 0xffa175c8e91196 0xc1e26284c70a32 0x15742ad80510465 0x8ce3138bbc80a3)) (q (w 0x7ce0f983b5131d 0x21f416486a90a09 0x71c0df87628613 0x214c00088548617) (w 0xc56013880e8623 0x22da197c3e90981 0x1554297433b97ea 0xcea19ec4c10c32)))))) (q (q (q (q (q (w 0xecc01e433b892e 0xd5e22785e4868b 0xea2197c511065d 0xcbc5a58b9b1686) (w 0x144431c845f07d2 0xd762888b5686b3 0x314c1d28b0110bd 0x3c00980091252)) (q (w 0xd9631c8c2086bf 0xdb658380011805 0x18d426086130ac9 0x112400783fe86e3) (w 0xdfe2888bb086f3 0xe1e26385130295 0x52a1c9c6051359 0x185c26043958006))) (q (q (w 0x4436439d8c16 0x1acc122439f90de 0xb7a1d1c2b500ca 0x24e449242df8592) (w 0x1a4434789871232 0xed626880d9133e 0xede11185fd13c1 0xf160f381eb0ac1)) (q (w 0x2e921e5c02710a9 0x6e45cc43d38b06 0xf9e2c48a2087c7 0x4438c832d1379) (w 0x1c6409d800d000e 0xfae00680070022 0x1bc407184fb0f65 0x1c6c36e8b690ffa)))) (q (q (q (w 0x208c5108b2d0b06 0x1d044be83350db6 0x189c1bb882b1832 0x34003801107d6) (w 0x1ff4593829081c7 0x203c013882a8523 0x38e3c6882701c6 0x30aa1f5c5af0779)) (q (w 0x10060f581e7001a 0x150a1e7cbbf079d 0x10160f581e50b5e 0x7ac0f285851391) (w 0x102622483fe880f 0x7ae0f581e5149d 0x1b221dbc0e1076d 0x16e16486c300b6))) (q (q (w 0x111a1dbc4d3076d 0x102e08485ff0a26 0x1302209c1c71859 0x4d44d044198c62) (w 0x14540e880a0883f 0x10be2888adc8143 0x2442218c50d15b9 0x3dc37f4435804e)) (q (w 0x4dc37f443781d6 0x1ac37f4443825a 0xf3c550444780ea 0x1136317863e879f) (w 0x78215dc3f50575 0x7861338283051a 0x12aa141c5b10a79 0xce24480370066))))) (q (q (q (q (w 0xa3622784530985 0x29b222ac0671615 0x190a22bc63507ea 0x1434548445d8b06) (w 0x11ae1f7885e88c3 0x302223ac5831441 0x2a1c25e44778a26 0x15b4396818f0d36)) (q (w 0x142c31288490436 0x243a092c3db024a 0x2fac43f448398b2 0x120e2778482890b) (w 0x23fc424829111b5 0x89c4be88b911ea 0x243c4b4845d165a 0x13bc242837709de))) (q (q (w 0x219424181aa844f 0x225a113c4ef044e 0x1624433448398ee 0x2c041f48008890b) (w 0x126e2c58a3e8933 0x21944be82270621 0x12c62c18860895f 0x18c442a802710c9)) (q (w 0x1322258c4b10c76 0x216a25ac35d02c6 0x1941ea83f50e52 0x58c3b584c3056a) (w 0x218225bc51103b2 0x12d442884b7148e 0x25ac27781290622 0x21945f584af1096)))) (q (q (q (w 0x2d22257c4b110b2 0xf5435784c31236 0x12ee3948243096f 0x125c188876f10c1) (w 0x215a26ac85110ca 0x1354429886509de 0x141e2ca8a2089ab 0xffc59280030205)) (q (w 0x18c42638bb51006 0x1bdc50245098912 0x142e294856d0aa2 0x120a094ca470251) (w 0x165c09481b909ee 0x281c18886310c76 0x2194201849709a6 0x19c11d85310a8e))) (q (q (w 0x215c257879109aa 0x4a427788528253 0x2182094c86510ae 0xf2c094882d03be) (w 0x1024292412990ca 0x18c4288842f0832 0x4a425888588623 0x216c59688608253)) (q (w 0x6dc51241298252 0x18e40a38a40836f 0x92616782488797 0x66a063c0c9018d) (w 0x18d415d40c9830a 0x51c31c84ca8577 0x17402b866a8813 0x120e094886280af)))))))) (q (q (q (q (q (w 0x12be31881351521 0x12c631884890981 0x1356213850d125d 0x130a01dc03b06e5) (w 0x15c415d43738932 0xb740a0831c8577 0x2f41d345278c72 0x14be2588bcb0eca)) (q (w 0x1eb2299c2a90ba5 0x45229ac849066a 0x243a08ac343050a 0x44433542eb85d6) (w 0x273c5d6410b8216 0x2e74242860907da 0x1be40bc8c148223 0x53404a8099033e))) (q (q (w 0xf541e184b108b2 0x1a9c3fc85510b86 0x44c36986d50d36 0x74c3f983750162) (w 0x15d429185210372 0x86c29484ed09c6 0x15ac60b887f0c56 0x1eb44ac88ff1092)) (q (w 0xe8204ac96f0356 0x246c25888db0236 0x90c39486af07aa 0x1842b5821b056a) (w 0x6ac04a87ad0f0a 0x305c4b7887f1092 0x2564ac88ff0a42 0x3640308c55052d)))) (q (q (q (w 0x236a04cc2b503ea 0x21fc3f984b50d1a 0x1eb45f5833f044e 0x23fc2b582b50132) (w 0xddc16f409992b2 0x288429a88db01b2 0x1a642ca894510fe 0xa620a6c35b1092)) (q (w 0x64c0c880210866 0x1c8c33d80550caa 0xa5c36486cb0d6a 0x74c3d687f301b2) (w 0x7d404c878503b2 0x18741ad814d0ad6 0x256404a88ff10ca 0x1f4c0dc88a31212))) (q (q (w 0x138c2ba844109e2 0xfcc462409589da 0x14cc2ae40998c6e 0x18dc27082f7061a) (w 0xc3c33a414d85aa 0xc820cfc2d505ee 0x18dc11789a50552 0xff4567814c8533)) (q (w 0xc8422783430026 0xb542968637100e 0x1244246860f0016 0x53624980c50182) (w 0xb541a1830d05ed 0x16fc3a480128553 0x14fc21e83cd05bf 0x2adc1b182ef0a82))))) (q (q (w 0x14296863709c2 0x1244246860f04d2 0x1572186c493018a 0x30418682a9029a) (w 0xff2060c52d0c6e 0x25d40a08013159e 0x201c2ae8321089e 0x18641a5864f0016)) (q (w 0x18dc29682d50182 0x10f416f414d84da 0xbc460f85410a7e 0x67c07780bd156e) (w 0xd1c327834b029a 0x30430c834f0c9a 0xb54296863704d2 0x183))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,954878033323925636),(13,10920940888539839766533),(14,626453277218428258123119820824),(17,139103321096220),(19,2072663),(20,7674638256168252850309),(24,125355601207437),(25,118211795525765),(29,7261870196598804012867087038300167),(30,107598678076773038438522948),(31,3800421132487614603289),(37,1035941177416278159),(38,828754151395762311),(40,609138438975003871658447847592),(42,89464348038143194538647559),(43,14647043593583743614985),(44,139103255044124),(45,93393320049403090404974596),(47,9335137999664482746569),(52,16980287516),(54,6383334645262242160775),(57,10920940906132227260433),(63,1107986675685154966),(66,1855517135364030496),(67,8892407117650882560162),(68,386578382675321619935310031556661039235089),(69,3791284592382553828425722691992756842823565318),(74,76171514127697373000114277),(76,8560329705973458854023),(80,8301967165713808564359),(83,1117016417612955807),(88,1396146123605008409),(90,5132046385135418968484508832571561),(91,8892168410377017901201),(93,129660319644891343849947155),(95,4503148070054836992469201363058833),(96,70126220964837677233250451),(99,41875671899600931417974721689647554715),(100,56826413324834500674486412),(104,188569935585302),(105,8486204919017993052181),(106,557121078272726585324201902213),(107,262463237855234218180017823750),(111,67102098400679855119319182),(113,1335320),(114,68009715161141307633746065),(122,14647106643980540108804),(130,564563529473236297594352902280),(131,954862087519248519),(133,14647012049144898576388),(134,11437512784544503373843),(135,1139534415011627092),(136,616563358426542152355721683106),(138,105016045478050),(140,1085487370991116421),(143,844310773941694655622130622502),(145,11363649242107862130708),(146,623972558484676605462580748319),(147,1080990367828746281),(148,16711581748),(149,75264229494182245739954328),(167,1121500773102297223),(168,963870386419851397),(172,1031444175731146949),(181,136905305038902),(192,3210116305033915244569),(193,968373436358566035),(197,11437512780696078639145),(199,849262534098836176721727119398),(203,4888600521324470866560491344502919),(208,62870046294216368882516103),(209,1337602078234935316),(211,62871189992352237745176712),(212,11363649245956488470569),(213,1121513417351692441),(216,1117002668414541833),(219,272377942209160293484603891737),(228,8449626716386238996644),(231,828749752879423623),(238,262463237855234218179547938820),(239,136905372655785),(240,1085495068981567653),(241,76473745654667421163258044),(244,136905708413129),(245,127558718431395),(247,9187302795410767290504),(248,11806195456742309232669),(249,19275591001400993855382609395498254341),(252,1387164214124494893),(254,10330573038178409807889),(255,31133566480215799031472148),(259,1396163716932083737),(260,828761848849604741),(263,7379400274594278998037),(264,1139543212245672124),(267,32702415028987521927355516847590045967915260461060),(270,9335137996364538290321),(271,1396172513025081391),(272,31435871735624144177979454),(273,250093509865237177021342490644),(275,1121520016569073817),(281,1396146124611641369),(282,1080949682677129237),(283,1035923583082487942),(284,1035927981732978822),(286,30528623810939681727782920),(291,7181353014),(292,2150098842696874520912291057254404),(293,2150098843603716468584700197396484),(294,1607818055877165076),(295,761165517469425716),(297,6198808653876867432469),(299,107598678072269438676803657),(305,2089306092920198452038083394478102),(306,886396201694690895436865437737),(309,126034243319974085320417305),(311,11363649245956354228265),(312,25692367197708000082165768),(313,102266259734690),(314,7261835529744121302002566739337220),(315,8892393615649570152624),(316,8301863596116719902868),(317,84626320150167019860426769),(319,1139536065150615580),(321,8892375604550803497156),(323,1139511872942645421),(324,76473745681695617137934504),(325,16980574421),(326,131406069620886),(328,255046176679795871702692831273),(329,107598678076772488547999780),(330,139103255044302),(331,11363649242107258052628),(332,70126220964835477874401430),(333,9224480048822248685746),(339,1085497268139057319),(349,1085494519158989007),(354,841892318282209901978952572948),(357,8892393620598513016977),(361,136905708413157),(369,1387141674136010772),(370,9887945740058032709636),(372,232759326963695735763888185352),(373,1134981879599628360),(374,136902688039081),(377,16711999712),(384,1396149973036613654),(387,609136020496080754006604038278),(388,9150404762424920219670),(389,86871082541081),(392,616563661100750440629106442400),(394,16980295843),(395,855785096552431766),(399,9076653869361651949718),(407,9076811512392852299977),(412,1116994424628510761),(413,1117002664724045849),(414,619044377177806118267718877362),(416,126035017979635242799349786),(418,881448370804924730888380129353),(420,124825059259460919809728537),(422,136904768413877),(427,8892393607403165769904),(428,70125999540869394259697826),(430,1013428127551529120),(431,557138912068617926376649146470),(434,968389381894627481),(435,8449437548707872874653),(438,9335034403677772824780),(439,860291444757594268),(440,8781690632659889864870),(441,67103426737414140121596054),(444,8486484173537817460935),(447,1013428127551193233),(451,40878324964733229750245667908300718214),(452,12819284126),(453,15975497418159247663142),(454,1035950524204638342),(455,9335137996365679403184),(456,15827828880634030923796),(457,138003139313814),(458,6715326495144419672197),(461,1491011),(462,122060220711091),(463,1139528367697477686),(465,257513593355233567821487407121),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(474,31133049917337438513209366),(475,102762421292392473237463065),(478,1085497268072390820),(482,1108013067185733795),(485,999917329071923359),(487,564565040962561214757110710404),(488,1026937276696404100),(489,616566985794377865346520776836),(494,217903744076398367667885776903),(496,35666558688424741988196377),(497,1085491220154228769),(498,12027664488512367419398),(499,136904567349449),(501,1139543212379906212),(504,8449622213886123122823),(507,999917328669024391),(510,963883583378350214),(511,1035941177416278150),(512,9076843046386605293731),(514,1139543212245418147),(515,1085493418573504675),(516,8191322758108935544991),(517,59487516885898082986233986180375166999),(519,89464347903039054343864345),(520,812120101089506725772176728089),(521,10330573020586223763473),(524,1121518367436062918),(527,1013428126947205273),(529,923326993851793540),(530,932334193106534532),(532,986377388634980484),(533,119860593524899),(535,9076811512392852299911),(536,9076811514592211124359),(538,2031703),(539,7896021699202881994838),(545,7896030706402270937174),(546,13208332683068297371689),(547,7895895594564756512854),(549,1085491220153835665),(550,16711999672),(554,732891939128613175295111102489),(555,1040455223410835663),(558,136905372770488),(560,1108009218089869462),(564,93997782959226897801060393),(565,8892371098751414640836),(570,136905372770519),(571,4564074537305577696359785356640388),(577,1474612),(578,9187509990133973196998),(579,76473745654667421163258040),(586,981902380739747986),(588,8043748802220925706402),(589,136904566972569),(590,103366958029716727928602697),(591,1531272257522401300),(595,262470492295739760873408970758),(599,9187478468235585904793),(600,1121518367436087494),(602,8302003220902126755993),(603,89770933429067899971493926),(605,302206466937805720125092042900195741319176),(609,122060220711062),(612,1013428127551529110),(618,75264118786714899630956744),(619,123155771564057),(622,16913490106),(642,170427993726998),(643,136903627710633),(644,338959457383062722418198393995463910162582),(645,19608202276107172244603082199141761049),(653,123160269275294),(659,968375087236694163),(661,15302434965),(663,75263823593770421912248452),(665,131957436039359),(666,1135044007710490648),(669,136905372393641),(678,1031424932129742981),(687,1071984270166769830),(698,138553096519884),(702,136904701452472),(721,107598235323386772274356229),(723,8191322743814277611670),(726,200118431744044),(733,55617266207344130883035289),(734,76473671863186975331123381),(735,1135039063399170220),(736,1135037413527748780),(740,1648378493358686254),(745,131957436039342),(746,131407076245678),(761,2352977417162469306897847113949204),(762,8560320698775009263749),(776,7010591510957722427527),(778,5132071149981424160061995609325730),(804,257522057164172478927826354196),(810,13134545706772720951337),(815,139103657238630),(818,1751936540138848260),(819,105015844151461),(820,1769950938648330244),(821,1787965337157812228),(823,126033542186047456325828627),(824,1823994134176776196),(829,3514653),(830,124826092160020613624643610),(831,3547445),(832,15348087403687419478024),(835,3350797),(842,3514649),(843,3547417),(845,3481959),(846,3416349),(849,3547421),(851,3514655),(852,1400666216913584157),(854,3247018816873397919775),(858,3481897),(859,3547433),(861,1783483730447679532),(863,5866771764703707332743),(871,1387155418165714973),(875,3547447),(876,74357461301979076927676551),(878,1026900988382969956),(881,136903627448473),(884,3547457),(885,900800198816596040),(886,12544240880419002884121),(888,954843394345042004),(890,3481929),(892,138548264091780),(893,14610298737421724516418),(894,131951194325124),(895,963850593599782998),(898,9187491976835109216406),(902,136354543026333),(907,8892375605650314944687),(908,819735405523927094),(910,684627416702812184),(912,3416421),(913,3481957),(916,31133566412661804285370376),(919,1013428127618302111),(923,123155101302916),(929,828750302635278469),(931,657604719426961424),(937,138548934582325),(938,3383679),(939,107598198429891477224464425),(946,1121518367436087446),(947,8892362091552025682056),(951,136905372655817),(952,68915560935102388437680265),(959,8892393607403165581487),(970,824258248953725061),(971,136354073264332),(979,63475357754257671850197139),(984,968391031162069127),(990,8892362091551219982469),(1007,711649014467035166),(1014,70126220933327874010955926),(1020,13208364209366676987945),(1021,100616253898804),(1022,11437445230550093045801),(1027,8560329705973257527462),(1028,126033763704625420093005844),(1032,287233222680611878381157646344),(1034,75264044810566526567694486),(1036,1026937826452086931),(1037,59542843625801021925785608),(1040,616563056637840618469367021703),(1044,900803498021822473),(1049,8892344063958369771656),(1084,9335137994716411928752),(1089,7859141737249454235781),(1091,1026940575633997924),(1092,8892362086054467592393),(1095,846777897163571333),(1097,26599504284276740992450580),(1099,26599504284276740992434184),(1100,1139511323186667673),(1104,136349240836228),(1106,626473526762809314453939830934),(1122,74357498236005667501957255),(1130,139103522553884),(1143,139101643276316),(1148,139104328884252),(1161,103367511432038939215175702),(1162,14093843957549575659582),(1163,11363577188362450542617),(1164,3383639),(1165,3383607),(1166,217896187293743957622208512008),(1167,9076626847213997441172),(1171,626470506219336877185846263984),(1172,131956026753228),(1173,11437373172956055117855),(1174,12544308435513730736148),(1176,2109620692289638961272484285153300),(1177,10330559503190271901704),(1178,959382182840926341),(1184,8301863582922177691784),(1186,136902688047273),(1191,1391646373744869408),(1196,16711999689),(1201,3416405),(1203,9335137996365948010692),(1204,136905372541112),(1205,101715093651496),(1206,1013428127148531847),(1207,136902688022697),(1208,62870636653085369849487502),(1210,131957435981998),(1211,1112492474403037332),(1212,67101249760377172994998414),(1213,10957829906074121445417),(1214,16711868600),(1215,109963511513160),(1216,16711614647),(1217,846777897163399315),(1219,3416373),(1225,2924885),(1226,11806195463339580317725),(1228,9334881264245931221140),(1231,10330573013989154013204),(1233,3383655),(1234,8781695141208258961583),(1235,9335137999664684245200),(1236,136905707921561),(1237,107900983300638041969311782),(1240,1121500773102297238),(1241,8892402627796627202245),(1242,1013424278723928224),(1245,7932928714643804045462),(1247,16712007911),(1248,9187433413538822389784),(1250,170427993702438),(1253,9076816018191838306482),(1256,6789217058628868120709),(1258,1139514621721690274),(1260,1121499673590669476),(1261,9335097462319832735945),(1263,170427993727014),(1264,102762421305909871135760404),(1266,981897982156275784),(1267,3514711),(1269,8892393616748611764393),(1271,102762974757773327792111636),(1274,11437661434118532382758),(1276,76171219038349435975893196),(1278,3514697),(1280,9187509989583680348329),(1281,8560320698774204096645),(1284,8412616117598292582454),(1285,846777897297813668),(1287,1121496924677243028),(1288,851279847053607069),(1289,16644841629),(1291,139103656787996),(1292,1121499673590669445),(1293,828761849185280148),(1295,26599504225741491178561561),(1296,16712007895),(1298,93695551328666361425813529),(1300,26598397344524330000916488),(1302,2109588490735310590562870363340808),(1305,15975263202941212065817),(1308,72845455256526777146785932),(1311,136904768299161),(1314,93998336303003415255498774),(1315,1085491219684516000),(1322,118211795779732),(1323,122060220211335),(1325,89464347903039054343880729),(1327,1040455223679312073),(1328,6715317487940734992405),(1329,7822122132367738052740),(1330,2150128559605231334346751075393563),(1331,136905372786872),(1332,12819210398),(1335,1108009218089869510),(1336,1117010917370028164),(1338,292188911588502819581324345364),(1339,900799093062967305),(1340,138552827691103),(1342,1121522215726686392),(1343,609126650177158998776142250116),(1346,33551491928950896100589612),(1351,6789217068524942598277),(1352,1108007568822427798),(1355,124828933210833736237334566),(1356,846777897163235461),(1357,1139548160853319868),(1359,9076843046387410083975),(1361,1022420481855627428),(1365,68010268423848631332905102),(1366,8449437547608159715461),(1368,9076626847213997645974),(1369,1085497268072390852),(1371,8523251547150365401238),(1372,131951059410985),(1373,9076816013242291151026),(1374,67102172214685994126139542),(1376,3246874675845187969032),(1378,1080961229026295973),(1379,1026918033095172228),(1380,6494006103054195196039),(1381,103367511432038389325045782),(1382,16980574365),(1386,1135007172259405847),(1387,1130533264211607716),(1389,1135032463845400645),(1390,1108007568553951367),(1391,886400735277397602011667947561),(1393,9150553446643297149060),(1397,1819512527466668073),(1400,108312969494662),(1401,84628054328766330044620820),(1402,76473671809121789301661864),(1404,10367538570177045381128),(1405,74356870862035935812698271),(1407,72845418376549429549342860),(1411,981902380337037398),(1412,8412679160296561352741),(1414,122060219670551),(1415,132506789404744),(1416,8560329699926614810760),(1417,14094388899703167893566),(1419,1535774205734699037),(1420,125357748953220),(1421,8412674679794329354372),(1423,1139543212245352635),(1425,76473782548131927001776290),(1426,68916815457832183499653268),(1427,2941239),(1428,13245293703768039637030),(1430,16712081639),(1432,15827450544176243048456),(1433,11474018942780788867080),(1435,108202698242201285109932073),(1436,72845455265533976401526924),(1437,999917328065290393),(1438,16712007863),(1439,609136625549358428175966994566),(1442,70126110207823587592184006),(1446,8523395679379461947524),(1447,72845455265533977341075596),(1448,64382089111547529435299997),(1449,11437512780695877181465),(1450,138555311210687),(1452,1013423729102028959),(1456,4300366066397728973297321344311428),(1457,1026929028479910053),(1458,564556275180358766082282168468),(1460,35667112162821040121487401),(1461,609136020496080754009288392838),(1463,828750302635262087),(1464,68915560935102388437680260),(1465,8892375604550803300525),(1468,1121531563320582328),(1469,52896666541324006669254792),(1470,1108003720128938134),(1472,123159933731020),(1473,103366958029716727928528918),(1474,609136019573626447386241253544),(1477,6678405983748827086872),(1480,1035925232349929606),(1482,8892393620597372477615),(1484,1085491220154228896),(1486,136905708314825),(1489,131407076245681),(1491,1387155418031472669),(1492,8892375602350102446216),(1494,1031441426750709908),(1498,1108003719927685270),(1502,11437512780696078508057),(1503,117112082899092),(1505,16711999717),(1506,7416419880578728534151),(1510,74356870835014338048475289),(1511,9335137996365948010660),(1512,574473397570472581674774593668),(1513,86441664338046867067813905),(1518,7932955736241568268438),(1519,1013428127551135879),(1520,1121531563320352952),(1525,16711606425),(1526,7822320299543273734169),(1528,999917329071923353),(1530,1117009261793714201),(1532,954848886466486293),(1533,9076622342514455814294),(1534,1135024768070254681),(1538,103367511432038389324652566),(1543,103915929854108),(1547,16711606453),(1548,136903627546777),(1549,1121531563320213673),(1551,70126147164364328548991125),(1553,881448370657337264749968695332),(1556,138555176714409),(1564,169878237913126),(1567,89464348029142593159110664),(1570,828750302635253896),(1573,136904567234744),(1577,1035947774888738918),(1579,954875284611965077),(1580,136905372278937),(1589,9335137996365947764900),(1595,810733705034899477),(1597,1085469776657326242),(1598,1031427681043259561),(1599,860288145685758111),(1602,9335065931073784709160),(1605,1116993323573371012),(1609,1008906932516479108),(1610,6789226074075533926550),(1611,7822243731756700311687),(1612,1116978479696093205),(1613,1008892088639201301),(1614,5829873772402676318229),(1616,136904701313193),(1618,74357830281905344559308966),(1621,1117016417277452433),(1625,116561655931012),(1634,1265575820882534422),(1640,139104865755342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2671198 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3c2d989d91219 0x8bc139820b0a7e 0x53606080110a5a 0xbc429f85b30a65) (w 0xa64190831d04e6 0x30400882d5017a 0x5342ae8807089e 0xbea05ec6370a5a)) (q (w 0x67e105853f051e 0x13744ed864b0025 0x50406283fd0c32 0x2f40cf82730532) (w 0x534403855d089e 0x18dc00580110182 0x2aea05ec2d50a5a 0x109c17d8273092a))) (q (q (w 0x14fc1fe8c1f0b66 0x306001820d1406 0x174c2d78cb30a79 0x157402783f90532) (w 0x18dc04c8231100e 0x1bfa062c52d05aa 0x2f406286f10002 0x7941f58822818b)) (q (w 0xff4403414d9056 0x275411789a50ba2 0x8345018c1f05f6 0xb5429680c50006) (w 0x16fc1b18272818b 0x307c1e4819f05f6 0x280c06085410a7e 0x79c11883a7041a)))) (q (q (q (w 0x18dc2ae855b134a 0x30605e82d50a5a 0xd460f80990749 0x14b4105819f0a82) (w 0x12520cfc0bd05aa 0xc841a5861909b6 0x18dc1188807009e 0x1be405e82d50a5a)) (q (w 0x67c13980c5017a 0x186426d800883cf 0xbec2df83470b96 0x150429f8c1f0792) (w 0x9cc0f3820d1406 0x30416a852d0c6e 0xff2062c19f018a 0x201c02783a71406))) (q (q (w 0x31411785d10532 0x30405e82d50a5a 0x101c20040c1829a 0xa0c00740c59046) (w 0xd2c30c848b02b2 0x15641fe804f0642 0x1c5c5b9827305aa 0x18dc06080c50a5a)) (q (w 0x83437c41598b96 0x17d41d241e78462 0x16bc0f342698a82 0x5642b0823104d2) (w 0x304062852d017a 0x9a4578853d0c6e 0x14b40ac85610462 0x18dc06080c5017a))))) (q (q (q (q (w 0xe9c106826882b3 0x14b42ae855b0462 0x18dc06080c5017a 0x9a410686fc83cf) (w 0x13c14c89748507 0x14b41418231100e 0x30406280bd05aa 0x1052027c1e70c6e)) (q (w 0xf041d3853d0bb2 0x13c0ac80991406 0x18dc06080c503ce 0x1be2027c0bd0a5a) (w 0xa0c106820b0c2a 0x122430c80bd04d2 0x18dc29682d5009e 0xfec4624099829a))) (q (q (w 0x172c2df40c18c6e 0xbec29f800906c6 0xe9401a8af10792 0x16bc37c40c58a5a) (w 0x150429e820d0dfa 0x67c13989cb018a 0x15842ad83c5045e 0x26405e82d50c6e)) (q (w 0x316296804f0182 0x8bc65286530b7d 0x272c24782730c32 0x307c1e482fb0012) (w 0xe9c10685410a7e 0x2f416a8637033e 0xfbc29680c10132 0x2f602780c507ea)))) (q (q (q (w 0x1c0f281eb17a1 0x26406283ef017a 0x13e296804f0182 0x2660c3850f1555) (w 0x2f6105836905f5 0x2432060c1bf0f5d 0x13e02785710ae6 0x31607680fd0df9)) (q (w 0x5363cd80010f39 0x5663bc81c10fcd 0x61e464800111b1 0x14920cfc1d103dd) (w 0x13b43cb41e78a1a 0x291418041eb89c6 0x82e23e811b099e 0x208a0c2c1850365))) (q (q (w 0x13bc08741b3880a 0x8be2778294821f 0x110a118c28105c9 0x144c1e542698276) (w 0xa3e28b84ae8507 0x95a072c1d301c9 0x123c21842578c36 0xa6631c8afa852b)) (q (w 0x308a154c61b0689 0xb2413a42df8c36 0x63e315818e84eb 0x2fa08fc62b023d) (w 0x10ac1af40bf8396 0xc3e07d83ce861b 0x2da2190c56d08a9 0x18ac01d433f8c56)))))) (q (q (q (q (q (w 0x7ce07481f28077 0x2192044c1bb0111 0x1420ddc7ad01c2 0x1462f1855d053a) (w 0x11621a1c9b313f1 0xefc186434588c6 0x151c23582bb14be 0xea41b287188577)) (q (w 0x118c443430d874e 0x445f434788da 0x445c434b919e 0x220c187434f914e) (w 0x25fc127849b114e 0x159c31f860b0c12 0x93e42883330c86 0x25fc12781ab069d))) (q (q (w 0x142127c8510666 0x156c10682050032 0x2acc1de852d0c6a 0xcc465040198ae2) (w 0xc3e21c872e80a3 0x1d0c0ba804508ed 0xd3e09a841f03a2 0x23421afc4791671)) (q (w 0x26a40944365804e 0xef6236890e8743 0x1fca1dfc45d121d 0x81c11988db0a26) (w 0x170413385d48467 0x9544fc89eb08a6 0x11cc5968833090a 0xd0a12ac59109da)))) (q (q (q (w 0x2ea43b385f91626 0xf541c68045097a 0x279c280847304aa 0x12b436b875d0daa) (w 0x2e0a12ac591165a 0x23fc12a88b909a2 0xddc614890f165a 0x189c08d8c051196)) (q (w 0x95636a89e70a02 0xd0e47f8a67121d 0x7e4137835504ca 0x212419b83bf11ea) (w 0xb2417f891104aa 0x1b4c34d86d1130e 0x7e63d688650466 0x243a119c1e9121d))) (q (q (w 0x2cc436542558ede 0x1d9423084fe84cb 0x10e4292426f8c62 0x86410a81dc86ab) (w 0x1b9c180810d0732 0x24cc34786951236 0x1e1400b8061056a 0x242409f81d30df2)) (q (w 0x43608481b91146 0xcf42968b9d07fd 0x4340a580c30c32 0xddc313841915ba) (w 0x18c431d815310fe 0x4a44be83311092 0x24cc66285f28187 0x105c45c806709a6))))) (q (q (q (q (w 0x54c3f9814b14ae 0x4fe084887f01b6 0x12fc09f81450219 0x14940dc80c30922) (w 0x212443f83770c4e 0x30e094897d0662 0x243a086cb2d121d 0x1ca409fc8f508ea)) (q (w 0x18415a810d11fe 0x14a409f41dd87aa 0x86c369869b0aa2 0x9c209fc627144a) (w 0x2f0c45c8adb00ce 0x1fcc09f88ff07de 0xf540ee878503a6 0x18ec2b383770372))) (q (q (w 0x25f419888490c62 0x183c061413f8252 0x149409f84c30832 0x1e12061c0db10fe) (w 0x1a543f981fd03a6 0x2e9c26986cb143e 0x30c12a82c91172 0x21fc29281b901b6)) (q (w 0x316415a88488187 0x261c370890f0732 0xb243a98785174e 0x30c3d683a103b2) (w 0x6e43e9863106ee 0x2e62061c87f0a4a 0x1c143f9413f83f2 0x856614884883bb)))) (q (q (q (w 0x86642481df121d 0xed419ec4f10fa5 0xbac12881c8876b 0x22e45cc809511ea) (w 0x181c47f81f9076a 0xcd4465863b137e 0x236c08d833110ca 0xcac43f85350432)) (q (w 0x21244878591042a 0x243c19a813e812b 0x133c1f087f3039a 0x2540c087d30c5a) (w 0x219410c88db0a6a 0x854195887f0662 0x1b54103413f9092 0x187c09f88b90722))) (q (q (w 0x86446d80950376 0xcc4195886510fe 0x212410a8535066a 0x19c26882e8812b) (w 0x43447f413f86ea 0x8ec3f981250303 0xe820ddc377012a 0x11f413188ff0c5e)) (q (w 0x12740c041c9899a 0x33425187011232 0x186c0e4810902e2 0xccc1df88f515b6) (w 0x140420180950252 0x11f40dd81d106ee 0x15bc61f41cd899a 0x81e27a87d283f3))))))) (q (q (q (q (q (q (w 0x245210ac6c3174e 0x12cc1eb86fb0b92 0x246c48c87550316 0xddc3168909042a) (w 0x143c28a8575085a 0x3d439f85010376 0xb2430f81f31146 0x254266847d039a)) (q (w 0xf6c0c7849c81eb 0x133423e821b0ada 0x3d40688aca8317 0x18b404a81cd0316) (w 0x602068c3770a02 0x3d61bb80950522 0x15d406884ed1195 0x3460dd850f0a2a))) (q (q (w 0x14540e182070ae9 0x1a3c3f9815b0a1e 0x19c2688349027e 0xddc06887ad0236) (w 0x1ca2068c0950a02 0x160c47f88f507b6 0xe84321890f0c5e 0x4fe04a8065056a)) (q (w 0x4fc3c2844b121d 0x4fe17080d10666 0x2540c0c03f0301 0x15d4231890e831f) (w 0x138c29284ed0377 0x23fc09287f303a2 0x8ec07a88f51786 0x21941bb80d1012a)))) (q (q (q (w 0x6043d641258666 0x49604a88cb024a 0x2cfc0668a9f0d7d 0x18bc29685730942) (w 0x98c25c88ff07aa 0x11f431682ff0476 0xff20c0c7d3099a 0x2a7c4bc8b3f08a2)) (q (w 0x18bc2968573018e 0x1bd4253840c818f 0x62c11086d30a06 0x23fc2b683db0ffa) (w 0x5bc3e98053018e 0x8ec48480cd01ce 0x125c20182ff095a 0x11f443282c907ba))) (q (q (w 0x31e0908109099a 0x88408f85030115 0x86c2b683db0316 0x23fa045c4cd08fa) (w 0x484063808b1786 0xb241ee861f1212 0x254266847d10ca 0x602045c8f503a2)) (q (w 0x261c4b189e7174e 0x22c28286d10daa 0xddc068809511ea 0x1ab43f9861f0592) (w 0x63c3d6813f10ca 0x4fc43280f5099a 0xd0a045c18f0f5a 0x49411387ad007e))))) (q (q (q (q (w 0x22e04a808b1196 0x246c3fe895911fd 0x13d43e98ba70d86 0x219416480950aea) (w 0xcb443f83770666 0x143c5cc890e818f 0x31e0e88b59018e 0x232c27184ed0ae9)) (q (w 0x31e0e88b59018e 0xc3c39784490ae9 0x3460e8841f051e 0xcb407ac08b10fd) (w 0x4861de81ba823f 0x236c092c08b1171 0x11cc487413f81a2 0x2a4052413f827e))) (q (q (w 0x7bc55e81af020e 0x4cc1968c1704f2 0x137c271813f10fe 0x484213850f09ce) (w 0x7fc47f40a583a2 0x254625857d11ea 0x25043a18b608153 0x2ff453a810902e2)) (q (w 0x219430f80e70152 0x236c31280950476 0x13b4465850101a2 0x14542ba84f50fa6) (w 0x74405285250a1e 0x1dc2054cbeb10fe 0x20437c8c4b01d6 0x20403881248103)))) (q (q (q (w 0x34446d80950476 0x182c5478beb10fe 0x2a417083a103a2 0x250409886f88103) (w 0x182c5478081188a 0x74405482e10742 0x31c08f88b88103 0xd0a054c0d111b6)) (q (w 0x24b43808919093a 0x1f4c280861f01ce 0x236c465847d09ea 0x3445fe88b90152) (w 0x143c28a857509da 0x31e0e880a50a4a 0x31c0948c1701e9 0x31e06888db1172))) (q (q (w 0x15f403e838d0209 0x2040e780c71896 0x34405285250152 0x25a4487408183a2) (w 0xe0435681c8814b 0x2fac3f9887f15aa 0x2544be88db17fa 0x22e411388cb0102)) (q (w 0x5e45e940a9814a 0x1c421287850196 0x14740b4816500fa 0x182430584d90836) (w 0x16245cc87bd08e6 0x11a447a890f173a 0x7541ea895911fe 0x2e9c23e87d3097a)))))) (q (q (q (q (q (w 0x29e416486271056 0x261c08f88b915aa 0x1b544f386a70da2 0xccc43288db1256) (w 0x2043f98381012a 0x1c6054832d10fe 0x23d417581691759 0x6a03ec8cb1172)) (q (w 0x1f409182750ad6 0x86c48781e90c12 0x1a6c038895911fe 0x1b4436989870d6a) (w 0x236c08f892b1172 0x2043f98381012a 0x2194196887f0592 0x2ed200dc0a90666))) (q (q (w 0x15d422b831102c6 0x122412a84e309da 0x1c600d86310152 0x9bc210843b0185) (w 0xcb40ea81630a42 0x1c4465801b0152 0xaac2bb85e880fb 0x1b843fe839911fe)) (q (w 0x1b0c4c3890f1236 0x1f4c3a98ba7037a 0x14442ba84f5087e 0x25403e852503ce) (w 0xb2404087f30702 0x232c00d832d10fe 0x2a4199886500e2 0x1f4c354830480fb)))) (q (q (q (w 0xb2454884e70212 0x1f428f84390376 0x6c31880711196 0x21fc43286270702) (w 0x1fcc054832d0666 0x44c0ee401b8102 0x1c600d87ad0212 0x291c3b784d50ae9)) (q (w 0x1f64878b2d09da 0x15d4088845313f1 0x163c2398b9909c6 0x1f446d808b1172) (w 0xcdc415890f09da 0x25411d801b05fe 0x22c4be88da80fb 0x1f603e80a51172))) (q (q (w 0x15441ea85210961 0x14a418086d30d36 0x160c47f88f50436 0x28842b3890f165a) (w 0x22c46d848900e2 0x25403e862706ee 0x1fe42e189f880e3 0x138c2ba407d8a62)) (q (w 0x1a6c03e88f50222 0x86c27683010da6 0x163c23988ff06ee 0x20ac08d890f165a) (w 0x22e405283370f5a 0x8ec00d82ff00e2 0x95446d407d812a 0x1c603888b900fa))))) (q (q (q (q (w 0x1f620a843b1689 0x20603081c71459 0x14c28083e302b5 0x1a544f3841b1226) (w 0xc0410586d507aa 0xddc10d811b099e 0x11cc47f88db0c4e 0x243c596858f0ede)) (q (w 0x232c00d87ad012a 0x42448e40a580e2 0x1cbc28981b90986 0x2b0422d83d50fe6) (w 0x2b6c10d84110a16 0x11d447f856711ea 0x2540338b2d1442 0x189c00d87ad09a6))) (q (q (w 0x22e404588db06ee 0x243c03888cb014a 0x102c3f9407193fa 0x15b451283010606) (w 0x1cc408688ff0436 0x189c1bb80710daa 0x29445c808b11b6 0x1c600d87ad012a)) (q (w 0x261c09180dd04e9 0x1b4c34d86b50da2 0x1c2c2ff8a328117 0x3840fa83b70446) (w 0x305c09440a589a6 0x1c443f80a50153 0x6c3d680951172 0x305c43f40c391ea)))) (q (q (q (w 0x36419e40c780e2 0x6c3d680c710ca 0xcf2063c0c31196 0x19c60b8865047a) (w 0x25447a801b0f5a 0x21fc06188cb1172 0x42413240cb80e2 0x19c3e98509052e)) (q (w 0x219447a87ad1172 0x2cb460b84d509e2 0x6fc04a890f018e 0x134446d82830fe6) (w 0x30c46588b90196 0x6c3d6807110fe 0x6c169890e8037 0x6e038887f0c66))) (q (q (w 0x1c443f86330465 0x23a4488801b8036 0x25600d88e880e3 0xb5407b80eb14fd) (w 0x11fc24084a68187 0x26ea063c49f0942 0x70c44b40cb85aa 0x2332068c0670766)) (q (w 0x37606d87c309ee 0x1f0a07ac4f711b5 0x37446680f501a2 0x2da06ec4d311b6) (w 0x24451c40b7857e 0x41e2888b3a820b 0x1262025c4510095 0x253c173410d8856)))))))) (q (q (q (q (q (q (q (w 0x39c088c2c906b6 0x13942798b068237 0x37606e88ba823f 0x48614a842f001d) (w 0x496296857116e5 0x191c167837d0681 0x1824192891e8253 0x4fe16882488263)) (q (w 0x1ff20adc0e103fd 0x2ea2045c2c90116 0x11cc4da838d008a 0xfa42888458808b) (w 0x10c020831682cb 0x5be591848282d3 0x23320bcc02b0849 0x9c4674181804e))) (q (q (w 0x63e5f5879a8317 0x26fa0d7c0011199 0xb8419b41bb8afe 0x73660c84828393) (w 0x7760ea80f316c9 0x79e3e080010f85 0x22d405284ef118d 0x23c45f589590f52)) (q (w 0x7a6422801b0906 0x2f0c0f483270899 0x1f1a0ddc87b0376 0x23a20f4c7bf014a) (w 0x6ec47241ef804e 0x7ce1a684828377 0x157a0ddcb2d0375 0x2392103c5cb07ea)))) (q (q (q (w 0x6bc45e420b89de 0xc1409f8300835f 0x1ea209fc2ff0736 0x13cc0044215965a) (w 0x8665a684c307ea 0x13dc4c38ba70f9d 0x141427786d1118e 0x86616482190212)) (q (w 0x86428884f31251 0x2cb401388d709ca 0x8660dd862f0742 0x88645f8ba70f8d) (w 0xbcc07182190129 0x62c47a4215842a 0x86601380948317 0x13bc04a4223919a))) (q (q (w 0x2cb4119c8e5044f 0x34606d80d08493 0x95627a84e71251 0x6a06ec0dd119d) (w 0x134c06887cf09ee 0x231c45a88f1042a 0x239412489590ae6 0x26fc2418051108a)) (q (w 0x4ac31f4051965a 0x6ec17f862f137e 0x144170821502a6 0x4ae000807080a3) (w 0x235a0ddc3310905 0x18ec3188215804e 0x92600d88b50b2a 0x13bc05a85210089))))) (q (q (q (q (w 0x144510863b0c0e 0x92400d89690b22 0x4ac51088a8808b 0x89c45382490b22) (w 0x532022c0450493 0x6c51f863b0c62 0x98e1248595044e 0x442132c96f0905)) (q (w 0x113c3e185e70556 0x2d40dc836d09ee 0x25145cc847309e6 0x18c41cf860709ca) (w 0x235c17685950c76 0x18ec318839f06ee 0x11400d800105da 0x98c07082490b2a))) (q (q (w 0x11612482650c3e 0x11410c85071175 0x29ba022c2270492 0x2dc01440b58c62) (w 0x18c4244832e8433 0x6ae0d5848284c7 0x7ee1dd81fb0c91 0x20a132c88f0905)) (q (w 0x120a137c0b30052 0x13bc42440ff81fe 0x2ed46424283906e 0xb92148c63109ca) (w 0xd4c08581930d0a 0x9f40e986590fae 0xaa43b4805d0b56 0x1c8c0fe815702ba)))) (q (q (q (w 0x1c2c38386970d46 0x1ed4129893113c2 0x1e3c24b8bed1062 0xecc028883f0a52) (w 0x6e423d860f106a 0x55e5238c848217 0x159c27284f70216 0x11d441e86310c76)) (q (w 0x13dc12988928217 0xa4408481570372 0x11d441e83b30216 0x2fb441a84e5108a) (w 0x42e3c78283092e 0x2124085876f1089 0x20e401388488217 0x191c0be867c84a7))) (q (q (w 0xec08e866b0d76 0xacc48d89a3060a 0x46c0fd86c3055e 0xdd4073835b174e) (w 0x14a43eb87690f6a 0x6e40e881d903aa 0x20c423a8157107a 0x18ec2b384e51082)) (q (w 0xb24028883f0c56 0x187c4248beb105e 0x18c408589a90906 0x13bc41b403b84a6) (w 0x211c42488450076 0x3cc241403b9076 0x42e4d8848281e7 0x120a08dc2d90905)))))) (q (q (q (q (q (w 0x804241411d9432 0x7ee199848282af 0x120a100c2f50905 0x824241425385f2) (w 0x9f618f84828413 0x120a141c2f70905 0x3ec2414291864e 0xabe17d848281f7)) (q (w 0x40a159c2fd0905 0x3f4241410385c2 0x3b6076848281fb 0x120a075c0eb0905) (w 0x3dc24140ef81de 0x406080848281ef 0x120a16cc2f10905 0xc8c24142038406))) (q (q (w 0xb9e192848285cb 0x120a16ac2d50905 0xd8424142d785ae 0xbae1b1848285d3) (w 0x120a102c2050905 0xbbc241420d841a 0xbbe1b5848285db 0x120a178c3690905)) (q (w 0x282c24142f39332 0xbde4ec848285eb 0x120a17cca110905 0x2a6424142fb941e) (w 0xa1e143848285fb 0x120a182ca1b0905 0x247c241431193aa 0xc8e5588482863f)))) (q (q (q (w 0x120a192caad0905 0x60c24143279546 0xcc63ca84828307 0x120a199c5bd0905) (w 0x206424143378ee2 0xd065a88482867b 0x120a0a7c14f0905 0x2bd42414343902a)) (q (w 0xd3641084828693 0x120a1b0c3670905 0x2fec241436393a2 0xda62a6848286cf) (w 0x120a1b5c2e1181d 0x22642414375914a 0xe3655b848286fb 0x120a1c8c2e118ed))) (q (q (w 0x260c24143b59716 0xef663e8482876f 0x120a1dfc9770905 0x280424143c18b76) (w 0xa2617082888787 0xdba00ec01d0905 0xb841e9436f85c2 0xf165b8848285c3)) (q (w 0x120a05ec0bd0905 0x13c24140c5818a 0x6600c8482809f 0x120a065c0cb0905) (w 0x10dc24140c38186 0x4c609884828793 0x120a092c1250905 0x14446041dd83ba))))) (q (q (q (q (w 0x264c37643cb9192 0x19642d582a9079b 0x86c59487f8879f 0x446843d38c56) (w 0xa9405943d78796 0xf6e17c81d7053a 0xf7645b833b15e5 0x52c230810d098d)) (q (w 0x2442086c32f0242 0x13b4271801304c6 0x295c0bc412189de 0x24320bcc4a9082e) (w 0x13b4271892904c6 0x115c27788fe84c7 0xe040db43e18912 0x21f447987f1108e))) (q (q (w 0x52c02088330f56 0x98c444876f0242 0xcbc31c83e90992 0x10920a5c3e10912) (w 0xfa42448179126a 0x25b40dbc82702f3 0x1dbc23981210296 0x6da0a5c51104c6)) (q (w 0x52c2e18345008e 0x13243b784730242 0x52e13183e90a22 0x54c1fb80e302f1) (w 0x11cc09085110296 0x98c3b781eb04c6 0x139427984988243 0x5e614482d28297)))) (q (q (q (w 0x268c18185ff166d 0x185c08d810c836f 0x1394494410d8c16 0x94a0f5c35d09e6) (w 0x98e1ce84c302c6 0x9ba144c60b04a5 0x258c162426f88f2 0x2ea162c61f130e)) (q (w 0x291c66840bb82f6 0x7ec14483a0865f 0xe0622e88d686bb 0x27140fd82c704a5) (w 0x90c357891b13be 0xf865f5886e858f 0x5421f1cc5911ad 0x5dc0b981d117d6))) (q (q (w 0xd6c07a87c282a3 0x21bc02d81a901eb 0x23440a8832d03f6 0xf8c41c801700a2) (w 0xb2461c8ba6802f 0x14446881518436 0x5cc106835c82e7 0x22ec43784f70f86)) (q (w 0xf8c41c84ef17d6 0x5e46d8017119e 0xe04196817310dd 0xf820b9c8bb0f86) (w 0x22ec0b988cf03fe 0x33407880f90792 0x23441f18839002e 0xb1a00bc00300a2))))))) (q (q (q (q (q (q (w 0xb40158053056a 0x15b400284470eee 0x21bc10d807b1152 0x5c03c883917d6) (w 0x195200bc05111a2 0x1ad43918241003e 0x3d40d486c900b6 0x2c241f0856b0436)) (q (w 0x233c02888d11072 0xe8200fc8d907c6 0x258c252405b8c16 0x1fe41e9872b0c02) (w 0x1ee1d9861b06ee 0x1f9437482ab1329 0x118c050870b0bca 0x3c63e1811f094a))) (q (q (w 0x246c15581bd0109 0x2844e285e50fca 0x3c408f860108c6 0xddc1a483530cae) (w 0x235c3e1861b0436 0x20e403d85c30766 0x25a445488db119e 0x3341e4863f11ae)) (q (w 0x22ec02d81dd078a 0x14446883e30356 0x21ba00bc1fb002e 0x236400f80170152) (w 0x236c0bc88d6802f 0x236400b838103f6 0x5e46c80170936 0x9413a401f919a)))) (q (q (q (w 0x9616481230caa 0xc4202dc11b0505 0x9c46c407b972a 0x3c607081fc810b) (w 0x18c405a829507fd 0xe5205ac051084e 0x56c4574005800a 0x1444538249106a)) (q (w 0x1e5c0288c5281f3 0x56e28687968247 0x5ce5fc83910f35 0x5e6458825711d9) (w 0x235a0d5c33b0f55 0xf3c0f341dd9836 0x1441eb856909ee 0x79c30281dc83cf))) (q (q (w 0x6ec27780271176 0x3164199863e83bb 0x13bc1a581dd029a 0x9620eec0850376) (w 0x235c63d8591054e 0xaa416f85ab03da 0x22ec2b48529079a 0x1440dd84ef11a2)) (q (w 0x1e7418888d9101e 0x9c40788cf0f86 0x7c0ee82ef05d6 0x2c5c3e141dd804e) (w 0xecc07084f7093e 0x31640a680271176 0x13bc1a58187042a 0x1e720eec1dd0592))))) (q (q (q (q (w 0x426981e7803e 0x427788ba8003 0xf5a0eec02703ba 0x53406e8051007e) (w 0x77401d84ef030e 0xfc0138016807f 0xedc13288a0802f 0xb544138c9505f2)) (q (w 0xcc201fc2e50c22 0xfe01f8c8b01fa 0xea015c02b14a9 0x15a415441fb877a) (w 0x236402883d683fb 0x1962106c34b0ad6 0x16bc2c1853f0c1a 0xd2c6258486842b))) (q (q (w 0x8ec17f808b0392 0x47c231807a8493 0x203c2d782150b06 0x195c03d811e842b) (w 0xe2c20e4257901e 0x179c29587330556 0xf5422782af0aa2 0x182c08f807d04ae)) (q (w 0x22a42c784730c76 0xd2c00b820d0a52 0x23443158249042a 0x83600f879d00a2) (w 0x11cc10e8b631751 0x22a43bb858f10f2 0xc8415582b500a6 0x144468823f0482)))) (q (q (q (w 0x7b411d801f0f3a 0x163c00b88a8842b 0x2a5c357421d8b06 0x18ac106821500fa) (w 0x15ac294821b043a 0x11cc02888d1119e 0x5e27780171152 0x7844d38b1f010d)) (q (w 0x924106846300f6 0x5c2d784ef023e 0x7c3ce880f06ee 0x144468821b043a) (w 0x3c41658776802f 0x3d448b86cb0d2a 0x13bc45d83c30002 0x11420181dd0b5e))) (q (q (w 0x1e7410e80170076 0x2cf44374001803e 0x13bc06e40178002 0x5c2c1858f1152) (w 0x4437853b0076 0x6466801f0f3a 0x5e0f182ed090d 0x2364000c00111ad)) (q (w 0x21e08c8416808b 0xea06ec2610075 0x46c12940f5840a 0x2c9c59b411981d6) (w 0x16e075805a823f 0xd9a0eec3630f05 0x4e445041e18276 0x63c464412f825e)))))) (q (q (q (q (q (w 0x1be037803a8273 0x1c7c07489a304e9 0x3a63ab81ff12f6 0x68e0fa81a303f1) (w 0x3a0fcc25d0075 0x2e020ffc4f909d2 0x1d8a102c5190a2e 0x2282106c1c5037a)) (q (w 0x6f43c441dd83ba 0x3043c342158386 0x6fc3cf40c1842a 0x4ec0a382158fce) (w 0x8fe26b879e843b 0x3ac00a81bd0fbd 0x1d43b1424181ee 0x9263d787df038a))) (q (q (w 0x70400a80750ec1 0x5dc0968249037a 0x5de0dc817116de 0x1ac319820d0fa1) (w 0x325c0268175063a 0xb540bb80fb0482 0x1e0a026c2e70372 0xc7431987d1038a)) (q (w 0x4cc16a806b0086 0x2442035c2e7009a 0x67c07d8175830e 0x2f141a7806b02da) (w 0x38c17381b90142 0x1ae026813302a6 0x109421480a90f2d 0x38c07b80eb0846)))) (q (q (q (w 0x134035827902a6 0xb9c13c404d85ce 0x31fa035c04d01e6 0x28616a8169060a) (w 0x3cc17381b902e1 0x7040ee404d809a 0x4b405481b90fe2 0x1ac173804d026e)) (q (w 0x1cdc1b18158809b 0x1340998137025a 0x1f12035c2e70372 0xd9c1e08779038a) (w 0x5b403a802d0512 0x38c17381b901ee 0x1d6035804d02a6 0x4c405087a70e6d))) (q (q (w 0x38c17380f302da 0x18cc18f40a182a6 0x1ac17388e701e7 0x73c39b40fb809a) (w 0x7143bc80fb01d6 0x6e43f380a10f8a 0x1d4035804d05ce 0x1f141be807080d7)) (q (w 0x136026806b037a 0x3c0ca846f0341 0xc4c02180e5035a 0x66a035c09709ce) (w 0x1d604782fd01aa 0x1e7a050c0430341 0x199c56440d5838e 0xbe4048873705ee))))) (q (q (q (q (w 0x31fc1c180fd01da 0x42c079831d0646 0xb5440988e70c66 0x3543bc82150372) (w 0x2dec18c40fb809a 0x23c63f82f9005a 0x3f4182828304a6 0x204c4738c930c66)) (q (w 0x85406a877901f6 0x3ee02681b905aa 0xa41af846504a9 0x9ba014c09b011e) (w 0xa464586fd12d2 0x4f40a18225053a 0xcdc05741318136 0xfc07e8325011e))) (q (q (w 0x18cc2738c8b1956 0xe1404d81310632 0x3f403a409b85aa 0xdb45aa8b8480eb) (w 0x144319853b0c32 0xea421184250756 0x1d464584290dfa 0x51c16a834105f2)) (q (w 0x69a03ac13d0286 0x66429d8b850106 0x25a4028863305ee 0x208c41387fb08f2) (w 0x26c03a800703ca 0x1f5203ac2d50286 0x1f9204dc78d037e 0xedc3ef81490256)))) (q (q (q (w 0xb541a081bf0fc6 0x2be026809b05f2 0x524098c12b0f39 0x2bc09c8283076a) (w 0xbe416a8341031a 0x6e407d80750136 0x6fc3d5409b809a 0x11e43f741338fe2)) (q (w 0x1040a786670166 0x2bc3ef826d008e 0x6fc08e82f7076e 0x6e407d80750266) (w 0xbbc00d40af809a 0x3ec03a8133015e 0x6a057c04d0372 0x4760c6801d803a))) (q (q (w 0x2ca09bc4790f51 0x53c04d8137053e 0x47400180470082 0x3ec03a80af0266) (w 0x72020c1b9009a 0x1d7c0e087890286 0x3ec0c6804d0f56 0x26043c1401d8082)) (q (w 0x76020801d038e 0x8ac1a6812b0eed 0x3b41b087750e8e 0xc7463f80fd01fe) (w 0x18cc08580f300fe 0xb540e3830b0f06 0x4c2020c01d01f6 0x8ac63f8361069a))))))))) (q (q (q (q (q (q (q (q (w 0x3fc1da8789031e 0x42c07981c1063a 0x38c3d5875f0c66 0x63402682d50082) (w 0x2b1a020c01d01f6 0x1ea423c80b316f2 0x10c024822b05ee 0xc8c07e83b505f2)) (q (w 0x1eac31980f3063a 0x1340dc82d501c6 0x10400e80fb031a 0x24463f87ee808f) (w 0x1241158ac5015a 0x3f40dc86fd0086 0x10e17c82f701da 0x8dc1a180310141))) (q (q (w 0x10c23c853b16f2 0xc7419182f905ee 0x18cc08580f300fe 0x3ec0dc82d500a2) (w 0x11c0df8041003a 0x10e04981a08063 0x31fc05f8169014e 0x11e44138097020a)) (q (w 0x2d3c049879680eb 0x39401f823709ce 0x1d423c838d062e 0x8241db88a080ff) (w 0x24e1c28c7f05f2 0x1d6413807500fe 0x228203fc8270125 0x8dc5c887a70052)))) (q (q (q (w 0xe3418b803f0c12 0x1d4062807f04fa 0x1ac1ed83be8053 0xfe13e831702d2) (w 0x1b44b88ac70401 0xe1463f82f906c2 0x25c04c8cab007e 0x1fc441380290006)) (q (w 0x10402381bf0062 0x6e416a80fb003a 0x1f440e187aa803b 0x13400e89810053) (w 0x741488028803b 0xa443d54031809a 0x1c3201fc04d003a 0x31fc04882bf15fe))) (q (q (w 0x322c0c282188083 0x1c3405380e5013a 0x1e0c020847909ea 0xc400e82910372) (w 0xa44413803f038e 0x74148890d003a 0x4cc00e829111ce 0x76026801d0522)) (q (w 0x259a018c47300bd 0x1dbc450403f8b0e 0x209a023c6fd0083 0x13637e83a50ede) (w 0x17e37e84751141 0x17c1e884ef1055 0x1be2026c3a5009a 0x1cdc02686ff004e))))) (q (q (q (q (w 0x17e2778736809b 0x1cdc06884f70029 0x6cc36e86eb09a6 0x1bfc02380e3009a) (w 0xec02f86f10256 0x77c41340158df2 0x1be418a80150dfa 0x12ac27d8102802b)) (q (w 0x17e02f86f8808f 0x2792035c5930075 0x17c1b686fd0082 0x5421284230852) (w 0x18ac4fa40418df2 0x86c36e82c908d2 0xec170830d098e 0xe9c02683ab0dc6))) (q (q (w 0x1bf409186f10752 0x17c1b687970c62 0x109421186f90852 0x77c01d406d802a) (w 0x1e5c37e80a500eb 0x108c37c842906da 0x1bc40208015084a 0x106036871d00be)) (q (w 0x1b7201fc03f05c1 0x1bf43cb803f0082 0x1be4214804d0756 0xfe00a84250846) (w 0x10a402f897d06d9 0x1be400a84250846 0x1cdc1c384188083 0x18c40e680410522)))) (q (q (q (w 0x10a41b683a9074e 0x5421284230df2 0x201fc03f00be 0x4400a4041804e) (w 0x5628982048023 0x592026c0d50ef1 0xb9c061405f88be 0x1fe003821880db)) (q (w 0x249a048cb9903d5 0x134c07840938242 0x1ee32b807a812f 0x190c04cc3350075) (w 0x2862c8803a8137 0xea053c2bd0075 0x162c01d40ad82ae 0x2fe2ca803a815f))) (q (q (w 0xea061c5870075 0x15ec01d40c58b1a 0x356195803a81a3 0xea071c2c10075) (w 0x1e401d40e5856e 0x3c6101803a80f3 0xea079c3290075 0x89401d40fb85ca)) (q (w 0x416114803a8207 0xea085c22d0075 0x8ac01d411d84a2 0x4c60dd803a8247) (w 0xea099c2590075 0x96c01d413784be 0x4e611d82368077 0x165a09ec23b0585)))))) (q (q (q (q (q (w 0x8ec04141438476 0x53e11d81c88107 0x190a01fc03f1141 0x56604c81578142) (w 0xee08580d10075 0xb408e8527007d 0x4762398b10805b 0x59631c80f31799)) (q (w 0x29e05380e504e5 0x10844138373116d 0x14440ad4169884e 0x3c004803e82b7) (w 0x2e6405a80098026 0xd92007c355148e 0x2542798c530a22 0x1512009c4d900a2))) (q (q (w 0x17a20b6c5b1078e 0x920b8c78301c6 0x29940c841778d36 0x5644724185837a) (w 0x63e5b58b7c831b 0x86c0898b330161 0x4dc16d80a68163 0x5da053c0f302ca)) (q (w 0x1b4c4bd89870e42 0x160c3fe88dd0da2 0xddc0208a21039a 0x14446f8beb10e2) (w 0x239c47488e502cb 0x1d5a0bbc8e7031a 0xaca0c6c1f5049a 0x26a07bc0f701e2)))) (q (q (q (w 0x1ec401f409b817e 0xcc17d419594fe 0xcf40ca80338202 0x7cc16a82910b06) (w 0x25f446641998c62 0x1e7c45588e709a2 0xb3c0fb824a8337 0x1adc4e283010642)) (q (w 0xab415887330dae 0xddc2948729166e 0x67e10d856d00ce 0x67c46e858302d9) (w 0x540a28b7d07aa 0xfc11f80b10fce 0x404077852f01fe 0x204c44680cd05b2))) (q (q (w 0x18c426988bd11c2 0x14446f84d1119a 0x1e7c473813100ce 0x18c416988dc8163) (w 0x239c26888cd01ff 0x54002416d8f3e 0x2c6c1ea8b7d0982 0x2efc0b68531033e)) (q (w 0x21c40cd81310162 0x2384409888d0332 0x134446684890c62 0x14446f84d3117a) (w 0x23943cf88ab11ce 0x2c63b788e4800b 0x239c0bb80050446 0x2c605888e682db))))) (q (q (q (q (w 0x2c40ccc22311cd 0x25f40a780a08337 0x23340b682ff1442 0x66c45588e709a2) (w 0x10a0cfc1770f3e 0xc1c3b2801508e2 0x854026823f043a 0x239c31880510372)) (q (w 0x233426988bd0912 0x1e7c0cd88ab09a2 0x10e0cf887102ee 0x2c0018b19008d) (w 0xe51085830912 0x424023cbb5045d 0xa5c365869502aa 0x19c27d87c501b2))) (q (q (w 0x28842c180a111ba 0x18c40b6804311d2 0x233426988bd0912 0x66c45588e709a2) (w 0x63a021c1770f3e 0x10c472416d8912 0xae017802a8087 0x149c18d82a30271)) (q (w 0x20a017c2dd0282 0x134c45e80030056 0x2840b2879f000a 0x239c47488ab1442) (w 0x60402188e50162 0x8e40fc400391d2 0x2bc31e400581ba 0x10e050863c8057)))) (q (q (q (w 0x20e18c81150265 0x132a050c44906ad 0x3400840b184ee 0x2840584007800e) (w 0x13cc2728008801b 0xdc415280a28023 0xd1422583f7083e 0x2f3a050c51107ea)) (q (w 0x3d403d80a38422 0xfa058c0070186 0x2208ac7bd07e2 0x291c004413389da) (w 0x291c271813282cb 0x1bc03c803e8267 0x2b605682f482ef 0x4b609680eb063d))) (q (q (w 0x3ec09181490195 0x3ec17880ac8197 0x37607280dc815b 0x48e09d80f30b4d) (w 0x4da0a4c2d70401 0x41606880e5020a 0x12602482a50271 0x1661ad805911d1)) (q (w 0x42c053852702ed 0x30c63540a781a2 0xb8c47983ad03da 0x261c070826b1012) (w 0x29e00380a6826f 0x1952015c0d50055 0x18ea09cc1f5049a 0x6063188177815e))))))) (q (q (q (q (q (q (w 0x21aa04cc09912f9 0x2c01740f981f2 0xdba005c63100a2 0x4ec184402f94d2) (w 0x18d436c418f8212 0x185c0248bdc8337 0x9ca024c04b0812 0x1c188404b800e)) (q (w 0x5be003816e833f 0xdd20d0c0070931 0x1c63f41a7800e 0x6ce0038358835b) (w 0x2da0ddc00714fd 0x1c03640b7800e 0x52e003814a80db 0x65203dc00700f5))) (q (q (w 0x1c0414195800e 0x2a140108216800f 0x19542b585290c46 0x239c27788c88043) (w 0x118c04b81708107 0x2fd409b8cd10d22 0x239c2d784ef1192 0x243406188b70f56)) (q (w 0x25e3e8835b1222 0x23f411885690079 0x7b402b803b0d0a 0x64c071887d059a) (w 0x18c3678ba705c6 0x1c8c02981b100ba 0x1c1c44b867f0d46 0x6ac37683b30e16)))) (q (q (q (w 0x1eac06c88b7113e 0x244201dc61d06b6 0x25c479803b0106 0xee48687d10052) (w 0xee01d8a1311cd 0x2fd41ee82c50d21 0x244201ec8b71192 0xd6c01e80578516)) (q (w 0xec3e8802901b2 0xee4888acd0f56 0xec01ec1b319a1 0x17601d80c511ce) (w 0xaac43e83770221 0x38430f887900ba 0x1f443d581211192 0x239c01d890d0052))) (q (q (w 0xe3c0d0809280bb 0x52c03e406389ca 0x11cc035805d00fb 0x239c01d8121121a) (w 0x1764888acd1222 0x5442ea81b310f9 0xaec4d388fd0542 0x48446488790b0a)) (q (w 0x243423987d100ba 0x1fb2041c8e70076 0x4241f78b0f0a26 0x141447e87f10426) (w 0xcfc3138bbd13be 0x48446484030f56 0x24e02e88e70076 0x1a1c05c827b0119))))) (q (q (q (q (w 0x16b439a873b0cca 0xa4c1dc83bb0502 0x15e447e865500aa 0x38430f889f0ace) (w 0x24c43e803d03ea 0x1a5433d81910326 0x1b2c48d86b50e46 0x23cc14b86c30d92)) (q (w 0x48446480e10106 0x1743d588e70076 0x24343e8835b0052 0x244447384f71222) (w 0xf602481b48077 0x1fc2024c4ef1221 0x112c0e887830112 0x33442208511148e))) (q (q (w 0xd6c486889f120a 0x87c488803b0fa2 0x1b0c365891b0cf6 0x12446480e70d9e) (w 0x23f447382c90fa2 0x15a44d581fc8093 0x196447985ab0a52 0x84c18d802f1536)) (q (w 0x744307861707aa 0x291c5da8b3b0246 0x23243118cd10a22 0x23f445b890d09de) (w 0x3cc473813b0c72 0x244401d804910fa 0x15607980a6805f 0x84c488820719a1)))) (q (q (q (w 0x1b3c361891b138a 0x21f416480571192 0xec017805501a2 0xbe47387d1121a) (w 0x1964142836b0279 0x2ed422585e50c1e 0x33440ad828d08c6 0x239c48685af09e6)) (q (w 0x23cc31c803b0276 0x1f441ad80e7031a 0x21f402b88c9005e 0x244447e88b70092) (w 0x1262e580a0805f 0xec473890d19a2 0x82017c911005e 0xa040bf817d02f6))) (q (q (w 0x19ec14981910326 0x1b2c1dc89a30e46 0xb8c09c86c30d92 0x860fa861f01ce) (w 0xec0c784c919a1 0x239c09088c90fa2 0x1c32017c911005e 0x239c0ea890d148e)) (q (w 0xf2017c03b005e 0x19fc367403b828e 0x13dc24f87cf0e16 0x354478887b0766) (w 0x18fc07084d3015e 0x1ea447288c70c76 0xf6017820b0c62 0xf601e8095005d)))))) (q (q (q (q (q (w 0x22b202ac4ef1171 0x18fc05780d501f2 0x1e6431880550c76 0xf6017803d1156) (w 0x53a02ac233005d 0xb14340405d85fe 0x20e070835b0386 0x19c46384d311f2)) (q (w 0x25401e805511ca 0xf645a87a9005e 0x15601e8099005d 0x107c397830f06f1) (w 0x54447c408983a2 0x15448784ef118e 0x5ac017805111f6 0xf6017803d11ca))) (q (q (w 0xf401780bf1441 0x23ec04588f080ab 0x53c53e83770f52 0x130a045c05105fe) (w 0x23628981470296 0x23e4010c35b0041 0x1ea404687ef037e 0x231c44d805111f6)) (q (w 0xf9c47880950242 0x22c12388e510f6 0x12b4017803d00aa 0xbc1f3803c80ab) (w 0x24e02888fa8117 0x484463833f02d5 0x26c04988f111ca 0x22c017803d00aa)))) (q (q (q (w 0x23ac05288c0807b 0x237405288bc80ab 0x24e27788dc8117 0x1a6049823d00d1) (w 0x25403484ef0005 0x22aa034c02f00ce 0x1d423a8069044e 0x2352034c02f007a)) (q (w 0x20e45f84d30106 0x19ec0e981850fc5 0x1b2c2208a470eea 0xec415682b1056a) (w 0x4e40d18297021e 0x2214011835b01b2 0x91c02a8083014a 0x19c045897d00ba))) (q (q (w 0x1d423a8051095a 0x291c0e987e08047 0x7a400881c30042 0x22bc458888109ee) (w 0x23ba010c8ad00a2 0x9143588987052e 0x844148773056a 0x229c0fa856b01c2)) (q (w 0x8c45788ab115a 0x25403a847500a2 0x86017803d00d2 0x1eb2011cbb51649) (w 0x156010879f09de 0x1760b982970f0d 0x17427a81d702c9 0x1cc3af879f016a))))) (q (q (q (q (w 0x1d5c39386b70cfe 0x15b40fa80550f36 0x843d187990f42 0xbc028847500ea) (w 0xbc01e876f007a 0x2fc45da851a8043 0x15609d86310912 0x17614780510111)) (q (w 0x5b45da81ff0129 0x4d431880510912 0x21c407488dc80d3 0x237c5108beb0b06) (w 0x56403488bd00a2 0x8a02ec05d1156 0x4cc31f816302ce 0x122431880b508ea))) (q (q (w 0x261c0d480fe8047 0x16443887fd0da2 0x237c3f3805506f6 0x1df2011c0510046) (w 0x6f400983a30896 0x1f241bb81f506b6 0x21d432f87eb11d6 0x2fac02888af11be)) (q (w 0x4e51085830ace 0x9446e84f70441 0x261c39086b50d36 0xddc3fe86d10da6) (w 0x9651085830592 0x1db40ec837f0021 0x1d5c39386b700e6 0x21ac436887303ea)))) (q (q (q (w 0x160c009802510e2 0x2545108beb0ace 0x1dbc0ac805d0046 0x4e017803d0042) (w 0x86009843511b1 0x25401080130081 0x446d40138042 0x8e319802a8043)) (q (w 0xea012c0c30145 0x285c47f402b8a26 0x22d409088c6805f 0xf60d682988077) (w 0x4202ac1b31745 0x4c0e64059813a 0x15c23a820a80bb 0x2444042805780e2))) (q (q (w 0x2c7a039c09500d3 0x1ca03ac01305d6 0x15e02b80690082 0x235a034c91b036d) (w 0x2bc321403b8076 0x1e400240738262 0x3740cf4005807e 0x2f3c002832700de)) (q (w 0x3d408c80c307d6 0x4c03940058026 0x4c174814880df 0x86095802080e7) (w 0x4c02b89c108b9 0x1e602b88c71192 0x16009896b0009 0x1e7c00884630161)))))))) (q (q (q (q (q (q (w 0x94a002c013000a 0x4c14140838026 0x22e00982ae810b 0x3aa049c0130565) (w 0x4c07740978026 0x26e00981008133 0xb52050c0130235 0x4c17740a38026)) (q (w 0x29e00982f0814b 0xa1a057c01305e5 0x4c0cf40b18026 0x2fe00983228173) (w 0x5ba062c0130305 0x4c13240d18026 0x366009836881ab 0xc7a06ec013034d))) (q (q (w 0x4c05440e18026 0x2f600980bc8153 0x93a027c013009d 0x4c00c40e78026) (w 0x1b6009806c8033 0x3b2074c0130249 0x4c17340eb8026 0x3be009829081db)) (q (w 0x432079c01301f9 0x4c13140f98026 0x1ee009807a81fb 0x4c200bc013002d) (w 0x4c07a40ff8026 0x406009896a81eb 0x3c202dc01300b5 0x4c00e40f18026)))) (q (q (q (w 0x3ee00980fa803b 0x7ea086c01303c1 0x4c07b410f8026 0x446009812c81ef) (w 0x32a056c0130159 0x4c01940cb8026 0x1bc002890c8027 0x174473400580e2)) (q (w 0x13dc0d7879f0067 0x12a037c07100ae 0xa840508097017a 0x21e4018811500ea) (w 0xcba04bc05d11ce 0xe4a050c05d03b2 0xd4c59b8a9b07aa 0xc0c1cc81090bfe))) (q (q (w 0x246c4d186e50602 0x19412186af0d6a 0x6f40508783056a 0x1f4445b87f10ada) (w 0x25c47384e50112 0x86c315854706ee 0x4ac00f805d00de 0x16002807100f2)) (q (w 0x140a684750f55 0x2432002c07100ae 0x143d488d700ba 0x1a2002c0790256) (w 0x12a00fc21b0c56 0x15c07480190b9a 0x1d423a88fd0033 0x1c409585af008a))))) (q (q (q (q (w 0x2432034c00500f2 0x1a4037c8fb00a2 0x8fc40d4005800a 0x19c05285451936) (w 0x5dc45581e3002e 0x22f40a985af0ede 0x160c318800300ae 0x1447288e711d2)) (q (w 0x1f9c10a8a28802f 0x662034c00302a6 0x118c03d4017802e 0x30c07a80250022) (w 0x9600b84751222 0x21e405882a10095 0x31a025c0750062 0x45c4e283d90be2))) (q (q (w 0x24744b1891b003e 0x19c2b686910d1e 0x12c0d588b707ba 0x244427b8c990052) (w 0x15c10d88c9120a 0xddc0a984750672 0x1e6079803e8097 0x24442d780750031)) (q (w 0x9423a804b11fa 0x61a00cc005002e 0x6402b80710082 0x641f3890c8033) (w 0x640c0890c804b 0x7e1ea801e8083 0x574084868f0986 0x1f3c11a81c3123a)))) (q (q (q (w 0x243a025c21b02a6 0x144c025807b89ee 0x49c0338ac10fde 0x22d426980410436) (w 0x231c00b8547004a 0xddc00280570032 0x231a002c01900de 0x1446b80570256)) (q (w 0x11d443e40058032 0x21fa00bc00510f6 0x1402b8017073e 0x5e07f897c800b) (w 0x663cc80e7116d 0x61a012c17d0251 0x1a020c0710042 0x2e4303804b8206))) (q (q (w 0x231c46580c3179e 0x3ec07a80a300ae 0x2e2037c005021e 0x243448880c30096) (w 0x43c07d80f50146 0x1431c8023000a 0x8e02b806f0082 0x342020c0571191)) (q (w 0x44408681bb0726 0x28c06c80ed04d2 0x1d40028639095a 0x3bc31c8b788097) (w 0x15c46380050082 0x18457c84128083 0xae0d6802a80df 0xc443c858500a9)))))) (q (q (q (q (q (w 0x32018c005009e 0x2a6c008860f08c6 0x362d780050c72 0x64422083af14c9) (w 0xac41cb8011093e 0xbfc2568247055a 0xcec45b87d1113e 0xf7434889630d3a)) (q (w 0x12c3d584f71932 0x1400e80310082 0x315c56b40558046 0x13cc54d808b0113) (w 0xe64207835303da 0x28c02b837b00aa 0x23f445b856d0b5e 0x1b9c34986b5009e))) (q (q (w 0x13dc64c83dd0d2a 0xc4020804b0f56 0x1560118005003a 0x1e0c05381d30055) (w 0x13c15582b5001a 0x3600281470046 0x2f406884f30111 0x84c0f6803d04ce)) (q (w 0x1fc40068a5b081e 0x15b434986b500aa 0x1d43d588b707ba 0x16bc02580311932) (w 0x243447e891109ee 0x7402780a300ae 0x8c4738041000a 0x8e077897c801b)))) (q (q (q (w 0x5d2006c005001a 0x231a015c00d00ae 0x3bc319805716f2 0x3401080050056) (w 0x26c01f40058056 0x3c4041400d8132 0x50407040218136 0x32c010803f0132)) (q (w 0x8631c80a301f6 0x168a015c0eb00f1 0x239a018c3bb13de 0x10c472403d812a) (w 0x3fc01e80010c62 0x4c0ca400191ce 0xc02009c6310146 0x130408483d5023e))) (q (q (w 0x38201ec21b098a 0x32403f40418276 0x72c015803f011e 0x239c27d80948087) (w 0x132c30b808a8097 0x20444b8109019a 0xc3bc804d056a 0x37c0cb404d8f3e)) (q (w 0x119c04e8043028a 0x541ea804d0396 0x1a428581ed018a 0x2403383b31022) (w 0x1dbc27584fd1156 0x21c410d88e9014a 0x2394001863101de 0x14446f86230ad6))))) (q (q (w 0x12c45e861b11ce 0x4019879f11ba 0x65c0154043800a 0x1cc049804d016e) (w 0x142c0f6801507aa 0x19c1d9881100d2 0x1dbc27584fd1156 0x18c410d88e9014a)) (w 0x188c2b588e50006 0x186c473805111be 0x1e7c46e804b117a 0x5600280010066))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033090088),(1,1835097),(2,229),(3,4990047223805073543605530114949160),(4,14631420108),(5,9187446923794593243177),(6,14295408774),(7,9187564039927511048352),(8,16980385998),(9,9187446939737579249810),(10,8265109720107370332215),(11,16711868456),(12,13422362648),(13,16913473761),(14,1499169),(15,124828933147782788946518057),(16,118211795673128),(17,16711868599),(18,15384854805890692538397),(19,2072663),(20,136349912072225),(22,64986515060305552884154408),(23,15435874332),(24,59157542118927522824320426771585597445),(25,15034146969),(29,1080987611399094344),(30,40878264097695863098256161605138440233),(31,9798992004),(32,9076766459352335982740),(33,1008924526447403094),(34,16980295766),(35,9335160505017162154134),(36,8892371098751414689945),(37,15034130589),(40,2040039),(44,1139534411454357647),(45,103366442295443),(46,16711868569),(47,8781663607213298098318),(49,76473450466227646342176944),(53,132506789158952),(54,1107994922022281365),(55,257518126310462718574099333137),(56,252),(61,16107970717),(62,626467785988668793330532483273),(65,101167016476820),(66,103366442500244),(67,72845824317529935047622789),(69,103366039732372),(70,9335065929424181846175),(72,9335065933273412214944),(80,9335137992516717191313),(81,1499315),(82,16980091037),(84,2039991),(86,139100503253032),(87,1139511873076699284),(90,1121520016971981000),(92,16980091054),(93,1062177338530972410665328869395),(95,1107986675685253270),(96,86871888822305),(101,118209782013992),(104,1139548160852967598),(105,8486204919017993052181),(106,103366442500229),(107,262463237855234218180017823750),(110,9335183005970855198870),(113,132503030603816),(114,132503030849576),(118,12416639129),(119,16711622839),(123,846777895284154408),(124,557138004968402315688916795544),(125,12416639016),(126,67103315980366511282004116),(127,16711622696),(128,12416393256),(130,8892371076208741384232),(131,8302003220901925413017),(133,127005875298344),(142,72846340961486832418758792),(144,123709488275657),(151,1117010915356762244),(159,6287839163020111044943508718927876),(161,8855486620552901754921),(165,1139534415212912839),(171,136905372401704),(173,1117016417613045964),(178,8892344073305359745184),(180,9150584977888606601288),(188,13135108711154585501781),(197,15302574180),(205,8523395679382683246727),(208,981902929958609095),(216,1117002668414541833),(243,14362001432),(247,1835095),(248,11806195456742309232669),(254,13134568225872584286281),(263,7379400274594278998037),(287,123155772538913),(312,25692367197708000082165768),(319,1139536065150615580),(333,9224480048822248685746),(400,89464311009554755215458329),(407,9335169526510873403552),(412,1116994424628510761),(413,1117002664724045849),(419,8892357587952733921380),(452,12819284126),(461,1491011),(462,122060220711091),(485,14227914836),(498,12027664488512367419398),(546,13208332683068297371689),(555,1040455223410835663),(602,8302003220902126755993),(603,89770933429067899971493926),(605,302206466937805720125092042900195741319176),(609,122060220711062),(612,1013428127551529110),(645,19608202276107172244603082199141761049),(659,968375087236694163),(721,107598235323386772274356229),(820,1769950938648330244),(823,126033542186047456325828627),(824,1823994134176776196),(842,3514649),(845,3481959),(858,3481897),(912,3416421),(916,31133566412661804285370376),(919,1013428127618302111),(951,136905372655817),(959,8892393607403165581487),(1032,287233222680611878381157646344),(1044,900803498021822473),(1097,26599504284276740992450580),(1099,26599504284276740992434184),(1165,3383607),(1166,217896187293743957622208512008),(1177,10330559503190271901704),(1201,3416405),(1231,10330573013989154013204),(1264,102762421305909871135760404),(1284,8412616117598292582454),(1296,16712007895),(1298,93695551328666361425813529),(1300,26598397344524330000916488),(1315,1085491219684516000),(1325,89464347903039054343880729),(1328,6715317487940734992405),(1329,7822122132367738052740),(1336,1117010917370028164),(1339,900799093062967305),(1372,131951059410985),(1376,3246874675845187969032),(1391,886400735277397602011667947561),(1393,9150553446643297149060),(1397,1819512527466668073),(1404,10367538570177045381128),(1414,122060219670551),(1426,68916815457832183499653268),(1449,11437512780695877181465),(1519,1013428127551135879),(1520,1121531563320352952),(1530,1117009261793714201),(1612,1116978479696093205),(1613,1008892088639201301),(1614,5829873772402676318229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2671198 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x225a015c63117c1 0xecc47480af019a 0x7401588ab00ce 0x1e7c021801510e2) (w 0xc02588bd0066 0x447388dd11ca 0x12240234015800a 0xecc44b40438c62)) (q (w 0x19c00188dd1936 0x22f2023c0050f3e 0x247408480470086 0x23a43b788ab00ce) (w 0x239400183770436 0x8fc473805111be 0x4019879f002a 0xecc03388968087))) (q (q (w 0x22f44558c9b008f 0x3bc00580130056 0x1e7c11f804310e2 0x237400080150066) (w 0x1447388e50006 0xe10d8a288003 0x62a000c0011199 0x7bc000400b800a)) (q (w 0x11cc035807c8003 0x9fa009c00509de 0x14440084015800a 0xce15a806e8057) (w 0x1cbc0e980db0ef6 0x134c56087e9002a 0x159c03384ef117e 0x86c45683470f42)))) (q (q (q (w 0x1dbc272805d1442 0x233c47888f3002e 0x23ca00ac0050002 0x1400a88eb00a2) (w 0x1b40838010802b 0x18e400080ed0082 0x21cc01188f28083 0x1447a88cf002a)) (q (w 0x54256800a802b 0x5607f81568017 0x16c0048bdf007d 0x139408084f301ee) (w 0x8e27281648013 0x4432b84630efd 0x2e407280438172 0x2600b890d0012))) (q (q (w 0x58404380370105 0x12d41ce812f02be 0x1394008814b02d2 0x148402e832f0806) (w 0x130a025c05d065e 0x7b41ea80fd02be 0x12447e88110e52 0x186c27980110046)) (q (w 0xac277805d1192 0x12c45b83b300ca 0x2844648783056a 0x21f400084ef00ba) (w 0x2402e890d0082 0x26005800100e2 0x27c38f801f08b1 0xd442d580d103fa))))) (q (q (q (q (w 0xae4021401f8cb2 0x175c00f40238172 0x12440c480230cb2 0xf40ed860f0c2e) (w 0x442318511148e 0x1dbc05a86310712 0x1e4c5108567002a 0x1443d185290152)) (q (w 0x427b84ef0f36 0xae25b8728803f 0x20a401ec2b50975 0x144c00781d30ebe) (w 0x86c51085670ede 0x2a43c980510f46 0x7c00d4015802a 0x643c98377002a))) (q (q (w 0x1ea43d5876f0152 0x2c00081e70012 0x374085829a8013 0xfc24881410a4e) (w 0x3ec06580ad01aa 0x5600280a30c72 0x115c00684e31649 0x1424485130336)) (q (w 0x6627b8070801b 0x246c4f0860116a5 0x267c348868f12c6 0x2fd400c87d11932) (w 0x54c08984ef1192 0x1c400b8013116e 0x74c02c80b28033 0x14c0d8847901c6)))) (q (q (q (w 0xecc44b8013002e 0xa44648bf501b6 0x13dc277801f8fa2 0x4c45b80190fe2) (w 0xfe0388153002e 0x21406a8a630985 0x13cc0ad80f90342 0x1dbc27b84e50242)) (q (w 0x13dc0ed802300e2 0xbfc3b78339065e 0x2baa020c00100e2 0x33c33880d7004a) (w 0x5540fb82ad07be 0x1a541908a5b15be 0x1b4c36a86b50d36 0x289410d80670da2))) (q (q (w 0xf2c46188a70f82 0xddc17f839b0c4e 0x2ea012c113037e 0x1bbc33482d10902) (w 0x2b7c0aa803907ca 0x1a6c34a85a3088a 0x1b4436986d50e42 0x83c4578529144a)) (q (w 0xcec26980510f7e 0x44c17f839b02a6 0x19c001802e8087 0xe3e887bf00a2) (w 0x5e409f82b103e1 0x1c8448d86e70062 0x1a44347869512c6 0x10c00180db133e)))))) (q (q (q (q (q (w 0x10427780250c36 0x13dc0ce81bf0226 0x1c43138377007e 0xe002800102a6) (w 0x69405c85cf00bd 0x2b8c264839d01aa 0x144c27980110296 0x11cc19c87f10e5e)) (q (w 0x9603882ff0ede 0x134c1d98c9d112d 0x13bc3f087e300ce 0xbe03881530182) (w 0x1dd415a802b14b5 0x3c10d806703a6 0x144c46483cb114e 0x29dc01e87728057))) (q (q (w 0x3c45781d30436 0x144c19d84d300a2 0x326401480468063 0xca014c153116e) (w 0x83c45787730436 0x2c34285403382a6 0x225c069821b123a 0x74c53b80330766)) (q (w 0xa4028800f0372 0x144c277802b0062 0x13dc0018025005e 0x54c0058377007e) (w 0x403886270012 0xecc08488928007 0x23245fa80bf1932 0x3ec01080b9014a)))) (q (q (q (w 0x21f431c801d002a 0x2c00b8013116e 0x76000807102a6 0x22a010c4c90021) (w 0x68420b8037006a 0x8c272847309e6 0x76c0108a7100ee 0x1c43b7832f09ee)) (q (w 0x1dbc43e808d0146 0x2fd4014402180e2 0x8e00588b71192 0xa60338a0904e1) (w 0x2a4435886d14c2 0x13dc06084ef0046 0x54c010801d00e2 0xa2015c0050002))) (q (q (w 0x21ac4368a610372 0x13bc01180a9001e 0x84015851309ee 0x40388153003a) (w 0xe0048003000a 0x76c47e80ab0239 0x13dc197856b033a 0x2884009802500c6)) (q (w 0x7a007c0710ace 0x23f43f8800d09ee 0x22dc2b785690032 0x1c40a98627001e) (w 0x3600085671442 0x414085802d000d 0x3ec06588fd0172 0x18e42b78569002a))))) (q (q (q (q (w 0x8443e88b70146 0xc2b38a21001a 0x2c0008071008a 0x235a001c00902a6) (w 0x1e001890d002e 0x36001807b0001 0xb44240817b0cdd 0xe41f286ef0cd2)) (q (w 0x168c2228adf1266 0x36c390869b0d2a 0xec36886d30daa 0x21ec2018113144a) (w 0x226c31d80a90286 0x23ec29488d70c62 0x343e7800500a2 0x2c3f7837b000e))) (q (q (w 0x23ec31180010012 0x3e001890d00a2 0x1840848af91265 0x4455c87810992) (w 0x24410d803b03a6 0x2a40a1887b0806 0x14447d86310c76 0x6c00288d70a26)) (q (w 0x3c00687cf000e 0xc000890d0012 0x15ac07f86408003 0x18c447d80010ace) (w 0xc46b890d00a2 0x9c03840018016 0x2 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h63 h64 h108 h110 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2671198 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,Z1817,(R u57 Z2928 57)⟩,⟨⟨Z190,Z4079,Z190,Z190⟩,(R u21 Z1086 21),(R u57 Z2074 57),Z3341⟩,⟨⟨Z505,(R Z4154 u56 56),Z505,Z505⟩,(R Z1362 u28 28),Z2382,Z3707⟩,⟨(R Z644 u5 5),(R u63 Z1572 63),Z2683,(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4009 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,Z956,(R u101 Z1889 101),Z2999⟩,⟨⟨Z344,(R Z4098 u60 60),Z344,Z344⟩,(R u85 Z1159 85),(R Z2140 u46 46),Z3456⟩,⟨Z528,Z1393,(R u110 Z2465 110),Z3776⟩,⟨Z747,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3932⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1013 u28 28),Z1958,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u65 Z441 65),Z4117,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1227,(R Z2217 u108 108),Z3559⟩,⟨Z554,Z1470,(R Z2591 u122 122),Z3823⟩,⟨(R u32 Z785 32),Z1752,Z2804,Z3950⟩⟩,⟨⟨⟨Z158,(R Z4046 u56 56),Z158,Z158⟩,Z1041,Z2043,(R u63 Z3231 63)⟩,⟨⟨Z475,(R Z4135 u48 48),Z475,Z475⟩,Z1288,(R u101 Z2320 101),Z3615⟩,⟨Z596,Z1532,Z2644,Z3896⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R Z2907 u128 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,Z1834,(R u121 Z2937 121)⟩,⟨⟨Z261,Z4083,Z261,Z261⟩,(R u85 Z1107 85),(R u121 Z2093 121),Z3403⟩,⟨⟨Z512,(R Z4158 u62 62),Z512,Z512⟩,(R Z1366 u28 28),Z2400,Z3713⟩,⟨(R Z666 u69 69),(R (R Z1602 u96 96) u127 127),Z2687,Z3919⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4013 u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u101 Z1898 101),(R u57 Z3013 57)⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,(R u85 Z1170 85),(R u110 Z2161 110),Z3488⟩,⟨Z533,Z1428,(R u57 Z2490 57),Z3784⟩,⟨Z761,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1017,(R u101 Z1985 101),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z450 65),(R Z4121 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1239 57),(R Z2221 u108 108),Z3568⟩,⟨Z558,(R u85 Z1487 85),Z2604,Z3841⟩,⟨Z804,Z1757,(R Z2829 u56 56),Z3954⟩⟩,⟨⟨⟨Z162,Z4052,Z162,Z162⟩,(R u85 Z1062 85),Z2048,Z3319⟩,⟨⟨Z479,(R (R Z4139 u48 48) u62 62),Z479,Z479⟩,(R Z1312 u28 28),(R u110 Z2361 110),Z3619⟩,⟨Z605,Z1544,Z2650,Z3900⟩,⟨(R u85 (R u65 Z873 65) 85),Z1796,(R Z2911 u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3999 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,Z1844,(R u121 Z2941 121)⟩,⟨⟨Z287,Z4087,Z287,Z287⟩,Z1129,(R u121 Z2106 121),Z3433⟩,⟨⟨Z517,(R (R Z4165 u60 60) u62 62),Z517,Z517⟩,Z1381,Z2413,Z3721⟩,⟨(R Z694 u46 46),(R u32 Z1609 32),Z2691,Z3923⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R u37 Z1911 37),(R u121 Z3028 121)⟩,⟨⟨Z403,Z4108,Z403,Z403⟩,(R u32 Z1193 32),Z2188,Z3509⟩,⟨Z543,Z1435,Z2541,Z3791⟩,⟨Z773,Z1724,Z2791,Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1029,(R u101 Z1997 101),(R Z3155 u127 127)⟩,⟨⟨Z463,Z4126,Z463,Z463⟩,(R u57 Z1251 57),Z2232,Z3574⟩,⟨Z564,Z1496,Z2618,Z3868⟩,⟨Z810,Z1762,Z2851,(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z176,(R Z4056 u48 48),Z176,Z176⟩,(R u85 Z1073 85),Z2053,Z3325⟩,⟨⟨Z496,(R Z4144 u56 56),Z496,Z496⟩,Z1328,(R u110 Z2368 110),Z3645⟩,⟨(R Z614 u108 108),(R u63 (R u32 Z1557 32) 63),Z2674,Z3905⟩,⟨Z896,Z1800,(R u57 Z2918 57),(R Z3978 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4003,(R u1 Z36 1),(R u1 Z36 1)⟩,Z944,(R Z1868 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z333,Z4092,Z333,Z333⟩,(R u21 Z1142 21),Z2132,Z3445⟩,⟨Z521,Z1389,Z2426,Z3756⟩,⟨Z714,(R u32 (R Z1627 u28 28) 32),Z2700,Z3928⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,Z988,(R u110 (R u101 Z1933 101) 110),(R u121 Z3041 121)⟩,⟨⟨(R u1 Z417 1),(R Z4112 u62 62),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,Z2194,Z3517⟩,⟨Z547,(R Z1445 u96 96),Z2567,Z3816⟩,⟨Z777,Z1729,Z2796,Z3945⟩⟩,⟨⟨⟨Z151,Z4042,Z151,Z151⟩,Z1037,Z2009,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z471,(R Z4130 u60 60),Z471,Z471⟩,(R u121 Z1271 121),(R u110 (R u101 Z2304 101) 110),Z3589⟩,⟨(R Z589 u28 28),(R u32 Z1511 32),Z2639,Z3883⟩,⟨Z821,Z1771,Z2888,Z3964⟩⟩,⟨⟨⟨Z181,Z4060,Z181,Z181⟩,(R u21 Z1081 21),Z2057,Z3335⟩,⟨⟨Z500,Z4149,Z500,Z500⟩,(R Z1338 u122 122),(R u110 Z2372 110),Z3661⟩,⟨Z618,(R u63 (R u32 Z1562 32) 63),Z2679,(R Z3909 u48 48)⟩,⟨Z901,Z1810,(R u57 Z2924 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,Z1818,(R u57 Z2929 57)⟩,⟨⟨Z191,Z4080,Z191,Z191⟩,(R u85 Z1103 85),(R u57 Z2076 57),Z3351⟩,⟨⟨Z506,(R Z4155 u56 56),Z506,Z506⟩,(R Z1363 u28 28),(R u63 Z2394 63),Z3708⟩,⟨Z645,Z1591,Z2684,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,Z957,(R u101 Z1890 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z347 u69 69),(R Z4099 u62 62),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1166 85),Z2141,Z3458⟩,⟨Z530,Z1422,(R u110 Z2476 110),Z3780⟩,⟨Z749,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4029,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1014 u28 28),(R u37 Z1969 37),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1229 u96 96),(R Z2218 u108 108),Z3563⟩,⟨Z555,(R u85 Z1475 85),(R Z2592 u122 122),Z3830⟩,⟨(R u32 Z789 32),Z1753,Z2806,Z3951⟩⟩,⟨⟨⟨Z159,(R Z4047 u60 60),Z159,Z159⟩,(R u21 Z1057 21),Z2045,(R u63 Z3237 63)⟩,⟨⟨Z476,(R Z4136 u48 48),Z476,Z476⟩,(R Z1309 u28 28),(R u110 Z2356 110),Z3616⟩,⟨Z597,Z1533,Z2645,Z3897⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2908,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z927,Z1839,(R u121 Z2938 121)⟩,⟨⟨Z262,Z4084,Z262,Z262⟩,(R u85 Z1108 85),(R u121 Z2096 121),Z3408⟩,⟨⟨Z513,(R Z4159 u62 62),Z513,Z513⟩,Z1367,(R u63 Z2401 63),Z3715⟩,⟨(R Z669 u69 69),(R (R Z1603 u96 96) u127 127),Z2688,Z3920⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4014 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R u101 (R Z1904 u69 69) 101),(R u57 Z3014 57)⟩,⟨⟨Z396,(R Z4105 u48 48),Z396,Z396⟩,Z1182,(R (R Z2167 u108 108) u122 122),Z3495⟩,⟨Z539,Z1429,Z2511,Z3786⟩,⟨Z767,(R u101 (R u65 Z1704 65) 101),Z2753,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1020,(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨⟨Z455,(R Z4122 u62 62),Z455,Z455⟩,(R u57 Z1242 57),Z2222,Z3569⟩,⟨Z559,(R u85 Z1488 85),Z2607,Z3854⟩,⟨Z805,Z1758,Z2838,Z3955⟩⟩,⟨⟨⟨Z172,Z4053,Z172,Z172⟩,(R u85 Z1064 85),Z2049,Z3321⟩,⟨⟨Z488,Z4141,Z488,Z488⟩,Z1313,(R u110 Z2365 110),Z3620⟩,⟨Z608,Z1545,Z2651,Z3901⟩,⟨(R u85 (R u65 Z875 65) 85),Z1797,(R u57 Z2914 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4000 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,Z1845,(R u121 Z2942 121)⟩,⟨⟨Z288,Z4088,Z288,Z288⟩,(R u21 Z1130 21),(R u121 Z2109 121),Z3436⟩,⟨Z518,Z1385,Z2415,Z3722⟩,⟨(R Z697 u46 46),(R u64 (R u32 Z1610 32) 64),Z2692,Z3924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,Z983,(R u37 Z1912 37),(R u121 Z3029 121)⟩,⟨⟨Z404,Z4109,Z404,Z404⟩,(R u32 Z1196 32),Z2191,Z3510⟩,⟨Z544,Z1436,Z2562,Z3792⟩,⟨Z774,Z1726,Z2792,Z3942⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,Z1031,(R u101 Z1998 101),Z3193⟩,⟨⟨Z466,Z4127,Z466,Z466⟩,Z1256,Z2238,Z3577⟩,⟨Z565,Z1500,Z2619,Z3875⟩,⟨Z812,Z1763,(R Z2856 u127 127),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z177,Z4057,Z177,Z177⟩,(R u85 (R Z1075 u69 69) 85),Z2054,Z3327⟩,⟨⟨Z497,(R Z4145 u60 60),Z497,Z497⟩,Z1331,(R u110 Z2369 110),Z3653⟩,⟨(R Z615 u108 108),(R u32 Z1558 32),Z2675,Z3906⟩,⟨Z897,Z1801,(R u57 Z2921 57),(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R Z1869 u108 108),(R u57 Z2954 57)⟩,⟨⟨Z334,(R Z4095 u56 56),Z334,Z334⟩,(R u21 Z1144 21),Z2133,Z3451⟩,⟨Z522,Z1390,(R Z2432 u127 127),Z3763⟩,⟨Z718,Z1659,(R u37 (R u21 Z2710 21) 37),Z3929⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4025 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,(R u110 (R u101 Z1936 101) 110),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z429,Z4114,Z429,Z429⟩,Z1220,Z2195,Z3521⟩,⟨Z548,(R Z1446 u96 96),Z2583,Z3817⟩,⟨Z779,Z1732,Z2797,Z3947⟩⟩,⟨⟨⟨Z152,Z4043,Z152,Z152⟩,Z1038,Z2011,(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨Z472,(R Z4131 u62 62),Z472,Z472⟩,(R u121 Z1274 121),(R u110 (R u101 Z2307 101) 110),Z3591⟩,⟨(R Z590 u28 28),(R u32 Z1512 32),Z2641,Z3885⟩,⟨(R Z824 u96 96),Z1773,Z2898,Z3965⟩⟩,⟨⟨⟨Z182,(R Z4061 u56 56),Z182,Z182⟩,(R u21 Z1082 21),Z2064,Z3337⟩,⟨⟨Z501,(R Z4150 u56 56),Z501,Z501⟩,(R Z1339 u122 122),(R u110 Z2374 110),Z3665⟩,⟨Z619,(R u63 (R u32 Z1563 32) 63),Z2680,Z3910⟩,⟨Z903,Z1811,(R u57 Z2925 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1822,(R u121 Z2935 121)⟩,⟨⟨Z247,Z4081,Z247,Z247⟩,(R u85 Z1104 85),(R u57 Z2080 57),Z3375⟩,⟨⟨Z507,(R Z4156 u60 60),Z507,Z507⟩,(R Z1364 u28 28),Z2395,Z3710⟩,⟨Z647,Z1596,Z2685,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4011 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R u101 Z1894 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z349 u69 69),(R Z4100 u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R Z2142 u46 46),Z3460⟩,⟨Z531,Z1423,(R (R Z2486 u108 108) u128 128),Z3782⟩,⟨Z755,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4030 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1015 u28 28),(R u37 Z1970 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1230 u96 96),(R Z2219 u108 108),Z3564⟩,⟨Z556,(R u85 Z1481 85),(R Z2593 u122 122),Z3833⟩,⟨(R u32 Z791 32),Z1754,(R u63 Z2823 63),(R Z3952 u48 48)⟩⟩,⟨⟨⟨Z160,(R Z4048 u62 62),Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),Z2046,Z3317⟩,⟨⟨Z477,(R (R Z4137 u48 48) u56 56),Z477,Z477⟩,(R Z1310 u28 28),(R u110 Z2358 110),Z3617⟩,⟨Z599,Z1536,Z2646,Z3898⟩,⟨(R u85 (R u65 Z862 65) 85),Z1787,(R Z2909 u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,Z929,Z1842,(R u121 Z2939 121)⟩,⟨⟨(R Z270 u5 5),(R Z4085 u48 48),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),(R u121 Z2100 121),Z3424⟩,⟨⟨Z515,(R (R Z4162 u56 56) u60 60),Z515,Z515⟩,Z1372,Z2409,Z3716⟩,⟨Z671,(R (R Z1604 u96 96) u127 127),Z2689,Z3921⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,Z1905,(R u57 Z3015 57)⟩,⟨⟨Z400,Z4106,Z400,Z400⟩,(R u32 Z1187 32),Z2170,Z3505⟩,⟨Z541,Z1430,(R u121 Z2516 121),Z3787⟩,⟨Z771,Z1712,(R (R Z2777 u56 56) u62 62),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1022,(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨⟨Z459,(R Z4124 u48 48),Z459,Z459⟩,(R u57 Z1245 57),Z2225,Z3570⟩,⟨Z561,(R u85 Z1490 85),Z2615,Z3861⟩,⟨Z807,Z1760,Z2839,Z3956⟩⟩,⟨⟨⟨Z173,Z4054,Z173,Z173⟩,(R u85 Z1066 85),Z2051,Z3322⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,(R Z1314 u28 28),(R u110 Z2366 110),Z3632⟩,⟨Z612,Z1546,Z2657,Z3902⟩,⟨Z883,Z1798,(R u57 Z2916 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z941,(R Z1865 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z300,Z4089,Z300,Z300⟩,(R u21 Z1131 21),Z2112,Z3437⟩,⟨Z519,Z1387,Z2417,Z3724⟩,⟨Z702,(R u64 (R u32 Z1615 32) 64),Z2693,Z3926⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,Z984,(R u37 Z1915 37),(R u121 Z3039 121)⟩,⟨⟨Z405,(R Z4110 u56 56),Z405,Z405⟩,(R u32 Z1199 32),Z2192,Z3512⟩,⟨Z545,Z1440,Z2563,Z3810⟩,⟨Z775,Z1727,Z2793,Z3943⟩⟩,⟨⟨⟨Z149,Z4040,Z149,Z149⟩,Z1032,(R u101 Z1999 101),(R u110 Z3194 110)⟩,⟨⟨Z469,Z4128,Z469,Z469⟩,(R u121 Z1265 121),(R u37 Z2287 37),Z3578⟩,⟨(R Z586 u28 28),(R u32 Z1501 32),Z2623,Z3880⟩,⟨Z816,Z1765,(R Z2858 u127 127),Z3962⟩⟩,⟨⟨⟨Z178,Z4058,Z178,Z178⟩,(R u21 Z1078 21),Z2055,Z3328⟩,⟨⟨Z498,(R Z4146 u62 62),Z498,Z498⟩,(R Z1336 u122 122),(R u110 Z2370 110),Z3656⟩,⟨(R Z616 u108 108),(R u32 Z1559 32),Z2677,Z3907⟩,⟨Z898,Z1808,(R u57 Z2922 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,(R Z1870 u108 108),(R u57 Z2955 57)⟩,⟨⟨Z335,(R Z4096 u56 56),Z335,Z335⟩,(R u85 Z1156 85),(R Z2138 u46 46),Z3452⟩,⟨Z524,Z1391,(R Z2434 u127 127),Z3774⟩,⟨Z724,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3930⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,(R u101 Z1937 101),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4115 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,Z2196,Z3524⟩,⟨Z550,(R u21 Z1449 21),(R Z2588 u122 122),Z3820⟩,⟨(R u32 Z780 32),Z1734,Z2802,Z3948⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,Z1039,Z2024,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z473,(R Z4133 u48 48),Z473,Z473⟩,(R u121 Z1277 121),(R u110 (R u101 Z2310 101) 110),Z3613⟩,⟨(R Z591 u28 28),(R u32 Z1514 32),Z2642,Z3886⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,Z2904,Z3967⟩⟩,⟨⟨⟨Z185,(R Z4062 u60 60),Z185,Z185⟩,(R u21 Z1083 21),(R u57 Z2067 57),Z3338⟩,⟨⟨Z502,(R Z4151 u60 60),Z502,Z502⟩,(R Z1340 u122 122),(R u110 Z2375 110),Z3668⟩,⟨Z621,(R u63 Z1566 63),Z2681,Z3911⟩,⟨Z904,Z1813,(R u57 Z2926 57),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,Z925,Z1828,(R u121 Z2936 121)⟩,⟨⟨Z258,Z4082,Z258,Z258⟩,(R u85 Z1106 85),(R u57 Z2083 57),Z3380⟩,⟨⟨Z510,(R Z4157 u60 60),Z510,Z510⟩,(R Z1365 u28 28),(R u63 Z2399 63),Z3712⟩,⟨Z648,(R (R Z1601 u96 96) u127 127),Z2686,Z3918⟩⟩,⟨⟨⟨Z61,(R Z4012 u60 60),Z61,Z61⟩,Z968,(R u101 Z1895 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z365,Z4103,Z365,Z365⟩,(R u85 Z1168 85),(R Z2143 u46 46),Z3465⟩,⟨Z532,Z1424,Z2488,Z3783⟩,⟨Z756,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3935⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4031 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1016,(R u37 Z1972 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4120 u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R Z2220 u108 108),Z3566⟩,⟨Z557,(R u85 Z1482 85),Z2594,Z3835⟩,⟨(R u32 Z794 32),Z1755,(R u63 Z2824 63),Z3953⟩⟩,⟨⟨⟨Z161,Z4051,Z161,Z161⟩,(R u85 Z1060 85),Z2047,Z3318⟩,⟨⟨Z478,(R (R Z4138 u48 48) u60 60),Z478,Z478⟩,(R Z1311 u28 28),(R u110 Z2359 110),Z3618⟩,⟨Z603,Z1543,Z2647,Z3899⟩,⟨(R u85 (R u65 Z868 65) 85),Z1788,(R Z2910 u128 128),(R Z3972 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,Z930,Z1843,(R u121 Z2940 121)⟩,⟨⟨Z284,(R Z4086 u48 48),Z284,Z284⟩,(R u85 Z1111 85),(R u121 Z2102 121),Z3432⟩,⟨⟨Z516,(R (R Z4163 u56 56) u62 62),Z516,Z516⟩,Z1375,Z2412,Z3718⟩,⟨Z677,(R u32 Z1608 32),Z2690,Z3922⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u37 Z1908 37),(R u121 Z3027 121)⟩,⟨⟨Z401,Z4107,Z401,Z401⟩,(R u32 Z1190 32),Z2179,Z3508⟩,⟨Z542,Z1434,Z2537,Z3789⟩,⟨Z772,Z1723,Z2790,Z3940⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1026,(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨Z460,Z4125,Z460,Z460⟩,(R u57 Z1248 57),Z2227,Z3572⟩,⟨Z563,(R u85 Z1493 85),Z2616,Z3866⟩,⟨Z808,Z1761,Z2842,(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z175,Z4055,Z175,Z175⟩,(R u85 Z1068 85),Z2052,Z3323⟩,⟨⟨Z495,Z4143,Z495,Z495⟩,Z1325,(R u110 Z2367 110),Z3644⟩,⟨(R Z613 u108 108),(R Z1547 u96 96),Z2663,Z3904⟩,⟨Z894,Z1799,(R u57 Z2917 57),(R Z3977 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4002,Z35,Z35⟩,Z943,(R Z1866 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z331,Z4090,Z331,Z331⟩,(R u21 Z1133 21),Z2117,Z3439⟩,⟨Z520,Z1388,Z2421,Z3733⟩,⟨(R u110 Z706 110),(R u64 (R u32 Z1621 32) 64),Z2696,Z3927⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z985,(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨(R u1 Z408 1),(R Z4111 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,Z2193,Z3515⟩,⟨Z546,(R Z1441 u96 96),Z2565,Z3811⟩,⟨Z776,Z1728,Z2794,Z3944⟩⟩,⟨⟨⟨Z150,(R Z4041 u48 48),Z150,Z150⟩,Z1036,(R u101 Z2000 101),(R u110 Z3204 110)⟩,⟨⟨Z470,(R Z4129 u56 56),Z470,Z470⟩,(R u121 Z1268 121),(R Z2299 u46 46),Z3579⟩,⟨(R Z588 u28 28),(R u32 Z1503 32),Z2630,Z3881⟩,⟨Z818,Z1770,Z2886,Z3963⟩⟩,⟨⟨⟨Z180,Z4059,Z180,Z180⟩,(R u21 Z1080 21),Z2056,Z3331⟩,⟨⟨Z499,Z4148,Z499,Z499⟩,(R Z1337 u122 122),(R u110 Z2371 110),Z3658⟩,⟨(R Z617 u108 108),(R u63 (R u32 Z1560 32) 63),Z2678,Z3908⟩,⟨Z899,Z1809,(R u57 Z2923 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 (R Z1888 u5 5) 37),(R u57 Z2956 57)⟩,⟨⟨Z336,(R Z4097 u60 60),Z336,Z336⟩,(R u85 Z1157 85),(R Z2139 u46 46),Z3454⟩,⟨Z525,Z1392,(R u110 Z2463 110),Z3775⟩,⟨Z745,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),(R Z3931 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1011 u28 28),(R u110 (R u101 Z1939 101) 110),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,Z2211,Z3525⟩,⟨Z551,(R u21 Z1462 21),(R Z2589 u122 122),Z3821⟩,⟨(R u32 Z783 32),Z1750,Z2803,Z3949⟩⟩,⟨⟨⟨Z157,Z4045,Z157,Z157⟩,Z1040,Z2042,(R u63 Z3227 63)⟩,⟨⟨Z474,(R Z4134 u48 48),Z474,Z474⟩,Z1282,(R u110 (R u101 Z2311 101) 110),Z3614⟩,⟨Z592,Z1517,Z2643,Z3895⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,(R Z2906 u128 128),Z3968⟩⟩,⟨⟨⟨Z187,(R Z4063 u62 62),Z187,Z187⟩,(R u21 Z1085 21),(R u57 Z2070 57),Z3339⟩,⟨⟨Z504,(R Z4152 u62 62),Z504,Z504⟩,Z1341,(R u110 Z2380 110),Z3670⟩,⟨Z622,(R u63 Z1571 63),Z2682,Z3913⟩,⟨Z906,Z1814,(R u57 Z2927 57),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
