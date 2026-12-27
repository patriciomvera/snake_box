import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2743220 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11274838056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 16040730831) (lf 140753059381432)) (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 123709622395033) (lf 3375401)) (node (lf 99516071190661) (lf 12819341499) (lf 141302345490653) (lf 3506535)) (node (lf 88521223397525) (lf 8412670170696942895236) (lf 68727060930661) (lf 10469269532))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (lf 30239321546759) (lf 53331750363153) (lf 1720444884026638398)) (node (node (lf 113809185431687) (lf 15033172054) (lf 113809185431687) (lf 113809185431687)) (lf 16040452263) (lf 68725987057741) (lf 3424567)) (node (lf 47832447000599) (lf 139100906021021) (lf 59930162274341) (lf 3416479)) (node (lf 86441664369572614550765582) (lf 12101424440460528091144) (lf 1957999) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 15033172022) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929608) (lf 123709085524113) (lf 3350935)) (node (node (lf 1543675923) (lf 15301697636) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 139103322218653) (lf 3424585)) (node (lf 1261025489527685140) (lf 69823216672815) (lf 1612349146718330918) (lf 13087408144)) (node (lf 18143888220177) (lf 1679555) (lf 13577312605488510992464) (lf 10604232734))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 118761551593620) (lf 3408153)) (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524820) (lf 69825364418639) (lf 3490135)) (node (lf 50029859676187) (lf 55530505183301) (lf 132506789388489) (lf 98966247473176)) (node (lf 88521223381137) (lf 15906513101) (lf 9445818463007429755056) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 11274993704) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 13893165199) (lf 141304224653501)) (node (node (lf 110512261243017) (lf 131954818023496) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 6376104027) (lf 3506473)) (node (lf 117108525670533) (lf 4094124085) (lf 141302345490593) (lf 3211631)) (node (lf 121508719730843) (lf 56630687899719) (lf 62129722466349) (lf 10469425180))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 132505178595529) (lf 141304224686305)) (node (node (lf 113810124955783) (lf 1925206) (lf 113810124955783) (lf 113810124955783)) (lf 3288719401) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 84023517438318590189256710) (lf 139100905906333) (lf 128108474179749) (lf 3473791)) (node (lf 8191075032088930599054) (lf 12101532530700077006856) (lf 69826572574799) (lf 98966650126366))) (node (node (node (lf 11208417415) (lf 1925174) (lf 11208417415) (lf 11208417415)) (lf 128105521160357) (lf 8265082710607389065360) (lf 3547567)) (node (node (lf 10403111059) (lf 15301853284) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 139103053652125) (lf 3195211)) (node (lf 101715094462613) (lf 175926021685296) (lf 1908841) (lf 123154966773776)) (node (lf 53328528777233) (lf 1794255) (lf 13577312605488242360368) (lf 12080930868))) (node (node (node (lf 79791760605864921497911300) (lf 1925187) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532079) (lf 188022797295686) (lf 3522841)) (node (lf 83417800140907063963435012) (lf 34638307581975) (lf 123160269373646) (lf 3375457)) (node (lf 120407194837147) (lf 55530236715013) (lf 128108474212521) (lf 109961363914776)) (node (lf 725166411895472272) (lf 13758931085) (lf 827477) (lf 1335398)))) (node (node (node (node (lf 1335443) (lf 11275165736) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 1712209) (lf 140754468831420)) (node (node (lf 42333143965709) (lf 123159530176596) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488437388) (lf 122060556427418) (lf 3309867)) (node (lf 7822122132367603810436) (lf 4094074909) (lf 141302345474209) (lf 3441009)) (node (lf 8117288054694580748428) (lf 98530627489893313900199942) (lf 132507057823917) (lf 116558702215196))) (node (node (node (lf 7231862348606289805445) (lf 131953475846196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811120685952352403462) (lf 132505178595473) (lf 3187075)) (node (node (lf 114909770817673) (lf 125359358771296) (lf 114909770817673) (lf 114909770817673)) (lf 3288702993) (lf 139103053766869) (lf 3473729)) (node (lf 86871620378770) (lf 4228341815) (lf 127558718357668) (lf 85771570872336)) (node (lf 1318945) (lf 128107132035209) (lf 110620845065368920025317422) (lf 116558836432926))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 51132995510293) (lf 3293455)) (node (node (lf 29138736029715) (lf 16912449638) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 53332690034775) (lf 3342667)) (node (lf 6789122479188201341064) (lf 175925887369248) (lf 62129454243913) (lf 131951059927056)) (node (lf 6509830169) (lf 1053962173398220994) (lf 141303419347153) (lf 1597603))) (node (node (node (lf 92919001325703) (lf 16107724912) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 1540282755446259734) (lf 3490079)) (node (lf 99516071190675) (lf 170427993604118) (lf 1843297) (lf 3490145)) (node (lf 981886983818403986) (lf 125907840344261) (lf 15638012073) (lf 125354526933016)) (node (lf 319523) (lf 6376005711) (lf 2105561) (lf 16107044899)))) (node (node (node (node (lf 2483134469) (lf 11275321384) (lf 2483134469) (lf 2483134469)) (lf 8412526040113556504708) (lf 53331750395977) (lf 69826438225983)) (node (node (lf 918828892453707908) (lf 15772319828) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468967) (lf 53332555816989) (lf 3473717)) (node (lf 30238650343447) (lf 8389107741) (lf 9445746397716005126304) (lf 3252619)) (node (lf 8117414157133615890572) (lf 113263053914246) (lf 139104127590573) (lf 10469818396))) (node (node (node (lf 4764803079) (lf 1597494) (lf 4764803079) (lf 4764803079)) (lf 26940786647049) (lf 132506252353741) (lf 3260675)) (node (node (lf 7674638256168252850316) (lf 131956428636256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 139103322218709) (lf 3178821)) (node (lf 18143619768341) (lf 8523341879) (lf 61029942616103) (lf 92368640737296)) (node (lf 2214846489) (lf 8560262142083443769480) (lf 131407344681134) (lf 10604036126))) (node (node (node (lf 13745036271621) (lf 704579) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034123400) (lf 119311307415701) (lf 3277077)) (node (node (lf 29139004497941) (lf 16912449643) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447573) (lf 53332690001951) (lf 3539285)) (node (lf 7969822190145161576584) (lf 1614019) (lf 62129454227497) (lf 86871619387416)) (node (lf 123705863954589) (lf 5436448781) (lf 9445818464107210014896) (lf 14228414548))) (node (node (node (lf 92918464454789) (lf 1597566) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 14564368585) (lf 3227941)) (node (lf 117110136283283) (lf 12416622761) (lf 12986944728738600452128) (lf 3359079)) (node (lf 51131384602653) (lf 125908377247941) (lf 909419) (lf 131951596797976)) (node (lf 29140078370853) (lf 7449862223) (lf 17248887001) (lf 1032227))))) (node (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 14027448463) (lf 2072701)) (node (node (lf 92919001391241) (lf 13422608456) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 15101272217) (lf 3408169)) (node (lf 117108257235077) (lf 12685107355) (lf 123710025212065) (lf 3539303)) (node (lf 103914654638235) (lf 8412670172895966150788) (lf 62129722662989) (lf 10940022812))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 62127843385361) (lf 1720444884026638398)) (node (node (lf 96217938927759) (lf 15301640278) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 53332555702301) (lf 3473719)) (node (lf 47832446984211) (lf 103915996946589) (lf 13134568226422339960868) (lf 3359103)) (node (lf 122606352326811) (lf 99135754491495030974873608) (lf 69826572574823) (lf 10470015004))) (node (node (node (lf 10134560903) (lf 15301640246) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331913224) (lf 132505178546321) (lf 3449251)) (node (node (lf 1812111379) (lf 15772450916) (lf 1812111379) (lf 1812111379)) (lf 97318390276241) (lf 139103053717709) (lf 3457353)) (node (lf 1261021641035644936) (lf 69823216672799) (lf 1612345848116068390) (lf 109960827043856)) (node (lf 2214830105) (lf 1794253) (lf 13577312605488510992432) (lf 11274616867))) (node (node (node (lf 40133852274697) (lf 15302418532) (lf 40133852274697) (lf 40133852274697)) (lf 1417379) (lf 120960574849172) (lf 3424537)) (node (node (lf 29139004465157) (lf 16107159664) (lf 29139004465157) (lf 29139004465157)) (lf 101167217803412) (lf 69825364418591) (lf 3539287)) (node (lf 10404369013426501148690) (lf 42336097181701) (lf 132506789388457) (lf 10200989720)) (node (lf 123705863938201) (lf 14027432077) (lf 1024101) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 16040845519) (lf 141304224522429)) (node (node (lf 6198790635083801870468) (lf 138551887888456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 14967087323) (lf 3522857)) (node (lf 117110136348821) (lf 4094124061) (lf 123709890961617) (lf 3285391)) (node (lf 103914654638229) (lf 47833655336967) (lf 110016824881924623630434348) (lf 10469531676))) (node (node (node (lf 11074183301) (lf 12080431156) (lf 11074183301) (lf 11074183301)) (lf 56628540137479) (lf 114912858284177) (lf 17248952545)) (node (node (lf 82209907429036952849072136) (lf 16107044950) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719377) (lf 123709890978005) (lf 3375425)) (node (lf 84023517546408279781031942) (lf 851282596235411612) (lf 130307497435301) (lf 3506559)) (node (lf 8191210140627843104918) (lf 110514274869385) (lf 69826572574767) (lf 10603642910))) (node (node (node (lf 13355901063) (lf 16107044918) (lf 13355901063) (lf 13355901063)) (lf 128104447385737) (lf 8855378520966094717072) (lf 3383707)) (node (node (lf 84672462880915) (lf 876646) (lf 84672462880915) (lf 84672462880915)) (lf 797232803100295312) (lf 9298167940976811344076) (lf 3244363)) (node (lf 101715631349911) (lf 175926021685280) (lf 62129454243941) (lf 125353990062096)) (node (lf 6509830173) (lf 1925327) (lf 13577312604388730732592) (lf 442403))) (node (node (node (lf 84122371432583) (lf 1597547) (lf 84122371432583) (lf 84122371432583)) (lf 1925295) (lf 188022797295638) (lf 3293467)) (node (lf 83418980732527781374738436) (lf 1396149973036613654) (lf 123160269373598) (lf 3408225)) (node (lf 120407194820755) (lf 97926681079912863791333380) (lf 16175145161) (lf 116558433779736)) (node (lf 1008894837821505680) (lf 15906611405) (lf 827445) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 15771959336) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 53331750412361) (lf 140754468700348)) (node (node (lf 95118293082253) (lf 125358553464916) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 1810525) (lf 3326251)) (node (lf 1237015) (lf 8389107765) (lf 9445746397716005191888) (lf 3457393)) (node (lf 8117414157133615939732) (lf 98531217785703672605851654) (lf 139104396091597) (lf 10469687324))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 123709085556937) (lf 3195139)) (node (node (lf 6493974569610265067656) (lf 15033221216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703085) (lf 121510733455517) (lf 3506497)) (node (lf 86871620378758) (lf 8523341883) (lf 129757741613220) (lf 86871082516496)) (node (lf 18144022470681) (lf 8560262142083443769540) (lf 110621361578709332567638062) (lf 10603905054))) (node (node (node (lf 13745036271623) (lf 13423370312) (lf 13745036271623) (lf 13745036271623)) (lf 8560118009301034123428) (lf 1531274456545656852) (lf 3522833)) (node (node (lf 46730922074131) (lf 1032294) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 69825498701915) (lf 3359055)) (node (lf 7969714099905612644488) (lf 1597507) (lf 62129454243881) (lf 138548129792016)) (node (lf 6509830161) (lf 5436448837) (lf 141303419347121) (lf 13422362659))) (node (node (node (lf 110511187370119) (lf 16912449603) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 123709622493385) (lf 3522847)) (node (lf 117108257235091) (lf 1396149973036613654) (lf 53332690051153) (lf 3514795)) (node (lf 1286173) (lf 125908377215173) (lf 1080992018976014504) (lf 10201382936)) (node (lf 1351843) (lf 7449747535) (lf 2105529) (lf 16107462768)))) (node (node (node (node (lf 2483200005) (lf 12080037940) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 62128917192781) (lf 210015244632158)) (node (node (lf 1171471) (lf 131955623329876) (lf 1171471) (lf 1171471)) (lf 4228243471) (lf 53332555767885) (lf 3506485)) (node (lf 47830836387863) (lf 95509714816837451367415836) (lf 9445746397715736690848) (lf 3449251)) (node (lf 1302559) (lf 1646665) (lf 8855504637150434525356) (lf 10469859356))) (node (node (node (lf 2617434119) (lf 13422362678) (lf 2617434119) (lf 2617434119)) (lf 10920688686960707141640) (lf 123709085556881) (lf 3293443)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7583703057) (lf 123709890928797) (lf 3227975)) (node (lf 13745439023113) (lf 8523341871) (lf 57731273252903) (lf 98965710602256)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 1974385) (lf 15771877406))) (node (node (node (lf 22541666164741) (lf 1597526) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 121510330671253) (lf 3277079)) (node (node (lf 46731190542357) (lf 16913358972) (lf 46731190542357) (lf 46731190542357)) (lf 101716973625493) (lf 69825498701903) (lf 3359063)) (node (lf 7969822190145161560200) (lf 1630403) (lf 57731139051561) (lf 10200834072)) (node (lf 88521357598865) (lf 7315628109) (lf 8892402629997261095088) (lf 704547))) (node (node (node (lf 110510650499205) (lf 116561655005256) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 119311307448473) (lf 3309861)) (node (lf 86321931657349) (lf 12416622745) (lf 1585320401457250336) (lf 3408231)) (node (lf 51131384569877) (lf 125908377182341) (lf 1941739) (lf 138548666662936)) (node (lf 24741763391493) (lf 100949364644900102929432590) (lf 17248886969) (lf 1335422))))) (node (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (lf 88255274414894044026257412) (lf 14966972615) (lf 68726792364093)) (node (node (lf 110511187435657) (lf 13422649416) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 14564270233) (lf 3424553)) (node (lf 117110136316053) (lf 12819325083) (lf 123710025179345) (lf 3309933)) (node (lf 121506840682651) (lf 1630279) (lf 68727060930637) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 12080300084) (lf 13221568645) (lf 13221568645)) (lf 56627600613383) (lf 62128917192721) (lf 17249050865)) (node (node (lf 113810124972175) (lf 835670) (lf 113810124972175) (lf 113810124972175)) (lf 8781505959783715618958) (lf 68725987057693) (lf 3506487)) (node (lf 47832447049751) (lf 139100905971885) (lf 130307766132933) (lf 3383707)) (node (lf 122606218076311) (lf 12101532526851584983048) (lf 62129856897103) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 835638) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 132506252353681) (lf 3482023)) (node (node (lf 10134659219) (lf 131956697071716) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 121510330736797) (lf 3490121)) (node (lf 1261025489527685128) (lf 12819316910) (lf 13208364209916567142438) (lf 116557896908816)) (node (lf 53328528777241) (lf 1925325) (lf 111225344864161882050265136) (lf 11275624488))) (node (node (node (lf 40134926016521) (lf 835651) (lf 40134926016521) (lf 40134926016521)) (lf 1925293) (lf 990910679573102740) (lf 3473689)) (node (node (lf 46731190509573) (lf 16912466044) (lf 46731190509573) (lf 46731190509573)) (lf 103366241058964) (lf 123710025195679) (lf 3277149)) (node (lf 87421711769747) (lf 55531042054213) (lf 15638241481) (lf 10201096216)) (node (lf 123705863938193) (lf 14832738501) (lf 1024085) (lf 15302156388)))) (node (node (node (node (lf 1335431) (lf 125355600674856) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 14966972559) (lf 139104127525053)) (node (node (lf 7379454313395251101828) (lf 13422805064) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992653) (lf 14832853147) (lf 3244331)) (node (lf 117110136283269) (lf 8389107771) (lf 123709890961569) (lf 3342703)) (node (lf 121508719763613) (lf 56630687948871) (lf 110016824868412175078228012) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 132506252353743) (lf 141304157569248)) (node (node (lf 114908697059465) (lf 16912449622) (lf 114908697059465) (lf 114908697059465)) (lf 7583703087) (lf 139103322218715) (lf 3408193)) (node (lf 87421443301523) (lf 1135011022429847708) (lf 129757943210180) (lf 3539327)) (node (lf 8191210140627843104910) (lf 128107132035271) (lf 69826438291535) (lf 10603749406))) (node (node (node (lf 13356032135) (lf 16912449590) (lf 13356032135) (lf 13356032135)) (lf 101716705222793) (lf 8855446076609906966672) (lf 3178761)) (node (node (lf 1220629) (lf 1925222) (lf 1220629) (lf 1220629)) (lf 1080961229026328744) (lf 9298167940976811278492) (lf 3260747)) (node (lf 119307280507017) (lf 1441185969645944864) (lf 57731273498697) (lf 9664512016)) (node (lf 2214797329) (lf 1794243) (lf 132507057856721) (lf 1335350))) (node (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 1532067) (lf 188022327394326) (lf 3391773)) (node (lf 83418980840616371454885892) (lf 170428463505446) (lf 123160269275294) (lf 3440993)) (node (lf 837756402579759250) (lf 97926681115943859833552900) (lf 16175145129) (lf 10201251864)) (node (lf 1008894837687255184) (lf 1695823) (lf 696373) (lf 1335403)))) (node (node (node (node (lf 873787397950718084) (lf 131952670539816) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 62127843434569) (lf 139104060407996)) (node (node (lf 112710479126669) (lf 14227914836) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 53332555817045) (lf 3375413)) (node (lf 30238247673875) (lf 4094009373) (lf 8302034753247350751392) (lf 3482023)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 139104396091565) (lf 123155772080156))) (node (node (node (lf 1006706695) (lf 12080627764) (lf 1006706695) (lf 1006706695)) (lf 95668720124038) (lf 132505178579145) (lf 3227907)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288670225) (lf 139103053766813) (lf 3522881)) (node (lf 86871553228934) (lf 4228309039) (lf 1062977070777794724) (lf 9663963152)) (node (lf 2214846493) (lf 7969930299079227113608) (lf 110621361574202983892762670) (lf 123155906297886))) (node (node (node (lf 22541666164743) (lf 14227767363) (lf 22541666164743) (lf 22541666164743)) (lf 8560081976655523119240) (lf 121510599237829) (lf 3178773)) (node (node (lf 46731190509587) (lf 16107044971) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136010772) (lf 53332690001999) (lf 3391829)) (node (lf 7969822190145161576596) (lf 565315) (lf 57731273269289) (lf 9664708624)) (node (lf 88521357631641) (lf 6241787981) (lf 141303419117745) (lf 13423108168))) (node (node (node (lf 110512261111943) (lf 16913031292) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 15101272277) (lf 3178789)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 1585320401457348688) (lf 3539297)) (node (lf 33537319477269) (lf 117111478853765) (lf 1925227) (lf 10201423896)) (node (lf 1368227) (lf 6375989319) (lf 1908921) (lf 16912449571)))) (node (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 53331750395921) (lf 210015244632126)) (node (node (lf 9961593105864873598982) (lf 138552693194836) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702695) (lf 68725987057749) (lf 3522869)) (node (lf 30238247673863) (lf 103916399665309) (lf 9445746396616225063072) (lf 3219847)) (node (lf 86440483642843358226989070) (lf 44535120437257) (lf 9298240007368015970476) (lf 15771861020))) (node (node (node (lf 4764917767) (lf 14227767350) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331929636) (lf 132505178579089) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 15033417824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 139103322218701) (lf 3342663)) (node (lf 18143619768329) (lf 8523341855) (lf 61029808136231) (lf 9664118800)) (node (lf 2214846481) (lf 12175328519692063703106) (lf 62129856716849) (lf 131951999451166))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 385069) (lf 120960776315076) (lf 3293463)) (node (node (lf 29138736029701) (lf 1032299) (lf 29138736029701) (lf 29138736029701)) (lf 103915996881045) (lf 69825498701855) (lf 3424599)) (node (lf 1269787) (lf 1613893) (lf 62129453998121) (lf 10939990040)) (node (lf 123705863954585) (lf 14027432133) (lf 9445818464107209818288) (lf 1335382))) (node (node (node (lf 92919001325701) (lf 13422477384) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 14564368537) (lf 3227943)) (node (lf 99516339658901) (lf 12416524441) (lf 1585320401323032608) (lf 3424615)) (node (lf 85835946946058649289785356) (lf 7822338331541218279556) (lf 1958123) (lf 10201579544)) (node (lf 29139809902597) (lf 14027448519) (lf 17248755897) (lf 98967321215016))))) (node (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 110512261177481) (lf 15772221512) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 1008925627771322520) (lf 3457321)) (node (lf 99516339626117) (lf 1548349) (lf 141302345490641) (lf 3342701)) (node (lf 103914386186389) (lf 47834058006599) (lf 68727060930605) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 30239724199943) (lf 123709085573321) (lf 17249050849)) (node (node (lf 113811198713999) (lf 876630) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 105181121531399715726917660) (lf 3522871)) (node (lf 47832446984199) (lf 139100905971869) (lf 130307766132901) (lf 3441023)) (node (lf 122606218076303) (lf 12101532530700077023240) (lf 62129856897071) (lf 92369580261406))) (node (node (node (lf 13355786375) (lf 876598) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 8855446076609906966728) (lf 3514795)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 139103053717661) (lf 3539273)) (node (lf 1261025489527668744) (lf 1441185969645944864) (lf 1612349146650951718) (lf 9664380944)) (node (lf 2214830097) (lf 1695939) (lf 13577312605488510795824) (lf 12080021539))) (node (node (node (lf 40134926082057) (lf 1597542) (lf 40134926082057) (lf 40134926082057)) (lf 1433763) (lf 52232641372183) (lf 3490073)) (node (lf 46732801187861) (lf 846777897163456660) (lf 123710025097375) (lf 3318163)) (node (lf 102815008792731) (lf 46734143692805) (lf 15638241449) (lf 13087473688)) (node (lf 123705863905425) (lf 15906480325) (lf 1024053) (lf 835619)))) (node (node (node (node (lf 1597575) (lf 11275124776) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 8781650092566125265038) (lf 140754468831452)) (node (node (lf 15944059559941) (lf 14227783764) (lf 15944059559941) (lf 15944059559941)) (lf 15906349229) (lf 14967070875) (lf 3260715)) (node (lf 6641530511650192507012) (lf 4094074925) (lf 123709890896033) (lf 3375473)) (node (lf 121508719730829) (lf 56630687883271) (lf 139104396091621) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 123709085573265) (lf 3162371)) (node (node (lf 97317584773257) (lf 1032278) (lf 97317584773257) (lf 97317584773257)) (lf 3288703017) (lf 123709890977949) (lf 3440961)) (node (lf 87421443301511) (lf 1564735) (lf 129757943210148) (lf 83572547584016)) (node (lf 8191210140627843072142) (lf 114912455614601) (lf 69826438291503) (lf 109961766567966))) (node (node (node (lf 7305658333200028598407) (lf 1032246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128105521225897) (lf 1744981) (lf 3227913)) (node (node (lf 15944596496403) (lf 16107044966) (lf 15944596496403) (lf 15944596496403)) (lf 1080961229026328720) (lf 1826911) (lf 3293515)) (node (lf 101715631349909) (lf 175926021586976) (lf 57731273498665) (lf 15771762704)) (node (lf 53328528744465) (lf 1925339) (lf 132507057856689) (lf 1335363))) (node (node (node (lf 110510650499207) (lf 16107044931) (lf 110510650499207) (lf 110510650499207)) (lf 1925307) (lf 1540282755446259734) (lf 3522845)) (node (lf 86321931657363) (lf 170428463505430) (lf 122610177917086) (lf 3473761)) (node (lf 981871590655615122) (lf 117111747322053) (lf 132506789159081) (lf 123155503644696)) (node (lf 303139) (lf 5436465223) (lf 2105577) (lf 1925283)))) (node (node (node (node (lf 1409359877) (lf 138549740404776) (lf 1409359877) (lf 1409359877)) (lf 8412526037914533249156) (lf 62128917192783) (lf 1153060608667254972)) (node (node (lf 918828892453732493) (lf 14227955796) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449485359) (lf 68725987057755) (lf 3391797)) (node (lf 47830433718291) (lf 8389107757) (lf 9445746397716005191840) (lf 3539313)) (node (lf 8117414155484147122316) (lf 109964519030918) (lf 139104127590605) (lf 125354795368476))) (node (node (node (lf 2617319431) (lf 548918) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 114912724066449) (lf 3252619)) (node (node (lf 7674638247921714299016) (lf 15772418144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703081) (lf 123709890928845) (lf 3547567)) (node (lf 1253401) (lf 4228309023) (lf 61029942616135) (lf 10939924496)) (node (lf 53328528793629) (lf 8560262138234951729288) (lf 132507191861423) (lf 125354929586206))) (node (node (node (lf 40133852209159) (lf 14228676692) (lf 40133852209159) (lf 40133852209159)) (lf 8560118005452542083208) (lf 121510599237781) (lf 3227925)) (node (node (lf 15944596496389) (lf 16108052592) (lf 15944596496389) (lf 15944596496389)) (lf 103916265447589) (lf 69825498701911) (lf 3473749)) (node (lf 7969822186296669536392) (lf 581699) (lf 62129454227529) (lf 85772107743256)) (node (lf 88521357631633) (lf 7315529805) (lf 9445818464107210014928) (lf 14227767331))) (node (node (node (lf 84122371432581) (lf 1032259) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 123709622493337) (lf 3195173)) (node (lf 117108525670547) (lf 101716973658265) (lf 1585320401457348640) (lf 3539301)) (node (lf 51129505521685) (lf 125907571875973) (lf 893035) (lf 15771828248)) (node (lf 1351717) (lf 5302181903) (lf 1777849) (lf 16912769148)))) (node (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 62128917192777) (lf 210015244501054)) (node (node (lf 87420906365063) (lf 14228111444) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 53332555767837) (lf 3359031)) (node (lf 47830433718279) (lf 139100906021045) (lf 1876069) (lf 3391869)) (node (lf 86441664369572614550798358) (lf 12101532530700077023300) (lf 9298226494919463764140) (lf 131951865233436))) (node (node (node (lf 4765048839) (lf 704566) (lf 4765048839) (lf 4765048839)) (lf 10920940888539839889416) (lf 132506252353737) (lf 3326211)) (node (node (lf 1204243) (lf 15301656676) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 123709890863261) (lf 3375433)) (node (lf 18143619751945) (lf 69823216705591) (lf 1612349146718330950) (lf 9664225296)) (node (lf 6509830175) (lf 1695949) (lf 62129454063665) (lf 138549069316126))) (node (node (node (lf 40134925950981) (lf 15033983072) (lf 40134925950981) (lf 40134925950981)) (lf 10994736881380318609442) (lf 120960776315028) (lf 3375385)) (node (node (lf 46730922074117) (lf 1925246) (lf 46730922074117) (lf 46730922074117)) (lf 103366442524836) (lf 69825364451415) (lf 3473751)) (node (lf 32437673631771) (lf 46734412161093) (lf 16175145189) (lf 92369177608216)) (node (lf 123705863954577) (lf 14832771277) (lf 9445818464106941382832) (lf 15033172003))) (node (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 7315365933) (lf 15101272265) (lf 3309863)) (node (lf 117108525703317) (lf 101716906541208) (lf 123710025212113) (lf 3457383)) (node (lf 85837127663781805736230924) (lf 8412634141899923931268) (lf 1941613) (lf 86871887822876)) (node (lf 55528894308389) (lf 14966989007) (lf 15638143161) (lf 11274731560))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6d4473c3370695 0x23ae1c4846891d3 0x23b61c684d508d1 0x23be331871b0dd9) (w 0x82c17348f189ee 0xd0c30f48f3820e 0x192c36d846e91eb 0x23e60a288f78cbe)) (q (w 0x1c9436d48fb89b2 0x11bc47fc6bf11fb 0x24061c48555074a 0x1b7c32286ff0a85) (w 0x1554111846f0c8b 0x1c9434f49038712 0xbbc483c65f120b 0x23d2485c1411213))) (q (q (w 0x1c8438f490d89ba 0x15402d8000921f 0x244e09081409223 0xdfa48ac5a30c39) (w 0x117422f858f005a 0x31c0b649178c1e 0x23f432f49198302 0x187a48ec46b1237)) (q (w 0x247e36e86430e4e 0x248627384e507a1 0x1c8a491c12505dd 0x4bc00a49258e4a) (w 0x4942364927825a 0x24ae48f846a9253 0x1182496c12509c6 0x24c6086892f86ea)))) (q (q (q (w 0x20c4419858f1051 0x22742c788929267 0x7740ac49359136 0x208423c8822926f) (w 0x11f4242887a9273 0x1da423c876a9277 0x120c43f493d9276 0x11fc3b7493f890a)) (q (w 0x19b24a0c93f0ed2 0x41422f466d8e42 0x251617d86009287 0xbf44a3c5710c01) (w 0x209c3fe88330c4e 0x184447249499042 0x253639086ac9297 0x1804446856b11c5))) (q (q (w 0x25462c7860e929f 0x254e40384771015 0x1c8c4aac7250dd1 0x1b7a4acc4fb12af) (w 0x1a524adc6ff0e2a 0x1c8436a495d920a 0x1da42b287708dab 0x25862c7852c92bf)) (q (w 0x1b6a4b1c5690a59 0x2596234895592aa 0x1acc4b3c6f30de1 0x11724b5c4fb12d3) (w 0xbf43fe496d86de 0x230c138496f85f6 0x25c60f98207041a 0x251a4b9c3390c3d))))) (q (q (q (q (w 0x12e4289497585f2 0x25e639286aa92ef 0x1aaa4bdc43f0771 0xd3c176897d920a) (w 0x26062b5860092ff 0x1e424c1c2fd0f09 0x20824c2c787020a 0xdbc2324987890a)) (q (w 0x262e0ea81a89313 0x14724c6c69f05d9 0x4143fe498f887e 0x1c943874991900e) (w 0x185a4cac6f91327 0x18f432e49978b1e 0x227408288328c7b 0x20d4082889e8cbb))) (q (q (w 0x20c4082889a9333 0x267637484fa9337 0xef434886e70d9d 0x3e4170499f84be) (w 0xfde1fb84689343 0x1a4e12f86410d25 0x54a4d1c3270c25 0x3fc41149a583aa)) (q (w 0x117a4c2c98501fa 0x7543d349a7898e 0x26ae4b4834e9353 0x26b61db83dd0771) (w 0x185a4d7c7210d2d 0x21f24d8c4c90b26 0x131c4d149b3890a 0x26de19382e0936b)))) (q (q (q (w 0x25e439149b98216 0x184a4ddc34f12f3 0x7543da49bd8a12 0x7d412b49bf83c6) (w 0x1c9437c49c183e6 0x27162c785d69387 0x1c8a348c69104bd 0x123428b47239326)) (q (w 0x271e391861c9327 0x16e24e4c4c11345 0xf9c2eb49cb880e 0x122c1f283d0939b) (w 0x273e28d851d080a 0x1eca4e8c9791229 0x274e3ee885b124e 0x215c3ec89270f61))) (q (q (w 0x27564be834a924f 0x22024ebc5e31101 0x13144c449d98bd6 0x276e04281529313) (w 0xbaa4eec08502b1 0x178c3b842eb92fa 0x1dac17d882293bf 0x1d8c17d881a93c3)) (q (w 0x27962f3877a93c7 0x25fa4c6c64b1319 0xce417649e78672 0xce44ea82ec93d3) (w 0x1c7e4a6871e93d7 0x253634b87210d05 0x1aba4f6c0fb02b5 0xd444f7c6850e36)))))) (q (q (q (q (q (w 0xf9c2ce49f1847a 0x11c432486e293e7 0xdcc29849f58d4e 0x27e60e589ea93ef) (w 0x8f24fdc5eb0ee1 0x1b8423449fd83ee 0x135c17686a50c8e 0x1c6c36e49ff8672)) (q (w 0x11a4501c7271403 0x192c36d8468940b 0x281e38d86c08db7 0x282e1d38a098dda) (w 0x1c6c3504a0d89f6 0xbb4507c7270d43 0x1943974a118c3e 0x285638c86349427))) (q (q (w 0x14b4298828b0b39 0x28661928270942f 0x2862342c71b0d09 0x28543654a19863e) (w 0xbc250ac3bd0002 0x11a250dc64b0d3e 0x17943bd4a1d89ae 0x28862f48770943f)) (q (w 0xd3a511c98d0d7d 0x165c2974a258672 0x28a618382e0944f 0x28ae190832904e1) (w 0x18fa516c9570c3d 0x174c4f9463f8c82 0x14bc12d8531050a 0x13d2320c2f9041a)))) (q (q (q (w 0xd7429649f392ce 0x28c637986e0945f 0x3d41704a338d4a 0x15640ff823c946b) (w 0x28e619c8a10946f 0xbb251dc5e50ed5 0x28f637086470d4a 0x13dc51fc9690695)) (q (w 0x25964b284f69483 0x175a521c41f09f9 0x13da142c5df050a 0x1b842364a4592aa) (w 0x291e17986a50c8e 0x1b8432386a505e1 0x167a524c46f0dc3 0x902142c5d7050a))) (q (q (w 0x1b143238689056e 0x191e2ae841f074e 0x23ea524c1211491 0xa9c1a848fb8236) (w 0x293637986c49497 0x9041d38a4f8d12 0x294e18c89ea94a3 0x13ea334c6490cd1)) (q (w 0x36c3c34a55884a 0x18dc31a800094af 0x112622485d694b3 0x512478c8f1028d) (w 0x19243454a5b80c2 0x1a9e32486a68d17 0x282627e8a090741 0x297620f855d074d))))) (q (q (q (q (w 0x192434e4a5f80ce 0x1a36346825e8d3b 0xef2530c0670749 0xc7413846cb8d96) (w 0x10843aa43238646 0x1c4e38a871294c7 0x13f42e58a658dde 0x29a62f488c694cf)) (q (w 0xd961b28557073d 0x29ae472862511c5 0x1242536c5e91191 0x1c843304a6f82d2) (w 0x17a444046978d2e 0x28de15b8a368e43 0x1e7a538c0db0f1d 0x17a44624a7381b6))) (q (q (w 0x172c324871694eb 0x1a844f446498d6a 0xa1c17046a18d5e 0x29e62f6882894ef) (w 0x25744f44a7b8bd2 0x192c34f89e892bb 0x1b0e38a86c28c97 0x38452b4a7d8cca)) (q (w 0x29fe53e814694af 0x74427d864b0dd1 0x107c21287428c97 0x2a0e18389ea9503) (w 0x1ce2542c6af069d 0x2972543c06700c6 0x244252ec06714fe 0x51231ac6370c6a)))) (q (q (q (w 0x198231bc2f3120e 0x18bc00049078daa 0x17b4419462f8c62 0x1b86370846c8c63) (w 0x1994343c7150d0d 0x244c48d846c9223 0x127c27b4a898242 0x2a360e284f69517)) (q (w 0x512547c3190695 0x6ec47d4a91823a 0x198e38d866291f7 0x2a560a08a938d5e) (w 0xcdc1794a97869e 0x135c5228a1c9533 0x2a6e24f8788948b 0x51a54ec11b0f55))) (q (q (w 0x2a8606e8a9f80ba 0x206c551c5eb1085 0x190c3938972954b 0x135c23786438dba) (w 0x2aa61bd8530954f 0xd44555ca930289 0x224a557c067155b 0x3740a34ab18bc6)) (q (w 0x11bc4aa84fa9567 0x2ade53e8144956b 0x206255cc5eb118d 0x32a55dc80909ae) (w 0x178c4144abd82ca 0x2ad2560c373157f 0x1c9435f4ac3883e 0x2b1e2f6889c958b))))))) (q (q (q (q (q (q (w 0x1e82564c49f1489 0x17ac4494acb893e 0x2cc1f18446959b 0x1c9434043e38176) (w 0x177a34fc69f159f 0xd0c4964ad18c4a 0x2b562f6888e95a7 0x56256bc2fd0c01)) (q (w 0xbb256cc08503b6 0x20c40c4adb866e 0x187a56ec15b0eaa 0x1b7450e4adf867a) (w 0x20f236ec7270e36 0x44c3704ae18bca 0x2b96044815a95c7 0xd42573c48505fa))) (q (q (w 0x13f437886f30d66 0x2ba615a83508de3 0x25ca575c5e51045 0xbac1a74aed89ae) (w 0x2bbe2f6889085d7 0x2bc629883e70a5d 0x189c579c5e711c9 0x293c1d24af5917a)) (q (w 0x2be62f188e495ef 0x2a2257dc4bb0f45 0x224257ec0db0386 0x2a541a84aff8bca) (w 0xc640e18350952b 0x2c0e0ea8ae69603 0x51a56fc4e315bd 0x15741208b059222)))) (q (q (q (w 0x19c1204b0780ce 0x271e4e385c29613 0x2c2e1c484e308dd 0x1172586c0db0f11) (w 0x2c4623a8b0f8972 0x1804308852705bd 0x2c4e2d1861a8a4f 0x57e0af8161133d)) (q (w 0x1c9a0b0c7230b91 0x1843a14b158e36 0x1bcc3804b1780ce 0x15144ad846c9633) (w 0x1b1658c86c49637 0x2c662d685af133d 0x2c762e189950a7d 0x170c58fc71b0e21))) (q (q (w 0x137c4cf4b218dfa 0xf5c2c3833f0682 0x170c30e861b07e2 0x1c6c38787270b92) (w 0x151437c86fd0e4a 0x17221a0c5a30446 0x2c842a04b238e1e 0x2c9602281589643)) (q (w 0x2c9e2d185811641 0x4040ad802305c5 0x23d627188f49653 0x188a17ac6a305e9) (w 0x188e37e871b0e4e 0xbd61a1812505e9 0x2cae25e84330a39 0x2cb6443856b11ad))))) (q (q (q (q (w 0x1ea258acb150df9 0x248640f882f1242 0x146a37fc7150dfd 0x2b3c37c4715885a) (w 0x2cbe03f89ec959f 0x1efa598c4110a39 0x2cce45688e509c6 0x2cd60ac802102a9)) (q (w 0x1b0259bc0fd05cd 0xea42e586c1963e 0x150a58fc0650846 0x280c2354b39870a) (w 0x8401182e69677 0x2cfe2c78610967b 0x2d0644d85a31129 0x118247acb3b11e9))) (q (q (w 0xf8428e4b43820a 0x18fe31f8000968b 0x2d1e47182b90ea9 0x22345a4c389148d) (w 0x1ef25a5c84f115e 0xcb25a6c84b024a 0x8441714b4f84d2 0x2d4e4bc862096a3)) (q (w 0xe9a5aac5a3069a 0x108c2d185c90d82 0x29de53b82e296af 0x2d6600280030269) (w 0x2d6e3958a3108e1 0x149c14584bd0b35 0x2d7616f86110c26 0x2d56271833d16a9)))) (q (q (q (w 0x1d425afc5a30b85 0x1ad25b0c2b7056a 0x1cb41a686b58d6e 0x2d9619e834c96c7) (w 0x2c6a5b3c3890a85 0x85258dc5a30712 0x2da6171846106e6 0x4c6099800b0261)) (q (w 0x4ce37c8ac50749 0x117a37cc71b0df9 0x133c28b46fd8972 0x2b161fe83ba8e37) (w 0x2b7a5b5c02508c1 0x19ca5b1c33d16c6 0x149430746738d6e 0x2602588c4b91622))) (q (q (w 0xc643c44b6d88fe 0xc643cc4b6f909a 0xc643c74b7191a2 0xcf44dd4b739116) (w 0x15ec30749bb95be 0x1efc092884c96eb 0x2de6271861e96ef 0x7cc01382890429)) (q (w 0x16e62be85b8804f 0xe0a1ccc35b0731 0xd641be438386b2 0xdfe1ac837e86fb) (w 0x8d21c0c3590701 0xd6c1cb423583ea 0x166e2bd859a872f 0x167a2cec57b0b39)))))) (q (q (q (q (q (w 0x7cc10a459f8af6 0x84e0f98212842b 0x86210bc1f3042d 0x15f44e5421983e6) (w 0x2db63158b6c9397 0x162a2c6c5770b19 0x7c4116458b8aee 0x8c60f88230845b)) (q (w 0xdb2117c1f1045d 0xd541b5436d86aa 0xe461ab839086d7 0x16ca1c9c3570725) (w 0x15e42da45b38af2 0x16c62bc85b08b6b 0x812101c1ef0405 0x15345b3420583de))) (q (q (w 0x2c2e08d8b0a96f7 0x252254cc1251531 0xd644e7493f927e 0x273e2a58b269293) (w 0x245a588c6271621 0x13841fb4917879a 0x2c7e15c8b1e87ef 0x2c6258dc5511635)) (q (w 0x15445ab4b198af2 0xd062a98340964f 0x231dc63b0001 0x18e400046338c66) (w 0x97e347825e8003 0xef231cc6c90779 0x1b3c1de468f8d9a 0xef636883bc8d93)))) (q (q (q (w 0xfee39286d307f5 0x19c2333c6f30ccd 0x1adc33746718de6 0x194e35b86528cdf) (w 0x18ca33bc71d0ced 0x1c7431c46338e3a 0x193e38c864e8c73 0x19e232bc7190cad)) (q (w 0x1c6433e46798e32 0x1ade38c86ba8cfb 0x97a000c70b0001 0x1c2c347425f8e16) (w 0x194637386508d1f 0x18ea335c6e70cd5 0x1b9c364463b8dce 0x1b2643680148d77))) (q (q (w 0x521e3c3c70029 0x21ac00a435986b2 0xd4e1a980148d9b 0x521adc35b0029) (w 0xf3400a43c18782 0x1b3e4018014879b 0x52368c8630029 0x215c00a46d390a6)) (q (w 0x1bce43a80148dcf 0x52385c8790029 0x216c00a471990e2 0x1c9641c80148e3b) (w 0x52401c8670029 0x217c00a47678ece 0x207e40f80149073 0x523a0c7410029))))) (q (q (q (q (w 0x4c1e840158f1a 0x1e363e883d08027 0xf42004c00907a1 0x1fbc3c6400f801e) (w 0x1b263f786c887a3 0xd4a366c7ed0d99 0x1f1436743538f9e 0x1b463f286d08d9f)) (q (w 0x1b9a369c7d50da5 0x1fdc37946e78fb2 0x1c2e3fd870a8de7 0x1c7238cc7f30e31) (w 0x1f34392471d8fba 0x1e363f488028e4b 0x20e23b3c75d0ecd 0x1f2440f47c58fc2))) (q (q (w 0x1cde39b87408fa3 0x245a00ac7830029 0x157458f47418786 0x19062b386408fdb) (w 0x1fbe18883130f41 0x10fc2b083730775 0x29dc01182149007 0xcdc491481f85c6)) (q (w 0x214e35382ee9073 0x83417148578e5a 0x166c147861290b7 0x95c140821890bf) (w 0x219e1a1892290c7 0x21ae21f856f0771 0x21b641083891055 0x21c641885a31055)))) (q (q (q (w 0x21d619e8337109d 0x1e1a43cc20b05c5 0x183a48bc3130632 0x131c30b485f90be) (w 0x2d5e4f7823c963f 0xb7a521c1d11485 0x107c1d44b7d8056 0x241e483845296ff)) (q (w 0x22b25c0c28b0b35 0xfac5c04b838bc6 0x2e06308861305be 0x15025c2c11514b1) (w 0x2e262d18b878446 0xef25c5c4d30c3d 0x51a5c6c4170836 0xba41204b8f81ae))) (q (q (w 0x186427d42e9828a 0xadc1a846198b92 0x15dc2bc85c29723 0x7c40f7823c9727) (w 0x1a2c33482e8972b 0x1bd438b861885d3 0x4ac000865a8c33 0x1c142c6412b8076)) (q (w 0x15431f465b8d76 0x255c27b4b9780b6 0x160c2d483bc9733 0xbba5cdc5cb0b92) (w 0x88431f8b9d822a 0x2e5c12182410402 0x134c27b4b97973a 0x1aa25d0c495173f)))))))) (q (q (q (q (q (q (q (w 0x2e6a12fc31b04be 0xc6e5cb8b8b171a 0x2e7a000c0010cb1 0xfa404c46598932) (w 0x33c06b812a87d3 0x19a40a381450482 0x33c0a0412b8d16 0x18d434646a9822a)) (q (w 0xd3c198833505d2 0x2e5435a8351062a 0x18d633486a90d16 0x1882354c2230a85) (w 0xd4a5cdc34309ba 0xed25cfc0f9021a 0x1a2c5cb4ba3872a 0x42c22f4b978d4e))) (q (q (w 0x25b25d3c4c7174b 0x43422f4ba98986 0x2eb6067863a9757 0x172a5d7c5a30a7d) (w 0x107c1d482430a42 0x884178452180ce 0x24007870a9763 0x106c27e4bb391be)) (q (w 0x2e1608e8b84976b 0xbba5dbc0670289 0x19cc0cf4bb98232 0x2ef6492861e9777) (w 0x18725dfc0cd08bd 0x28625e0c295052e 0xa860fa857d0542 0x2f0e0f881ef047d)))) (q (q (q (w 0x150a000c00101d9 0x37c0a3403d807a 0xfe429f4bc580b6 0x30431f4bc787ea) (w 0x8e41008147028a 0xf601d803c8473 0x12a25e4c4130d95 0x296437280d3019e)) (q (w 0x186a5e5c6cb0d1e 0x19c1d34bcd8af2 0x13ec1f9861a979f 0x3040004bd189b6) (w 0x2f56017835897a7 0x2a425ebc5950429 0x6c11f4a9180aa 0x4c00786d097b3))) (q (q (w 0x16c1214bdb8012 0xec5e94bdd8402 0x2e541208145028e 0x51c48882428077) (w 0x2f560f98bd497a7 0xbc201dcbdd0075 0xf942664bdd8232 0x10c405c4bdf88c2)) (q (w 0x1c342d84be1814a 0x2f8e20883b88b63 0x1a425f2c8ef0289 0x1c725f3c2a9055e) (w 0x22a40098009001e 0x2ef65de86aa97d3 0x2fae1a789ef0481 0x24c407c8a7716d1))))) (q (q (q (q (w 0x2fb635a834a96d3 0xd2a505ca0b09f9 0x1abc1a54bef977a 0x24944b94bf18cc6) (w 0x2a4e549814697e7 0xd3a5fac9250c41 0x188c5c34bf796a6 0x2fee567824097f3)) (q (w 0x2ff633286c30751 0xbba5ffc223047d 0x19a45484c01920a 0x2ce64e18b389807) (w 0x117c23083e506fd 0x301e00280f9180b 0xd3a5cccb990c3d 0xa9c5684c099526))) (q (q (w 0xce41774c0b8b42 0x187e26e861e981b 0xbb4607c6a70e05 0x136c26986ba9823) (w 0x2a4411c823e9827 0x8e6334868b172e 0x2e5e26d84d30d95 0xda41b08b851422)) (q (w 0xea21b4c3390c6e 0xce42ad84191446 0x9fc4f543a986d2 0x80437b85230b16) (w 0xef43828b850472 0x134c1d48c13172e 0xce431b855b09b6 0x80619c8a1106d2)))) (q (q (q (w 0x1a0211cc9250c39 0x27bc1a34369931a 0x2eca291c2410753 0x1ba22c5c8df0026) (w 0x25a427b46f797ea 0x189419389b08e0b 0x88c5fd854292d3 0x24440a2498d8a9e)) (q (w 0x1c4c29049118482 0x1abc3588685140e 0x1ad4174834e8a43 0xba615b84fb0dea) (w 0x13da511c2d90c25 0x4441714bb3894a 0x305647784fa97eb 0x56085810d0029))) (q (q (w 0x210a60bc5e31191 0x30043554c198bd2 0x30762f188be9837 0x13e260fc0f906b5) (w 0x178c3684c2194ca 0x26b41c183b69847 0x5607c8014984b 0x197a613c5e30de5)) (q (w 0x178c46d4c2997e6 0x2a163318a849857 0x1bc616c4430771 0xee401283b2985f) (w 0x30ce1c183b29863 0xce45f986ab069d 0x30de11182ea986b 0x118261cc90505e5)))))) (q (q (q (q (q (w 0x88c5f54c3b81f2 0x27f634289fc987b 0x27a25becb7d05c1 0x31063818c3f8d4e) (w 0x224a621c2231712 0x44c1794c458bca 0x312619b82ea988f 0x124c24f89a30f11)) (q (w 0x313660782f29897 0x186a627ca6d113d 0x13e24abc4f712ae 0x2e0c45144f98822) (w 0xb0405180b89707 0x42c19182e098a3 0x31562f188a298a7 0x1f6c10082231149))) (q (q (w 0x19c2dd88a710b2 0x315441f81d11146 0xea100c8af10fa 0x17a4334868b0256) (w 0xd3c19c833d0c32 0x22ac20f82b70a42 0x19c2ad88af0402 0x21643ed82d110fa)) (q (w 0x2ca01dc1d11146 0x17a4447412b813e 0x148637c86ae8403 0xb6422f46198a82) (w 0x315e23c86010c26 0x8541d9845b05c9 0x2b442ca860d080e 0x18944988c570bc2)))) (q (q (q (w 0xee262cc42908f2 0x1c0c0288543070a 0x3164153863517d6 0x2294214854f0446) (w 0x22bc5f487930672 0x315c26184b1098e 0x229c42c823708f2 0x228c10086251146)) (q (w 0x2e0c41f803b03a2 0x1a14389831a8c6b 0x1abc3588905124a 0x22bc19c834f0d56) (w 0x18d44558559056e 0x228c45388590fb6 0xd3a18dc83f03a2 0x22bc19c8b890a42))) (q (q (w 0x15ac45588a5056e 0xec41f831b0a92 0x4643d9403b83a2 0x2df45eb82de8637) (w 0xcdc17745218c22 0xf9c1bf46358232 0x2f1e5e384fa9707 0x6821c8c03f0721)) (q (w 0xbb25ebc119066e 0xbc262bc3350452 0x1a3431d8b850456 0xfbc29f4c598d22) (w 0x9621f9cbc707e6 0x16ca5e3c21b054e 0xe7c42845b38e12 0x85262dc35706aa))))) (q (q (q (q (w 0x11e44c04c5d86e6 0x317e21084fa9303 0xb82545c1cb1515 0x109c28d4c6181fa) (w 0x10141cc4c6389ce 0x271e2c089c698cb 0x319e03f810102b5 0x31a6096812f0d9d)) (q (w 0x183a4dec5031379 0x12e42324c6b8c52 0x31be395862098db 0x2c9a638c02f0429) (w 0xe245064b278712 0x25564aa846a98e7 0xe244b24c7589ee 0x31e603b815a98ef))) (q (q (w 0x56263dc8fd11d5 0x1ac0ed8c7d825e 0x32062d1862098ff 0x1b3a641c33d09ba) (w 0x14845c04c8581e2 0xbc29482148a43 0x554021815a990f 0x31761ba8c5c8087)) (q (w 0xdae31786b906d5 0x32261718a770429 0x31ba645c58f1029 0x23ac637c5a31462) (w 0x6fc26c84fa991b 0x324647e846a991f 0x3ee07d807702a1 0x11aa649cb150a81)))) (q (q (q (w 0xfdc1fd4c958242 0xfde47e85a9070e 0x17021fdc95b0a7d 0x29dc643495b8e46) (w 0x32661b9845c992f 0x18c5934c9b88e6 0x327e47e846c993b 0x1782650c6bf074d)) (q (w 0x2c5430e4ca3887e 0x125c2688c74994b 0x32a621f851a994f 0x1cfa655c12108d9) (w 0x11141d08cad80c6 0x32be1aa83570822 0x2182656ccad0289 0xce443b4cb18bd6))) (q (q (w 0x32d62f388729967 0x179442a4cb78c4e 0x215265dc8731973 0xb422f4cbd8bda) (w 0x241c0a04cbf88ba 0x27b603e89ec920f 0x502660c5ed1039 0x7440a04cc381b2)) (q (w 0x5140338800998b 0x178c4304cc785f2 0x11c2665c37b1993 0x114a666c4e3123e) (w 0xd4a667c0db093e 0x135c3214cd1818e 0x2194354880099a7 0xe7c20f886f0ada))))))) (q (q (q (q (q (q (w 0x1b0c1aa83570a92 0x179c40e4cd58dfe 0x334266cc2fb19af 0x123423e845f197e) (w 0x3376660885499b7 0x291266fccd31439 0x338e24f8ce18396 0x49456f84e316b5)) (q (w 0x145a672c35716b7 0xd5c6554ce783ba 0x339e2418ce699d3 0x21743138ce90eca) (w 0x339a675c357143a 0x135c5454ce78c4e 0x70c06d89129517 0x2a2c42e8ce70eca))) (q (q (w 0x1b8c47e86690dd2 0x123c0b4878b19d6 0x120c28b4ceb891a 0x6e442e87650c4e) (w 0x19cc0cf81b1037e 0x49427184710dc6 0x17944398ceb0f5a 0x1234247815d06ae)) (q (w 0x214c3714ceb8672 0x33be0908cab19db 0x33ac42a8cdb0eca 0x216443b83570672) (w 0x40c6684cdb906e 0x33c6080835299a3 0x49426c81b718e9 0x33ce23b8942836f)))) (q (q (q (w 0x33d6084837508c9 0x24a267bc43f10a1 0x135c48f492986ae 0x1b8a48fc357143a) (w 0x13640928bbb9776 0x7740b74cf99252 0xd5c6664cfb83c6 0x2eec2384ccd824a)) (q (w 0x11b267ec3571777 0x241a94cff86ae 0x340e2168d018026 0x6ba682c86907be) (w 0x84a683c51b0806 0x2240ab4d098516 0x34360b2878a9a17 0x340a687c3570d51))) (q (q (w 0x31c6784d038872 0x3446295846299e3 0x1182689c37b08c5 0x31742304d1586e6) (w 0x346626386149a2f 0xd4a619cc311865 0x33da68dc0c70212 0x329429f4caf995e)) (q (w 0x163c2974cf78b46 0x343668687ac9a3b 0x21dc19c891f10b1 0x11d425c8cbe923f) (w 0x247c42e4d1f86a6 0x17a44304d1f9a3e 0x13ec2de86209a43 0x1ad4374872b069e))))) (q (q (q (q (w 0x135c37188fd1462 0x2ef41a445bd943a 0x247c41b4d238672 0x5c41938cc0923f) (w 0x33b46744d258606 0x13043094d278242 0x241a694cd250c4e 0x1d9409081c301b6)) (q (w 0x241e1aa848310b2 0x2df417c87ed1001 0x21bc39f85ed103a 0x146c4288d05085e) (w 0x241c273835518c6 0x2a2442c47ed8926 0x6c40ee876501b6 0x12f42bf80090fda))) (q (q (w 0x1e2c0b786130c22 0x21743138d251a52 0xd5c68f8855123e 0xd4c66d883710d2) (w 0x2df631389c88fdb 0x21da682c42f0a35 0x1e2c0e58d1f948a 0x124c25e84c910ba)) (q (w 0x17a442a4d2586ae 0xf9c2cb846310c2 0x276a692cd250c2a 0xbec17049db83b6) (w 0x347e1ab8d1e9a53 0x6fc686c1cb1a19 0x34b62498d1f1a57 0x1eb439f84e71a09)))) (q (q (q (w 0x34160d881b5038e 0x3302697c0db1511 0x341469787651a52 0x130425c878b10aa) (w 0xd5c696885d0c4e 0x34342de4cc1818e 0x21744378877199a 0x330430986270c4a)) (q (w 0x33722deccb306ae 0x4843b2847d1a52 0x21da429c6e310a6 0xd5c42e8853143a) (w 0x349400985bd1966 0x1e2a429c869018e 0x215424984c1120e 0x214c31384750c26))) (q (q (w 0x216469280130b7a 0x29122dec0c710d2 0x127c68f485386ae 0x11f442e88551a56) (w 0x241e0b2878b0906 0x214a660c49f10a5 0x330442a845f0926 0x6c40ee885d10ee)) (q (w 0x324063890702aa 0x214a064c1650f16 0x117c42e84931a56 0x32f4063847d0dfa) (w 0x32443b82fb103a 0x1a9451889288193 0x324429c7ad1072 0x1b5466740c990b2)))))) (q (q (q (q (q (w 0x2bf43c549078d5a 0x17b440e83271983 0x32cc1a54ccd86ae 0x1b8c0e183070d6a) (w 0x333e1ab878b1956 0x6e423a8cf910b9 0x6243d6845f066e 0x333442a8ccf02ca)) (q (w 0x3336063815d10b2 0x1d92667c4750df9 0x1fb42de80c9199a 0x1182064ccdb106e) (w 0x9622dec45f07ca 0x331c03388011496 0x1fb60a2805119aa 0x11e4525cbdf08bd))) (q (q (w 0x1b7c10d87ed10a2 0x1b8c09086690d6a 0x2e7c42c83571956 0x71443985e7103a) (w 0x484370878b10ba 0x21cc18c885906ae 0x11f452547ed8f16 0x1fb63f6876519a2)) (q (w 0x11f4525cccb08c1 0xd4c68d80c910e6 0xd4c68d8a4a973f 0x336c06487ed10e6) (w 0x343c4004a4b906e 0x96c14e832297bf 0x331c10588f304ae 0x200466b88690f9e)))) (q (q (q (w 0x7440a2805100ce 0x1b8c36f866919aa 0x216442881211956 0x2e7c3b28a4b08f2) (w 0x2174439835706a6 0x20dc66d80c90fda 0x6ec19b8cfc9497 0x21643b2812109b2)) (q (w 0x331e42e847d173f 0x179c40e8d29173d 0x1eb4663845f0312 0x1fb468d8a4b02ca) (w 0x21cc66d815d106e 0x343a3f6c85d0192 0x306c1a54a4b8aaa 0x21cc3f68cb8973f))) (q (q (w 0x15b45ef47ed8192 0x6fc27b4bdf8a92 0x332e15a834e998f 0x23a2666c8691a05) (w 0x190c2344cd18d56 0x2b9c400464390b2 0x15442a981e310a2 0x29dc4328303065a)) (q (w 0x18ac678886f1a52 0x33642f38601103a 0x33562a4848310e6 0xcdc09289f51245) (w 0x78c0c4851699af 0x34a453b8303065a 0x2c5429f4cdd8906 0x33de1ab8cf699f3))))) (q (q (q (q (w 0x18ac4378cfd90ca 0x179c40e8cf119ba 0x336466a88770672 0x20dc06488730fda) (w 0x31c0d2813499ab 0x20040448ae702b2 0x21942a8855310a2 0x33f42a486010a12)) (q (w 0xce43f68cd90906 0x20dc064887319aa 0x18045ef8864834b 0x1be40d2886f0c56) (w 0x336424189730e4e 0x20dc06488730fda 0x69643b8cd5099e 0xd5c2d18cf91625))) (q (q (w 0x133c1ab864297bf 0x335623a8cb88c87 0x200468780670265 0x3354300856d10ca) (w 0xd541ab8b6d10a2 0x88c43241338c56 0xbe4400831913d6 0x6143c585e7103a)) (q (w 0x18ac28d85130362 0x190c0998cd5030b 0x33544394133999a 0x336619c8cfc8c87) (w 0x4842d183fb19fd 0x33761ab885910ca 0x32e2678c3390c39 0x5941a982111552)))) (q (q (q (w 0xc640dc878b0f5a 0xce435a8349069e 0x4cc66c886e86a7 0x336c3f681a50eca) (w 0x4ce41b80c910e6 0x216266cc12108e1 0x1c9c5008cf999d2 0x340e2678cff92e6)) (q (w 0x6125dcc3431771 0xce448a4185999a 0x18ac43788651a0b 0xadc1a94d0d8c02) (w 0xbe40c2880110de 0x215443084751a1a 0x179c40e85e50bc6 0x15243718a310e56))) (q (q (w 0x12dc23241859a06 0x4cc0c28cf886a7 0x1d9466d80c910e6 0x32641b87ed034a) (w 0x1c04099ca311955 0x3260648876830b 0x11143d681df0a35 0xad4353873f17ba)) (q (w 0x88c4c685730e06 0x8dc2a483571a1e 0x154443741a590c2 0x336e2a98cf68fdb) (w 0x67c67cc6710d49 0x340e08c8635066e 0x14c2686c33919ed 0x337a513ca2706fa))))))))) (q (q (q (q (q (q (q (q (w 0x23fc6554cdf86ae 0x1d942ae8067074a 0xd5c17c82fb1002 0x76428b4d0f86aa) (w 0x347e3538c0c9a37 0x349650e81210dc6 0x21dc43785511a19 0x2df45fa4d0d8c56)) (q (w 0x21cc2f48861041a 0x207440082f919aa 0x1b7c37f85ed1496 0x21543b2885119d2) (w 0x2c23a848308fe 0x1bf25fac85d0006 0x12e4300861305b2 0x5c2588cb1119ab))) (q (q (w 0x21dc181832719d6 0x21a44378d0f16ba 0xb5c2974b5d9a1a 0x33ae2c786010c22) (w 0x2c4442a8b5d0abe 0x33043b24b119a1a 0xd5c30082fb16fa 0x33065888d2096bb)) (q (w 0x5ba687c4b90c1d 0x147463684e70302 0x17341bf800f0a26 0x2c3a08d0f0b26) (w 0x21da0c0c4b90006 0x1bf4082876519ba 0x215466a818110de 0x2c44430854d1982)))) (q (q (q (w 0xe6c5fa800b10d2 0x339a0c0c85d1a1a 0x5c40b6810f091e 0x2c3098303030e) (w 0x21940c08d0d0006 0x2174667885d0972 0xffc21c800e82db 0x61e28b851d091e)) (q (w 0x60440e816d1979 0x4bc0d7416d90ca 0x5120c0c00b19f6 0x77c6564b1180c6) (w 0x1fb41cf4cad8362 0x146c208842d0fdb 0x1b7c33486c3195a 0xd541ab8cab0dc6))) (q (q (w 0x6043b2812109ce 0x5c427380a9060a 0x12dc25d800f02de 0x21a424685e510aa) (w 0x21746868bf50016 0x61c20887ec82df 0x19a43618cad0a3a 0x48465586e30dbe)) (q (w 0x6061aa886906ae 0x21bc43b855117bd 0x77428b8187099e 0x214c43481810eca) (w 0x34340b6887302de 0x21644328bf510ba 0x5be429885882db 0x152c03a864110c1))))) (q (q (q (q (w 0x207466d8cf71002 0x21cc43785e70672 0x21a4313862b10ee 0x61e19c8cda8303) (w 0x12365ae8cd510a9 0x7741dc89490775 0x349c3b247ed80e6 0x21a421f87ed10a7)) (q (w 0x214a3f6c8370192 0x21bc0c3880105fa 0x5bc30083390fda 0x2fd40b688510302) (w 0x32442c886510ba 0x61c4004181906e 0x15ac2b8886f0fdb 0x21940b688510302))) (q (q (w 0x3322064c8370192 0x21da0b6c8730aca 0x88c50840c98192 0x88c4ff41818672) (w 0x2d7666f887690a7 0x1b82064c91f0191 0x15a44fb491f8446 0x2fd60e78a5497bf)) (q (w 0x13d2656c0ff134d 0x6e46814cc18822 0x337e5a286169993 0x264a673c1c30695) (w 0x6e41a5448f891e 0x333267dc3371327 0x18a44a84ccd801e 0x34861b984649a07)))) (q (q (q (w 0x24a43b281dd0f59 0x3402494c3571956 0x21a46664d01801e 0x349e1ef8ccd885a) (w 0x21643d6812508e1 0x34ae267835709ce 0x146a680c8691a01 0x349e6938d011a56)) (q (w 0x1452695c1c30281 0x27d44334d2d89ce 0xf7422e4867824a 0xecc039839887bb) (w 0x5ba0b6c16d0776 0x32ea0b7c51503ba 0x5bc4fac4b7097a 0x13be0ee84ee82df))) (q (q (w 0x34c61e183bf0a3a 0x2144430837102d9 0x33f44328d0d0a96 0xce4315886f077e) (w 0x21dc0b789f51a62 0x27d40b78d310c4e 0x5be67f887682db 0x5ba67ec2b71869)) (q (w 0x5be0b68765099e 0x12fc0f280950329 0xc6415d878b0e7e 0x32467d834f060e) (w 0x18ac437862710e6 0x6e441b88770672 0x1aac482863499f7 0x145231ac83719f6)))))) (q (q (q (q (q (w 0x219267dc4bf03b2 0xd2c3558925122a 0x33ec3c583190386 0x21bc19c86350f5a) (w 0x189c315887710e6 0x20dc0b7816d0eca 0x5b44fa851282db 0x21920b6c83702de)) (q (w 0xd5c2a48877175e 0x484606416f9386 0x27d617e87650c6b 0x168c2a382231002) (w 0xd5c43b885910ca 0x270c0b786010a8f 0x1d920b7c837120a 0x28c440082fd19d2))) (q (q (w 0x151c29f86a50aa6 0x216441b860106ae 0x27d43f6454790ca 0x18042a387030d4e) (w 0x21942d18859106e 0x207417c87ec8a8f 0x151e2a3887693eb 0x1fb42a385671961)) (q (w 0x20dc4fa883710ee 0x108c2e447ed90ee 0x79c39f89f58576 0x49427387ac9963) (w 0x133c24584711a02 0x1d94658851b0a3a 0x20044a3885119ba 0x28c43f68859030e)))) (q (q (q (w 0x21dc2d1853f0e02 0x1c3c0b6883706ae 0x21942a3854902de 0x21dc43387ac82df) (w 0x133c1ab84e5030f 0x340427381868a8f 0x216426783570a8e 0x6940338850830f)) (q (w 0x1e2a0d2c56b0abe 0x27ac3d6831903b2 0x2164246887319ca 0x1d9411181a510ee) (w 0x6c417c82fb1002 0x32f425c8cb4834b 0x144c28d81a5103a 0x5bc4378865030e))) (q (q (w 0x349a0c3c83702da 0x24a428d851d09ca 0x216443b82f50f5a 0x88c38086ff1462) (w 0x15b442888011496 0x21940c3860116da 0x5b441b816f10de 0x61e147859c82df)) (q (w 0xbe4106852f05be 0x15242a5880110c2 0x6964378cf719b6 0xbd624884ab1971) (w 0x207419c81a510c9 0x189c3158cb710ee 0x5b641b816d02de 0x1afc4e18a4b10c9))))) (q (q (q (q (w 0x1cfc2ae80650746 0x109c217886f10a2 0xd541ab8d01199a 0x32417a416f8822) (w 0x5be0b6883702de 0x168c52589950b89 0x214439f855d0572 0x3334213842f10de)) (q (w 0x183c248857f1a02 0x189c20880c9106e 0x292c0328bfa85eb 0x214439f855d0572) (w 0x3334213842f10de 0x88c17a84ad1a02 0x5bc439887710ca 0x34020b7c16d106e))) (q (q (w 0xffc42c82f58a8e 0x5be0b6883702de 0x14fc3808a4d18b5 0xd5c1cd83a38aa2) (w 0x123643288770b46 0x179c24884ad10e5 0x25d4213881d1a02 0x1044064848d10a2)) (q (w 0x5be0b7880102da 0x124425684ab1975 0x3240b7886f199a 0x69440e40c982da) (w 0x189c3158cb71966 0x219443b88370192 0x3241ff82f48193 0x3260b6883710b2)))) (q (q (q (w 0x10cc42884110919 0x5b4064843910de 0x18420b6c6430193 0x175c2f0829f1432) (w 0x1f3c657858f0abe 0x2eba0b7c62710d2 0xd5c43b88650aa2 0x17a4430816f10de)) (q (w 0x1bfc2f6881d02da 0x214465586df0d86 0x11fc42c88550eca 0xd5c06484750906) (w 0xadc2e440c9906e 0x5be19781aa82db 0xe8a0d2c9c30a85 0xbd642883570b46))) (q (q (w 0xeda1d1c9590c41 0x22440f448d848e 0x17162fb82e08a8f 0x190e21e80950179) (w 0x2cfa39fc327132d 0xdcc1d94765864e 0x1eb62db85d88f17 0x13da3f6c1cb0695)) (q (w 0x2d7441b485189b2 0x32642c80c910ba 0x20de2988d090a59 0x3452430c43f0775) (w 0x414171486781e6 0x21ce153834890df 0x24a610680f105c5 0x55a525c08902b1))))))) (q (q (q (q (q (q (w 0x116429845478a8e 0x293603d83b488b3 0xecc61883e70705 0x2fee070891296bb) (w 0x3c00480130dcd 0x4043734c5b9132 0x2540c84caf81e2 0x83416f4cb1897e)) (q (w 0x101c02383989967 0xe0a65ac3b30776 0xef222dc02d08b6 0x84a65bc3db0912) (w 0x14b41438cb9805e 0x18944a84cbb8a5e 0x150c14c822c997b 0x4c3b3422d8a7e))) (q (q (w 0x33363bb8009001e 0x5c2065c0f90195 0x10cc0074171860a 0x4841774305884e) (w 0x9c266ec90519b7 0x8412843018602 0x5c40d44ce58056 0x11f4079846099d3)) (q (w 0x22423d815a99ef 0x25b625b896c99f7 0x19e40938bb10405 0x2ec6348868d0c76) (w 0x1fe267fc4d708d5 0x1a044828d0193d2 0x1fc415b8b951a13 0x34360f885490ad6)))) (q (q (q (w 0xe143f88c2d0e69 0x150c5c482b500a2 0x1a1c37f8b95047e 0x1f9c4f4854f0d46) (w 0x7bc0f88d0d0ff2 0x30b617c87c30f96 0x30b423c85e90fad 0x1f9c1c489fe985b)) (q (w 0x1d6a693c1f10ff2 0xe2424186a50266 0x1fe43f387df13d2 0x11aa099c1f11a4e) (w 0x349e09286a51462 0x179c3e34d319246 0x34d635583489a67 0x34de353872d1229))) (q (q (w 0x34e6355892515bd 0x34ee518872b15bd 0x23ea5f8cbf10281 0x302247dc0670712) (w 0x2d9a604c061056a 0x11f45a14b6783e2 0x21e608688789a7b 0xeea69fc4cf08d5)) (q (w 0x135c30d4d418886 0x351603081469a87 0x1fc26a3c69f13d1 0x168c6a4c7d30ad6) (w 0x15240f8854116ce 0x1fe43f38c411a97 0x1f6c0f886270c02 0xb5c59f4c418f96))))) (q (q (q (q (w 0x31026a6c58f0a5e 0x1f4a620c48305f6 0x18043ed847f0266 0x1f4c2aa87e68267) (w 0x152409982f90f86 0x1fc26a7c7cb0c4e 0x2cfc3f38d518aa6 0x1f0c6a78c2d0fc6)) (q (w 0x189c2a4813305f2 0x163c6a84d4f8f96 0x30b43f1852f0fce 0x353c16b82f90f86) (w 0x1f2c31385490266 0x1fc468e87e2985b 0x30b43e9855d0ab6 0xbe43e18d4f05ae))) (q (q (w 0x189c3e585490266 0x30b6684823e8ab7 0x1f0c2ad81ef03e2 0x1f2c313813305f2) (w 0x6c469787809a13 0xe144a48b7d0fb6 0x33541dc83bb0fae 0x1f4c39a847f0882)) (q (w 0x3424028806700c2 0x1fac09982f90f86 0x189c620875b0f96 0x1e063e58d0d0e6b) (w 0x1e043e980671859 0x1d6c0f781f10ab6 0x6122adc7cb1882 0x1f6c0c2cb7b0712)))) (q (q (q (w 0x159c3e987e30fce 0x1cd42ad87c30ae2 0x1f2c0f88c410eb6 0x1cd623c8d148ab7) (w 0x1f6a3c0c1f11a01 0x1fe419c8a1109ae 0x156c3ef87cb03e2 0x24542d18c928ab7)) (q (w 0x188e31185408fd7 0x2e5403382b71a91 0x30b61f3837c972b 0x1fe23c0c7810f95) (w 0x1f9a620c7e71a96 0x4cc31587f10b46 0x31043fc83390c3a 0x1a8c35386ff0e5a))) (q (q (w 0x4ce3ed87cb0f02 0x1f8c4fb82db1a29 0x1e062aa854f0fa6 0xe14028897b0fa5) (w 0x1e042a18bc316ce 0x11d43f389150fe2 0x1fd419c85e50fae 0x1a1c17c87c30ab6)) (q (w 0x1a9c39686a30dfe 0xbec3ad812105e2 0x7c43e581330fb6 0x2e545e1455b8ff2) (w 0x1a8c343855b0a92 0x1f0c3ad812105e2 0x7c409982f905f6 0x28e2099c7db0f96)))))) (q (q (q (q (q (w 0x1f6c26b87cb03e2 0x4ce3fc81330fbe 0x1fe42adc4d71471 0x1e060998d328eb7) (w 0x14b23e1c1bb10a1 0x120c30047d387c2 0x1f9e23f86008fc7 0x2b923f8c481131d)) (q (w 0x126c5da48518902 0x4cc2f687c692f7 0x3344ae82d4931f 0x117c3e587f9060e) (w 0x189c23a84b90c26 0x4cc3e381ef03e2 0x1e043fa898f0fae 0x135c1c48a488267))) (q (q (w 0x7c43ad87ca83df 0x33fa099c1330fbe 0x1d6e09081f199a6 0x14723c0c4770df9) (w 0xcf41a547c787fe 0x1f5e1ea84a88f97 0x1f7e21f84730a39 0xeda099c1330fb5)) (q (w 0x10042dc47db870a 0xdf23fac5d90bc2 0x10e42f047f9805e 0x12f466f495d8b26) (w 0x292658a8b12931f 0x32ba22dc3e508b5 0x11ec4334ae5820a 0x200e239880290cf)))) (q (q (q (w 0x32c21eec3df07b9 0x15dc65b4b6783ca 0x24a617b8928972b 0x1d025dac2fb10dd) (w 0x11cc37e47418962 0x2e262a98b889787 0x2da25d7c54b175d 0x6e45eb4b698022)) (q (w 0x196e2bb865a97af 0x2fe2604c1cd1811 0x13841fb4c418a9e 0x13ac1e484ec87ef) (w 0x13b62a78b8689d7 0xfda5c3c4d71919 0x74417443f7882a 0xedc0168c2485d3))) (q (q (w 0x125424d83bc9927 0x4cc06b8bac995f 0x1cfe260873e975b 0x284e58b8a130ed1) (w 0xdaa1b4c3690479 0xb1c2f0436b8266 0x88c1784b178b2a 0x32de25a89a29963)) (q (w 0x4145a18c9710dd 0x32aa64bc47d05f6 0x19c1c481431236 0xf943fc491b8242) (w 0x163c65e852d0a5e 0xe2408b846c99a7 0x247648e814099ab 0x14a6017852906fd))))) (q (q (q (q (w 0x50a66fc3890a7d 0x230c5ed4d018242 0x10fc239851297b7 0x343608b846a9a13) (w 0x11a408b838d1429 0x11b250ac13308d6 0x303c1784d2f8712 0x43460f4d3396f6)) (q (w 0x352609182f0983f 0x3a26a5c2990b69 0x3a6099862f0caa 0x31e213ac2750409) (w 0x13644574c798202 0x135c3e04d4f89ba 0x1f126a7cd4f0f66 0x22226a8c12f025a))) (q (q (w 0x1cda6a9c4250842 0x1d3c00780090026 0x1f1e3e385169aab 0x484091812701d1) (w 0x25664ac8b129aaf 0xce46accc1b0691 0xa8c14683009ab7 0x6ac4c581910326)) (q (w 0x3e442d8c068323 0x5860b08620851b 0xa8e1a1812505e5 0x186a180c3751499) (w 0x1af41c9498b89be 0x217c2cc860e8727 0x29360dc81448d7b 0xf5427b4c078236)))) (q (q (q (w 0x4cc0af4d5d89f6 0xd06099834082bf 0x18ba58cc1331631 0x4cc319462f8266) (w 0x18fe099863e8c67 0x18ea52cc13314b1 0x4cc348463b8266 0x1a4e09986928d23)) (q (w 0x267a346c1330d19 0x4cc5f3499f8266 0x97e099825e97cf 0x25e5c1331795) (w 0x4cc5c240018266 0x31660998c58970b 0x264a099c1331761 0x11f43b64993867a))) (q (q (w 0x357e2b388be9763 0x358644e86251135 0x358e3bc847d1135 0x1b9230fc33d0c3d) (w 0x1f5e3eb8d658d1e 0x20226b3cbb1111d 0x96a6b4c8a303fe 0x1d4a6b5c5710112)) (q (w 0x1cb26b6c88b0842 0xcf430f8bed97da 0x152c311461f837e 0x18bc3264d6f8b46) (w 0x107c2e4464d80d2 0x35ce26b86209ae3 0x1f126bac1211239 0x22dc0098009001e)))))))) (q (q (q (q (q (q (q (w 0x35e631f83bc9aef 0xd2c1a8833117cd 0x2ece0e58bb29af7 0x65e0cb81a30331) (w 0x68e07080d90f21 0x35f60dc811b1239 0x35fe13082690655 0x1b2a6c0c0c101d1)) (q (w 0x23a26c1c4d509a2 0x23a619b82ef12fa 0x331a6c2c35f1af1 0x1a143934d87893a) (w 0x154c111861d047a 0x15ec3084d898b46 0x14b43fc852e9b17 0xb823fcc57b078a))) (q (q (w 0x88c6994d8d820a 0x363e0928a469a67 0x36460ac80c502b5 0x271a6c9c22305d9) (w 0x19a40a149c78b46 0x161e2c3899e9b2b 0x21423f3c5650fcd 0x48450d4d97820a)) (q (w 0xe4e31f83929b33 0x346646d8d190f39 0x9942978cb90a59 0x48c2354cb98af6) (w 0x3c409681549b37 0x1260248b249b3b 0x22dc31584450bad 0x135c0e88c34964b)))) (q (q (q (w 0x230c4b8852e986b 0x25c62bd826f04d6 0xc1c18883131a31 0x12c1cc4d198af6) (w 0x368623382f29b3f 0x22626d1c5e51131 0xce46774da58bda 0x22a444383891092)) (q (w 0x237c241847f0eee 0x30d44544cef919a 0xb2431284489b4f 0x2e1c2f288d711b6) (w 0x15f424288a9110e 0x23342bd83cb078a 0x369c3bb43c5916e 0x22dc1538339078a))) (q (q (w 0xc3c34943c59132 0x17b441744498612 0x33bc1e288489b4f 0x31ec35543c591be) (w 0x1ddc61a88489b53 0x22dc1e2847d1152 0xf1646f82a719de 0x189c677c5e511b5)) (q (w 0x18044548c35116e 0x152c4e34dab854e 0x189c46b88db138f 0x36ac17c8da69b5b) (w 0x356c09088a89b4f 0x2124153882f1a32 0x22dc3158dac9ab7 0x25c430088a9186a))))) (q (q (q (q (w 0x369c44c8d5b05f2 0x233415388490672 0xcb26adc8df078a 0x56c170860b031a) (w 0x2ed40828943048a 0xbf4300826f04ca 0x22dc2d18d72831b 0x236c312862711ae)) (q (w 0xd2435589250bce 0xce40c6882f1a32 0x233415388a91092 0x36940c6c2fd0c02) (w 0xf146ad877711be 0xb8c07e832c848b 0x17a44b84da585be 0x63444c8245105e))) (q (q (w 0x237c1e28d5b0eee 0x221c04283b8831b 0x30d41c283890eee 0x175445b88a913fe) (w 0x233415386010c56 0x22dc26b864a848b 0x22a42eb8411088a 0xbec3bb83c58be6)) (q (w 0x230c2f5882f048a 0xb34165857b0afa 0x2334111826b04ca 0x15f41e2464b9026) (w 0x91417d87770af6 0x2334111864b1972 0x99416682cb1026 0x179c46d424584d6)))) (q (q (q (w 0x6341228848878b 0x32e42f588c2848b 0x124c660464b905e 0x1ba43128b750bae) (w 0x23ac2f288fd11b6 0x2264454888709ae 0x15ec2be847d090a 0x135c63949ff919a)) (q (w 0x23342aa81d11152 0x27fc3bb888700ce 0x10442f885d693ff 0x204c2bd857d13fe) (w 0x9940c682cd048a 0x189467749ff84d6 0x11e422188990bae 0xb2c2bd857d13fe))) (q (q (w 0x9141358265059a 0x15ec2be8b25031a 0x9940c682cd0596 0x88c4f4418d84d6) (w 0x267a4ffc6a7048b 0x1a32592c30d062e 0x49c2364c738b5e 0x63446f4cb9871e)) (q (w 0x33060e8834e831b 0x1b22677c0fd0f39 0x27b66c88c7f13da 0x23e26adc5e91131) (w 0x1dda6d3c1b90236 0x2634417806705f6 0x212446682a70bd6 0xe242af88c31026)))))) (q (q (q (q (q (w 0x99416685bb165a 0x36ae466818d04d6 0x120c0f38c4702b1 0x19c38187770d4e) (w 0xce44c68b7b00a2 0xa9c6d588490446 0x230c165881311be 0x16ec59683890abe)) (q (w 0x6341358265059a 0x214c4244c47919a 0xe2462388b71b57 0x99416685bb165a) (w 0x237c409818d04d6 0x2452132c8a9119a 0x12e46ad42cd924a 0x236c3138b75188f))) (q (q (w 0x35c42e188b70b02 0xa9c66f89c30e1e 0x230c2b888870a92 0x15b446b85a30ace) (w 0x233446f818d04ca 0x6c41a7418d9152 0x16063538da084cb 0x21aa386c6930e19)) (q (w 0x169c4cf4b7588e6 0xb4e16983508b4f 0x23326adc57b0a5d 0x368617e88131b26) (w 0x168c31084d71151 0x6342ec88d7119a 0x22a26d6c57b0afa 0x22643ce80db1226)))) (q (q (q (w 0x36b445b84b90982 0x24943318da10eee 0xd2c35586af120a 0x15ec3078d8b060e) (w 0x236c46f88490672 0x241415b8d349b5b 0xc1c17e8da11026 0x22dc260879c9a6b)) (q (w 0x34d43bb81d10386 0x183c46f83391b5a 0x176446b88db1b16 0x21242bd857d031a) (w 0x27564ea8cda9a6b 0x20ba6d0c33911bd 0x36b669a82f90bce 0x362446181f71ab5))) (q (q (w 0x233411188df139e 0x36846d68813056e 0x6342ec88d71a6a 0x273e424857b0afa) (w 0x135c0908b3b1a85 0x237c45485a31a6b 0x180423a8da29b5b 0x2e1c46f4daf939e)) (q (w 0x22dc4548887119a 0x176446b8483090a 0x18042bd857d031a 0x36b44664db1939e) (w 0x15f40c685d911ae 0x36846d887770af6 0x1e741c48afc8bb3 0x15ec30784c1119a))))) (q (q (q (q (w 0x221c6d08db10eee 0x22a423a889908fe 0x273c30085d9116e 0x273c6d788da939f) (w 0x176642485d9116e 0xc1c68c8d8d105d 0x1cb40e586b50696 0xce465686210f3a)) (q (w 0x23342d1847d1092 0x22a426b862511ae 0x176431388b711be 0x230c47f8364939f) (w 0x1fe420f838911d6 0x1b221b2c899110e 0x56459a80c700e6 0x1eec0ea81ab02aa))) (q (q (w 0x2a2c08981250f3a 0x1cac500896708d6 0xd1419c86210e4e 0x22641b284851092) (w 0x23342d1826f04d6 0xf2c274862511ae 0x237c45484d7079e 0x273c2ec8627116e)) (q (w 0xbf417d864a8357 0x107c4ac41ab8356 0x34d4424426b89ae 0x189446b88cd0b46) (w 0x22dc0d5877711be 0x6ae45485d90c4e 0x299a137c2b71025 0x124c4f943458b06)))) (q (q (q (w 0x21244b9845f0e56 0x176c208847d020a 0x176427881ab0c5a 0x135c2bd857d031a) (w 0x236c6d188df1152 0x6ac1e243658356 0x9ba1b2c365105e 0x9be2f1834912e2)) (q (w 0xc1c18c8cef1a51 0x6ac46d85e7105e 0x1ad42f3882f04de 0x212419c89150e5a) (w 0x237c31588d7119a 0x236c2ec8365116e 0x23f4697426f8356 0x8b431d867e86cb))) (q (q (w 0xf164e18cde845b 0x135c553853d1421 0xf2e09083391a6a 0x20bc409820d1ab5) (w 0x178c2f382231186 0x245439686a705e6 0xf2c45b862b11ae 0x212445483390242)) (q (w 0x236c2ec88df119a 0x6ae13787770356 0x3622137c41f1339 0x48458d43cf856e) (w 0x280447544e98446 0x160e26b8d430e4e 0x13d620f84d709e9 0x259c27a8c47116d))))))) (q (q (q (q (q (q (w 0x168c2498cdf0e02 0x15ec30788df1152 0x159c46188cd0a92 0x15b446b8571110e) (w 0x159c4618c2b0356 0x265466f45d98356 0x118407f84cc8c97 0x20c4f646c988ba)) (q (w 0x1ddc3a787bb0f3a 0x7440e981bf0396 0x9ac45447778362 0x189c45b85f90eee) (w 0x15b446b85d911be 0x204c4668571110e 0x159c4618c2b0356 0x2dea2ecc1ab1026))) (q (q (w 0x237a3bbc2231822 0x22a41c485d91b56 0x1e760d588cd165a 0x19415a898d1091) (w 0x1e7445b84450e9e 0x2cb42ec88a90712 0x6ac2af88c3119a 0x15ec46b857d0bba)) (q (w 0x1894615418d831a 0x235c2af88c3031a 0x1c141a8418d8356 0x15f654983508af7) (w 0x4842eec85712e5 0x2c4a3a7c3390e0b 0x1b045e7479d940a 0x1eee18383488d83)))) (q (q (q (w 0x1c0c46d8b810d6a 0x17ac5c489c7105e 0x17bc46688490672 0x63415b85bb0356) (w 0x1fe646188df0bb2 0x362a3cec3890f39 0x1c0c46d86b50f76 0x88c1c485450682)) (q (w 0x17bc42488a90672 0x159446688870b46 0x21a42ba88df0ff2 0x63415b81ab0a92) (w 0x6360d585f50bb2 0x90a0d5c3391879 0xd222bac35113de 0x33622ecc91512f2))) (q (q (w 0x16b430d45ef89ae 0x34c0a1461b89b6 0x110428a47bb822e 0x204e15b85ca8ff3) (w 0x13dc27d84971719 0x45c08f863e905f 0xc5c15983489093 0x221e5c684fa90d3)) (q (w 0xbc244cc4a51519 0x172a454c121006e 0xccc34848b787aa 0x168c2a248c38676) (w 0x235e0128464919b 0x267a46dc9251625 0xac614a82b10662 0x332a46fc417195d))))) (q (q (q (q (w 0xfc42e448ff83a6 0x5d41a443f187f2 0x18fc1c7846c82eb 0x1b9425349719092) (w 0x18a439f44a78d1e 0x8fc13a82408d1f 0x1b9603986f284eb 0x1cfe2c785610bc1)) (q (w 0x90a4bcc01717b1 0x1cca00dc0170036 0xb524c6c1dd03ce 0x13a4e3c1f9061e) (w 0x13043c7404f813e 0x13942c549cf90fe 0x27614d809c93db 0xa6e45a84c10f35))) (q (q (w 0x22da4f7c1dd0efd 0xfc424484a707b6 0xfc6028824087b7 0xbba244c2230a89) (w 0xe413a44a78246 0x18cc093822108da 0x166410942218cee 0x5ec0bb834a8b33)) (q (w 0x5ee0c6827082ef 0x1902138c18d1291 0x6345154633831a 0xc8e0c683228c83) (w 0xa1233bc18d142d 0x63450c4285831a 0x260c68008916f 0x4a007c18d001d)))) (q (q (q (w 0x6346294013831a 0xc160c683049293 0x8120c6c18d0321 0x1bca0c8c23d04fa) (w 0x44c697427d825a 0x281600487d093e7 0x1c92508c3350d21 0x1bca50bc0090026)) (q (w 0xc140048a198026 0x162a515c433084e 0x1e32546c433084e 0x2a9e0048013001e) (w 0x2816009800f1409 0x55257ec1f305c5 0x164429a4b2d8226 0x170a104c5630412))) (q (q (w 0x4c36745918e26 0x33a40d74bcf8012 0x1d8a054c12f0152 0x28620d7c81b01c2) (w 0x1a4250cc009001e 0x1e125ecc309061e 0x78c4284c118632 0x1dbc070882690a3)) (q (w 0x30f60e687309857 0x146a623c38b08d9 0x39c3b04c538882 0x1dc266cca570eae) (w 0x311a674c82901c2 0x27bc3ca4c47824e 0x76c39849bf937e 0x78439949ef83aa)))))) (q (q (q (q (q (w 0x1e124f7c9ef0efe 0x190430949a99352 0xafc162817a99df 0x350e2b782551a33) (w 0x24c0b3c16702f5 0x356e32081990326 0x1ce440284810ff1 0x362e14f88b69b13)) (q (w 0x29526d0c4250e79 0x2c343b14a5583a6 0x6360b2818c961b 0x1d5c07a81070ecd) (w 0x10fc2b785de9b47 0x352c19a82ec9b57 0x3c5e74d4b8b6a 0x285e0078a16979f))) (q (q (w 0x33406d89b70f45 0x21241f783bc9b5b 0x37c27d8ba11aba 0x4e61ab84d70272) (w 0x9420c6c12d0319 0x8621f7c23300e2 0x36be12882590ac6 0x18fa6c2c3671b09)) (q (w 0x6326d8c0d301be 0x139c502418d8022 0x10b428c4db389ca 0x1c43694db58c52) (w 0x214607e88509b6f 0x251a6dcc1dd02a9 0x29942e44dbb88fe 0x1e8c06d877c94cb)))) (q (q (q (w 0x1e5406d876e9b7b 0x11ac09c84689b7f 0x2c4a09cca3112ce 0x292a6e0ca310e56) (w 0x1bfc66f4a4b890a 0x168c3114dc38dbe 0x371e589882a9b8b 0x31d26e4c6451955)) (q (w 0x372e09284d9037e 0x36d26e6c4450a39 0xe1c6504db589ce 0x158c2974ca187ee) (w 0xc9c59b4dcf8b1e 0x37461f2837c966f 0x96c14e88b71965 0x2242b48cb384ae))) (q (q (w 0xce45f84dd3841a 0xe245444dd58386 0x376609687249baf 0x376e038812f126d) (w 0x15b46eec62b0c01 0x3786038870a9bbf 0x23b41de8cb90c7d 0x1f403886f291db)) (q (w 0x3f419182e69973 0x120c31986009bc7 0x29646c14de58ace 0x11a41af83670246) (w 0x1b5451884531a5e 0xe242a186fb0e02 0x404379803311a2 0x1e8442d849f019a))))) (q (q (q (q (w 0x86c14e88bb1bc6 0x32e412d82571bca 0x231c2b3820d1252 0x17a442687f71116) (w 0xeea1b3c0c90bca 0x13411a47018706 0x95c171829d1926 0x121404485711ad6)) (q (w 0xefc1fe87009927 0x17945344701984a 0x121430086331ad7 0xd9e1b385710112) (w 0xf8428e84ef0a25 0x217c30783bf0786 0x379635a871689df 0x1d2c0e389f5069a))) (q (q (w 0x168c1f782a7057a 0xc1c45b8d5f0672 0x2e0430088c9118a 0x1f9431384831bbe) (w 0x23226afcb370f2e 0x127c45f838919c2 0x4043688d5f1162 0x210c3cb82e301e2)) (q (w 0x338659b85e91102 0x22cc467849f09e9 0x27d227ac8d30f32 0x79c64f874b0e1e) (w 0x168c0ab815b0226 0x377c30088c50496 0x92e1c486270906 0x92c64fcce31161)))) (q (q (q (w 0x232417083270f2e 0x2e02125c8bf0712 0x327c31384831bbe 0x92c07e82dd0f2e) (w 0x220446488bf0712 0x92e1b38ce10bd2 0xb9c64fc6090a5d 0x8344e08cb299c3)) (q (w 0x32cc03e8a269967 0x113c1258567041a 0x2b243cb424b86ce 0x6c42f488c91162) (w 0x12c2a3815901fa 0x309438083850732 0x180464986270416 0x15c404484851966))) (q (q (w 0x12e22783670496 0xe4a125c07d1b6d 0x280c48a403f807e 0x365437143679a5e) (w 0x280e31286008727 0x1a9c31a4a278ada 0x36c5be87969593 0x1e5c1838dd49abf)) (q (w 0x36563138b7d0c26 0xa9c19c81c3069d 0x36543cb850b15a2 0x23142b68ddf16fa) (w 0x23242d088bf0b46 0x1ad437f8d5f19be 0x22fc69786e30dbe 0x135c3ce450b8242)))))))))) (q (q (q (q (q (w 0x232446288bf1abf 0x142c24388b1144e 0x17a444088430ee2 0x142e025844f1ad6) (w 0x14c4297802d1859 0x1ca63948914985b 0x21326cac3390dfe 0x17944454db78bca)) (q (w 0x30b661682e29bcf 0x37ae2b38de9841a 0x244a285c44f0a16 0x8ac5234ded950a) (w 0x189c6b54def871e 0x28826f8c50b1b76 0x179445d4df38096 0x23b647e88ec9beb))) (q (q (w 0x25c41c7822b0c89 0x105c1c68ab492e3 0x6ec63a4df789aa 0x37e62f488b08377) (w 0x1d6c06689b71619 0x35d460c4dfb9bf2 0x37ec6fc84d703a2 0x37c46f98d6b14da)) (q (w 0xdc40c34d6b8096 0xb7c29883718a5e 0x37c6106857116da 0x23922c2c5850b0d) (w 0x36dc09081f10bca 0x12c6f88a1f1bea 0x36ea2c3cd6b0a16 0x127c5204a1f8c4e)))) (q (q (q (w 0xce40e3876f09ae 0x1cbc42d83071b46 0x8343b1877d05be 0xc1c6ea87949b47) (w 0x216c16f80cd01ea 0x210445e87c50242 0x3d43c44db7841a 0x3d43d14dd58e4a)) (q (w 0x375409081f10e16 0x244047836a9bab 0x19bc36a817f08a6 0x31d437a86eb023e) (w 0x213c39e84d71516 0x23e24f81d10192 0x2fc43e084cf02dd 0x4840db8c7503e2))) (q (q (w 0x31416f8307011e 0x4440f680bf018e 0x7446ea8173093e 0x36dc42d80cd089e) (w 0x2040438a1f1b46 0x8342c38cb300ea 0xe6c2b88d6b0a3e 0x1f42025c04b0a16)) (q (w 0x1a9c5ce408f825a 0x34bc6f786e31b0a 0x218c12c40918242 0x3166f2834e817f) (w 0x20ca063c4d90375 0x5be02581118bca 0x159c0ddc5e91051 0x7b631384830c02))))) (q (q (w 0xe7420a87bb1b09 0x168c11585c11316 0x14b42bf89331636 0xdae28f812106ba) (w 0x337c2d089c510e1 0x20d41b5839f0822 0x1c4c39581bb0ace 0x28c433486c30dfe)) (q (w 0x1d8465586e30dbe 0x2084415886d03da 0x206c0648a1f0c4e 0xdae025816f0c06) (w 0x37421cec04b0375 0x32f46e7852d041e 0x147c30188311266 0x20f8ace)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,959366236432547868),(13,10920940892388331790341),(19,125355601207437),(29,8412530502476195242009),(30,1612345848115683335),(31,252563344724350999822547959812),(33,7969822190145161560199),(36,7969822193993922060423),(37,55617266184794243016089685),(39,59847953106111429574983815),(71,54407528636407517608443956),(72,1182079706812874185837544669815889313021747225),(78,9961593115210722435078),(84,4503234736435614099234905578946695),(95,574473093789347041394067308676),(98,202864056467488),(99,3579082729296207486998),(100,67),(101,959366236768223379),(116,163423802254450952530827460612),(125,55616491367525793297211525),(136,138550545391668),(149,53198639737299335484866695),(152,10604445847),(153,3456759802112935745219127549122165059881156612),(156,8701468188776658409987367395074069),(175,2150128559605231334346751075393563),(176,314470926191642825358326612016),(179,6420241645857945133211),(182,13577312605488242360361),(183,623977396623010867145968623668),(184,981889732597473426),(186,11806195456741503901717),(187,1441203012210237461),(189,102266259734690),(192,572013783833567273),(194,31133566489232894025056281),(195,1135039063399170237),(198,549711874266461908909560070291),(200,49187358577548517910310562427864137732),(203,67405731857672160349945996),(209,954848886466486293),(210,1860043827621445670),(213,314468205850073573737623715848),(215,810731501515096085),(219,3579082729297818148893),(221,125356405858356),(246,626465668744968301967076663348),(247,314467903397401870128726196249),(248,572010484828921878),(256,14227906646),(257,10773348923201055662084),(258,10773348927599370608644),(260,1085493417432424617),(263,626466878703895662764921585716),(265,810742502202318980),(266,1026915284316102788),(267,1026919682362613892),(268,1026919682631049348),(272,4382561986972760753384758037073938902939746308),(278,59485062437010571816014483202435497988),(279,10847144907794660253702),(280,10847144912193109417990),(282,11678310534),(284,227057674862654),(290,1396185710385881129),(293,7379458821943284801608),(303,307041168527758110209454997532),(306,175932665479216),(309,38387564200849228427763744),(311,15200626076827186176032),(312,77379554463061318557016224),(314,6004316231099598000573751083728900),(318,76168193389470842753155196),(322,633901471333153050184327495884),(326,65289853472986468395065491),(333,1139532208941039644),(336,1139542110049312935),(337,11437553330685045162015),(344,2150158270771006118244576951410705),(358,1860056472676524094),(361,11806154924345126027285),(372,2292169806060729590862042806558728),(373,2287643989510319243286),(378,7379269648765816537155),(384,65289853509024612403519621),(386,1013429776953188487),(397,711616023815725079),(401,851279847053607069),(416,172884213875445638383925584918761343156265),(418,2292169807269766144998056078475296),(425,8302007727800557535380),(428,887298196832829572),(429,896305396087570564),(434,1860043276791914518),(435,38387564200843729930010646),(436,31434358953969869062979620),(437,557128634501600332301415915572),(438,11953940565911115702276),(440,623994323909329221329681359012),(446,954875284611965060),(447,1026932878649892996),(448,1026937276696404100),(449,1026937276964839556),(456,12027664488512367419431),(457,1544748417559986184),(459,13423403142),(460,13826056326),(462,564556274737312613950810660916),(465,38387453493361538668937248),(468,1337603178216423456),(478,15053020595190753755202),(480,923326993851793540),(482,15237506058024617959497),(483,932334193106534532),(485,4685936918815998140441),(486,986377388634980484),(487,38387564200829984826531876),(488,119860593524899),(493,500916249433730844350698202408922258997276),(494,118761551700173),(497,4868332964281059952614886513688712),(500,887303695062114436),(503,55617081744409742328144007),(504,10921089541962830520358),(505,108211847831768195266109472),(507,15237582624165011775561),(509,1544795152307773510),(548,1842030525804879918),(556,8560320693827206938773),(557,125359158239381),(580,108202919607636518030991401),(582,574469467639158575650642927781),(583,9445746396066468855963),(595,1396163717401862163),(628,314470925933311835586177605657),(629,15034212510),(630,13208364209366676987945),(631,633901773527669425849100861593),(634,871582331470928553924146929737),(636,12987449133546267705376),(656,77380587534761645697310888),(657,257510268735388608101024530440),(659,77380587539280638755930293),(660,1049450876786745509),(675,564565947324812474808181899412),(685,572010484828921894),(698,31434285135464528206888968),(701,3579091739246187642912),(702,2213825479221123907592),(704,130869725246509817381969958),(705,4685968447312595968073),(706,2535581007852476998544656895000622),(709,119860593524862),(710,13429788191944442740780),(712,15680241429891399876656),(716,76473302878739515617616004),(717,1080994217999302828),(718,1135039063399170220),(719,1135037413527748780),(723,18777597050402363529304283675741339692),(728,15053047628335000698926),(729,14462814868921438027822),(730,13503584176538181550126),(732,16040706222),(734,118761551667348),(738,119309629563028),(748,4685981958109129048112),(750,572008833883758614),(759,103367843486942513972305945),(780,1445715960505622566),(781,1720444883556900943),(783,69825498415135),(785,38387453524891684802379814),(791,1751936540138848260),(792,138550545711189),(793,9482761486899036364936),(794,1396185709312139289),(795,18740379517029239962648584),(796,14499618272979467206722),(797,1823994134176776196),(798,3318039),(799,1842008532686258180),(800,1139514621251829917),(801,72845344589573134576918664),(802,1544791853705510950),(803,34155733401264832295256072),(804,11843318661460032880688),(805,13614192579538177417289),(806,178283314408939000453610389508),(807,3252489),(808,3318031),(809,3547409),(811,3252501),(812,12987079838376621506589),(813,307042076661112988414421516332),(814,9297848145814540156980),(817,3449113),(819,3514649),(820,3547417),(821,3318043),(822,3416349),(823,3547421),(824,3514655),(825,3547423),(827,9298240004618901356740),(828,3252517),(830,3252519),(834,3449129),(835,3481897),(837,3547433),(838,1783483730447679532),(839,9335137994716411764893),(840,1819512527466643500),(841,1842030525603495980),(843,2531609),(846,3547445),(847,2548009),(848,176480139534374),(851,3547447),(852,13208337187766832390185),(858,3547457),(859,3252551),(861,14942340130748496445506),(862,9445872508401176117421),(864,111527244142544980015390745),(865,3481929),(866,2941257),(868,623989487689483388551498858649),(869,14610298737421724516418),(870,80273342496875),(871,756685010740740136),(872,1026900988382969956),(873,900800198816596040),(874,3416405),(877,227055460081734),(878,1724948482781536326),(880,391851654179504150),(882,76169742915970285777748092),(883,954843394345042004),(888,3579082725449863135264),(889,1134987379439861884),(891,1589840494832894014),(892,3449191),(894,1139534415280119956),(895,3481959),(896,574473094970082798192624205956),(898,4685896380920115945497),(901,80273342496894),(902,1652879341253935148),(905,3481969),(906,77380144799411771631329440),(908,1080944183911415920),(909,9445746396616224669791),(910,80273342496854),(911,3121473),(912,125357748035656),(913,3137905),(914,80273342496822),(916,1909596068577599550),(922,125908377215124),(923,657604719426961424),(927,77380587593330982452273328),(928,77380587593325485431103688),(935,572008835561480217),(941,572010484828921881),(946,9445872508951535722653),(947,684627416702812184),(955,31133566489232894494957609),(960,1139534415078301844),(965,70126147119328882568274118),(966,80273342496870),(974,4685981958111276752969),(982,77380144848956864486310063),(993,12986944727638752878617),(994,1008886589873487968),(995,9445746396616225054880),(997,1441221703773716511),(1000,810728206269186100),(1001,1044961021658767556),(1003,20605184100368234344513846969725632540),(1005,8560262138234817019975),(1007,77380144799410671918325920),(1009,1153049063056670873),(1011,1153047413789368504),(1013,4685981958661636341798),(1014,1441205211233746973),(1015,138548934582325),(1016,77380144799410671112683673),(1018,9445818463007429492910),(1020,68010268698602296885641361),(1025,8892362091552025682056),(1033,13577312604388730732585),(1039,8412544059460069523593),(1047,8276094665860639745236720700375072),(1051,8560320682280120287364),(1052,170430141227039),(1060,15089828501747556081668),(1064,68009493773202370898141337),(1065,38387195238940657773371433),(1067,210560637919254),(1069,1031425481885687956),(1071,9445872508401713119436),(1072,72846340934460285912645768),(1075,1031441426146336915),(1076,1441220607819104301),(1077,72846082639502610793832584),(1078,900818887359651892),(1079,959367887847719065),(1080,1080962875139153972),(1081,175933739221052),(1082,516127),(1084,959367887847760005),(1091,8276094662233603991441755060322336),(1100,12987070831177568067609),(1108,11437373169105750794247),(1115,1139514621721690274),(1121,1819524075560099884),(1126,108203546837467972772610086),(1131,8117540287059636330629),(1133,1860056472676524126),(1135,1010193228122421061515146305602),(1139,1441184869798641695),(1140,270246216292605974),(1141,1540287703718486089),(1142,562164084513662868524595261468568260329476),(1143,2892057),(1144,29319919527889374464344072),(1145,6936804533563372576901),(1146,4685896380919645986838),(1147,1265563178176659478),(1148,28412966809682178847457288),(1149,31133418915280303409061913),(1150,3383639),(1151,1441205211233591313),(1152,255044061059611549399232200712),(1153,31133308234815862091358230),(1154,3383607),(1155,11843246591219194896409),(1156,154485544902678),(1157,2287643980713353723924),(1158,1720444883153903647),(1159,3416445),(1160,257506036793998641153001570312),(1161,10330568524683647590420),(1162,1720444884228038718),(1163,98966516506685),(1164,837758051981418645),(1165,31133049917338538830143508),(1166,3468379716618840883220),(1167,3800421130838347161622),(1168,8302039248048467902494),(1169,1396163717401862175),(1170,3383679),(1171,7822108621017824526366),(1172,1031423831812808851),(1173,572008835561537558),(1174,572004985593061407),(1175,972894630990479493),(1176,972894630990749829),(1177,8744567407048492089396),(1178,8744711522236567945300),(1179,68010047175512486482985096),(1180,977380080823631924),(1181,119307279958088),(1182,119302649348120),(1183,54407307144844003168911400),(1184,119303454654488),(1185,990910679572979865),(1186,1153049062452666521),(1187,1153040265353035945),(1188,7859141737249185743005),(1189,1153051259596423292),(1190,2531625),(1191,9445705844422328844360),(1192,1153060609002873052),(1193,8006643616846426308648),(1194,194070111248406),(1195,4685968444013859799072),(1196,38387564200849228897583136),(1197,14130714927699797540944),(1198,77380587593332632860598448),(1199,1049422282772512792),(1200,1139543212447015108),(1201,1062975419631304873),(1202,3579091739247999762464),(1203,3514721),(1204,1139543210634682525),(1205,1445708813008764960),(1206,1013428677710029001),(1207,101715093651496),(1208,67958890910144548440514110739005366276),(1209,210015244501047),(1210,1153040265353011369),(1211,77380587521269540660617424),(1212,10920940888539839766533),(1213,12987016787981436035104),(1214,2629943),(1215,279253416688271392),(1216,1153054010053828792),(1217,833251703238492188),(1218,689132662241525788),(1219,977380085454143540),(1220,7969952819276588228756),(1221,1720444884026613847),(1222,1013398437112299536),(1223,77380587521266241387331744),(1224,6198795141428650868776),(1225,1441221703773708313),(1226,3023207),(1227,9445872508951536042172),(1228,689132665060360244),(1229,8855126288044705611828),(1230,1855536379099480096),(1231,262470492037476332793191841836),(1232,959370087072440467),(1233,1153060607593193629),(1234,65287861030954679275782280),(1235,1139529467276009620),(1236,6198831172421740118044),(1237,194067963445280),(1238,8560262140434176327816),(1239,3416373),(1240,9445872508949925167261),(1241,119307279974472),(1242,1153060607123431581),(1243,1139511872942481556),(1244,1139527816062607517),(1245,572004984653348895),(1246,1139534415749677217),(1247,725163659088871452),(1248,1044936279962443912),(1249,3383655),(1251,1387137825308483604),(1252,1153060607928737949),(1253,16040648878),(1254,77380144857964063808397509),(1255,9335047906772287815708),(1256,1445725306958438462),(1257,689133764974657566),(1258,3210012724991399034905),(1259,125357748363336),(1260,125357747929141),(1261,65289410566464070132859025),(1262,65289410679057909309161617),(1263,125354527137816),(1264,954864831465685016),(1265,101708449873944),(1266,138548666081304),(1267,571987392467353632),(1268,170432825581606),(1269,571990141716185120),(1270,8302039249149591019646),(1271,725163654659670032),(1272,31434285135464528341139488),(1273,1540314092601532489),(1274,13577312605488242302993),(1275,1044961021927170212),(1276,4685909876875121180701),(1277,125354526547992),(1278,15532901661179784798246),(1279,1950128464552452137),(1280,3449175),(1281,1139543212446908600),(1282,981897982156111924),(1283,3449161),(1284,240188175867022762855245283336),(1285,257520848017045989606123896840),(1286,257520848090832965900962103304),(1287,3137847),(1288,14905446627756328017964),(1289,900803498021822473),(1290,465523892308108917260761160676294680166404),(1291,119860593524790),(1292,1135026966690889852),(1293,227052842434582),(1294,1540300898059345990),(1295,1139534414273249449),(1296,125354526810136),(1297,9445872497403710840981),(1298,1441221703438303264),(1299,1139543211372904617),(1300,101167217672253),(1301,9298172442926567202940),(1302,194072325898302),(1303,129757943210053),(1304,3514711),(1305,2810167),(1306,846777897163399315),(1307,10920981453922841731110),(1308,69825297047590),(1309,116558434115608),(1310,188570405363750),(1311,194067963543584),(1312,3579091739246321958944),(1313,12987016787981905764377),(1314,4685909894469454970912),(1315,3210048754887929675798),(1316,1616862092798517342),(1317,7416419872882147139734),(1318,1261024939771871240),(1319,2695465),(1320,257515709381291302889053274120),(1321,4686035974914767585309),(1322,1585329197751713809),(1323,810733700538114069),(1324,1787965337157812228),(1325,10330361346455935041553),(1326,279803768023161506162335227924),(1327,99136086609449551411879961),(1328,99135754459968184181399577),(1329,648587622084124745),(1330,13023910283276955811888),(1331,279807093712985204193264795680),(1332,138553766936661),(1333,141295700902000),(1334,15301853269),(1335,999920078253449373),(1336,7379400237759766667285),(1337,8855139778500810186773),(1338,131956697071701),(1339,101167217877140),(1340,125356405981269),(1341,15302295637),(1342,2695449),(1343,1481701871268823048),(1344,900799097895395409),(1345,851250152252686368),(1346,154485544845344),(1347,756683907134595081),(1348,3210048751038095368212),(1349,12987079838376353505309),(1350,1013429776953188478),(1351,1441220604396306461),(1352,10330424401798990340103),(1353,1445673074249859080),(1354,2213825479221123923988),(1355,2287612455515962130452),(1356,1396163716931960863),(1357,702614874425565238),(1358,711616573504430103),(1359,10330505461644010881029),(1360,10330505473189352775685),(1361,15301263413),(1362,15302295606),(1363,119860593524838),(1364,1044961021926867077),(1365,1445673074249875464),(1366,2213825479221123923976),(1367,22065110033451151834423318),(1368,125358553669716),(1369,10330415389651463372805),(1370,29319919505397767626555414),(1371,1481701871268839432),(1372,138553766936629),(1373,92365487071272),(1374,716158662482231443),(1375,125356406186036),(1376,7859218307239346413620),(1377,279803768798001336046537932822),(1378,70125667463443971799810184),(1379,138552693194805),(1380,1950128463478710297),(1381,9297861642867715055701),(1382,125358553333813),(1383,2941225),(1384,9335137999664684073136),(1385,69824827285535),(1386,14227783733),(1387,1153049062452568217),(1388,65289410679057359553347729),(1389,170427993604127),(1390,534845713462633787400818851856),(1391,210015244443679),(1392,14228103222),(1393,680091377186824230),(1394,815235655193903188),(1395,905316444572688532),(1396,1441184868859117585),(1397,116560313163828),(1398,1720444883154165815),(1399,123159530176565),(1400,127558718431396),(1401,16912465973),(1402,141295700672565),(1403,10957834394281592782856),(1404,16912466021),(1405,1013431426488451100),(1406,101167217795220),(1407,123159530414176),(1408,1441220603456757785),(1409,7416352313389977116820),(1410,1337586683192967176),(1411,279796513545776008663348224020),(1412,89464347903039054343880729),(1413,103367843513964111937658905),(1414,702645110458204181),(1415,1139534415280120004),(1416,10330505461644010897425),(1417,1720444884228038750),(1418,3137895),(1419,77380587593332631719485585),(1420,314470321470415540720478142508),(1421,38387564200843729929814038),(1422,34156213174255431560249392),(1423,9445872506201682968733),(1424,34156213174255431560069158),(1425,15200626083974682902576),(1426,309517049676330112222436499502),(1427,314470925933311835585707646984),(1428,7969822201690503454853),(1429,77380587521266241387438240),(1430,7969822190145161560087),(1431,65289410679057909577621637),(1432,9445746396616224669777),(1433,138549069316191),(1434,7969822190145161576581),(1435,9334881263145278742681),(1436,1860096054491144230),(1437,210562785665046),(1438,846777897163235461),(1439,1153060609002873020),(1440,1080980467325198420),(1441,972894630655205529),(1442,77379997225458082443272352),(1443,1080943083862237225),(1444,31133049917342388060471318),(1445,7379265139665879220246),(1446,1080950779504418839),(1447,1135011021691650204),(1448,1031425481885515909),(1449,1445725306757038142),(1450,314470925933311828438882189343),(1451,11843278096073809510436),(1452,10604437637),(1453,572004986129932319),(1454,586853704731496090487578239174),(1455,111225861386506744800010288),(1456,131951059410985),(1457,4685864840878377664543),(1458,11806488197315359408159),(1459,8301958157414907936913),(1460,65289853477490068022427795),(1461,972894627433619589),(1462,132506252288184),(1463,138548934582326),(1464,138548934918205),(1465,1135017067729715261),(1466,72846082625991811911721096),(1467,1134993975838171159),(1468,1720444882482872351),(1469,13208332683068834390054),(1470,139103321890973),(1471,99136086640987943144554504),(1472,77380587588826831726772405),(1473,1067478469435760772),(1474,14647012062339038109700),(1475,38387564200849228427763774),(1476,13208440776058034642985),(1477,1720444883154198590),(1478,123314603042287727034376258),(1479,10330320812410021150725),(1480,1441214007192395808),(1481,1657386792460812336),(1482,15053034108739421585474),(1483,119688342092277903713206338),(1484,4685909895569302077472),(1485,14093884489946423025695),(1486,1396149973036507155),(1487,279256165937053718),(1488,12987079838376621940768),(1489,65289669037080275546341511),(1490,990910679572979869),(1491,1139529467276206237),(1492,1139529467276402889),(1493,990910679572979845),(1494,14942159953224739758086),(1495,13208440776058035019846),(1496,119311306506264),(1497,1585335794821480477),(1498,117110136406169),(1499,10330505466592283009046),(1500,1396185707164459033),(1501,232759024105051520956086042646),(1502,176480139853886),(1503,120960776314901),(1504,210015244132399),(1505,1139534415078695060),(1506,10330559509787811454981),(1507,8560118005450527875111),(1508,980480551227314684194674253890),(1509,168797668150216573936684183442075429158916),(1510,210015244607582),(1511,981897982156013608),(1512,14094897809208430420000),(1513,257506036793989633953746812936),(1514,108312969494662),(1515,10551960978765486694414),(1516,1819512527668027438),(1517,1026940575633997924),(1518,1396146123605008409),(1519,1031441426146468004),(1520,72845418376549429549342860),(1521,8560262138234951237713),(1522,1589788262325731336),(1523,1819512527466668073),(1524,119860593524822),(1525,31434358922440823179313160),(1526,210560637960224),(1527,572008833883799584),(1529,227057674731575),(1530,12987016787982039588881),(1531,4685968442362444513312),(1532,314470019275912681901095575593),(1533,84628017489329076144701465),(1534,10367538587771379154952),(1535,89464348038150891455676424),(1536,227053312335894),(1537,15975128088354113134599),(1538,8412688192242478907524),(1539,1261055726500126728),(1540,279245718563225617),(1541,9335137996364537782321),(1542,170432825581590),(1543,2941239),(1544,756690507694317608),(1545,122408425186410819356295234),(1546,1265564827913945120),(1547,15301853309),(1548,15301517366),(1549,176475777458198),(1550,15301845094),(1551,7859209291242790887558),(1552,13614134027244725207072),(1553,1026900988382969981),(1554,574473094970082794893887996036),(1555,1134987379439861861),(1556,154489907298359),(1557,8264952076524132671509),(1558,70126147101307335622434980),(1559,72846340893919642727358599),(1560,8560262142083443769477),(1561,574473094970082798742581878982),(1562,4685909891718528237593),(1563,31132127499066211769253910),(1564,1860020734655774742),(1565,972894630655205523),(1566,702640708921819161),(1567,238052790689830),(1568,314470019239010186554421731369),(1569,4685981958661636284457),(1570,125358553669732),(1571,1540278906215915527),(1572,2029358041783033126934),(1573,77380587323042429324140598),(1574,1616826354777767958),(1575,15302557822),(1576,72845455265533977341075596),(1577,77379554490087314501664913),(1578,15301845078),(1579,170431214968879),(1580,421967749342159459622661945971799740268548),(1581,981901280825409620),(1582,7859218307238809895077),(1583,12986944728737324990481),(1584,846777897163399321),(1585,77379554463060768935116959),(1586,14966907014),(1587,65289410679069454651039877),(1588,6198822165229935296552),(1589,1139543212715417820),(1590,9335065929974743072916),(1591,12655038453846748414014),(1592,1026929028479910053),(1593,119688342114800850189107244),(1594,3579091739247999451158),(1595,31133418946815949248471072),(1596,65288783476248604302254213),(1597,1860043277261791305),(1598,65288783381672462371586183),(1599,7969822189595405721735),(1600,14093884491596093440062),(1601,14093884491596093464607),(1602,54710092132703402162421800),(1603,1049447026616762533),(1604,8412544059460069523588),(1605,9335119980314076512296),(1606,38387564200847579160322110),(1607,1585320400987488287),(1608,227055460081686),(1609,564564738398992860180081049753),(1610,1540282755446136857),(1611,1049455823313764505),(1612,1031445275444158665),(1613,1031448024491663561),(1614,314470925933311835585707712529),(1615,9482765992151152566436),(1616,314470925970205327583498280968),(1617,77380144848956865694474416),(1618,197370860912702),(1619,4612122917624860639254),(1620,77380144799411771631280288),(1621,1540278906014588953),(1622,1139529467276009625),(1623,123314344747336099095494722),(1624,1396172513025007638),(1625,76473118411300978417803400),(1626,8818588621107931717828),(1627,1153060607526084765),(1628,9297920205609078169724),(1629,8707908163811224748200),(1630,139104396026076),(1631,120960776315013),(1632,1441205211233648665),(1633,10330415389651731947542),(1634,1261061223655587860),(1635,1585320401457348639),(1636,423368603623178265),(1637,1441185968370745361),(1638,981897982155882520),(1639,139103322153108),(1640,1855516035516719133),(1641,9335137996365947896008),(1642,12618036865012607426579),(1643,423386198426705951),(1644,810733705034899477),(1645,1396163717401862169),(1646,1860034479021023257),(1647,13208364209916567281737),(1648,636377653311096762276567613588),(1649,4685909891720541683741),(1650,6789194545579406041221),(1651,1441185969645789209),(1652,8412526029114077519893),(1653,77380587593332633129124021),(1654,188570405363734),(1655,9445872497402972487837),(1656,210015244632119),(1657,1013430876733087897),(1658,8117540287063193264261),(1659,117111142949011),(1660,2547999),(1661,64382716314351885700243604),(1662,4685981953160856805408),(1663,1540300898059345942),(1664,10330568524683177787400),(1665,1139543212245655772),(1666,1720444884228038711),(1667,5192853998655858964055549866664086),(1668,77380144799411771899814089),(1669,65289410679062857111486612),(1670,1540282755445891091),(1671,1153060608667295957),(1672,8744788136213569904788),(1673,1031445275242299525),(1674,1031443076219478164),(1675,65289853477483470080221332),(1676,1085469776657326242),(1677,77379554490089514531545245),(1678,1139543212447015076),(1679,238052790689814),(1680,8449599696438547783828),(1681,572008833749540912),(1682,4685909891719534927897),(1683,1400671166997651487),(1684,103366240968852),(1685,1261023840260243476),(1686,68010194893607205894095007),(1687,1540287703248609302),(1688,423386197889835039),(1689,31133566489232894025080854),(1690,4685968444013389733913),(1691,1400689310684733502),(1692,176480139796511),(1693,188574767702047),(1694,117111143178393),(1695,188031454339094),(1696,72846340893919642593140872),(1697,596747854320938922644857962632),(1698,10330361346455935025169),(1699,163286000001062),(1700,1396163716931960851),(1701,110628150043578852197384247),(1702,77380587593332633128870069),(1703,10603995231),(1704,8264857501485405077600),(1705,1080973868241920017),(1706,981897982155816976),(1707,215421516141055859897210675204),(1708,279256165937184790),(1709,5131994375935408803559223275454609),(1710,1585320401457225760),(1711,4685981958111478079561),(1712,1157541660789178452),(1713,1080983215097413656),(1714,12876304794493026664514),(1715,119302783664152),(1716,1026913079789002789),(1717,564556275180318199597016735829),(1718,9298059812248247607377),(1719,38387564200851427920691238),(1720,111225344864159682557190192),(1721,14093884489946423287870),(1722,3468379729263694389268),(1723,1008926177124515936),(1724,262470492037476332790507159556),(1725,122113314174699270299787296),(1726,423386195809214484),(1727,103915929854108),(1728,163423802254450953630540414980),(1729,119687567288493311217205314),(1730,2150158272886700121074969509773318),(1731,12987070831177568526367),(1732,4564091872696187459703615619661840),(1733,9335128965523971645602),(1734,959370087072440473),(1735,3210048754887929675807),(1736,7969822190145161552008),(1737,1396172513494884393),(1738,1616862092798517303),(1739,557137400394735482187979948185),(1740,1860034478551121945),(1741,1540282755446136851),(1742,65288783476248604704972947),(1743,13826056343),(1744,648580475258544182),(1745,311735870215873162625745450179505045544984),(1746,76169189653278906742243481),(1747,3468379737509964488712),(1748,1445712111543705673),(1749,77380144857960215047700649),(1750,76471347307665227906228245),(1751,4888516330822665503396764843049092),(1752,15089819494548301324294),(1753,8302039248048468779060),(1754,76473450434699699634307231),(1755,38053695094711079422006996255952789529),(1756,68010047175512486482985108),(1757,1153045213155360937),(1758,702645113209921557),(1759,8264843990133075779605),(1760,1544804498760589406),(1761,12654961887705280733257),(1762,38387564205356127059689510),(1763,14094123190073596559412),(1764,31435871731111196889497625),(1765,436899747228737567),(1766,77380144799410672119316625),(1767,1139543212245196964),(1769,626466878297995236099029745817),(1770,448179331652410244687366160409),(1771,31133049917338538226163732),(1772,5866753749204746666038),(1773,68010047175517984443801735),(1774,1085495068646375608),(1775,1085491219751436457),(1776,6235688627930359955582),(1777,55617266207344130883035289),(1778,3023169),(1779,138551887568968),(1780,70126147101307335622434985),(1781,8449563658843489476777),(1782,26296424220607694466392084),(1783,3800421126440300494855),(1784,76170776257927826407596201),(1787,34155954870289456265691158),(1788,125359358738517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743220,get4 s2743220 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743220 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142e41a886d1439 0x161e415887119bd 0x142c518872b1b8d 0x113c107883509ae) (w 0x5640ea87a8841f 0x2a2c08981250f0e 0x1cac500896708d6 0x20c419c8c810e4e)) (q (w 0x2242428a271056 0xe7441a820f09ae 0x209c0b7881b0ec2 0x206a0b7c04b06d6) (w 0xe7641a820f8eb6 0x12c1b5882702de 0x5120b7c2f90097 0xab41a7436b950a))) (q (q (w 0x1b7e0e1890a8a17 0x20d23ddcbfd0289 0x17dc28b48638672 0x24b43d481d9138b) (w 0x8dc4b78cd90c4e 0x209c2678835150b 0x206c2f288330926 0x20d25f8c04b02de)) (q (w 0x4845f88bfd9256 0x12c40d896f0ec2 0x27125f8c16f046e 0x20cc31384930362) (w 0x242c26788270bca 0x2ff44b787610242 0x25bc3b0812117e2 0x5bc11b804b1036)))) (q (q (q (w 0x27160b7881b10c6 0x133c66c84c11509 0x206c3b081211256 0x20cc11b804b12de) (w 0x2a160b788270bca 0x114c36c86a719b5 0x324048882a8db3 0x48449584df09c2)) (q (w 0x12c4b7881b0ec2 0x2a1436c816f046e 0x206c11b896f0ec2 0x20d44e2816f0096) (w 0x130468d409182de 0x1e1c52b86de8db3 0x179441986270db2 0x24b449587a9099e))) (q (q (w 0x244410847f106a 0x8dc4b787610242 0x5bc413804b1036 0x2460b7881b10c6) (w 0x24409081f11069 0x8dc025896f0ec2 0x11a2025c16f1036 0xe3427085ad07f6)) (q (w 0xfee2418dde8123 0x375a1b2c3650cbd 0xbe46f545ad8386 0x24b624289468dbf) (w 0x28124e2cced1a5d 0x12a52bc4ad097a 0x4b438c4a858bda 0x9f6097827c97e3))))) (q (q (q (q (w 0xedc1dd83fd0731 0x336e1c48bae97fb 0x1c2a676c12f1bb1 0xfa6e3c12f025a) (w 0x11b423582f107ea 0x20ec5818788807f 0x11b6652854087eb 0x8d2581cdc311d5)) (q (w 0x96c12b829d853a 0x136419b8d309b87 0x104415385c89a63 0x375e21284fc9ba3) (w 0x73403182bb0af9 0x376621c851c8afb 0xfea549ca930695 0x11fc65443fb85fa))) (q (q (w 0x37ae0dc81409953 0x24b26f9c5a319bd 0x1dc4440892d85fa 0x22c46dd88809beb) (w 0x21046dd883a9bf7 0xe3c1c68d789bfb 0x74c15d834e9af3 0x10940e9896b1bff)) (q (w 0xaae1558bf69c03 0x1b82701c411073d 0x2842702c22b071e 0xcf46404a118662) (w 0x190468c87ac9c0f 0x158c2c78b3f0642 0x1eb62718d7c8643 0x292c6c8812f0e15)))) (q (q (q (w 0xbf42428089165e 0x357c3b94b2f83aa 0x2952704c7691afb 0x382e21282bb14ca) (w 0xbf430084831165 0x383e241851a9c1b 0x9346e7895d0705 0x21ac61883b3048e)) (q (w 0x1234298486b887e 0x257608d8dea891b 0x1fca6f5c0e70f45 0x2e6a708c1f31b9e) (w 0x2cee26b81251676 0x22fa5cdc1271c09 0x121441d4e058abe 0x157c4254e138c02))) (q (q (w 0x15944214e159086 0x15943004e179076 0x357c4184e19890a 0x291a70dc82b104e) (w 0x20544258b4d0446 0x2d2e0928b4a9c3b 0x296a70fc7131ae1 0x73c6a24a5b839e)) (q (w 0x11aa711c8ef1c43 0xe4c6974e258726 0xd561aa8d848727 0x2f2a713c4e5142d) (w 0x25ec5d08055082e 0x37c0a28c7509f6 0x23f437486e30cd2 0x2302714c4d708d6)))))) (q (q (q (q (q (w 0x11fc41d4e2b8bd2 0x12144024e2d9082 0x2db44104e2f8ebe 0x14c2718c8271062) (w 0x14c22ccc52d0b32 0x2702719c3770422 0x30924e0c7d50112 0x10fc39f4e35870a)) (q (w 0x2400786d28e7f 0x17b44164e378026 0x1a5e34b82d49c73 0x1782683c4e71a0d) (w 0x388c6aa4e3b8b26 0x1044214844309f6 0x388e2db85d69aab 0x349e2718d270545))) (q (q (w 0x18942c78cbb167d 0x16842eb4cbb8abe 0x38fe0e187949c7b 0x214a53dccbb14f5) (w 0x189459f4e418712 0x27fc3968c809c87 0x183c5a2885e93ff 0x39162738512968b)) (q (w 0x18ec5ec4e47884e 0x165c264860e9c93 0x392e2d187728993 0x389608f80551c49) (w 0x3202726c2ff0fcd 0xf5c32d4e4f941e 0x39462d1884487af 0x237a729c1d11ae9)))) (q (q (q (w 0x2f1427b84fb1092 0x1acc33189670282 0x1540a248df8d5e 0x39562f68834978b) (w 0x206c2a9833917f1 0x20c44388bf99056 0x154c1184e5789ae 0x230c13d823b0486)) (q (w 0xd4431d833b0cfe 0x1a2408f813b069e 0x34c06f8e290d66 0x180c0e88139186a) (w 0x36ca09cc4d7056e 0x6ea118c5171656 0x2fe43fe41bb9c9a 0x6ee0dd88268477))) (q (q (w 0x8c66318a570461 0x138c3d481bb03ba 0x21c4413847f0476 0x20c44108e551cae) (w 0x6ee2f687fd14f6 0x1c3c02d88fd1429 0x9fc13d85c317a6 0x395c413423b84be)) (q (w 0x1ff40dd88350c4e 0x29720ddca7b0bda 0xf8442f425f83a2 0x28562f588c88cff) (w 0x183a1f8c68b07e1 0x192c465467f8cfe 0x196a325c5791726 0x1c4c1cf85cb06be))))) (q (q (q (q (w 0x37941a4435f8d86 0x2f343918b928d87 0xfdc2d48b228e47 0xab45ec43f7882a) (w 0x297666e865e8b53 0x2dfa591c4f11c35 0x293e00b801b149e 0x36ca5fcc4c119dd)) (q (w 0x189c28e8e0f097a 0x161a70dc1dd0906 0x45c6c283a50d8a 0x20b40338393023e) (w 0x20ac418855d103a 0x5b22c3c39b10da 0x206c2088489132a 0x1b040b644899c36))) (q (q (w 0x77c26085190822 0x32742c3873b19b2 0x137c3d484890ec2 0x21b43ce84cf09c6) (w 0x209c31388711056 0xadc72a83f71646 0x17b441887fd0aba 0x122653d81bb0736)) (q (w 0xd422c3c5a50b4d 0x169e0e985a592d6 0x2142014c02907d1 0xbf452543e985ee) (w 0x1b163158ca88d83 0x3a239fc6290e7d 0xbdc6cb40e98192 0x26560648d8090a3)))) (q (q (q (w 0x37c2525c2f71ba5 0xbe442d4a7b943e 0x2a600580a89647 0x1612246c5690919) (w 0xd5c6bc45858aee 0x35e60938dee9953 0x161a669c55f19a5 0x105465045878af2)) (q (w 0xf6e5c983da882b 0xfa435c62910d5 0xc9c51a403f8192 0xa3c4c0859a946b) (w 0x149465f837f0c26 0x11d422e83e70c02 0xa3e31384b90c1e 0x29ea292c54d19bd))) (q (q (w 0xf24054459b85f2 0x636077818c8153 0x21aa063c11b018d 0x19c680486b8ade) (w 0x2e4e24f84fc94f7 0x144c0d884cf1ae9 0x130465b8a8d0a3a 0x253e535894e9943)) (q (w 0x331450dca1b0cbd 0x175c6c586109a03 0x340445e873f087e 0x180c4718a6b0b1e) (w 0x23b2680c5650ff6 0x3524120897b00b6 0x19a448286870dea 0x3314268865f0cca))))))) (q (q (q (q (q (q (w 0x237445e8e5303a2 0xadc2a981210446 0x70c50d891291db 0x189c23f8ca10f46) (w 0x88c0908d0111da 0x3182476ca6d111a 0x375c3aa4c61864e 0x1c2c3448c7f12ce)) (q (w 0xb840fb80f1047a 0x27f43574ca185be 0x18241a88d018a5e 0x6dc3e08ca1060e) (w 0x31843d181cb093e 0x154c15b88bd1c66 0xbec70c894f0c4e 0x1594476877d090a))) (q (q (w 0x88c301888d14da 0x7845718150836f 0x1ba2476c2fb01fa 0x72c24f84fd034a) (w 0x1943aa88ed0f46 0x22f420f864700a2 0x238c2aa83890446 0x29b448d877d19a6)) (q (w 0x69622781b70736 0x23b642788751695 0x1f1c28b859713d9 0xb7459645978c1e) (w 0x12f41be85330dc2 0x77459485970c1a 0x120c29388ed0f82 0x1df417d81a50c4e)))) (q (q (q (w 0xe6c1c48a6d1236 0x20644278223036e 0x696064844f11a6 0x20320dbc5e9117d) (w 0x268c3c745978bd2 0x2e4a370c493093e 0xcdc6c7491b92ce 0x6960d28488929f)) (q (w 0x124c6aa8e3d12ad 0x163c4cb8969196e 0x8ea4cbc3270c4a 0x126c24a83330676) (w 0x237c4ab8bf706a2 0x212c2a982b70b46 0x38943018173132e 0x3240e885e91086))) (q (q (w 0x8ee168884709ae 0x163c2eb84430e79 0x19a44258e210c4a 0x255c37a85a11ca2) (w 0x8ec3c4849f1516 0x7442f48e171086 0x8ee26b88451076 0x168c0e5849f12ad)) (q (w 0x1894630884b0f12 0x278c2f48e171c26 0xb4426b823b0ec6 0x263c50b423b908a) (w 0x13040ec8cb71c8e 0x389c28948df864e 0x351439e498f9c8e 0x318c38b81df0cd2))))) (q (q (q (q (w 0x12f42bf8a170b86 0x265e3098611095a 0x14bc358857f0b21 0xc1c16b83510b23) (w 0x154c15b85a3132e 0x15943f38d4d1096 0x237c3c481c31832 0x237e31387ad0f56)) (q (w 0x278c70985e91c2d 0x38b431388df0ec6 0x20ec422823b1082 0x7c46fc423b85a2) (w 0x133c49548df8242 0x265e19c87b90db2 0x244c23581b10e35 0xbcc35286671462))) (q (q (w 0xce426089970446 0x1cc238dc7ad0242 0x7340e184cf18a6 0x28c4489846b0362) (w 0x88c17986a50cce 0x11fc313871b036e 0x1c6e090833911be 0x22e43ca86250ec9)) (q (w 0x1cb448989150386 0xbcc35286a70cce 0x7c419c88b30446 0xadc6f647658242) (w 0xce43cc88cf0386 0x1cc422083b8932f 0x7340e18051070a 0x28c448981431956)))) (q (q (q (w 0x88c17986a50cce 0x1f9c5be8d4d132e 0x15943b2862708fe 0x8ec09083390e36) (w 0xf842178e368e37 0x24ac3a184cf0a32 0x32dc0ec86171812 0xce43c789cf064e)) (q (w 0x21fc31387ad0f5e 0x244a3b2c12103e2 0x268e0e189979212 0xce4090871b0eca) (w 0x1214300471b8476 0x28844e7c2fb0ecb 0x69438d86250ad6 0x250467549ed8912))) (q (q (w 0x1dcc11189ed0ab6 0x1c6c312856b139e 0x27b624481a50476 0x156a571c5e90f2d) (w 0x6dc6fc8b4b8446 0x1edc0ee8c629727 0x12f42f48bdb15a6 0x2e4c23f84ef095a)) (q (w 0x189c5c94c099442 0x135c3114b939812 0xd22311c5a30aa6 0x164618382d70b22) (w 0x1644308857f1641 0x168c31189410c02 0x1de41118553056e 0x159419c89cf0ee6)))))) (q (q (q (q (q (w 0x8ec38d89ed1726 0x1d32590c489034a 0xbec242811315b2 0x1ee426b81f11c02) (w 0xce44598773119e 0x1de4311876e9813 0x1ac4132815898a7 0x1f143438073025e)) (q (w 0xb840fb80f1047a 0x34041a4426585be 0xadc13283070c12 0x2d2c45c87b50aa6) (w 0x314c17d84851c66 0x189c5698c090446 0x27b45c985651642 0x69438d823b0672))) (q (q (w 0x334c39042658912 0xad42914609889e 0x9943044523838e 0x5b418386c28c13) (w 0x146c2b984110a4e 0x21fc267860103ba 0x168c3118dc51282 0xce444182230aa6)) (q (w 0xadc38d876905f6 0x18244448ad30f5e 0x99424481a50476 0x220c11186228d87) (w 0x2224361862710fe 0x8ec19c82650c12 0x1e1211dc1a50912 0x189c23f86d91346)))) (q (q (q (w 0x7c4495880b099e 0x1e9c3ff83390242 0x15ac4e742658f5a 0x38642cb46098c4a) (w 0x2b6439c462385f6 0x135c0f88e010226 0x1e9c31186271016 0xce4304881515a6)) (q (w 0x1d7c71782fb0ffe 0x122411d880504ca 0x334c60c423b834a 0x1afa132c39b089e) (w 0x47c1aa83a5078a 0xe4c2d184df022e 0x105442283890f3a 0x994423884b0aba))) (q (q (w 0x242453d439380ce 0xe4e1c983390242 0x10564588ce30f2d 0x188e0db83890bd2) (w 0x2112361cd5f0ef1 0x210438dc4d70f3a 0x268e132892b9096 0x285c07880a9078d)) (q (w 0x33b425684bd02aa 0x1eac0ee8b290a2e 0x212c3ce84cf09c6 0x120c630884504ca) (w 0x268c31387cd0ec6 0x9961c982d113c6 0x1dbc3e6ce410ee5 0x27b672088b09347))))) (q (q (q (q (w 0x334c31182fb18c1 0x188e1cd844f1346 0x157415b8e4b02c1 0x1dbc3bc84d7083e) (w 0x26ac54541618672 0x2b662f487970396 0x1c4c2e183d70b91 0xc540bc84530dae)) (q (w 0x1aaa0bcc349069e 0x233a0bcc1790472 0x6da11cc8b91c82 0x1b5e6fc83d79c82) (w 0x544108806b0f19 0x54607e8b37146a 0x1e6427a81cb1355 0x44c3a681db02a2))) (q (q (w 0x135c0f88e010f72 0xadc56983391c82 0xf6c22941518472 0xd5436a870f02f2) (w 0x137c09186fb1386 0x32342d18b1b0a8a 0x5e611183891af2 0x192c28f81511166)) (q (w 0xadc36b855d07ee 0x188c0b082fb0472 0xce41c980c90c06 0x148c3a5416184ca) (w 0x14407886d118fe 0x77449b81551652 0x253c52387b70226 0x38143cb82230712)))) (q (q (q (w 0x180418385490bd2 0xbec24189c90a42 0x58431383391442 0x113c669839304ca) (w 0x15cc30042398736 0xe6c51082fb0906 0x8e40b086270726 0xadc1fb817887b7)) (q (w 0x1dd43bc87730aba 0x23520bcc3390192 0x119c70144f58c96 0x114c24982ef0a26) (w 0x129c62384f506aa 0x241447e86d5140e 0xd2435586ad0d5e 0x137c27082ef899e))) (q (q (w 0x1c621aac3391a46 0x44c63f815501e2 0x88c1c48a471c3a 0x2d8446781e718f2) (w 0x15241838355056e 0xbec24186010a4e 0x8e41ed851f02f2 0xce40b084f10c4e)) (q (w 0x5861c9860304ca 0x5e62ae8555119d 0x1e7440a8cd30b2d 0x8e61cd844f09ae) (w 0x2f3a132c1610ffd 0x8e44074355885e 0xd9c645423982c2 0x13042f48617101a)))))))) (q (q (q (q (q (q (q (w 0x2a240e18785064e 0xe2413283390242 0x8e44058627101e 0x1ac642436782c2) (w 0x24dc59481550e72 0xbbc08981dd0576 0x2b4c26f89c50f4e 0x149c40a83070f3a)) (q (w 0x2442f4880d19a6 0xbec24186010a92 0x202c31383670ebe 0x99419c880f0472) (w 0x69411d839b02c2 0x2a12048c44f0912 0x17b43b04161910a 0x1df459787c0834b))) (q (q (w 0x15c40b04239911a 0x189c6fe41618a92 0x17b440d423b89e2 0xbbe1c286dc84cb) (w 0x2a2432f853b1871 0x20ac11881b11226 0x1ea4313847f0096 0x17b4413882d1042)) (q (w 0xce409081f10f5a 0x44c4f786c086cf 0x259c2358a8b14aa 0x2cec393872b1402) (w 0x135c41888710c42 0xbf449f8987144e 0xd9c2f687611042 0x180c72a82650672)))) (q (q (q (w 0x29121b3c091046e 0x12c62589570a6e 0xb443128845108e 0x216a1c9c84b09ae) (w 0x32cc03a80811baa 0x152c4ab8843093e 0x211c422804b0b46 0x135c17c82d10726)) (q (w 0x213c41d884103a2 0x8ee0b082f90476 0x212c1c9c54b0095 0x292c4228843108e) (w 0xb443b186091382 0x58411d883b05f2 0xbc211dc09106ce 0x197c48288d30a76))) (q (q (w 0x4840e88cc51512 0xb4446e804b0476 0xbe44468a1f117a 0x23221edc09106ce) (w 0x292c47184538a96 0xf6c3be88d30c12 0x1fec46e888d0096 0xf6e048836705a2)) (q (w 0x36da270c5e91bf5 0x237c65980750102 0x7c417c8161143e 0x1b7c27044f58242) (w 0x7c427a887f0c4e 0x138617c844f0242 0x189427ac5e91be9 0x1d46d1452194ea))))) (q (q (q (q (w 0x384452580870a47 0xbe40b085211966 0xbbc640452189e2 0x324c10581b7184a) (w 0x113c51084850112 0x148a177c4d705f2 0xbbc65980870112 0x13c417c81610a42)) (q (w 0x32cc494824a85df 0x58417787690e42 0x152c458424b85f2 0x22cc45c804b1496) (w 0x21fc45a87e10ede 0x250451386010c4e 0xf6c19c84e10496 0xd9c16882f90476))) (q (q (w 0x2a1211dc09102c2 0xbbe2a4824b9c56 0xd9e0e68063028d 0x289c42285511095) (w 0x1544669884a87b7 0x2a142f488451086 0x1386423839b089e 0x92e2a485670495)) (q (w 0xce441581211389 0x1de2270c4e10bda 0x121c51387730aa2 0x334c45f45218736) (w 0x148e1cd844f119e 0x149e2278cd314f1 0x1cac4f485390c41 0x28743718a310d4e)))) (q (q (q (w 0xe2429388b909ae 0x99419c839b0a46 0x17b441542658bd2 0x8ec72a82650aa2) (w 0x99471c8a8484cb 0xbf43f142658122 0x99431381a50a47 0x8ec1258e5509c2)) (q (w 0x153446942658122 0x138646488dd150a 0x22fc1c48c610829 0x2a144218e530a42) (w 0x17a445888c109ae 0x113c1cd86df09c2 0x16b43cb441585f2 0x17a44218771117e))) (q (q (w 0x1054313852316fa 0xe6c12582650dbe 0x24622780910476 0x8ee44685651191) (w 0x283c132c4e31c0d 0x265a20ac3391246 0x303c2a145218242 0x14e611182ed0a4f)) (q (w 0x8f229dc64511d5 0x1c342da45ad8aa6 0x9fc1988335070e 0x23ac2348d711026) (w 0x23f43898351069e 0x1bd437486ef0d6a 0x107c15b855d09f6 0x56c22d83b484ff)))))) (q (q (q (q (q (w 0x72c0e88756876b 0x185e6ab81f088d3 0x37c064858b142e 0x355c60c462381b6) (w 0x191606d80df0192 0x3243c486170f45 0x37e230bc0db01be 0x88c4fc464b967e)) (q (w 0x1df43b987570dab 0x2c346df86170ebe 0x3342e28307064e 0x4e442546d785a2) (w 0x32442788470ffe 0x241447e803e8273 0xfe09081450cbe 0x32bc5c683450779))) (q (q (w 0x25c402a803e868b 0x1a2c0c8403f9b62 0x126c33d86f514ce 0x32a431d897b0836) (w 0x8f202acdc9071e 0x6a0c8c2f10d3e 0x3a43458c090aa6 0x2fdc31081cb0e5a)) (q (w 0x1de415b82d11c96 0x49c060833909ae 0x1d8c3be8ad303e2 0xd2413d82048037) (w 0x19ec34386ab047a 0xbcc31d86a3120a 0x22cc11185531af2 0x6ea074cdf90a3e)))) (q (q (q (w 0x8161cd80910dae 0x854011802f0775 0x2cfc30882e50b2a 0x25a465b86230852) (w 0xc9c06686250ad6 0x221a13dc2d10c2e 0x31d447e84950dd2 0x13441a2449588d6)) (q (w 0x156401f849509aa 0x48406981d101be 0x300c6d8403f856e 0x48423584950dc6) (w 0x88c2a98054868b 0xfc1a284d111a6 0x206446e88e3056e 0x9ec09c812103e2))) (q (q (w 0xe6c06f81d101a6 0x288201fc0c905a2 0x18942b586011a9a 0x6e01f875f0036) (w 0xfe19386250c95 0x1561118c4d1711 0x9ee03081cd06d5 0xfc45c82b701d1)) (q (w 0x37c06983390242 0x36fc40588bd1082 0xb44064801b0ede 0x2441cd82050376) (w 0x232469988d28037 0x30640f88819111a 0x185c1938e430c8a 0x1bd4521403f85a2))))) (q (q (q (q (w 0x5143dd866908a2 0x238c2ae8067083e 0x4840f88819111a 0xfe0e8803f0272) (w 0x1df4074c7cd0ec5 0xfe01f87690ebe 0x390c4588d331165 0x13a4459413990fe)) (q (w 0xc9c09081391172 0x36fc40588bd1082 0x122401f876f10fe 0x13ea00dc0910036) (w 0x246a01fcd4f12aa 0x1d543d18689084a 0x2140d881d50482 0x55c0aa87c100a2))) (q (q (w 0x64209cc113024a 0x64617d8b3703ee 0xb840fb830713e1 0x232411d8e1919c2) (w 0x6443d181cb0bd2 0xadc11185530272 0x2064471884f11a6 0xbec242839b019a)) (q (w 0x2a6c63a41398c12 0x56c08981b103c2 0x382c39e808502ae 0x211442585530b46) (w 0x2fda0ddc4d70ffe 0x6c45b081ab0a6e 0x5544298051010a 0x2b4c0898c0902ae)))) (q (q (q (w 0xbec242813703e2 0x552102c33909ae 0x44c3d3873903b6 0x20540f88ad31c02) (w 0x135c0dd8339040a 0xbec24280cd0272 0x6c40d541398c12 0x6ee0ab815500a2)) (q (w 0x154c0dd811300a9 0x22cc45c8339056e 0x4e440588bd1082 0x33424482fb0c12) (w 0x15600d84850122 0x4e62278cd314d9 0xe240ddc2230c8d 0x5cc4ca88d300be))) (q (q (w 0x213c09382d1026e 0x1bbc2c4835e840b 0x360c26a84d108ce 0x296413f84fd14ce) (w 0x1e8c07281cb093e 0x49c536851f040a 0x237406486030182 0xadc2ae841f109e)) (q (w 0x88c46942059032 0x16d20c8c84f0322 0x8846b883350e12 0x23f4389834f1a5e) (w 0x1ba437786b50d16 0x9fc27e84d50dea 0x39406a81cb093e 0x29b428f81910f46))))))) (q (q (q (q (q (q (w 0x107c2ae82b7040a 0x2374427813911c6 0xb440648819111a 0x30641eb872081ab) (w 0x334c2cb844f19a6 0xc9c69440e5889e 0xadc56c4139819a 0x306419c813914ea)) (q (w 0x20ea09cc59701ca 0x27fc44141919256 0x544102c3391112 0x54626b82fb0322) (w 0x201440a879d101d 0x135c072813902a2 0x334c6fc40d581aa 0x5d41a740e5889e))) (q (q (w 0x22cc11183688273 0xce417d8b3703ee 0x54645c82b70aba 0x5d61c482231199) (w 0x4e435589c31166 0x157415b81510f2a 0x210419c80e51172 0x35443f880b117a)) (q (w 0x24400d80550912 0x25941c481b68037 0x8540ee8b5880ab 0xb8c53b815b02ae) (w 0x35617d8483103e 0x2b8a072ca710ed1 0x5465be8a2101b6 0x1e1206ac0cd01aa)))) (q (q (q (w 0x2420c8c75f01b6 0x356244801b01aa 0x1462110cb7d1619 0xe246e4427f83b2) (w 0x283c17943458446 0x90409f834e86bf 0xadc2a986870d56 0xbcc3cf86a3120a)) (q (w 0x15943cc82231a9a 0x4fe19c86270fce 0x1e641b4c2231691 0x36c090813f01ca) (w 0x27f417240db8672 0x168c09c85910d5e 0x35343bc82b70aa6 0x257c3f387730446))) (q (q (w 0x147c31380cd0ed2 0x5d43b940e58672 0x157409c86ab1386 0xe6c6698779056e) (w 0xce406d875701ca 0x8845be8dbd0322 0x122400d8091089e 0x33b40aa40db81aa)) (q (w 0x138c3d581dd01cb 0x213c70a8e170f3a 0x189c2418601108a 0x23f44f98154827f) (w 0x8f43e0868103ba 0x238c11182b711da 0x120c40c823b11a6 0x2d5c09c41758a92))))) (q (q (q (q (w 0x222444182b70446 0x64619c88050f1e 0x1ee45a68b61164d 0x1440ee81e7131a) (w 0x44c092815702aa 0xadc60d81388443 0x8841b48799119e 0x36e209cc339019a)) (q (w 0x2b4c4e287a70226 0xce40c88139101e 0xb8c0fb813f02ea 0x334c630854916a2) (w 0xbec24186011c32 0x113c06a851f01b6 0x6c3138091019a 0x39c3c4401b8912))) (q (q (w 0x37ac41a40d59036 0x4e619c89fe81b7 0x27a209fc5ab17ed 0x1e720bac2230a4e) (w 0x22a40a24191899e 0x8ee48286630443 0x83a1b4c6ab0d5e 0x1534415420f81c2)) (q (w 0xdae00d882d0096 0x694070820f1069 0x8c2107c0911856 0x395456987a903b2) (w 0x3840d78cd908fe 0x6be10786270122 0x6bc410836b19d1 0x183a118c09101c2)))) (q (q (q (w 0x147c26086031266 0x20aa1b5c62719b2 0x8c41b583d78aa2 0x20b402581af1042) (w 0x244107801b01c2 0x34c411c41a5834a 0x24445e884f01b6 0x6c0d2839b026e)) (q (w 0x2b4c0f889be81b7 0x7846d0803e835f 0x210406a83f51096 0xe6c07380db035e) (w 0x2b9c0d8892d0c4a 0xbf404481570226 0x121404880cd0036 0x31bc235403f834a))) (q (q (w 0x206c06ac4d70672 0x209c41588351062 0x18940ab8113007e 0x33449684850112) (w 0x6c0d282fd0122 0x212c6698842807f 0x135c542879d0a9a 0x113c4228841108e)) (q (w 0x107c4ad8bcc81b7 0x15e445a88d509ae 0x20a20d7ca850aee 0x2084669882b0a9a) (w 0x83c1eb8830841f 0x17b4416804b1042 0xfe00d844f007e 0x39c542829b09dd)))))) (q (q (q (q (q (w 0x148c0f685490ace 0x13c431383fb0906 0x69417e8091007e 0x36b43be403f8036) (w 0x2c3419385c481cf 0x69617c80cd144e 0x3343bc89b714e5 0x8341c9884283db)) (q (w 0x211c19382e7108a 0x3340d281ed161a 0xfc17c82d10122 0x185c27a41a58036) (w 0xb8c193820d1b7e 0xb443128a270b8a 0xfc04880cd05f2 0x152c46941ed8036))) (q (q (w 0x12c173820d1192 0x36f446e88e3064e 0xbe41688091019a 0x22e2107c01b007e) (w 0x1dca118c7790eb6 0x83c45982398eb6 0x1dc214dc1a503da 0x1dd21b5c8b10eb6)) (q (w 0x152c6b588b50796 0x8c414d885b06d6 0x33417c81ed041e 0x69400d803f0122) (w 0x39c1ed81ae834b 0xe6c2438a270122 0xfc17c844f034a 0x185c70440e78036)))) (q (q (q (w 0xb8411883271b7e 0x24406686df09c2 0xe6c2438a2705a2 0xfc17c844f034a) (w 0x3092073c0e70036 0x324c10587011b3e 0x12140448a4b02ae 0x18820d2c2f915fa)) (q (w 0x1ba452289250a6e 0x1b843c78a8b0396 0x135c312888318c2 0x22242a58882835f) (w 0x220441d8339035e 0x221444686df0096 0x113c0b081a510fe 0x33400d82f905a2))) (q (q (w 0x586073803f0122 0xe6c36f80db09c1 0x6c01f8161089e 0x72c24f805481b7) (w 0x6962a6804a80ab 0x1543cd87990f2e 0x694458405589ae 0x318402a88b51c1a)) (q (w 0x1b7c17c82d10c4a 0x6da02ac44f0736 0x584227839b0dbe 0x23120d7c01b007e) (w 0x6bc5c388d5034a 0x15406d833905a2 0x113c1cd86df09c2 0x6c01f80e702c2))))) (q (q (q (q (w 0x22c42ab816e81b7 0x15406d88b51172 0xb4422786df09c2 0xe6c073801b007e) (w 0x15600d824b02c2 0x1b7c048852302a1 0x1543138dbb089e 0xbbc00d803f05f2)) (q (w 0x1543138dbb0dbe 0x6c01f82f9089e 0xacc15686928037 0x15645b82e0807f) (w 0x24625684e50a2d 0x23a06dc8b70c25 0x2764410408f825e 0x5462f588b081cf))) (q (q (w 0x5863f285eb0f91 0x4fe461813f0d21 0x4fa0b7c1171239 0x50209fc309061e) (w 0x16a409f41a591ee 0x6be2f5880c827f 0x206a0dbc3070c25 0x130c5e741ed8bd6)) (q (w 0x299427d420f8962 0x92e07b89a68463 0x119214dc8ef0281 0x17ac36842ef8056) (w 0xd2c2d4834e86d7 0x135c63a43939186 0xf6e1b98aa287af 0x264a1fac4cf1239)))) (q (q (q (w 0xacc46144519a72 0x12e42608790890f 0xc2c18a86908913 0xd2c2438350892b) (w 0x138647e8cfe890f 0xe4c243825d17b1 0xe4e036804e84bb 0x3242243c42f18b5)) (q (w 0x6b2274c4d70242 0x10041ff82a502ce 0x1f1c1ee8a0482cf 0xa962398d20835b) (w 0xf44007801306b1 0x23e2200c37b06f2 0x2f12277c0570716 0x47c27744f5823e))) (q (q (w 0x149e2638a6e89df 0x340a2c8c12119fd 0x7e409945978972 0xb4c121413383fe) (w 0x199c34386b305a7 0x16a615b81450cca 0x2c422d5c3571439 0xccc5f345b5839a)) (q (w 0x4ca304c3510696 0x15742d441338192 0x48454e45a980ce 0x1ad434582d28c2f) (w 0x297c23384fa85a7 0x16a416986c70dea 0x19c20f81d1056e 0x195407544678aba))))))))) (q (q (q (q (q (q (q (q (w 0x356a075c0c90c5e 0x19645e445a983ae 0x293a311cd5d09f6 0x267a00ec55d003a) (w 0xadc2d246458946 0xaec39c45a5883e 0x27c05a4647856e 0x195609288f48c97)) (q (w 0x2c3a33dc31111d1 0x2400983d106b2 0x1f1c3a08439001e 0x11dc25c87f10a3a) (w 0x1a4c2d843d18c52 0x90c4a682d48b63 0x1a7e64b86008d17 0x1c6236bc4b108b9))) (q (q (w 0x286c0a046dd81e6 0x80a370c1210446 0x36448e42038032 0x962377c121038a) (w 0x71437046fb810e 0x241441c46e181b2 0x30e0618cc88e1b 0x1c8609281210eb1)) (q (w 0x183c65f8b8308b9 0x1df447d888c8f37 0x1a5c0a347ad8f82 0x1eee18880d90d2f) (w 0x213c3be81851119 0x23240f78770830b 0x14b20f7c8431102 0x1f362c78cbd08aa)))) (q (q (q (w 0x1f8e23e82fd144d 0xe9a3cdc5f70f35 0x11e44a347f1956e 0x11f417d869e9073) (w 0x301a443c77d0d3f 0x25f46c948c180ce 0x237e1118b7a919b 0x23b625884c31aed)) (q (w 0x2ea2477c397081d 0x88c6e448f788f6 0x11cc213851291f7 0x11cc21985129237) (w 0x337432f8c069247 0x70c0ff87ba9257 0x24fe23e8ad69267 0x39124a0c14f1689))) (q (q (w 0x12e4511494d885a 0xa3c25c879a929f 0x257e25c867e92ab 0x184a4b4c4b912a1) (w 0x6c459849718972 0xcdc52e895c930f 0x22242a9888292bb 0x1544407498d82f2)) (q (w 0x26564c68815100a 0x2de20680b703d1 0x962206c4e31b4d 0x15541a249978592) (w 0x26de24a8d7a9357 0x10644e0c4a309f9 0x2766154834e9393 0x117a4dbc9b7066a))))) (q (q (q (q (w 0x27c607f84c708f6 0x27624f9c70d19a1 0x1c3437449d98676 0xb06160817a93f3) (w 0x244a4fec0d71795 0x11ec22e49ff838a 0x11ec68a4a1786e6 0xd2c1598a10943b)) (q (w 0x106c4e04a2186a2 0x12a66b284a89447 0x2e3a51ac05b1091 0x16c5594a4580b6) (w 0x29564928bd0949f 0x297618a82af06a1 0x1ae252fc0ff08c9 0x10ac2c546b98c5e))) (q (q (w 0x126427b4a65886e 0x1dc3694a7189a2 0x13dc24c8b8c94e7 0x168c4c54a7589f6) (w 0x1b7608186dc94f3 0x288424a83350a15 0xeea544c6bb0a17 0xdcc23d80890ad2)) (q (w 0x2a7623d8d0a9537 0x2ade2bc85251195 0x2dec31c82990b65 0x288214ccab70a4a) (w 0x288c5444525892a 0x2ade0908cc28b67 0x2b5e06e80d10c7d 0x16ca20ec41d1381)))) (q (q (q (w 0x2acc31d49c194e2 0x2ace0f888d294e3 0xff41cc88f7001d 0x22454d86d7076e) (w 0x298247bc37308f6 0x11ec52f4a618712 0xf162d183c494bf 0xeca54dcbad0929)) (q (w 0x1df256cc3bb008e 0x138c5f94ae39332 0x2c360798de095fb 0x2c4621484350011) (w 0x70c6958bad0a49 0xe2466a822c8a4b 0x2c6e0f287f8845b 0x34ba58acb1519bd))) (q (q (w 0x1492590c8fd0242 0xce466e42218442 0x2eb454f863a8a4b 0x9b413480da953f) (w 0x95416b8258965f 0x244e0e189129663 0x72c19c83111481 0x202c55d88190f0a)) (q (w 0x27b62f589ec9677 0x27b45a2c5eb117d 0x2cee59d8b49942a 0x1ff45a5ce411069) (w 0x39c59d882b104e 0x18043cd8cad0926 0x1e7440c4b3b88fa 0x203c55d8815169b)))))) (q (q (q (q (q (w 0x2b3c51b4b519016 0x88c4648a6b11be 0x209a4f6cb4513da 0x27b451bc82b1696) (w 0x135c09c49ed96a2 0x21fc402888d1112 0x2cec31289ed1106 0x6ba4f6caa50c06)) (q (w 0x214c41a4aa59692 0x20ac41387fd10da 0x3852552c0e7154a 0x15cc2dd8aa503da) (w 0x26ac3fe41ed93da 0x27b641587611042 0x2a964258d5f109d 0x88c720818503dd))) (q (q (w 0x7be11c88d2830b 0x1dba0c2c1af030a 0x614459880b1356 0x7b44f681ed01ce) (w 0x23f44e1822c81cf 0x13ec02b805d0dd2 0x97a0c2c389141a 0x1b0c3be41ed88ce)) (q (w 0x8e60738aa2845b 0x2592116c6250459 0x35c42483bd0932 0x27b663d865e8d87) (w 0x206a361c6c3028e 0xa3a073c0e70472 0x39c25c86270f36 0x2b3e34f875e8473)))) (q (q (q (w 0x1dbc44388530ec5 0x8e41c48acf0d3e 0x206469287fe910f 0x213a567c3891016) (w 0x2cee1c4855511f6 0x32442386c30f11 0x106420988f911f6 0xe242aa84d7141a)) (q (w 0x26d459d806703a2 0x155447d88410472 0x1b0e4438acf0712 0x182c22f48878c4a) (w 0x11f417d82e1159f 0x8b43b74b49820a 0xe2447d8aa4845b 0x2d2411688fb1082))) (q (q (w 0x1b0c443899516a2 0x2aca116c2390712 0x1a7c0f746c38242 0x2a220f7c8b3108a) (w 0x7bc11c48878d66 0x30d442241ef845a 0x233c5a482b70ee6 0x203c0f7862511a6)) (q (w 0x7be11c822d1166 0x20ea116c333133d 0x1da44468aa58796 0x220c11c887f0d3e) (w 0x30d441d4ab383de 0x22245a482b70ed2 0x20145598625111a 0x7be11c81ef10fe))))) (q (q (q (q (w 0x7be0f7862712aa 0x1cc211cc9f9191d 0x32b2398c1cb03a6 0xce43ff49f988fa) (w 0x17f45d34ab39032 0x1dc5f845fd9372 0x31fc36e815b02aa 0x253c37e46dd83b6)) (q (w 0xadc2a98b1c929f 0x22ec31588e0963b 0x2d462f388169697 0x23425abc55d1ae1) (w 0x2dee35589051b26 0x227446388031115 0x31ec4ce48039176 0x2e260e984fa970f))) (q (q (w 0xf0c1e487410895 0x10fc64d867e971f 0x228a5c9c4ad171e 0x112c6818bc58bd2) (w 0x2f2625683c30792 0xd3c5e5cde50b8d 0x20fc2d182bb0672 0x22bc4558747114a)) (q (w 0x183c2bf8411087e 0x2f245c7888e97a3 0x20f25e4c4ad17a2 0x15341c487f10242) (w 0x1d140318935112a 0x2e3c43d85bb0ed6 0x180c1e183c90896 0x2f2c1a649358822)))) (q (q (q (w 0x227c19c82bb0b46 0x20f43a288951136 0x6c49a843f1726 0x183c183857f1792) (w 0x144c20881b10c26 0x12b428b81df03ba 0x24d61e1885e869b 0x2e3e0d884451791)) (q (w 0x170438b86b51325 0x229445785510b46 0xc1c2bf8b8f1156 0x1db443e86130c1e) (w 0x144c20885170f66 0x1c5e00d834d095a 0x2e3e22081b117a1 0x12b428985170e2e))) (q (q (w 0x2e3c28b47178036 0x2e3e256801b0a26 0x17ac30082fb1049 0x340c451860f0b9a) (w 0x1c5c0f38b8f0896 0x145c1e183c90036 0x246238bc4ad0a26 0x12b437e84910606)) (q (w 0x4941c48bba9233 0x22540ae834309c6 0x21ec248889f107a 0x184c48c87b1111e) (w 0xd3425685170362 0x251419543438e2e 0x184c220856503d2 0x12b41e186bd0cfe))))))) (q (q (q (q (q (q (w 0x12441818183087e 0x144c1a1834d0a2e 0x1aaa0c1c4ad0c26 0xcae19c834b0a4a) (w 0xd0e3e088e7109d 0x208c1a6c01b1049 0x1f7400d87d88883 0x2fa400d8c5a8a4b)) (q (w 0x1af62f687d08cff 0x2f9238bc3dd0895 0x5c0a048e780ce 0xe3c6e44017828a) (w 0xc5c2ba438f8456 0x2e7a2bac1d1055e 0x5c31f49198672 0x1abc4828663173a))) (q (q (w 0x33e454c463f8d56 0xd601a803717ae 0x5c0a28d870002 0x257432f86e90186) (w 0x251609084d90e1a 0x2e3e39d80851041 0x1fc399812d0e6d 0x4b45394737810a)) (q (w 0x10c39b87af0e86 0x5c239bc15b02aa 0x5c628b848f0976 0xcb2247c2111551) (w 0xef20c4c1890606 0x6c41e4303892e 0x1c1c2c6432d907e 0xc4430f458d8d26)))) (q (q (q (w 0x29ce2f38d608e0f 0x90a30fc3130c3d 0xea615a80650752 0x2b0a5c9cc7b0dd1) (w 0xadc2ec4ac38712 0x7b61c481ec9777 0x23aa574c1cd15d1 0xd9469548eb89be)) (q (w 0x157c41b4bc981b2 0x14961478524906f 0x1b123b2c56b0ec9 0x179c3fb4bcb8362) (w 0x7cc1318da497a3 0x20c167426d84da 0x3413182531b86 0x7d613381f503e6))) (q (q (w 0x1c925ebc5eb0fa1 0x2f9600680070022 0xb8c136801b15c9 0x1f740f9800d05f6) (w 0x1c0068bd704db 0x163c5e84bd78022 0x2f5c3f2855f0a5e 0x3413687d103e6)) (q (w 0xdaa5e8c011000e 0x1f4417e81f50ace 0x44003800d04da 0x34dc6c941f597a2) (w 0x2f9419c81f50d9e 0x1fcc0088007001a 0x1c008870b17a2 0x7d63f4875d001a))))) (q (q (q (q (w 0x14ca136c5bd06fd 0x27da299c1f30b1e 0x317a3aec1f30ac2 0x7cc57841c98392) (w 0x1ca619c872895e3 0x1672062c0c51ae1 0x1b422cec52f15e2 0x98c2ce4bd18bd2)) (q (w 0x54172459d83e6 0xcfc30e47c98f92 0x15041c8853e867f 0x14fe2b2859c8723) (w 0x2f5e3ec801b0e39 0x1c008856513ee 0x1c725f3c1f3001a 0x2fc600680070022))) (q (q (w 0x1fec3c683cb0e49 0x440038bf11807 0xadc5e94bf1801a 0x178c3fb4bd383a2) (w 0x2fc65f881f49813 0x1e0a607c4bb08c9 0xcdc18c87a503b2 0x1e0e0d8834f06a2)) (q (w 0x1e963ec85e50fed 0xc1c18983190f91 0x2c720f9c1f3001a 0xcec1fb84df0b0a) (w 0x17641c4879d0666 0x7cc3fd87dd0b46 0x159c36782b70f4a 0x14fc2ce86d30a92)))) (q (q (q (w 0x16ec3fb8c090fca 0x1c008878d0f9e 0x189c4a741f3801a 0x64428b43f788ea) (w 0x43c0c587fb0fba 0x7d409b8ccf12e2 0x3400380110f1a 0xfdc25c84750c4e)) (q (w 0x2fc43f081f30a4a 0x1f545f381608323 0x25c416c81f30322 0x189c29284750dfa) (w 0x2f5c5f887e103e6 0x34003801103e6 0x646255851682c3 0x1b9a0a1c0370285))) (q (q (w 0xfde37981f38bca 0x308a26fc313173d 0x37c31d45258ace 0x1adc1c840d381a6) (w 0x159433b40df8d96 0x14fe25d845c8723 0x16622cec5e70de5 0x1bcc2f58bdb0aca)) (q (w 0x8dc16883590bce 0x5841e683c1078e 0xf041e383cd1c6e 0x21c226459982c2) (w 0xdaa226c3b3076e 0xd642dd844d0ad2 0xf1c1e68e3706b6 0x166436781610782)))))) (q (q (q (q (q (w 0x1666587859c889b 0x11e40b08359089a 0xf041e383cd1c6e 0x19fc1fb444d82c2) (w 0xf041e6844d07ef 0x308a226c161078e 0x38dc1ac85bb0722 0x5841e083c7079a)) (q (w 0x11e422e459d8c06 0x13dc26b870a8d6f 0x1c944ff86690dea 0x124c3b38d77038a) (w 0x2d0c58780cd002a 0x19fc23c84610d6e 0x2fa41ac859d0de6 0xf041e383cd1c6e))) (q (q (w 0x5622687d102c2 0x113600a85510f19 0xd642dd86771845 0x149437981610782) (w 0x357c38545258de6 0xbe4292828f1aee 0x1b3402586e70f1a 0x2fa400a844d05a2)) (q (w 0x5841e683c1078e 0x1b3c1a287248a4b 0x1d9c292844d0f1a 0x2fa400a83591a7a) (w 0x5841e683c1078e 0xf341e083c707ee 0x113635e83f782c2 0x5841ac84750b31)))) (q (q (q (w 0x113437383f70fa2 0x1c2c6af878c87ef 0xf1c1fb8d7717d2 0x540b083cd0782) (w 0xfde23e86c8802b 0x2a2226c477181d 0x19da054c4e703ba 0x40c23045258fa6)) (q (w 0x3c4080871c8b33 0x1dc035871c8b3b 0x1c403e871c8cff 0x192e037864a8d7b) (w 0x1b26303871f1721 0x22bc4698345109d 0x16f42948460868b 0x10bc21d858a8a53))) (q (q (w 0x4846c1846a8d9b 0x25d2367c0eb14b2 0x34f238fc47d1692 0x1c7c22f84c306fe) (w 0x1c7e23e820d0416 0x1a7a3d2c4eb081d 0x118238fc71f1692 0xbec64487c9805e)) (q (w 0x241454c47cf88fa 0x371c11e87c10d02 0x18b42888155056e 0x88c457855511c6) (w 0x371c6a789028fa7 0x2bdc11f47d58226 0x22f43ea815700a2 0xe2411187d30c56))))) (q (q (q (q (w 0x22342aa88af109e 0x234c69e8d1506ba 0xbec0fb87cf0422 0x1a7c40c871f08fa) (w 0x34f23e7c47d08be 0x305a136c47d04da 0x1c7c47287cf041a 0x1c7e41a889f1332)) (q (w 0x2be23e7c5711809 0x1804170845f0c16 0x1f3e46482f90f9e 0x19a435986f51381) (w 0x22f46fb8d2b0cce 0x2394535828f0386 0x22bc42781210bc6 0x1f4e469887711ba))) (q (q (w 0x18042b68b8115f1 0x42c16e87a30fa6 0x82c17c87cf019a 0xa623e7c20d1192) (w 0x106432f84d11386 0x51447c841f0826 0xa661c4854d0fe2 0x12a23e9c56d132d)) (q (w 0xe7c52183610bc6 0x1aac35f86e90b66 0x2b0c6fb84d11642 0x1d543e988e3083e) (w 0x86c14c805100c6 0x237409081d11b92 0x20d417c877d10ee 0x23242a68475117a)))) (q (q (q (w 0x11e444688af0712 0x1f3c469884f113e 0x1df441a889f041a 0x70c57d42998e3e) (w 0x1804643846086c3 0x22342aa83448f9f 0x20642308c5d0fa7 0x17c414382dd0efa)) (q (w 0x11e43e945f191a6 0x234c2f887cf0fa7 0x1df414382d705ba 0x1f4c40c42d79032) (w 0x1f3e25084fc8be3 0x17c446947d38832 0x345444645f18efa 0x154c60b83450fab))) (q (q (w 0x1fd21a2c8d31032 0x1f8613082810516 0x31743f2c9ab1119 0x11841a288e30fc2) (w 0x239446985f30bea 0x213c16d88af1032 0x17d64d588d2868b 0x366434047f59032)) (q (w 0x88c2a982b7047a 0x15ac3f08d169207 0x234c48188e314d6 0xd1430187f5111a) (w 0x7dc16d884f115e 0x1c7c2f888190efa 0x234a1a2c89f106a 0x50432f89051962)))))))) (q (q (q (q (q (q (w 0x20d409082e1019a 0x1df4457884f1032 0x1c7c14c82d7068a 0x1df40e8889f106a) (w 0x1b3469643458e3e 0x64c01381690802 0x12ec08584650332 0x7343d187c10eaa)) (q (w 0x9e0d881c30372 0x1a1c18c86b11721 0x305c47241938f46 0x1fd616d8ccf1a2a) (w 0x42c15b81930479 0x238c42782230aa6 0x2db447288d305c2 0x20640fb87f5051e))) (q (q (w 0x9e3be85f1004e 0x22bc0c9cb3b11a5 0x17d62fa88ae8be3 0x9c3fac5f11119) (w 0x206416b8345117a 0x20d438f877d0532 0x17d440c4027913e 0xb5e0e187ba8533)) (q (w 0x85a14cc299109d 0xa9623282a5005e 0xa940158c9b042d 0xdcc10b42a588ea) (w 0xa9425c8af2868b 0xb443be8299111a 0x234c370884e8533 0x1df440c87a3115e)))) (q (q (q (w 0x2bca152c299117a 0xa9615285f5898e 0x17d616b85f50f45 0xd12370c46717a5) (w 0xbba1a2c45d197e 0xc4c34b42ef805e 0xd143fa471f83a2 0x1df440c82d1054a)) (q (w 0x23945358cee854b 0xb5c12f871f0f46 0x84c13088d30712 0x1fec066802b08ae) (w 0xa6445e82d103ee 0x11e44468067115e 0x1f821a2c8190efa 0x1c7c23388e30abe))) (q (q (w 0xb5c3d18b1f11ca 0xa1c145806703ee 0x119c2fc852c88cf 0x1df423c888d115e) (w 0x1ad457445f98516 0x29840eb86c70eaa 0x22343be85550f5a 0x1c7e45e831311a6)) (q (w 0x1c7c535855d0dc1 0x19c16b87a3117a 0x664233877d111a 0xa242fc835d08aa) (w 0x22f41688213050e 0x1e8c1a288af0532 0x223403381f705ae 0xa6640c877d08f2))))) (q (q (q (q (w 0x223403385f51a25 0x7dc1a282990efa 0x118a14cc81908f2 0xa6410b802f0bea) (w 0x223403382d103ee 0xd1440c877d08f2 0x2f420180b28533 0xa6614c82a48167)) (q (w 0x1f22152c5e714d5 0x179c4a542d78206 0xf41c48128868b 0xf616a80c10a86) (w 0x84c14582870689 0xadc2d640c185a2 0xf406687d48253 0xf640c822305aa))) (q (q (w 0x131c07f81d50331 0x18f401e83110f46 0xbc456d8a110f82 0x26bc48289c305da) (w 0x154c11e86830d02 0x2374471862d056e 0x2064111847d026e 0xf42dd82a4807b)) (q (w 0xa2406088d309e2 0x85c1098273050e 0xb5c42782d103ee 0xbbc060403d88fa) (w 0x22f423e86270972 0xf614c8af3007a 0x371c0ac8b0d02a9 0xbf41478af28183)))) (q (q (q (w 0x49433d87a28333 0x213c23e88af195a 0x136456142178f82 0x179c10b88e484e7) (w 0xe242498a08842f 0x22bc210845f06ba 0x22340798cf70362 0x22438580c10eaa)) (q (w 0x14403880230106 0x8e17e847d11a6 0x55c230802f1b8d 0x134426a82b08513) (w 0x13ec20e83510696 0x1a6c4d789670d5a 0x7543d1831105aa 0xa9214cc87711ba))) (q (q (w 0x26bc35683510576 0x1d54398831105aa 0x1c2c07f87a318fe 0xa2406680f30206) (w 0x8c17e847d03ee 0x1d52011c199117a 0x30463f81b10532 0x3cc081841f0e16)) (q (w 0x213c29488e3019a 0x24fc457888d0ada 0x22f410b80231072 0x7dc23e82fd0332) (w 0xd940a04023807a 0x131c688860e8183 0x17ac2f388c911ca 0x33406c87a30333)))))) (q (q (q (q (q (w 0x234c41c888d0182 0x85e457884f0242 0x2f244468d151429 0x66609081990f46) (w 0x162a144c3731429 0xe541ef810f0966 0x2ff41db83bb0016 0x304446828908ba)) (q (w 0x91c0cc80cd0056 0x48410b82490bee 0xb4445788d3109e 0x104c55a41998efa) (w 0x286c0a2421789aa 0x8ae02b822b0493 0x4841148335148d 0x1b340e687548513))) (q (q (w 0x6c428b851d09ca 0xd840e888bd08ea 0x1df40cc81d1117a 0xa660e88af48333) (w 0x9a158caf50331 0x16242e342d7942a 0x32ac367853d0836 0x241447e871305e2)) (q (w 0x288415986ab0d62 0x234c5cd863b1422 0x34406c80dd14d6 0x21dc46e82d50bce) (w 0xa92178c77d13aa 0x344454863b1442 0x1ab40a08145002e 0x1a6c4d789050cce)))) (q (q (q (w 0x237409082f10d2a 0x7dc457877d10ee 0xac43be81990532 0x9c01e884f0046) (w 0x30444642b1913e 0x117c22e80cd06e6 0x213c4578121098e 0x34406e8e4885e3)) (q (w 0xe2411580c10512 0x11e4178422b8242 0x22bc469822b111a 0xc4c18888e50f46) (w 0xa6416b884f0562 0xf443b88dd0332 0x227c01380230efa 0x197c3268c068333))) (q (q (w 0x380401980d101ba 0x21d4385895d0e1a 0x11e4177824b109e 0x13644698273111a) (w 0x131c11b88770236 0x180c535877d0372 0x3464578627117a 0x213c43a81b713a9)) (q (w 0x1df40dc80d1115e 0x1f04011803d098e 0x1ab41a1403d95e6 0x7dc18882d5135e) (w 0x1f043be81b301b2 0x8c0cc803d0f46 0x2ffa011c89f004e 0x12dc6ec402780ce))))) (q (q (q (q (w 0x3465d689b6807b 0xdb20c6c1d50319 0x71c1a8419987a6 0x157c30041b38632) (w 0xdd42cc422b8c56 0xa6607f87a28513 0x1132158c4b308bd 0x3e422f42d781fe)) (q (w 0x22f414788e485df 0x28f423842f1913e 0x49427188170446 0x105447043438712) (w 0x234419e834307f6 0x20ca1a2c28f1116 0xd1442643618bd6 0x2fda1a2c28f05e2))) (q (q (w 0x234447085a30576 0x1d4c19c834516da 0x7740f387bf1666 0x113c178828f0362) (w 0x2dec1a3434589e2 0xce43f782b5038e 0x205c3a983478f42 0x3fc3798cb900d6)) (q (w 0x55459a80f30cba 0xa3c241834502b2 0x44c278844f05e2 0x1cb43538c0d115a) (w 0x234447085a30c3a 0x13c4178833907f6 0x23a21a2c28f089e 0x1ac3df81590226)))) (q (q (w 0xd1c3a98c7f03ce 0x1e843f78345102e 0x40c32e80ff0de6 0xbc4147848301e6) (w 0x22b21a3c4f1089e 0x231c46888170eee 0x26041158ddf1116 0xa3c27888e11696)) (w 0x6cb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496881),(11,1261025489527685125),(13,16979255381),(14,34155733401252737667211269),(17,11073994836),(19,732891939128613175295111102489),(20,108313439338637),(26,28412966742127634680979463),(29,8412530502476195242009),(30,77380144799408472895103136),(31,1842034377115516977),(33,7969822190145161560199),(36,7969822193993922060423),(37,6235476935654773530676),(39,59847953106111429574983815),(42,9334881263145949872276),(71,6641544022998964535348),(72,77380587521267891392741535),(78,9961593115210722435078),(84,8301967165713808564359),(89,7637744768020833730696),(91,37056449636262464445415526573215416456),(95,574473093789347041394067308676),(96,31133049917325893372657684),(97,3468235600881009205267),(98,279807698175895001061283725344),(99,436899747228540953),(100,67),(101,959366236768223379),(104,53171269930239331421684263434542292998),(105,14942245541958624911366),(106,38387564200849228427616278),(109,9445872497403442348194),(111,487302628465918862921213945587381563883586),(114,534845713462660811748839292982),(115,626466576915221174667667898455),(116,45943867055247628374974488),(117,25388475337673277540712452),(125,55616491367525793297211525),(136,138550545391668),(148,10920981455021548027940),(149,53198639737299335484866695),(152,10604445847),(153,421967749017621098016838501415330152333316),(156,4685981958111276490793),(159,1000293939306801620494789812256),(161,10330352335408188260359),(168,125359358738485),(175,2150128559605231334346751075393563),(176,1335409),(179,284510456374389121731173684360022534103182),(182,13577312605488242360361),(183,3468379716618840866835),(184,5192853998655858991077697386668178),(186,4685941425713019543593),(187,1441203012210237461),(188,131948442361897),(189,102266259734690),(192,572013783833567273),(193,9445872500154973249752),(194,1159778962777560040827400522064850776775458841),(195,1135039063399170237),(196,1135028614817218715),(198,8191345248066774179987),(200,77379554490088964776173728),(201,567501386703773721),(203,67405731857672160349945996),(204,11953940565911451246596),(209,954848886466486293),(210,28412966809682178847457300),(213,314468205850073573737623715848),(214,42539859952037641271456353780348747828),(215,125355600289832),(217,1441220603456757777),(219,140754468700221),(221,279805582297348170387500113928),(228,12986944728737324965905),(246,279805582297411222431416524825),(247,9335079439123485098071),(248,572010484828921878),(249,954843394345042045),(250,1335320),(256,14227906646),(257,10773348923201055662093),(258,72542928446516068857864233),(260,1085493417432424617),(263,9335047913926496157736),(265,810742502202318980),(266,1026915284316102788),(267,29319661214948090383171606),(268,1026919682631049348),(272,29233489743258859057703015209560341266366443233302),(277,1085493419378933944),(278,2576128490155799620174094440710188),(279,10847144907794660253702),(280,279807698175895012607363776544),(282,11678310534),(284,436896997979906079),(285,1042470337879146586326182313991),(290,1396185710385881129),(292,2029313002487754702856),(293,1139529467276009619),(302,122113314269304002955354144),(303,34155733401264832295149588),(306,14093884491596093382687),(309,38387564200849228427763744),(310,68916630931828704772522116),(311,15200626076827186176032),(312,77379554463061318557016224),(313,279805582297411222430007156758),(314,6004316231099598000573751083728900),(317,2287612460463764455441),(318,9297875169613139968124),(319,77379554490089513994674333),(322,633901471333153050184327495884),(324,972894630990520453),(326,65289853472986468395065491),(327,139103322153144),(332,959350843269693468),(333,1589788262325731348),(334,11879637126),(336,1139542110049312935),(337,11437553330685045162015),(338,141295700803637),(341,38387453479833145385943057),(344,986407079945412756),(352,8892168410377017901201),(358,1860056472676524094),(361,1072087508048020365558646218760),(363,1013427027301343385),(372,2292169806060729590862042806558728),(373,2287643989510319243286),(375,990910679572979859),(376,828731608991006804),(378,7379269648765816537155),(384,65289853509024612403519621),(385,1010196854899879905402200621122),(386,1013429776953188487),(397,711616023815725079),(400,633901773564567407697119690909),(401,851279847053607069),(405,4685864840878847426585),(406,16980279350),(415,1720444884026351671),(416,172884213875445638383925584918761343156265),(417,41874089626512513956416921353924829215),(418,68009936495053541783601207),(419,68009936495044745422143543),(422,139100301205556),(425,8302007727800557535380),(426,68010121075103512023670824),(428,887298196832829572),(429,896305396087570564),(431,1724912745834659862),(432,138550545711205),(434,557138307531822019588982816823),(435,1261048029516038161),(436,97019507005258390101475335),(437,1026900988382969909),(440,623994323909329221329681359012),(446,954875284611965060),(447,1026932878649892996),(448,1026937276696404100),(449,1026937276964839556),(455,3837386685925652897799),(456,9298240002967956168900),(457,59848063818106017361830023),(459,13423403142),(460,13826056326),(462,810701265079533593),(465,38387453493361538668937248),(468,257513593355233567821487407121),(474,37887480827245477927309364557297950856),(478,15053020595190753755202),(480,923326993851793540),(482,124826276857169123924959305),(483,932334193106534532),(485,4685936918815998140441),(486,986377388634980484),(487,38387564200829984826531876),(488,9335137992516583030937),(491,4685909894469454659606),(493,959377234769395765),(494,118761551700173),(497,4868332964281059952614886513688712),(500,8301940156211544694937),(503,55617081744409742328144007),(504,15975497418159247663142),(505,108211847831768195266109472),(506,8227639687635905200148),(507,76170591758968490332553369),(509,132506252026009),(512,1031444175731146949),(518,4685864846374794895368),(522,4685981958110806728735),(544,139102449467444),(548,1842030525804879918),(552,572004985458647065),(553,1026889991857184871),(556,8560320693827206938773),(557,125359158239381),(564,85772108308513),(566,4685968447862754230310),(579,68010121088617062100770900),(580,1139534415614607388),(582,69218973071709752685699241),(583,1044961021927006341),(586,1819512527667970077),(595,1396163717401862163),(596,2515281262251981731506388558430236),(612,1153060608197370013),(623,4611965271844411670550),(624,1860056471602651158),(628,15237582615368918556697),(629,15034212510),(630,13208364209366676987945),(631,3468379739159299039239),(634,10330568516987066195975),(636,12987449133546267705376),(645,122113314206249756458745885),(656,3210012722241076404244),(657,1153049063056547993),(658,9298240004618901397700),(659,9335052420825128099997),(660,8597155632979574562964),(665,1139543212245418147),(668,3837386676580274069545),(669,31435871762645741338148902),(671,1013428677709955229),(675,564565947324812474808181899412),(685,572010484828921894),(698,309516445471526083908612595720),(701,3579091739246187642912),(702,4169292956418183430161),(704,130869725246509817381969958),(705,4685968447312595968073),(706,309519165997544756919495245870),(707,279808000370424893023302664236),(710,307042076882518952194490089516),(712,12618144956902162227225),(715,1139543212245655765),(717,1031448023216332969),(718,815235655193903190),(719,1135037413527748780),(722,34155733495842075012571168),(723,3579091732649117876241),(724,626464157218677831915835392145),(725,1540300898059345987),(728,277332120402588641210264829996),(729,479170744036687511012086748975742580949021),(730,1261048029516054545),(732,16040706222),(734,118761551667348),(738,119309629563028),(748,4685981958109129048112),(750,572008833883758614),(759,103367843486942513972305945),(760,69274131832857),(766,1157564206750802077),(772,122113314269300151577550880),(779,86867257270295),(780,1445715960505622566),(781,1720444883556900943),(783,572025878662783007),(785,65803925514002631188525785215066701853),(791,1751936540138848260),(792,138550545711189),(793,9482761486899036364936),(794,1396185709312139289),(795,18740379517029239962648584),(796,14499618272979467206722),(797,1823994134176776196),(799,8296300305348318085153005750108166),(800,1139514621251829917),(801,72845344589573134576918664),(802,17614238568165740544017971682778382365),(803,92368641335345),(804,11843318661460032880688),(805,62871558931741709610090631),(807,3252489),(808,3318031),(809,3547409),(810,572008835561480223),(811,3252501),(812,12987079838376621506589),(813,307042076661112988414421516332),(814,9297848145814540156980),(817,3449113),(819,3514649),(820,3547417),(821,3318043),(822,3416349),(823,3547421),(824,3514655),(825,3547423),(827,9298240004618901356740),(828,3252517),(830,3252519),(831,689131017068421206),(834,3449129),(835,3481897),(837,257509664014224383754369138696),(838,1783483730447679532),(839,9335137994716411764893),(840,1819512527466643500),(841,1842030525603495980),(843,18135842811238431282331656),(846,3547445),(847,1153038614743285913),(848,176480139534374),(851,3547447),(852,13208337187766832390185),(858,3547457),(859,120960574890180),(860,1463706163987136516),(861,14942340130748496445506),(862,761192459464155222),(864,905316444572688534),(865,459420494144659481),(866,1085491220154228896),(868,37783101313557161385992224),(869,14610298737421724516418),(872,1026900988382969956),(873,900800198816596040),(874,38387195238925813359648797),(875,1139531116745236676),(876,77380587521269540660175005),(877,227055460081734),(878,594276508710383447080162173040),(879,1031440876323643561),(882,76169742915970285777748092),(883,954843394345042004),(887,29319919505384022590332953),(888,3579082725449863135264),(889,1134987379439861884),(891,1589840494832894014),(892,3449191),(893,70125113957525223174881425),(894,1139534415280119956),(895,3481959),(896,574473094970082798192624205956),(898,4685896380920115945497),(899,572010482547023901),(901,80273342496894),(902,227054990057503),(905,3481969),(906,77380144799411771631329440),(907,72543519129699226429751440),(908,1080944183911415920),(909,4685981954812271992886),(910,80273342496854),(912,711652309847171095),(913,4685981960310971154480),(914,80273342496822),(916,1909596068577599543),(922,125908377215124),(923,534845713462633787397194891280),(927,9335137994716411928752),(928,77380587593325485431103688),(935,572008835561480217),(941,572010484828921881),(942,1085493418573504675),(946,1153054009248383129),(947,684627416702812184),(960,1139534415078301844),(961,96722367338178761611206704),(965,70126147119328882568274118),(966,80273342496870),(973,77380587534779239829668025),(974,4685981958111276752969),(978,71939351345277993009528974),(993,12986944727638752878617),(994,1008886589873487968),(995,9445746396616225054880),(997,1441221703773716511),(998,9335137996365947936981),(999,12987070831176628936736),(1000,810728206269186100),(1001,12987070831176427577376),(1003,20605184100368234344513846969725632540),(1005,8560262138234817019975),(1007,77380144799410671918325920),(1008,1153054011328667813),(1009,1139543211171455129),(1010,60450940024156627608608793),(1011,1153047413789368504),(1013,4685981958661636341798),(1014,1441205211233746973),(1015,138548934582325),(1016,257515709381291294091886379016),(1020,68010268698602296885641361),(1025,623994622598536329341751165000),(1033,13577312604388730732585),(1039,8412544059460069523593),(1047,8276094665860639745236720700375072),(1051,8892362075606892216452),(1052,1153038616085594281),(1060,15089828501747556081668),(1064,68009936571621333592703129),(1065,38387195238940657773371433),(1067,210560637919254),(1069,1031425481885687956),(1071,9445872508401713119436),(1072,72846340934460285912645768),(1073,98960274808884),(1075,1031441426146336915),(1076,1441220607819104301),(1077,5132046384832855472187524766965929),(1078,900818887359651892),(1079,959367887847719065),(1080,1080962875139153972),(1081,175933739221052),(1084,959367887847760005),(1091,71115989949248703876587916557384155165),(1100,12987070831177568067609),(1115,1139514621721690274),(1120,10330568534579856269337),(1121,1819524075560099884),(1126,1445712109395959849),(1131,8117540287059636330629),(1133,1860056472676524126),(1135,108202661339699891323461673),(1139,13023730101353877544982),(1141,12618144960200965808201),(1142,9335061429123894853728),(1143,71939277558301698305409158),(1144,29319919527889374464344072),(1145,6936804533563372576901),(1146,4685896380919645986838),(1147,76473118411316922678583449),(1148,28412966809682178847457288),(1149,31435871731111196889522201),(1150,3383639),(1151,1441205211233591313),(1152,255044061059611549399232200712),(1154,3383607),(1155,11843246591219194896409),(1156,154485544902678),(1157,2287643980713353723924),(1158,1720444883153903647),(1159,3416445),(1160,257506036793998641153001570312),(1161,10330568524683446263828),(1162,1720444884228038718),(1163,98966516506685),(1164,571990141716135958),(1165,77379554490089514330611913),(1166,3468379716618840883220),(1167,3800421130838347161622),(1168,8302039248048467902494),(1169,77379554490089514330595529),(1170,3383679),(1171,7822108621017824526366),(1172,1031423831812808851),(1173,3210012722241009295368),(1174,140750978621593),(1175,972894630990479493),(1176,972894630990749829),(1177,3726481016211514793992),(1178,9445872508401713119451),(1179,68010047175512486482985096),(1180,977380080823631924),(1181,119307279958088),(1182,119302649348120),(1183,1153049062251241625),(1184,42540427909027167736265394245076197525),(1185,990910679572979865),(1186,20771155043292380867208970297025986585),(1187,1153040265353035945),(1188,7859141737249185743005),(1190,77380144799410672119701663),(1192,1153060609002873052),(1193,8006643616846426308648),(1194,9445872501804441968840),(1195,4685968444013859799072),(1196,38387564200849228897583136),(1197,14130714927699797540944),(1198,391843406231576596),(1199,77380587588826834210037969),(1200,1139543212447015108),(1201,1062975419631304873),(1202,3579091739247999762464),(1203,3514721),(1204,9445872508951536083157),(1205,1445708813008764960),(1206,1013428677710029001),(1207,101715093651496),(1208,1153060607929000124),(1209,210015244501047),(1210,1153040265353011369),(1211,77380587521269540660617424),(1212,10920940888539839766533),(1213,12987016787981436035104),(1214,2629943),(1215,279253416688271392),(1216,1153054010053828792),(1217,833251703238492188),(1218,689132662241525788),(1219,9445746396616224022561),(1220,7969952819276588228756),(1221,1720444884026613847),(1222,131954817966121),(1223,5192853998051396058759534239539254),(1224,6198795141428650868776),(1225,1441221703773708313),(1226,131954818482281),(1229,8855126288044705611828),(1230,1855536379099480096),(1231,262470492037476332793191841836),(1232,959370087072440467),(1233,554643081466860567089119567896),(1234,65287861030954679275782280),(1235,1139529467276009620),(1236,6198831172421740118044),(1237,3800421132487614603289),(1238,8560262140434176327816),(1239,3416373),(1240,9445872508949925167261),(1241,119307279974472),(1242,1153060607123431581),(1243,122113314174696520581120029),(1244,1139527816062607517),(1245,572004984653348895),(1246,1139534415749677217),(1247,725163659088871452),(1249,3383655),(1250,3800421132488084480022),(1251,1387137825308483604),(1252,12986944719391476154397),(1253,16040648878),(1254,77380144857964063808397509),(1255,1153049061446033561),(1256,1445725306958438462),(1257,689133764974657566),(1258,3210012724991399034905),(1259,125357748363336),(1260,1441221702901375008),(1261,65289410566464070132859025),(1262,65289410679057909309161617),(1263,125354527137816),(1264,954864831465685016),(1265,101708449873944),(1266,138548666081304),(1267,571987392467353632),(1268,170432825581606),(1269,571990141716185120),(1270,1265568126448885833),(1271,725163654659670032),(1272,1139527817203261593),(1273,391846156621307933),(1274,13577312605488242302993),(1275,1044961021927170212),(1276,139102516387993),(1277,125354526547992),(1278,168797668150216573936684183444274720972806),(1279,84628386433217747979804692),(1280,3449175),(1281,1139543212446908600),(1282,981897982156111924),(1283,3449161),(1285,257520848017045989606123896840),(1286,257520848090832965900962103304),(1287,3137847),(1288,1819512527802261548),(1289,900803498021822473),(1290,15301853237),(1291,1031445275242733721),(1292,1135026966690889852),(1294,1031441426146336916),(1295,1139534414273249449),(1296,122113314206249756794478624),(1297,12987016787980898795549),(1298,1441221703438303264),(1299,1139543211372904617),(1300,101167217672253),(1301,9298172442926567202940),(1302,194072325898302),(1303,129757943210053),(1304,3514711),(1305,2810167),(1306,123615875086324775648419849),(1307,67706487118139072669188137),(1308,69825297047590),(1309,116558434115608),(1311,194067963543584),(1312,3579091739246321958944),(1313,12987016787981905764377),(1314,10330361346456203501573),(1315,3210048754887929675798),(1316,1616862092798517342),(1317,76473007604734096521314457),(1318,1261024939771871240),(1319,10330415394599735599109),(1320,257515709381291302889053274120),(1321,4686035974914767585309),(1322,15238595941778422620192),(1323,9335065932723052249140),(1324,1787965337157812228),(1325,10330613552982870114321),(1326,1441176622521909277),(1327,8117526769666905841817),(1328,812120101642940573180854870041),(1329,648587622084124745),(1330,981899631221940350),(1331,279807093712985204193264795680),(1332,138553766936661),(1333,141295700902000),(1334,15301853269),(1335,999920078253449373),(1336,8215069155850157857294708054753286),(1337,1157541659983642677),(1338,8276094662233603991441753449431069),(1339,101167217877140),(1340,14093884491596093415511),(1341,84628017435285879810891796),(1342,2695449),(1343,1481701871268823048),(1344,900799097895395409),(1345,851250152252686368),(1346,761166618121920597),(1347,756683907134595081),(1348,53171412006152339592386521243599503389),(1349,12987079838376353505309),(1350,1013429776953188478),(1351,1441220604396306461),(1352,10330424401798990340103),(1353,2287666498711490560008),(1354,2213825479221123923988),(1355,2287612455515962130452),(1357,262463237855234218180017823750),(1358,64382716314351885230456980),(1359,8215069157966257656968425051930630),(1360,10330505473189352775685),(1361,15301263413),(1362,60450976917650274733588505),(1363,119860593524838),(1364,1044961021926867077),(1365,1445673074249875464),(1366,2213825479221123923976),(1367,22065110033451151834423318),(1368,125358553669716),(1369,11274805288),(1370,29319919505397767626555414),(1371,84628017354219986402648089),(1372,138553766936629),(1373,92365487071272),(1374,716158662482231443),(1375,125356406186036),(1376,7859218307239346413620),(1377,279805582297442755326731616278),(1378,70125667463443971799810184),(1379,138552693194805),(1380,1950128463478710297),(1381,9297861642867715055701),(1382,125358553333813),(1383,9482765983353985802388),(1384,9335137999664684073136),(1385,69824827285535),(1386,14227783733),(1387,15089733919008555704326),(1388,8560262142083443753095),(1390,534845713462633787400818851856),(1391,210015244443679),(1392,14228103222),(1393,671105619348324376),(1394,815235655193903188),(1395,905316444572688532),(1397,116560313163828),(1398,1720444883154165815),(1399,123159530176565),(1400,127558718431395),(1401,16912465973),(1406,1860056470931300383),(1407,123159530414176),(1408,1441220603456757785),(1409,4058752127208505663561),(1410,1337586683192967176),(1411,279796513545776008663348224020),(1412,89464347903039054343880729),(1413,103367843513964111937658905),(1415,1139534415280120004),(1416,1085487370991116421),(1417,1720444884228038750),(1418,14130701413602044862537),(1419,77380587593332631719485585),(1420,314470321470415540720478142508),(1421,68010268698602296885616785),(1425,125906229469332),(1426,309517049676330112222436499502),(1427,314470925933311835585707646984),(1428,7969822201690503454853),(1429,77380587521266241387438240),(1430,7969822190145161560087),(1431,1153060607593242805),(1432,70124671222156655263531144),(1433,138549069316191),(1434,7969822190145161576581),(1435,9334881263145278742681),(1436,1860096054491144230),(1437,4649043425170081259545),(1438,846777897163235461),(1439,1153060609002873020),(1440,1080980467325198420),(1441,972894630655205529),(1442,15301656629),(1443,1080943083862237225),(1445,1157563651021733984),(1446,50779053851897528201060392),(1447,1135011021691650204),(1448,138549739823144),(1449,1445725306757038142),(1450,314470925933311828438882189343),(1451,111225344864155832655675433),(1452,10604437637),(1453,572004986129932319),(1454,586853704731496090487578239174),(1455,111225861386506744800010288),(1456,131951059410985),(1457,4685864840878377664543),(1458,11806488197315359408159),(1459,8301958157414907936913),(1460,65289853477490068022427795),(1461,972894627433619589),(1462,132506252288184),(1463,138548934582326),(1464,138548934918205),(1465,1135017067729715261),(1466,72846082625991811911721096),(1467,1134993975838171159),(1468,1720444882482872351),(1469,11843944670601511624745),(1470,139103321890973),(1471,99136086640987943144554504),(1472,77380587588826831726772405),(1473,1067478469435760772),(1474,14647012062339038109700),(1475,31133418946813199999639584),(1476,1585320401457250321),(1477,1720444883154198590),(1478,123314603042287727034376258),(1479,6641516992599805034512),(1480,1441214007192395808),(1481,1589827299619561545),(1482,15053034108739421585474),(1483,119688342092277903713206338),(1484,4685909895569302077472),(1486,1396149973036507155),(1487,279256165937053718),(1488,12987079838376621940768),(1489,65289669037080275546341511),(1490,990910679572979869),(1491,1139529467276206237),(1492,1139529467276402889),(1493,990910679572979845),(1494,14942159953224739758086),(1495,13208440776058035019846),(1496,119311306506264),(1497,1585335794821480477),(1498,117110136406169),(1499,10330505466592283009046),(1500,1396185707164459033),(1501,4685981958109129048105),(1502,176480139853886),(1503,120960776314901),(1504,210015244132399),(1505,1139534415078695060),(1506,15301525589),(1507,8560118005450527875111),(1508,31133049917337438513209366),(1509,1085491220154228769),(1510,210015244607582),(1511,981897982156013608),(1512,1026900988382969941),(1513,279805884528658940163006824456),(1514,108312969494662),(1516,1819512527668027438),(1518,1396146123605008409),(1519,1031441426146468004),(1520,72845418376549429549342860),(1521,8560262138234951237713),(1522,1335350),(1523,139103590490275),(1524,119860593524822),(1525,31434358922440823179313160),(1526,210560637960224),(1527,572008833883799584),(1529,227057674731575),(1530,12987016787982039588881),(1531,4685968442362444513312),(1532,9445872500151751557277),(1533,84628017489329076144701465),(1534,8560262138234817020038),(1536,227053312335894),(1537,49269114202120586403700761),(1538,8412688192242478907524),(1541,9335137996364537782321),(1544,756690507694317608),(1545,122408425186410819356295234),(1546,1265564827913945120),(1547,15301853309),(1549,176475777458198),(1550,15301845094),(1551,7859209291242790887558),(1552,13614134027244725207072),(1553,1026900988382969981),(1554,574473094970082794893887996036),(1555,1134987379439861861),(1556,154489907298359),(1558,70126147101307335622434980),(1559,72846340893919642727358599),(1560,8560262142083443769477),(1561,574473094970082798742581878982),(1563,31132127499066211769253910),(1565,972894630655205523),(1566,702640708921819161),(1567,238052790689830),(1568,314470019239010186554421731369),(1569,4685981958661636284457),(1570,125358553669732),(1572,2029358041783033126934),(1575,15302557822),(1576,72845455265533977341075596),(1578,15301845078),(1579,170431214968879),(1580,421967749342159459622661945971799740268548),(1581,981901280825409620),(1585,77379554463060768935116959),(1586,14966907014),(1587,65289410679069454651039877),(1588,6198822165229935296552),(1589,1139543212715417820),(1590,9335065929974743072916),(1592,1026929028479910053),(1593,119688342114800850189107244),(1594,3579091739247999451158),(1595,31133418946815949248471072),(1596,65288783476248604302254213),(1597,1860043277261791305),(1598,65288783381672462371586183),(1599,7969822189595405721735),(1600,14093884491596093440062),(1601,14093884491596093464607),(1608,227055460081686),(1610,1540282755446136857),(1612,1031445275444158665),(1613,1031448024491663561),(1614,314470925933311835585707712529),(1615,9482765992151152566436),(1617,77380144848956865694474416),(1618,197370860912702),(1619,4612122917624860639254),(1621,1540278906014588953),(1622,1139529467276009625),(1626,8818588621107931717828),(1628,9297920205609078169724),(1629,1139543212245287080),(1630,139104396026076),(1632,1441205211233648665),(1635,1585320401457348639),(1637,1441185968370745361),(1638,981897982155882520),(1639,139103322153108),(1641,1139543212245549256),(1642,12618036865012607426579),(1643,423386198426705951),(1645,108203546837467422882717769),(1646,1860034479021023257),(1650,6789194545579406041221),(1651,1441185969645789209),(1654,716156463525953590),(1655,9445872497402972487837),(1656,210015244632119),(1657,1013430876733087897),(1658,8117540287063193264261),(1661,64382716314351885700243604),(1662,4685981953160856805408),(1666,1720444884228038711),(1667,633893310161393813069164175510),(1668,77380144799411771899814089),(1670,1540282755445891091),(1671,1153060608667295957),(1674,1031443076219478164),(1676,1085469776657326242),(1677,77379554490089514531545245),(1678,1139543212447015076),(1679,238052790689814),(1683,572004985123160095),(1687,1540287703248609302),(1690,4685968444013389733913),(1691,1400689310684733502),(1693,188574767702047),(1694,117111143178393),(1695,188031454339094),(1696,72846340893919642593140872),(1697,596747854320938922644857962632),(1699,163286000001062),(1700,1396163716931960851),(1701,110628150043578852197384247),(1703,10603995231),(1704,8264857501485405077600),(1705,1080973868241920017),(1708,279256165937184790),(1710,1585320401457225760),(1711,4685981958111478079561),(1712,1157541660789178452),(1713,1080983215097413656),(1715,119302783664152),(1716,1026913079789002789),(1718,9298059812248247607377),(1719,38387564200851427920691238),(1721,14093884489946423287870),(1722,3468379729263694389268),(1726,45943867127310720910827544),(1727,103915929854108),(1729,119687567288493311217205314),(1732,4564091872696187459703615619661840),(1734,959370087072440473),(1736,7969822190145161552008),(1737,1396172513494884393),(1738,1616862092798517303),(1740,1860034478551121945),(1741,1540282755446136851),(1742,65288783476248604704972947),(1743,13826056343),(1748,1445712111543705673),(1749,77380144857960215047700649),(1751,4888516330822665503396764843049092),(1753,8302039248048468779060),(1754,76473450434699699634307231),(1760,1544804498760589406),(1762,38387564205356127059689510),(1764,31435871731111196889497625),(1765,436899747228737567),(1766,77380144799410672119316625),(1767,1139543212245196964),(1768,13577744987886713684072),(1773,68010047175517984443801735),(1774,1085495068646375608),(1775,1085491219751436457),(1777,55617266207344130883035289),(1779,138551887568968),(1780,70126147101307335622434985),(1785,108203546837467972772749385),(1786,9445759879369774923800),(1787,34155954870289456265691158),(1788,125359358738517),(1791,1441214009675595793),(1792,508960090515554321),(1797,4169459613798484394001),(1799,9445746397715199426713),(1800,1139536611148849264),(1803,128099816112182),(1804,1153047412178616473),(1805,76472860062306153809518644),(1807,128452537793668148296753200),(1809,77380144848956864553672879),(1816,6789212528637135880244),(1817,1044961021121699973),(1818,574473094970082794889727213639),(1819,981897982156275784),(1821,77380587593332631719747760),(1823,1008892084880678937),(1824,38387195238940657974698025),(1825,139104396026044),(1827,77379554481080115649912991),(1831,11474446833129337110590),(1832,69826572574774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743220 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb615b8b7b0691 0xdb21e9c4bb08bd 0xf4c1b288170fde 0x120c1a38339068a) (w 0xa3c278844f05e2 0x25d21a2c28f109a 0x21e41bf8ae70a22 0x2c8c2de845f1686)) (q (w 0xd1432e88330906 0xd221a3c44f051e 0x168c2a983390c32 0x234442683070446) (w 0x113c32e82f105c2 0x20cc34f8b4b056e 0xd1c40b84f1068a 0x6f466542f1851e))) (q (q (w 0xd1e2f48822868b 0xd261df83c90999 0x1d821b2c5650f15 0xdb60e981d1171e) (w 0x10761d185bf17ed 0x122c1ff83df1409 0x12944c2845e889b 0x206a233c44f0926)) (q (w 0xde41a9447192e6 0x122e19c85d886a7 0x162603281c717d5 0x145c21684ab1409) (w 0x162e01e8db31c1e 0x12e470d80910359 0x6b60ee847d0c4e 0x18ac0ee84830b15)))) (q (q (q (w 0x147421c89208b17 0x295c08845998a2e 0x16642c58823085a 0x1666241819b03ba) (w 0x208c2cc8e1b0221 0x6c088458b8b16 0x16662b28abe8223 0x2812088c1111049)) (q (w 0x148a2d6c43b085e 0x283c15145c78ace 0x20d469388248beb 0x1ff4111858b0f52) (w 0x162e415881b0b8e 0x17de41982f10881 0x37141a085810e59 0x20c42a982b7122a))) (q (q (w 0x88c416881d0b16 0x209441585c70ffa 0xd0640d88350672 0x154c3d484e31b89) (w 0x32ec2208831035a 0x209419c83411066 0x206c3fe8223106a 0xe420d6c5c71056)) (q (w 0x20821a0c96d06e6 0x12c41183411be6 0x1ff42418825105a 0x1a9c39386f9048a) (w 0x189c19c89150e5a 0x6b43158831106a 0x20841a08aea848b 0x20c424182450aa2))))) (q (q (q (q (w 0x6b431388330c56 0x20ca0d6c82b1036 0x329427642458bc6 0xe460d68abe8683) (w 0x20a41a384b90489 0x79c6e64245835a 0xe4422088328b03 0xf440a7845e8b17)) (q (w 0x17dc12284830b16 0x333a2c5c3911066 0x9140d684831282 0xe4441986270bee) (w 0x6b441483470b16 0x9162f182f0835b 0x96412b82c30431 0x35bc047821b03d6))) (q (q (w 0x1184656833906ea 0x22467d85711036 0x20d428f882b035a 0x67a1a3c47d1066) (w 0xce4620415f82be 0x6b441384d71036 0x2a720cfc8350b46 0x135c0cf87fd068e)) (q (w 0x67e0d68827106a 0x135c0cf879d1041 0x67e0d68827106a 0x135c1a3c3391add) (w 0x25bc4f18223106a 0x6b44138137033e 0xce41a0419f9056 0x72c4bf43918b46)))) (q (q (q (w 0x6c0cf82b7130a 0x6b441388330882 0xee22c5c96f0446 0xd3c02886ab1672) (w 0x10a456882a70356 0xc1c30984b1140a 0x1e1c2d081cb13d6 0x135c5d48cad1882)) (q (w 0x20c4312856b106a 0x39c413847d0b16 0x110428f81ad05fa 0x25bc111854f1066) (w 0x1ba43e140e790c6 0xfcc06f458b99ba 0xd3441940df92f6 0x371426b8824869b))) (q (q (w 0x209c19c88310aa6 0x17de4158223035a 0x32ec41280e71051 0x20d4419882b0bee) (w 0xbfc09b89e30ffa 0x17de5f986aa81cf 0x20ac3fe81391035 0xa3c413883509ae)) (q (w 0xd34411883301ce 0x186631289808bf3 0x186441885f91049 0x208c410883301ce) (w 0x195440d40e7869a 0x1ea441a882509c6 0x2484684885e8bf3 0x189c25c8ba91936)))))) (q (q (q (q (q (w 0xd3449c88231066 0x17e62fc819b1042 0x1f8c31ec3cb0ec1 0x20ac40d88350c9b) (w 0x208c0738833104a 0x19562fc8827069a 0x197611b896f0c79 0x67c10d8103017d)) (q (w 0x22447b8829068e 0x21c432e8d350ec2 0x209c26b86551062 0x206c412882b0bf2) (w 0xd3441180e70ae2 0x2fe41a88331042 0x20ac6af864d1061 0x20cc22080bf106a))) (q (q (w 0x1ff4720882a81cf 0x206c05f883501ce 0x13f416686e881cf 0x10f471d419f883e) (w 0x39e0738824869b 0x27aa087c003021d 0xce440d443d8446 0x10b421c8a048bf3)) (q (w 0x147c4aa84408c9b 0x20cc31380bf0736 0x327232ac0e7104e 0x144c2d6873b0576) (w 0x20c43ce84cf0306 0x110423a84b912d2 0x189c05f8835104a 0x209c0d687611066)))) (q (q (q (w 0x2fe32a882901ce 0x20aa073c1e50a39 0x110655f80bf817e 0x73c52d84251829) (w 0x195626b8704839f 0x296214dc29b09f9 0x133202bc05d00ae 0x23c0d4816b02ca)) (q (w 0x1dc058806b0fa2 0x2b61ef844d015a 0x208415d8c9d1055 0x16b421388310e76) (w 0x1d841ef8a050c9a 0x12ac57540b1835a 0x20d441280bf0162 0x12cc57540b1904e))) (q (q (w 0x113626b847082d7 0x2094238c6e9124a 0x5ac3c3464d89fa 0x104441a864d0396) (w 0x5ae05f80b10926 0x178c414837b07ed 0x11f40568153011e 0x13340ea84cb01fe)) (q (w 0xf7c05884f102d6 0x20d2056c0bf0c06 0x13f4058816b88e2 0x2c4249841103a6) (w 0x2b46e587a888e3 0x206c24984710e76 0x2b641280b10ec2 0x13f2226c44d1069))))) (q (q (q (q (w 0x2b40e8882502d6 0x2b605884930822 0x2afa058c3c51069 0x20a20b5c0ad1936) (w 0x15442a588211936 0x111c56086b688e3 0x16ec1e183c9015a 0xe7c05886be8787)) (q (w 0x5ac410882510da 0x11d422e835d0822 0x2b41e18471015a 0x37a058c0bf1046) (w 0x2b428b40df9742 0x40c5b540ad8a36 0xe7e08188d682d7 0xf0e3c389851349))) (q (q (w 0x331a1e4c599017d 0x29ba238c4dd145a 0x2c08744cb8966 0x43e5c286ca8017) (w 0x14b22cccb970c45 0x79428a44018802 0x197619c88fe8c9b 0x27d233dc3390fd5)) (q (w 0xbf43bd45578aae 0x10dc3254683902e 0x1db406c87928c97 0x1b3640188e08d7f) (w 0x674379815d0195 0x103c098809b0142 0x150c2d083850602 0x1a9437f867109da)))) (q (q (q (w 0xcdc5ee81190d46 0x140c0d881df0f7e 0x12dc2558a190a1e 0x205c2a7884d0446) (w 0x25d434f877b11a2 0x2392098c5110a1a 0x22b409082f30672 0xad41208681120a)) (q (w 0x1d4c030854f0446 0x205c34f81310ef6 0x23442868975109a 0xd62098c3610a22) (w 0x1c620aec5311552 0x574108819d802a 0xd860b087f282bb 0x103e0338aab1721))) (q (q (w 0x672276c4e317ed 0x1db207ac0f5020e 0x22b2083c76b0036 0x40c1e3450d8bce) (w 0x12dc5e7450f81e6 0xad40d946718956 0xc4c1e187a88367 0x10d41dd46cf8632)) (q (w 0x13d452c46e186de 0x24f439b4705948a 0x3b40a182f28e33 0x3b632b8b8514b2) (w 0x38420a1c121148d 0x14cc1b0416182c2 0x195e3ae83608a67 0x292a38fc4b911d9))))))) (q (q (q (q (q (q (w 0x12dc491473197ce 0x1d7631389708e6f 0x14fa3bbc47312d9 0x11e41b2453f88ea) (w 0x5860b0832086cb 0x2982190c5770b19 0x15446f945778aaa 0x16c62bc85b08b1b)) (q (w 0xf123c5c5f30f35 0x41413643c58aa2 0x85e1c3821684db 0x9ea013c555004d) (w 0xf543eb427b856a 0x1c6609b87188f37 0xee20b3c40302cd 0x1efa240c0890902))) (q (q (w 0x139413f47ad95a6 0x2734142427f895e 0x1f0e004819c8f77 0x224a3e4c261169d) (w 0x192a3e8c8a30036 0x10ec71b464b812a 0x179443d47d5885e 0x179c410869f0faf)) (q (w 0x21ec00d888b0c56 0x377c315869f10fa 0x9b23f5c2fb0906 0x12c2e3887b10f2) (w 0x18042a4887d110a 0x171e41082fb0906 0x1fce442804b10f9 0x15242a58de91101)))) (q (q (q (w 0x222417d887b0fe6 0x1fce41088830c56 0x1fcc0828b2313ad 0x1fce41086271116) (w 0x2dcc41d848b1105 0x2234241810507a6 0x222440282b70c4e 0x222c3f987d70c56)) (q (w 0x11b23f9c8210c4e 0x19ec44447f58672 0x201444182230fd6 0x18042e3883b0a92) (w 0x120c17d888d0fe6 0x2fb467845c79042 0x117a3f5c1c30672 0x71c66547f381ee))) (q (q (w 0x1fee00d8de6838f 0x1dca3fec5e31085 0x1ee4656830708a2 0x2a9c272861311a6) (w 0x11d426087c70a2e 0x229400d88950c4e 0x200e0c5875c88a3 0x11d41ee8451199e)) (q (w 0x1146452801b112a 0x189c22888030a39 0x6c44a84750982 0x225423a845f114a) (w 0x114626088a50036 0x200e0e888e71485 0xe92276c33d09d9 0x6420ccc3a70332))))) (q (q (q (q (w 0x4e4468419189ca 0x10e41d3c8e1074b 0x1f1c2678a1911ca 0x1404644398a2e) (w 0x143c0d4815302e2 0x100c2178d070152 0x10e427f83df1432 0x1fdc0ee81911456)) (q (w 0x1a0c17e884d0906 0xe9a002c2f1026e 0x18d445640a98456 0x1a945188d3e82e3) (w 0x5c63bd81710242 0x152c463859b0c61 0x251c4688b4b150a 0x205c27888d908fe))) (q (q (w 0x231c36f86308353 0x2a14445889d0a9a 0x236444e81a911a2 0x27120d4c8ad102e) (w 0x1cb467843a78672 0x168c42684039592 0x1dec47088d111ca 0x6a423a82f11bbe)) (q (w 0x28920d4c8ad102e 0x50221cc1cd0576 0x227425d8475177e 0x20cc5cf8bfb0fde) (w 0x22b4341812105f2 0x13fe40b81a9109a 0x10ec21784cb1431 0x6c423a84bb0a2a)))) (q (q (q (w 0x70c3d081b90f7e 0x1aac21c875309fe 0x18d43528667120a 0xce445682fd02e2) (w 0x205c0d48683109a 0x6a417c8833158e 0x346a265c8e5102e 0x2c2c3d087bf0976)) (q (w 0x91c5ef44ff9792 0x342409888c70d9a 0x28c427f888b0d8a 0x23440b886350d4a) (w 0xbf444e847511ca 0x22b409082f91066 0x2d2c0d4884d0d06 0x205c26588e109e2))) (q (q (w 0x6a417c88330bda 0x19c4954131902e 0x1eb44724171866e 0xbec0548a688353) (w 0x23942678131017e 0x1472054c5ed0906 0xb5c0a485f3000a 0x17ac463837906a6)) (q (w 0xbc425b82fb1066 0x139c50c80a9113a 0x120c0d481dd09ca 0xc1c43980b8800b) (w 0x2d9c25f8197034e 0x1d4c3d0843b012a 0x6c40e681c31432 0x51427284e7019a)))))) (q (q (q (q (q (w 0x1aac32f87bf14f6 0x4840338cdd02e2 0x239419c80050ef6 0x26ac46840058262) (w 0x23420a4c77b0153 0xc1c6ac4171964e 0xad40328170832f 0x23841158a6882e3)) (q (w 0x2274241813102e2 0x3674379417185e2 0x31e456987bf18fe 0x23940b8875303ce) (w 0x4c20d3c48305f6 0x10b447040a98152 0x151425b85a31432 0x1bfc0c88e0f0a2e))) (q (q (w 0x364c3df86a303ba 0x88c2aa83890686 0x4c411b85f311a2 0x22740a48339000a) (w 0x69c31840058262 0x522054c0a90ef6 0x2a444e800505e2 0x120c0a440058262)) (q (w 0x18c2002c131000a 0x12dc28e40a985f6 0x22740c88a2b1432 0x7742418c630152) (w 0x222c002884c8153 0x69e47288ad0293 0x23940d4c0051115 0x319c3794343915a)))) (q (q (q (w 0x24dc2f5812f017e 0x38641d888c71b22 0x120c1a180a90c02 0x22721a9c84d03ba) (w 0x139c50c84b70c62 0xd4c28e8e0f09ca 0x207a1d8c48303ba 0x2343798e1901e2)) (q (w 0x12fc03981a8897f 0x22b44728131046e 0xec40ee8b29109a 0x4bc37941a98906) (w 0x2ca40d48d91126e 0x6a60ee84830762 0x22b447280a90291 0x21463283b48153))) (q (q (w 0x6a463f81a71c32 0xd4c707851d0152 0x23d2054c48303ba 0x2ccc3df884d16ee) (w 0x2a447288ad0293 0x222c0b887528153 0x1bcc039806b115a 0x5640aa8b3501e2)) (q (w 0x2fc17d88e50906 0x213459983a482e3 0x13c45a58131025e 0x4e20d3c0a911ca) (w 0x1bcc468812d1666 0x2d2c241813118ce 0x69c05488e509e2 0x1445641a785f6))))) (q (q (q (q (w 0x213447281a71116 0x306c1a24005817e 0x213409888e5067a 0x7740f387bf0ea6) (w 0x162f68113000a 0x23440d3c5531885 0x1aac57e88ac8353 0x6c40ee834f0f7e)) (q (w 0xce40988b4b056e 0x2a447284f1109a 0x1600285ed02e2 0x1444e85f305e1) (w 0x6a409840058152 0xf9461940a991ca 0x73448841718766 0x2f2c0a241a980c2))) (q (q (w 0xee42358051099e 0x1a941c286671462 0x88c09082f30286 0x239446888ad0672) (w 0x2a4470856b087e 0x143bd813108fe 0x1ae40cc40058686 0x4c62a98b5e8153)) (q (w 0x1242002c0051099 0x326a0b4c169095e 0x1bd452a41998956 0x2772178c65f0cd2) (w 0x1974545875313de 0x1cb439586b512ce 0x14dc4458621090a 0xbec46888530aaa)))) (q (q (q (w 0x7c4569877b0226 0x22ec26b875b0672 0x239440b8631000a 0x1d6c4724343909a) (w 0x1b921a2c0051176 0x72c5cc435380fe 0x1445d80fd0f42 0xec615a8bea874b)) (q (w 0x5543a980510362 0xe921dac9db02ae 0xed41d2c0fd1596 0x22ec24288e50672) (w 0x23441118343000a 0xd143bd82fb102e 0xed65bb81130c62 0xed444583890a75))) (q (q (w 0x205c46882230686 0xd0c0f888e48687 0x23921a1c0051176 0x22ec1a183b589ae) (w 0x222a1a1c84d000a 0xe92248c8d11abe 0x1d6c3bd833909ae 0x17b405f88e5109a)) (q (w 0x29a21d2c0051176 0x2fc17c83a510b6 0x176a1a1c3430bda 0x16e40f584430592) (w 0x33ec2cf834904fa 0x9b42de89430a8e 0x2ed43e482070416 0x142b6885b05c2)))))))) (q (q (q (q (q (q (q (w 0x20e21d2c2f708fa 0x9ac47244af8c5a 0xe9447084af1116 0x1445d88d10396) (w 0xbdc3d08343113a 0x319c02186f2874b 0x1bca257c47b16d2 0x33ca035c07700d6)) (q (w 0x1445d40778956 0x56c1468cb8897f 0x132e08282f719f6 0x13641ae890111a1) (w 0x9f44568c3b0f7e 0x1440b5888b0de6 0x10c0ad84af0226 0x205c25f810502aa))) (q (q (w 0xd4a257c2fb0996 0x4140ab8a9d16d2 0x1aa265c2fb06a7 0xd2c3a983071342) (w 0x22b2035c4bf11fe 0xcdc03586ab0e1a 0x205c3df84af0362 0x1ae08282fb02ae)) (q (w 0xbdc1468cb902ad 0x1ac42644ff820a 0xd2a035c4cb09fe 0x44c0828c1b1452) (w 0x52c3df81b1066e 0x1ae42684af00d6 0x26dc05586510139 0x1bd435a865311fe)))) (q (q (q (w 0xad455a84fb0716 0x35b41da8065042e 0x1d4c3d088d91116 0x66c0d884bf125e) (w 0x213413e811303b6 0x41445683a5102e 0x276257806b03aa 0x222c4688e4111c9)) (q (w 0x205c04e84bf06a6 0x1ac0ea8105074a 0x22b442682fb095e 0xd0c456406b88fa) (w 0x1ae035809d913a 0x23c2055c2b51221 0x17941a1414b80ce 0x50451a814684fb))) (q (q (w 0xef45c687ce86a7 0xe9641784d509a2 0x208a1dac5e3017d 0x12be249849d14be) (w 0x132e40d89ab1055 0x154c27fc22308d9 0x38c45b6882b10e2 0x206c19c875b104e)) (q (w 0x208409b823705fe 0x2e7a265c8350996 0x18fc1d2450f861a 0x1acc113853792ce) (w 0x4841568cc105d6 0x14dc359422783a2 0x179407645378242 0x1a9c33484a7002e))))) (q (q (q (q (w 0x1a4c18c83a50dea 0x143c434834b0d1a 0x206c113812103a2 0x3b6416881d017e) (w 0x1aac357823b0a6d 0x207441681d101da 0x3b640d8121017e 0x50a113c12106d1)) (q (w 0x4840a280370072 0x129a01bc1211212 0x1a41178cd51466 0x1a34327867d14b2) (w 0x1aac1a782bb055a 0x514287881d1802 0x20b401b8909002e 0xc5c40d81210996))) (q (q (w 0x11d41e94039817e 0xab434880d31046 0x245c18b803905d6 0x504066850f103a) (w 0x209c41680371212 0x206c09080bf01da 0xde40d8121173e 0x14542d680b11055)) (q (w 0xe622784750976 0x20d401c84cf0e9d 0x1cec3c381111046 0xdc0d881cd0386) (w 0xde40d80ed104e 0x1d8201cc1111045 0x20d201bc1ad006e 0x1fc201bc0370bf2)))) (q (q (q (w 0x245c48c40698846 0x1ea405681d90362 0x4843a78ad3099e 0x2fc23a881b106a) (w 0x20c431581ad0ec2 0xb0201bc039006e 0xdc41240ad858e 0x2c619e8470806f)) (q (w 0x34e39686b50cb9 0x3b611181bf1891 0xdc413839d1049 0x1acc4b38a548287) (w 0x7ec2ba41ad8d56 0xf0c36787ec83f7 0x1cb43d481130d6a 0xce45768ad30bba))) (q (q (w 0x2fc40d883509ae 0x209402881430ec2 0x8be0888037104e 0x72c18c84a50de1) (w 0x20ac43681ba8477 0x8bc4128037104e 0x50c4f1876112de 0xdcc01c41bb8736)) (q (w 0x1aa41b687da8583 0x270c1e484af09fa 0x90434489670d02 0x8bc15b89e30446) (w 0x6ec410882b0aa6 0x25bc05f8037104e 0xeea117c1430ec2 0x8bc2088425171e)))))) (q (q (q (q (q (w 0x6ec41083c90582 0xdc41383b51052 0x35020ddc1430ec2 0x1974160873b171e) (w 0x20d4576872d0d6a 0x278c4128037104e 0x1d844b788210792 0x34c576422f8286)) (q (w 0x2fc1178abe81a7 0x6ee3c381bb1062 0x25bc4128037146d 0x6ec0a189e30ec2) (w 0x6c404781548377 0x11c45cc837b0f52 0x135c19c846708c2 0x208c4c288351036))) (q (q (w 0x209c0dd84410222 0x1d8441280bf006e 0x135c5d9408f8286 0x1134395883512ce) (w 0x209401b8827017e 0xce43f6408f811e 0x23c23e8038817f 0x104c1c38a0c8073)) (q (w 0x4462688964811f 0x20ac41280390c79 0xdc413881b106a 0xe620984fa806f) (w 0x19320a1c0450469 0x2445f441bb8976 0x12f45f4422f9656 0xce427f42c1895a)))) (q (q (q (w 0x9646e883b8858f 0x15045d7821b070a 0x15c439486ff0e26 0xce41a088090112) (w 0xda1a0c54b0b46 0x116417343698bd6 0x118c23c837e86db 0x7445cf437b88be)) (q (w 0x5360a6816a870f 0x6721cec07318f9 0xed61ce83a5825a 0x42608480f70339) (w 0x9c4632804710c1 0x13940b44271887e 0xf0e1ca83b282d3 0x1dea1e4c3eb0b3d))) (q (q (w 0x179c01b43eb80d6 0x1eaa220c2f90847 0x2b84426444d89b2 0x118e2f6803688b3) (w 0x11c64ec8bd90c11 0x12253c5e51135 0x6c45044ad8846 0x12f62f384be895f)) (q (w 0x12265c5e50009 0x179444744ff8bce 0x14ee609825c8a6f 0x521b4c2f906d1) (w 0x1c1200accf50fe6 0xb4417f45459a1a 0x9f600d827c85ff 0x201a2bac3170d25))))) (q (q (q (q (w 0x178c3cb45ad8bca 0x17e62f1880c8b7b 0x18263c8801b0f25 0x1e5a318c5eb1145) (w 0x178c40b463d8bd6 0xee01d80368c7f 0x205a326c47d08bd 0x1794558464f8bca)) (q (w 0x39e26080e68ca3 0x2442329c0f905c9 0xc64207467d80c2 0x9e41a8440f8386) (w 0x199c48786b30c0e 0x143a13cc3170cc2 0xe940aa450f8662 0x169e15d85a6874b))) (q (q (w 0xe2e093838b08dd 0x1a9c1a78bc713d1 0xce427e86f50d6a 0x181e4928cf0869f) (w 0x1472257c4af1121 0x2cf2348c4b912be 0x31e40ad8b61032e 0x4b4097819d0202)) (q (w 0x31e41d241978226 0x8e21d2c1db18fe 0x7bc4494239883e 0x131c3c946a38036) (w 0xc6e090831a8d73 0x205a366c3190fd5 0x178c46246cf9822 0x1bc626b891c8dcb)))) (q (q (q (w 0x2c02366c6cd0f25 0xc643c946ff856e 0x2d414180988e53 0x3c3e140998176) (w 0xa0e0e18a52816b 0x1cee09081d107ad 0x228a3a9cdf91121 0x4c05a47618402)) (q (w 0x1e1e2f2809c816b 0x2e7a08cc1191499 0x1ea609081c30632 0xbaa3d6cd530ea1) (w 0x126463a47c3854e 0x5dc0a047cf89a2 0x1fbe35587db8cbe 0x21f23f9c75b111d))) (q (q (w 0x2076447881b88f2 0x1aaa37bc6f709ed 0x17b440e46078c0e 0x12c426180b4903f) (w 0x10ce21980b49043 0x179c2e38c950ed1 0x2c4c3938a011076 0x133c4418889111a)) (q (w 0x209617c80369047 0x108a411c82310f9 0x208c3fe88278b36 0x1c046cf4829800a) (w 0x319c4a184810d82 0x166c23f85710112 0x3254366448185f2 0x1c9c50085a313be))))))) (q (q (q (q (q (q (w 0x14242408c1d12e6 0x25d42cd85070a02 0x208c23f84cf095a 0x2322256c829000a) (w 0x208c25685e3104e 0x12043bc44ad800a 0x14042848ce70a0e 0x1ad42f3803712ea)) (q (w 0xce44b983190e5a 0x20a425688e30f3e 0x14267882308fe 0xdc2cd87fc8903) (w 0x12b641d800509fe 0xfa601b83e90b8d 0x23243b8874f1145 0xdc1f4859b0bc6))) (q (q (w 0xf542c343e9899e 0xfa21eac5c30b96 0x120400284ad0bce 0x11d425d8ba487d3) (w 0x21ec3fd887c895b 0x12042f38037095a 0x21f21f4c00507d2 0x1206147887b0036)) (q (w 0x1cb4353863510f9 0x20ec3b483390c42 0x22342d1848105fa 0xfa426788831112) (w 0x77c273822e8a0f 0x10e45dc87470f66 0x188439686b50d4e 0x229441f83390b46)))) (q (q (q (w 0x133c45588af0eda 0x326c5d4885e845f 0x393c31a45098972 0x1dac44f85878672) (w 0x142444d883d112a 0x11fc496822f0036 0x133c1f486270a0e 0x36ac27385b8845f)) (q (w 0x2dd4043824d03d2 0x62c0058d7f18ca 0x12e422f86130fbe 0x21842c9838283d3) (w 0xc03a8c6b12a2 0x101413883990a06 0x15b41fd81e910d6 0x18ac23f897516da))) (q (q (w 0x18ac4ba803709fe 0x108a0f4c22f08fe 0x167c651424d92ea 0xa144e5829f04c2) (w 0x20ea138c43f1866 0x2234267887d0e9e 0x8bc0f483fb0ed2 0x8be17c846283d3)) (q (w 0x6c1f4c7d70009 0x101623a887d10f6 0xbf42e3848109fd 0x8bc24083e888c7) (w 0x1aac21c422f90f6 0x18d421689051112 0x1f5443e8e370e86 0x12e40c1851307ba))))) (q (q (q (q (w 0x20ec22084bf0c4e 0x101444681e909e2 0x2dcc67343e9845e 0x1cb435a84ad0f1e) (w 0x22242d18cf10672 0xa3c44184051bbe 0x20ec446822f07d2 0xfa414780050846)) (q (w 0x118c3b4422f845e 0x1444428422f845e 0x37d42f380371286 0x8bc2f1847f0ee2) (w 0x33321f4c22f104e 0x60c29187371236 0xfa425f86270972 0x11fc2b881e909e2))) (q (q (w 0x148c08343e9845e 0x166c32844058c4e 0x8bc00284ff006e 0x120615d8b6488c7) (w 0x15c41f4840508c5 0x287c26543e9845e 0x118e255845c880b 0xdc025859b08a5)) (q (w 0x8bc46e88d30bda 0x118c44f88af0097 0x21841dd88e3151a 0x114e117847f0ae2) (w 0x238c01b82f91bbd 0x12e457804b0bda 0x118e117847f113e 0x178c25f862712ed)))) (q (q (q (w 0x60a256c47f09e2 0x178c00241838c4e 0x11fc54681830997 0x118c1b988c9095a) (w 0x114e11781e908a6 0x12e117847f0095 0x118e17c80f905c5 0x17ac25c8c9b1191)) (q (w 0x118c01b85e7097e 0x1c2c025889f0046 0x13c4229808100ea 0x27444c9404b845e) (w 0xbe42024453867a 0x101611785ed006e 0x166c50f84cb1125 0x100c41e44ad85f2))) (q (q (w 0xce426f44039682 0x122418889d489bf 0xce409084df097e 0x10fc0d88513107a) (w 0xdc201862b0d8a 0x223c23f84f1095a 0xfa411781e9080a 0xb3c12c44038096)) (q (w 0x1f241438099046a 0x118417084630756 0xbe443c8c1f078e 0x180c23f85710846) (w 0xe5421384bb06c2 0x12ac05a8409045e 0x93204cc403096e 0x8bc23f80990a22)))))) (q (q (q (q (q (w 0x8d60e18c3c8133 0x44c3fe82cf9232 0x29dc18381890196 0x179c01b82f91342) (w 0x21c03a845b078e 0xee41d983651862 0x2641b086030ae2 0x12dc25580b5084e)) (q (w 0x12c1f4847f0976 0x1b9204cc22f0806 0xd2c3558925122a 0x8d2065cc1d0672) (w 0x16f20c4c1b10ff2 0x1ff40c480cb0632 0x108a065cc9b08fe 0xfa404c80cb174a))) (q (q (w 0x8bc201847f0096 0x18ac126404b83d2 0x12e117847f0096 0x1cdc48d8d090169) (w 0x12fc31384b90306 0x7a427884030096 0x4a2025c22f08fe 0x179c4c840998446)) (q (w 0x4a64038a1d0197 0x2c2a0c4c1b90f4d 0x7a6402880f1a76 0xda117c4c719e9) (w 0x363401b42358d3e 0xbe62588934849b 0x1d7a1b0cc9910bd 0xd96066899113fe)))) (q (q (q (w 0x14541aac2b106a9 0x12ec07f895306f2 0x1ce43c2875f05ae 0x6c40de81b50372) (w 0xda0dcc8071016 0x1b3c18982d78216 0x168c40743958c06 0x1ffa1d5c819102a)) (q (w 0x2024357866313fe 0x1bd426a889887d3 0x1f3c3348279133e 0x1ffc090833106ca) (w 0xfa41a58351052a 0x1d7c3c28469094a 0x3341ca89910216 0x113c40488111002))) (q (q (w 0x4843ff4279806e 0x44624b8110852b 0x1ffa1b2c4d50071 0x9f440443e99b96) (w 0x3f607e80368807 0x32e40b864f0195 0x5fc27e83d904f1 0xe540e884a50bce)) (q (w 0x19b40668403100e 0x1e1433486f50cc2 0x201c2f380370216 0xa540a0410b8806) (w 0x74406688090216 0x32e40b80cb0ebe 0x42e4078c771009 0x17e213cc49d07d1))))) (q (q (q (q (w 0x1934249810b0252 0x9e440384d9037e 0x12944a287fe8217 0x2004085875f018e) (w 0x31e3d385e7037e 0x42e55d874f0ffd 0x19343af88091032 0x127440384930196)) (q (w 0xf2c40c4129902e 0x55463c8c6884f3 0x11f45a8803712de 0x205c0658809018e) (w 0x1d7c0e987390362 0xf6640b85ad03a2 0x56c0aa816b18d1 0x11f42f3816b92de))) (q (q (w 0x5cc403819b1352 0x202455d8c7487d3 0x100c1f4875f052a 0x205c0658809018e) (w 0x1fb2063c3d90252 0x206455d8ab3177a 0x31e06386cf0f0a 0x26c404a8c510c81)) (q (w 0x18a46da827f18b6 0x12240ef87d9088a 0x10ec24340cb82e6 0x133c3ce88948253) (w 0x227c43d888f1136 0x12240ef86270a32 0x32e23f80cb02e6 0x141413fca6f0251)))) (q (q (q (w 0x32e0b984890196 0x1394094862701cd 0x9fc28a40e78196 0x77c0b984890196) (w 0x81c01b40cb81ce 0x81e17d803681cf 0xda13fc2df006d 0xb8401b42df85c6)) (q (w 0x416082803685c3 0xda171c2e5006d 0x23cc01b42e585ce 0x3c6078803685cf) (w 0xda07cc0f9006d 0xb6401b41018202 0x436086803685b3 0xda16dc2db006d))) (q (q (w 0x82c01b42f785ee 0xbee18e80368417 0xda18ec31f006d 0x84401b420d841a) (w 0x84e16882128423 0xda10cc2d10431 0xc9c01b42dd85ba 0xc961928036863f)) (q (w 0xda193c943006d 0xc8c01b43d98c66 0xfa65a180368647 0xda201ca77006d) (w 0x2ca401b4405916e 0x108e5d380368813 0xda243cb81006d 0xa8401b44979262))))))))) (q (q (q (q (q (q (q (q (w 0x12764a480368543 0xda255cc67006d 0x2b9401b44ad96fa 0x139643c803689bf) (w 0xda27fc86f006d 0x24a401b45038a8e 0x141e2e280368a0b 0xda288c68f006d)) (q (w 0x26d401b4519976a 0xa3614680368a47 0xda2a3c2d11b5d 0x378c01b459b8e62) (w 0x16f661680368b3f 0xda2e1cb37006d 0x26e401b45c58dbe 0x17e64e780368b97))) (q (q (w 0xda310c2d11975 0x36c01b46339c66 0x15602a803681b7 0xda320cb31006d) (w 0x123c01b464f965e 0x19861688836891f 0xda2fec5fd006d 0xbbc01b426d84da)) (q (w 0x1a3e69e803685df 0xda34fcc3b006d 0x57401b46c19342 0x3d607a803682bb) (w 0xda005c2d10015 0x1ac01b407780ee 0xb461f5803680d7 0xda1f5c59d006d)))) (q (q (q (w 0x194c01b436d86da 0x65e0cb80368b3b 0xda1d2c3a5006d 0x2e9401b46539756) (w 0xde23180368d9b 0x5540ac807307d5 0x118e53f8b7e87d7 0x12341238ac51041)) (q (w 0x15941b98bdf0d6e 0x8a415689e6891b 0x18042468ad48dbf 0x207c45185650b76) (w 0x123643e85e7115a 0x17ac24681a71011 0x1b963c58600891b 0x133c208895b1901))) (q (q (w 0x1cc62d185170a3a 0x62c39bc7eb0f25 0xc1c307857f0e62 0x168c667875d08ea) (w 0x179c45684b90672 0x189c4508ad50aa2 0x1cc62f388ad1142 0x37402e836308c5)) (q (w 0x2e7419f8c59133e 0x136c2a88905124a 0x168c20f83a309a6 0x17042248b9481bb) (w 0x1ba4387834b1486 0xacc26d80dd0d56 0x74436f80c50746 0x107c19c85a30aa2))))) (q (q (q (q (w 0x1ec400d87b281bb 0xd8e15b8c36867f 0x118e44a801b1149 0xb8a213c4270865) (w 0x11c0ae443385f6 0x11e34f83b30776 0x15d20aec47707a5 0x198c2a2430d861a)) (q (w 0x134e35586af11fa 0x134c3f68a5d1185 0x135c0e586bb0d96 0x5ba269c4a30932) (w 0x1a3427a8a59175a 0x276452283331186 0x6b417887ed14ba 0x6b626b81cb09a6))) (q (q (w 0x3412178c0cf02dd 0xad40d544d390ae 0x21ec46f86a28357 0x81c4478b6d0456) (w 0x13d61fd88070906 0x15161fd86211599 0x13d43818c3f113d 0xfec40382230a8a)) (q (w 0x40417b82e489eb 0xed426f81548203 0xd0a1dac4ab073a 0x33416f43438036) (w 0x564077867e8a8b 0xc445cf457582aa 0x249448a88a48cff 0x1b2e19c834b0d56)))) (q (q (q (w 0x9a44a882191a85 0x22ac3128cef04c2 0x7444f5821b0d96 0x22bc03a89f10eda) (w 0x92c263822f0e3a 0x20fc02588a10fba 0x8be447839b103a 0x1184015828b0425)) (q (w 0x22b2134c5310a5a 0x118618983110d72 0x1ae62b08b110775 0x223a365c20705bd) (w 0x81c4518bc5048a 0x19ec45742458c62 0x1f9c455898d0dbf 0x20fc11184830456))) (q (q (w 0x154c36f478b914a 0x202411186211156 0x1e2c103850d114a 0x20fa36fc809107e) (w 0x22ac2a985a3058e 0x202436f862b115e 0xf6236fc245114a 0xf662f385050d7a)) (q (w 0x159c3008627115a 0x120c12286df05fa 0xf6630183d8848b 0x3152282c5e51acd) (w 0x14a436543d987b2 0x2ec4082893f0a53 0x14dc36fc92d026e 0x2f121ecc3d90bce)))))) (q (q (q (q (q (w 0x289c227848519a6 0xce40cf478b85fa 0x72c3eac8af033f 0x8345e247d7914a) (w 0x1f5c3ecc7930b86 0x1e2c45582fd1366 0x5523fcc2451142 0xc7c07e82e713a6)) (q (w 0x67c3c981b1037e 0x91445088a50fae 0x1fe4457878b1156 0x166c451419f85fa) (w 0x67e0cf887d0bd2 0x22840cf849f0fb1 0x22b42f682fd048a 0x40c38e419f87b2))) (q (q (w 0x76c63f8d9102b6 0x74c06242e78106 0x44c2ba40c58576 0x1cb43c98d1f03c2) (w 0xb9c3d98c830e0e 0x91445080c50e8e 0xbf445785a30672 0x22b43f188ab0aa2)) (q (w 0x83460240c5914a 0xaf409a8b5907de 0xa3435e815705ce 0x182c0804135820a) (w 0x66c4e9820b0ca6 0x56c0ab813503d6 0x1b7c14680550d7a 0xe6c06285cb020a)))) (q (q (q (w 0x359c44782450fba 0x22b417e8137033e 0xd04451405587b2 0x15443e857111ee) (w 0x359c3f188ab115e 0xf64456819f111e 0x15617e88a5026e 0x2d6459a40c5907e)) (q (w 0x334c5d886008203 0x197209ac6250abe 0x88c12288a10d42 0x67e45280c51012) (w 0x1d9411a81350ec1 0x1c1c45582070c4a 0x1d1c0f087930272 0x20244528137033e))) (q (q (w 0x91445084dd018a 0xae411841eb907e 0x22b40f588ae851b 0x1d1c0f0872883d7) (w 0x1cb435a865d13d6 0x22bc41f8223121a 0x91445088a503d6 0x7ae0d880c51012)) (q (w 0x76c3a3819f107d 0x67e45781eb0f66 0x22ac2f586211145 0x20fc11188af0cf6) (w 0x14340628809114a 0x228c310850c83d7 0x7ac2a9854f1156 0x7ae0628809114a))))) (q (q (q (q (w 0x1fb44ec8a5d0459 0x8d4100422d8396 0x4dc09a80c51146 0x18940f582070eca) (w 0x1e9209ac8ab115a 0x2f8421880a70b6e 0x2341cb8be9015a 0xc8c262818f029a)) (q (w 0x5540ad804305f6 0x359c12682b108be 0x91409b87dd111e 0x3f4103819f018a) (w 0x4d445581eb0bca 0x10f441f40438736 0x1e4c39481cb115e 0x91445088a50086))) (q (q (w 0x10e09a80c51012 0xcf4486822306bd 0x22bc08989d3107e 0x21f44d983eb0956) (w 0x91445088a50086 0x81c0cf80c51012 0x3b441f404383d6 0xfac255811313a6)) (q (w 0x67c452887d1366 0x91445081eb040e 0x3144048043056e 0x274c0df82ea811b) (w 0x72c3c940a78226 0x55402880fd17d6 0x7ac103819f02b2 0xadc12288a10aa6)))) (q (q (q (w 0x229440482230086 0x40405340ed818a 0x81c0cf80ed032e 0x91445085bb03d6) (w 0x20241118043056e 0x29e062883f114a 0x20fc0538339115d 0x2292053c1370a0a)) (q (w 0x228441f80430faa 0xb82046c08d048a 0x232076c31f01fa 0x91445081cb093e) (w 0x24144f488ae811b 0x170c0fb80990d02 0x22b402181eb040e 0x22944048223014e))) (q (q (w 0x932021c0c5107e 0x359c11a8105159e 0x10c3c9808d111e 0x7ac10380a7115a) (w 0xc9a021c0c5026e 0x1912046c4770972 0x30842e440a78932 0xbaa062c5a309ae)) (q (w 0x2e8a080c223024a 0x208433b41358856 0xf7c1b983ad07fa 0x15941db4197942e) (w 0x219c0ce8073032e 0x65e1b9847b0512 0x1cc0cb85650775 0xa241b98867033a))))))) (q (q (q (q (q (q (w 0x1cc1ad419788f6 0x19820cfc3bb0766 0x195c1ad83b70112 0xa241b983e910ce) (w 0x7ae0cb856108f6 0x24b417e85d50a8d 0x67c1f482690412 0x13432b88670512)) (q (w 0x158423d8073076e 0x65e0f58373032e 0x67e266858f0801 0x27dc2e882471071) (w 0x22c1b9856112c6 0xecc2218d150042 0x15840cb8373076e 0x146c05785de83d7))) (q (q (w 0x860108d148413 0xdcc1cd804b04d1 0x18942eb42698ac2 0x101c13483490b1e) (w 0x7ac5fe8399075e 0x34520f5c56106e6 0x11740cb81eb0016 0x10a41e1400b86e6)) (q (w 0x91c4c041eb801e 0x14b422185d10116 0xd6c1db83b313ee 0x65c32b8d1501ee) (w 0x326426284b303d6 0x3de1b985610016 0x12cc07b80210d71 0x2e1b9800b1932)))) (q (q (q (w 0x8600582d71a29 0xecc22e843f033d 0x195c1ad83c1078e 0xdcc005869f0ac2) (w 0x10d456c40218042 0xdcc01080f783d6 0x862b0800b0c66 0x67e30b831b107d)) (q (w 0x14b416d85d11301 0xf3468a8ad913ee 0x2c34f86330042 0x2e2b083730cae) (w 0x1012010c3cb11a1 0x2a0f5c60b1c46 0x16dc2ed400b88f2 0x4d60378134848f))) (q (q (w 0x198c38280cf06a5 0x13541c686da819f 0x16c0fe8bd284d3 0xb6e3498a748513) (w 0x26bc0be801905a9 0x262c25440198cda 0x1ba45188d5d0e56 0x168c648846b18ea)) (q (w 0xed20becdf709ae 0x1d7c402896f03b6 0x9ac39c8311127a 0x20646ff834b0796) (w 0x203c22787ff1566 0xb6a135c5bb0396 0x9dc15689670616 0xcf4276872b0696))))) (q (q (q (q (w 0x204440c85a304ca 0x13640e5880f1002 0x10845c442658f4e 0xab616b83d284ef) (w 0x1ffc3f585e70f0a 0x203c2d184750ebe 0x179c082816a85b7 0x5ae16d847503ba)) (q (w 0x245216dc1050c99 0xd9a173c1c317da 0xd7406683a114fa 0x2a1c1c4845d08be) (w 0x1044402875f0e72 0x144c68481dd03be 0x11d4404880f0a2e 0xb3c3ff431b8c56))) (q (q (w 0x7740ef875f052a 0x19c425d842d0a36 0x5ac40a862b0636 0xab20b5c4751012) (w 0x11d40b586cf0626 0x20620b5c8190c06 0x1d7c39c8805193a 0x7740ef84270c8e)) (q (w 0xc6c28b8513102a 0x1431384b90306 0x11d4404880f02d6 0xe2454387f082d7) (w 0x2f3c4028995085e 0x144c20883dd084e 0x11d440786270306 0x5ac3d388090236)))) (q (q (q (w 0x1ce454380688307 0x1ffc19b87a880d3 0xe2403481e50f0a 0x6c44078805132a) (w 0x205c40a88090236 0x1b3c229881880d3 0x206208dc80f1636 0x1a408d86471376)) (q (w 0x11d440488150306 0x1a60d8816b0f4e 0x18ac68481e91031 0x5ac3d3880900d2) (w 0xcdc092867e80d3 0x78c3c287ff0237 0x6c4034875f05b6 0x1a60b587a71012))) (q (q (w 0xe54367843b06a9 0x11d4276834b0c8e 0x2b7c39686b5067a 0x36220c1c8171012) (w 0x6f43af880d19b6 0x1be40c181890372 0x206440a8adf0e4e 0x145c313862b0756)) (q (w 0x203c22780690a2a 0x1e9c23a84f11012 0xcf45f6406982d6 0x1b3c40c818395be) (w 0x12ec3c281b51012 0x5ac3d380690972 0x42e085880880d3 0x1cb435a826b04c9)))))) (q (q (q (q (q (w 0x2064404880f1902 0x2acc034880b1576 0x8d431081ae82d7 0x1d7c0b588150c4a) (w 0x202c06388190216 0x27e43c2410b80d2 0x1a440580c70216 0x42c1e5875e8217)) (q (w 0x2064404880f0ffe 0x1ffa034c0691016 0x65c3af88190b0e 0x1a42678809101e) (w 0xbfc16c89bc8217 0xbe4213851d029e 0xa3c31384b9199e 0x42c23c85bb00d2))) (q (q (w 0x81c08283a48217 0x1fb46ff83110e72 0x1cb44f886b50f0a 0xf2c2758c810ebe) (w 0x133c404880f0672 0x1ffc23c85bb00d2 0x42e40c810b1016 0x1a42678b4d101d)) (q (w 0x42e404810b100a 0x5ae4048279101d 0xbfc30982d9199d 0x5ac405828f0972) (w 0x42c40a86250ffe 0x102c2eb416b8ebe 0x163c4a8820f07fe 0x205431280690abe)))) (q (q (q (w 0x17ac11a41898216 0x18940c4880d02d6 0x2062085c10b102a 0x1ffc03484cf0e9e) (w 0x179c11a416b9012 0x42c40b816b0ebe 0x5ac2808c9a82d7 0x1a408580c71016)) (q (w 0x6be085863e8313 0x20340c4879d1009 0x18ac40c8815035e 0x42c063880b02d6) (w 0x203c4048069099e 0x2022063c5ad00d3 0x31c03488070686 0xcf45de87ca80d3))) (q (q (w 0x42e48380be818f 0x41a0b5c9ab10f5 0x21ec44a84f51356 0xa3c10041898036) (w 0x2b4c44f41af904a 0x209414781af0036 0x244c54d8ce68373 0x16d43a280cb0f22)) (q (w 0x32460086ab0cbe 0x32e00d88970242 0x8a40658339113d 0x6c1c48dc9071e) (w 0x6e419f82010197 0x209414784630a9a 0x41c1fd84868373 0x209414787d10372))))) (q (q (q (q (w 0x209414741b98c4e 0x339c19c889f03c7 0x83e0f1810683d3 0x23f40f18d2f1129) (w 0x48418381e90d56 0x78c30441e98036 0x78c0f4820e83c7 0x228a0f4c1b9063e)) (q (w 0x1540d7c1e9035e 0x1024493815480ab 0x120c6ed84df03ba 0x27cc17b808d067e) (w 0x6c0d781b9060e 0x6e418f81e300aa 0x1de43ce877c80ab 0x4840d2408d899e))) (q (q (w 0x2362678389011a 0x133c0468d750ee5 0x1a4406685130362 0x1b942b686fd12be) (w 0x189c147847505fa 0xf42046c4b90736 0x34dc31a41a583ba 0x23431841af8672)) (q (w 0x6bc44f408d80aa 0x4a43a241af8036 0x7740488e0f0aae 0xf1419f84cf0e1e) (w 0x227c5698b410f3a 0x226c0d781070906 0x118c31382010036 0x1ec45ad889e8253)))) (q (q (q (w 0x2b5400d83890196 0x153409483fb020e 0x15404687d108c6 0x144c4a680b680ab) (w 0x17345f480250a3a 0xa41f38b830b9e 0xb643a08c6d0c1e 0xbfc2b98523064a)) (q (w 0xa3c23a86e512e2 0x9625c81ef0c4e 0x41c3b089ab08c5 0x154034839b004a) (w 0x226c1c8889e804b 0x7bc0c486a3112a 0xe6c01282450036 0xe9a012c05500d2))) (q (q (w 0x6d408d40298242 0x2de5248bae811b 0x216041808503dd 0x32e527863b08e1) (w 0x45608a811d0c5d 0x47644f801b115d 0x1d1a094c5e51129 0x118a0c4c7450036)) (q (w 0x2a0a0d7c7d10a9e 0xb3434041b983a2 0x7a619c83ce83c7 0x7dc0f48e431155) (w 0x157c29741e988c6 0x1f9c669420f8b1e 0x8dc2f582ff0fa2 0x7ac16042358c4e)))))))) (q (q (q (q (q (q (w 0x2b62122c7dd0c1a 0x2d7463280030706 0x10fc30785130b26 0x996313856b08fe) (w 0x1c0c15383f10775 0xb8c2a18ad108b6 0x5c41228385080e 0x11fc21f82650582)) (q (w 0x940d7887d0ad6 0x10c4528235041e 0x22940d388aa835f 0x2c5c6388860848b) (w 0x15ac23f873f087e 0xad4028887d0e8e 0x8f411f8027054e 0x8dc021876d114a))) (q (q (w 0x21f211ec1f70c4a 0x8fe2af856b004a 0x8f40b88b390d01 0x88c11f81af04ca) (w 0x11fc45288a30a9e 0x5c6012887d087e 0x1bf425c82d90c25 0x17ac5b6847f02e2)) (q (w 0x189401288a310fa 0x10b40f58b3e82e3 0x32f425c82c1046a 0x10c3ee81710b1e) (w 0x17120b8c23f0c4a 0x1542cb888f0bda 0x5c4034804b0736 0x18c401d4055907e)))) (q (q (q (w 0x154450855f02e3 0x18020d7c0430eda 0x390c318423585fe 0x32f4318423d860e) (w 0x38435f888f098e 0x207a070c0430eda 0x22840e8869700ce 0x6bc11a876d00aa)) (q (w 0x8f40218625046e 0x115456a40e181c2 0x35a42c78cbd0a6a 0x189411a80e103ee) (w 0x3860d78043046e 0x10c3b68d1d0075 0x6bc07080551142 0x19c5828026835f))) (q (q (w 0x22bc0dc81e8847b 0x10c3b6803b0016 0x20fc11180551142 0x6e60d788a501c2) (w 0x334c26380d10f25 0x1a1c33386b11522 0x21f4013823d0d12 0x20fc0d781f70372)) (q (w 0x229c070803b197a 0x1db40e888a510b2 0x9e02a88a10086 0x7440668a8305c1) (w 0x1745c285988077 0x259c0a381411392 0x1a944f4405d8cce 0xee0e8803b00ba))))) (q (q (q (q (w 0x34628384570c25 0xfcc06b810f0289 0x1740288b8b1392 0x270c492866312ce) (w 0x1aac35786b30c82 0xc1c20280bf057e 0x153401d821b01a2 0x228c3c9881b0672)) (q (w 0x8342918601115e 0x1f7442c88a7104a 0x15445081d10c4a 0x1a441f88a50ada) (w 0xee021876d004e 0x189418384610c25 0x18c401d40d18076 0x22ba070c62512a2))) (q (q (w 0xb544d786ad017e 0x38426386bf0f26 0x22840fb803b01a2 0xee021883f00aa) (w 0x373c4518369144d 0x34601380690076 0x1a401d8dcf0c61 0x209416f40e1804e)) (q (w 0x1a4068845701c2 0x1c72068c03b004e 0x346427282530466 0x209401b864f01b6) (w 0x18c42b686250fba 0x9c034803b01a2 0xde31280d112a2 0x2cfc451403b8402)))) (q (q (q (w 0xee31283070076 0x163c2b683e50a59 0x14b41ae810a81a3 0x10c3b688a1115e) (w 0x12d45f440db911e 0x34406d879302c2 0x154312858f12a2 0x9c034883f0ada)) (q (w 0x223c5e2803b006e 0x387c3324027806e 0x97c58381470a7a 0x74415b855300ce) (w 0xee12288ae806f 0x3460138069107e 0x121c06dc20d04fd 0xc1c18f873681c3))) (q (q (w 0x168c021876d01c2 0x229401388ab115e 0x386068883f104a 0x22aa085c339107d) (w 0x22bc08588a509a6 0x37a087c027107e 0x1b043c9888f00ba 0x33941c9819d01ea)) (q (w 0xa9c3a3821b070a 0x289421c8541175e 0x1cac35a86f912ce 0x2164453872d0e4e) (w 0x152c06681d10b46 0x37e2d1861d1156 0x37a06dc82501b5 0x10c3b6810b104a)))))) (q (q (q (q (q (w 0x228c17088ab114a 0x43c089819f01b6 0x9c021876d107e 0x22840688825115e) (w 0xb9a06dc0e10c4e 0x1fac41f40df8672 0x1db406f88a481c3 0xc1c18f87930086)) (q (w 0x9c45588af01b6 0x3843b640db907e 0x229445585a30086 0x8bc43e40df860e) (w 0x216445380dd0bda 0x34401388ab114a 0x10c3b680db115e 0x9c06f8793107e))) (q (q (w 0x20fa06fc307115e 0x228402580e18e62 0x344021876d01be 0x229401388ab115e) (w 0x123441f40df81b6 0x1bec3a340f5914a 0x7445128dff054e 0x19ec10d86070672)) (q (w 0x181a085c87d0b46 0x22ac45788a50b46 0x14ac35b410f804e 0x124c24d8615111e) (w 0x1d1c043825b069e 0x37fc29d82a70b7e 0x229c20e810f144a 0x74406f85a310b2)))) (q (q (q (w 0x42c2a588a30672 0x21f42b8804b1142 0x1db406888af01b6 0x9c45588a50086) (w 0x22bc06d80f50be6 0x34641f80271156 0x229c42c80dd107d 0x229445780d101b6)) (q (w 0x10c3b680271156 0x1db406d88af01c2 0x22ac45280d10086 0x96c0344027804e) (w 0x36e106806881a3 0x1eb206ec0f105bd 0x179403540df9502 0x1c6038806881c3))) (q (q (w 0x20ea07ac22314a1 0x572085c843032e 0x116c07b410f81fe 0x95c03440f78962) (w 0xccc15786928283 0x2764224834b06a2 0x5860e88aae82bb 0x6be0e581bf0efd)) (q (w 0x6e62348e3f0edd 0x38644884af01c1 0x7a639781d10e91 0x7360e681d30edd) (w 0xcb20fbc28f0c11 0x158c4b0420193f2 0x1b4c4d587e8841b 0x1e0a117c35900d2))))) (q (q (q (w 0x168436285df054e 0x1cb44b9861d099e 0xbcc48286a70d56 0x1e34111870b0672) (w 0x8bc21f862b0ad6 0x1a40ce871d0242 0x2f44373422f86b2 0x309c0128be4847b)) (q (w 0x1b441ac836f0da6 0xb6437e423f86f2 0x15ac02582350c26 0x1fdc31484b916da) (w 0xdfc1cd84731846 0x7d409b823f033a 0x1104117423586b2 0x157c68e86f30e4a))) (w 0x7d45ea819d0456 0x8d623a823506b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,16913277052),(4,119860593524869),(5,132506520821961),(7,119860593524871),(9,119860593524883),(10,66498890031621679220834417),(11,1261025489527685125),(12,1032460128606800371649442119685),(13,16979255381),(14,34155733401252737667211269),(16,76167012667216046179409945),(17,11073994836),(18,1139536065150394423),(19,2072662),(20,4685936913317500477465),(26,28412966742127634680979463),(27,34155954870281757134102548),(28,12986944728737727979552),(29,131947167146025),(30,77380144799408472895103136),(31,1842034377115516977),(33,1253462),(35,39881545959617351220865758086777028660),(36,7969822193993922060423),(37,15100878920),(39,59847953106111429574983815),(42,139104395993174),(43,14647043593583743614985),(46,583945645280939089262663028902021004730388),(52,1376296),(53,138548733771828),(56,84121834545192),(59,1013430326977044532),(66,76472970765273749857050711),(70,391843407708020765),(71,257520848090864494397089906696),(72,77380587521267891392741535),(76,10920981455022487576612),(78,16913170556),(83,2150175606465101724096830399414301),(84,446467747392665424327541270107945043017732),(85,257503921063106825663432237064),(86,1085469776657268881),(88,69825498677279),(89,7637744768020833730696),(90,131956026753228),(91,4685981958111746572358),(95,11806488217657130016797),(96,31133049917325893372657684),(97,3468235600881009205267),(98,21103786602893413711402746301108322336),(99,572008833749352479),(100,67),(101,435607955214782188189993338397725831610374),(103,8539907198078586317027548869140505),(104,8560118009300698333224),(105,4685909891718528180241),(106,38387564200849228427616278),(109,125905154768936),(110,828752501658509364),(111,1080973871396167761),(112,1008922875031978036),(114,534845713462660811748839292982),(115,95119098552372),(116,45943867055247628374974488),(117,25388475337673277540712452),(118,1139511871331835956),(120,84122639949876),(122,2109625638609076444636702149255176),(123,42041724001885539687723326195690020999),(124,117107988783156),(125,55616491367525793297211525),(126,86321931657268),(128,255041944517008944324290019359),(130,117108257234996),(131,139102449238040),(132,1080981019094589574),(133,959350839980916790),(134,117107988668468),(135,123709353599129),(136,4612122917624860950560),(138,14351864157159685283844),(140,1261038134314082312),(141,3209981195944173232157),(142,16980279422),(148,14228103270),(149,53198639737299335484866695),(152,111225861386506744732450857),(153,421967749017621098016838501415330152333316),(154,7969925795479465107591),(156,4685981958111276490793),(159,1000293939306801620494789812256),(160,8560118003803140194344),(161,11678310537),(164,1134993976039800919),(165,240188780772654411993527296020),(166,959350843404001413),(168,125359358738485),(174,123624471543818437576171552),(175,26125523834744543262775689672621798926481331822614),(176,29319144620531887754125334),(179,34730280319139297086324912641604313245),(180,123709756268701),(181,524947026748403106550892535833),(182,13577312605488242360361),(183,3468379716618840866835),(184,1026874047126118425),(186,4685941425713019543593),(187,1441203012210237461),(188,131948442361897),(189,102266259734690),(190,1416266118938182985890287479975469114657570838),(192,572013783833567273),(193,572004985458655263),(194,1159778962777560040827400522064850776775458841),(195,1135039063399170237),(196,139102449172496),(198,8191345248066774179987),(200,77379554476576516424859807),(201,567501386703773721),(203,125908377215129),(204,1031448024424554697),(206,131951194325124),(207,10603405335),(209,954848886466486293),(210,9335137992516583022745),(211,572019281995685929),(212,31433842382079911780335633),(213,314468205850073569888728915976),(214,21103644608692004916113428338297774105),(215,86871888371745),(217,1441220602986995729),(219,140754468700221),(220,123155772538913),(221,68010268680586249578455185),(227,1441185968370720785),(228,12986944728737324965905),(230,123155503128593),(231,34155733495824480477560849),(241,1337638915901546558),(244,1008889889078648848),(245,42041724011790268927789950927698673716),(246,279805582297411222431416524825),(247,9335079439123485098071),(248,572010484828921878),(249,954843394345042045),(250,1335320),(251,1139534413132169244),(253,309516445471526083907874258949),(256,139098758258742),(257,10773348923201055662093),(258,72542928446516068857864233),(259,12416393268),(260,42540184515161372684907407608437153929),(261,92919806599220),(262,1139543212245418153),(263,139104396026020),(264,125905155432500),(265,774711505958502453),(266,1026915284316102788),(267,3579060206902842753046),(268,1026915284114505781),(272,29233489743258859057703015209560341266366443233302),(275,11843201538727830822919),(277,1085493419378933944),(278,435582533303409924331009249875999039234077),(279,4564029959977375761855316545167385),(280,279807698175895012607363776544),(282,8301994208201622470788),(284,4169401057655868809247),(285,563003285104361501),(286,1026937273072009348),(291,72846488539933675336630447),(292,2029313002487754702856),(293,1139529467276009619),(294,959370087072210996),(302,122113314269304002955354144),(308,1860043277463117903),(310,8412674674293616967732),(311,15200626076827186176032),(312,42540407629094653199688327919004385481),(313,279805582297411222430007156758),(314,6004316231099598000573751083728900),(315,1585320401457192977),(317,279245718563242001),(318,712789),(319,103366442385460),(321,4686035974914767560729),(322,633901471333153050184327495884),(324,279805884528712986107314339845),(326,2292184663456931943279523587686417),(327,139103322153144),(332,959350843269693468),(333,29319845686869884097708052),(334,11879637126),(336,1139542110049198132),(337,11437553330685045162015),(338,141295700803637),(341,38387453479833145385943057),(342,1013428677709635636),(344,986407079945412756),(355,4685968447862754172969),(358,1860056472676524094),(360,138546787024920),(361,1072087508048020365558646218760),(363,117108525670452),(364,103916265185332),(366,103914923008052),(367,101166076821556),(368,103366442254388),(369,103365100077108),(370,846777896022474804),(372,2292169806060729590862042806558728),(373,2287643989510319243286),(375,990910679572701236),(376,3468379716619109343251),(378,7379269648765816537155),(381,103916399468596),(383,101716101103669),(384,65289853509024612403519621),(385,1010196854899879905402200621122),(386,1013429776953188487),(390,1842040974185308206),(398,139100906020916),(400,37480722248663321169739820),(401,851275997957562420),(403,990910679572750388),(405,4685864840878847426585),(406,16980279350),(417,8322211925),(418,1134975281657208857),(419,38387564200851427920633894),(420,1135030266232430748),(422,77380587593332631518183569),(428,887298196832829572),(432,633901773527633392103809712329),(433,34155954712645874571542550),(434,12986944724889437282336),(437,1026900988382969909),(438,574473397238435683150463270964),(440,623994323909329221329681359012),(445,8412706206641256824964),(446,954875284611965060),(448,1026937276696404100),(449,1026937276964839556),(451,3578947606465590009878),(453,12617996332615961337863),(455,3837386685925652897799),(456,4685981958111746252841),(460,13826056326),(462,65289410679057909711839367),(463,8117540287059971874949),(465,38387453493361538668937248),(466,594276507640359697515453489204),(468,257513593355233567821487407121),(472,31434358890913976117501960),(478,15053020595190753755202),(480,923326993851793540),(483,932334193106534532),(484,1135037413527888044),(485,4685936918815998140441),(486,986377388634980484),(488,9335137992516583030937),(490,500914421643819640010615308132436888911916),(491,4685909894469454659606),(493,959377234769395765),(494,118761551700173),(497,4868332964281059952614886513688712),(505,108211847831768195266109472),(506,8227639687635905200148),(507,76170591758968490332553369),(513,101166680801332),(514,1139514621251829812),(518,4685864846374794895368),(519,37783101155903134801010710),(522,4685981958110806728735),(529,1139529467276009524),(531,1080987620258488521),(537,842263300809064500),(540,11806488226452887248913),(550,711622073814540342),(552,139103321694310),(556,16913170486),(561,16980279398),(563,65289853261284844677865524),(566,4685968447862754230310),(576,96718751551104801592041489),(580,1139534415614607388),(581,4685981958108994789424),(583,1044961021926613044),(584,76169705905376451808206935),(586,1819512527667970077),(587,972894630990356532),(590,7859141733400089698356),(595,131955623436400),(597,65289410679057909309022260),(598,139103321694260),(599,139103255036000),(606,16912220213),(607,16912449632),(612,1153060608197370013),(613,16913277029),(624,1860056471602651158),(628,15237582615368918556697),(631,3468379739159299039239),(634,626470505961023880916586102839),(636,12987449133546267705376),(639,959367886706778164),(641,564565947324812459414817767476),(644,77380587588825184338616521),(645,122113314206249756458745885),(646,16912138293),(647,562982392705581078),(648,9335137994716411568180),(652,117108995465268),(656,3210012722241076404244),(657,1153060607123234868),(658,9298240004618901397700),(659,9335052420825128099997),(660,70427898945368674014494772),(665,139103590449315),(667,14228103254),(668,3837386676580274069545),(671,123709353918621),(674,101166076035093),(685,572010484828921894),(699,99135717629532080812924953),(701,3579091739246187642912),(702,4169292956418183430161),(704,77380144799410672119259281),(705,4685968447312595968073),(706,309519165997544756919495245870),(707,38387564200847579160174617),(708,257513593355179524626093154321),(709,29319845718411576177057817),(710,13208440776058034905161),(712,12618144956902162227225),(715,1139543212245655765),(716,65803925514002631188444720421774032925),(718,959370085729984564),(719,55617007907890002828402740),(722,34155733495842075012571168),(723,4169401061504629309457),(724,626464157218677831915835392145),(725,1540300898059345987),(728,33854018585804027250196524),(729,479170744036687511012086748975742580949021),(730,1261048029516054545),(732,16040706222),(734,70126147101307335622295604),(739,1013419877589385268),(741,1139527816062410804),(748,4685981958109129048112),(750,572008833883758614),(759,103367843486942513972305945),(760,69274131832857),(762,14130777965446639697951),(763,176480139853879),(764,1153049061445804084),(766,1157564206750605364),(772,139102449270812),(779,86867257270295),(780,1139543211171717304),(781,1720444883556900943),(783,572025878662783007),(785,65803925514002631188525785215066701853),(794,1396185709312139289),(795,18740379517029239962648584),(796,14499618272979467206722),(797,1823994134176776196),(798,125354794983452),(801,72845344589573134576918664),(804,11843318661460032880688),(805,61964864567030738534408327),(808,15302557821),(810,4685909891718998056985),(812,12987079838376621506589),(813,307042076661112988414421516332),(816,8892362075606086615093),(817,3449113),(819,3514649),(820,3547417),(821,3318043),(823,3547421),(825,3547423),(828,3252517),(830,257506036793998641153001570321),(831,2287643992258695634966),(833,1135008819244761112),(834,3449129),(835,3481897),(837,257509664014224383754369138696),(838,1783483730447679532),(839,117111142948916),(840,633901773527669425848832401568),(841,1842030525603495980),(846,3547445),(851,3547447),(852,13208337187766832390185),(858,3547457),(859,120960574890180),(861,14942340130748496445506),(864,959370087072161844),(865,459420494144659481),(866,1085491220154228896),(868,37783101313557161385992224),(869,90170222346292),(870,990910679572783156),(872,1026900988382969956),(873,900800198816596040),(874,38387195238925813359648797),(875,1139531116745236676),(876,77380587521269540660175005),(878,594276508710383447080162173040),(880,72846340893926240267346056),(882,633901773232521517920700506312),(883,954843394345042004),(887,29319919505384022590332953),(888,38386973832945537395114004),(889,1134987379439861884),(891,38387453493361539474243616),(892,3449191),(894,1139534415280119956),(895,11806479219252693016601),(896,574473094970082798192624205956),(898,8052809885368284702762095335383058),(899,572010482547023901),(901,80273342496894),(902,227054990057503),(905,3481969),(906,77380144799411771631329440),(907,72543519129699226429751440),(908,455610297135174791814160039952),(909,4685981954812271992886),(910,80273342496854),(911,1139532216055480416),(912,711652309847171095),(913,4685981960310971154480),(914,80273342496822),(922,125908377215124),(925,4685909894469454848025),(927,9335137994716411928752),(935,572008835561480217),(937,125359359688800),(941,572010484828921881),(942,139103322153148),(946,1153054009248383129),(947,684627416702812184),(955,123709353992393),(960,1139534415078301844),(963,16913170517),(966,80273342496870),(973,2515281262251981731508037960089628),(974,4685981958111276752969),(989,633901471333153050184327495877),(993,6530426655509198405654),(994,1008886589873487968),(995,9445746396616225054880),(996,138551150108828),(998,9335137996365947936981),(999,3579078225696647258134),(1000,139103523471460),(1001,12987070831176427577376),(1005,1020159309868096155331860832278),(1007,77380144799410671918325920),(1008,1153054011328667813),(1010,60450940024156627608608793),(1013,4685968423670276923417),(1014,1441205211233746973),(1015,124522790793945286000713750),(1016,257515709381291294091886379016),(1017,7821991497737477480473),(1018,4685968447862754172966),(1022,15301845046),(1025,34155733486834874482630678),(1033,13577312604388730732585),(1037,119311306506312),(1042,12416524340),(1060,15089828501747556081668),(1091,71115989949248703876587916557384155165),(1120,10330568534579856269337),(1121,1819524075560099884),(1126,1445712109395959849),(1133,1860056472676524126),(1141,12618144960200965808201),(1143,71939277558301698305409158),(1148,28412966809682178847457288),(1149,31435871731111196889522201),(1150,3383639),(1154,3383607),(1157,2287643980713353723924),(1160,257506036793998641153001570312),(1161,10330568524683446263828),(1162,1720444884228038718),(1164,571990141716135958),(1167,3800421130838347161622),(1170,3383679),(1177,3726481016211514793992),(1178,9445872508401713119451),(1181,119307279958088),(1182,119302649348120),(1190,77380144799410672119701663),(1192,1153060609002873052),(1195,4685968444013859799072),(1196,38387564200849228897583136),(1198,391843406231576596),(1202,3579091739247999762464),(1203,3514721),(1205,1445708813008764960),(1207,101715093651496),(1208,1153060607929000124),(1209,210015244501047),(1212,10920940888539839766533),(1214,2629943),(1216,1153054010053828792),(1217,833251703238492188),(1218,689132662241525788),(1219,9445746396616224022561),(1220,7969952819276588228756),(1222,131954817966121),(1223,5192853998051396058759534239539254),(1229,8855126288044705611828),(1230,1855536379099480096),(1233,554643081466860567089119567896),(1235,1139529467276009620),(1237,3800421132487614603289),(1238,8560262140434176327816),(1239,3416373),(1247,725163659088871452),(1251,1387137825308483604),(1252,12986944719391476154397),(1263,125354527137816),(1264,954864831465685016),(1265,101708449873944),(1266,138548666081304),(1268,170432825581606),(1270,1265568126448885833),(1271,725163654659670032),(1272,1139527817203261593),(1275,1044961021927170212),(1276,139102516387993),(1277,125354526547992),(1278,168797668150216573936684183444274720972806),(1279,84628386433217747979804692),(1280,3449175),(1281,1139543212446908600),(1283,3449161),(1285,257520848017045989606123896840),(1286,257520848090832965900962103304),(1288,1819512527802261548),(1289,900803498021822473),(1290,15301853237),(1296,122113314206249756794478624),(1297,12987016787980898795549),(1303,129757943210053),(1304,3514711),(1308,69825297047590),(1309,116558434115608),(1311,194067963543584),(1312,3579091739246321958944),(1313,12987016787981905764377),(1324,1787965337157812228),(1329,648587622084124745),(1330,981899631221940350),(1331,279807093712985204193264795680),(1333,141295700902000),(1334,15301853269),(1336,8215069155850157857294708054753286),(1337,1157541659983642677),(1338,8276094662233603991441753449431069),(1340,14093884491596093415511),(1348,53171412006152339592386521243599503389),(1351,1441220604396306461),(1353,2287666498711490560008),(1354,2213825479221123923988),(1355,2287612455515962130452),(1357,262463237855234218180017823750),(1359,8215069157966257656968425051930630),(1360,10330505473189352775685),(1361,15301263413),(1362,60450976917650274733588505),(1363,119860593524838),(1366,2213825479221123923976),(1371,84628017354219986402648089),(1372,138553766936629),(1374,716158662482231443),(1377,279805582297442755326731616278),(1384,9335137999664684073136),(1385,69824827285535),(1387,15089733919008555704326),(1388,8560262142083443753095),(1390,534845713462633787400818851856),(1392,14228103222),(1393,671105619348324376),(1398,1720444883154165815),(1399,123159530176565),(1400,127558718431395),(1401,16912465973),(1407,123159530414176),(1409,4058752127208505663561),(1412,89464347903039054343880729),(1413,103367843513964111937658905),(1415,1139534415280120004),(1418,14130701413602044862537),(1420,314470321470415540720478142508),(1426,309517049676330112222436499502),(1430,7969822190145161560087),(1437,4649043425170081259545),(1439,1153060609002873020),(1442,15301656629),(1443,1080943083862237225),(1449,1445725306757038142),(1450,314470925933311828438882189343),(1451,111225344864155832655675433),(1456,131951059410985),(1457,4685864840878377664543),(1462,132506252288184),(1463,138548934582326),(1464,138548934918205),(1465,1135017067729715261),(1468,1720444882482872351),(1473,1067478469435760772),(1474,14647012062339038109700),(1475,31133418946813199999639584),(1477,1720444883154198590),(1478,123314603042287727034376258),(1480,1441214007192395808),(1481,1589827299619561545),(1483,119688342092277903713206338),(1486,1396149973036507155),(1487,279256165937053718),(1492,1139529467276402889),(1494,14942159953224739758086),(1495,13208440776058035019846),(1497,1585335794821480477),(1499,10330505466592283009046),(1501,4685981958109129048105),(1504,210015244132399),(1505,1139534415078695060),(1508,31133049917337438513209366),(1510,210015244607582),(1514,108312969494662),(1520,72845418376549429549342860),(1521,8560262138234951237713),(1527,572008833883799584),(1529,227057674731575),(1530,12987016787982039588881),(1531,4685968442362444513312),(1532,9445872500151751557277),(1534,8560262138234817020038),(1536,227053312335894),(1537,49269114202120586403700761),(1538,8412688192242478907524),(1541,9335137996364537782321),(1545,122408425186410819356295234),(1547,15301853309),(1553,1026900988382969981),(1554,574473094970082794893887996036),(1556,154489907298359),(1559,72846340893919642727358599),(1563,31132127499066211769253910),(1569,4685981958661636284457),(1570,125358553669732),(1575,15302557822),(1579,170431214968879),(1586,14966907014),(1593,119688342114800850189107244),(1597,1860043277261791305),(1599,7969822189595405721735),(1600,14093884491596093440062),(1601,14093884491596093464607),(1615,9482765992151152566436),(1617,77380144848956865694474416),(1619,4612122917624860639254),(1621,1540278906014588953),(1622,1139529467276009625),(1626,8818588621107931717828),(1630,139104396026076),(1639,139103322153108),(1641,1139543212245549256),(1642,12618036865012607426579),(1643,423386198426705951),(1646,1860034479021023257),(1651,1441185969645789209),(1654,716156463525953590),(1655,9445872497402972487837),(1662,4685981953160856805408),(1668,77380144799411771899814089),(1670,1540282755445891091),(1671,1153060608667295957),(1678,1139543212447015076),(1699,163286000001062),(1700,1396163716931960851),(1701,110628150043578852197384247),(1703,10603995231),(1704,8264857501485405077600),(1711,4685981958111478079561),(1712,1157541660789178452),(1713,1080983215097413656),(1719,38387564200851427920691238),(1721,14093884489946423287870),(1726,45943867127310720910827544),(1729,119687567288493311217205314),(1738,1616862092798517303),(1740,1860034478551121945),(1741,1540282755446136851),(1743,13826056343),(1748,1445712111543705673),(1760,1544804498760589406),(1764,31435871731111196889497625),(1774,1085495068646375608),(1787,34155954870289456265691158),(1791,1441214009675595793),(1792,508960090515554321),(1797,4169459613798484394001),(1799,9445746397715199426713),(1803,128099816112182),(1804,1153047412178616473),(1818,574473094970082794889727213639),(1824,38387195238940657974698025),(1827,77379554481080115649912991),(1832,69826572574774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743220 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c025822f0e49 0xd0c2af8af106fa 0x8d437381f5033a 0xee2117c3590e3a) (w 0xe6428e82cb015e 0xf941f3804b0bc2 0x10fc23f856b077e 0x8bc1c083830736)) (q (w 0x98c0ce82350c56 0x1b9a057c35904ce 0x7d41ac422f8bd2 0x8d46018358846b) (w 0x2be38e80af0f8a 0x1c94249873b0f89 0x11e4385845d161e 0x2bc299871d03de))) (q (q (w 0x14cc368822f03ea 0x12a0f7c6f3015e 0x1c2c1e587c5004a 0x7bc38e878d0e4a) (w 0x1bcc057853303ea 0x67410686608097 0x1a3c379836b015e 0xf2c38541ef815e)) (q (w 0x11d43e28725041b 0xf3455381ef0ece 0x8be02583c1078e 0x1c7c392873b0e15) (w 0x2bc117845d0926 0xf1c37981ef0ece 0x1a2025c71d0096 0x10fc21341ef8ade)))) (q (q (q (w 0x7360e681e8845f 0x192a07dc1e101f5 0x17f429141e983ae 0x8fe2a68b02846b) (w 0x23a122c339070d 0x6f4240408f89aa 0x660718018837b 0x82212bc4250b4d)) (q (w 0x18340f54209888a 0x4ce0fe813283d7 0x180412dc2fd00d1 0x98e2b6806884bf) (w 0x1a2132c2c300d1 0x39c0344267858a 0x9ae2b3806881cf 0x1a213cc57100d1))) (q (q (w 0x15a403442958ac6 0xb0e16480688583 0x1a215fc2bf00d1 0x93c03442bd857a) (w 0x20e0418068849f 0x1a2043c08700d1 0x1f403440898112 0x1e603c806880fb)) (q (w 0x1a2036c06d00d1 0x82c034407580ea 0x8ce11980688417 0x1a2040c08100d1) (w 0x94c03442c5904a 0x946128806884a7 0x1a212cc25900d1 0x8dc10a406984aa))))) (q (q (q (q (w 0x84e11b8212842b 0xbfa045c2370115 0xd0c0be4237846e 0x12e025823c82fb) (w 0x12c2c7855f0a59 0x12e379819d015e 0x179c025423d8bca 0x14c4145821284ab)) (q (w 0x121461242138a5a 0xb26611804a8517 0x96c13184831bb9 0x7ce1fb81f28597) (w 0xf3430180af0782 0x674165813703ea 0x9f437342cf8096 0xdaa16dc47d0e3a))) (q (q (w 0xb3c05782070426 0x180431581f28427 0x180c057819d0426 0x7d41e683c10096) (w 0xb22025c2db026e 0x12e0ce804b0abe 0xecc0458c650411 0x11fc16283bb196a)) (q (w 0x2bc2b58b6d087e 0x67431582550096 0x1d9c106878c8117 0xb1430040af8096) (w 0x22c36989ab04c6 0x2bc3e284750c56 0x9540258767033a 0x1c9411e86e70f1a)))) (q (q (q (w 0x7bc1dc408b8e3a 0x7c05440af8112 0x33545848243044a 0x19c1c48a010d0a) (w 0x2e200fca070aee 0x22a020c0bd0082 0x22ea054c12f025a 0xcc409940b98bc6)) (q (w 0xbb46a48c570132 0x1a5434c89050d0e 0x149402341338446 0x18020f9c3730aca) (w 0x7d610381050a52 0x826312826304bd 0x1462106c2a704b1 0x174c297421381b6))) (q (q (w 0x182c193422581a2 0x154c0f18240847b 0x36542c641e3856e 0x21fc42088bd0593) (w 0x82405c42cf9166 0xb3e45882cf1172 0x82445e82c91171 0x210445985e71176)) (q (w 0x84c16742c990fe 0x9f444842c98592 0x502164c2c9059f 0xb3a14ec0d1053a) (w 0x342164c2c908fa 0xbc14e426784ce 0x22412d800317fa 0xe164848504f2)))))) (q (q (q (q (q (w 0x22c414585eb0a31 0x18b2017c2790112 0x17540178373095e 0xa7402683b9076e) (w 0x22412d814101a2 0xbe242827904be 0xbc06d819715dd 0x382145c2c90006)) (q (w 0x13412c82810432 0x96c61287010732 0xbc24282790112 0xc9c30580b8805f) (w 0x22c401785eb049a 0x9e412f825b0516 0xe1648003090a 0x76c3a488cd038d))) (q (q (w 0x1ed419c8159137e 0xb40a882de805f 0x4b45fe8bd506ee 0x1ed40178d51025e) (w 0x22cc45e884115a6 0x22f2016c4850006 0xc2b588b90722 0x210445985651162)) (q (w 0x3c4281402d805a 0xbe242851f0bd6 0xbc458819715fd 0x22ec56987b51aa2) (w 0x78c45c87650c4a 0x22c11188bd0672 0x144039807f1082 0xb600188b3005a)))) (q (q (q (w 0x17ac4588197059d 0x5d2016c02d040e 0x210445983890aaa 0xc016887f117a) (w 0xb6036812a8007 0xbe19d85af0c39 0x13602d81fd0d15 0x16e15b88c30bb1)) (q (w 0x1ab4121813d0195 0x1a6c4d786870cce 0x16c0fc89c70d32 0xadc2a9804d0c76) (w 0x16e1b986b6809b 0x1140bd80e701a1 0x36c68e40458466 0x1141294073852a))) (q (q (w 0x3c004808a808b 0x3e01e80098026 0x4e0c884e70011 0x1c6038807d04a9) (w 0xef203fc0031141 0x1f4045403f807e 0x10cc15f804501a2 0x37414a80fd0b3e)) (q (w 0x2d205cc0db12de 0x10405d80950142 0x7940ec87328083 0x2860528008812b) (w 0x22a052c0e704cd 0x1e0088007001a 0x111a006c1c51445 0x2f4059829107c2))))) (q (q (q (q (w 0x1fc3b740118126 0x56c09680708167 0x4ec33a8274816b 0x67205ec979022a) (w 0x2203cc06d00f2 0xa5403440dd8962 0x40c02540e181b6 0x7bc04486e08097)) (q (w 0x190c05080ba81cf 0x10c400440a183ae 0x3f616186430142 0x3f2081c2011099) (w 0x1c0c1f940fd83ae 0xa5c2d841158dea 0x1ba4492861a8257 0x4b620984db09f6))) (q (q (w 0x4be18885f7017d 0x4f63cc80ff0ee5 0x32a0bac2990ef9 0x22ca065c6b50cd2) (w 0xac008417b88a2 0xb40b280790116 0x9840eb85a9032a 0x1c04982650652)) (q (w 0x10bc21d80088023 0x122c19e87aa8057 0x1e22016c2b71776 0x2252049c79f034e) (w 0x9e43004165834e 0x15c5c28144832b 0x13142598008828b 0x71e0038322833b)))) (q (q (q (w 0x12720f1c0070809 0x1c5fc41e5800e 0x8060038cee83fb 0x59a121c0070b51) (w 0x1c0564167800e 0x11e0038046815b 0x2e20f5c00703d5 0x1c0f940b9800e)) (q (w 0x1e003804483e7 0x5640aa80ef00e1 0x3be2f58320808b 0x56610f8bc10481) (w 0x2fa120c5e711a1 0x50c068424d8622 0x24cc3cc414384a6 0x1e6212ac8bf02f6))) (q (q (w 0x1c42130c7b90e0e 0x5b615b816d003e 0x99613484171339 0x188a133c64906a1) (w 0x27b40a380571726 0x45c06c81d109ae 0x2b5c0a542699792 0x52e20c879b077a)) (q (w 0x52c47580cb0dc5 0x13bc47c8a0d022e 0x23c1c4834309ae 0x32e0e880670aaa) (w 0x1a3446185af0555 0x14c02c8a590c76 0x1663f0821880a7 0x52e1c485551419))))))) (q (q (q (q (q (q (w 0x8660e5896b0499 0x9da126c4d7025d 0x2fba13ac1d3147e 0x36a43f642818672) (w 0x3cc025428b89ae 0x194210814a8097 0x19641b283bc80cb 0x1aac374815d1392)) (q (w 0x74c032415d8396 0x58c24c817e8523 0x6433c82d50406 0x18ec34680e30bd6) (w 0x19ac19a83310566 0x1fb41a88d9b0716 0x1a7433788fd1442 0x1bd437586e90d6a))) (q (q (w 0xc440e5841f09f6 0x7e404c8d4a8033 0x272431c865b0e12 0x1a14389896716ae) (w 0x1acc11d8267120a 0x157435586af0d62 0x107c5c885eb056e 0x259204cc3110396)) (q (w 0x56a071c1cb094a 0x9420b1cc7f0096 0x3cc02580710092 0x15541c480f48093) (w 0x3ce0da81828097 0x1e3a07ace511095 0x1e7c3cc87a31abe 0x1d246af874282ff)))) (q (q (q (w 0x1d1c3a8874d0eaa 0x20ec13488448307 0x135c064812f108e 0x4bc1268762825f) (w 0x80e0908bc883f3 0x1df4469888d109e 0x21020fcc17f03f2 0xa5e45982958052)) (q (w 0x7e4059887f117a 0x12444704299804e 0x1432155c50d0bce 0x7e614c84bd03f2) (w 0x24ec6b18d5f1129 0x60a14cc13708fa 0x357c13081db04ae 0xc0bf831109ae))) (q (q (w 0x9da159c1f90086 0x1ef40ed81831726 0x1c1c26b82b3119e 0x7e4021800302fe) (w 0x37c10c883a8567 0x1c1c15987af03b6 0x10c001817f09ae 0x9ac29740df83f2)) (q (w 0x264159c57f1192 0x134426a82670bd6 0x76c0c182570576 0x3240d8811b0f82) (w 0x10c001841f11ba 0x234c44688e30aa2 0x6c011884f0622 0x37c021800302fe))))) (q (q (q (q (w 0xaac57940df83f2 0x10c00180df0557 0x86442240df83f2 0x10c26b8d5f083e) (w 0x864126884a8433 0x17ac15942198086 0x2b72159c31104ce 0xacc15382bb0092)) (q (w 0x134426a809904b6 0x154420f88dd0192 0x62024c47d11a6 0x32408d80490b4a) (w 0x8c427831111ba 0x5fc10c88e3023a 0x10a00cc0430036 0x64446883b049a))) (q (q (w 0xaac021817f0396 0x37c0fc80430006 0x126101884a8033 0x20c12d847d02c5) (w 0x9c286409983b6 0x1acc37a85b281bf 0x32455b86670cd2 0x285208dc84f11ba)) (q (w 0x46c0b1c77d032e 0x135426b88e3113e 0xd8208dc34309a2 0x16c42141f99752) (w 0x124c1a1883d0bd6 0x213c42285a312ae 0x65c5a242038dde 0x1d5210cc4630ee6)))) (q (q (q (w 0x227c3be87c10132 0x86610c88d08133 0x168c19c8b53017d 0xaac0b1889e8557) (w 0xd0c10c80190622 0x6406f811b0406 0x1d8c2f5810a82c7 0x80c0b1883d0557)) (q (w 0x37c08d83430736 0xc4414041638032 0x46c0b188e31096 0x46e0e580df0032) (w 0x58e3bd8197118d 0x80e3b98197117d 0xa06242827904bd 0x1e8a08dc5e70235))) (q (q (w 0xace3cc87890796 0x13409f82890c75 0x154c378816f023e 0x65c31e404d89ae) (w 0x1d5c3c983430f22 0x1e4c00c82b30bce 0xce445e40198236 0x36442081211216)) (q (w 0x1e540dc80b31142 0x4a00cc01900fe 0x1db208dc51d096e 0x9c25e416f8086) (w 0xce4469428989e2 0x70c42281210cfe 0x14741ee80128567 0x77c23a84b90a2e)))))) (q (q (q (q (q (w 0x4840cf873d065a 0x3641888bc90afa 0xce444640d98c4e 0x36441d81210cfe) (w 0x70c27884bf0566 0x3662f380190512 0x233c45580491111 0x96c147404981b2)) (q (w 0x170206cc77308c6 0x1aac387834b130e 0x15fc2d18339059a 0x96c3b1860f0efa) (w 0x189c23a84b9051e 0x97a06cc0d90aa2 0x41c012848304d6 0x36631380d9065a))) (q (q (w 0x1f1c1ee802b0895 0x1ee40a780910a3a 0x23425c828f199e 0x1dcc42284630906) (w 0x1f02048c62702de 0x204c0da870f11b6 0x4c307857f04ce 0x145c20883dd099e)) (q (w 0x333c11b814f0a3a 0xc4423a84b9051e 0x4720cfc2b70c4e 0x67c1968289834e) (w 0x12fc06c898d0122 0x383a048c31109e2 0x11d40c8802b0236 0x179c04840d983ba)))) (q (q (q (w 0x67a048c0490032 0x21ec147825b131a 0x220c27884bf0686 0x6404887690bce) (w 0x1c5a048c04902de 0x1ef428e87c701b2 0xa3c667808d029e 0x189c44d884b0972)) (q (w 0x120c27884bf0686 0x5bc04887790bce 0xcaa024c0190092 0xcb4083811d0386) (w 0x9c23f82810a12 0x1422046c3110c4e 0x118a048c62708fe 0x234048832d0512))) (q (q (w 0x12400c84f1097e 0x234284889a811b 0x12fc013801b0c4e 0x64024847f09e2) (w 0x9f444d40498bce 0x1e4c01487a2811b 0x1e3a048c7890f32 0x260c3ab809103f2)) (q (w 0xd0c24481f70c4e 0x12fc30484750f26 0x4dc11b409189e2 0x1e6404987a281b3) (w 0x179c02480190122 0x12601388ac8033 0x24636b81350011 0x9746868aa10c75))))) (q (q (q (q (w 0x1ba435a866911fa 0x135c27784fb0dea 0x2194469841f03a2 0x1b0c42240939196) (w 0x4d64fc87728237 0x46e45988d10236 0x67e1e58d5f1075 0x46c0cf829510fd)) (q (w 0x80415e8068833f 0x59c1f141f784d6 0x242c020809f065e 0x17fc22f80cd0212) (w 0x131c00881d7049e 0x10615e82008023 0x104128801100d1 0x3340604011898e))) (q (q (w 0x74426382bd0486 0x17ec03440418242 0x60c008804104a2 0x8c02880630a4e) (w 0x1fc43e0821b099e 0x48411c8dc91586 0xe240e8819f0686 0x64024811b0aa2)) (q (w 0x640cf884f083e 0x640cf888d0092 0x640cf88bd0092 0x357c47240118092) (w 0x64024811b1116 0x5f2008c011097e 0x14c538404182e6 0xc3c184813f0cd2)))) (q (q (q (w 0x7445fa82570dea 0x7a41ed809080a7 0x10408b80530e7a 0x3241e584d7108e) (w 0x2852019c1d10066 0x9e41a1802313ee 0x211c30b804080a7 0x74402983cb0066)) (q (w 0x11e426380150192 0x10621580088067 0xe143a483b9135a 0x28c43558cab0872) (w 0x133c35289050a4e 0x10542c386350f6a 0x1d401988bd1082 0x9e402484c7002a))) (q (q (w 0x16c55c403388f2 0xa6c2088ad880a7 0xdcc39a80cd0212 0x124c55c806988f2) (w 0x21340e8812100a6 0x4413c8033097e 0x4600c80490236 0x6340ea807102b5)) (q (w 0x5d43e0825b08fa 0xce26381730efa 0x1c60df81d30131 0xd0c49e8cad0ed1) (w 0x26600880190092 0xce26784d90065 0x1c404fc41f170d 0x1d8a019cd5f0066)))))))) (q (q (q (q (q (q (q (w 0x2ebc3b84071995a 0x2440278373070a 0x27a4397821b03d2 0x1ad435386f91bfe) (w 0x35cc089872d0e4e 0x105419c80d50eb2 0x1c4656877d0b46 0x24f404c801500ea)) (q (w 0x46c1a184c70066 0x4405980190092 0x75405a8044802b 0x13e31682808067) (w 0x27c44540718ef6 0x1efc0df84d900e2 0x1a0c07f847d0066 0x4405980150ef6))) (q (q (w 0x4602480190236 0x24c441805b1689 0xc3c0774015898e 0xcec1998b910262) (w 0x2fdc355870f0836 0x168c26b84e10462 0x1c62a981d1056e 0x1c4446805b1429)) (q (w 0x1c600a81ed098e 0xb4c5c6872d14f1 0x47c026813b15ae 0x135c0e885a30462) (w 0x16aa026c2b70aa6 0x135c391804d1b82 0x2854026c553056e 0x1c4026888d00b6)))) (q (q (q (w 0x64263801503da 0x222a00ac0110092 0x13646881ed00a6 0x124c55c856500d1) (w 0x222c0e88019009a 0x13602488d103da 0x5402681211099 0x210200ac0110092)) (q (w 0x542026c8b31356 0x124026887f00b6 0x6400a84bf098e 0x4d400c40158022) (w 0x1a64fc877c80a7 0x20ec02d89f113f5 0x14c00c84c7034e 0x1df202dc0150022))) (q (q (w 0xd0c49e805b195a 0x16e02480150032 0x18ec4e38a110a71 0x48c099805f01d6) (w 0x32415b81270096 0x12e20f83890aa6 0x14c02d8d5f00d1 0x5405980490032)) (q (w 0xe2448f884c80a7 0x12c426405b91a2 0x23441a1817300b6 0x17ac0b1404b91b2) (w 0x2cc029804b1116 0x12400c8011002a 0x5cc0be811c8023 0x118c42a88970032))))) (q (q (q (q (w 0x7440248343113a 0x54090832c802b 0xd0c0088891113a 0x35408e40158092) (w 0xd0c41e889d08c6 0xa6408e404b8092 0x4943d881d5008a 0x6412d804b0226)) (q (w 0xd0c44e8107107a 0x5441e82890092 0x4444e84631122 0x238a008c0490686) (w 0x22e442588cf0796 0x32b200ac0110092 0x226c00a87791ac6 0xd0c00c801111c2))) (q (q (w 0x10e404a40118092 0x241426786ab0a2e 0x5631a8587082a 0x1164b8818b0d21) (w 0x112c295807903ed 0x1f1c28e84c90a7e 0x7f40c582330c1e 0x13040fc80450eba)) (q (w 0x42423a824b0c4e 0x3641474045999e 0x640088005008a 0x20f4014811c8097) (w 0x5441e402990f6 0x1304014847f023a 0x189c00c84f102f6 0x12c44d8011000a)))) (q (q (q (w 0x8da00ac0490686 0xa3c667804501fe 0x9443d4029800a 0x189c12f828104d6) (w 0x20f4144883d0906 0x54014889b020e 0x44278800502f6 0x4600c80490686)) (q (w 0x5604080750115 0x6625084191415 0x1ee423e825b0065 0xa60b98773027a) (w 0x234a022c10b0ec5 0xbd40b6404b8fca 0x1e7426785150822 0x7c35740538b46))) (q (q (w 0x17e13e889e80b7 0x14da008c5e70021 0x28ba034c049089e 0x281c42183a10b1e) (w 0x72450686ed0a9a 0x18e0e280630842 0x1b42db843111dd 0x80407e80090146)) (q (w 0x131c161834d0a4e 0x1ed43a484cf097e 0x16d423785e70f2a 0xe6c1c48bc91616) (w 0x199c090801104c6 0x1a9451885911166 0x542038c0df0c6a 0x2244038887f0016)))))) (q (q (q (q (q (w 0x18d43528a310b22 0x2852038c0df0022 0x23943d184c712a2 0x37c0908bc90022) (w 0x1d603888d3113e 0x1e6446800b1429 0x1c403a889f0022 0x254442140718bce)) (q (w 0x9a43c484c70bd6 0x211c42280c90022 0x2a8a03ac0df1082 0x1d441d80818016) (w 0x20f4426884f0022 0x1222038c5e700e2 0x343c23189511792 0x48400880250b1e))) (q (q (w 0x1c427884bd01be 0x34240d883f480eb 0x333c37280cd0fbe 0x37c23a84b912a2) (w 0x246002801104c6 0x1b640d881a30a41 0x28c423584cf0d8a 0xce456986a50f62)) (q (w 0x21ec23f889f0c6a 0x1c400880050122 0x179c03a80df0242 0x133c06387aa80eb) (w 0x1f7c684898f0362 0x164c3728307087e 0x12e468789510c26 0x441318475109e)))) (q (q (q (w 0x5a44a6800e8123 0x12f2007c4bb03b2 0x1d441e84f10122 0x9f406f407180e2) (w 0x12fa038c07100eb 0x18942f3884d0eb6 0xa9406f801100e2 0x1c600880710b76)) (q (w 0x64400987150011 0x32a009c475007a 0x1d6c42288470bce 0xf61cd80c9025e) (w 0x90412a828f19a5 0x4dc11b80111166 0x1c401e80670736 0xa3c41e409181be))) (q (q (w 0x24e4208343097e 0xf404889ab0bce 0x4dc038823701be 0x18944c08462807b) (w 0x24600882411106 0x17b441d80811079 0x24406f80110796 0x1c409b8237007a)) (q (w 0xa3c4c0887e8103 0x2db443d40918c4a 0xd0c25f8091095e 0xf404085e70123) (w 0x37c09b8071046e 0x2cec469803d8022 0x1c603880df007a 0x206446800b1191))))) (q (q (q (q (w 0x44038803d00f1 0xf402f80de80e3 0xcb422c403d80e2 0x2560ec801280e3) (w 0x26600884c71979 0x27e2bc8b151799 0x28e45880130f6d 0x110c1808c2f0115)) (q (w 0x2563158094816b 0x1e6205ac3850169 0x22540148845049a 0xa601e816f11a6) (w 0xca060c7cd0c01 0x11f412f403381fe 0x131c4a889fa818f 0x4413180c70eae))) (q (q (w 0x1d8c12689e5007a 0x4413180c70efa 0x1e82065c03d02de 0x11f44268033049a) (w 0x16ec535877b0d06 0x44312803d02de 0x342019c0cb0bce 0x20c07d82c300b2)) (q (w 0x1ba466982770e8a 0x44c3c88d61113a 0x7c412685e718f6 0x1dac41e84d704b6) (w 0x66c0148033113e 0xe6c01e816f0b76 0x1d8a014c01104c6 0x2b4c4224033818e)))) (q (q (q (w 0x7c202cc8d30f72 0x5bc06380330e42 0x32e0088263007a 0x3463ac861f0ef5) (w 0x32c31285e70291 0x32e008803d02de 0x32c3e08cd7109d 0xa46a780590712)) (q (w 0x20f202cc03d02de 0x16444f87b115a6 0xa601e816f0052 0x1d5c02ccc7b02b9) (w 0x135c3ba80c90132 0x32e01e816f0ee6 0xa401e80e902dd 0x11941cf8b8281ab))) (q (q (w 0x131c0ea81530c1e 0x44c3cc813d0132 0x189442281f1049a 0xf40b7839b0022) (w 0x26612080d508fa 0x32408180590f11 0x135c2aa809f1c82 0x2642f3803d02de)) (q (w 0x20f202cc0d50052 0x234204cc8951c82 0x11f430f80ff134e 0xf43b987b904c2) (w 0x34406589fa813f 0x32b43c440cb807a 0x34623e87ab0e0e 0x179c01e814902dd))))))) (q (q (q (q (q (q (w 0x27c72080cb01a2 0x5bc014809900b2 0x83c4644029807a 0x8c00888e50bd6) (w 0xa601485e700b3 0x1e600884d700f1 0x27e3b4800b0ee1 0x27c10481631115)) (q (w 0x179c008803d0bd6 0x32e01e8029127a 0x21ec3b58a730501 0xa400885bb0196) (w 0x1e40b740cb807a 0x8dc3004079807a 0x1da43bd856b0c4a 0x220a068c011007a))) (q (q (w 0x20206ac03d0432 0x32c11180291472 0x1e406a85eb0022 0xf401482ab0052) (w 0x156c44f40298bce 0xf441e822302de 0xa60658029112a 0x12fc03cc5970049)) (q (w 0x4416587630bce 0x27ea065c03d0166 0x3560088597007a 0x6c419e81ff0751) (w 0xf443d5873d1086 0x16406a81a50b02 0x1b9401283070a92 0x12fc25c859712e2)))) (q (q (q (w 0xe6c23a80110c56 0x32c2f3803d0166 0x17ac04f40598052 0x4401e80b30596) (w 0xf440a786fc8197 0x5bc25f809101a2 0xf405984750022 0x16401485e70196)) (q (w 0x20f427a84bc80b3 0x2cc02c88950ed6 0x1d401e80110052 0xecc56c83988023) (w 0x3240e2805c8053 0x16602b8622807b 0x196460980390d75 0x37201cc1cb1392))) (q (q (w 0x10dc020405d8986 0x21f41a1887a8083 0x32e250830280eb 0x1dca068c29f0b71) (w 0x4403940d5834e 0xe424a822c80e7 0x36600882128073 0x44312847d03e9)) (q (w 0x1d3206fc19701bb 0x233c3dc8e01074a 0xce41028e4115a6 0x212a075c01109ae) (w 0x81c075810b0e36 0x41428f80df08fa 0x37e00880d9032e 0x7d4011823d05c9))))) (q (q (q (q (w 0x113c06f847d040e 0x440218197020a 0x37c3c0807e81bf 0x440358011020a) (w 0x1fe292804680d7 0xafc119806d01c1 0x44211406d8022 0x19644e4803881bf)) (q (w 0x1acc37a811502b2 0x199c33489250d0e 0xe62aa865f0cca 0x9ba070c01105c1) (w 0x128c44340ef89d2 0x4844ff829b0cce 0x1440a040fb83a2 0x3f66e487f10436))) (q (q (w 0x1dec02483451099 0x189406040ff80d6 0x40e008826b058a 0x1de46af89f70ed1) (w 0xa3c059877d0206 0x1dcc06d82c504d6 0x39044f141098022 0x157c2cb80c10166)) (q (w 0x1dcc28f809f0c4a 0x11204fc0110212 0x1dcc26b8d5f0272 0xa3c16c875c8183) (w 0x1de2085c011199e 0x42428f809f0182 0x42c059806b0092 0x27e035877d01fe)))) (q (q (q (w 0x4413580db13ed 0x220c552887e8183 0x23e437480588213 0x212c2f7812111fa) (w 0x3243ce838911aa 0x16626b81c505e2 0x16442280ef119d 0xa5c26b817f038a)) (q (w 0x40c2e580c10212 0x42c024809f058a 0x2cfa02cc01101fe 0x1782077c011063a) (w 0x52c39e8411015a 0x19603389ab00ca 0x48408acc29176d 0x13426b8065108a))) (q (q (w 0x148c0dc810901de 0x163c00586250abe 0x1cf2032c0110216 0x1e2402081c5051a) (w 0x154c06f86d70822 0x212c23c8373008e 0x135c008883b01ea 0x147c1e58e170796)) (q (w 0x4840e7874c81df 0x11c36b88450082 0x233c23c83730aca 0x4426b80ef1106) (w 0x70415c867c81df 0x10409082230e92 0x37c36b87951082 0x11e41b98565008e)))))) (q (q (q (q (q (w 0x22e443f88b30aa6 0x106008810b01de 0x135c3ce89ab1095 0x19c0bc82e881df) (w 0x3bc4678845083e 0x10402680ef89ae 0x27c035805900ca 0x10607f810b0092)) (q (w 0x40c026c1931119 0x30444640598016 0x1d542a9867c80cb 0x299447181c5168e) (w 0x11c06f86d70f46 0x4423c83730aca 0x1640908223111a 0x42c45e406580ca))) (q (q (w 0x1ac03288d280d7 0x107c07e4065909e 0x1e8c47181c50aa2 0x36c162826b0b96) (w 0xe2402c81211356 0x104032884f0022 0x22f402480ff013e 0x234c07f80410216)) (q (w 0xc6436a40418082 0x19600884fe80b3 0x9ca035c02b0375 0x3e416f409f837e) (w 0xd2c3e98b2481bf 0x1acc37a802f1716 0x197c3338669124a 0x4406f402f825a)))) (q (q (q (w 0x51c6a380bc81bf 0x88c2aa802f0c6e 0xce40e880670192 0x88c141402f8022) (w 0xad402d81b2817b 0x310c3bc405b8aaa 0xb1a07ac7630ee6 0xbe2aa802f0af2)) (q (w 0x1f240c385d30285 0x14c429782d706f2 0x9ac13f860105be 0x10430180db058a) (w 0xab445040fd8022 0x22bc05e8793005e 0x10428f800b10fa 0x7ca05ec011114a))) (q (q (w 0x3fe00880410c06 0x20fc07e80bd0075 0x1514549403b82de 0x2e743e98b9700ae) (w 0x1aac359890512ce 0x22bc19c8bef0696 0xb140e88041114e 0x14ba02bc01101b6)) (q (w 0x180c2988379030e 0xc1c02b40bd8082 0x36c162826b06da 0x228440d883f0192) (w 0x440b7803b08ea 0x15c01788ae80af 0xec40d84751142 0x10428f883f114a))))) (q (q (q (q (w 0x1b40e3402f82de 0x9d46b187570e5e 0xce46af84d70516 0x123c06f808b089e) (w 0x9ac06d836d060e 0x3043b48773058a 0x4423a80b301b2 0x36401787630efa)) (q (w 0x1b405e403b81fa 0x3640dc81cd038e 0x123c06d80df0116 0x15e00882c504d6) (w 0x71c17d82bf000d 0x298c11d406d8022 0x1f240a182a70586 0x20445e806d0f46))) (q (q (w 0xdb402086030a3e 0x37c04580fd08ea 0xb14135848f01b6 0xcac040c0bd0022) (w 0x15c01d8307005e 0x3f406d836d08ea 0xee00882c504d6 0x212c071806d0f11)) (q (w 0x2041c48d5f09ae 0xec422883b1082 0xdb424784750116 0x9ac06080fd01be) (w 0xbc02080db058a 0x27bc38c403b8022 0xa8c3b4820700af 0x1b600882231c82)))) (q (q (q (w 0x81c0f08b2d0bb9 0xb5c03687730e9a 0x34c19c844f02e6 0x2bb439686a709ae) (w 0x1643c7406d8022 0x2dc405f40819c82 0x1ad403680810f32 0x1b63018aed0e5a)) (q (w 0x6aa040c0110559 0x6c40ef872f1426 0xc6407987590026 0x1da42aa80810eae) (w 0x2cc31581f50ee6 0x42205ec01100da 0x1ee2040c00b0102 0x26ac4598ad3012a))) (q (q (w 0x2c05e86550102 0xce401780410076 0xbcc4be8ce68103 0x26ac111878f16e6) (w 0xabc09540bf8242 0x2ab42ee850f07f2 0x2dc403381c30fd6 0x20405f88830f32)) (q (w 0xbc30180bd0242 0x16ec19c80410076 0x268c49e40818016 0x4244d588b2817b) (w 0x11d405e8655017f 0x113c005808108fa 0x20619c803b005e 0x1b409c81970ef1))))))))) (q (q (q (q (q (q (q (q (w 0x8ba060c04109ae 0xdcc2b280470332 0x2d842c440478022 0x3cc3de86dd0ea2) (w 0x81c087879f0632 0x263407a8c430b8e 0x88c06080b3008e 0xce4020803b005e)) (q (w 0x2a2060c0110102 0x7740aa815b029a 0x1e645b880f30f72 0x4140018207021e) (w 0x304101877300da 0xbc02086030a3e 0x2f2060c0110076 0x113c060847d08ea))) (q (q (w 0x22e2060c03b005e 0x1cb448a8889008e 0x26ac11182f30d4e 0x1aa06cc6550242) (w 0x1e643a682d70562 0x1d3c207827b099e 0x233c45980471106 0x10432a812101b2)) (q (w 0x2fa035c0110672 0x1954035847508f2 0xbc19c80810182 0x8c28c406b8076) (w 0x206008844f0efa 0x2c02540bf80d6 0xbc05f806b0076 0x13dc18b83d48183)))) (q (q (q (w 0x1aac374870f1722 0x161415b82231b32 0x4846fb8363066a 0xc3413340d983a2) (w 0x2e32079c4f30196 0x3cc3648a67061a 0x36619a858501b2 0x30403580ff0095)) (q (w 0x1ae01d802f017e 0x143c1b18ca701b1 0x23ec15b81d1071a 0x2634444888510fe) (w 0x26ac035847508f2 0x48401d80c90082 0x366060802f017e 0xba4302821d01e5))) (q (q (w 0x107c0b082171222 0x220c0e880671006 0x11d423c88b3131a 0x232c46782b700d6) (w 0x2fc09080c101b2 0xec01780c90082 0x27bc07287aa80d7 0x119c14880e30162)) (q (w 0x8ac247800309ae 0x278c020855f0102 0x147c0228389020a 0x443b1847d108a) (w 0x754226814a8163 0x55c0aa80510362 0x33b41088064817f 0x2fc089809f0f56))))) (q (q (q (q (w 0x10420f823b0f12 0x147c02289e3108a 0xadc3b1847d020a 0x1ac01780b11096) (w 0x33b2022c0110076 0x7740aa815b029a 0x43c4278b6f005a 0x2c442580450166)) (q (w 0x1d8c4f1810508fa 0xec01780410c06 0xb6008806b108a 0xc345f781fb1185) (w 0x16bc35d83bd1092 0x4b4088801911f2 0x19c0e884d70b06 0x1cf200cc5550712))) (q (q (w 0x4c3c481df00b6 0x64420862b012a 0x324227840d0f56 0x21141c48067108e) (w 0x147c005883b109e 0x1ac01d802f0082 0xdcc03f400b805a 0x180c28f883b1c2e)) (q (w 0x44035800b0082 0x1fc442480ca8027 0x107c0478a0b003a 0xadc0338389006e) (w 0x4a00cc1d10aa6 0x10400c883b08f2 0x211c01d802f0192 0x2c425802d108a)))) (q (q (q (w 0x14c427401380d6 0x19a446087ab03b2 0x11941ae85770d8e 0x1bfc3c482d70976) (w 0x11c41d801f0d5e 0x154c009884108ea 0xb4005884b056e 0x147c01d806b108a)) (q (w 0xbc0648041089e 0x44171400b8022 0x6600880ec8027 0x17e200ec1cb0f31) (w 0x7e008876b1ac2 0x7c016c34302dd 0x226a017c00b0aca 0xbc168800b19a6))) (q (q (w 0x892017c02d0022 0xde00880db0112 0x164151898500ad 0x1a9c01b822301a6) (w 0x10c44f8aed0e5a 0x1dac44d89e10bf2 0xe6c0058895107a 0xbc2f280110aca)) (q (w 0x2e40718790806f 0x227c04c838909ae 0x10c005889510f6 0xbc01b85e50022) (w 0x129c017800b1476 0x47201bc00b005e 0x225444e80490796 0xd0c024403b8016)))))) (q (q (q (q (q (w 0x213201dc03b0083 0xdc005803b065a 0x2c3f9889e8077 0xdc0058ae10bca) (w 0xb142de40378076 0x44005855f01b6 0x36c64f827e8077 0x12408e84d70272)) (q (w 0x4400585650bf2 0x22546af888e8087 0x21ec44f80458016 0xb4400588950086) (w 0x4400589e10ed6 0x18b470c887a8087 0x16ec278800b008a 0x2c4f0876b113e))) (q (q (w 0x4401b80430c06 0xdc2f2802d006f 0x20f42f2802c806f 0x227a016c0370016) (w 0xb4005888f0796 0x10e3ad8068806f 0x10c005811d0f0d 0x22a016c02d006e)) (q (w 0x10201bc06f00f6 0xb444a80438bca 0xb600580710016 0x1dac4f084830455) (w 0x226c44880110016 0x9fa022c02d0016 0x4416f40478022 0x16e00882e480a7)))) (q (q (q (w 0x3c2032c01105ad 0x4407c40698022 0x1be00882d880d7 0xc7203dc0110219) (w 0x4416e407f8022 0x2560088326811f 0x278a04fc0111335 0x4420140b18022)) (q (w 0x2fe00881e28173 0x2060c011092d 0x4415040018022 0x36600881e48197) (w 0x12b2071c0110955 0x4428140e58022 0x3c6008851081db 0x148a079c0110a31))) (q (q (w 0x442de40f58022 0x3f600885f881f3 0x8d207fc01115c5 0x4413641038022) (w 0x44600882ee821b 0x1b0208bc01108cd 0x442e3411b8022 0x47e00882d0823b)) (q (w 0x1b32091c0110b39 0x442e541278022 0x1de00880768257 0xe92096c011040d) (w 0x44082412f8022 0x4c600886ca820b 0x7aa099c0110865 0x4416241358022))))) (q (q (q (q (w 0x36e00880da8277 0x7d209ec0110415 0x44052413f8022 0x1e0088006814b) (w 0x4602285e5005d 0x552017c5f516f1 0x38c054808b00d2 0xb457f4045873a)) (q (w 0x2c44880410016 0x1cc44e402d805a 0xa9c61b40698016 0x21ec44f873f0672) (w 0x70c03488951356 0x9c30481210036 0x6e005809d01e2 0x3e2013c13b16d9))) (q (q (w 0x9c01d40698276 0x6c43e14027805a 0x133c2d086c50bbe 0x1a9c39689730c3a) (w 0x18ac111812105e6 0x10fc19c8895111e 0x6c00585610bca 0xee0138011005a)) (q (w 0x442f2816b111d 0x9c01d81290016 0x44016801b0016 0x2c2f2889e804f) (w 0xb400880270036 0x22ac005808c8023 0x2c03840118022 0x1da2008c0110037)))) (q (q (q (w 0x189c1b84027823a 0x4ec3008531008e 0x2c43d82c108fe 0x16ec016804301b6) (w 0x2c0b2402d8022 0x69c13e88a48077 0xb6008802d0076 0x2c06d826b00d1)) (q (w 0x118a016c02d0736 0x44016809d034e 0x17940b2403b8016 0xec0058011005a) (w 0x2c02f88ae8023 0xc2005c01b0022 0x2a404b813d06ea 0x55c05281d503b6))) (q (q (w 0x2240f780e7008a 0x1662008c10508f6 0xf44e480d7028a 0x1ec045401b92ce) (w 0x4f4029402d80d6 0x2e7400d403180f6 0x1abc35989050cc6 0x178c024401b8d56)) (q (w 0x194201dc00b1146 0x2c4ef403d8016 0x1d5c02c87628087 0xec2022c11f0ee6) (w 0x1dbc3a481cd00c2 0x4ec1318a0280b3 0x384305809480bf 0x94a030c27901fa))))))) (q (q (q (q (q (q (w 0x2b441bd80cb011e 0x1cbc30982c3069a 0x13ec13b84930822 0x6e463d86e909ee) (w 0x31c49e80310ee6 0x135c131862500be 0x2c09d812b0076 0x55c044888880d3)) (q (w 0xf5c374811318f6 0x72c04a849309ee 0x1de404f879f1ac6 0x47c0958069119e) (w 0xec020813b09ae 0x232c00d87da80d3 0xce45f981090f32 0x18944c083cb0e76))) (q (q (w 0xec09080c909ae 0x233a00dc12b03a2 0x1a4010801b0796 0x184a00dc13b0076) (w 0x104456882590196 0x13ec16180830926 0x9dc0e5818909ee 0x31ec00c86e90c12)) (q (w 0xf2c131893d0ed6 0x225444d8d6100be 0x4ec26b801b013a 0xca00cc03b0082) (w 0x212c08f82630c4a 0x168411f401b907a 0x104439e82c315a2 0x15341c4818500c6)))) (q (q (q (w 0x32442187890212 0x18940e888451302 0x135c131884d0256 0x212c005803b0276) (w 0x20f402080190036 0x91a00cc0410032 0xafc0ce83c90852 0x36409380b9180a)) (q (w 0x6e005803100ca 0xce25281170ead 0x3b405783491b3d 0x17e0058105012a) (w 0x4402f81af09f1 0x1cac4b38043021a 0xc401d84d712e6 0x4ec301801b0066))) (q (q (w 0x277a008c00b04c6 0x46005801108fa 0x358c027862d027d 0x6430180110ef2) (w 0x4601d875b089e 0xea00dc27d0ed5 0x4401e40318eb6 0x4f408640118032)) (q (w 0x1ff2019c00b01e6 0x4400c80438016 0x662ca82148023 0xabc18a81ad0af5) (w 0x31ca027c1d109ae 0x17e52086f70616 0x2c6434682a917ed 0x128c0d684990616))))) (q (q (q (q (w 0x135c02f81d109ae 0x184a02fc04f03a2 0x1864031c06f01ee 0xb43bc86250ad6) (w 0x1da2034c00b020a 0x212a038c88901ba 0x4b430c88cf0302 0x6043b1407389ae)) (q (w 0x1ce26b80730ee6 0x11f408280eb1095 0x1c4074812d01ba 0x4401d811f00e6) (w 0x124c31281b680e3 0x48439d8021048a 0x184400c80128043 0x117c02e8429026a))) (q (q (w 0xb2009c00b0182 0x189430c801300c6 0x11e42b58021109a 0xf2c42540198016) (w 0x42200cc019119e 0xec26b8121022a 0x230c02f402183a2 0x13c01c8a9f0e0a)) (q (w 0x1e2403384ef05e2 0x32441d8847108a 0x189407a81d109ae 0xe407788888073) (w 0x1c400c8021109a 0x38200cc0110076 0x30410a4021825a 0x3cc0108039850e)))) (q (q (q (w 0x86005810508f2 0x2d4354405f8ec6 0x1c842a78065157a 0x1dc43b980450e5e) (w 0x44c23c856b0042 0x41402b40458016 0x2ecc0228779025a 0x177456986f912ce)) (q (w 0x25cc19c87270e56 0x135c1cd805f01a6 0x180c22780110076 0x11f405e40458032) (w 0x10c227803b00da 0x11600c8011008a 0x11401d875b0085 0xf2c41e40198032))) (q (q (w 0x225444d856b003e 0x26403a401f8082 0x6401e8041003e 0x182008c03b0022) (w 0x220409681050272 0x660058771117e 0x7e082813b00c1 0x761c8801d19f9)) (q (w 0x22fc23e8d5f0031 0x6600584d70ee2 0x2f8a019c01f0065 0x9e41d18045810e) (w 0xcc3b481b90e5e 0x1c9c37c8baf070a 0x168c640893d1c16 0xec26b8d5f0a96)))))) (q (q (q (q (q (w 0xce40088103089e 0x1dcc23e803280af 0xec08f801900ae 0x62019c0310022) (w 0x135c08f8103003a 0xc401980110076 0x7600588428033 0x1d8c49e801f1075)) (q (w 0x57a00fc71b089e 0x1cb418a821f0ce6 0xcf46418b551ade 0x4bc0ab87ab0226) (w 0x106c212873d010a 0x124c02e80c507da 0x1e2415b81cb08be 0x135c0828847108a))) (q (q (w 0x2c2ac85bb0206 0x7405880c90ec6 0x35f449e401f803e 0x113c08f801f08fa) (w 0x1cf40228958803f 0x357c705883b04f2 0x2dc1c285a30a96 0x20ea019c4d7003a)) (q (w 0x21146af803308f2 0x4400c801f03a2 0x29c4ab40338076 0xccc3c484d7009e) (w 0xadc3918bf70676 0x2dc1ab810309ae 0x154c2d18265003a 0x7c42281d109ae)))) (q (q (q (w 0xec00c884d0066 0x4fc3b440198022 0x113c49e860104f2 0x11f409f401d8276) (w 0x7e1cd8d5f0ee6 0x4fc098803901c1 0x7406a812d020a 0x2c227801f127a)) (q (w 0x180c316803b0eb6 0x10c00885bb0032 0x38d45d740198032 0x1c9c0a086f9027a) (w 0x320449e80890436 0xce4018801b068e 0x9e409d889309ae 0x10444a8d5f00ea))) (q (q (w 0x2c00c803b0022 0x6e00c8041107a 0x225400d81391079 0x4401d84d70082) (w 0x6401e40118032 0x2a6c48940118022 0x2e7c1c7865f0452 0xe242a68c011b92)) (q (w 0x1ac05a40198242 0x88c00988fb00b2 0x11e42b5813b0a9e 0xce400c887f0122) (w 0x22d442e80b31162 0xc0dc87951166 0x22ec01d862501ea 0x44420800b0022))))) (q (q (q (q (w 0x832009c0111172 0x9e408d8a97002a 0x86c11483071536 0xe3c09d891910fe) (w 0x48419c801908da 0x22d442e80b30722 0x22cc458854b0b46 0x40c00181b90f2a)) (q (w 0x4401d88bb0026 0x178c00888410016 0x1d4c00580111162 0x228a001c00b0022) (w 0x1bc66740118016 0xa3c009c4b90c26 0xc46386290fa2 0x2a200cc00b118a))) (q (q (w 0x6e0aa815b00fa 0x120c3b2813f1889 0xc3158771025a 0x98c300401d8016) (w 0x2a3c3cb401f8276 0x241400781b10d56 0xbc17987b70146 0x13c423a801f0446)) (q (w 0xce445f80030c56 0x3114005801d0242 0x2c00c88c50022 0x2f0a007c00b1086) (w 0x15425f4011805a 0x3c2f1800309e2 0x178c00740199156 0x41400d401d800a)))) (q (q (q (w 0x6200dc1dd08ee 0x94048401f84fa 0x4ec2788093000a 0xc00c85e30016) (w 0x1a4667402f801e 0x1684163403188ea 0x153c3bb8031050a 0x842b580b10ee6)) (q (w 0x18ac0078b6d087e 0xc6005802f0006 0x4fc3b180790995 0x3c23a8031004e) (w 0x1eea018c0030c56 0xefc16380290b42 0x1dcc083854f04e2 0x10fc2b5812d0162))) (q (q (w 0x18ac0078b6d08fe 0xce005802f0006 0xe600580250659 0xc40198027003a) (w 0x4c26540278006 0x25c4037845e8027 0x11d4315828f0972 0xc6001800f0996)) (q (w 0xce40e18c0b05d5 0x153c11187f50242 0x118c19680e50c12 0xbc00c800f000a) (w 0x15ac21f8031004e 0x34465140198006 0xefc01483e70f76 0x15ac00c860304e2)))))))) (q (q (q (q (q (q (w 0xc315847f087e 0x1d200cc00b0062 0x178c013c0050072 0x3c00180310032) (w 0x660858002801f 0x226a00ec003003a 0x3e007801d003e 0x17a441e88951886)) (q (w 0x210c0d388be803b 0x2ea00fc00b001e 0x26c0f3802b0106 0x6f40d082a70e96) (w 0x138c0da812516c6 0x6c3cb87b70632 0x1ad401d810f00ee 0x1448a872d0ce6))) (q (q (w 0x22fc001813b051e 0x6e005800f0672 0x1a9c00d86350ee1 0x22fc00f89150e5a) (w 0xec00788430672 0x6425f85e30016 0x65200cc00309e2 0x12fc013862708fe)) (q (w 0xf409d800309e2 0x156400e40038032 0x3c00c8003003e 0x257435581768007) (w 0x3e19b858b0e1a 0x197c06180170001 0x1364007870d12ba 0x3ea000c1d10242)))) (q (q (q (w 0x142c5448bad0836 0xd408c400f83a2 0x1364000870d0cbe 0x48466e87ee8003) (w 0x1a9c3348220802f 0x6609086f50d6a 0x2a5400dc22713f9 0x1a4c01f8a89062a)) (q (w 0x6427d8a75082e 0x1f3c00b83350662 0x5e25181d10242 0x1354544801b01f5) (w 0x1f3c251801709e6 0x337200bc1d10242 0x13dc3748019066a 0x8c079401b83a2))) (q (q (w 0xc6278003089e 0xc536401d8016 0xc00e877c803f 0x11c11980be803b) (w 0x9e400a829d0282 0x1a00ac13b01be 0xb405f807f057e 0x4ec1318053008e)) (q (w 0x5c00c8a42800f 0x16c05f88af0526 0x4ac0dc87a311ba 0x239414788bd026e) (w 0x5c14d40278006 0x9c066803b0242 0x223400388e3083e 0x22f43d181b9002a))))) (q (q (q (q (w 0x4ec472828f0256 0x213c00e81370192 0x8c2f1800311ba 0x2c001889f1192) (w 0x2c0018c16800f 0xc5368006802b 0x2db447140078016 0x227a00ec003117a)) (q (w 0xc3be888d0042 0xcdc0804021800e 0x63c0914027800e 0x2401b8be10222) (w 0x110c15889890142 0x19409980ad03ae 0x14405587548053 0x1f0421483b90052))) (q (q (w 0x7440008009070a 0x26242a7822311f6 0x11e42b588d30562 0x2234464887700ca) (w 0x5c409088e30046 0x2c00180070042 0x1c15a81a88003 0xee402882488053)) (q (w 0xe1401487550886 0x234c2a7822311f6 0x1e8c0e284790ad6 0x840b881210002) (w 0xc471888d1192 0xc427800b000e 0x7431580128003 0x445e88e31192)))) (q (q (q (w 0x227c001800b111a 0xc04040018006 0x4c02581708027 0xc42788bd0736) (w 0x4e000800b000e 0x4e0098003113d 0x213c0128015023d 0x2c00180130002)) (q (w 0xc2f880068027 0x4c2000c0130002 0xc011877d01fe 0x2e3406786ae8027) (w 0x13f4007800d1b06 0x5c3e780190036 0x237447281030f46 0x23242ac838f1bee))) (q (q (w 0x234c0e88363066a 0xc00381710242 0x213c00985e30016 0x32400088c9117a) (w 0x1f02006c00b0006 0x1ddc01380091c8e 0x14740d8884f11a6 0x443138935060a)) (q (w 0x11cc00280490972 0x2c00182b70b76 0x4001888d000e 0xc44f8015001a) (w 0x1c001804c8003 0x41cd80130076 0xb003e 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h28 h32 h44 h58 h64 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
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
  have good : Claims4 f s2743220 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,(R u101 Z1987 101),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z183,Z4106,Z183,Z183⟩,(R u85 Z1103 85),Z2267,Z3508⟩,⟨Z499,(R u85 Z1475 85),Z2464,Z3791⟩,⟨Z698,Z1762,Z2764,Z3941⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,Z2029,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z333,(R Z4124 u107 107),Z333,Z333⟩,(R u85 Z1168 85),Z2343,Z3575⟩,⟨Z522,Z1536,Z2560,Z3875⟩,⟨Z749,(R Z1840 u44 44),Z2806,Z3959⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4056 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1014 u28 28),Z2055,Z3328⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2371,Z3654⟩,⟨(R (R Z588 u28 28) u44 44),Z1571,(R (R Z2616 u49 49) u59 59),Z3905⟩,⟨Z788,(R u101 Z1890 101),(R Z2880 u64 64),(R Z3980 u127 127)⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,(R u85 Z1060 85),(R (R Z2167 u105 105) u122 122),Z3433⟩,⟨⟨Z475,Z4163,Z475,Z475⟩,(R (R Z1337 u89 89) u122 122),Z2399,Z3722⟩,⟨Z622,Z1724,Z2685,Z3923⟩,⟨Z814,(R u101 Z1934 101),Z2911,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R u101 Z1997 101),Z3199⟩,⟨⟨Z187,Z4110,Z187,Z187⟩,(R u85 Z1108 85),(R u37 Z2278 37),Z3514⟩,⟨Z503,(R u32 Z1501 32),Z2471,Z3820⟩,⟨Z707,Z1773,Z2769,(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,Z2043,Z3304⟩,⟨⟨Z344,(R Z4128 u107 107),Z344,Z344⟩,(R u32 Z1187 32),Z2354,Z3602⟩,⟨Z534,Z1546,Z2583,Z3884⟩,⟨Z772,(R Z1844 u44 44),Z2814,Z3964⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1030,Z2059,Z3339⟩,⟨⟨(R u65 Z443 65),(R Z4147 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,Z2375,Z3663⟩,⟨Z594,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2647,Z3909⟩,⟨Z792,(R u101 Z1895 101),(R Z2884 u64 64),Z3984⟩⟩,⟨⟨⟨Z164,Z4092,Z164,Z164⟩,(R u85 Z1066 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3439⟩,⟨Z480,Z1358,(R (R Z2429 u107 107) u127 127),Z3758⟩,⟨Z648,Z1728,Z2689,Z3928⟩,⟨(R Z824 u96 96),(R u101 Z1938 101),(R u58 (R u57 Z2954 57) 58),(R Z4004 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,Z929,Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z262,Z4115,Z262,Z262⟩,Z1128,(R (R Z2325 u105 105) u125 125),Z3524⟩,⟨Z507,(R u32 Z1512 32),Z2477,Z3828⟩,⟨Z719,Z1787,Z2792,Z3950⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,Z962,Z2047,Z3318⟩,⟨⟨Z397,Z4133,Z397,Z397⟩,(R u32 Z1196 32),Z2361,Z3617⟩,⟨(R (R Z561 u91 91) u107 107),(R u32 Z1554 32),(R (R Z2591 u113 113) u122 122),Z3896⟩,⟨Z777,Z1863,Z2829,Z3970⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,Z1036,Z2135,Z3388⟩,⟨⟨Z462,(R Z4152 u115 115),Z462,Z462⟩,Z1288,Z2383,Z3670⟩,⟨Z612,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2653,Z3914⟩,⟨(R u32 Z796 32),(R u101 (R Z1904 u69 69) 101),Z2899,Z3992⟩⟩,⟨⟨⟨Z175,Z4096,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2196 u41 41) u59 59),Z3465⟩,⟨Z488,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2435,Z3762⟩,⟨(R Z669 u69 69),Z1750,(R u124 Z2693 124),Z3932⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),(R u124 (R u123 Z3084 123) 124),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4033 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,Z934,Z2022,Z3231⟩,⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1142 21),Z2333,Z3568⟩,⟨Z518,(R u32 Z1516 32),Z2485,Z3854⟩,⟨Z723,(R (R Z1817 u107 107) u115 115),Z2797,(R Z3954 u115 115)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4052 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1001,Z2051,Z3323⟩,⟨⟨Z403,Z4137,Z403,Z403⟩,Z1201,Z2367,Z3632⟩,⟨Z566,(R u32 Z1560 32),Z2601,Z3900⟩,⟨(R u32 Z783 32),Z1869,(R (R Z2858 u115 115) u127 127),(R Z3974 u115 115)⟩⟩,⟨⟨⟨Z152,(R Z4083 u107 107),Z152,Z152⟩,Z1040,Z2158,Z3417⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,Z1326,Z2389,Z3715⟩,⟨Z616,(R u101 (R u65 Z1692 65) 101),Z2660,Z3919⟩,⟨Z807,(R u37 Z1909 37),Z2907,Z3996⟩⟩,⟨⟨⟨Z179,(R Z4102 u127 127),Z179,Z179⟩,(R u21 Z1080 21),(R u124 Z2263 124),Z3491⟩,⟨Z495,(R u124 Z1435 124),(R Z2459 u64 64),Z3784⟩,⟨Z687,Z1755,(R u37 (R u21 Z2716 21) 37),Z3936⟩,⟨Z894,(R u37 Z1972 37),(R u124 Z3095 124),(R Z4015 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4021,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,(R u101 Z1988 101),Z3158⟩,⟨⟨Z184,(R Z4107 u115 115),Z184,Z184⟩,(R u85 Z1105 85),(R u124 Z2268 124),Z3509⟩,⟨Z500,(R u85 Z1481 85),Z2465,Z3792⟩,⟨Z700,Z1763,Z2765,Z3942⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,Z2030,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z334,(R Z4125 u107 107),Z334,Z334⟩,(R u85 Z1169 85),Z2344,Z3577⟩,⟨Z528,Z1543,(R Z2564 u49 49),Z3880⟩,⟨Z754,Z1841,Z2811,(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4057 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1015 u28 28),Z2056,Z3333⟩,⟨⟨(R u1 Z411 1),Z4143,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1220,Z2372,Z3656⟩,⟨(R (R Z589 u28 28) u44 44),Z1572,(R (R Z2618 u49 49) u59 59),Z3906⟩,⟨(R u32 Z789 32),(R u101 Z1891 101),(R Z2881 u64 64),Z3981⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,(R u85 Z1061 85),(R (R Z2168 u105 105) u122 122),Z3434⟩,⟨⟨Z476,(R Z4164 u127 127),Z476,Z476⟩,(R (R Z1338 u89 89) u122 122),Z2401,Z3724⟩,⟨(R Z644 u5 5),Z1725,Z2686,(R Z3924 u91 91)⟩,⟨Z816,(R u101 Z1935 101),(R u58 (R u57 Z2951 57) 58),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R u101 Z1998 101),Z3200⟩,⟨⟨Z188,Z4112,Z188,Z188⟩,(R u85 Z1109 85),(R u101 Z2304 101),Z3515⟩,⟨Z504,(R u32 Z1503 32),Z2472,Z3823⟩,⟨Z709,Z1774,Z2777,Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4043 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,Z2044,(R u124 Z3307 124)⟩,⟨⟨Z378,(R Z4129 u107 107),Z378,Z378⟩,(R u32 Z1190 32),Z2356,Z3614⟩,⟨Z538,(R Z1547 u96 96),Z2586,Z3885⟩,⟨Z773,Z1848,Z2815,(R Z3965 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4061 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1031,Z2060,Z3341⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4148 u115 115),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R Z1229 u96 96),Z2376,Z3665⟩,⟨Z597,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2648,Z3910⟩,⟨(R u32 Z793 32),(R u101 Z1896 101),(R Z2885 u64 64),(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R u85 Z1068 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3447⟩,⟨Z481,(R (R Z1362 u25 25) u28 28),(R (R Z2431 u107 107) u127 127),Z3759⟩,⟨Z657,Z1735,(R u124 Z2690 124),Z3929⟩,⟨(R Z827 u96 96),(R u101 Z1939 101),(R u58 (R u57 Z2955 57) 58),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,Z930,Z2016,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z287,Z4116,Z287,Z287⟩,Z1129,Z2329,Z3525⟩,⟨Z512,(R u32 Z1513 32),Z2482,Z3829⟩,⟨Z720,Z1788,Z2793,(R Z3951 u107 107)⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z968,Z2048,Z3319⟩,⟨⟨Z400,(R Z4134 u115 115),Z400,Z400⟩,(R u32 Z1197 32),Z2362,Z3618⟩,⟨(R (R Z563 u91 91) u107 107),(R u32 Z1557 32),(R (R Z2592 u113 113) u122 122),Z3897⟩,⟨Z778,Z1865,Z2830,(R Z3971 u107 107)⟩⟩,⟨⟨⟨Z146,Z4080,Z146,Z146⟩,Z1037,(R (R Z2139 u41 41) u44 44),Z3399⟩,⟨⟨Z463,(R (R Z4153 u115 115) u127 127),Z463,Z463⟩,Z1305,Z2385,Z3680⟩,⟨Z613,Z1659,Z2654,Z3916⟩,⟨(R u32 Z797 32),(R u37 Z1906 37),Z2900,Z3993⟩⟩,⟨⟨⟨Z176,Z4099,Z176,Z176⟩,Z1076,Z2260,Z3467⟩,⟨Z489,(R (R Z1366 u28 28) u59 59),Z2437,Z3763⟩,⟨Z671,Z1752,(R Z2696 u115 115),(R Z3933 u115 115)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),(R u124 (R u123 Z3085 123) 124),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4034 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z2025,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,(R u21 Z1143 21),Z2340,Z3569⟩,⟨Z519,Z1525,Z2486,Z3861⟩,⟨Z724,Z1818,Z2802,Z3955⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4053 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1010 u28 28),Z2052,Z3325⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R u32 Z1202 32),Z2368,Z3645⟩,⟨Z567,(R u32 Z1562 32),Z2604,Z3901⟩,⟨Z784,Z1870,Z2859,Z3976⟩⟩,⟨⟨⟨Z155,(R Z4084 u107 107),Z155,Z155⟩,Z1041,Z2161,Z3427⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,Z1328,Z2390,Z3716⟩,⟨Z617,(R u101 (R u65 Z1698 65) 101),Z2663,Z3920⟩,⟨Z808,(R u37 Z1913 37),Z2908,(R Z3997 u107 107)⟩⟩,⟨⟨⟨Z180,Z4103,Z180,Z180⟩,(R u21 Z1081 21),Z2264,Z3495⟩,⟨Z496,(R u124 Z1436 124),(R (R Z2460 u44 44) u64 64),Z3786⟩,⟨Z690,Z1758,(R u101 (R u85 Z2736 85) 101),Z3938⟩,⟨Z895,Z1983,(R u124 Z3096 124),(R Z4016 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,(R u101 Z1995 101),Z3178⟩,⟨⟨Z185,Z4108,Z185,Z185⟩,(R u85 Z1106 85),(R u124 Z2269 124),Z3510⟩,⟨Z501,(R u85 Z1487 85),Z2466,Z3816⟩,⟨Z701,Z1765,Z2767,Z3943⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4040 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,Z946,Z2031,(R u124 Z3301 124)⟩,⟨⟨Z335,(R (R Z4126 u107 107) u115 115),Z335,Z335⟩,Z1180,Z2345,Z3578⟩,⟨Z531,Z1544,Z2579,Z3881⟩,⟨Z763,(R Z1842 u44 44),Z2812,Z3962⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4058 u91 91) u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,Z2057,Z3335⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,Z2373,Z3658⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2619 u59 59),Z3907⟩,⟨Z790,(R u101 Z1892 101),Z2882,Z3982⟩⟩,⟨⟨⟨Z160,(R Z4089 u115 115),Z160,Z160⟩,(R u85 Z1064 85),(R Z2169 u122 122),Z3436⟩,⟨⟨Z477,(R Z4167 u127 127),Z477,Z477⟩,(R (R Z1339 u89 89) u122 122),Z2412,Z3746⟩,⟨Z645,Z1726,(R u124 Z2687 124),Z3926⟩,⟨Z818,(R u101 Z1936 101),(R u58 (R u57 Z2952 57) 58),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R u101 Z1999 101),Z3204⟩,⟨⟨Z190,(R Z4113 u127 127),Z190,Z190⟩,(R u85 Z1110 85),(R u101 Z2311 101),Z3521⟩,⟨Z505,(R u32 Z1504 32),Z2474,Z3825⟩,⟨Z713,Z1782,Z2778,Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,Z957,Z2045,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z386,(R Z4131 u107 107),Z386,Z386⟩,(R u32 Z1191 32),Z2358,Z3615⟩,⟨Z539,(R Z1550 u96 96),(R (R Z2588 u113 113) u122 122),Z3886⟩,⟨Z774,Z1850,Z2823,Z3967⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4063 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1032,Z2061,Z3351⟩,⟨⟨Z459,(R Z4149 u115 115),Z459,Z459⟩,(R Z1230 u96 96),Z2379,Z3666⟩,⟨Z600,(R (R u32 Z1630 32) u64 64),Z2650,(R Z3911 u115 115)⟩,⟨(R u32 Z794 32),(R u101 Z1898 101),Z2897,(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,(R u85 Z1069 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3452⟩,⟨Z484,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2433 u107 107) u127 127),Z3760⟩,⟨(R Z665 u69 69),Z1737,(R u124 Z2691 124),(R Z3930 u107 107)⟩,⟨(R Z829 u96 96),Z1958,(R u58 (R u57 Z2956 57) 58),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4030,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,Z2017,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z288,(R Z4117 u115 115),Z288,Z288⟩,(R u21 Z1131 21),Z2330,Z3563⟩,⟨Z515,(R u32 Z1514 32),Z2483,Z3830⟩,⟨Z721,Z1798,Z2794,Z3952⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4049 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z988 u91 91) u115 115),Z2049,Z3321⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,(R u32 Z1199 32),Z2365,Z3619⟩,⟨(R (R Z564 u91 91) u107 107),(R u32 Z1558 32),(R Z2593 u122 122),Z3898⟩,⟨(R u32 Z780 32),Z1866,Z2832,Z3972⟩⟩,⟨⟨⟨Z149,Z4081,Z149,Z149⟩,Z1038,Z2154,Z3412⟩,⟨⟨Z466,Z4154,Z466,Z466⟩,(R (R Z1309 u25 25) u28 28),Z2387,Z3708⟩,⟨Z614,(R u37 (R u1 Z1666 1) 37),Z2657,(R Z3917 u127 127)⟩,⟨Z804,(R u37 Z1907 37),Z2905,Z3994⟩⟩,⟨⟨⟨Z177,Z4100,Z177,Z177⟩,(R u21 Z1077 21),(R u124 Z2261 124),Z3488⟩,⟨Z491,(R (R Z1367 u25 25) u59 59),(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨Z683,Z1753,Z2700,Z3934⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),(R u124 (R u123 Z3087 123) 124),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,Z2026,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z326 u5 5),Z4122,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1156 85),Z2341,Z3570⟩,⟨Z520,Z1532,Z2487,Z3868⟩,⟨Z745,Z1831,Z2803,Z3956⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4054 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1011 u28 28),Z2053,Z3326⟩,⟨⟨Z405,(R Z4140 u127 127),Z405,Z405⟩,Z1214,Z2369,Z3651⟩,⟨Z570,(R u32 Z1563 32),Z2613,(R Z3902 u91 91)⟩,⟨(R u32 Z785 32),(R u37 (R Z1888 u5 5) 37),Z2869,Z3977⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,(R u21 Z1044 21),(R (R Z2164 u105 105) u122 122),Z3428⟩,⟨⟨Z473,(R Z4160 u127 127),Z473,Z473⟩,Z1331,Z2392,Z3719⟩,⟨Z618,Z1712,Z2666,Z3921⟩,⟨Z810,(R u101 Z1932 101),Z2909,(R Z3998 u107 107)⟩⟩,⟨⟨⟨Z181,(R Z4104 u107 107),Z181,Z181⟩,(R u21 Z1083 21),(R u124 Z2265 124),Z3501⟩,⟨Z497,(R u124 Z1440 124),(R (R Z2461 u44 44) u64 64),Z3787⟩,⟨Z692,Z1760,(R u101 (R u85 Z2742 85) 101),(R Z3939 u127 127)⟩,⟨Z897,(R u101 Z1985 101),(R u124 Z3097 124),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4023,(R u65 Z22 65),(R u65 Z22 65)⟩,Z920,(R u101 Z1996 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z186,Z4109,Z186,Z186⟩,(R u85 Z1107 85),(R Z2271 u107 107),Z3512⟩,⟨Z502,Z1500,Z2469,Z3817⟩,⟨Z703,Z1770,Z2768,Z3944⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,Z953,Z2042,(R u124 Z3302 124)⟩,⟨⟨Z336,(R Z4127 u107 107),Z336,Z336⟩,Z1182,Z2353,Z3579⟩,⟨Z532,Z1545,Z2580,Z3883⟩,⟨Z765,(R Z1843 u44 44),Z2813,Z3963⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4059 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,Z2058,Z3337⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,Z2374,Z3660⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 (R Z1627 u28 28) 32),(R (R Z2620 u49 49) u59 59),(R Z3908 u107 107)⟩,⟨(R u32 Z791 32),(R u101 Z1894 101),(R Z2883 u64 64),Z3983⟩⟩,⟨⟨⟨Z161,(R Z4090 u115 115),Z161,Z161⟩,(R u85 Z1065 85),Z2188,Z3437⟩,⟨Z478,(R Z1340 u122 122),Z2417,Z3756⟩,⟨Z647,Z1727,(R u124 Z2688 124),Z3927⟩,⟨Z821,(R u101 Z1937 101),(R u58 (R u57 Z2953 57) 58),(R Z4003 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4027 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z2009,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z258,(R Z4114 u107 107),Z258,Z258⟩,(R u85 Z1111 85),(R u101 Z2317 101),Z3522⟩,⟨Z506,(R u32 Z1511 32),Z2476,Z3826⟩,⟨Z717,Z1785,Z2790,Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z959,Z2046,Z3317⟩,⟨⟨Z396,(R (R Z4132 u107 107) u127 127),Z396,Z396⟩,(R u32 Z1193 32),Z2359,Z3616⟩,⟨Z543,Z1553,(R (R Z2589 u113 113) u122 122),Z3895⟩,⟨Z775,Z1851,Z2824,Z3969⟩⟩,⟨⟨⟨Z139,(R (R Z4064 u91 91) u127 127),Z139,Z139⟩,Z1033,Z2117,Z3353⟩,⟨⟨Z460,(R Z4150 u115 115),Z460,Z460⟩,(R Z1232 u96 96),Z2382,Z3668⟩,⟨Z603,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2651,Z3913⟩,⟨Z795,(R u101 Z1901 101),Z2898,Z3991⟩⟩,⟨⟨⟨Z174,Z4095,Z174,Z174⟩,(R u85 Z1073 85),(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨Z486,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2434 u107 107) u127 127),Z3761⟩,⟨(R Z666 u69 69),Z1749,Z2692,Z3931⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R u124 (R u123 Z3083 123) 124),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,Z933,Z2019,(R Z3210 u122 122)⟩,⟨⟨(R Z297 u69 69),Z4118,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1133 21),Z2332,Z3564⟩,⟨Z516,(R u32 Z1515 32),Z2484,Z3832⟩,⟨Z722,(R (R Z1815 u107 107) u115 115),Z2796,Z3953⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4051 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,Z2050,Z3322⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,(R u32 Z1200 32),Z2366,Z3620⟩,⟨Z565,(R u32 Z1559 32),Z2600,Z3899⟩,⟨Z781,Z1868,Z2842,Z3973⟩⟩,⟨⟨⟨Z150,Z4082,Z150,Z150⟩,Z1039,Z2156,Z3415⟩,⟨⟨Z470,Z4155,Z470,Z470⟩,Z1325,Z2388,Z3712⟩,⟨Z615,(R u37 (R u1 Z1672 1) 37),Z2659,Z3918⟩,⟨Z805,(R u37 Z1908 37),Z2906,Z3995⟩⟩,⟨⟨⟨Z178,(R Z4101 u127 127),Z178,Z178⟩,(R u21 Z1078 21),Z2262,Z3489⟩,⟨Z492,Z1434,(R (R Z2458 u44 44) u64 64),Z3783⟩,⟨Z684,Z1754,(R u37 (R u21 Z2710 21) 37),Z3935⟩,⟨Z883,(R u37 Z1971 37),(R u124 (R u123 Z3088 123) 124),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,Z2028,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z331,(R Z4123 u127 127),Z331,Z331⟩,(R u85 Z1159 85),Z2342,Z3572⟩,⟨Z521,Z1533,Z2541,Z3874⟩,⟨Z747,(R Z1839 u44 44),Z2804,Z3957⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4055 u91 91) u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1013 u28 28),Z2054,Z3327⟩,⟨⟨Z406,(R Z4141 u115 115),Z406,Z406⟩,Z1215,Z2370,Z3652⟩,⟨Z576,Z1566,(R (R Z2615 u49 49) u59 59),Z3904⟩,⟨(R u32 Z787 32),(R u101 Z1889 101),Z2878,Z3979⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2166 u105 105) u122 122),Z3432⟩,⟨⟨Z474,(R Z4161 u127 127),Z474,Z474⟩,(R (R Z1336 u89 89) u122 122),Z2394,Z3721⟩,⟨Z621,Z1723,(R u124 Z2684 124),Z3922⟩,⟨Z812,(R u101 Z1933 101),Z2910,Z3999⟩⟩,⟨⟨⟨Z182,Z4105,Z182,Z182⟩,(R u21 Z1085 21),(R u124 Z2266 124),Z3505⟩,⟨Z498,(R (R Z1441 u91 91) u96 96),Z2463,Z3789⟩,⟨Z697,Z1761,Z2753,Z3940⟩,⟨Z898,(R u101 Z1986 101),(R u124 Z3098 124),(R Z4018 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
