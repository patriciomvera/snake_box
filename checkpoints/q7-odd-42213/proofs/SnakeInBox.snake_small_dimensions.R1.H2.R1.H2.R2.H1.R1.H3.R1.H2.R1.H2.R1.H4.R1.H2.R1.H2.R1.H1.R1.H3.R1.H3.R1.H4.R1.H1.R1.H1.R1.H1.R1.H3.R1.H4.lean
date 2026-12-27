import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10939924496) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 127007486173319) (lf 132506789388489)) (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (lf 62125695639569) (lf 53331750395977) (lf 9445818464107210014928)) (node (node (lf 17044108140563) (lf 126455917625396) (lf 17044108140563) (lf 17044108140563)) (lf 101717107974313) (lf 14967087323) (lf 1153061709118554334)) (node (node (lf 999886538786652302) (lf 14362173526) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115691405471) (lf 1153045214564942032) (lf 3473717))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (lf 128105521160357) (lf 13490512009) (lf 68727060930637)) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607913) (lf 123709085524113) (lf 991287)) (node (node (lf 100615985488019) (lf 15772074038) (lf 100615985488019) (lf 100615985488019)) (lf 136902151184537) (lf 123709890977949) (lf 141304224751841)) (node (node (lf 4362313753) (lf 15772450916) (lf 4362313753) (lf 4362313753)) (lf 9371810785588751483038) (lf 1062977070778040484) (lf 3162443))) (node (node (node (lf 10134610055) (lf 10201423896) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 1335403) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 14161584277) (lf 17114816731)) (node (node (lf 828746454143238280) (lf 138551351017536) (lf 828746454143238280) (lf 828746454143238280)) (lf 1548349) (lf 53332690001999) (lf 3227907)) (node (node (lf 1859747) (lf 16913358972) (lf 1859747) (lf 1859747)) (lf 1153027620231151792) (lf 1071983720075411622) (lf 3391845))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 10268876947) (lf 123156577386536) (lf 10268876947) (lf 10268876947)) (lf 846777897163456660) (lf 1761433) (lf 1153060609606910140)) (node (node (lf 121506572230797) (lf 16913031292) (lf 121506572230797) (lf 121506572230797)) (lf 106115557073053) (lf 122609976598687) (lf 3211559)) (node (lf 6641602578041397330052) (lf 125907571875973) (lf 57731139051561) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 105562780467216) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 8486466154191170060422) (lf 132506789159081)) (node (node (lf 112710479126669) (lf 126454441230366) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 62127843385361) (lf 9445818464106941382832)) (node (node (lf 47830836387863) (lf 136351522422836) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719513) (lf 16846151899) (lf 1148555359906676926)) (node (node (lf 8191210140077751713934) (lf 138552827412566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200686117047) (lf 59930162274341) (lf 3440961))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 13490495625) (lf 132507057823949)) (node (node (lf 927837191354318991) (lf 1597603) (lf 927837191354318991) (lf 927837191354318991)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 843863)) (node (node (lf 118208171532423) (lf 139650191573046) (lf 118208171532423) (lf 118208171532423)) (lf 9150449853405433495704) (lf 15101305037) (lf 141304224555201)) (node (node (lf 6510092317) (lf 139653278580836) (lf 6510092317) (lf 6510092317)) (lf 106115691421873) (lf 1892455) (lf 3342667))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 14027432133) (lf 62129856897071)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 169328347742228) (lf 120960373522580) (lf 2072701)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311901) (lf 52232641437727) (lf 3350935)) (node (node (lf 55528894308389) (lf 138554572243056) (lf 55528894308389) (lf 55528894308389)) (lf 581699) (lf 57731273498665) (lf 3539301))) (node (node (node (lf 110512261111943) (lf 15771861020) (lf 110512261111943) (lf 110512261111943)) (lf 11879702671) (lf 16040730831) (lf 13577312605488510992464)) (node (node (lf 86321931657349) (lf 15771959336) (lf 86321931657349) (lf 86321931657349)) (lf 101717107957911) (lf 14430052505) (lf 2089087)) (node (node (lf 990878240020267148) (lf 123158724870216) (lf 990878240020267148) (lf 990878240020267148)) (lf 139100905971885) (lf 8265145767599913156766) (lf 3424553)) (node (lf 8412526040113556504708) (lf 15369543813) (lf 66527500509225) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (lf 10920940892388331929608) (lf 12101532530700077023300) (lf 893035)) (node (node (lf 918828891648401540) (lf 136350046027806) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849681) (lf 132506252353743) (lf 2056371)) (node (node (lf 47832446984199) (lf 12214362166) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297241) (lf 1810525) (lf 141304359002305)) (node (node (lf 6509813789) (lf 15033262176) (lf 6509813789) (lf 6509813789)) (lf 105015911309471) (lf 13134568226422339960868) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 105563317338136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 1679555) (lf 132507057627309)) (node (node (lf 97316511015053) (lf 14362632278) (lf 97316511015053) (lf 97316511015053)) (lf 8855301943827363070096) (lf 1794259) (lf 25233924200)) (node (node (lf 7896026205551422750854) (lf 117660629778496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107355) (lf 139103322218653) (lf 141303419248833)) (node (node (lf 6510092305) (lf 136354877866086) (lf 6510092305) (lf 6510092305)) (lf 141300197744817) (lf 128108608413863) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 10940022812) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 14832738501) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 17046683683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 14967038103) (lf 208915598639164)) (node (node (lf 981871590655615122) (lf 15301640259) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 140202833862871) (lf 3383707)) (node (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (lf 1859779) (lf 66527500755017) (lf 3457393))) (node (node (node (lf 92919001325701) (lf 139648446742556) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 13893165199) (lf 13577312604388730732592)) (node (node (lf 10268876933) (lf 139649252048936) (lf 10268876933) (lf 10268876933)) (lf 100617327796375) (lf 1843353) (lf 141304358985919)) (node (node (lf 1302559) (lf 15772221512) (lf 1302559) (lf 1302559)) (lf 9298023808194401697964) (lf 1585320401457348688) (lf 3162411)) (node (lf 100617059377319) (lf 56630687899719) (lf 128108608659625) (lf 3473789)))) (node (node (node (node (lf 4630585349) (lf 15771762704) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 13490512069) (lf 1925347)) (node (node (lf 113809185431687) (lf 11275624488) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 114912724066449) (lf 137454121795762)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 136901614280873) (lf 68725987057693) (lf 141304358904033)) (node (node (lf 4362330129) (lf 138553498501216) (lf 4362330129) (lf 4362330129)) (lf 140200551833775) (lf 130307766132901) (lf 3424585))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 1794255) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 15302156388) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 14698569875) (lf 140754200363192)) (node (node (lf 1261021641035644936) (lf 12885778496) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16845889723) (lf 139103053652125) (lf 9482770506746634698944)) (node (node (lf 319523) (lf 16108052592) (lf 319523) (lf 319523)) (lf 141300197695665) (lf 1071984270166999238) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 15906480269) (lf 140203773452495)) (node (node (lf 29138736029701) (lf 105564391079976) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163571364) (lf 999917328870719638) (lf 141304224768237)) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 140202699612375) (lf 3490073)) (node (lf 99517413499013) (lf 11953832472922519257092) (lf 62129454227529) (lf 3408249))) (node (node (node (lf 7379382255801213173892) (lf 98966650126366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 1712209) (lf 141303419363537)) (node (node (lf 12147990677) (lf 109963242962996) (lf 12147990677) (lf 12147990677)) (lf 828762948696850582) (lf 16711950537) (lf 140204578824415)) (node (node (lf 105014032031887) (lf 139651399532616) (lf 105014032031887) (lf 105014032031887)) (lf 9298023808193998979228) (lf 15101305041) (lf 3178801)) (node (lf 127005875314855) (lf 127008023060679) (lf 136904835915977) (lf 83572547584016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92368640737296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 127008023044231) (lf 132506789388457)) (node (node (lf 95117487743109) (lf 117658348077086) (lf 95117487743109) (lf 95117487743109)) (lf 91880723694654925561987088) (lf 62128917192781) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 12080472116) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974297) (lf 14832853203) (lf 1153061709118554302)) (node (node (lf 999903581552459926) (lf 15772336214) (lf 999903581552459926) (lf 999903581552459926)) (lf 140200686117051) (lf 15504023779) (lf 3506485))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 128106595147913) (lf 68727060930605)) (node (node (lf 113811198828687) (lf 12885426211) (lf 113811198828687) (lf 113811198828687)) (lf 132503030800529) (lf 132505178546321) (lf 1040487)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 136901614182553) (lf 16980353243) (lf 141304224751809)) (node (node (lf 6509797401) (lf 131956697071716) (lf 6509797401) (lf 6509797401)) (lf 1581121) (lf 1044961022799544484) (lf 3195211))) (node (node (node (lf 11208351879) (lf 15771828248) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 1679437) (lf 1957999)) (node (node (lf 10134659219) (lf 1925283) (lf 10134659219) (lf 10134659219)) (lf 33538661720085) (lf 1810629) (lf 17114816699)) (node (node (lf 87421711769747) (lf 139650862661696) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860085) (lf 69825498701911) (lf 3252619)) (node (node (lf 1351717) (lf 17046683755) (lf 1351717) (lf 1351717)) (lf 1153027620231119024) (lf 1908841) (lf 3424613))) (node (node (node (lf 92918464454791) (lf 125354795368476) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 15101255881) (lf 1153060609606779068)) (node (node (lf 121508719730843) (lf 17046683715) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472877) (lf 140202699579551) (lf 3227943)) (node (lf 8412526040113757855906) (lf 15369609413) (lf 66528037642313) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 8486466157489704943750) (lf 8855486620552901755048)) (node (node (lf 95118293049477) (lf 10604077086) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849705) (lf 62128917192721) (lf 9445818463007429755056)) (node (node (lf 47830433718279) (lf 138550545711156) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184567) (lf 14967070875) (lf 141304359002361)) (node (node (lf 2080612377) (lf 139652339056726) (lf 2080612377) (lf 2080612377)) (lf 106115691307167) (lf 1603340847951945796) (lf 3522881))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 132507057823917)) (node (node (lf 927837191354310790) (lf 13422362659) (lf 927837191354310790) (lf 927837191354310790)) (lf 8855234388183685070992) (lf 8855446076609906933904) (lf 843831)) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (lf 9150449853405299277976) (lf 16980386013) (lf 141303956250849)) (node (node (lf 4362280977) (lf 15435915366) (lf 4362280977) (lf 4362280977)) (lf 141300197744829) (lf 61029808136231) (lf 3359063))) (node (node (node (lf 13356032135) (lf 139648178307096) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 14832771277) (lf 110621361574202983892762670)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 1761367) (lf 68726792364093)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810925) (lf 105785658223678075989245982) (lf 3416479)) (node (node (lf 55528088969221) (lf 139654083887216) (lf 55528088969221) (lf 55528088969221)) (lf 1614019) (lf 66528037642343) (lf 3342703))) (node (node (node (lf 84122371432581) (lf 131951865233436) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 14027448463) (lf 13577312605488510992432)) (node (node (lf 99516339658901) (lf 131952670539816) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091751) (lf 16711868569) (lf 8523735135)) (node (node (lf 990895282651873428) (lf 125357748158536) (lf 990895282651873428) (lf 990895282651873428)) (lf 139100905971869) (lf 9371954918371161129118) (lf 3457321)) (node (lf 1368103) (lf 8412634141899923931268) (lf 132506789404901) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 125353990062096) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 12101532526851584983048) (lf 909419)) (node (node (lf 918828892453707908) (lf 138549069316126) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766697) (lf 123709085573265) (lf 1859795)) (node (node (lf 87421443301523) (lf 13087719478) (lf 87421443301523) (lf 87421443301523)) (lf 106115288703145) (lf 68725987057755) (lf 141304358969585)) (node (node (lf 2080579601) (lf 15772418144) (lf 2080579601) (lf 2080579601)) (lf 140200551866551) (lf 128108474425509) (lf 3342661))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 1794253) (lf 139104127590605)) (node (node (lf 114910844559501) (lf 15033172003) (lf 114910844559501) (lf 114910844559501)) (lf 12282405043) (lf 1728659) (lf 17249018089)) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (lf 16845873339) (lf 16980353229) (lf 9482770506747171700960)) (node (node (lf 10625756967207314882576) (lf 138553901154406) (lf 10625756967207314882576) (lf 10625756967207314882576)) (lf 106115557171377) (lf 131407143526599) (lf 3211615))) (node (node (node (lf 40133852209159) (lf 92369446043676) (lf 40133852209159) (lf 40133852209159)) (lf 15906218149) (lf 15906480325) (lf 140203907735759)) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 14430036119) (lf 1711436585126035516)) (node (node (lf 981886983952629915) (lf 15302418532) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472891) (lf 140202833862863) (lf 3326229)) (node (lf 99517145063557) (lf 1613893) (lf 66527500754985) (lf 3482023))) (node (node (node (lf 110512261111941) (lf 10603487262) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 16040845519) (lf 132507192107241)) (node (node (lf 12147957909) (lf 100067638165556) (lf 12147957909) (lf 12147957909)) (lf 105015642742935) (lf 2040009) (lf 141304358887647)) (node (node (lf 87421577519247) (lf 131954818023496) (lf 87421577519247) (lf 87421577519247)) (lf 9298023808194401697948) (lf 15101321437) (lf 3244331)) (node (lf 96218610196615) (lf 47833655336967) (lf 136905372803303) (lf 3506557)))) (node (node (node (node (lf 4630814725) (lf 131951059927056) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 110514274869385) (lf 2056427)) (node (node (lf 96217938927759) (lf 12080021539) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 132506252353741) (lf 1040505)) (node (node (lf 118208171548823) (lf 125356540198966) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280857) (lf 12839366271999406604316) (lf 141304358904001)) (node (node (lf 6509813777) (lf 139653010145376) (lf 6509813777) (lf 6509813777)) (lf 140200551833759) (lf 128108474179749) (lf 3457353))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 1925327) (lf 9298240007368016167084)) (node (node (lf 936845489248256140) (lf 15435874339) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282388627) (lf 1810643) (lf 17114833147)) (node (node (lf 10268893333) (lf 15772155968) (lf 10268893333) (lf 10268893333)) (lf 12550824091) (lf 9298167940976811278492) (lf 9482770504547611443392)) (node (node (lf 1351843) (lf 16643981419) (lf 1351843) (lf 1351843)) (lf 869299194305118384) (lf 1071984270166999206) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 13087506460) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 10182836931262867980292) (lf 13087604776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846777897163571348) (lf 1843415) (lf 139105067180253)) (node (node (lf 103914386186389) (lf 16643981379) (lf 103914386186389) (lf 103914386186389)) (lf 106115557138605) (lf 122610245099679) (lf 3522841)) (node (lf 125906229502117) (lf 11953940561512599404548) (lf 62129454227497) (lf 3424633))) (node (node (node (lf 7379454317793297612932) (lf 100066161770526) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62125695688745) (lf 53331750412361) (lf 141303419363505)) (node (node (lf 12147925125) (lf 117659824472116) (lf 12147925125) (lf 12147925125)) (lf 855785096552431766) (lf 16711950489) (lf 140204578824383)) (node (node (lf 122606218076303) (lf 123159664394326) (lf 122606218076303) (lf 122606218076303)) (lf 1564735) (lf 17248821469) (lf 3326257)) (node (lf 127004935774343) (lf 127007083520135) (lf 136904835915945) (lf 85771570872336))))) (node (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 136904835899561)) (node (node (lf 112709673787525) (lf 123155906297886) (lf 112709673787525) (lf 112709673787525)) (lf 91882494649641645491191824) (lf 62128917192777) (lf 8892402629997261095088)) (node (node (lf 17044108140551) (lf 15772057652) (lf 17044108140551) (lf 17044108140551)) (lf 136901614297269) (lf 16846135515) (lf 1153061709118423230)) (node (node (lf 999903581552459918) (lf 131955757547606) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115691372719) (lf 8634112179769926238370) (lf 3522869))) (node (node (node (lf 10000375941) (lf 86871619387416) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123428) (lf 14027399365) (lf 68726792429613)) (node (node (lf 927828394321764486) (lf 12886237248) (lf 927828394321764486) (lf 927828394321764486)) (lf 132504104607889) (lf 132506252353681) (lf 1040471)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 7084382990303170461848) (lf 14832853149) (lf 141304224686305)) (node (node (lf 4362313745) (lf 136354743648356) (lf 4362313745) (lf 4362313745)) (lf 4362592305) (lf 1062975421309026468) (lf 3244363))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 5436448837) (lf 69826572574823)) (node (node (lf 10403094675) (lf 16107044899) (lf 10403094675) (lf 10403094675)) (lf 169328817643556) (lf 1810581) (lf 16846119099)) (node (node (lf 102815008792731) (lf 13422362691) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 53332690001951) (lf 3293443)) (node (node (lf 29140078370853) (lf 17047576702) (lf 29140078370853) (lf 29140078370853)) (lf 1153027620096901296) (lf 62129454243941) (lf 3457381))) (node (node (node (lf 110510650499207) (lf 126454307012636) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 10537312403) (lf 126455112319016) (lf 10537312403) (lf 10537312403)) (lf 105015777091763) (lf 16711950551) (lf 1139548160517701820)) (node (node (lf 121508719730829) (lf 17047249022) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472861) (lf 140202699514015) (lf 3309863)) (node (lf 8412490009117514285188) (lf 13758931077) (lf 66528037642281) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 109960827043856) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 1646665) (lf 9150666052579047833768)) (node (node (lf 112710479093893) (lf 15771877406) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783057) (lf 132505178595529) (lf 2056419)) (node (node (lf 47832447000599) (lf 139650057355316) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 16846119067) (lf 141304359002353)) (node (node (lf 2080612369) (lf 125359358771296) (lf 2080612369) (lf 2080612369)) (lf 140200686117039) (lf 1603340847951945764) (lf 3547567))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 139104396091597)) (node (node (lf 1187857) (lf 13423108168) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 8855446076609772716176) (lf 712759)) (node (node (lf 118209782145159) (lf 13087801408) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 15101304989) (lf 141303956250817)) (node (node (lf 6509764625) (lf 15772467302) (lf 6509764625) (lf 6509764625)) (lf 106115691389105) (lf 131407277777095) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 15906513101) (lf 140203907735783)) (node (node (lf 14161207443) (lf 16912449571) (lf 14161207443) (lf 14161207443)) (lf 103916265447603) (lf 1540282755446259734) (lf 208915598770268)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810909) (lf 140202833862875) (lf 3449251)) (node (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (lf 1630403) (lf 62129454243913) (lf 3408241))) (node (node (node (lf 92918464454789) (lf 136349911810076) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 14966972615) (lf 111225344864161882050265136)) (node (node (lf 10537345173) (lf 136350717116456) (lf 10537345173) (lf 10537345173)) (lf 105015777091735) (lf 1843401) (lf 141304358985967)) (node (node (lf 990895282651873420) (lf 126457259802696) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100905906333) (lf 1843297) (lf 3506473)) (node (lf 56628540153895) (lf 1630279) (lf 136904835916005) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 12101532530700077023240) (lf 1941739)) (node (node (lf 87420906365063) (lf 139648580960286) (lf 87420906365063) (lf 87420906365063)) (lf 97318390276241) (lf 132505178595473) (lf 1859763)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 106115288703129) (lf 68725718605853) (lf 141304358969569)) (node (node (lf 4362330137) (lf 131956428636256) (lf 4362330137) (lf 4362330137)) (lf 140200551866527) (lf 130307497681061) (lf 3375433))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 1925325) (lf 139104127590573)) (node (node (lf 792713258540826760) (lf 15033720928) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550840499) (lf 14698602707) (lf 17249018041)) (node (node (lf 1677910037) (lf 125357211287616) (lf 1677910037) (lf 1677910037)) (lf 12819325107) (lf 14832738461) (lf 9482770506747171700928)) (node (node (lf 1335331) (lf 139653412798566) (lf 1335331) (lf 1335331)) (lf 141300197728441) (lf 127008828350631) (lf 3318163))) (node (node (node (lf 40134925950983) (lf 98966515908636) (lf 40134925950983) (lf 40134925950983)) (lf 12684992653) (lf 13758931085) (lf 140203907735727)) (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 118211661586583) (lf 1711436585126035516)) (node (node (lf 981886983818403986) (lf 15436636262) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 123710025097375) (lf 3408153)) (node (lf 125906229469349) (lf 55530505183301) (lf 57731273269289) (lf 3539313))) (node (node (node (lf 92919001391241) (lf 10940039198) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 16040714383) (lf 141303419363565)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (lf 855785096552530086) (lf 1646745) (lf 141304358887615)) (node (node (lf 105014032031895) (lf 136352864600136) (lf 105014032031895) (lf 105014032031895)) (lf 9298023808194401632412) (lf 15101321425) (lf 3309867)) (node (lf 127005338443943) (lf 56629748359175) (lf 132506789404873) (lf 3539325)))) (node (node (node (node (lf 9463472261) (lf 136349106503696) (lf 9463472261) (lf 9463472261)) (lf 101716705222821) (lf 14027399367) (lf 1941613)) (node (node (lf 113810124972175) (lf 12080930868) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 123709085556881) (lf 991335)) (node (node (lf 100615582834823) (lf 126456051843126) (lf 100615582834823) (lf 100615582834823)) (lf 106115288604825) (lf 15101305051) (lf 141304358772929)) (node (node (lf 6510092319) (lf 126459138850916) (lf 6510092319) (lf 6510092319)) (lf 140200551768223) (lf 130307497435301) (lf 3490121))) (node (node (node (lf 11208302727) (lf 125354526933016) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 1794243) (lf 8855504637150434525356)) (node (node (lf 936845489248256136) (lf 15436374118) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550824083) (lf 1728709) (lf 16980599003)) (node (node (lf 10268893321) (lf 131954281152576) (lf 10268893321) (lf 10268893321)) (lf 16845856923) (lf 1826911) (lf 9482761497348356702400)) (node (node (lf 1368227) (lf 16644923512) (lf 1368227) (lf 1368227)) (lf 9445602264933595545776) (lf 1044962122311188646) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 109961632350236) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 5436465223) (lf 131407143362735)) (node (node (lf 86321931657363) (lf 109962437656616) (lf 86321931657363) (lf 86321931657363)) (lf 828761849185206420) (lf 1761481) (lf 139105067180221)) (node (node (lf 121506572230805) (lf 16644595832) (lf 121506572230805) (lf 121506572230805)) (lf 106115557138589) (lf 140202699612319) (lf 3293473)) (node (lf 125905692565637) (lf 125907840344261) (lf 66527500738633) (lf 3449251))) (node (node (node (lf 7379454317793767399558) (lf 105563719991326) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 62125695672361) (lf 62127843434569) (lf 141303419347177)) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855784546461073558) (lf 1117015867253129368) (lf 140204578693311)) (node (node (lf 122608365592731) (lf 125358687682646) (lf 122608365592731) (lf 122608365592731)) (lf 69823350956063) (lf 141302345474257) (lf 3391797)) (node (lf 100617059360903) (lf 127008023109831) (lf 128108608430249) (lf 86871082516496))))) (node (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 95118293082253) (lf 125354929586206) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 53331750363153) (lf 9445818464107209818288)) (node (node (lf 30238650343447) (lf 131953475846196) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719529) (lf 14832853147) (lf 1153061708313116862)) (node (node (lf 999903581552427150) (lf 136353804124246) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115691372703) (lf 1876069) (lf 3350935))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 15638012101) (lf 139104396091621)) (node (node (lf 927837190414786694) (lf 1597475) (lf 927837190414786694) (lf 927837190414786694)) (lf 7084346957107568115856) (lf 8855446076609906966728) (lf 1040439)) (node (node (lf 100615985488007) (lf 138550679928886) (lf 100615985488007) (lf 100615985488007)) (lf 9150418326558640242840) (lf 139103053766813) (lf 141304224686273)) (node (node (lf 6509797393) (lf 138553766936676) (lf 6509797393) (lf 6509797393)) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 6241755205) (lf 62129856897103)) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (lf 169328817643540) (lf 1613973) (lf 9372081034554964132026)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 52232909938719) (lf 3326211)) (node (node (lf 29139809902597) (lf 136355548954736) (lf 29139809902597) (lf 29139809902597)) (lf 565315) (lf 66527500755045) (lf 3506533))) (node (node (node (lf 92919001325703) (lf 10469859356) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 14966989007) (lf 1974385)) (node (node (lf 12147925139) (lf 11275165736) (lf 12147925139) (lf 12147925139)) (lf 101717107957927) (lf 15101255833) (lf 1153060608667254972)) (node (node (lf 846763051944411276) (lf 117661166649416) (lf 846763051944411276) (lf 846763051944411276)) (lf 103915996946589) (lf 9371954918371161194702) (lf 3408169)) (node (lf 8412526037914533249156) (lf 125907840311429) (lf 62129453998121) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 117657408552976) (lf 1335431) (lf 1335431)) (lf 10920940888539839889416) (lf 44535120453641) (lf 9150666052578913616040)) (node (node (lf 112711552966797) (lf 131951999451166) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 114912858284177) (lf 2056403)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297257) (lf 9224371956933029675162) (lf 141304359002337)) (node (node (lf 4362330141) (lf 126458870415456) (lf 4362330141) (lf 4362330141)) (lf 140200686117023) (lf 1603338648727093284) (lf 3178821))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 1695949) (lf 139104396091565)) (node (node (lf 3288473609) (lf 14362001443) (lf 3288473609) (lf 3288473609)) (lf 8855301943827497287824) (lf 1761491) (lf 2039929)) (node (node (lf 7895918115861830975622) (lf 109964048269376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107379) (lf 123709890863261) (lf 141303956119745)) (node (node (lf 6510092313) (lf 131956831289446) (lf 6510092313) (lf 6510092313)) (lf 141300197744825) (lf 131407277777063) (lf 3473751))) (node (node (node (lf 1122313) (lf 10469269532) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 14027432077) (lf 132507192058063)) (node (node (lf 12013756563) (lf 16912769148) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 14967038151) (lf 208915598770236)) (node (node (lf 102815008776339) (lf 15033983072) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187765) (lf 123710025195679) (lf 3547567)) (node (node (lf 95119098552453) (lf 139654620758136) (lf 95119098552453) (lf 95119098552453)) (lf 1728707) (lf 62129454243881) (lf 3441009))) (node (node (node (lf 110510650499205) (lf 138548935098396) (lf 110510650499205) (lf 110510650499205)) (lf 11745419407) (lf 16040714439) (lf 13577312605488242360368)) (node (node (lf 99516071190661) (lf 138549740404776) (lf 99516071190661) (lf 99516071190661)) (lf 101717107859607) (lf 2040033) (lf 141304358985951)) (node (node (lf 990895282651824268) (lf 13422649416) (lf 990895282651824268) (lf 990895282651824268)) (lf 7084401006900703232156) (lf 6510321745) (lf 3522857)) (node (lf 88859811120685952352403462) (lf 47834058006599) (lf 128108608659657) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 9664552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 12101532530700077006856) (lf 1958123)) (node (node (lf 96216999387271) (lf 11274616867) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833321) (lf 132505178579145) (lf 1728691)) (node (node (lf 87421443301511) (lf 117659958689846) (lf 87421443301511) (lf 87421443301511)) (lf 136902151184565) (lf 68725987057741) (lf 141304358969537)) (node (node (lf 6509813785) (lf 136354475212896) (lf 6509813785) (lf 6509813785)) (lf 105015642808479) (lf 125909316706469) (lf 3408201))) (node (node (node (lf 4765048839) (lf 109961363914776) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 1695939) (lf 130307497500845)) (node (node (lf 936828446616682632) (lf 15301640227) (lf 936828446616682632) (lf 936828446616682632)) (lf 12148170899) (lf 14430134419) (lf 16712016057)) (node (node (lf 1677893641) (lf 126456722931776) (lf 1677893641) (lf 1677893641)) (lf 12819325083) (lf 16980353181) (lf 9482770506747171569856)) (node (node (lf 303139) (lf 16107044971) (lf 303139) (lf 303139)) (lf 141300197728433) (lf 131407143297191) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 100066027552796) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 15906611405) (lf 132507191861423)) (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 981886983952621714) (lf 1597547) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 140202833862815) (lf 3473689)) (node (lf 125905424130181) (lf 55530236715013) (lf 66528037642341) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 92369580261406) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 132507192074417)) (node (node (lf 10537312389) (lf 13087703092) (lf 10537312389) (lf 10537312389)) (lf 855785096552530070) (lf 2039961) (lf 141304358756543)) (node (node (lf 122606218076311) (lf 138551887888456) (lf 122606218076311) (lf 122606218076311)) (lf 9298010295745849426076) (lf 17248821471) (lf 3326251)) (node (lf 100616656707719) (lf 127007486189767) (lf 132506789404841) (lf 3383707)))) (node (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 101716168319113) (lf 15638012103) (lf 68727060930661)) (node (node (lf 113811198713999) (lf 12214255651) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 132505178579089) (lf 991319)) (node (node (lf 118209782161559) (lf 12214689846) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184553) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 1946361873) (lf 15301697636) (lf 1946361873) (lf 1946361873)) (lf 7084410014100092207262) (lf 1062977070778040516) (lf 3539273))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 1925339) (lf 9298240007368015970476)) (node (node (lf 936845489248239752) (lf 1925155) (lf 936845489248239752) (lf 936845489248239752)) (lf 6863008549520194945170) (lf 1728661) (lf 16980598971)) (node (node (lf 12416393353) (lf 136352327729216) (lf 12416393353) (lf 12416393353)) (lf 9224227824150620029082) (lf 69825498701915) (lf 3195139)) (node (node (lf 1466531) (lf 16912449643) (lf 1466531) (lf 1466531)) (lf 1153027620231151800) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 7449747535) (lf 140203773255855)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 846776247694688404) (lf 2040023) (lf 1153060609606910172)) (node (node (lf 103914386186381) (lf 16912449603) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472885) (lf 140202699579599) (lf 3162407)) (node (lf 125906229436549) (lf 15369576645) (lf 66527500738601) (lf 3473785))) (node (node (node (lf 7379454317793767399556) (lf 13087522846) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 62126769446953) (lf 62128917192783) (lf 141303419314353)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (lf 106115288719541) (lf 1794139) (lf 140203773386943)) (node (node (lf 855771350710796430) (lf 126458199326806) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115691405495) (lf 17248821457) (lf 3424565)) (node (lf 127005875364007) (lf 118211393151111) (lf 136905372803301) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb824e9c4b10ad1 0x275607a81d906ce 0xb824ebc2b305ed 0x59a4ecc0f503a6) (w 0x9024edc24f04a2 0x10aa1c1c383071a 0x1fb43e049dd8bfa 0x2424efc7cd0f83)) (q (w 0x1514266409188aa 0x278e18a82da93c3 0x1e543fbc7f70f55 0x1faa4f3c4cd13cb) (w 0x1ee63dc89e98fda 0x9d405349eb8d9a 0x27be34a85ba93db 0x55a4f8c68f0e01))) (q (q (w 0x27ce0b4816f0662 0x59a4fac6bb0dbd 0xb1a4fbc14301c6 0xae40aa49f981ae) (w 0x4244f049fb8576 0x24fc19188d893fb 0x1c8c390893293ff 0x266439789409403)) (q (w 0xe2c1204a019402 0x13cc4974a038702 0x13d44ba4a05927e 0x13cc41b4a0789ee) (w 0x1b8a504ca07108e 0x27fa505c6bb0e22 0x1c2c4a043218642 0x1c8c4a14a0d8e2e)))) (q (q (q (w 0x1e8a507ca0d13a2 0xc7447647a38fce 0x5fa190c9ff0642 0x1aec37149ff871e) (w 0x1dfe3ee877e9423 0x24fa509c5cb0cdd 0x283c4e689cf0e22 0x285e3268702942b)) (q (w 0xbda50cc39b05f5 0xc344874a1b8736 0xc7446b4a1d91b2 0x20c250eca1d0612) (w 0x2874417882b060e 0x287e0fc85bc943b 0xfe42de4a2187f2 0x1ef63df87bc9447))) (q (q (w 0x28963a5877d0591 0x2842513c6bb0dc1 0x7341204a298e1e 0x28b607988549457) (w 0x1b9a517c2930481 0x3cc4864a318c4e 0x1dd43da87a69467 0x90251ac22f085a)) (q (w 0x28e630b8a378caa 0xb6a51dc1f705f1 0x28fe0738a3d856e 0xb82520c0e7002d) (w 0xd7c3714a43839a 0x291e1c783c2948b 0x1dde11787490eed 0x1b8a524c2bb05ed))))) (q (q (q (q (w 0x1a944e74a4b86d6 0x293e35f8240949b 0x902516c0ed1459 0x1fb43be4a51848e) (w 0x232c4ae801694a7 0x239c186891e92bb 0x14e431686e694ab 0x29660fc85be94af)) (q (w 0xbea52dc36b05b5 0xacc52d4a5d83e2 0x297e1c9824094b7 0x1ae2530c6970991) (w 0x6f41144a638e16 0x1f743ed4a658376 0x1a5c17c4a678f12 0x1dd63ba822e94d3))) (q (q (w 0x12e625c814b0a1d 0x29ae14981cd0459 0x21fe43a887f002d 0x6f40df82f91141) (w 0xff41fb896694db 0x29c6353897894df 0xb1c3bfc77f0fdd 0x14641a68a738da2)) (q (w 0x1f743f74a7581ae 0x290607d8a4094ef 0x1b4236bc61f0dad 0x1a9c4c54a798a32) (w 0x29f6320868494f7 0x29fe4168305105d 0x29fc188831b11e5 0x1df43f687668637)))) (q (q (q (w 0x9fc2ed82c50416 0x1dfc1624a7f8392 0x11b428585669503 0x168a2b3c18702fe) (w 0x1b1434c4a8387be 0x2a1e352884a950b 0x2092544c6ad105d 0xf4c2084a8b833a)) (q (w 0x2a3e3ee8798951b 0xbac54447bb8f76 0x2a46352884b0e0e 0x2a42549c6bb0e01) (w 0x1743fc4a918d6a 0x168c129863e952b 0x94c1164a978b3e 0x90254cc63f049a))) (q (q (w 0x1f743b44a9b86d2 0x132254fc7cf153b 0xd5c54d4aa18a22 0x20e2551c2db1537) (w 0x1b3a552c4df0d4a 0x27ac2b84aa78c3a 0x2aa6348870893d7 0xaec34c86f105ed)) (q (w 0x1d2c3f586d08de3 0x1ee63dc86d09557 0x2a5a515ca2b05b9 0x279c2084aad87d2) (w 0x3fc41285e70a8a 0x7e437881211056 0xd1c1624aaf890a 0x1d2c3f586ce9563)))))) (q (q (q (q (q (w 0x5c5578a888fd7 0x2a5c55683d3097a 0x12c0de83ed079a 0x211442185b50b62) (w 0x2ace3eb87a4955f 0x290455ac2b305b9 0x82c0e181c9105a 0x19c43e7874d0ed2)) (q (w 0x2a240fc882b04fe 0x2abc41e861f0bb2 0x21244188845090a 0x212c38587170e26) (w 0x11b454886b9154a 0x137c41c8405085e 0x6f41e684f3106e 0x16dc2d8804b03d6))) (q (q (w 0x51c293850e8e9b 0x2a4615a82408ed3 0x2da557c6330b3d 0xdb41204ab78112) (w 0x1d243a34ab986b2 0x1d2615b80d08e8f 0xb6c1c8824f0481 0x2aee15989d705ba)) (q (w 0x1a6255ec0e3002d 0x38c51e4abf8572 0x2b060e4820a947b 0xae41204ac38bb6) (w 0x2b1e07a8a5a958b 0x20bc416831b13ad 0x2b261bf83be8637 0x2b2e0d680bd1011)))) (q (q (q (w 0x1a0c23286310881 0x1a02566c3cd0d12 0xe7a567c689049a 0x9b41758205063e) (w 0x11b438087070d86 0xf3435c84f3080a 0x1c1a568c04b037a 0x6bc4984ad3899e)) (q (w 0x11b4383838f15ab 0x137c56884f3080a 0x243a568c04b079a 0x6bc5654ad78d5a) (w 0xe3c10282170436 0x11b4383826d05d6 0xf34202847108ca 0x2b44265804b037a))) (q (q (w 0x16c42db84f30d72 0x11b43608568842f 0x274a565c7070e06 0xcd4380869908da) (w 0x81418f839f0672 0x1ae4565826d05d6 0x15b456884cb042e 0x16dc2d8804b037a)) (q (w 0xcd434c42178b6a 0x274e0d7893c866b 0x1d32565c4f30809 0x1b0c1204217842e) (w 0x2b661858ad495a3 0x2b6456dc6a7122d 0x159c43d4ad99316 0x27f426680ff021a))))) (q (q (q (q (w 0x10543ca87510f56 0xfb4242805f0bce 0x13cc48a4add8ada 0x2b8646b8add15bf) (w 0x1a94571c6ad1251 0x2b762a18adc95cb 0x2b92573c6a51395 0x1a9c4914ae98616)) (q (w 0x13cc20284650d12 0x1a9c5704aeb879a 0x9bc136826515d6 0x150c02581bd040a) (w 0x65c2b3887c95c3 0x1a9456c4aed8ada 0x2bc63df879c95df 0x121410884150eda))) (q (q (w 0x250a579c27f0bce 0x2ba45778af5835e 0x2bac4e54ad995b2 0x1d6e3a7875a95d3) (w 0x85c3a684df15b1 0xf0c1b08a02842f 0x85c35c4ad9878a 0x1d0400142178b62)) (q (w 0x9941de47418e86 0x9941e0474384da 0x17c5794aeb84da 0x2bce0a2818295df) (w 0x2a1257bc3410da1 0x2b1417b4a85896a 0xb6257cc1bd03fe 0xacc4824afb8566)))) (q (q (q (w 0x1dbe3a7876e95fb 0xadc00b4aff8422 0x2c0e16d89d91603 0x1052582c1f50481) (w 0x17c583c4850bce 0x2c2e0a2816c9613 0xeea3a7c74f0f09 0x76c57d4b0d853e)) (q (w 0x2c461828ab4961f 0x8ba589c4850821 0x17844d147738ee6 0x17c5838413162b) (w 0x1e963d2842c962f 0x245258cc34f0481 0xd541204b1b8d4e 0xc645818b1d86ce))) (q (q (w 0xb6c0e98b009607 0x2c7442c4b0185c2 0xccc5154b1f9276 0x1f42515c61b0d22) (w 0x1c4c4e447d18fa6 0x1c7c4e54b218e16 0x143a590cb2113a2 0x2c8e360855d028e)) (q (w 0x1fb63be87ed0ea9 0x83a592c27f1585 0x179c583879f0ede 0x24bc46c893d00be) (w 0x2ca601582da964f 0xb6a595c02100f5 0xc7c35c4b2d849e 0x1f4c3cd4b2f8e46))))))) (q (q (q (q (q (q (w 0x33e06782be8f37 0x2032598c17b0169 0x5ba599c4850916 0x2bbc46b4b358102) (w 0xc1457d4b37921e 0x17c02d88029673 0x2cf618289d69677 0x216259fc6350b41)) (q (w 0x60a5a0c1af0346 0xac55e4b438286 0xc1458e8b3905b6 0x1d9c1054abd8566) (w 0x2d1e3e9876a968b 0x5c06480c30de1 0xc1459c82db0056 0x186c56846f18566))) (q (q (w 0x6f40ff8abc95a3 0x6f45818204957b 0x7242d189349607 0xae419f4b498386) (w 0x2d3635d87029697 0x27f64c589fd1129 0x2d3e498830b122d 0x24c25a8c10910f5)) (q (w 0x2d4e4a184df15c2 0x2612565c3cd1595 0x29bc34488df15de 0x29be1f6846507fa) (w 0x29bc5aac4df1595 0x16c42db804b03d6 0x2bbc4bc4a6f8e9a 0xfb457088f116af)))) (q (q (q (w 0x1a2457484cb03d6 0x132c279840508ca 0x7fc5a68b5314de 0xf34136826503ea) (w 0x16c43a685b70096 0x1fb63f682c894df 0x2b8647884f316ad 0x13cc202847115d9)) (q (w 0x2bb60e48b2695d3 0x1d325a9c6a511e1 0x2d345748b57835e 0xf3410282ef05d6) (w 0x1d342db804b037a 0x132c53785b10d72 0x11b45498ae494df 0x13cc26583cd080a))) (q (q (w 0x16dc0258a6f03f2 0x29bc26f8ad494df 0x29ec48b4a6f8e9a 0x9b45a684df15ca) (w 0x29bc597830b040a 0x16c402581bd0d72 0x2bbc4b34a6f8b6e 0x29ee498898511be)) (q (w 0xfb426f84f30d4a 0x29bc38f872303d6 0x23d2572c1f90e9a 0x2482574c8d915da) (w 0x1a9448b4aed8d4e 0x1a944984aef8d4e 0x2bbe26f8aee965f 0x1df41634ae595ca))))) (q (q (q (q (w 0x137c4c5474b8e96 0x1ab44c5477d8d5a 0x1c2c3be892896b3 0x2b825adca6f15ca) (w 0x283c5908b5b03f2 0x1d340f583ed15ca 0x29be537870b0d92 0x2b861e684df0809)) (q (w 0x6f410282b31545 0x132401180169547 0xb741168697056e 0x290458081cd0492) (w 0x74c2598016845b 0x2a4452082dd0d32 0x10ec581853b045a 0x13cc202842f0872))) (q (q (w 0xc645808a2b09be 0x16d42d881f903ea 0xf340de804b1482 0xcb43848b52845b) (w 0xb6c12782410666 0x6f410282b31622 0x28ae47485b70096 0x7fc46f86ad11ad)) (q (w 0x237c202846d1456 0x6f40258a4109be 0x15b411684f3079a 0x28ae10b86b514de) (w 0x16dc36386b50e0d 0x1014236843914de 0x168a548c04b079a 0x1ce410b4ae587d2)))) (q (q (q (w 0x5c57286410d0a 0x2a4434c87090966 0x16c418b82cd05a2 0x29bc0de85b50b6e) (w 0x9b411c82310ada 0x11b4232842f04ca 0x8ec27983cd080a 0x2c6c4bc42cd8096)) (q (w 0x1eac35389fc9523 0x2a4458b87950ea2 0x61426483d307da 0x1ce41ae853b02aa) (w 0x5c57286410d0a 0x1a4434b82b70e12 0x10bc520856d05ba 0x101423684650872))) (q (q (w 0x21c23a8c6b9079a 0xd7435387958346 0x77c32086850e72 0x1a6438484b3002e) (w 0x10142368465085e 0x1d4416786b9079a 0x9940ff84f3059a 0x8e411d826f04da)) (q (w 0x29bc2b68a2b0462 0x16c42db85b50e9a 0x29ea320c1bd0096 0x1b1c38b87130d5a) (w 0xfb416686b90c82 0x8b43a685b103d6 0x10e411c856d14de 0x8ec27983cd080a)))))) (q (q (q (q (q (w 0x2b7449442cd8096 0x245c1f68b370e2e 0x1d460d7890e8c83 0x85c32089230e5a) (w 0x1d340f582cd122a 0x28ac2b68a6f045a 0x13cc0ff826d04de 0x1ad410b42cd89be)) (q (w 0x1ce40ef8a7c8c83 0x1a4415b8709002e 0x190435c82db05c2 0x6f452085b70b62) (w 0x9b4118856d14de 0x119421782cd04ca 0xf3426f840508da 0x1906025823b09e6))) (q (q (w 0xb3432083170775 0x2d02166c26d04ca 0x10ec55e8241069e 0x93c26f84f3080a) (w 0xc141598b1105b6 0x290411682cd040a 0x12c0de856d079a 0xdd2116ca6f0e9a)) (q (w 0x1c22166c2570666 0x178410746418736 0x12c56547ab8392 0x28ae0a1816a93fb) (w 0x27f2537c0870175 0x1c5c3a849fd89be 0x29ee577874d1252 0x1ab453ec4df1261)))) (q (q (q (w 0x2b7653d8b571523 0x1c5c4fe83fd16b1 0x29ee5778a7b15ba 0x90404582990175) (w 0x6140908145002e 0x208456ec3870ace 0x6f41e68871112a 0x2b744074aef8096)) (q (w 0x6f41e6885f1106 0x6b457786a50096 0x119423681a3032e 0xf34202843b08e2) (w 0x217a56ec56d0096 0x13cc56e4aef94ea 0x7fc3a6871709be 0xa7405d4add94f6))) (q (q (w 0x2c0e35289429603 0x2c8656e8b179262 0x24d45a483e9002d 0x61c5748b270196) (w 0x11c41fb846d030a 0x65c43e89fd0736 0x7ac0de83ed079a 0x1d342da85b10096)) (q (w 0x1c4c0fc88d9045a 0x137c53d8add1642 0x29ee02f87aa8e9b 0x2b7625982bb0d31) (w 0x237a574c6a512f1 0x50c0684b2196a6 0x1a944864b2781ca 0x1d3447d88f50e2e))))) (q (q (q (q (w 0x8b61fe822d16ae 0x85a3a6c3950e11 0x85e0258b55045a 0x85a116c6ad11f5) (w 0x224253421789ee 0x2c1a59bc0b5017a 0x1ac05b4b5793ca 0x2d6e07f814096b3)) (q (w 0x2f405a844f094d 0x2d7e38f868896bb 0x1b325b0c14702d5 0xcec34c4b638c3e) (w 0xd2c3674b65867a 0x1e8c3d94b678c46 0x2d22a5c54b085a 0xcc41b847a384de))) (q (q (w 0x8141c987088663 0x1ece0de82390d86 0x29a3a6c6c30e99 0xd3442c40a784de) (w 0x2dae1a38a7e96d3 0xdd258cc35b1631 0x1bc43d98b6d849e 0x6f455e81f91622)) (q (w 0x16dc2da804b079a 0x8d41bc46f18e2e 0x1ab44bd437386e6 0x13bc3d9c91906f3) (w 0x167a55ec4df042e 0x26545b5898d0c6e 0x238447e89331332 0x107420c84f9159e)))) (q (q (q (w 0x2b442368441080a 0x1c0c383861b0d82 0xbac1828b4d15a6 0x2af40fc81ff0616) (w 0x12c1e681bd03d6 0x85c2db85b50b62 0x266a55ec5b10d72 0x85c55e8ad389de)) (q (w 0x2dbe18286b8957b 0x2dc62d184530b41 0x26325b9c21715a5 0x1bc447e8b6b152e) (w 0x16d42d8813901a6 0x10bc38589991326 0x1dac3e9875708da 0x1efc3ce841307a6))) (q (q (w 0x84435689190eda 0x1c5c499827f00be 0x25a438989950bce 0x20ec1fe897b07ee) (w 0x85c0f583ed09ee 0x16d655e8b730e2a 0x424442839b030d 0x1ab448c85b501fe)) (q (w 0x11b423883fd12f6 0x2dcc38a84f71076 0x16d64fe8217157a 0x16d447081f90f65) (w 0x85c55e8b730e2a 0x1e1416445b589be 0x1d5e3fa86f18f1a 0x1dae344844d0d05)))))))) (q (q (q (q (q (q (q (w 0x8423b6c26f0155 0x1e762f3878580be 0x1ece009800f025d 0xf0c1df828d1631) (w 0xf1414c838293fb 0x91c16c4abd877e 0x2dce12686e10d22 0xe825bac0a30309)) (q (w 0x16f25bbc231046a 0x2dee2f68b798b06 0x2df60038005025d 0x9025bfc08702dd) (w 0x9241554b818cb6 0x2e0e1e183bf04d6 0xdd25c2ca770f85 0x2ca459c4b87865a))) (q (q (w 0x4944ae4b298566 0xe242a887049713 0x17c02c880c9717 0xd7c4e08b18971b) (w 0xd441b08240971f 0x2e4e2ab87049723 0xb625cac3d30b49 0x2e5e11a82b503ca)) (q (w 0x2e66024804b05f1 0x2bec061802b12b9 0x198a5cdc2b305b6 0x9440b74b9d88de) (w 0x29061e68a40973f 0x1f3a5d0c5830b75 0x277c3354ba38fba 0x2e9e14783c2974b)))) (q (q (q (w 0xf0c1e283851721 0x9045c88ac89753 0x2b265d4829b051e 0x1f0a5d5c0f305b9) (w 0xa6c50147c38fba 0x81a3eec3bf078a 0xbdc0de8265023a 0x187c3674bad85ea)) (q (w 0x1c0c2d782f4975f 0x2e1436a4bb18712 0x1f163e987c48dab 0xb7416d832d16d9) (w 0x1e665d187988fa7 0xf0a5b6c4170ce2 0x2c645018b8584ca 0xa645014ba386b6))) (q (q (w 0x9da5d9c3bf078a 0x280c1468bb58136 0x2ecc1ad8b191746 0xe1414d82409747) (w 0x2ede1df83c506fe 0x1f6a5dcc1ff05e9 0x29de36887db94ee 0xcfa5ddc37f0481)) (q (w 0xe2417a4bbd828a 0x7c01082e0977f 0x2e2e38e8b8a9783 0x25b25e1c14502d5) (w 0x8125e2c5e90ba6 0x2f1e13682f3008e 0x29425e4c6270dc1 0xfc2de4a5184ce))))) (q (q (q (q (w 0xb8415a8a509797 0x1c0a5e6c3c505b6 0x2f462e08bcf8d1a 0x105a5e9c69505b1) (w 0x9ac3814bd58912 0x1d1e3a3800297af 0x2f662c185eb0b79 0x105a5edc24d0b49)) (q (w 0xa3c58c4bdd80ba 0xe145c282f497bf 0x2f8610182f8970b 0xf141e183851631) (w 0x2f9604d818697c7 0xe825f3c0950179 0xe6452f4be9865a 0x2fae11c837494bf))) (q (q (w 0xbd25f6c1df05b9 0xe643818bef84e2 0x9b417c4bf18d76 0x10525f9c2b313ae) (w 0x191433787998f32 0x2fcc5f446458912 0x2cb416e4be993ae 0x1c0028130965b)) (q (w 0x2fd632187088263 0xbea3c5c78d0f15 0x297c4eb478d84ca 0x2fe6013816e97ef) (w 0x2fa25fdc2470551 0xacc16d8bf31576 0x2ff61c489d697d3 0x2a6a5ffc09d08ed)))) (q (q (q (w 0x1c0a600c2b317e2 0x10c05a4c0395a2 0x32434c4c05807a 0x302650183c2980f) (w 0x2eaa605c04705e9 0x167a606c1bb037e 0x902607c62907ba 0xdda608c36306a6)) (q (w 0x2d32609c2310472 0x1c0a60acc1104d6 0x160c2dc4c178d22 0xe143c683c29833) (w 0x306e34f8a4c8f1b 0x1c1c382865515a1 0x10b45598790983b 0x17a42f289729567))) (q (q (w 0xacc08c8a1a983f 0x2f8c5ef8bb69843 0xd6c14d83c497bf 0x9041ca870497c7) (w 0x18543704c2395a2 0xefc16d8bcd0d22 0x9440f24bcd86be 0x11d44f64c25804e)) (q (w 0x246014809093db 0x29a3b6c0430ed9 0x6f45e340a78086 0x30960dd8c24978f) (w 0x1b1a15fc1bf057d 0x185c33246c78c36 0x102e1e6840a8ccb 0x101a330c6170cc1)))))) (q (q (q (q (q (w 0xf442c24407879a 0x10161e684048b0b 0x8121f5c3cb07d5 0x6f41034205837a) (w 0x10261e68408840f 0x18f2331c6170cc5 0x185431f463d8c2a 0x18ee30a863a8c7f)) (q (w 0x7820f2c1bb03c9 0x6ec0f341e18376 0x7a60dd81e883cf 0x33a0f1c1bb03c5) (w 0x1b7416640cf8676 0xcee17f8bfc859b 0x29425fec3031841 0x185c5ce4a518376))) (q (q (w 0x7be0dc81ee973b 0xf621edc3c707b5 0x184c32543d9878e 0x29ae1898a6a8c97) (w 0x2ca258fc8a5163d 0xda45b94b29860a 0x2b3611b8acc96e7 0x2e5a54cc6151531)) (q (w 0xedc60a423d847a 0x2aee5f98aba972f 0xa322c5cd0c89 0x1cfc00147458e8a) (w 0x8be3b8822e8007 0x10b239fc7a10859 0x1ea421647718f4e 0x1d663df8758885b)))) (q (q (q (w 0x8ba3afc7e50ebd 0x1f9439f422f8fca 0xe3f380028e7f 0x1e423b1c7d70ec5) (w 0x1ed43ae47918fae 0x1d163da87448ebb 0x1d4a3b8c7b50ee1 0x1e1c3bd47538f0e)) (q (w 0x10de21b80168ef7 0x5a1e7c3cf002d 0x229c00b43cb8796 0x1e864ab80168f0f) (w 0x5a1e6c3cd002d 0x10c400b43d187a2 0x10f621e80168863 0x5a3d3c8db002d))) (q (q (w 0x251c00b47a992a6 0x1efe49680168f6b 0x5a3ebc961002d 0x256400b47e592ca) (w 0x229e4a580168fcf 0x5a46dc913002d 0x20d400b491392aa 0x24b64a78016906b)) (q (w 0x5a47bc8f7002d 0x216c00b480b9016 0x5600a8440802f 0x110242dc8a90881) (w 0x44220400b8016 0x1106461885a8023 0x33a2c2c1c10b09 0x6d43c340cf837e))))) (q (q (q (q (w 0x1e8646087a08f0f 0x1e9a1e8c1c107a1 0x22e43d447a79132 0x1ed645687b48f53) (w 0x1f5a3dfc8a50f7d 0x234c3f247d7919e 0x1f9e46387e68fcb 0x236a42dc8b1114d)) (q (w 0x22f448948a79142 0x20d641488349153 0x23da463c8b51259 0x200440548db913a) (w 0x5e42880169003 0x2e5a405caf905f5 0x72416448f78752 0x24b60e482c49227))) (q (q (w 0x251e1a2834710dd 0x252e2f485df12d5 0xb74596802103c9 0x254e529892c929f) (w 0x2c008801512b9 0x1f042c64955937a 0x47408a83ca92af 0x47408a895c92b3)) (q (w 0x25963a782c492c3 0x72430f8a810d9d 0x15342a980109503 0x2e5e12b86e295f3) (w 0x99c1564c158c7a 0x2cb41ba82da855b 0xbda610c6910d86 0x19343414c2794be)))) (q (q (q (w 0x9cc1cf4c298bee 0xe7e35d8a930e0a 0x151e2a485470ee1 0xacc2a4c1d305b9) (w 0x25e42ee89a88ee3 0x175c2f1896a9857 0x305660a86de985b 0x23fe47c85dd11fd)) (q (w 0x30be32685f713dd 0x2eba618c3d30b15 0x7e42dd4c3393d2 0x160c61bc64d186b) (w 0x2a7c3384c398c06 0x122c61ec2131877 0xf0a61fc28100b2 0x304447b8c41871a))) (q (q (w 0xa3414c8bba91ef 0xf0a5ddc3c5077e 0x30441468c43870a 0x14dc3714c459776) (w 0x31261e984c8988f 0xbe247bc8f7077d 0xac16c4c4b980a 0x8f611e82b5189b)) (q (w 0xefc5b982670482 0x5ba5b9cbcd078a 0x313e1708bcd984a 0x105a628c6a7139d) (w 0x94c31e4c53890a 0x1b8c1268a4e98ab 0x1aec3824a4f8dce 0x2dce1af8b7298af))))))) (q (q (q (q (q (q (w 0xb6c015825303c9 0x1b9c371869105b2 0x70c0f5820a98b3 0x316e1598afb05ea) (w 0x8f615a823d05b5 0x317614c828d0481 0x18f462fc6910dc9 0x3094043808905be)) (q (w 0xad45de4c6182de 0x1844309866a98c7 0x6e40db820a98cb 0x156c25a876898cf) (w 0x48c06844b58d7a 0x50c15b8769896e 0x317440e4c6981c6 0x3172635c8cb137a))) (q (q (w 0x316a636c3b9047a 0xe1c17b4c5b85fe 0xacc17f812b18df 0x31ce5a387de98e3) (w 0xe1c4414c758d62 0x269263bc1970776 0x21ea63cc5e50bb6 0x225263dc929071e)) (q (w 0x31ee63d83870712 0x2ea63ec2ff15f5 0x2540c34c7f813a 0x242641c95d1903) (w 0x5bc2648c6104b2 0x321629b80f90dca 0x3e40b78c2505bd 0x3e46304c878a6e)))) (q (q (q (w 0x21343fe8c898a6e 0x21c464488209917 0x199c0d181ad0d36 0x322442f4c8d8412) (w 0xe3c62b4c8f901e 0x3234648c7110ac6 0x68c0d681971916 0x2022645c2090cce)) (q (w 0x6b40d78b411912 0x68c0d68c8f1916 0x3212644c6670412 0x792642cc870d22) (w 0x72c1ec4c87848e 0x24a20e5c58b0b1a 0x25e2645c6a10d36 0x1a6c4384c8d89ba))) (q (q (w 0x324e26e885c991f 0x262a64ac4dd125d 0x32144364c978d36 0x115c3714c858346) (w 0x115c29189549933 0x326e35d8a270dc6 0x255264ec4dd12e9 0x321264fc5610ab6)) (q (w 0x199c6448987095e 0x1a8c4d84c858412 0x4400a87be9913 0x16243384ca18016) (w 0x17c24284170426 0xd7c1b58b408b13 0x443f24c85990a 0x2fa651c9c50016))))) (q (q (q (q (w 0x315a652c08100de 0x1945f34ca78e22 0x32a61c783c097cf 0x2fa655c2ff0775) (w 0x204037800b091e 0x32be04380b4995b 0xbfc17b4cb1812a 0x2d0463888569967)) (q (w 0x31c448d4cb58346 0xbfc63b4cb7926a 0x32ae1c38caa98ef 0x32e60db858d116d) (w 0x21f206dc0db0271 0x34c5504cbb8256 0x1e943c881ca9543 0x32f635389248397))) (q (q (w 0x25444af861f0b15 0x32d44264951878e 0x26fa4afc1a3032e 0x1cca65ac6110d9e) (w 0x32fe1e283bb0712 0xfb41fc8b0912ed 0x330e35089269983 0x25040cb889318e2)) (q (w 0x1a744d94cc584fe 0x331e26e89769367 0x257c07c8c310991 0xfaa618c61f095e) (w 0x5bc26484550052 0x1a846184cc981f2 0x187c4f486cd0a22 0x1ac43ec87c1198a)))) (q (q (q (w 0x13746644c3198f2 0x1a8465b4cc5895e 0x9fc65bc197110e 0x331a618cc851862) (w 0x1f8c3b789a70b12 0x1f7c3e887e115e2 0x144c0e549a78d62 0x19c423f84830d9a)) (q (w 0x27a43e0861f0b12 0x1dbc3f08af10fb2 0x1f7c3e88c650fc6 0x6bc65b41cb8d62) (w 0x254461889a70396 0x321435887d90f82 0x25c05e447f98f2 0x90442d84250852))) (q (q (w 0xad415b8cc90992 0x20404382df0d2e 0x3e41ae816f184a 0x1b34288851910be) (w 0xa0413f880f1262 0x22c44c1820904f2 0x26240e5897d0c3e 0x27a44a8847f12fa)) (q (w 0x31e435887d90f82 0x70c2c64097990a 0x31e406982df0397 0x2f9c4ae447f934a) (w 0x14944aa4483994a 0x118c375854a8b13 0x1a4423f813888c7 0xe3c26c870901fe)))))) (q (q (q (q (q (w 0xf54231853f139e 0x17c584841707da 0x14f432184dd12ea 0x26ec63c85710cd2) (w 0x65c44884af12b6 0x24fc436835d130e 0x1f0c54787f50eb6 0x1ef43f887d10fde)) (q (w 0x9fc30f86cd0fe6 0x25c4e689a50346 0x120c4ba4463990a 0x331223fc479090a) (w 0x1444231453f86ba 0x2244634847f0a7e 0x261c0d1819710da 0x24fc140881d04f2))) (q (q (w 0x261a231c09704fe 0x11fe242897509ba 0x26922a5c9e90d99 0x11fc33846eb96c6) (w 0x187c37587f10fa2 0x32144d28463139a 0x257223fc09718f2 0x2e22375c1230252)) (q (w 0x12145b647f3825a 0x13741e9897500be 0x21b425780f90992 0x118c23f85110a32) (w 0x26944c389cd0c3e 0x25e63c8c85012e 0xca2231c711144d 0x11fe17082df0566)))) (q (q (q (w 0x257a4a8c39b18ad 0x1c6c65449a78d42 0xa14117877896db 0xacc17f82da845f) (w 0x1de61cb8bb4850b 0x1c225c4c70d1525 0xd6c60e4bb58d76 0x1c6c17f8389077a)) (q (w 0x248c5b6887a97cf 0xd741dd82ff1252 0x2543df4b6d98f6 0x31a40c384a3194a) (w 0x250c487812b0736 0x24f4497887d1012 0x65c0d7895f16da 0x4ac26c4c31835a))) (q (q (w 0x1b32652c4af190b 0x158c4a14ca98c22 0x30c45b68cb790fa 0x30c60cb81af12be) (w 0x83c58f81c308fd 0xbf40c381eb0136 0xe6c2b182b30256 0x20244a1890f01f2)) (q (w 0x30c45b6805f10fa 0x68c104813312be 0x1a840d68197035e 0x1ac43f1876f0d36) (w 0xa1258fc279012e 0x2db44af4c3186be 0x27442b18892998b 0x332e3268688998f))))) (q (q (q (q (w 0x2bea666c05f041d 0xef2667c2ff06be 0xbfc43e4cd18712 0xacc17e82f50256) (w 0xb7c34886e299a7 0x24f266bc35f19ab 0x272a66cc70d0e22 0x336666c89430e4e)) (q (w 0x27244a0871b13a1 0x19343834cd999b2 0x33763ef86b099b7 0x17d466fc3f90b71) (w 0x12bc2644ce18c9a 0x33962b1887a99c7 0x1632673c05f0829 0x9143674ce98c22))) (q (q (w 0x3e462442458c4a 0x33944944625895e 0x32ce1598cb29893 0xf2a672c47b0829) (w 0x121c20b4ceb805e 0x33be0ff82fc99db 0x2c00a80110f51 0x1c24326873c99e3)) (q (w 0x31cc1094cf38e0a 0x11fc0e18c738d62 0x250442c836b01f2 0x2bc43f04cf58412) (w 0xd7c4678b8e99ef 0x33e632685be971f 0x17c67dc625082d 0x33f60d78b41192a)))) (q (q (q (w 0x17c29fc53f1925 0x12bc07c84c89927 0x2bc467d853e99ff 0x324c4d386b10fc2) (w 0x15bc3f08af119fa 0x15be35885110346 0x33aa4d3cbcd08fd 0x24ec6504bcd8376)) (q (w 0x14fe29f8c949927 0x269c358834114ed 0x4cc5a08cf501f2 0x6bc29f805f0412) (w 0xa9440349a78346 0x31ec6698a779246 0x6bc350895f16da 0x8440f581ad032e))) (q (q (w 0x17c35887e30ede 0x68c0d7853f0d36 0x25c58f856f134e 0x208415289ca8a7f) (w 0x162e308858a8adf 0x289a4d3c6531525 0x32561b48b6d8c5e 0x13c0e184510061)) (q (w 0x84410587bf1926 0x274283815d02c2 0x61c0c181eb0086 0x31a4095839b19a6) (w 0x57665b894310fa 0x65c0ae86a1121d 0x6b40d788091682 0x1a6c35887e30ede))))))))) (q (q (q (q (q (q (q (q (w 0x29da0aec53f163e 0x331463d835d18b6 0x1a840d6819712be 0x25c35887e30ede) (w 0x2ea0aecb1f02ba 0x158424a818102c2 0x58609480950022 0x14fe04e84950175)) (q (w 0x28420aec69b02b9 0xa6c1e0495f8e1a 0x284638d838f183a 0x29de3848bc709b1) (w 0x5760ae84dd1295 0x16ea4a5c69d12fd 0x7fc2dd4b1f8c9a 0x1a8448b4bc78ca2))) (q (q (w 0x32563868c9498b7 0xe245f3829b1839 0x4442d4be78e36 0x32864c180150016) (w 0x316a662c3831839 0x203c1ae82a518ee 0x6bc0d6885f1262 0x25c0ae89850346)) (q (w 0x1eee3dd841682bb 0x136263bc68d0e11 0x7ac1074cd3895e 0x33d635f86e499d7) (w 0x331267dc6ab1361 0x14d46644cc58e36 0xe0c6014cfd86ba 0x300e38d829b051e)))) (q (q (q (w 0xa12680c3fd0b81 0x2552681c35d01f2 0xa941e04d058a66 0x16e413882409a0f) (w 0x18bc34686bf0b7a 0x2aa684c6e70dc6 0x125c4aa4d0b801a 0x33f42c44497891a)) (q (w 0x16261ae84af1992 0x125421b80810175 0x33f42928161013a 0x232c2578cc90b12) (w 0xa94634835d137a 0x584251848282c3 0x224440e8c69054a 0x65c0d6886d127e))) (q (q (w 0x261c4e381a3035e 0x2da04bc09702ba 0x25b20aec09d092a 0x137c04b41618d56) (w 0x2bec59481e48b13 0x19442df4cfd860a 0x343e2f984d31a1b 0x2f32688c3d30825)) (q (w 0x2c1f54d138022 0x1c0434685ba9a2b 0x345e2f987130c9a 0x85c380868d0b71) (w 0x1c4c2f98d170c9a 0x271400a8ca29a2f 0x25e42b188809947 0x346e0958a1a9a33))))) (q (q (q (q (w 0x2c5268ec70b144d 0x187c3384b158bce 0x348623787089a3f 0x2c62691c465094d) (w 0x2ecc5d189fd04e6 0xa6c14782409747 0x186c38089c49a4b 0x6fc0dd82d89a4f)) (q (w 0x349e30b8d269a53 0x16f2695c69105b9 0x15c2696c4d90d26 0x3ec00b47bb8f76) (w 0xd741704d2f81f2 0xb7c61281669a63 0x34d614880ba9a67 0x34ba5a2c9571689))) (q (q (w 0x9c41024d2f81ce 0x161269bc5bd0b72 0x313416d45858c32 0x34e61398660989b) (w 0x1b1a64ccc991a39 0x1a8c49b4d3b8a0a 0x34fe044816e9a7b 0x245a6a0c6550e05)) (q (w 0x14cc4fa4d438d56 0x26c05d4d458c5a 0x1aac4bf4d478522 0xc146008cfc9a93) (w 0x35361cb8bb89a97 0x353e07c8b1d05b5 0x2d26a8c58915a9 0x94c59c4d53812a)))) (q (q (q (w 0x1aec6008d4b0dc2 0x25fa6a5c3050e16 0x1a5c16f4d558d46 0xc5c35c4d57984a) (w 0x356e351898a9ab3 0x203a6aec1071105 0x31b46554d5f9746 0x217c441880f06ba)) (q (w 0x260c0d18197035a 0x16246a882091162 0x6b46af888298db 0x260c6368d5f832e) (w 0x354418b85891162 0x2b6e2c48adb012e 0x262a636c4690cc5 0x25c6a8871715b6))) (q (q (w 0x260c6af4adb8b12 0xc5c2c48adb1162 0x33b204bc0971aa2 0x114c1f5458980b6) (w 0xf1c208894495b7 0x7405d4ced8792 0x7c417a4d51817a 0xfe40fc8cf89abf)) (q (w 0x17dc61b4cf98c12 0x16d62da85ba986f 0x1b3a6b0c6e90b72 0x135c2024d63868e) (w 0x55a6b2c04908da 0x16742644d678196 0x2f400e80929ad3 0x11b42054d6b8176)))))) (q (q (q (q (q (w 0x35be31386de9adb 0x310a47bc38911ed 0x2edc1a98c111a4a 0x35ce3268c029ae3) (w 0x2f2a322c3f10c89 0x1c4447b4bcb807a 0x9c42db820691ef 0x1c445a64d758096)) (q (w 0x35c63938d709aef 0xefa6bcc09b02fd 0x23926bdcbe30706 0x291a6bec8dd0ba2) (w 0x2cb40f24a478e36 0xeea6c0c2dd1aff 0x76c2d04d8386c2 0x178c4754d858c56))) (q (q (w 0x36262f986b89b0f 0x85e2dc82170b75 0x1ae26c5c5830b41 0x1ac0a04d8d8bfe) (w 0x160c2cf4d8f81d2 0x99405a4d918bda 0x9cc5f74d938136 0x36561018b7a97df)) (q (w 0x302e1598c0b1679 0x1b8a6cbc71f1b19 0x366635d870b1802 0x2efa6cdc3f10999) (w 0x36760ff865b182e 0x2b626cfc047040d 0x282a6d0c35118ba 0x1e9a6d1c3650a6e)))) (q (q (q (w 0xbdc17a80c3008e 0x17b42c182169b4b 0x36a62f686b89b4f 0xf126d5c24d0779) (w 0x36845d94dad98ba 0x1c145f78ad09b43 0xeea6d7ca5f0e0e 0x9c05a4db198ba)) (q (w 0x70c4ab4db38042 0x36de02d86449b6b 0x2c3a5eac05b17a9 0x3d45f64b0f86ce) (w 0x36ee2e2858c9b73 0x1a620bbc17702d1 0xd1c5404dbd8b06 0xb6c15b8bcc9b7f))) (q (q (w 0xd746e0c4c905c2 0x1ab44a44dc381f2 0x371e32a87069b8b 0x256a6e4c4a50b01) (w 0xfdc2dc4dcb8d42 0x61a6e7c6591b9b 0x19343804dd18146 0x375604689f29ba7)) (q (w 0x1c1a6ebccf70825 0x376e3298dd98aa6 0xf1c1e485e90825 0xf2612981e0878f) (w 0x17026eec3650dcd 0xd943714ddf8cb2 0x75418982e09bc3 0xf1c67b86b09bc7))))) (q (q (q (q (w 0x37421e3c05f0bd2 0x155c3834cf78aaa 0x194c2b287069ba3 0x379e29b86e49bcb) (w 0x1f226f4c3171899 0xc5c16d4deb8e9e 0x371626f8dc49bdb 0x1c126f7c2970ed5)) (q (w 0x198a19bc33d066e 0x16f42dc820108e6 0xcf609484d88403 0x16826f8c63703c1) (w 0x34e43824df385a2 0xd141634d398e02 0xffe1ff84d89beb 0x16026fbc52d0b01))) (q (q (w 0x96431f4df98aae 0x37f62c185a29bf7 0x143a6ffc7291489 0x18fa287c54d0d82) (w 0x2a3c3c44e0184ae 0x37166e289108f13 0x2fa701c27f0cdd 0x381e24f8e058112)) (q (w 0x372a704c48d0d11 0x167a488c9111b8a 0x1a4c6e2c5a30792 0x382e34f895a9b97) (w 0x2522706c1f90451 0x1c945184e0f89c2 0x189c38686de9c23 0x13dc7054e138d76)))) (q (q (q (w 0x385638f86b89c17 0x1f0470bc7d90d61 0x382e7058e0e9c33 0x27d2707c38905f5) (w 0xbe270dc52b0e1e 0x36ac5134e1d83f2 0x38562f98e149b57 0x7ba4d3c553134d)) (q (w 0x9440f04e1f8ec6 0x388e1cd82fc9c43 0x2ad2712c30105b5 0x20ca55ac30103aa) (w 0x388a1e3ce0b078e 0x1cc11448338d2e 0xe546314e0b8bfa 0x9045688b1d18c7))) (q (q (w 0x5a2713c29d0522 0x198a714c52f0112 0xad416c4e2b84d6 0xa1c5174e2d83aa) (w 0x19441458682945f 0x782717c6e71572 0x167c1278e31805e 0x28c436f868d0b42)) (q (w 0x287a719c71f0c4e 0x123c5ff4e358b06 0xc1407c82dc97ff 0x6bc5454e378566) (w 0xd9439386e69517 0x90455c8cf49c73 0x38ee2f186b099eb 0x2c00880151069))))))) (q (q (q (q (q (q (w 0x39c3a44e3d9086 0x178c4d74e3f8966 0x297c5a64e418ba2 0x95c19682409c87) (w 0x292722c6e30dbe 0xc2417d80410232 0x7c11140a5814e 0xd3453c4e478056)) (q (w 0x39260778b2c94f3 0x1b40e78295044d 0x392e31b85a4844f 0x198271ac5f11c69) (w 0x2e12726c27508ea 0x6dc5584e4f8d22 0x394635288ae9563 0x13944594e53823e))) (q (q (w 0x2fb40e98897012e 0x22bc09681250f0e 0x395618282b31622 0x2ca416d80c30f0d) (w 0xbd40f88a9b1caf 0x22fc0da8b3d1816 0x1dc272cc3050566 0x1aa445d47719c8e)) (q (w 0x8ac45785fb1c8f 0x394272dc03b025a 0x1dc472d8787024a 0x3bc5f64771860a) (w 0xacc08e81150f0e 0x39760ca88269cb7 0x25a72dc3051cb6 0x394c4134e5f8d4a)))) (q (q (q (w 0x396c27788b31cbe 0x21cc4688771112e 0x9b413383991146 0xc141c28bf3072e) (w 0x1e1c0968e5084db 0xacc3b8c2db0186 0x9b454d8b29060a 0x352a728c1b5117e)) (q (w 0x2a6c16c8a5f039a 0xacc0da88bf04da 0xce46034e53860a 0x7e412087870b0a) (w 0x22fc0da81cd03ee 0x13bc4594c078566 0x225c07988271cbe 0x234472882f9180e))) (q (q (w 0x2a6c16d8b2905b2 0xacc0da88bf04da 0x3972603ce53060a 0xe4443982db01d6) (w 0x76c120837f1146 0x22fc1368a9b05b2 0xc1460382b3036a 0x394e27988aa9ca3)) (q (w 0x228c728818f109d 0x9041c8837f10e6 0x2a6c16c8c0703b6 0xacc45f81b504da) (w 0x3ec3c3426d860a 0x1aa44574c078186 0x209a72dc11f1ca3 0x213c45d8e5b0342))))) (q (q (q (q (w 0x2a8c52d88a303fe 0xbd46058b3d1862 0x9b472c88bf0566 0x6844514a5b860a) (w 0x2ca4563835f109e 0x30c09d8787104e 0x9b459e8c0b14b6 0x137c728426d860a)) (q (w 0x2a8e0d788b294b7 0x7fc7234ac789de 0x39540da88bf1632 0x11c6038ac71146) (w 0xc1415980471cae 0x2c645948770980f 0xbd45df838511a2 0xacc45f81b5180e))) (q (q (w 0x1dc656388a3060a 0x22ea563c3851abd 0x3ec3c3820314b6 0x2c6458e87d301ce) (w 0x2fcc13688bf036a 0x2cf418282b305f2 0x944602426d8ee2 0x38c1208a510f0e)) (q (w 0x21cc42787ff0722 0x6d40ca81a10356 0x2ca416c82f9117e 0x2fcc159826d05b6) (w 0x9b63b88b3d060a 0x1a943e9c4df115d 0x9b4451833b11a2 0x13dc413426d8ee2)))) (q (q (q (w 0x1632136c26d0ee3 0x6e466647ff8c3e 0x3ec2a44a5b836e 0x28ee0968a3a8a93) (w 0x2fda603c69b1191 0x1e1c09280e7165a 0xacc45f81b51476 0x1a7c4574a3b8602)) (q (w 0x9b44648a3b199b 0x357e34e88ba9477 0x22aa63acc7514b5 0x394663a8e4789ba) (w 0x3956136869f1191 0x28ea72bc69b11a1 0x395c15983010a92 0x232251dc26d1192))) (q (q (w 0x187465c4e598d62 0x7c1144e5b8f82 0xacc2a44e5d83a6 0x47c66645498602) (w 0x2e860ff8ba0999b 0x1a7c4688ce1115d 0x177c45b85830d36 0x17a445585d31176)) (q (w 0x28ec44b85e5118a 0x2f272fc26d1192 0x3cc0a04e61894a 0x1f8c3b7820f009e) (w 0x6e413688c90d62 0x28ec44b8e5f036e 0x9b44648ccd0606 0x398e2c18ce0999b)))))) (q (q (q (q (q (w 0x23246668e51104d 0x28ec44b8e5f04da 0x1e1a136ce55115e 0x28ee0058011002a) (w 0x1f4a666c6a1113d 0x3946136889f0d5a 0x232272ac64d1699 0x9b444f8e510d42)) (q (w 0x1a642d984d884db 0x394652d88968b67 0x136272fc58319bd 0x1ae2732c7090d1e) (w 0x255c3b347158e2a 0x39a638b8d589ccf 0x32e2686c1f51a19 0x38b2735c8b70c3e))) (q (q (w 0x2e9a716c313069e 0x35ec5f18b190706 0x35ee2378404974f 0x190c3344e6d8b76) (w 0x9b4558889a9cdf 0x14d42928a3a9ce3 0xf7c2644e73917e 0x22dc2eb8e6a9ceb)) (q (w 0x38263298e089cef 0x22da73cc5e71ca5 0x22ec3268da70bc2 0x13cc45988ab0baa) (w 0x39e673c88c509de 0x296e73c8a5b1ca5 0x1aa445d85fb1ca1 0x394e3268d609ca3)))) (q (q (q (w 0x18f273cc2b905e9 0x213a73dc45904b2 0xd041a286e30a6e 0x39f62618d90868b) (w 0x1d9a73fc68f0991 0xd1444d4a25944a 0x175c65c434584da 0xae45de4cb9916e)) (q (w 0x3a0e15c8a2e9d03 0x3042742c3891aed 0x1c441c484631b3a 0x18f2231c8bf036a) (w 0xef464c85ed049a 0x395460884630d72 0x367445f81b50d76 0x232438b830b0712))) (q (q (w 0x2344356889f0d3e 0x118e35488bb0d4a 0x1f243b78e510ee1 0x17b42fc8e6b1156) (w 0x1aa445d86b90b86 0x1c5c356889f0616 0x1a94468869f1192 0x2312231c463119a)) (q (w 0xc2c38b84631b12 0x1aa445d86ad113e 0x1a7c46486a511a2 0x1dc63898d8888c7) (w 0x23343b38e5b1a39 0x29fc5b58b250682 0x17b42fd88b7112e 0x9b444d81b90b86))))) (q (q (q (q (w 0x1dc446284631146 0x1a94468869f1192 0x39c253fc6a91176 0x22dc5d787f50e9e) (w 0x1aa445d8771118a 0x1ae438588cd068e 0x232435288d114fe 0x228c136889b0d3e)) (q (w 0x75c7054b2588c6 0xaec0248787080a 0x7e471a82f505f6 0x1964356889f0996) (w 0x22ec5928da70dea 0x1ae438a88b30d52 0x234434f88c914fe 0x6bc50447878d4a))) (q (q (w 0x1e045a38c670bce 0x1e1c44b827f1ce2 0x1c5438588b3119a 0x1dc44628a7f0d72) (w 0x1a9446886a91176 0x118c451869f1192 0x1e045a38a5a8f0f 0x2344136889b1562)) (q (w 0x225c18888270d4a 0x1ab444f8787061e 0x118c451869f1192 0x22ac27c8aa294b7) (w 0xb143c08b470f3a 0x9b444d81b70372 0x225c13f8311104e 0x1ab444f8787061e)))) (q (q (q (w 0x1a7c46484631146 0x233435d870b068a 0x228c35288d114b6 0x6e634f88c908c6) (w 0x1c0c1cd819510e5 0x17cc3268d610d1a 0x22ec0dc88c50e26 0x228c35288d10d52)) (q (w 0x1e1c188882708c6 0x1ab444f869f1192 0xd162f98e528373 0xb12231c1b90fa5) (w 0x23323c3cb470f02 0x22fc51d47d39ce2 0x28862c18a2090e7 0x28ee2318e3b1191))) (q (q (w 0x296e2318d5f1191 0x29fe0dc84e1115d 0x157c722844b10e5 0x1c042ac8acf0732) (w 0x1aec3268e551c86 0x1a6c34e88d11176 0x118c46488bf036a 0x311a439c1b9115e)) (q (w 0x226c0db82c50682 0x19347214aa384da 0x187465c88c50c5e 0x118c46488bf036a) (w 0x1a84439889e9563 0x2e82439c4631192 0x2ac455c8acf8cb6 0x6d429b86df0dc6)))))))) (q (q (q (q (q (q (q (w 0x22ec350889f117e 0x2a8c3c087c50d3a 0x232434d88d10d76 0x33e444b4aa388c6) (w 0x17742ef88c51156 0x23240dc88af0bae 0x118c6034ab188c6 0x2dae61c88b6964b)) (q (w 0x1f6451d88731189 0x35c0db82c914a6 0x9b444d8aa3109e 0x3962439ca7f104e) (w 0x21cc7234aa388c6 0x2a8a439c1b9115e 0x6dc1648a530fb2 0x21cc2e1826d1136))) (q (q (w 0x163c2f888b6980f 0x1f6463a87c1112e 0xf4c26e8aa31156 0x35c427853719c6) (w 0x301c0698a7f104e 0x23240dc88af036e 0x170c136889b08c6 0x295a439ca5b10e6)) (q (w 0x21cc4664a5786ca 0x225c2f488aa90e7 0x2ac445b8c391cc6 0x1a8434e889f1176) (w 0x23240dc88af0d62 0x294c3ec8e5708c6 0x21cc23188c91ce2 0x1c0c3268d5e94b7)))) (q (q (q (w 0x118c4648b2511a2 0x23241c48ccc9547 0x17a463a4ab188c6 0x30dc4558897180f) (w 0x1a7444f88bb19c2 0x23240dc88af0d42 0x2a8c3468c3788c6 0x234453f88271562)) (q (w 0x296e52d88a3164a 0x17944558a21112d 0x39dc3588a3b0b86 0x1e0452987c50fb2) (w 0x296c46281b9115e 0x22ec350889f10e6 0x1f1623188c90d3a 0x6e44578c071c8d))) (q (q (w 0xbd251dc4631192 0xc1c0fc83bd1d06 0xd041c48a3b112e 0x1f1473882c51146) (w 0x1a7444f88d11176 0x22fc0da86a10d36 0x21cc136889b036e 0x2a320dac4631192)) (q (w 0x22ac67184850bc6 0xfb41fe83f91ce6 0x23240dc88af1c6a 0x138441347c588c6) (w 0x6e445781b5104f 0x22ec5b588c4836b 0x178c2ee889f11a2 0x1ac4350869b0d3a))))) (q (q (q (q (w 0x2342439c4631192 0x118c464869b186e 0x51c36386989157 0x22aa067cb65019e) (w 0x231445d88b70b06 0x23242f185d10bba 0x395c46448ab88c6 0x1f4c45148b788c6)) (q (w 0x1d3c45b871b0e1a 0x301c44b88730fc6 0x1f4e0da84631192 0x1a7444f87c51175) (w 0x1f044668e770d42 0x34c3f08af10fb2 0x1d3c16480d7109e 0x301c44b88730fc6))) (q (q (w 0x226c0db84631192 0x1f1646288b304da 0x1f1438881af1145 0x105a3e2c8b3036a) (w 0x227e67183d3026e 0x12143e287330a6e 0x22cc45587d3118a 0x34c06b84db109e)) (q (w 0x1f843a78af10592 0x301c44b88730fc6 0x23240dc88af036e 0x6d4136889b08c6) (w 0x391c0dc88af104e 0x37ea0dac1b9115e 0xc1460541b788b2 0x9b63868e548373)))) (q (q (q (w 0x3432231c72714ad 0x17c451047c58bee 0x209e35d8c208fa7 0x2f7a427c6bb1931) (w 0xc146cc487385fe 0x226e38d8ba6912f 0x38ba451c7291889 0x1403f48ab8bee)) (q (w 0x8c4158407d80fa 0x10bc255407f855e 0x1c2c42742af895a 0x12ae1cc8d9c8563) (w 0x2672256c5ff1c65 0x5b2427c5d30bbe 0x35a2457c45108aa 0x1b8c3738cd50d1e))) (q (q (w 0x22ce07c836b0a6e 0x195c45bc0151a25 0x88410e84250d12 0x114c0f2863d07d6) (w 0x132416d8241005e 0x1afc35e81bb04a6 0x1b9c30d868f0d22 0x3e41b58a4b19aa)) (q (w 0x2f146be421d8a6e 0x2e3454a88368443 0x1a2665d890e884b 0x1b9c45dce7b02dd) (w 0xf663c883d8917f 0x37223c8c70f1525 0xc3c35c48c58e32 0x233622986e69193)))))) (q (q (q (q (q (w 0x17cc49b86a914f9 0x2676548890e91a3 0x234638f88d116de 0x163a303c6071191) (w 0x26c22c7c2c91bd6 0x28ee34f8a218d52 0x1a62525c9a119e1 0x7dc1144a578d76)) (q (w 0x177c4784a5b80ce 0x290420c84c894ff 0x3cc6bf8baa8833 0x2a463508920951b) (w 0x2a5642f86a910c9 0x26f4551c69b1389 0x2c9635089289563 0x273c5b5c6a5130d))) (q (q (w 0x268c2ee8972974f 0x1a6c44a49a3985a 0x2f7e35489ac978b 0x316a603c65b0b7d) (w 0x196c3844c0b8d3e 0x30b635689869843 0x266a61bcc0b124a 0x1a7c4cb4c458d36)) (q (w 0x25ea62dc97b188f 0x1ab448c4c678d3e 0x1b5636a8dba98eb 0x32663fe81a71099) (w 0x32640c8819b0ff5 0x170430b8b809933 0x25c462e880c9703 0x25ca65cc4850916)))) (q (q (q (w 0x200265dc48b090e 0x2064008800b002a 0x126c2978580999b 0xe1c18382fa99ab) (w 0x33c61c78b9299c3 0x2dd2686c2b31c49 0x124c0054b75873a 0x1c3c4a84d13893a)) (q (w 0x35a634984c89abf 0x1d1a001c1b50005 0x6d43a04747836a 0x1d160da87448e83) (w 0x1dda3bac1b50ee9 0x6d43b94777836a 0x28d60da8a348ee7 0x237a0dac1b5045d))) (q (q (w 0x13844c3422f89be 0x13dc41c4d7d908e 0x35f46ccc4df1aff 0x367627b88449afb) (w 0x37606e80e912b9 0xbe26e4c5ef1cbd 0x17c42dd4deb93de 0x237a6fdc58303f2)) (q (w 0x1a12705c97d0392 0x19ba712c253048e 0x444634e2f890a 0x38ce4c980150016) (w 0x38f2216c7470859 0x208a29cc5390a4e 0x20ba3a3c1911b46 0x154c71e4e478d42))))) (q (q (q (q (w 0x114622888cc9ca3 0x233611580210449 0x394e34d869d1369 0x96612c825702dd) (w 0x2fca582c1bd1609 0xc2417b4e558606 0x146a72bc697023e 0x2d228dc73f0f62)) (q (w 0x1cfe0358c5d0106 0x1ec612b824d0781 0x2bea0eec1dd0b4d 0x100c2de4e598602) (w 0x7c45624e5b83f6 0x2b1618782fb05ee 0x397e077830317d9 0x1322731ca5f0e11))) (q (q (w 0x1a5419f4e6b81f6 0x33f45764e718d1a 0x35646d482370bf6 0x39ce1d683a90762) (w 0x141028ae10b81 0x8ec30b823703ca 0x38ca570c43b0c32 0x13ac2728e3d012e)) (q (w 0x10fc21d84350996 0x13ac277856889d7 0x39cc4e28d27071e 0x35646d485fb11d2) (w 0xec41d6843f0876 0x17c0e48c3c89d7 0x26e44748cb90c3e 0x292c2e185f30bf6)))) (q (q (q (w 0x38f471989711382 0x13cc3708da90d72 0x186c13c84f709de 0x10ec21a823f1186) (w 0xec41d68615087e 0x8fe27589050752 0x23a21d4c1f90b81 0x2712275c9b90542)) (q (w 0x13aa461c9210712 0x2a8a275c5e90bc6 0x8fc4de8a910712 0x30f601f8404847f) (w 0x337c65cc69f1305 0x1a8461a892099bf 0x16ea739c6190c2e 0x7241094e778bd6))) (q (q (w 0x16ec02585b89d07 0x26f2743c6190c2e 0x100c19e4e898d42 0x3a2e08f82f8867b) (w 0x15a2746c6a91305 0x10ec4e28d27071e 0x1a744d64d27887e 0x1aac35188c29d1f)) (q (w 0x185430d86e09187 0x8fc46189ac9d23 0x230e0e18b94847f 0x27125cac69d1379) (w 0x3a5638b8e938d46 0x2e5474bc7170e05 0x3a4c30d8617047e 0x3a4e3918e90972b))))))) (q (q (q (q (q (q (w 0x367e17a8d9f05ed 0x8ec4e08b8f1d21 0x3a662778992971f 0x104274dc0ed0281) (w 0x2bf417a4e9d87e2 0x84410981eb0392 0x2ebc1a083be95fb 0x3a7e3b389e9047e)) (q (w 0x21a4750c0d70595 0x24141a083650392 0x3a7c4e08b8f1d26 0x9e457e876714a6) (w 0x292c4dc85c3047e 0x10ec21a843f0bda 0x17ec474805f0be6 0x1adc4b88b95135a))) (q (q (w 0x1e1c1094afd8d66 0x2bf457647878392 0x185c11f8e97138a 0x13944c94aed8c36) (w 0x16e47438217080a 0x186421d861715da 0x264a272cb95135a 0x13942fc821709f2)) (q (w 0x2e544d686190c2e 0x16c14f881889cb 0x13ac673841511d2 0x122440cc4e5137a) (w 0x1c0c5514aed92e2 0x26f411f86170c36 0x10ec21f8e3d09ca 0x2bb4666423f886a)))) (q (q (q (w 0x10ec21a829f0bfa 0x2bb65ca89ad087e 0x17c10988c30825 0x186430a89710c1e) (w 0x2bb420f88e90b86 0x185c13c85c107da 0x1dbc33f89b90c32 0x1ac43f08af10fc6)) (q (w 0x13944de85c3047e 0x10d421d843f1c7a 0x2412461cb95135a 0x17bc5258ac315f6) (w 0x82c3ce81c312e2 0x230c0f5821911d2 0x26e41dc83b704f2 0x1ac43f1876f0cfe))) (q (q (w 0x170c11f8b95135a 0x10fc71e84e5137a 0x26f454884350876 0x10ec21f8e3d09ca) (w 0xfb42dc423f886a 0x33344dc84891032 0x186430b829f0542 0x1ac43f08af1047e)) (q (w 0x26f45ca89ad09d6 0x10ec21f8e3d09ca 0x7ac2dd43b7886a 0xedc474805f0422) (w 0x13ac35887e30ede 0x26f430c861704f2 0x10ec21f8e3d09ca 0x8fc5ca89ad086a))))) (q (q (q (q (w 0xedc66f8970876f 0x26b430b8619047e 0x38f427289bd172a 0x8fe21a843b087e) (w 0x8fc34f84f71379 0x1684718859e876f 0x10fe1f485a4886b 0x61a272c5fb1d11)) (q (w 0x2482275c0470086 0xedc4c1467f8d5a 0xedc270823e876f 0xede0238204847f) (w 0x8dc2fa85fd0551 0x1a0240cc23f0476 0x85c4c9872b094a 0x1cae30c86150c2e))) (q (q (w 0x129434087191545 0x1cac4de86150c2e 0x8ec11b82a70552 0x13844214615847e) (w 0xaa43958ab09187 0x8ec11f8237054e 0xe6c0ce888c9563 0x101426787091587)) (q (w 0x24ec21d86170c36 0x8145588cdf047e 0x186430b85bb1d0e 0xa9c154872b137a) (w 0x264c11f823b046e 0x185c2dc42a78c2a 0x1a9c4e246158c32 0x2ac634f89bc8e57)))) (q (q (q (w 0x31ca153c2a70c29 0x9e404b89050392 0x264c461805f1342 0x25c42e188e909b6) (w 0x17cc4de85eb1032 0x8fc11b82a9054e 0x2eaa30ac4cb0476 0x2a32461c2b30606)) (q (w 0x32e2546c2b30606 0xa9c2f989bd0c2a 0x8ec11f82370552 0x8fc561893a846f) (w 0x185c30d87091522 0x264c11b85fb137a 0x8dc2fd89bd1546 0x186430b8c348477))) (q (q (w 0x85c73989bc847f 0x186430b89930476 0x3584395423b846e 0x185c35089bd0bf6) (w 0x8ea153c2370c32 0x17ec4de8cb909b6 0x8dc1538921047e 0x8dc2fd8ab08477)) (q (w 0x12c2dd84031306 0x8da153c6190c2e 0x133c20244e589ca 0x8ee11d843b054e) (w 0xa9e30c86170751 0x248430b84e50b7d 0x16e2153c237054e 0x186430b82a70432)))))) (q (q (q (q (q (w 0x19fc4c142a7846e 0x8ec40c83f9047e 0x3a3c11bc237054e 0x8de11b8bde8477) (w 0x5aa11fc2b305e9 0x260a012c16d004a 0x155c38442a789be 0x10ee08f82fa8753)) (q (w 0x28d2272c05f0425 0x137c4de46158c92 0x8dc4c1423b8476 0x137c74642378476) (w 0x1a944c1423b935a 0x185c6b08bde8cff 0x186626f89830c32 0x19fa395c7450ec9))) (q (q (w 0x186630c89c509be 0x3a6233fc4f71085 0x21a427b88430346 0x1d963918e9106ca) (w 0x186c4e28d270e05 0x2b8417048198c2e 0x21a4681835d01f2 0x20642a189eb0a32)) (q (w 0x15b42c380970996 0x270430f85fb11d2 0x17cc4dc84850eca 0x210c30c85f912e2) (w 0x2a041a083c48bf3 0x8dc27b85f9120a 0x17cc4dc85fb11d2 0x1acc3b289c10c32)))) (q (q (q (w 0x349c74b42378c32 0x17e630b861b138a 0x8de74c82370475 0x15b426586a50bf1) (w 0x26b474a8e99054e 0x186411b89a10bda 0x8dc0d7893a846f 0x186435b8e990cfe)) (q (w 0x8ee0228406846f 0x782153c1c90ffd 0x48459345f98056 0x105a30cc4b30576) (w 0xe6c1d4467f80be 0x1d9611b8ab08753 0x1c242b181971119 0x71c10747ff8712))) (q (q (w 0x21a61a186ce9033 0xc044eb48e9946a 0x185c30d83a8920b 0x248602484048753) (w 0xea449d81951119 0x186c34d89c51716 0x8dc4de89931086 0x26f454887651306)) (q (w 0x32e44de43a9846e 0x1ffc49d488d846e 0x1a6c4e2888d035e 0xea442186170c36) (w 0x26f45488237137a 0x14c46ee4237846e 0x106c2d343a98e52 0xa40b7441b8846))))) (q (q (q (q (w 0x260c27082368847 0x135c2e042378eca 0x186e24285708c2f 0x146028810b0271) (w 0x81a085c5571abd 0x1d960c3804304de 0x21323ffce230736 0x210e42b88711c46)) (q (w 0x23123ffc5570ffd 0x1c64383488d8aae 0x19342ab893b8736 0x84c12f81ee92e3) (w 0x1641094983841e 0xd7c3948c5880b3 0x268633489b69327 0x5fa4d6c27f0421))) (q (q (w 0xd8460e49b9828a 0x2ff444249bd9422 0xbe40de8bf69383 0x271611b83030566) (w 0x2cb410180df118d 0xacc4e282f91c92 0x27164c7899b0606 0xbe24e0c9c11231)) (q (w 0xc247074a118606 0x2a4613f8c64946b 0xbda551ce1f0ee5 0x16f2558c3090712) (w 0x6f41204ac38406 0xbdc17c837f070a 0xacc5084ae1846e 0x2bf63b0898295db)))) (q (q (q (w 0x117622e84610cd1 0x132230c387077d 0x98c3364b27812a 0x3062336c27b0422) (w 0x243a5c5c5eb0c9a 0x297a5c7c85706ca 0x2e5611b8389114a 0x2f7e13e827b0ee5)) (q (w 0x169a61acb9505f9 0xb12639c6270c02 0x1c746fc4cb98686 0x337e0218206999b) (w 0x349e4c8853110cd 0x3074549832d146d 0x2f2463981bb049e 0x1c2251bc2370d76))) (q (q (w 0x38825e4c18708ea 0xe246534c1d804e 0x6fc0de82f498e7 0x160c3268e76994f) (w 0x37e61c487049abf 0x387e1f980550825 0x20ea710c309177d 0x357c4db49c19382)) (q (w 0x39de32d87909ce7 0x26aa743c5eb0b3d 0x39ce4cf89c31ce6 0x357a744c63503c1) (w 0x160c7434e8d83d6 0xe0e11b83829d0f 0x280a120c2370481 0x8dc5564a03846e)))))))))) (q (q (q (q (w 0x202e11b880a955b 0x2b6255dc2371575 0x8dc55c4ad9846e 0x2c7611b8b1c9573) (w 0x2c6254bc237152d 0x8dc5c84b19846e 0x2ea611b8ba89723 0x21ca3eec2370fb9)) (q (w 0x8dc5284873846e 0x297e11b8a5e94a3 0x2eca5dbc237176d 0x8dc6044bb3846e) (w 0x304611b8c109813 0x308a54dc2371535 0x8dc5f44c23846e 0x300611b8c0097d3))) (q (q (w 0x27f25fbc23717ed 0x8dc61349fd846e 0x2e11b800a984f 0x2eea5b9c23716e5) (w 0x8dc55e4bbb846e 0x293e11b8a4e957b 0x4262ec23718b9 0x8dc00a4011846e)) (q (w 0x2be611b8af8802b 0x300a684c2371a11 0x8dc6564c03846e 0x331611b8cc4995b) (w 0x353a68ac2371a29 0x8dc5d14d4f846e 0x349611b8d249747 0x225a6a5c2371a95)))) (q (q (q (w 0x8dc44d4897846e 0x35ce11b8d729137 0x23da6b8c2371ae1 0x8dc56448f7846e) (w 0x36be11b8dae9593 0x36826d8c2371b61 0x8dc4514da1846e 0x36b611b8dac9147)) (q (w 0x390a722c2371c89 0x8dc5174e43846e 0x22ae11b88aa945f 0x33d2713c2371c4d) (w 0x8dc6894cf5846e 0x22de11b88b69a27 0x398a562c2371589 0x8dc39f4e63846e))) (q (q (w 0x8de11b8b048e7f 0x20ba582c1190281 0x2c6417082ff062a 0x3a465c28d9e9d1f) (w 0x266a749c73110e5 0xeea4e0c8fd1382 0x2c46d4e9584f2 0x21345fe88709d33)) (q (w 0x9fc3384e9f90ae 0x388671088a69d47 0x1b9422c82590c79 0x229a752c16f12be) (w 0x1de2753c00b002a 0x1de60ff82910ca2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,990895282651873413),(40,10330568516986596392967),(44,89464347790445215033270289),(62,900812294652559497),(63,1080969475564830864),(72,108313439240333),(75,8412530502476195242009),(82,62266801009150399167463567),(83,113260906021007),(103,5152356029419381379832756267360411),(109,5679758047641222033877368202919940),(110,9150292209824074612856),(133,1148557008301383839),(152,963870386419851397),(174,8892262976071775912072),(176,126457259556919),(187,67405731727066671241920652),(218,277330607695589446404865884176),(219,138554573168781),(220,1121500773102297223),(229,1603372184301797477),(238,8707908163811694452869),(240,810742502202318980),(241,1026919682631073957),(242,1026915284316102788),(243,1026919682362613892),(244,1026919682631049348),(247,10847144912193109417990),(256,628946084066479763374172848263),(258,819750800968704134),(259,1035923583082487942),(267,9187550532977523703905),(270,1153060608130064541),(272,1035937876733272169),(275,8560068465856640852101),(278,117659824218164),(279,136900472651816),(283,1040433780048076967),(285,1035941177416278159),(286,8412562077158187901096),(287,855785096552554662),(288,102266259734690),(290,1711436584655921197),(300,1067474069576982676),(310,1148557009375518910),(322,869298094457921684),(339,107599010140684363212693545),(342,8855301951524280041616),(343,1080987069898621072),(344,1148557009912176828),(351,837769598330101906),(358,1130533811484336284),(397,75262642718388286111776792),(400,833250051756654632),(408,9298023808193998979227),(410,1126024165750988987),(411,1153061707239088283),(413,1148524020133961878),(414,8523395679382683246727),(418,1148554810352263394),(441,1135012671898681500),(444,123159664394295),(449,1148524020670759074),(463,633902378470167539338148495518),(468,1139540463197888669),(475,819750800968704151),(483,66525352976425),(484,1067452079008948356),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(492,1787970838340345860),(493,1459221259950268420),(501,1026932878649892996),(511,8191322758109539254407),(514,963883583378350214),(515,1035941177416278150),(516,1035945575462789254),(517,1035945575865442438),(524,66498668616648501276983430),(525,8707894637619850805385),(529,8117454704923425013893),(530,900803498021822473),(534,262470492037476332790507159556),(536,923326993851793540),(538,71335183677961894102401192),(539,932334193106534532),(541,7932955736791659626649),(542,986377388634980484),(543,1062975421308764293),(544,119860593524899),(552,1153060606586691772),(558,13577312604388730724423),(560,9445602263833815474335),(561,1139543210634780829),(575,614076294861681134167680811156),(577,5030552625516973389041000359534712),(587,9150670547930928717944),(597,77380661335251488196714671),(598,76473745654667421699965096),(602,1139531116677685405),(604,9224371956933029240979),(626,89464347903039054343864345),(629,999903582089371783),(647,9408852908469007302810),(653,262472305979671133941301526556),(668,9335047910074916995096),(671,8892262985418564313228),(675,122407650373614628820762655),(676,100617462030469),(677,229256563884124),(691,628941247698974383220349649038),(695,9371815281487770419216),(706,15436906723),(708,99135754568056224505602065),(709,1603340298196131908),(711,3837377668280903565332),(729,619042261483807790925434208406),(730,75264413966151874183225470),(764,810742502202318997),(771,1153058409979240617),(778,18777597050402363529304283675741339692),(779,71939609680768615469858967),(780,100615985537171),(781,12987016787982040137801),(786,990910127669485637),(797,1135039063399366828),(798,1080994217999302828),(799,1135039063399170220),(800,9408965508355497320607),(802,314470925933311835585707646984),(805,13503584176538181550126),(816,1080995317645164718),(817,1144046262788145326),(818,1144045712428351662),(822,7464659628803211030386869069488136),(831,99135754491495030840434713),(836,7932964725840985636894),(867,1144052860663316666),(874,309519165960709828213360525348),(875,14020088508101866258492),(885,9150553421901131186296),(888,238047824478228),(906,1148554809748234424),(917,1328598175166021636),(927,477901076598071983133196140677),(928,1787965337157812228),(929,9445602263833815408807),(930,1823994134176776196),(931,77078355922212204396666904),(932,7748447747163028619411),(933,229252201357332),(934,1148548761762881695),(935,3547445),(936,864791190523265049),(937,3350805),(939,209460522156052),(940,3514649),(941,3547417),(942,3318049),(943,3186983),(945,3252519),(946,69521425837986203972133014),(948,7932901679850289528979),(949,9445818464106941358256),(950,113260906135695),(951,3547433),(952,1148554810352263352),(953,1783483730447679532),(954,1819512527466643500),(955,1842030525603495980),(956,8892371075658985758865),(957,3350833),(958,139654687866935),(959,3121461),(962,89464347903039054343880729),(963,31435797822528365793714184),(964,2695489),(965,3547457),(966,9445602261634725044374),(968,1148557009174143198),(970,1144000075715584025),(972,13614165544744260255752),(973,3481929),(974,89464679944432381115809817),(976,80273342496875),(977,6494042135699504857224),(978,14610298737421724516418),(979,756685010740740136),(980,1026900988382969956),(981,89464237222577360865640456),(984,1153051809688305837),(985,963859941059395735),(986,900800198816596040),(988,194072191664188),(989,257520848090887012944982867976),(990,3514721),(991,864771401797632064),(992,3416421),(993,3449189),(994,1085494517078286505),(1000,3481969),(1001,8523427204579471057065),(1003,1134987379439861884),(1005,3121529),(1006,77380144655277889709949087),(1010,1143994578694602878),(1011,1080944183911415920),(1013,229256563884092),(1014,154484940767252),(1017,9150553435095270719608),(1019,3383639),(1023,631418941572030871145016451222),(1024,657604719426961424),(1029,8523251547150365327510),(1036,89464347812963213304201221),(1043,77078282130749907755303060),(1049,9408789837729701814422),(1050,684627416702812184),(1057,440756830163169145189180882972),(1063,1035953266741813289),(1069,963850593599782998),(1076,1711436585125765173),(1081,9445818439364641202338),(1087,711649014467035166),(1094,9408924968811890991249),(1099,77078356174451172697350306),(1101,9408924951217289207970),(1103,6653175108600256975326136815001621),(1105,76472859994754360032903313),(1107,819735405523927094),(1108,1035908187637710950),(1109,5192923329041194566386265514852509),(1111,923346238124040346),(1113,1153060608197173405),(1115,981897982156251301),(1117,72544293960510362747117716),(1119,633901773527669423098173825172),(1121,100617461989529),(1122,9408924968812025708689),(1123,1008886589873487968),(1124,1153058409375260841),(1126,8560118009301034123397),(1128,9335174030108285902912),(1133,810728206269186100),(1140,517249969098023311461261407400700556984364),(1147,9408978994412817670306),(1151,8412616116501197168692),(1154,855784546662424726),(1160,1491011),(1161,1387164214124421140),(1168,963883583378350231),(1174,1387164214594281513),(1181,77077913403056559163367583),(1187,1134992872366907445),(1189,126458199482454),(1191,68915560935102388437680265),(1192,9445881522747390484639),(1193,1878056573977665577),(1194,1117012568181407864),(1195,1878060425221546020),(1196,7268841412844082880644),(1198,1116972980930379896),(1199,1148557009375428796),(1200,9150409303414520447096),(1202,238048294379556),(1208,9408924972110761615519),(1217,6004321182859828938078344638955526),(1225,626466576952146184164456439976),(1230,136902084051008),(1232,111230030337156604477898832),(1233,1080989268317249641),(1235,9445881522748665897167),(1238,89464680084053315413131272),(1241,138553901154425),(1244,7010605008561659625614),(1246,5192928280800835027920022259622045),(1248,67704494910301063121977368),(1250,554652452634508220337224466528),(1257,1080969471202172953),(1258,828761848849604741),(1259,855785096552554646),(1260,6936804533563372576901),(1261,779213455781740692),(1262,69823140833611887920095368),(1263,3023205),(1264,12618009843414641926166),(1265,7121289988699581522068),(1266,2810185),(1267,1481735960290443286),(1268,3416445),(1269,4612172460519766851664),(1270,131401304367238),(1271,1071984270166614182),(1272,1153061708313116883),(1273,66498963570875804693971084),(1274,1153061709319864540),(1275,6936791010669057171596),(1276,1387141674135953433),(1277,981885336094474395),(1278,77378373754333815486300305),(1279,9408708759741464232078),(1280,1157562001754161216),(1281,869299742987010207),(1282,105561169920064),(1283,10268639304),(1284,8053653528),(1285,1148557007965921468),(1286,1157565308677881920),(1287,1157562001888608320),(1288,6752323580377926148246),(1289,111225640025578959729721392),(1290,1157494381789249600),(1291,9445881521099398504638),(1292,9408668240539762811030),(1293,9408668240540568117398),(1294,833201119059836952),(1295,8560329705973257527465),(1296,136354877866071),(1297,8560329705974398525606),(1298,163281033789460),(1299,1153061709319864508),(1300,1148557008301686972),(1301,8117414156583860076691),(1302,84122639171612),(1303,869296994543542434),(1304,9445872508951536042172),(1305,1143998427991883828),(1306,9408708772936409096342),(1307,633902378470253128074449723588),(1308,9408924976506190790818),(1309,16644882519),(1310,846777897163399315),(1311,103366442524819),(1312,896315842521899142),(1313,6936804533563641110676),(1314,9445872513898734166197),(1315,9408924951217289167007),(1316,855785096552300691),(1317,1026940575633997924),(1318,139654620708951),(1319,77380587498732848208527522),(1320,105015844151461),(1321,3416373),(1322,833250050884157480),(1323,1148557008368713906),(1324,8781695141206178586793),(1325,70124486763719268796407943),(1326,7010591510958125162646),(1327,1148522920622260386),(1328,120959433859220),(1329,1148557009912398008),(1330,1044936279962443912),(1331,3088705),(1332,950360688727212182),(1333,8560158544446727987336),(1334,101166009729078),(1335,7674638263315883761806),(1336,139651399090231),(1337,563000534983155732),(1338,563003283292266521),(1339,5172633490890096238072543470485671),(1340,1711436584387518493),(1341,89464237222577360865640473),(1342,136902083264576),(1343,9371702663459204046949),(1344,4612194980714644938793),(1345,1044961022799585444),(1346,1017933926738911410),(1347,139648177987608),(1348,100065759387672),(1349,86871619936321),(1350,8412539555860442194052),(1351,3449161),(1352,13577312603838974795817),(1353,1153061709319880926),(1354,126458199769116),(1355,76171182117838041390874820),(1356,623994324093810174514053849224),(1357,1139514621721690274),(1358,3449129),(1359,3023145),(1360,115461875015701),(1361,262474118076966323544475885574),(1362,136899399245848),(1363,208923115102268),(1364,1148548761762906291),(1365,229256563753020),(1366,76171182117838041390874757),(1367,9335097462319832735940),(1368,9408708772937214402710),(1369,11990861078954968186946),(1370,1031424932129874068),(1371,7674768858908179153032),(1372,1139514621251829917),(1373,55617340025844523399823508),(1374,77380661164111953577394321),(1375,1126024165750956215),(1376,89464348029142593159110694),(1377,8560329705973257527431),(1378,75262642858011976906588310),(1379,7121271975400583848105),(1380,77380144655275690619584669),(1381,1121513968785481862),(1382,633898146676441616215547707565),(1383,9408884439714383716527),(1384,1148555905367113890),(1385,139654687866976),(1386,963875879883816985),(1387,105565330792512),(1388,77378373727307818400473245),(1389,1067478469435760772),(1390,137454121574547),(1391,136901412061238),(1392,7121271975400583823510),(1393,139650191573079),(1394,1044961022799282309),(1395,139654083772503),(1396,139651399213128),(1397,1153027620096827559),(1398,824258248752439446),(1399,64683287296536943733940249),(1400,3514697),(1401,8191210155471250104470),(1402,1144019866924883993),(1403,208919893876828),(1404,1148541615004549255),(1405,846777897297813668),(1406,7951437456570546440298380358909958),(1407,15975348768584749072392),(1408,8892267487367984693388),(1409,139650862342208),(1410,6789226065278367072392),(1411,99136086609449551411879944),(1412,99136086609449551411879961),(1413,8117414171977157157004),(1414,7121298999747529744529),(1415,8449437548707872874653),(1416,1121496924677243028),(1417,99136086640987943144570948),(1418,1080989261941514281),(1419,139652339597376),(1420,869298644079460514),(1421,109963377631304),(1422,851279847053607069),(1423,9408924972660920434854),(1424,139652339400744),(1425,9408830389920510238877),(1426,139650191573113),(1427,59847953106111429574983815),(1428,1121499673590669445),(1429,7379454324941129851014),(1430,828761849185280148),(1431,117660630114368),(1432,67404108413587084887031944),(1433,900799097895395409),(1434,8117414155483744444549),(1435,4868332964281059952613237246247048),(1436,1121499673590669476),(1437,756683907134595081),(1438,1121500773102297238),(1439,9335097462319832473764),(1440,105563586043929),(1441,8191210140077953040531),(1442,32644834507252272699064356),(1443,3481897),(1444,574472489769213077312093102117),(1445,9224227824150620070042),(1446,1153061709319880894),(1447,9187442420738211446838),(1448,6715326459403781218327),(1449,139649251729448),(1450,136903023714438),(1451,103669558433004410817028104),(1452,7674534665130284777605),(1453,828746454008922135),(1454,594278926303840326245927731336),(1455,76473745654672370307825840),(1456,8117553784115361456276),(1457,1711436585461653596),(1458,124258908332187),(1459,1711436585461260333),(1460,7084252354570109820981),(1461,136353804181624),(1462,9445881522748665594029),(1463,1153058409375260853),(1464,1044961022799618212),(1465,633901773084789919550507647138),(1466,9408839390520346402970),(1467,1144019871287582878),(1468,1044962122512515238),(1469,1121523316177813670),(1470,963857191877664901),(1471,8117414164280441471121),(1472,631419243840446821342454792354),(1473,633897844481704544926036197520),(1474,9445602261634725068975),(1475,9298023809294114586780),(1476,1148557009375576286),(1477,1148550411634647238),(1478,900799093062967305),(1479,9334903781686459678748),(1480,869298643609600157),(1481,9445881521098324426911),(1482,1148522920622260288),(1483,9445872513899875238061),(1484,896317493198864519),(1485,614075085788296581294037450872),(1486,1144046262788087982),(1487,8117414164280978415764),(1488,8781695141208258961583),(1489,77378373727310567179542673),(1490,13171484235866900856880),(1491,139654621479032),(1492,77378373727311667630719133),(1493,828761849185206425),(1494,569509848836932697064733999257),(1495,1711436585461653564),(1496,5192928283521324121560996096958642),(1497,77378373745326614956466321),(1498,1148557009174118590),(1499,77380144655277889710121122),(1500,8523251547150365376687),(1501,77378373745326616365777041),(1502,75564874335441879278280861),(1503,9408708773487305965734),(1504,846777897163235461),(1505,8117414171977157157012),(1506,139648580919326),(1507,8892375605650314944687),(1508,77078245372382394145038486),(1509,1044962122310688903),(1510,108312969494662),(1511,1153061708313157822),(1512,77380661366797577248817318),(1513,1022420481855627428),(1514,99136086640974748669124625),(1515,9445881521095975510191),(1516,1085494519158849702),(1517,8449626707038779580580),(1518,99135754491495030840434705),(1519,14610330271413866733609),(1520,8523224525002509566087),(1521,9445818439364708311213),(1522,8191210148874180280465),(1523,77077913330981370322133154),(1524,628931575185540759222739976340),(1525,9298023808193663434908),(1526,8449437547608159715461),(1527,1076461478293684399),(1528,77380661434325732129390767),(1529,828762948898250902),(1530,1148555358832672879),(1531,77075810226509984157679766),(1532,8117414159882394960005),(1533,8855301943827497287845),(1534,1148518522441425049),(1535,71939277553794800009076881),(1536,633902378470018916152197423266),(1537,9408924975956904779938),(1538,792725353370058887),(1539,9408884439712303276198),(1540,77378373727307819071586463),(1541,14362787961),(1542,101167217795225),(1543,8892375604550803497161),(1544,1139516821281816738),(1545,1135011022027219100),(1546,77380587633869427754893516),(1547,1153061708312854707),(1548,1071984270167023814),(1549,17047683159),(1550,98967322140813),(1551,1080973869852729385),(1552,9408965504507206680751),(1553,77380661294708645384437919),(1554,125355601207437),(1555,77075810226508334890238102),(1556,77380661380311127124476073),(1557,9371972920119112179817),(1558,136353804124215),(1559,9408924972107674493094),(1560,1139516820879220884),(1561,1878069771674361916),(1562,77075773310498890396647488),(1563,16644751542),(1564,9408924972111030050985),(1565,10957874945921974403120),(1566,963883583378350217),(1567,279807093712985176152765308945),(1568,9445881489759491457199),(1569,9445602261634725052591),(1570,139653010104416),(1571,136354475016279),(1572,8228216230858358964254),(1573,455617249381100916695742120071),(1574,846777897163571333),(1575,564567155771016743521914953876),(1576,139654620708919),(1577,99136086640987943144554504),(1578,1080994217999302821),(1579,1153061709319749822),(1580,633901773084911518939671339176),(1581,136354475982944),(1582,869296994543485073),(1583,1139540462862303411),(1584,42041703709569996652487871197143531665),(1585,77078245219249011094184093),(1586,1657386792460812336),(1587,123159664599136),(1588,968373436358566035),(1589,9150454357554480742416),(1590,1144046262788169902),(1591,7121271975400583717014),(1592,968380035039142047),(1593,1148557008100139191),(1594,123157516910679),(1595,1148548762098712766),(1596,1117018059497611305),(1597,869299739899117598),(1598,869298094457921700),(1599,7674777876553733906572),(1600,8191210140077483237511),(1601,5030587284512900145911517152313464),(1602,8191322758108935544991),(1603,1026918033095172228),(1604,136354877923448),(1605,17047142521),(1606,139652406165576),(1607,139648446701596),(1608,1148557007630377119),(1609,981897982156210240),(1610,1148557009375109293),(1611,139652339015766),(1612,86871888756833),(1613,77380661434360918045065336),(1614,136353871233096),(1615,9150589481488032718968),(1616,981902380337037398),(1617,1144034165945630846),(1618,999917328065290399),(1619,104465954168995),(1620,208915598762076),(1621,7121289989799294664863),(1622,65893984345899656180539525),(1623,6494033123002691993736),(1624,53199119352651849338519687),(1625,869299193969549462),(1626,208924121587772),(1627,8228216236355917185054),(1628,1387177408666705956),(1629,1080973868241920017),(1630,136351656697976),(1631,5111781310923520682971924176232624),(1632,54503459566394956265015547319466401817),(1633,138550679928953),(1634,9408924967160811716770),(1635,9298163434072474353694),(1636,68916889231292180689494173),(1637,77380661380308928101482672),(1638,9408852908468268966047),(1639,1139516820879220900),(1640,77380661164111953577566384),(1641,122060220711062),(1642,9445818456959444689053),(1643,77380587498735597255950484),(1644,1157494381789184064),(1645,9445881516150925017278),(1646,28455149672),(1647,1035923583082487951),(1648,7121267464103569645718),(1649,120960709066900),(1650,99135754568059523376398344),(1651,99135754491495030974652441),(1652,1603340298196131876),(1653,10921224649951181832200),(1654,1477290635920277571),(1655,8523251546600273993878),(1656,9445881521098324451487),(1657,5172638446277990141194655717916862),(1658,76473265944715673285705885),(1659,8301967182757513912470),(1660,77077913371525862804349097),(1661,136354877866039),(1662,75264044833085625088704680),(1663,990910128676315293),(1664,8781690634858913194150),(1665,106115154485405),(1666,9335169515515287289976),(1667,9445818439365111021713),(1668,5192923329041046992433677784809634),(1669,927837191354343567),(1670,846777347407683732),(1671,75264524642103917297320087),(1672,12101951378659562012680),(1673,1013429776952729733),(1674,8412697195593711812805),(1675,9408961006405741690977),(1676,8228216240753963761694),(1677,9408807852679108116639),(1678,1148557009912430780),(1679,111225787599528250737033264),(1680,9408965499558397796542),(1681,8855446076609772716231),(1682,1085473625552068770),(1683,1139532208941039644),(1684,103366442524835),(1685,1130504673687797908),(1686,70126220933327874010955926),(1687,99515802632220),(1688,7121271974300132548756),(1689,564557484106178380711255556244),(1690,8892267488467496321164),(1691,70126220951332925597876358),(1692,77380661420845722727334094),(1693,1144052860663341242),(1694,126456723136576),(1695,8117490733720443977873),(1696,9445881521099398168751),(1697,117659958829142),(1698,1153061709319905485),(1699,8892267488468435869836),(1700,126458199195703),(1701,631425893781140035533712720034),(1702,8523224525002509770911),(1703,6789217068525882196125),(1704,936845489248256133),(1705,6493970066010503446663),(1706,126458199531606),(1707,68916557090809215412502669),(1708,1153058409375342773),(1709,139652338868310),(1710,7895918079571503816727),(1711,1148550411634647206),(1712,9408961004756541432034),(1713,1711436585125814325),(1714,122608969900183),(1715,981886983952621719),(1716,124809335308436),(1717,62871669684270893469147278),(1718,1035950524204638342),(1719,9445872513900143747292),(1720,9335137974922451017890),(1721,9408924972108614082722),(1722,131404995559591),(1723,1148557009173881022),(1724,7010550965365929853073),(1725,1076477972109123718),(1726,8053768216),(1727,136903559659544),(1728,68915560935102388437680260),(1729,7121298997547969650845),(1730,8892375604550803300525),(1731,8855193826645483528232),(1732,1153058409979633848),(1733,1062977070912282788),(1734,1153058409979617464),(1735,6789108968389319204997),(1736,1121526065091354820),(1737,6457112614357020278920),(1738,9187519006128649724039),(1739,1139547611097505976),(1740,16710811672),(1741,12618036868861838041110),(1742,136905304703000),(1743,69520245219352135872135336),(1744,77378373727300121617735825),(1745,140204712665245),(1746,470472832268456841484048564264),(1747,1121527164602982497),(1748,1153058409308528824),(1749,633902378470036933849577357485),(1750,77378373745327715944513681),(1751,633902377326298265033976938658),(1752,58337681405932864185581713),(1753,792724253858447493),(1754,1878091761571397733),(1755,314470925933311835585707712529),(1756,8449437547608159789189),(1757,13134590746619634556964),(1758,1126026915805282482),(1759,4612194980714980483113),(1760,66498668558093459783843974),(1761,66498668580611457920770182),(1762,70126147164355531113824388),(1763,9445881516150320775343),(1764,1071983720276877513),(1765,70126147096801536703266948),(1766,8781695141208057831625),(1767,9408884439714182586569),(1768,9445881514501254660255),(1769,9445881521099398504670),(1770,544759511306613043529272934533),(1771,13909313446075121041416),(1772,9445881514501254799550),(1773,9445881516150522241214),(1774,9445872506202152771741),(1775,9408879933364501004454),(1776,9445872513898734166173),(1777,8449478083853298245780),(1778,9445881516149314142367),(1779,1139548160517439645),(1780,9187347846801680384133),(1781,71939646596753318401589398),(1782,9187347846801680384148),(1783,77380144857964063606808745),(1784,71637304344289428509073540),(1785,71335183677961894706487477),(1786,1387144422915022868),(1787,1153045214564843677),(1788,9445881521098123124919),(1789,1071983720276615337),(1790,1044962122512498852),(1791,9335178524913699397813),(1792,1135039063399170237),(1793,111225344864159681416273961),(1794,7674768869354344947848),(1795,8892253978219175354504),(1796,77380661380308926490812592),(1797,8412679160296561352741),(1798,70126220762173494038659208),(1799,9408708773487305867414),(1800,9335137994716412084412),(1801,1148557009375502556),(1802,1139547611097522360),(1803,27918278760),(1804,23958855784),(1805,140204713017569),(1806,8523224525002509721750),(1807,99135754523020228232028167),(1808,5172492347589664095907146315628598),(1809,9408663734191356371094),(1810,8892402627796626940069),(1811,631422264494694302494345109649),(1812,8301958157414907936913),(1813,1144046262788145329),(1814,1031430430090764457),(1815,111225344864159682557190192),(1816,887308094182588581),(1817,1008926177124515936),(1818,1040457421293019305),(1819,1121496924677243037),(1820,9335137998564367016093),(1821,206716307120201),(1822,981897982155882520),(1823,99516138307731),(1824,1080990362527146057),(1825,77380661434355418943291554),(1826,77380587633858430155210914),(1827,100065759666200),(1828,6789217068525815013509),(1829,8449626711987856973988),(1830,131957436235919),(1831,9445863475360982032559),(1832,77077323039688356548247576),(1833,17047535737),(1834,824258249356419222),(1835,7933050317332106633369),(1836,846777347407683748),(1837,8560329705974398263431),(1838,70124486754712069675851909),(1839,8449433044008532385925),(1840,8892344050210917433480),(1841,77078245444448234050519202),(1842,77077802650529023699435670),(1843,1337628469937086500),(1844,1148554809747972277),(1845,990907379897245829),(1846,574474002033391393989526339718),(1847,13577880060690827116624),(1848,1022421581635739802),(1849,6124886547604452458596),(1850,1031445275041407124),(1851,9408979015306290380975),(1852,855786745887121574),(1853,131957302001805),(1854,1121526065091354845),(1855,138003474841748),(1856,75564874335441879613825181),(1857,89464348029142593159110664),(1858,1148557009173881015),(1859,1085497268072390852),(1860,76473302878739515617616004),(1861,7932928714643804045465),(1862,1148550411634647079),(1863,477899565477699965141404532760),(1864,633894820470041539474336661672),(1865,8892344059559316725922),(1866,869299194305118257),(1867,9408965514403885097150),(1868,65894058146388948185825332),(1869,828748653367836808),(1870,99135754595085519656919108),(1871,54709649410832983379918876),(1872,11363464594522200317977),(1873,111225344855152482161532969),(1874,631425893818033544022566609044),(1875,8043708269823003770934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a92754c0150fad 0x22a2752c36b0d76 0x3aae00580150022 0x21c2756c35b0705) (w 0x4474c4eaf86ba 0xa4c1c14e99802a 0x1682758c3bf078a 0x180c759c1d10c56)) (q (w 0x74431585a69d6b 0xe2c1e14eb78c06 0x38b46f18b19145e 0x3c0de8e209bc7) (w 0x388600981bf0012 0x38b600580150f4d 0x3ae61c18a2f0785 0xf141df837f145d))) (q (q (w 0x30445178c429d77 0x371a621cebb06a6 0x3afe54d8ebd873a 0xc2760c39d0481) (w 0x17c46fe4ec38102 0x2c0088ea89bfb 0x6fc0dd82dc9d53 0x28de3868a369d8b)) (q (w 0x1b9404380890c79 0xe746104ec782de 0x1c3475f895e9843 0x229c0468ea69d7f) (w 0x3b2e3e5864a9d93 0xbe22c8c61f0b21 0x290a766c1bd0f66 0x290e1cc8a5f163a)))) (q (q (q (w 0x2842767c1990ff1 0xd8475c4a1183ee 0x3ac638e8eb106a2 0x90275cc09b0169) (w 0x23da768c28b052e 0x5141204e219c42 0x2ae40b7816b010e 0xe5c1c882409da7)) (q (w 0x3b5e71a89b49dab 0x15a26c1c2931b05 0x3b6662b8b4d08e6 0x5a76dc6550d0d) (w 0x3b7600580150022 0x2e4a76fc24f0dcd 0x3d441a4ee18d22 0x2842771c82301c6))) (q (q (w 0x15947194a118566 0xaec70e4ee58aba 0x38b60088e2c9dcf 0x902753c0111d4d) (w 0x19243374ee986fe 0x3bae1598e1c8c93 0x2f0e55c8bc30481 0x3bb670e8695143d)) (q (w 0x7e417a4eef8bfa 0x3bce768822a9de3 0x231a774c3851dd1 0x37ea77ac121024e) (w 0x3bca77bce35173a 0x3bbc70e84210572 0x1602304c60903f2 0x3bce3928eef8922))))) (q (q (q (q (w 0x90277cc7311591 0x118277dced515e6 0x387445e4efd86ca 0x17dc77648bd837e) (w 0x123624686649ddb 0x2e4277fcd250781 0x3aee75d8ba9050e 0x6ec44e8b111195)) (q (w 0x49c090895c9e03 0x39b673685bc9e07 0x2e742dd4f058bf6 0x3c261cc8e449e0f) (w 0xacc5968ae117d1 0x3c365638b189e17 0x3c325fac53d17e9 0x39340c24f0d8566))) (q (q (w 0x3c4661e822a9e1f 0x11bc12082970c12 0x27bc50f8273173a 0xae434a82fb0bf6) (w 0x17ec35c460985f2 0x3c560e88b3e9e27 0x3c5e089811712b9 0x255278cc6510b75)) (q (w 0x12744aa4f1b8a42 0x2b446314f1d8926 0x7cc1154c638482 0x15544aa41f38516) (w 0x3c862ae89549e3f 0x902658c0631961 0x114c31f4f238c6a 0x2c741704f258b42)))) (q (q (q (w 0x190c2dd40eb81d6 0xad40e682409e4f 0x32c2794c2db05c2 0x1c5c4da4cb1852a) (w 0x1c8c35c4f2b926e 0x148429780149e5b 0x19c422f866a9e5f 0x3cc6329895488bf)) (q (w 0x3c6a799c65f0e11 0xf742d34f1b8a5e 0x15947904f358c52 0x11bc7688f109e43) (w 0x387477682b913de 0x6ac40e4ed183f2 0x61c72687089ddb 0x3ce60a1895c9e6f))) (q (q (w 0x2b1279dc1f91e09 0x1f0c0e54ac59daa 0xbec37a89ee8397 0xf323e1c1f91c3a) (w 0x17ec3e14f3d9732 0x3d062f88e0c9e7f 0xc7c1c38d831589 0x360e1838e0e958b)) (q (w 0xec651783b11cf1 0xbf2579c39515e5 0x64c40e4e0f872e 0x3d1630288c89e87) (w 0x24727a3c11505f1 0x5a27a4c6a90d5a 0x181435c4f4b828e 0x24743b889289e9b)))))) (q (q (q (q (q (w 0x3d465c883c49e9f 0x3d4e0dd81bd0449 0x7e450f84210455 0x1b9431989549eab) (w 0x3d6604e80bc9eaf 0x2d327adc4050b81 0x28a27aec65b073a 0x34227afc5311572)) (q (w 0x1b8a3e2c7c51572 0x15946114d099572 0x1b8c37085390c6a 0x14e641486bb1572) (w 0xefc611c267149d 0x263c6d4898c9ec3 0x9d42b38b7a9ec7 0x3d867b08ba89ecb))) (q (q (w 0x282a243c48717b9 0x19dc6014f6786ca 0x300e02e8b068cef 0x1aec381847318ad) (w 0x140c19a87049ed3 0x18d464982410a02 0x229451382b10dc6 0x35ec69b43358d76)) (q (w 0x10141388b7a8a07 0x3bf44354d7b8cc6 0x36844314efd911e 0x204e45c8813110e) (w 0x260c109876317bd 0x2e3445688a28ec7 0xd4c62e48b980be 0xd4e1c38bbb0786)))) (q (q (q (w 0x367a575caeb1e31 0xbea3a1c2f50e86 0xc2c4794bdf84e2 0x2ae419a4f6b862e) (w 0x160c6d386590cb6 0x9c43304335914a 0x3dbe31783829edb 0x3d927b8c4731df5)) (q (w 0x3dc43314f6583fe 0x297a7b2ced51eca 0x7827b8c26d0c5e 0x3dbc5134f73849e) (w 0x9d42b34a2784da 0x167c74485a29edf 0x26942ec89c69d13 0xf840ef85a29eeb))) (q (q (w 0x3de602385bc9eef 0x8aa7bdcc1f11b9 0x26a2532ca65145e 0x196c6bb4a7f94fe) (w 0x3df632d85ba9aef 0x3dfe47285e5135d 0xf861f081d71bf9 0xbd2783cf070b79)) (q (w 0xe0c6bb4f819dd2 0x16f26bbcc1106c6 0xb9c4f782411ede 0x18f43724f6f8572) (w 0x3bfe5018efe9f07 0x5400580110f69 0x3e1e1c38ca69f0b 0x3df612082371ef9))))) (q (q (q (q (w 0x1b8a557c3dd155d 0x110412045278a4e 0x1afc10b86510c9e 0x18b4317868d0d7a) (w 0x19343278ca29f13 0x3e3631782409f17 0x3e3e2f985f512e9 0x3e4631782490d05)) (q (w 0x5bc0a3808f12a9 0x193c6e64f9382d6 0x3a0674082409b9b 0x2ae41b686551c85) (w 0x19ce3398e429f2b 0x16827cbc1a110c1 0x19ca7ccc435048e 0xe5476046738c5e))) (q (q (w 0x3e6e76a81869d83 0x33ba6c5c5eb1b15 0x196c7214f9d9daa 0x3e863308b4c9f3f) (w 0xaa25d2cba51b75 0x36ee05f80b704d2 0x3dba7d1ced51015 0x3dbe7d18ed50d2a)) (q (w 0x2542791c6bf1e45 0x3b547404ee59dca 0x10d2740c6e50c6a 0x2ae27d2c6df0d1a) (w 0x1b9a7d3c6e31eba 0x3c8e55c86e31e46 0x383a7d0cf691f41 0x49c6bd4fa983fe)))) (q (q (q (w 0xe5c5d082fd0cba 0x10127d5c5ed03fe 0x198c2dd85b90406 0x18d476f8b3e9f5b) (w 0x3b7e12785a4967f 0x185202ac055160d 0x22422d46158c8e 0x3ec60e282c49f5f)) (q (w 0x2cfc7918f6f1f39 0x3a459a4f6f8b06 0x5ac08b80dc966b 0x142e28581569f3b) (w 0x3d6a7d9c06112b9 0x3d6e05180a104ea 0x3baa72fc2b31cbd 0x180479a4eeb8602))) (q (q (w 0x296e1868a5a9e6b 0x2dd24d3c70f134d 0x1c746784b758aca 0x2a462f28a9099e3) (w 0x37327dac3171e59 0x17141534dcd8bea 0x3b360df8ecc854f 0x318a786c3131e19)) (q (w 0xb8c7104c63963a 0x3aee1838eba9c43 0x232279fc30f1e7d 0xc1c6214fb78e2e) (w 0x3ca66948f289887 0x3e527c4c5f31f11 0x19f43394f958e1a 0x19f60858ee48ce7))))))) (q (q (q (q (q (q (w 0x1cfa55dcec51575 0xc04521473f8012 0xec61dc83b09487 0x18521dcc5fd1ea9) (w 0x9bc7ad46158c26 0x2fa67628be89dcb 0x378a4dec38f1379 0x17dc7684de38626)) (q (w 0x2e962e28ba49da3 0x28f23e2c5f70f89 0x7cc31e4f5586d6 0x114c1f58429084e) (w 0x79469482b50482 0x16746e0800504a6 0x1a4437286970992 0x3e4170853705b6))) (q (q (w 0x22cc10e41f386d6 0x109e1848e20843b 0x3a02214c71b1379 0x39dc72248b39572) (w 0x4ec76649bd98ae 0x315e1718f0114da 0x300452f86351a39 0x367c1cd8c571a96)) (q (w 0xc14160870b17e2 0x17544d74bf18566 0x1afc7c64c578bce 0x2ae46e0c6e30dce) (w 0xc8c187882e9c43 0x39de34882fc8647 0x3882740c54f1e3d 0x11bc4904f019d7a)))) (q (q (q (w 0x24866fd8e351da2 0x2f9676a8be51df5 0x2ffe2b2865917fd 0x208a768c1470305) (w 0x318278fc1a9035e 0xe747994c6186d6 0x17b45b74f338aca 0x35825f8c70b17e2)) (q (w 0x3d6e2c185ed0cb2 0x3ca27c6c4930b01 0x171c4724fb99536 0x23aa2e3c84f11c6) (w 0x3dea2e9c5cb0ba6 0x1b82427cc1f1b0e 0x193452f862f1f22 0x361e35d870d04da))) (q (q (w 0x3dee47385e5136d 0x1f927c8c69505ed 0x5443f4fbb824e 0x70458f88d29f7b) (w 0x15347284b1f837a 0x5400583d09ca3 0x1a343714fbf8022 0x1a5415c8f7c9f83)) (q (w 0x3f0e0fc8a5f05ea 0x25b277bc2731ded 0x273a2e5c9730b96 0x294c4894fc589e6) (w 0x3f1e27789ce94a7 0x13bc4b44fc99336 0x3f227e6c9751f97 0x38827e4cd870d4a))))) (q (q (q (q (w 0x3f223bcc5370ef2 0x8c47104fc9835e 0x224407f886d1f46 0x1d540ca81390342) (w 0x265c392852b14a6 0x23b44d2805f035e 0x17cc7c7832b1212 0x22d27e4c3a31f92)) (q (w 0x3f2446584ef035e 0x17cc6c38a869f93 0x3f267e488471052 0x3f2449283251c29) (w 0x1a944cd4fc98746 0x3f4652684f91f9f 0x42c7e9c1951121 0x3f467e884f3132e))) (q (q (w 0x3f564e384ef1329 0x3f3402f8a250425 0x289613f85db0392 0x3f364d284ef1319) (w 0x3f347ea8fd11449 0x23b427788e0944b 0x3f4627788fc9f9b 0x6bc7e68a251212)) (q (w 0x2ae41584a259f92 0x22144308f5d0cfa 0x265a7e4c70b116a 0x1c2c7d34fcd89da) (w 0x14dc352884b0d76 0x20a454581a91046 0x3e9c277883a9f4f 0x2462512ca25108e)))) (q (q (q (w 0x20bc7d3c4ef035e 0x12b2512ca25124a 0x344273ec6271cfa 0xba47d54d1187da) (w 0x17b435c8f231ede 0x24647e48fce85d3 0x6bc0ca81a109de 0x3eae0858c1a9edf)) (q (w 0x6bc4cb81951122 0x23f27b7cf6f124a 0x1c2c29c4fd5835e 0x6a44118a87159e) (w 0x13bc41d819d104a 0x3dbc423882f0bda 0x1a945074539944a 0x1945934a258d92))) (q (q (w 0x3dbe10183fb024e 0x21f4404871f0ef1 0x24f4452890f1682 0x2baa3bcc1ad032e) (w 0x2e3c29b8e211f82 0xc2c49188a110ae 0x68c3bc87230d72 0x40c1eb872a8ef3)) (q (w 0x14409c8c531306 0x17c3aa87670f2e 0x724575ca530e57 0x24bc49a8b151faf) (w 0x3f6633385a91256 0x24540e485db15d5 0x1ae418589111236 0x16a43bc8fd90e46)))))) (q (q (q (q (q (w 0x23d41858f2c8ef3 0x3bf23bcc77911e6 0xc2c39181970346 0x3da2575c923127a) (w 0x3f5c48a4efd8712 0x24d2488c9111236 0x170c495892f1fae 0x22041a9880c9257)) (q (w 0x33b43954f2d915a 0x3cb42428a530f2e 0x1c8c18588130392 0x6b40d1892b1222) (w 0x1cae2e18aeb032e 0x6b443c83531009 0x23d41858723032e 0x17cc395889d11e6))) (q (q (w 0x14e42d484f30ef2 0x246418589328e57 0x1b2450086b909de 0x244627789328ef3) (w 0x62c40883531109 0x3d82495c8b5033e 0x24ac430853706ca 0x24ae18584ef116a)) (q (w 0x24ac575c4ef1231 0x1cac3648a011222 0xd4c401472b8a72 0x23840cb81ad10ee) (w 0x2364185872309de 0xba2495c89911ae 0x2d0443e8537066a 0x229427784cb032e)))) (q (q (q (w 0xba62f68779121e 0x3eb46368f9918fd 0x160c1188635010e 0x22cc32e8d7a866b) (w 0x10d47b286d9024e 0x2d0443e8537066a 0x28340d68809032e 0x132c452890f05d2)) (q (w 0x160c27984ef0d92 0xba62f687791b4e 0x197435e86331d4d 0x14dc79186e30dce) (w 0x22840d18857171e 0xba439186b90616 0x17b43bc8da71cfa 0xba629c892b0e56))) (q (q (w 0x1fe41b281a71045 0x20a41c38353077e 0x1fe41b28bba866b 0x20940c8819b1046) (w 0x377219ac829066a 0x35dc50546d98a6e 0x13bc19a883a8e57 0x20bc418830b0e46)) (q (w 0x31aa174c53905d2 0xd9437183c10d7e 0x224443683870a6e 0x211c0cb81ad0346) (w 0x1de63528a14866b 0x24fc49283350d92 0x293a19ac2e90a72 0x306a459c3c1051a))))) (q (q (q (q (w 0x265c495c52b0e56 0xba419a88cb127e 0x2e5c4fa42e98a72 0xa3c1e043358d76) (w 0x1c2229cc3651c42 0x6f417c49f58cb2 0x7fc1204a01837e 0x148c2998e3c941b)) (q (w 0x28047d14a4f9dfa 0x20407b816e971f 0x5cc68980b6972f 0x2740c34ced828e) (w 0x2a0a6eec5551af7 0x2f273ec5830bde 0x3cb604e818708ce 0x3d8631983e30b49))) (q (q (w 0xf161df8c230789 0x2322174c69f05d1 0x22f43044c238bf6 0x7e42d4830f1e7e) (w 0x3cec0248a1e917b 0x65c43e4f3b8bf6 0x3e660d7893e9ecb 0x902682c5231a09)) (q (w 0xd04163426784ce 0x3eb66118f989f47 0x13f27ebc1af0ef1 0x3f5c7d64fd98bfa) (w 0x3b527d6c2e90d92 0x89e45a8ef5044e 0x89c7ebc1951109 0x1a5417a81ab1022)))) (q (q (q (w 0x298c27986091e76 0x22d449985fb061e 0x7e42658fad132e 0x3e24371422785d2) (w 0x3e2635289288c13 0x89e11387511231 0x3eac390c7211845 0x1c8449f81951122)) (q (w 0x3eae3878c1a8e43 0x89c39084ef1249 0x1c8c611422785d2 0x28bc7ec88cc8e43) (w 0x338417a8f030572 0x232c0fc8307070e 0x3f660cb88909f5b 0x1c8426589971f5a))) (q (q (w 0x1c8639088cb1256 0x249418f87231e25 0x89e17482270e42 0x1c862c181d715c9) (w 0x24ae1e883cd143d 0xbb476a81cf1c19 0x3eb609381211256 0x3e7a77bcef71bf5)) (q (w 0x14ac3878f5f066a 0x33b60408cec9fb7 0x26f27c3cf871d99 0x26f635d870f0aae) (w 0xbf2113c69f044d 0x2a1a7eeca5f0572 0x211c2fd832314c6 0x89e17482270d3e)))))))) (q (q (q (q (q (q (q (w 0x236a174c52b1379 0x1ab4113432381ca 0x28ae0728a2a844f 0x232c44889bd139d) (w 0x3c4e18f8f129fbf 0x1caa7f0c4f312d1 0x1dc7ac4fe38a56 0x2cfe59f8fa49fcb)) (q (w 0x1702684c5371a11 0x541e54fa58cba 0xfa41f184410022 0x541e784c89fcf) (w 0x1104008800b1a2a 0x6f40ff8e209a2b 0x3fae02482fa9fd3 0x22ca57ec00315f9))) (q (q (w 0x5bc12c80911dd2 0x65c43c4fed86ca 0x1b8c7f68e7e9fdf 0x14dc1b287290752) (w 0x17ec45e88c88753 0xfac0028b54917b 0x189c5af8d6908ca 0x18b61458f190c5a)) (q (w 0x2c544b985db12d5 0x18263048e3892d7 0x22ac3e281f50c59 0x388432884f30be6) (w 0x1822316c71f0a6e 0x182638f853706ca 0x1f161d68a6f1405 0x2132455c5e70cfd)))) (q (q (q (w 0x2c5643888610216 0x3f7a5afc3d30b15 0x103426584fd0d3e 0x1a940ca8b150a6e) (w 0x21b258ac22701ae 0x65443d4e218d3e 0x24a448c8537137a 0x1a9458a88a110ae)) (q (w 0x250a4dec22701ae 0x24cc42c88a51fb6 0x35c35289bd121e 0x3f8c43049bd844e) (w 0x24a258ac87110a2 0x368c4cd88d30752 0x1a9406989bd162a 0xea6356822701ae))) (q (q (w 0x26f643084ed10b9 0x13b448a88ad1fb5 0x3d746844b159836 0x3e7c6844f198d76) (w 0x3d7635d8537066a 0x311a7cfc4b90029 0x35c1d489bd162a 0x38821d4c6ad044e)) (q (w 0x19647f349bd81ae 0x2d460868b50962b 0x26f46d1869f1f31 0xea61d48c1b044e) (w 0xf124dec6ad1249 0x283c4a183650616 0x13bc4cd86c9035e 0x234c06b88710a6e))))) (q (q (q (q (w 0x283e35282270752 0xc92710c1971129 0x18b670a86090c5a 0x283e3528a0f15c5) (w 0x6bc1588d7710b1 0x214606b88511dba 0x3d747efc1af1149 0x15744288fe39b46)) (q (w 0xe6c4a88fc91ed2 0x1c2c27780d702e2 0x218445a8f5c90a3 0x3f8c0cb884c92a3) (w 0x35c428895101ae 0x3c62428c70b09de 0x215a4a8c861116a 0x3f8e06b8fc98d5a))) (q (q (w 0x3f8c6d18fdf1e31 0x35c277870b12a2 0x10cc2b4495190a2 0x3c7824fdf885e) (w 0x196c1928d09046e 0x160c2f68da70d72 0xd6419a8da309e6 0x1aec38585370dc6)) (q (w 0x17cc58f862c9e0b 0x31d47ef8f05182a 0x368c3718359073e 0x21444a88fc90a6e) (w 0x13bc50786bb0e16 0x35c35280d30996 0x2422113c3a9044e 0x21521acc2270d3e)))) (q (q (q (w 0x1c2c44e8f190346 0x23f43528fef121a 0xd66113835909de 0xa60148023016d) (w 0x1caa1cfc359150d 0xea64148711149e 0xd64316c69f108d 0x20c40d4882290a3)) (q (w 0x20a41d48f5d12a3 0x13bc41d8a890e16 0xd661ac8851073e 0xe7e18681151dcd) (w 0x2da156cb770559 0x3ba440543a9812a 0x1afc3178efe90a3 0x24b2507c6e30dce))) (q (q (w 0x3bf461b492d8682 0x293e2658d771936 0x289a544c1191431 0x1a7449b4a279aee) (w 0x17d423684049937 0x6f40e08b1f0b82 0x14dc5074b1f801e 0x193458f8dd29dcf)) (q (w 0x289e35d86e9144e 0x16141b7832f14ad 0x148c2588e13066a 0x5460a8833e86df) (w 0x25d252bc3951bc9 0x90258fc81d00b6 0x3afc75e8d0514ae 0x232c6a28c951e42)))))) (q (q (q (q (q (w 0x3256258869894af 0x3b6256dcadb0991 0x22a21b7c26d06de 0xcbc34c4de58d52) (w 0x3afe35688a69d7b 0x3bfe31782490d0d 0x19543718d0906dd 0x1aec76c8b4d0a46)) (q (w 0x34262338efe86df 0x3d3276cc30b11ed 0x62c42b4eff863e 0xe541cd82be9e0b) (w 0xf3c07e84c8872b 0x110400a800b0022 0xafa7a6c6331fce 0x3d7634c84c9018e))) (q (q (w 0x20fc7e4c30b1c29 0x3c1443d4fe3905e 0x22240c588649e0b 0x3f8c782830b1c2a) (w 0x1d0a70ac6ad0d52 0x20a44178ee90616 0x3fb60cb887a9e0b 0xc2c7668ee90e85)) (q (w 0x18bc3488f051fda 0x18241b28e390dc6 0x132c3568e150a6e 0x97c0da460989ee) (w 0x38560d18fe28e87 0x385442b8fc910c9 0x3e1a70ac6ad0d52 0xd9450788a10616)))) (q (q (q (w 0x132c3568e150a6e 0x212a304c4f70c12 0x3782507c895032e 0x1af46b74de18a6e) (w 0x364432784c31fce 0x352a70ac6271b4e 0x20a4356882f17e2 0x212c35784cb09ee)) (q (w 0x31543704bf189ee 0xc5c6948b7298ab 0x234418b8d9706be 0xb843488c5491a3) (w 0x316429984c51bda 0x1a1a62ac35f062e 0x31662488ef308e6 0x17e62d285f90991))) (q (q (w 0x22d433e8a5f06dd 0x132c19a8c751a8a 0x390c6848a9286df 0x15346e9467d8ca6) (w 0x278e07989e29a13 0x20fa694cc111b81 0x39042e54dc18d52 0x38e606180fc8b97)) (q (w 0xdba720c5f11ef9 0x1e1a1b7c8b5112e 0x225c41d88fd00be 0x9fc356891909ee) (w 0x26544c688b511c2 0x31d23c3c2b10682 0x1a346f948979a96 0x35bc6cb8a31095a))))) (q (q (q (q (w 0xf3a256c5ff0c4e 0xc1c66844418882 0x35be022818699a3 0x3b9a6cbc53d0999) (w 0x68c41f4df386ca 0x1aa449b4ecd90ca 0xa4614882409dcf 0x3a92779c2490551)) (q (w 0x5ba752c53701f2 0x301a6abccc91aae 0x22ec6f34c0783fe 0x3e463048bb8a6e) (w 0x2a444db4c618a6e 0x169c2c1860c9523 0xf4c30e81c30b4a 0x1745ee86710426))) (q (q (w 0x16fa5eec40d0502 0x441e74f058406 0x270c13689aa9efb 0x3b5e76b89289f0f) (w 0x184e30886131341 0x1054208801907b5 0x21ec639887c8033 0x3f266d1884c9343)) (q (w 0x3c027acc48f1eb1 0x4847dd4f018e1a 0x208463d8b0c9f77 0x3f8e2f18978961b) (w 0x3fbe49185e31229 0x3fc622684490b3d 0x1a944da4ff3894e 0x3f8e7f189ca9feb)))) (q (q (q (w 0x25e26fac0d71be9 0x23e27fbc9b50ba2 0x39e27fcc9010ba2 0x17e21bfca6506fe) (w 0x12c45914edf9dbe 0x3ff609382fc9ff7 0x101202cc28100b1 0x3ffe2dc85bb0096)) (q (w 0x1a3c31e84510991 0x335c6ff86e704a6 0x1146295872906be 0x8fa66bc2031ff9) (w 0x10fa11fc1f90602 0x1c9c49f443f83be 0x322450a4dff8e3e 0x1c8c69e4ffd8d92))) (q (q (w 0x34f63648a151ffa 0x263a7fec4f71475 0x1a8c4a150018d52 0xc2c30586b8a007) (w 0x263c49b891d0c12 0x1a7c69e86a91362 0x6bc41f46098d5a 0x34f67fe86090d52)) (q (w 0x14dc1b787871829 0x20ec2e481a110c2 0x263447089971232 0x1a7c35d8d3d131e) (w 0x1ab430483a31ffa 0x18263548ff486df 0x18223c3c6a31335 0x1c2c3c3436f86de))))))) (q (q (q (q (q (q (w 0xdbc69e898f132e 0x1aa44b6436f8d3e 0x1a8c4e7436f86de 0x1aa427789b08c13) (w 0x306a1b7c36f0d3e 0x3c644484787944e 0x232c0d4819d10da 0x289e34f8a4d0d3e)) (q (w 0x24fc3528a4f139d 0x232c4cb836f144e 0x6a44364a278d3e 0x1b2450a89cf1d4a) (w 0x293e352869f132e 0x3ea260ac4cb186d 0x2ae432d81ff13de 0x3b435d81191176))) (q (q (w 0x34f40ce88909a7b 0x273c0d4886d182a 0x293c1ac86a5142a 0x265c1b786c90c1e) (w 0x2856513869f1196 0x289c50a870d1835 0xd645b78c74942b 0x2fc2513c71f0be6)) (q (w 0xd643528a27035e 0x289e1b78a1509ee 0xdbc1ac821d1e3d 0x22d444b899a949f) (w 0xdbc50a8359149e 0x6a40d887fa912f 0x285427b8896949f 0x13dc50a48978d4a)))) (q (q (q (w 0x2044630886097e3 0xd6441d81ab0342 0x289e513836f17e2 0x3c7c0f9c6b503e5) (w 0x289c27b836f06b2 0x285244bca15112e 0x2c0a512c897144a 0x2b5c62a88a51a96)) (q (w 0x289444b835918aa 0x285427b836f142a 0x234427b8358944b 0x285444b8a250e3e) (w 0x2346277889786de 0x14ac1698a291835 0x68449f4a1586b2 0x225c50a8451144b))) (q (q (w 0xd6410e886d108e 0x1146468869f06de 0x21b422889931449 0xdbc1ac8847043a) (w 0x234434f88970a56 0x306a228c89709e2 0x13c41ac869f14ae 0x211c49f81951122)) (q (w 0x1a7c468836f09e2 0x11443c38451112e 0x3eac468836f0996 0x1982228c89711a2) (w 0x9c42db878788de 0x1c1c3478e7709b2 0x33e44c048d18e0a 0x270c4d589b712de))))) (q (q (q (q (w 0x177c2eb88e7123e 0x1a8434f869d0d36 0x16e456682409327 0x1a3436086c3178e) (w 0x1c6c3268d730e06 0x1f4c4cf4a158712 0x3dec2f185d712de 0x170c50a8a25936e)) (q (w 0x13744c04a279182 0xf041a08cb49453 0x26442a8871d18e6 0x25ba52bc389090a) (w 0x184c13c8a571452 0x1f7c4f487d118ca 0x289c4db86b10fb2 0x247c4c089c31356))) (q (q (w 0x25c746820e944f 0x25bc42081c300be 0x138407c88e708fe 0x240c433823f09ba) (w 0x32d46b183410692 0x26043088f87137e 0x24e435789ab1386 0xe6c0ce888a9453)) (q (w 0x1dbc4e18a299452 0x295e49c86b10fc6 0x1dc4cf8b5f13b9 0x25bc40b83f90fa6) (w 0x239c23c84850916 0x295c4db8a910c26 0x1f643ef87c10fa2 0x24e44d589810d62)))) (q (q (q (w 0x239c2f4896e80ef 0x28943268c391b92 0x267c2ee89928917 0x1f6c03b448b8916) (w 0x18942c540778d62 0x39cc1758b0e8b17 0x1444433858b133e 0x358c65483491206)) (q (w 0x1c1c4df8cb514be 0x199c32687190f22 0x15444d588c10c22 0x27a43e88a911386) (w 0x1ac43ec87df0f82 0x24e403b899105d7 0x136c4c8458b9302 0x1de4c080770c4b))) (q (q (w 0xbbc4338b910779 0x26445e881a303fe 0x35cc383855109ae 0xe24513871b0c9a) (w 0x26ac24588c100ee 0x247c08f88411386 0x28a454840779302 0x1f7c3b789e90fa2)) (q (w 0x264435887e30fb2 0x3bac49c88e705d6 0x26044e189ab0676 0x72470c8ce885d7) (w 0x289c50a85eb133e 0x270c4d588c10b16 0x17f42de44d7923e 0x1c3c2c0458b87f2)))))) (q (q (q (q (q (w 0x12144c88d270aa2 0x26fc23c858b12de 0x1f446fa8d630c26 0x1f643ef874f13d2) (w 0x21044db86b10fc6 0xbf452a8695185e 0x360c49c861105f6 0x162e48f88e703f2)) (q (w 0x26fc2428f5f1321 0x63c6b1861310ce 0x1f643ef89e90fa2 0x184461789b71c76) (w 0x121430946119182 0x6bc312470f936e 0x184470e8a551082 0x239c0fc8d831272))) (q (q (w 0x162c1cd888b0732 0x1bfc2df4611923e 0x25bc1fc85fd1a5a 0x239c0fc858b0c22) (w 0x1dc175890309ae 0x270c4c0891f0916 0x3cfc35c40779356 0x2602175c5fb061e)) (q (w 0x1de03b89bb09be 0x2fb21fcc27f0cd5 0x1a7403b448b81f6 0x94c339863c80ef) (w 0x2ce468e82b10b32 0x26ea158cb6f1802 0x260403b84d789be 0x162e3278c1880ef)))) (q (q (q (w 0x31ba03bc69b00ed 0x1c7c70a46118616 0x260403b84d68c4b 0x135e08f82fc80ef) (w 0x18f630f85db0cd5 0x193c2698b990809 0x19ce2dd85bd05f2 0x16ec2dc804b0409)) (q (w 0x30241a78d248e3f 0x24c23c8cbe30fba 0x70434c47d38d3e 0x6543fe47db837e) (w 0x64c40448178356 0xbf2420c81710fa 0xd8c37348678096 0x15346fc488b8c5e))) (q (q (w 0x239e27789869183 0x230426d898b0d36 0x211a481c7290d7a 0x1a7c458499389de) (w 0x19124d5c8cb133f 0xf0c40e89c704f2 0x22e477488a31ae2 0x232c4ba89b1139e)) (q (w 0x191639484ef09da 0xc2c304c6091361 0x1b8c1b188c10c8a 0x147c522813306b2) (w 0x147e48187290d7a 0x13bc4658c4311d9 0x211a28fc51f0e52 0x13ec4c9464589e2))))) (q (q (q (q (w 0x240c34f851f0c8a 0x310c17f8b7289f7 0xd64276836e8a3f 0x1ca4621836f8a3e) (w 0x76c77483be8a3f 0x191666782ff06be 0x3d3477e84ef0c11 0x1a7c2958de10dbe)) (q (w 0x13ec28f864506b2 0x3164306451f8e52 0x2cfc18583b31fce 0x304436e8b850bf2) (w 0x1a3462184fb06c6 0x13b439486450d22 0x36da27dc68f0a56 0x22cc1e0881d04f2))) (q (q (w 0x273c4ba89c71dd2 0x384431a88471362 0x13b427d86e709de 0xd6435d869f0a56) (w 0xdbc28f87290c8a 0x232a1b7c7291886 0xdbe1b7869f09de 0x25fa27dc4db1161)) (q (w 0x1a6c34e898b0e56 0x1eac12f82128a3f 0x261a12fc1c900be 0x136c277851f09b6) (w 0xdbe1b784fb0a56 0x261c458852b0a3d 0x1e411544fb89de 0x3140ab451f919a)))) (q (q (q (w 0x6f450645f982da 0x2372304c5830b82 0xdba212cb3b084a 0x14947fd436f89e2) (w 0x1b762e68e9c8c8b 0x16e2204c4d30811 0xf2a36fc65907fa 0x27e2371c12d024a)) (q (w 0x3c0c17e4729869a 0x1aec39d48a38566 0x16e2459c6e70dca 0x357a45cc5830bda) (w 0x3be2481cb8b0096 0xd2c7d849938612 0x26fe35088a6936f 0x21ca4eec48917b9))) (q (q (w 0x17b42d148738e5a 0x2b441978bb093f3 0xf0c1df82490482 0x37aa197c3890956) (w 0x8c40ff880b04e6 0xf0c15c8d24941b 0x18543344a259b3e 0x289e5c883be8c2b)) (q (w 0x3832514c0c3025d 0x2a62522c30f0bf6 0xd1c1634a558046 0x296c038892a94af) (w 0xe7c18681f90452 0xc4c58c8f2894b7 0x2a6634f88fa9523 0x1f6a566c5ff1b89))))))))) (q (q (q (q (q (q (q (q (w 0x29b23edc6bb095e 0x2400988a70622 0x4c453811f001e 0x232a56bc00f0012) (w 0xd1c1d34b0389ee 0x2cfe3858fa09677 0x362a5afcb031051 0x1a6c4694b738c4e)) (q (w 0x1a7c42d87db1763 0x3c73647db919e 0x267a5eec1c1037a 0x14b40b74be389c2) (w 0x2d7c5f1882897e3 0x2d7e31985a49053 0x61c23884751cc9 0x302635288b09803))) (q (q (w 0x101a60cc40709b1 0xc546064c2f88ca 0x6ec5b84c0d913a 0x2ed439e41c18382) (w 0x6bc4144b718e0e 0x6fc69782dc976b 0x216a621c1bb001e 0x65c43f4c5589be)) (q (w 0x135c095883518b3 0x240df801305fa 0x26aa0dfc1bd001e 0x22940df8ca70616) (w 0x2e545d841bf976a 0x135e5da81bf0466 0x21fc56b81971069 0x2ed445281bf070e)))) (q (q (q (w 0x2445384d71196 0x234c6048013001e 0x8cc45381bf172a 0x2ed400780090026) (w 0x8ce1a68a80837f 0x227a26bc6ad037d 0x1a840df489f81a6 0x2426b8c54837f)) (q (w 0x6fc465800f0026 0x135e26f88ca837f 0x255a141c77b0505 0x2a9c2d2477b8392) (w 0x26ae34e88a8914b 0x22b2529ca531c2d 0x13bc45a4aa789e6 0x1a7c4ae4ad7837e))) (q (q (w 0x4c0048ad71763 0x4ac7114ad7801e 0x6fc26d88b4976b 0x4c0048ad710b6) (w 0xe1c17e400f801e 0x4ac5f241bf8256 0x30262708e3c95af 0x1f92630c5fb1255)) (q (w 0x136c7194c658d36 0x16e4138866298df 0x2c646f64c758b7a 0x1a6c4ae4ca98566) (w 0x316267cc4df196b 0x38cc27088350ac6 0x10f467c87e50aa2 0x31660078431086e))))) (q (q (q (q (w 0x65c43f812b137d 0x316426c84df12ba 0x302400783cf079a 0x3c218843d086e) (w 0x10f421b843118de 0x21c0b34c09801e 0x302434f8ca098b3 0x3c21e8431086e)) (q (w 0x7243ab8b6298df 0x294e2f28a528eaf 0x302465084f31761 0x10c421b843d1f0a) (w 0xacc34c4b63801e 0x32846308ebe99f3 0x10f421884371812 0x30246508de5001e))) (q (q (w 0x3c21e8431086e 0x18163028a9698c3 0x65c6498ba310fd 0x1adc0d68801035e) (w 0xf341e88d370d66 0x38cc27b883518c2 0x10f4218843709de 0x18240f24ba3801e)) (q (w 0x353c596823917de 0xc1476e8d2f1c6e 0xf345d181a30566 0x38cc27b883518c2) (w 0x10f4218843709de 0x30246508de5001e 0x3c21e8431086e 0x187c6c88a4a9747)))) (q (q (q (w 0x93c5cf4d1d8c3a 0x349e12c85a5173f 0x229a5edc24717b5 0x1ab440083411776) (w 0x1acc41a8c3f1502 0x36fc64984f70d6e 0x11440e487d71a3a 0x22a463a85ed0f52)) (q (w 0xf4433387e50d46 0x236c20683cd0796 0x31843d385e71746 0x13bc7198c091942) (w 0x3c21e8431086e 0xfc476548a996c6 0x2c1c334877707de 0x1d9c3cb87cd0cda))) (q (q (w 0x13dc41a895700be 0x1e84540834b0686 0x12146048ca10bce 0x10c421b84ef1c66) (w 0x1ba45b1800f087a 0x2e8c46d81c91152 0x19b630f8c610f4e 0x292c54b85ed1bc9)) (q (w 0xf4433386c90cda 0x10c46048ca10796 0x19b6007843d086e 0x1efc3bbc1af1069) (w 0x8e415f8ed909ee 0x34e42b48395167e 0x1c2c74486990bda 0x19b43eb84510d76)))))) (q (q (q (q (q (w 0x31842778e331152 0xf2c1e886671746 0x10dc6048ca1079e 0x1034007843d0862) (w 0x2f6c1e0466d96c6 0x19b4637895c9153 0x16e40fc860e8cdb 0x143400a4a4b8b82)) (q (w 0x2cfe2c183fd0d32 0x11fc2d185eb1c01 0xfa40ef843f05fe 0x160c55a82b317da) (w 0xb4416685a4956b 0x1a3c2588f56859b 0xb541688d050992 0x12cc5b24b6386b2))) (q (q (w 0x3f9c5b14ba39c7e 0x1af412086090cba 0x1cea630c8cb0d7e 0x1b9437086590a56) (w 0x17ac2cd859916c6 0x257410185c10b7a 0x77c2c18c6115ba 0x75419482d103b6)) (q (w 0x232c76a88a28dc3 0x25741018fd31147 0x1b0464a4b6383be 0x34762f389c698c3) (w 0x88a696c195127d 0x10aa697c30103ee 0x94c22681e10042 0x2efa69eca970b3e)))) (q (q (q (w 0xacc17f833b008e 0x284608e8a109a97 0x357e08a811d10b5 0x216a6c1c0f305b5) (w 0xa6c5c06b00c2 0x1941d4400381aa 0x3716354898a9b6f 0x37126e4c6a91369)) (q (w 0x33ac17a4dc589be 0x68c757894299d7 0x273c5698e0d835e 0x37144da4ad39096) (w 0x21c40d1899a9b8b 0x2b8a708c4ef01f2 0xacc5714e15860a 0x137c4c58e1505b6))) (q (q (w 0x266a571c84b1c22 0xff42c54e11832e 0x385e0b788709c2b 0x2b8a0f6c1ed1689) (w 0x273c48684f715a6 0x27441a38aaa95a7 0x14440d088710a6e 0x3e44359859e95c7)) (q (w 0x2bd41858c7b077a 0x65c50789291f76 0x91c129824f0d5a 0xac26381e703c2) (w 0x262c277899b0582 0x212a5a2c84b09be 0x13bc4cd8e19835e 0x266a736c9431ccb))))) (q (q (q (q (w 0x11ac05a4e73835e 0x6b44104e89817e 0x149429a800b1d12 0x1e5401082471096) (w 0xb0461281e303ce 0x3a3642584ef1336 0x363274ec1a31095 0x3a961858d8d8e5a)) (q (w 0x2a5c3b3869519d5 0x272c35985e71556 0xc2c1c38d8d1b42 0x2a5a675c9d111a6) (w 0x369c2f685831f16 0x2a5c0a28e709d5f 0x36841a086b31b62 0x31ec1858ceb1b1a))) (q (q (w 0x225441086ad1252 0x14dc29a8197035a 0x130c7468e9d10e2 0x266c0e188d30a22) (w 0x17c26f898b09de 0x23c442584f312f2 0x1acc5564ceb9cda 0x367c7dd8d8d170a)) (q (w 0x24a463d86110616 0x3abc3568197141e 0x13246b486970962 0x184626f898b1096) (w 0x266c3088b9f1c61 0x2e7e314859e8c23 0xa345c845ff8bfe 0x20845cb80bf1b1b)))) (q (q (q (w 0x84013861d187e 0x234c6e5859f1fe6 0x272c2f3899b0386 0x3a426e5c97911e2) (w 0x1ab40cb892918f6 0x372c35986b70bda 0x13246b486970bfe 0x212c308842f07c6)) (q (w 0x137c4c584f31336 0x78c127816e8c23 0x3a744388611184a 0x2d14277899b0582) (w 0x2082308cceb1cda 0x1e7c1a9876f00b2 0x283c4948b070616 0x315c4e586ad07e2))) (q (q (w 0xd6444b84ad136a 0x39b467586110e46 0x137c4bc898b00be 0x212c277899b09e6) (w 0xb044e781c311a6 0x9fc59d435391e2 0x273c27b8352895b 0x184627b89ce86a7)) (q (w 0x1df44948c231b89 0x3eec04d8db28d67 0x24a45868ac51722 0xa7c18f817111a6) (w 0x6b4438877d1042 0x250c397899b0346 0xd4c30886b31096 0x4a43f24353939e))))))) (q (q (q (q (q (q (w 0x39941a946b38246 0xd4e4e78ad30c22 0x225442584ef1c21 0xd4e1a98611139e) (w 0x184657082b90481 0x23c235bc69f1315 0x3fdc2f485831cb6 0x1f92397c9790b86)) (q (w 0x17a439788f103ae 0xce417e472f92f2 0xaec56e81f90482 0x2c9444bc125178e) (w 0x17a42c188f103a2 0x25e47fb8fe30e5e 0x1ac426e85c311a6 0x280c74a4a0f86a6))) (q (q (w 0x1dbc44a89430426 0x283c3f1818b0342 0x25e402f81c311a6 0x23c4438872f09ba) (w 0x3e407382d505ae 0xd4c26e81d503b6 0x283c37887e285af 0x212c16b890d0de3)) (q (w 0x28ca16bc0d30386 0x70c06982d70de2 0x234c3718c8a85af 0x1a042b787368dc7) (w 0x208424a86670d0a 0x13fc060842c8adf 0x14c02b847b0902 0x104c20888b70fca)))) (q (q (q (w 0x13641f683fd0806 0xbc1e989631386 0x136c4cd83e31ca6 0x13744bc84e11096) (w 0x21c2029c353095e 0xd7c1b2890d1d42 0xb14486442d8682 0x2bd2167c699059e)) (q (w 0x3882216c1c3085a 0x1b9435e8fe70ac2 0x283c3f1874f085a 0x136c4cd84e11096) (w 0x15ba216c4c30b3a 0x156c710447b88e6 0x12064cd847b116e 0x5ac6f18ebb019d))) (q (q (w 0x21c444a894311e2 0x68c0cb81af0cfe 0x12044e58733090a 0x16742cb86af11a6) (w 0x12064cd83d30b12 0x4dc70682cb1219 0x13fe1a089cb18a6 0x11ec45b8509059d)) (q (w 0x1d3c240834109fe 0x14c2168a0f0fc6 0x12bc35781c30b12 0x212c16b84dd12f2) (w 0x136c4cd835309c2 0x16741f1859707a6 0xaf454240538986 0x2f642dc82371f16))))) (q (q (q (q (w 0x52c34880d0859f 0x133c1fe88b70972 0xb2406b8871059e 0x23c40ea81d1121a) (w 0x3fdc7f1872f0bd2 0x1f843a78af100a6 0xf8c2618a0f0fc6 0x25e425781c30b2e)) (q (w 0x138442582d709ba 0x152c3ec405386a6 0x187431389d1141e 0x14c16b8ce30a22) (w 0x52c7438e528297 0x61a0a5c35300a6 0x136404e84650f8a 0x14943998ca31b42))) (q (q (w 0x21c444a85370a6a 0x68c0cb88210a7a 0x250c3de81ad0ae2 0x38ec24281af0fc2) (w 0x338c288814b1396 0x12bc35788d300a6 0x212c26e897905ae 0x136c4cd835309c2)) (q (w 0xe1c0ed80ce80a7 0x2740c381811406 0x14d42928ca30ac2 0x225441089430a6e) (w 0x65c0d681af10e2 0x212c25788d30346 0x164c26d899b09c2 0xb5c029859b19c6)))) (q (q (q (w 0x33e34e835280a7 0x134c1a986a11dad 0x34da0a5c0cf00a6 0xc9c6d042cf9ef2) (w 0x14dc359873303be 0x21c444a88211286 0x68c0cb81ad035e 0xb3c2cd85eb19c6)) (q (w 0x266c42586af11a6 0x4ac71042cf8b06 0x26d40a582cf085b 0x266c02984d3019e) (w 0xb5c270884b09b6 0x3a24005405386a6 0x2a067c5350a4a 0x266a0a5c5350a4a))) (q (q (w 0x25c42542cf89b6 0x322a16bc4cb09c2 0x79c04b884b151a 0xd4c02988f10996) (w 0xd0c0d681b483cf 0x2aac272825f0c3e 0x1f643b78ae312ae 0x14444e186b10fc6)) (q (w 0x274429b8794836b 0x13744bc8ce3036a 0x78c12184e11096 0xbc01582d7121a) (w 0x23c44d481c303ce 0xb3c1a9805314fe 0x1d3c6fa8e16836b 0x250c12786b10fc6)))))) (q (q (q (q (q (w 0x3bac670890d03d2 0x79e0178e5303f2 0x387417e83070741 0x8d420187e50576) (w 0x15ac0f484d90462 0x394c0f381f91dd6 0x115437186a11252 0x30ac1f5842f0866)) (q (w 0x137426d84c31096 0x131c01784af09c2 0xbe1a98053036a 0x13220f3c4dd1855) (w 0xd1c43889d10a6e 0xb241628df501a6 0x250c35887e30e9e 0xb5c6708e2085af))) (q (q (w 0x12bc0e18eeb121a 0x10b46458e5303f2 0x266c270884b1916 0x6d401781e709b6) (w 0x59a017c35300a6 0x55a029c0c30196 0x17a427241b58a0e 0xd4c01786b683cf)) (q (w 0x5a4198816e805f 0xcc622283da85af 0x3f9a1a9c58313f1 0x16d445c43a18ab6) (w 0x31c1e643db8b06 0x10e429d442d8056 0x112c74c4445885e 0x375223dc50108ce)))) (q (q (q (w 0x2012240c4330a5e 0x9d405541a5834a 0x13fe5c187028973 0x11422a5c6a511f5) (w 0x127c6a3456b89e6 0x28345ce8dea8adf 0x1407e458989a6 0x165e270882c8b27)) (q (w 0x3a622cec1af1059 0x2952248c4910936 0x75c2d085a308a6 0x1ace27789088b6b) (w 0x1acc371c19711f9 0x1cbe27b882c8de3 0x15c2378c9090de2 0x6b441647378f72))) (q (q (w 0x368440284f70f73 0x1acc47e86f110f2 0x1ace4848717113a 0x2424359822d1ed5) (w 0x1ace5e78216845b 0x10a2378cb910781 0x137c11647c58ac6 0x31047a8422d9212)) (q (w 0x13bc0d188fc916f 0x13dc416822d10aa 0x137c2a5422d9212 0x8b6484822d121a) (w 0x2e422a5c1471d31 0x1f7656c87dd051e 0x9f62f3827d0ce1 0x22e65d48d8d1775))))) (q (q (q (q (w 0x3a1a4b1c1591459 0x28367f389f98c52 0x23ca480c69d1201 0x3acc44b88f38d42) (w 0x241c72d872111b6 0x23542e1889d0b06 0x3fe447c85e30bd2 0x36c2390c4dd11fe)) (q (w 0x2bdc32c838f0e9a 0x14dc74c890b0e66 0x368428885250a6a 0x4ac09c8327113e) (w 0x121444e80ff09a2 0x1f644f487e30eb6 0x65c43c81af11ea 0x2bc402f81a310aa))) (q (q (w 0x1abc71d88d50fc2 0x241c39084dd11f2 0x138441684db11fa 0x12e623a84b88e43) (w 0x23f42cbc1a30b2d 0x2a6429b852b10aa 0x23e60958182912f 0x3a2247fc4dd1531)) (q (w 0x23d414f808100da 0x48c0d78721086e 0x111425784d90252 0x23f42538d23055e) (w 0x225c225847b113a 0x2a64416857911fe 0x21e4371882c88f7 0x23ea23dc57908f6)))) (q (q (q (w 0x11ee23d869f09c2 0x124623d851d0921 0x215228ec71b1ba5 0x20122cbc5250b2e) (w 0x23f424a84e10f72 0x3a6223dc47b0922 0x23f4225847b0b2e 0x1c2223dca990922)) (q (w 0x11ec48044919e1e 0x165e2bc88fc88f7 0x6bc23d872f1211 0x11ec11688f50b2e) (w 0x165e3158e8688f7 0x1362371c12311b5 0x2422178c69705e2 0x157c5c447218d36))) (q (q (w 0x17ac70a472f8ca6 0x225e03083a88f73 0x8b246dc70d1a89 0xe3c64048ff8d3e) (w 0x21e440285630252 0xbe2480c197035a 0x34a2485c2bb024a 0x3942644a0f8e4e)) (q (w 0xc8a516c3df0966 0x4a4371432381ee 0x53e0a787688dc7 0x3d2a2c9c00d0b25) (w 0x2742a547698a4a 0x2ea2a5c1870306 0x59c0b7817908f6 0x280c62e808706c2)))))))) (q (q (q (q (q (q (q (w 0x21e442a854b0702 0x6bc0cb81a311ea 0x137c3904a33913a 0x295604a80ba8e43) (w 0xa3462e8b911615 0xd8456b88f294ff 0x8b444e856302de 0x24041918721121a)) (q (w 0x65c43c8721121a 0x138441684db11fa 0x2043718a32845b 0x21e42b1822d0112) (w 0x23f44808323032e 0x2434270882d09b6 0x20140d188550e42 0x20b426d88fd035a))) (q (q (w 0x1b0469c422d89c2 0x23ce1f48ce28647 0x27ca480c71b19b5 0x9cc5494a33800e) (w 0x2a1635d87051c8a 0x2a12546c4db1fa9 0x28e47314a858e1a 0x2b1626787089473)) (q (w 0x176433487eb0f99 0x9cc33147eb8c3e 0x160c2f88f1495a7 0xe06c800295b3) (w 0x2b8e384869105e9 0x99e196824904cd 0xc042fd8e5d1621 0x36da57bc1d303f2)))) (q (q (q (w 0xe044dc4b0b8932 0x17a4358438198ba 0x19ac0f58f269373 0x67c4234b0d8422) (w 0x4e2592c81d10da 0x306c64b4425884a 0x20e406b885e9677 0x21125c1c8fb168b)) (q (w 0x211c41585e913ba 0x18b631688389713 0x2f3e27884ef09b6 0x11b6202846d1a41) (w 0x2161f2808508b5 0x40608081050e81 0x1d22611c3fb1585 0x1d2615982db05de))) (q (q (w 0x2e84615c27305f9 0x303c2024ba183fe 0x11bc5ce8125002a 0x342de85bb05fa) (w 0x1a6456883390d8a 0x4c2c182b30966 0x1d22362c2350472 0x2d9419986c501ce)) (q (w 0xacc2c184b30d32 0x95c07382de8d8b 0x7fc12081db0b42 0x1b1400982b30b06) (w 0x16843158ad28e93 0x1a6412082d50df6 0x3245d082fd05f2 0x1b1400982b30186))))) (q (q (q (q (w 0x1d242dd85bd08de 0x95c16f40c98b06 0x52607c1db0b42 0x1062557caaf0d7a) (w 0x101434c8aaf1a76 0x2b3c5d08125019a 0x11bc0648c0f0482 0x1b143a485bd0b76)) (q (w 0xacc2c1800d0026 0x3f9c5cf80108193 0xbf419c86990962 0xacc2db84050092) (w 0x160c5e38d850482 0x216a20cc64f001e 0x1b1610181df1762 0x1d262d18ae50795))) (q (q (w 0x1d2433a8b6f0d89 0x32420c85bd0406 0x2f342cf800f0b06 0x10642de82030e92) (w 0x106600780c90b06 0x80c1e681df0e91 0x3242c185bb0b72 0x19b43f346c5801e)) (q (w 0x1d24557c1df0fcf 0x303c26085a2973f 0x1bec52f869903b6 0x1245d082fd173a) (w 0x160c5cf82030b7a 0x1b1400780c90566 0xbc352885a8983 0x19346118f771cfa)))) (q (q (q (w 0x160c36284c10832 0x2dbc65a44198192 0x167c2dc8f8b0cea 0x2f341e68431087a) (w 0x3243a48b9f03be 0x375c4dc40c98b06 0x322260c05f0bd2 0x100c56140c9801e)) (q (w 0x160c20c80c90d8b 0x18cc52f86c68193 0x106621983390c6e 0x77c00583e716bd) (w 0x2b0e24e80bc8e93 0x2d7e41589dd0ff1 0x2e2641b8b890ff1 0x4ba5d0ce010b49))) (q (q (w 0xbd45cc82f9070e 0x3cf2607c2b305fe 0xacc72f83031e8e 0xb441b58ba09883) (w 0x315e7e9893e9743 0x325e2f68c81908e 0x20e44c384c112cd 0x4841e64ca391be)) (q (w 0x76c76a82fd0092 0x271a65ac2b303be 0x17ac2f68cdb8d3e 0xe1458c4ce18192) (w 0xbfc6078a3f05ea 0x33844c24c0f8566 0x211a670c0c90bd6 0x9fc5a94ceb9fa6)))))) (q (q (q (q (q (w 0x1ac43f1878b074e 0xdec52f839719d6 0x1a7c6404d218462 0x3c6208c0f0bda) (w 0x612640c0c90b62 0xf341f48ba102aa 0x10e42388c810242 0x35940248405085e)) (q (w 0x8e469082f505fa 0x17bc2e182b30b06 0x16c462085f10bda 0x338406485eb001e) (w 0x4846404ba18682 0x10142178ab5079a 0xbd417e82d30092 0x31042f685ef0566))) (q (q (w 0x3c5d08a9b0b62 0x299c1d34a9b8192 0x1e242094a678d62 0x23b44ba805f074e) (w 0x214a1d3ca67108e 0xe9c13f882b0342 0x76c12b85a507a6 0x2a6c1bd832d0482)) (q (w 0x160c1a08ba1163a 0x17c42f685ef0b86 0x3c2d88c4107da 0x23b21d3cce10192) (w 0x24c6dd44138d3e 0x303c65a8c968f13 0x32400785b11882 0x2e860d0886c9537)))) (q (q (q (w 0x211c54d82df01f2 0x17b415983a70d3e 0x32400785b11882 0xd40d080da874f) (w 0x19ac13181ef0002 0x1e4c30e875f0ea6 0x6c19885a50f1e 0x1e742728ce70386)) (q (w 0x1d6c3b78af10fa2 0x1ac43f187e10fbe 0x328c13f805f07a6 0x237c41c898712ce) (w 0x16a42c382e3074e 0x17bc2e182c10b06 0x31041f685f10bda 0x3384064800f0b62))) (q (q (w 0x43e9893e8003 0x16c462085ed181e 0x2a000c0c9001e 0x23cc21f850508ae) (w 0x14d465a81528037 0xf8c20c84c90b4a 0x2e8c17e8b3f0a1a 0x6c1e681251c7e)) (q (w 0xff42578a410d32 0x160c2d880010806 0x6064800f0566 0x14d4363856302a5) (w 0x12bc1f184c90a66 0x14dc459401b8a1a 0x54c1b686351862 0x157c2b086090d8e))))) (q (q (q (q (w 0x136c00d801508e6 0x38fc5d184d90a1a 0x3242f685eb024a 0xacc25786990002) (w 0x115c700401b8b06 0x77c21f82df0db6 0x1be456940db91e6 0x13642e082fd08e6)) (q (w 0x36a0f7c12d0406 0x39c00d40db81f6 0x1a640f780db1812 0x17ac1598583095e) (w 0xb7a00dc0010192 0x30aa06dc1db06d2 0xacc120860903fe 0x1fea0f7c001001e))) (q (q (w 0x20da198c1ab0342 0x1e6c3e8833116be 0x211a1b4ccdd168e 0xda61b483a79742) (w 0x206a20cc69f127d 0x20222d8c93d0356 0x16c41b4892f17aa 0x24fa2d8c7e115e2)) (q (w 0x16c435889c706d2 0x1cf42bf80bf179e 0xe6c32c85650e0e 0x16940a983d31fce) (w 0xd9c124825500f6 0xbfc18186c704ae 0x76c59680db05be 0x38fc5d1850d03de)))) (q (q (q (w 0x17ac2f785c30566 0x1c06485f10bda 0x160c56e80e7001a 0xda634f883882a7) (w 0x18222d8c8410c59 0xd3c58c86db97de 0xacc17f8285165a 0x902142c001001e)) (q (w 0x2cb41a7c3330db6 0x400782b3147e 0x1b6e2c18add01ce 0x212c13f837d14cd) (w 0x20ac4228831104a 0x19fc4b9437d908e 0x13f46fb84791c06 0x1cd428484c907a6))) (q (q (w 0x12cc1ba86c71a76 0x1f84578833301ce 0x5233fc7df0fa2 0x2c8237cc6bd1ec2) (w 0x315a33fcb170cfe 0xdf437c867f0d62 0x3c1208b810cba 0x417785c10c86)) (q (w 0x45409080e7050a 0x17b42f8801b02a6 0x3242e185ef0bd6 0xb442c18add0666) (w 0x95405a467f8db6 0x1c03d867f0492 0x1b6c17785c10972 0x16c400680010b06))))))) (q (q (q (q (q (w 0x45409080e7050a 0x17b42f8801b02a6 0x1e2212ac0c90bde 0x13f4294852d0af2) (w 0xb7c2cd81db0992 0x17ac15985b104aa 0x484259801b0bda 0x17c40a9811500f6)) (q (w 0x1c06485ef001a 0x2e2212ac0e7050a 0x2bc43e88dbb1082 0x1f843ef80930ede) (w 0x14a429685790fc6 0x325c26484fd0d62 0xd0416f859b03b6 0x17ac2e182b304aa))) (q (q (w 0x484259801b0bda 0x17c40a9811500f6 0x1c06485ef001a 0x2e02049c0e7050a) (w 0x6c3e941538d86 0x1b1c21c866284ab 0x15e43608b148af3 0x10fc1e582030b82)) (q (w 0xb7c1b38257059a 0x160c118823503b6 0x3242f5800f0566 0x220212bc0930002) (w 0x259a166c417032a 0x17c590441795d2 0x2bc423c82cd082e 0xdd43f0837d1bee)))) (q (q (q (w 0xb7c35881270682 0xf4c2cd84fd0796 0x10cc28484c9156a 0x170c0f786c71a76) (w 0x6c00785f10bde 0x160c15986990126 0x17b42f5873504aa 0x35ac2d842cd8192)) (q (w 0x10dc27e852d024e 0x11d42cd81df0992 0x31b416f82fd085e 0xccc19c82a90cc6) (w 0x17040a982cd0472 0x3c2f885ed0bde 0x6c00080c90bd6 0x160c15986990126))) (q (q (w 0xccc55782de859b 0xb342d782030c12 0x406485eb04ae 0x160c15986990126) (w 0x14cc26442cd8606 0x90432e8fe71942 0x1afc06d869f0c12 0x400782cd0d7a)) (q (w 0x160c15986990036 0x3d8432e8954859b 0x36c37086090482 0xacc2c186bd0d7e) (w 0x261c1818001001e 0xce606485ed0036 0x1824120865b1499 0x6c4c38001001e))))) (q (q (w 0x228a1bec0c90bda 0x77c64b895d0406 0x95c1be833305be 0x17b418182cd0672) (w 0xacc34c80930192 0xd3c16d42578b06 0x160c34c8257165a 0x95e000800f0566)) (w 0x16c2166c1771bed 0x13f41668d671c52 0x38040db8535089a 0x166c3750e6a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040457421360128181),(1,14499438108649850052614),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,812186592599971416576866459718),(13,1040457422433870005),(18,990895282651873413),(20,936857034120347781),(23,17047003262),(40,10330568516986596392967),(41,846763051743076492),(42,99136086609449551411879943),(44,89464680084040120937947153),(59,7181353014),(62,900812294652559497),(63,1080969475564830864),(66,8707854109071897665669),(72,108313439240333),(73,1040457420286369939),(75,8412530502476195242009),(82,62266801009150399167463567),(83,113260906021007),(100,1044962122512392373),(103,66799645494767073151221893),(109,9335083925129450070164),(110,9150292209824074612856),(117,55617266207344130883035289),(128,14647012049144898576388),(133,1148557008301383839),(152,963870386419851397),(165,121509860581509),(167,7932942222692631871635),(168,5071142200200959281524266887250066),(169,631425288654138442612059979938),(174,8892262976071775912072),(176,126457259556919),(187,67405731727066671241920652),(210,810727102126391325),(218,995397782834733202),(219,138554573168781),(220,1121500773102297223),(223,7932969247040450379935),(224,127558718431395),(229,1896106160080879717),(238,8707908163811694452869),(240,810742502202318980),(241,1026919682631073957),(242,1026915284316102788),(243,89464975092337560468619289),(244,1026919682631049348),(246,267426484357436292723076571172),(247,69823915529300741966889110),(249,1157564209166721181),(256,628946084066479763374172848263),(258,819750800968704134),(259,1035923583082487942),(267,9187550532977523703905),(270,140754468380829),(272,1035937876733272169),(275,76473081297118850762317849),(278,990910128474980404),(279,136900472651816),(281,4612194980714175078429),(283,1040433780048076967),(285,1035941177416278159),(286,8412562077158187901096),(287,1040435979809628329),(288,102266259734690),(290,1711436584655921197),(298,69823915556322339730694208),(299,69823915637392080960397460),(300,1067474069576982676),(303,732891939054826197901163962393),(307,105016045478050),(310,1148557009375518910),(318,111225344855139287552073769),(321,123615026459538941398024208),(322,8523427192483635175572),(328,8892168410377017901201),(339,107599010140683813456879657),(342,76775644847480476873769104),(343,1080987069898621072),(344,633902378470289132129839653026),(351,837769598330101906),(358,1557204060962949853186927443616361262952499591768454652052),(359,139652406165600),(363,623988277804270929959699251340),(372,9408979015306289889439),(373,9408961000904961892502),(376,8191322751510859112615),(397,75262642718388286111776792),(400,833250051756654632),(401,77380661375804228358594766),(407,633902377732338309336034369698),(408,85771571175449),(410,1153061709319733421),(411,1153061707239088283),(413,1148524020133961878),(414,8523395679382683246727),(418,1148554810352263394),(425,1121523316177797284),(428,1139537711398584407),(436,117657945710616),(439,139103321989303),(441,1135012671898681500),(444,123159664394295),(447,70124818809623892112752776),(448,477898356109135971996419629198),(449,1148524020670759074),(458,9408699764088759378066),(463,1040432130579177619),(464,8449613206687204286623),(467,1116978479696379969),(468,7674561686727914750087),(472,77680605177708426292412578),(475,819750800968704151),(476,69823804916390844010201257),(482,77380587498735597725876386),(483,66525352976425),(484,1067452079008948356),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(492,1787970838340345860),(493,9187550532977523728510),(496,1040457421494231173),(501,1026932878649892996),(508,111225344864161882050142249),(511,8191322758109539254407),(514,963883583378350214),(515,1035941177416278150),(516,1035937878813892742),(517,1035945575865442438),(521,136350716846120),(524,136352327458880),(525,8707894637619850805385),(529,8117454704923425013893),(530,693306874489584320478529634324),(531,1148557006153900185),(532,77077913330981368912666781),(534,7342610376390283010182),(536,923326993851793540),(538,71335183677961894102401192),(539,932334193106534532),(541,7932955736791659626649),(542,986377388634980484),(543,1062975421308903557),(544,65894242622850078675615876),(546,1135030266232430748),(552,1139536063473451095),(558,13577312604388730724423),(559,13577312604388730724400),(560,9445602263833815474335),(561,1139543210634780829),(566,77078245336349749439611014),(573,121510062096436),(575,614076294861681134167680811156),(576,68009641230048174714011781),(577,5030552625516973389041000359534712),(579,99135754568056224505733137),(581,1031425481885761669),(582,76775681952659249403863214),(584,631424986754742959875395149978),(587,9150670547930928717944),(597,77380661335251488196714671),(598,96718677764131257546350633),(602,1139531116677685405),(604,131402243891334),(608,4464440867097980248089),(619,14429741176),(626,89464347903039054343864345),(629,999903582089371783),(637,1139534415145738326),(639,5192928283521582204839592923037840),(641,4848070369274782622717381442863238),(645,1004404982089474194),(647,9408852908469007302810),(653,262472305979671133941301526556),(654,9408965510005369061569),(655,4706014259679983407852216439144582),(659,9445872513898667016349),(668,633901773564526867605301248157),(671,8892262985418564313228),(675,122407650373614628820762655),(676,100617462030469),(677,4503200068977317244988532347510836),(691,628941247698974383220349649038),(693,1139547610224590935),(695,8892253977669553758348),(700,76776087835077566113726638),(706,15436906723),(708,5152326320672602172008432993231014),(709,8892375605650516467910),(711,3837377668280903565332),(712,107599010140684363212816420),(713,810733705035423879),(715,1085494519158833325),(718,810731502320492596),(729,619042261483807790925434208406),(730,623994323909329235072704127109),(739,1035953269896061033),(741,1080990367828877417),(745,1080956277666685031),(764,544759510679549846363074371724),(767,9187564042126802657476),(770,623997044287571273169042440361),(771,1153058409979240617),(772,71939609694265668510605484),(776,58337460022479383659036822),(777,1657456611449176144),(778,500914421643819640010504582637496452988972),(779,71939609680768615469858967),(780,100615985537171),(781,12987016787982040137801),(786,9335174030110903541857),(790,136353804386328),(797,1135039063399366828),(798,111225787599531549271654441),(799,1135039063399170220),(800,9408965508355497320607),(802,140202430685341),(804,111225344837137533896097839),(805,13503584176538181550126),(816,1080995317645164718),(817,1144046262788145326),(818,1144045712428351662),(822,80273342496881),(825,4888635188482085900506085136416934),(827,9408924973208125710498),(830,633902378470253115977607078050),(836,7932964725840985636894),(857,633902378322665666335762530401),(859,139652339056761),(866,8560329705974398378119),(867,1144052860663316666),(874,309519165960709828213360525348),(875,14020088508101866258492),(876,1153060608667033757),(878,99136086636478846428848196),(879,9408884439714182652111),(881,7932910687049342812212),(885,9150553421901131186296),(888,77378373754329416970027165),(903,13577884560991651110985),(906,1148554809748234424),(911,71939646596776408078729384),(912,118209580621876),(916,1387177408263856153),(917,9408979015305954599074),(919,1148557009375387855),(923,4612122919274464018492),(927,58337533764408135539343493),(928,1787965337157812228),(929,277330607695589446404731625488),(930,1823994134176776196),(931,77078355922212204396666904),(932,76473007717344430653874309),(933,229252201357332),(934,1148548761762881695),(935,3547445),(936,864791190523265049),(939,37783101282031963524636692),(940,3514649),(941,3547417),(942,3318049),(945,402913099930024543022337191212044221743110),(946,69521425837986203972133014),(948,986375740105851020),(949,9445818464106941358256),(950,113260906135695),(951,3547433),(952,1148554810352263352),(953,1783483730447679532),(954,1819512527466643500),(955,5608467797629438009409),(956,1157493282008916032),(957,15385071003414905135145),(958,139654687866935),(959,3121461),(962,89464347903039054343880729),(963,1080995317645107374),(965,3547457),(966,9445602261634725044374),(968,77380144655275690485366943),(970,1144000075715584025),(972,13614165544744260255752),(973,3481929),(974,89464679944432381115809817),(976,80273342496875),(977,6494042135699504857224),(978,14610298737421724516418),(979,756685010740740136),(980,1026900988382969956),(981,89464237222577360865640456),(984,1153051809688305837),(985,963859941059395735),(986,900800198816596040),(988,1085494519158989007),(989,257520848090887012944982867976),(990,3514721),(991,864771401797632064),(992,3416421),(993,636378257774015576790543966358),(994,77077913299456171521073309),(1000,3481969),(1001,117660630065216),(1003,1134987379439861884),(1005,6014296167251048366201),(1006,77380144655275689210273949),(1010,1143994578694602878),(1011,131951194325124),(1013,37783101322569309785497660),(1014,154484940767252),(1017,9150553435095270719608),(1019,3383639),(1023,631418941572030871145016451222),(1024,657604719426961424),(1029,8523251547150365327510),(1033,633894216007104664372227833872),(1035,86871082803225),(1036,89464347812963213304201221),(1043,77078282130749907755303060),(1044,1335320),(1049,9408789837729701814422),(1050,684627416702812184),(1056,105563720646681),(1057,440756830163169145189180882972),(1063,1080973873006977129),(1064,69822587354720235020370070),(1069,963850593599782998),(1075,7342659925882862485639),(1076,1711436585125765173),(1081,9187564022332707479714),(1087,711649014467035166),(1093,9445872508950931841197),(1094,9408924968811890991249),(1099,7674561691126296838279),(1101,9408924951217289207970),(1103,812155164623856634980152320021),(1106,114856402490096809503858748),(1107,819735405523927094),(1108,633894519456098771227909783725),(1109,99136086532888357612363801),(1111,923346238124040346),(1115,77380661164109754017267869),(1116,77378373727311666691154065),(1117,76473782543651417588211860),(1118,9187518997881305768086),(1119,633901773527669423098173825172),(1120,77380661420837475651690679),(1121,100617461989529),(1122,9408924968812025708689),(1123,1008886589873487968),(1124,1153058409375260841),(1126,8560118009301034123397),(1128,633902377990552206066352316566),(1133,140204713058509),(1139,123709420404822),(1140,517249969098023311461261407400700556984364),(1145,1031445275376517253),(1147,9408978994412817670306),(1148,8191322747112812437658),(1151,106114952388660),(1152,9408924972110560370878),(1153,1148550411634647175),(1154,855784546662424726),(1157,968375087236694163),(1160,136902083346496),(1161,1387164214124421140),(1168,4888632711997101698080451721502882),(1173,574474000446768720772995268740),(1174,1387212595857367081),(1181,77077913403056559163367583),(1187,1134992872366907445),(1189,126458199482454),(1191,68915560935102388437680265),(1192,864776900563443736),(1193,1878056573977665577),(1194,1117012568181407864),(1195,1878060425221546020),(1196,7268841412844082880644),(1198,1116972980930379896),(1199,1148557009375428796),(1200,9150409303414520447096),(1201,86321931657268),(1202,238048294379556),(1205,1080989268317118505),(1208,9408924972110761615519),(1217,6004321182859828938078344638955526),(1225,72846082535909921343643801),(1230,136902084051008),(1231,14362632313),(1232,77078356052819889910890526),(1233,1080989268317249641),(1235,1148557009375469775),(1237,1035908187637710969),(1238,89464680084053315413131272),(1241,138553901154425),(1243,1387177408263987241),(1244,206716306792489),(1246,136351656640599),(1247,819735405523927161),(1248,67704494910301063121977368),(1250,554652452634508220337224466528),(1257,1080969471202172953),(1258,828761848849604741),(1259,855785096552554646),(1260,6936804533563372576901),(1261,779213455781740692),(1262,4103783616181501405210665080128691321323200529),(1263,3023205),(1264,12618009843414641926166),(1265,869298094323679385),(1266,2810185),(1267,1481735960290443286),(1268,3416445),(1269,4612172460519766851664),(1270,131401304367238),(1271,1071984270166614182),(1272,1153061708313116883),(1273,66498963570875804693971084),(1274,9408965504507206820030),(1275,6936791010669057171596),(1276,1085494519158907076),(1277,981885336094474395),(1278,77378373754333815486300305),(1279,9408708759741464232078),(1280,101167352012950),(1281,869299742987010207),(1282,105561169920064),(1283,10268639304),(1284,8053653528),(1285,1148557007965921468),(1286,8892371100950639263949),(1287,9335137989766461898914),(1288,824258248953766023),(1289,111225640025578959729721392),(1290,77077913376038257987870882),(1291,9445881521099398504638),(1292,9408668240539762811030),(1293,9408668240540568117398),(1294,833201119059836952),(1295,8560329705973257527465),(1296,136354877866071),(1297,8560329705974398525606),(1298,42540184495342543738156840485865717922),(1299,77378373754333815016538269),(1300,7895918115861831000198),(1301,990895282786115731),(1302,1031445274437066899),(1303,869296994543542434),(1304,9445872508951536042172),(1305,66498963570875804693921925),(1306,9408708772936409096342),(1307,77078356138427326098120900),(1308,631424986791600399434116333730),(1309,16644882519),(1310,846777897163399315),(1311,103366442524819),(1312,896315842521899142),(1313,631407152995754114171500994708),(1314,9187518980837935972488),(1315,9408924951217289167007),(1316,855785096552300691),(1317,5030631864864080937448332884230327),(1318,139654620708951),(1319,85771571437633),(1320,105015844151461),(1321,4464621028124498665492),(1322,7674638255618497020039),(1323,1387177409069359124),(1324,8781695141206178586793),(1325,70126220757662197494333593),(1326,7010591510958125162646),(1327,1148522920622260386),(1328,120959433859220),(1329,1148557009912398008),(1330,70124818818631641123307656),(1332,950360688727212182),(1333,8560158544446727987336),(1334,101166009729078),(1335,7674638263315883761806),(1336,139651399090231),(1337,563000534983155732),(1338,563003283292266521),(1339,5172633490890096238072543470485671),(1340,1711436584387518493),(1341,89464237222577360865640473),(1342,136902083264576),(1343,544751954487240799467821211788),(1344,4612194980714644938793),(1345,1044961022799585444),(1346,9408979020803647176866),(1347,139648177987608),(1348,9408668240539762811033),(1349,86871619936321),(1350,968372880293658649),(1351,3449161),(1352,7121258459653295325332),(1353,1153061709319880926),(1354,126458199769116),(1355,76171182117838041390874820),(1356,117659824758836),(1358,3449129),(1359,3023145),(1360,115461875015701),(1361,262474118076966323544475885574),(1362,136899399245848),(1363,16711442504),(1364,1148548761762906291),(1365,229256563753020),(1366,76171182117838041390874757),(1368,9408708772937214402710),(1369,11990861078954968186946),(1370,41875712476804072290849526162107039877),(1371,7674768858908179153032),(1372,1139514621251829917),(1373,6789226077373397647508),(1374,77380661164111953577394321),(1375,1126024165750956215),(1376,89464348029142593159110694),(1377,8301958167859664371848),(1378,9408965508355027689662),(1379,7121271975400583848105),(1380,77380144655275690619584669),(1381,1121513968785481862),(1382,616566985794377865346520776836),(1383,9408884439714383716527),(1384,1148555905367113890),(1385,1144046262788145343),(1386,963875879883816985),(1387,549710363957796167558068674705),(1388,1139537714687090857),(1389,71637267518371770322288772),(1390,137454121574547),(1391,136901412061238),(1392,7121271975400583823510),(1393,77077802650515278864507046),(1394,1044961022799282309),(1395,139654083772503),(1396,139651399213128),(1397,136901412257846),(1398,824258248752439446),(1399,64683287296536943733940249),(1400,3514697),(1401,9408839379524156366998),(1402,1144019866924883993),(1403,9187518980838741319813),(1404,1148541615004549255),(1405,846777897297813668),(1406,402911604467305548626650698080924291088388),(1407,15975348768584749072392),(1408,8892267487367984693388),(1409,10939998328),(1410,6789226065278367072392),(1411,99136086609449551411879944),(1412,99136086609449551411879961),(1413,7564070381166923972743),(1414,500944830249556484759200505876703185543176),(1415,8449437548707872874653),(1416,1121496924677243028),(1417,99136086640987943144570948),(1420,869298644079460514),(1421,109963377631304),(1422,851279847053607069),(1423,9150485859658302169097),(1425,9408830389920510238877),(1426,1116978479696576632),(1427,59847953106111429574983815),(1428,1121499673590669445),(1429,7379454324941129851014),(1430,828761849185280148),(1431,117660630114368),(1432,67404108413587084887031944),(1433,900799097895395409),(1434,8117414155484079988869),(1435,4868332964281059952613237246247048),(1436,1121499673590669476),(1437,139654621479033),(1438,1121500773102297238),(1440,105563586043929),(1441,8191210140077953040531),(1442,7895909108658213396501),(1443,3481897),(1444,574472489769213077312093102117),(1445,9224227824150620070042),(1446,1153061709319880894),(1447,9187442420738211446838),(1448,819741999438700567),(1449,139649251729448),(1450,136903023714438),(1451,103669558433004410817028104),(1452,7674534665130284777605),(1453,828746454008922135),(1454,594278926303840326245927731336),(1456,8117553784115361456276),(1457,337598494089074185202348444963250444443673),(1458,124258908332187),(1459,1711436585461260333),(1460,7084252354570109820981),(1461,136353804181624),(1462,9445881522748665594029),(1463,1153058409375260853),(1464,631424382291869182459486142654),(1465,1139543212379906212),(1466,1148531716178305178),(1467,1144019871287582878),(1468,1044962122512515238),(1469,1121523316177813670),(1470,963857191877664901),(1471,8117414164280441471121),(1472,631419243840446821342454792354),(1473,7896017197252722999317),(1474,9445602261634725068975),(1475,9298023809294114586780),(1477,1148550411634647238),(1478,900799093062967305),(1479,8523224525002106986646),(1480,869298643609600157),(1481,9445881521098324426911),(1482,1148522920622260288),(1483,990895282651799685),(1484,896317493198864519),(1485,614075085788296581294037450872),(1486,1144046262788087982),(1487,594281345004146879235148103814),(1488,1116978477548445721),(1490,34156213174254881670037540),(1491,139654621479032),(1492,77378373727311667630719133),(1493,828761849185206425),(1494,569509848836932697064733999257),(1495,1711436585461653564),(1496,1116972980930379863),(1497,77378373745326614956466321),(1498,9408807852129016660127),(1499,77380144655277889710121122),(1500,8523251547150365376687),(1501,77378373745326616365777041),(1502,75564874335441879278280861),(1503,9408708773487305965734),(1504,846777897163235461),(1505,626464157218722869561510830228),(1506,139648580919326),(1507,8892375605650314944687),(1508,77078245372382394145038486),(1509,1044962122310688903),(1510,108312969494662),(1511,1843224),(1512,77380661366797577248817318),(1513,1022420481855627428),(1515,9445881521095975510191),(1516,1085494519158849702),(1517,1031448572636569773),(1518,1044962121505898659),(1519,8818399452329718177942),(1520,8523224525002509566087),(1521,10939998329),(1522,549700692145365843257385468049),(1523,77077913330981370322133154),(1524,76773873924016205959708820),(1525,9298023808193663434908),(1526,8449437547608159715461),(1527,1076461478293684399),(1528,1013413280788676748),(1529,828762948898250902),(1530,1148555356684542047),(1531,77075810226509984157679766),(1532,8117414159882394960005),(1533,8855301943827497287845),(1534,1148518522441425049),(1535,77077544328550300773507217),(1536,77077212323189069018554518),(1537,99136086609449551411879953),(1538,792725353370058887),(1539,9408884439712303341743),(1540,118207298977924),(1541,14362787961),(1542,106113812078644),(1544,1139516821281816738),(1545,1135011022027219100),(1546,16644489303),(1547,1153061708312854707),(1548,569519521387309359252768997510),(1549,17047683159),(1550,98967322140813),(1551,1080973869852729385),(1552,9408965504507206557855),(1553,8560329705973458854023),(1554,125355601207437),(1555,77075810226508334890238102),(1556,77380661380311127124476073),(1558,136353804124215),(1559,1035942826683719814),(1561,1878069771674361916),(1562,77075773310498890396647488),(1563,16644751542),(1564,9408924972111030050985),(1565,10957874945921974403120),(1566,963883583378350217),(1567,279807093712985176152765308945),(1569,101167217795100),(1570,139653010104416),(1571,136354475016279),(1572,8228216230858358964254),(1573,455617249381100916695742120071),(1574,846777897163571333),(1575,564567155771016743521914953876),(1576,139654620708919),(1577,99136086640987943144554504),(1578,1121476580557750358),(1580,6936754980772325261457),(1581,136354475982944),(1582,869296994543485073),(1583,1139540462862303411),(1584,140202900938930),(1585,77075699505508196780597405),(1586,1143994578694602873),(1587,123159664599136),(1588,968373436358566035),(1589,9150454357554480742416),(1590,1144046262788169902),(1591,80273342496889),(1592,968380035039142047),(1593,1148557008100139191),(1594,76775645027646455489872070),(1595,1148548762098712766),(1596,1117018059497611305),(1597,869299739899117598),(1598,869298094457921700),(1599,7674777876553733906572),(1601,5030587284512900145911517152313464),(1602,8191322758108935544991),(1603,1026918033095172228),(1604,136354877923448),(1605,17047142521),(1606,139652406165576),(1607,139648446701596),(1608,1148557007630377119),(1609,981897982156210240),(1610,137454121869490),(1611,70428452419744081628037240),(1612,86871888756833),(1613,126456723087424),(1614,136353871233096),(1615,9150589481488032718968),(1616,981902380337037398),(1618,999917328065290399),(1619,104465954168995),(1620,75262753538481367301767316),(1621,7121289989799294664863),(1622,65893984345899656180539525),(1623,6494033123002691993736),(1624,6383334645262242160775),(1625,869299193969549462),(1627,8228216236355917185054),(1628,1387177408666705956),(1629,1080973868241920017),(1630,136351656697976),(1631,5111781310923520682971924176232624),(1632,54503459566394956265015547319466401817),(1633,138550679928953),(1634,9408924967160811716770),(1635,9298163434072474353694),(1636,68916889231292180689494173),(1637,77380661380308928101482672),(1638,9408852908468268966047),(1639,1139516820879220900),(1640,77380661164111953510400169),(1641,122060220711062),(1642,9445818456959444689053),(1643,8523251546600273862791),(1644,1157494381789184064),(1645,136355548889175),(1647,1035923583082487951),(1649,120960709066900),(1650,99135754568059523376398344),(1651,99135754491495030974652441),(1652,1603340298196131876),(1653,1116979579208007745),(1654,557121078272726585324201902213),(1655,8523251546600273993878),(1656,1148555359034024095),(1657,5172638446277990141194655717916862),(1658,76473265944715673285705885),(1659,8301967182757513912470),(1660,1126024165750923445),(1661,136354877866039),(1662,75264044833085625088704680),(1663,990910128676315293),(1664,8781690634858913194150),(1665,106115154485405),(1666,1139547059999326328),(1667,9445818439365111021713),(1668,77380661420846272550281435),(1669,927837191354343567),(1670,846777347407683732),(1671,75264524642103917297320087),(1672,12101960436988187844616),(1673,1013429776952729733),(1674,68916889267324277317238932),(1675,9408961006405741690977),(1676,8228216240753963761694),(1677,9408807852679108116639),(1678,9150665990448251215913),(1679,111225787599528250737033264),(1682,1085473625552068770),(1683,69219342092158518741409940),(1685,1130504673687797908),(1686,1116998268757467161),(1687,55315034761450421757214855),(1688,7121271974300132548756),(1689,564557484106178380711255556244),(1690,8892267488467496321164),(1691,70126220951332925597876358),(1694,343044507402265591544174252189366915236005),(1695,8117490733720443977873),(1696,9445881521099398168751),(1697,117659958829142),(1699,8892267488468435869836),(1700,126458199195703),(1701,1148524020133961863),(1702,8523224525002509770911),(1703,6789217068525882196125),(1704,936845489248256133),(1705,6493970066010503446663),(1706,126458199531606),(1707,564567156213756615689453674644),(1708,1153058409375342773),(1709,139652338868310),(1710,7895918079571503816727),(1711,7896030706402270937174),(1712,9408961004756541432034),(1713,1711436585125814325),(1714,122608969900183),(1715,981886983952621719),(1716,124809335308436),(1717,62871669684270893469147278),(1718,1035950524204638342),(1719,8191250689517163823239),(1720,9335137974922451017890),(1721,9408924972108614082722),(1722,131404995559591),(1723,9408979015304142626978),(1724,7010550965365929853073),(1725,8191286718314182787217),(1726,8053768216),(1727,136903559659544),(1728,68915560935102388437680260),(1729,846777897163571353),(1730,8892375604550803300525),(1731,77078356138428975969394850),(1732,1153058409979633848),(1733,7895895594564756512854),(1735,6789108968389319204997),(1736,1121526065091354820),(1737,6457112614357020278920),(1738,9187519006128649724039),(1739,1540353673946251286),(1740,16710811672),(1741,12618036868861838041110),(1742,136905304703000),(1743,69520245219352135872135336),(1744,77378373727300121617735825),(1745,140204712665245),(1746,470472832268456841484048564264),(1747,1121527164602982497),(1748,1153058409308528824),(1749,633902378470036933849577357485),(1750,77378373745327715944513681),(1751,633902377326298265033976938658),(1752,58337681405932864185581713),(1754,1878091761571397733),(1756,8449437547608159789189),(1757,594274090083926928477748560008),(1758,1126026915805282482),(1759,4612194980714980483113),(1760,126454038454296),(1761,66498668580611457920770182),(1763,9445881516150320775343),(1764,139653412798551),(1766,1085494518957596873),(1767,9408884439714182586569),(1768,9445881514501254660255),(1772,9445881514501254799550),(1773,9445881516150522241214),(1774,8301967182756440096913),(1775,9408879933364501004454),(1776,1153060609606557853),(1778,1035908187637710935),(1779,1139548160517439645),(1780,9187347846801680384133),(1781,71939646596753318401589398),(1782,9187347846801680384148),(1783,77380144857964063606808745),(1784,71637304344289428509073540),(1785,77380587593311188155621533),(1786,1387144422915022873),(1787,1153045214564843677),(1788,9445881521098123124919),(1789,1071983720276615337),(1790,1040457421158686884),(1791,1157564208629350464),(1793,111225344864159681416273961),(1794,7674768869354344947848),(1795,8892253978219175354504),(1796,77380661380308926490812592),(1797,8412679160296561352741),(1799,6752310067929776644246),(1801,1148557009375502556),(1804,1143997876692328513),(1805,140204713017569),(1806,8523224525002509721750),(1807,99135754523020228232028167),(1808,1144001175227211801),(1809,9408663734191356371094),(1810,8892402627796626940069),(1811,631422264494694302494345109649),(1812,8301958157414907936913),(1813,1144046262788145329),(1814,981897982156013608),(1815,111225344864159682557190192),(1817,1008926177124515936),(1818,1040457421293019305),(1819,1121496924677243037),(1820,6641530511650326749316),(1821,206716307120201),(1822,981897982155882520),(1824,631419243951253386574278500514),(1825,77380661434355418943291554),(1827,100065759666200),(1828,6789217068525815013509),(1829,8449626711987856973988),(1830,131957436235919),(1831,9445863475360982032559),(1832,9408852910117267636248),(1833,17047535737),(1834,824258249356419222),(1835,7933050317332106633369),(1836,846777347407683748),(1839,1031424932129742981),(1840,8892344050210917433480),(1841,77078245444448234050519202),(1843,1337628469937086500),(1844,1148554809747972277),(1845,990907379897245829),(1847,13577880060690827116624),(1848,1022421581635739802),(1849,1144037459110666265),(1850,1031445275041407124),(1851,1130507972356915350),(1852,855786745887121574),(1853,131957302001805),(1854,127008962584740),(1855,138003474841748),(1856,9150598493085333971064),(1857,89464348029142593159110664),(1858,1148557009173881015),(1859,1085497268072390852),(1860,932341889620869256),(1861,7932928714643804045465),(1863,477899565477699965141404532760),(1865,8892344059559316725922),(1867,9408965514403885097150),(1868,981897982156111924),(1869,828748653367836808),(1871,54709649410832983379918876),(1873,111225344855152482161532969),(1874,1121528813735911607),(1875,981897982156128310),(1876,1135026966690889852),(1877,1035947774888738918),(1878,9408708777335999340706),(1880,77077322904561673680732317),(1882,1085493419445690537),(1883,1085493417432424617),(1884,6494042131301458346120),(1885,9445602261084029599901),(1886,1126024165750972603),(1888,1148522919883980959),(1889,59243416400319521383055493),(1890,101167217795220),(1891,5132068672287477190466748827205777),(1892,539804123523457941504101761078),(1894,1035913686403563617),(1895,684626312559845400),(1896,8191340761509711290518),(1897,626464157218677831915835392145),(1898,860288145685758111),(1901,77380661380311125580972207),(1903,4787215711312213245700122248380584),(1904,9445881507352080179359),(1905,6678405983748827086872),(1906,69823804974946434722029711),(1907,126456722808896),(1908,869299743725289634),(1909,1040432131384615062),(1910,1116971880478679065),(1911,9445818456959444811983),(1912,8523251547150365376681),(1913,8855301950424768430248),(1914,8264965591174996852832),(1915,76775645023141754001875113),(1916,72846082535910472508784797),(1917,549700692219197857197899096214),(1918,9445881522746383933623),(1919,1153058409174016169),(1920,631425893485965129096285642909),(1921,9150409306713055330424),(1922,8781695141206178586759),(1923,76775645027646455489609894),(1924,633902378470293655521213210786),(1925,76773578771606326192816276),(1926,7121294493398921978018),(1928,4706048928651060985213798170566822),(1929,1153058409308233897),(1931,9150301217023463555192),(1933,9150598491985956544632),(1934,9150598490336890331256),(1935,85772108308545),(1936,9408956492908697215096),(1937,77380587539282836839481501),(1938,623994323909329235073576566948),(1940,6936804533563708219540),(1941,9482747976646218530880),(1942,62568921720526025079791752),(1943,1013431426018943123),(1944,77078171670992086292332664),(1945,1148555357825917087),(1946,1085493418036633764),(1947,631424986754742959875395149974),(1948,74959267587872811111186552),(1949,616563963369094323335022846103),(1950,60150848751903525773131908),(1952,69823915520293541906776200),(1953,1116971880478400537),(1954,1153058409173934249),(1956,15436529751),(1959,75264524430416589580189750),(1961,1044936280432255139),(1962,1139511872942481555),(1964,7637857366808550580360),(1965,1148554809681158351),(1966,619038332069011620116506788020),(1968,1139536614974398628),(1969,77380439942792452984569952),(1970,864777996383813657),(1971,1148557007965921437),(1972,1153061709319626942),(1974,1080995317645164711),(1975,8523301086194899755143),(1976,77078356138431724748464290),(1977,851279296895164548),(1978,9150666049822886010953),(1982,65894242622850079749456004),(1983,8855473075661977755750),(1984,58337460022481582682325154),(1985,626473226597592430477972045996),(1988,139650191253558),(1990,9445746397716005118097),(1991,1085495618804056136),(1992,1022421581367271574),(1993,5030582337589516297595148469174392),(1994,77078356138405333248000157),(1995,1008892084880941081),(1996,1116998268758007833),(1997,67102135271651103913197710),(1998,5030582332148280126112698943594616),(1999,75566055071188231870718099),(2001,169337474686996),(2002,8523413689382341042342),(2003,1121496367135899673),(2004,8523220018653901873302),(2006,4706091014078297540169694620868744),(2007,71334740861516989099909265),(2009,74959046177398833338679416),(2010,1139547610493231285),(2011,9408961001455388909737),(2012,76471347307691621823561876),(2014,65894058146376852752597022),(2015,124809201172684),(2016,1153060608063275196),(2017,631419546256306113692793381026),(2018,139651466641528),(2019,139653077254264),(2020,9408978994411071586332),(2021,136902620217416),(2022,136352931709024),(2023,139653009899607),(2024,136901278040116),(2025,1116979577060073497),(2027,1008893184392568857),(2028,1116979577060335641),(2029,77078356093389128183595165),(2030,77075920906969478210011286),(2031,1008928926440464542),(2032,136904230830152),(2033,9372026963314640625769),(2034,62871780477327526306504849),(2035,125908712800453),(2036,633901773564576422044139577501),(2037,7342659926432953974919),(2038,819742000110026777),(2039,8855337975369738035254),(2040,1044961022799651021),(2041,594281345004146902877802709192),(2047,71939646596776410226475208),(2048,126458870366295),(2049,139650862473280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb343a48f611ef9 0x3f9c00782d10b4a 0x14cc37242cd8962 0x49c34d8c968673) (w 0xb7c0ef802f079e 0x2fbc32e8303059a 0x18240f782410cb6 0x17b42f782b30b06)) (q (w 0x406485eb001e 0xb3612b80930036 0x237a1a7c69f1105 0x1a7c4b343758d3e) (w 0x6c0ca836886fb 0x325c00d834f0fa6 0xd545d043cb8192 0x17b41598b6305be))) (q (q (w 0x17b4423893f0192 0x105e16680930192 0x1a7c46f89ad1309 0x142436789408a13) (w 0x10bc3a482fd03d6 0xb7c1a0861d0962 0x77c22c8031009e 0x1f8c3b7801b0be2)) (q (w 0x10fc35887d913d2 0x24c1598cd7079e 0x160c2f5800f04ae 0x142606485c307c6) (w 0x392a12ac28504a9 0x4741e5459b83b6 0x198c52f82fd19ae 0x3c15982030b82)))) (q (q (q (w 0x10bc00080c90bd6 0xf8c2cd82cd0472 0x21122d7c2850b06 0x217a1fcc82b07f2) (w 0x1f441fc869f0342 0x170412a87df0c86 0xd5428482ef0d62 0xb7c30e84171daa)) (q (w 0x77c21f8bed0796 0xb342d783cf1cbe 0x170c159828504ae 0x3242f5800f0be2) (w 0x166c049801b0002 0x54212ac58307c6 0x297c17a8cd705a6 0xacc11c86630d86))) (q (q (w 0x212a0a8c203001e 0x2e9c42082578d36 0x169422684590172 0x1045f782ff05aa) (w 0x90471581270076 0x17040a88b8103de 0x3cc07c84310406 0x17b4159825501f6)) (q (w 0x406485eb001e 0x10cc21780930036 0x2e62c183e30b36 0x3ba458c81db18f9) (w 0x446308ad282a3 0x196459d8ba683df 0x2e42f582b303de 0x42c182030b82))))) (q (q (q (q (w 0x7be06485ed0036 0x213212acb3b1fa5 0x6c12a42d3832a 0x7bc66b80c90bda) (w 0x1a6c4a142558566 0x3242f68255127e 0xacc0f782f505fe 0x318400841ef8406)) (q (w 0x2cec42342558cb2 0x6c06485ed03de 0x410185c104aa 0x62c182b30172) (w 0xc0c00dc11d17c1 0xb32000c2b30002 0xa1416f863506ae 0x397c0ef843f156a))) (q (q (w 0x2e400087e701f6 0x17b42f582b30b06 0x2f82000c0930192 0x309c5f44093825a) (w 0x1f9a05cc2b3165a 0xce2064c0e301ea 0x297c56c8f611ee6 0x80c000858305fa)) (q (w 0x3d820f7c6330d76 0x1aec19c42558b06 0x3dcc1278e40850b 0x42c18255050a) (w 0x440f782b90c66 0x17bc70d84fc83df 0x47409685bd16f6 0x160c31981ef0092)))) (q (q (q (w 0x21020f7c0110406 0x38e4264868f1bf2 0x15d46b38bcf02da 0x116c11a849d0afe) (w 0x16947b98c1d03c2 0x49c27e8fe70a52 0x44000811d025a 0x16f42f78b7b1c6a)) (q (w 0x3b8212ac2030b06 0x1340548e230736 0x116c24e857f00fa 0xf04195404d8a52) (w 0x136437f86f305f6 0x2dec02684fd095e 0x170432d85bd0bde 0x160c2d28c1d0406))) (q (q (w 0x2502026ce350002 0x2a6162894716d2 0xa1618483890775 0xb3634c86fb05f9) (w 0x24cc40881991109 0xb940a080611932 0x69442a42d5872a 0x1f8c3a780a911ea)) (q (w 0x15a409f8b270d62 0x80c16a8cf305f6 0x6a44cb413f8d22 0x4fc0d2c93f10da) (w 0x12ec29a8285059a 0x16f42e18011098a 0x13c427082030b82 0x241c70188d4827f)))))) (q (q (q (q (q (w 0x1f7c3a787d10152 0x2162054c6b10fc6 0x2a443e89330322 0x55c0b68285034a) (w 0x11e41578061164e 0x134278813f08b6 0x30740f0823517b6 0x3f9c2d281c31ee6)) (q (w 0x2dec71a80110002 0x190c2de85ef0b86 0x95410185830b82 0x1363f3800f03de) (w 0x1d6c212869f1705 0x2f3c59286b10fc6 0x13f425f89f3016e 0x474096803b0082))) (q (q (w 0x335c55f82fd01fe 0x90452f81530572 0x6dc31b8457089a 0x170c2f7865b009a) (w 0x16f471a8b7b0b82 0x4410180010b06 0x13600787e703de 0x18dc054cfe70b3d)) (q (w 0x16b432d8241027f 0x39dc17e87030572 0x6962c183890e3a 0x2b3c0e88fdd0481) (w 0x5b20f7c5f11bfa 0x18dc2c98edf011e 0xae452f84c902ae 0x2e6417d8a691432)))) (q (q (q (w 0x3f9c29481ef0656 0x1240d280010b06 0x3c27782030022 0x36420abc7e7009a) (w 0x22f47f383530792 0x100c000815709fa 0x1f9c026804907f6 0x23b468e8974809b)) (q (w 0x1a7c4c44157909e 0x80c2008dde834b 0x2a46f8835283df 0x9562f685831fce) (w 0xabe22c84551b21 0xf6a166c3df0b2d 0xadc33642d58bda 0xb9617081df05b6))) (q (q (w 0xe241c186a11141 0xd5e1838ac686ab 0x2c0a1cac1450309 0x1abc59d43c997c6) (w 0xf6e2e98f7e8797 0x10221fcc7111df9 0x47c6af43fb8092 0x6ee0dd842c8813)) (q (w 0x1cfa0a7c2bd029d 0x1c345b64417846a 0x10b636088c0884b 0x54221fc5eb0b15) (w 0x1c3433e4151870a 0x14263938df288af 0x3002158c70b0561 0x1c24045698aca))))) (q (q (q (q (w 0x162e1c388f88903 0x3c2a0a9c68d02a5 0x1cc43c845979d8a 0x2e676280b88b5b) (w 0x7b229cc7270a71 0x3e46ab41ed8b92 0x16c610489dc8b5f 0x2fc05b82690155)) (q (w 0x6dc12c82d684d3 0xaec1f087e684b3 0x3ba41838ef087c3 0x174e1ee89f88b93) (w 0x19f638c86c11a11 0x19fe290854f0b01 0x3f9236dca5f1cf1 0x3c52f46e18546))) (q (q (w 0x1be638e85808dcb 0x50c37fc00b0fcd 0x8c45f5470b828e 0x1d263968d588e7f) (w 0x30623a9c63108b5 0x5ba3afc00d024a 0x3e023c4c53106d6 0x17bc511478f85fe)) (q (w 0x100421f45ef8b06 0x10fe2c185ff0022 0x5b22ffc0891615 0xc2c5644791810e) (w 0x1f4e2528d348f27 0x2974427ceb50481 0x4b417e48a39f22 0x1a5415c884e9167)))) (q (q (q (w 0x230655c8de6909f 0x228e17b82b91145 0x3a0a46ac55d1da1 0x196c56848f98bc2) (w 0x2e141038bbe920f 0x31d24a3c11d065e 0x29ac11b49ad880a 0x19ca11bc3130456)) (q (w 0x30f2339c1f90772 0x299423783b90b12 0xae44f78a1f145e 0x7e47db830f0d2a) (w 0x101402485668773 0x2e742378ee504e6 0x27762028d368acf 0x124636081470921))) (q (q (w 0x92427f8e4f0555 0xaae1c483c3077e 0xefe389864d0d65 0x13fe360855d0e09) (w 0x2732359c71b1995 0x13dc27089f9834a 0x28be15982f89447 0x8740f984ed0e75)) (q (w 0xd040e186d483e7 0x1b5630f82db05ba 0x1ae41e18219128d 0x2ac45df87170712) (w 0x1cee1b18daa8433 0xdfa4a3c00112fd 0x35d4562437f83f2 0xe5462e8d5094bb))))))) (q (q (q (q (q (q (w 0x3a642a5809d0dc6 0x14944028563071e 0x6b443c847b0a6a 0x20b444e8197045a) (w 0x2154390890d09c2 0x8b6270882d0346 0x1ef42b88bf50cdd 0x11ee3ef87d10fc2)) (q (w 0x20b22a5c4db11f9 0x1b8e54c84e1151a 0x24247e884f70b39 0x23fc47a459d8dc6) (w 0x8b42a546e38b3a 0x167447a86e311f6 0x152e1f78ce4845b 0x70c5bd8d1106a5))) (q (q (w 0x2a7410884e503d6 0x367a2cec05f151e 0xa7414846e397de 0x380c2ce87ce8523) (w 0x9fc2428da70c86 0x134c71a47218bce 0x2b4438442eb85d6 0x21c58048058cc2)) (q (w 0x17c40e88a5a905b 0x1e401181dc90ab 0x3d0414a824d0836 0x3f0c0e88855044a) (w 0x7e471a85f10092 0x106e32d827683bb 0x2afa42ac71d0859 0x1c2243cc24115a2)))) (q (q (q (w 0x29722dbc4d90b6e 0x2ac451a84d90d22 0x22761c4811f1cae 0x1c7475888b90555) (w 0x9f6311827c91eb 0x188e15085f70d65 0x8ea191c4390645 0x5146d8423b88e2)) (q (w 0x1a744a346b382ce 0x3bba47dc987186e 0x2c6411648fd8aa6 0xd7e1af822c91ff) (w 0x24262a685531941 0x3612486c4691551 0x1c124a3c5830bd6 0x57c6a34a5d8d82))) (q (q (w 0x24ea532c09b030a 0xc0c05c493b8c9a 0x2e4453f8eb894cf 0x2a36199824094d7) (w 0x2d8254cc6a51351 0x35e45c84a9b8a4a 0xe2c5c84a9d82be 0xa6450183949553)) (q (w 0x28346494aaf98ba 0x38740ee8ef6956b 0x8b20eec1f905ea 0x37c3f34827904e) (w 0x22b44394ac59b02 0x29c2439c4f312e6 0x13cc48a83171136 0x13cc4b94a71954e))))) (q (q (q (q (w 0x8b44398a71154f 0x3dc07287e690e7 0x1a2c139848c94e3 0x22021d6c3ad0d06) (w 0x304c51283870322 0x181c6b88d8910ba 0xb041858793176e 0x2c6c246c8ad0e5a)) (q (w 0x181e2798873154e 0x58216ac64d05a9 0x65c44046838c9a 0xd140b04793871e) (w 0x1a0c3c98e970d1a 0x123448a860712f2 0x58643984f3154e 0x2822246c4df12cd))) (q (q (w 0x3f2c0b086078d5e 0xd0c163416189e6 0x1e4e34f89848d07 0x8b2439c9c709ba) (w 0x1a6c4e545498a92 0x25cc0b08872915b 0x275e4eb822c90e7 0x2896037808114d5)) (q (w 0x1f9a17fc2ff0459 0x1f9a553c12d024a 0x1a7c4a54ac79492 0xf401d82fa95b3) (w 0x2c0e5f3822c9603 0x25b2585c4ed06f9 0x136c5854b158d3a 0x2c5e1978a149617)))) (q (q (q (w 0x231a58dcd030459 0x1a7c4bf4b2181ce 0x2c9e34f897c964b 0x198a59dc7171f11) (w 0xd4a59fc72d0e2e 0x7842f685831e4a 0x198c23a8a6e96bf 0x3a9a5b0c23118da)) (q (w 0x1c8446b4b63827e 0x298c7c44b698632 0x1894491882f16d2 0x13dc26f891706b2) (w 0x3ed44874b698bda 0x137c48b835916d2 0x248a5b4c5ed09ee 0x24525b6c90f0e42))) (q (q (w 0x2da62798aeb16d2 0x137c48b8b3b1dfd 0x2e161a28f889677 0x13dc4178b3b0ea1) (w 0x1b045b14b3b95d6 0x3252450c8a115a2 0x2d7c11a8b63057e 0x22844ee800d000a)) (q (w 0xb5459d8b6909e6 0x85c32d8f5b0dd2 0x137c2f6858315d6 0x137c48b42bf9f12) (w 0x2db215fc2bf05ab 0x13cc4178915170a 0x235c2c18aeb09ee 0x228626f89171676)))))) (q (q (q (q (q (w 0x245c4508e691f11 0xafe15f85ed09be 0x19ec7a9884f0ce5 0x17b45e3830f1e8a) (w 0x3fac6ca484f8b06 0x13dc54348a18406 0x6bc59dcd9913bb 0x237a5b1c583068a)) (q (w 0x2a3c20847218e42 0x380c54b87cf07a6 0x13424285e70866 0x36745048b3b1056) (w 0x85c32186af09ee 0x345b185ed0b06 0x10066ca83ed0802 0x36a417b86f50e71))) (q (q (w 0x85c2b68311022a 0x104615d85ed0b06 0x1b047ad82551c79 0x104441c8add13ba) (w 0x160c00084010fce 0x2122200cb630746 0x3cec45e441189ee 0x10062c18401117b)) (q (w 0x1b047ad82550029 0x8c42c18add0af2 0x27760008b5f046a 0x28642ae86b514b9) (w 0x65c4474b3b8736 0x10060d7840096d3 0x10025b6c63f0869 0x1fe2200c4df09e6)))) (q (q (q (w 0x2fc27b81af0362 0x10142de81ff17f6 0xd4c0eb802109be 0x10bc15783e71fe6) (w 0xe8c2b685ed0b06 0xf9e200800516c6 0x2ab2234c469094d 0x2d8c2f6858307ce)) (q (w 0x2b3c43c43e78802 0xf9e27983e68803 0x38d445e82eb0b11 0x17b42c1830f03f2) (w 0xbac390896685d7 0xf9c1ac8839130a 0x13dc27984df0002 0xafc1f38625057e))) (q (q (w 0x162626f8b2e87cf 0xf9c2c183451286 0x19a2312c2bf1d4a 0x2d2430e820f153e) (w 0x16f41f481eb1b22 0x2b7445084050f7e 0x160c37a86ed0d6a 0x190c000822d0bda)) (q (w 0x1c867ad892f0bce 0x187405f8c3f1011 0x2a45a482af17f6 0x12f45568ae50042) (w 0x2b746de87bf0962 0xb9c7f98acf0bce 0x36a47ad84050b7a 0x4116805f0e42))))) (q (q (q (q (w 0x24bc24282eb11b2 0x85c49e856d09e6 0x324a157c5ed0b06 0x4fe56886c1027e) (w 0x1240cb8b3b10f9 0x141018d95009a 0x2b3c09f8add055e 0xd64265800f1eb6)) (q (w 0x17b42c180010266 0x20c2026c6a51286 0x29f4026813f89ee 0x13631283e7057e) (w 0x365455689dd086d 0x160c59f8b9d085e 0x1c5c391800f0bda 0x1012157c30b1b52))) (q (q (w 0x19741398b7b1142 0x137c27982af03fe 0xee40ee42af8616 0xee6185800f0bda) (w 0x78421780051359 0x36441a98a9704a6 0xaba1f3c5ed0b06 0x85c312804d0772)) (q (w 0x13615f85ed0b06 0x10e411a86c715b9 0x80c2028b6d0fce 0x16ec2dc83e307d2) (w 0x160c27982af07ce 0x1c8c75280010bda 0x137c1858da90e2e 0x25ec1ac8738842f)))) (q (q (q (w 0x36f411a86c6855f 0x10bc21c84bd16da 0x160c2798b5507ce 0x1ce47b182e70bda) (w 0x85c2c385a909de 0x16ec10185b90002 0x26621dcc5830bda 0x36ec408462589de)) (q (w 0x11341f381ab0842 0x10d45b681b708a6 0x17b42c18b9d0462 0x12f434c43e79266) (w 0x2a5c5b682350af2 0x31d40ff82e7085e 0x1ce47b183e70b7a 0x16a41dc84ef1076))) (q (q (w 0x85c2f685830b0e 0x27743f342e78002 0x17b42c183e3155a 0x16743e7866a8773) (w 0x34f430e89690bce 0x36541dc8d9106a6 0x190c00085ed0b06 0x24cc4ca88e104fe)) (q (w 0x1456543e7842e 0x36441a9825303c2 0x3f5a1a9cf5b0002 0xee40248fe71676) (w 0x20ec1f38d7506a6 0x35847ad82171266 0x85e2f6858305ce 0x85a173c54d14b9)))))))) (q (q (q (q (q (q (q (w 0xafc02684df09de 0xd4e277897a842f 0xee60078959158d 0xd4a10bc4f7042d) (w 0x137c10b84f706b2 0x85e15f804d0002 0x25ec2c183451f9d 0x358a1a9c4ef09be)) (q (w 0x1a944bd43e78efe 0x1341a982168843 0x77461183e0809b 0x37ec427800f05d6) (w 0x17b415f804d061e 0x134c45e404d8b06 0xbd40eec695143e 0x7e418787c30dea))) (q (q (w 0xbea10bc5fb1192 0x7e418782f503ba 0x6bc41c41dd8bf6 0xabc1ac8931057f) (w 0x91c7c142eb8e72 0xbac7dc82d9098a 0x99c277800f0e72 0x7e4187800f0762)) (q (w 0x1a34569842f1192 0x9cc5ce8a1f0d2a 0x134279821703ba 0x2ea175c4df0bf6) (w 0xcb4794435384a2 0x30c1a9824103d2 0x8ac01d80791256 0x3c17588cd044a)))) (q (q (q (w 0x2b4c23a8c6d03f2 0x2e7450f86951c3a 0x13cc10b81dd04e6 0xbae18785fb009a) (w 0x24ac156802716b1 0x4f408e837f0456 0xbac52d839f0232 0x11d450f86951c3a)) (q (w 0x9cc5698b9d18da 0x7e4187800f042e 0x85e27981dd0bf6 0x8ac01380b70559) (w 0x46409e8f3d06fe 0x7e40078a5b073e 0x13bc54582ae855b 0x17ec464800f0762))) (q (q (w 0x13bc39c42eb83f2 0xbac4988359065b 0xec409780c31a1a 0x99c0fc85fb1192) (w 0xbae27981dd001e 0x20c442c819f1011 0x13bc52782ae86ff 0x74596816706fe)) (q (w 0x3b5479e801f00da 0xbac09081751f5a 0x7e400783b104ce 0x119423882ad1192) (w 0x77402484d3080a 0x5d62fd830f09e6 0xc3c6b58f550659 0xf341a985c903d2))))) (q (q (q (q (w 0x5d446682250a3e 0x7e4187800f055a 0x119421781dd1192 0x17ec269840508e2) (w 0x1e20bac04909e6 0x17ec5228225052a 0x11144ed81f9061e 0xf341f5839f0992)) (q (w 0x13cc202842f001e 0x2df40e78a5a80f3 0xf340618078855b 0xe4c1cd8d67055a) (w 0x5d47318a630e2a 0x1a3434984050872 0x27bc6b2804909a6 0x85c52c85bb1bd6))) (q (q (w 0xc3c0fc84f303ba 0x1e62fd800f009a 0x243c0bac1af105d 0x2e5c515866c83bb) (w 0xb5403c8f88842f 0x1c5c78942ad80f2 0x20bc0d7890f055f 0x1e448c82ad09ee)) (q (w 0x77627b81dc80f3 0x1e2156c4f7105d 0x2c24575407989de 0x1eac65c8763006e) (w 0x1f1c3b7874f15e2 0x8b40e4858d0f92 0x17c30f85db123e 0x3e9c48742eb91ae)))) (q (q (q (w 0xbae48d82eb062e 0xcb61408c3b00b1 0x1eac3b180371611 0x17c2ed87670f2e) (w 0x113c23443538392 0x1e42d482ea86ff 0xbae56f804d1246 0x137c2798451122d)) (q (w 0x1e402682eb124e 0x2af440342ad855a 0x7245408c3f0682 0xbae30f88d70bb6) (w 0x8f46d681ad100d 0x1c5c175822d06ba 0x68c42b86a51252 0x114449387511236))) (q (q (w 0x13dc41784df122e 0x248c03c800f1232 0x13bc15684f3009a 0xc441858830847b) (w 0x2ddc5c38cfc855b 0xc140dc8be1024e 0x49c5f042eb8566 0x2c745948a3d0fce)) (q (w 0xacc182800f1a9a 0x1c5c1978e68873f 0xe645dc43b1860a 0xfae1c28bb887c3) (w 0xcbe38b832f0d71 0x3c0d7893d15ce 0x367411e84ef132a 0x10d426f8984886b)))))) (q (q (q (q (q (w 0xc2c4e98844886b 0x8f44ca84350622 0x1dec1a9443589de 0xd4e540861f0686) (w 0x24bc5a782271282 0x16a40d789351272 0x8b41858311086a 0x1344b5823d060a)) (q (w 0x36fc1ac8848888b 0x111441e82ad1072 0x8b41888435009a 0x2362222c23d060a) (w 0x1114415844f835e 0x8f4185831100f2 0x1cea222c4df09e6 0x25c11644538712))) (q (q (w 0x2ca41f58b1888cb 0x1c5c54c44698566 0x11140d681a31026 0x13426f897d032e) (w 0x11d602681af126a 0xd4c30989df19d1 0x10d424281c90b52 0x207c3bc88b886a7)) (q (w 0x250406b886f035a 0x147e3f68138897b 0x4cc1608227097a 0x147a25ec05f0392) (w 0x22fa28fc05f0392 0x34c5c183650a6e 0x24c44c487230a3e 0x8f400786af097a)))) (q (q (q (w 0x6bc23a8353088a 0x25ac16084df0266 0x2d1c3d544bd809a 0xbec48981eb0f02) (w 0x65c4a08893070e 0x17c09982c1044e 0x1184441457981fe 0x21443918363032e)) (q (w 0x4d42bc89311312 0x8f400784bd01fe 0x6bc23a8353088a 0x4d6026896b09be) (w 0x217445c871715d1 0x2a0461f834d101a 0x259c11389770c3e 0x11d40e48135125e))) (q (q (w 0x8f40078133035e 0xb0426f8445086a 0x366209ac04d12d6 0x36fc4c4435388a2) (w 0x36fc20844619262 0x13403c8353027e 0x20f209fc135086a 0x4d409f835389ee)) (q (w 0x2eec155413f809a 0x3c27b884b0e2e 0x104454083410d4a 0x137c09a8d7f08a2) (w 0x13403c823d088a 0x4d41a9813f086a 0x2d4a09ac4f3009a 0x236446f800f065e))))) (q (q (q (q (w 0x8f427b882b035e 0x1e409a844509be 0x4fe0d7882a826b 0x36941c3819710ed) (w 0x4fc46c84691b02 0xacc00784f71056 0x32ac05a8c98827f 0x91c5f0803b0082)) (q (w 0x33f459c866d184a 0x340c6c08b1901ce 0xaae159846907d6 0x3e407382eb0cd9) (w 0x2542175c2b31b02 0x4bc1cf832f9682 0x1c00280fb0172 0x114427b82ab05d6))) (q (q (w 0x35f2155c4f3001e 0x4fc15586af012e 0x13dc197413f845a 0xec415983e11a9e) (w 0x6bc4a042ab801e 0x8b4155813e85d7 0x13422284df026a 0x4d621a823d00f2)) (q (w 0x190c2078d970e11 0x1f34106863d1d46 0x7ac61987670f5a 0x2b4458882f50386) (w 0x3924077834114be 0x271456280ff1652 0x176c00785a90036 0xf84374898d0c3e)))) (q (q (q (w 0x4fe470827f0566 0x30cc1a48d4f10c1 0xacc2ed84e50ece 0x2c747cb420d84fe) (w 0x20ec10681c315f6 0xf844c6800f027e 0x24cc7f088e10566 0x4fe4bd800f0762)) (q (w 0x4fe09f84211335 0x25ec09f856b1331 0x6d40b3413f89be 0x6cc1ea8546841b) (w 0xd470f875d099a 0x1d8c1078775006e 0x1e5c3d6825f00b2 0x17c0e485db0ece))) (q (q (w 0xd3426f897b12ae 0x16a4540834b0686 0x7242ed8991129a 0x13dc41d84f312d2) (w 0x4fc11688e11b7e 0x10d430f8079047a 0x13bc0268135131a 0x16626f897a806b)) (q (w 0xd40d9c99906b2 0x10d411e813f09ee 0x1e42778135009a 0x24cc6df81b2806b) (w 0xc44182830b045a 0x4d44c688e1006a 0x1e411e84ef086a 0x6ac41d4035809a))))))) (q (q (q (q (q (q (w 0xc2c7407989ee 0x16a470f89830ec2 0xe2f081c900be 0x4e4028810315f9) (w 0x52c6b485bc80a3 0x231c040853f080a 0x34c06a8afd0066 0xc1e983d700a2)) (q (w 0x221413c81eb0c32 0x1e5c0ca84e5041e 0x24642d487550ece 0x178420681c9129a) (w 0x20444a9805f12f6 0x17cc27b883b00f2 0x26342288625068e 0x13426f897b006a))) (q (q (w 0x21841048fe1081a 0xe27b883b0342 0x24cc185872d1b11 0xe48c80350006) (w 0x1dc44cd84df0841 0x246400188e1061e 0x19ec3394003806a 0x3cf2019c1f90b76)) (q (w 0x99c52c8d0d0186 0x3bac11f82b30cf6 0xf44092842080a3 0xcc028822b0076) (w 0x22d40fc8af71dd6 0xc143b8899b0566 0x2042019c5f316de 0x16fc0d58679017a)))) (q (q (q (w 0x20ec101803b0082 0x30c09d88c71e7a 0xacc45a804d1b02 0x2dbc3968933060a) (w 0xc11680330be6 0x20ea028c0351232 0x24cc43081a109ee 0x1e62f98b6f0e5a)) (q (w 0x353468784f7025d 0x2ca403c8b1d03fe 0x22d40288007000a 0xc11683050566) (w 0x2c82028c0351232 0xc1405c8be101f6 0x3cf478241038566 0x22d46c080c3118e))) (q (q (w 0x2c7403c41358566 0x4d459482671772 0xcc08180510cf6 0xc141598b6f0e5a) (w 0x22d448c8003045a 0xe01a85f3009a 0xce29785210015 0xa026cb1d02dd)) (q (w 0x65c63d400389de 0xefc27b882f064a 0x17cc2d489291e9e 0xc1608209006a) (w 0x5d2028c2d50d4a 0x1d240ee407989ee 0xd42f98051045a 0x1cb478940518006))))) (q (q (q (q (w 0x14602888d7006a 0x14448780790005 0xc0d78b4e80a3 0x366426f80351b12) (w 0x40e1cd83be80f3 0x14400180350be6 0x1e40ce8825150e 0x362415680030622)) (q (w 0x1e209ac03500a2 0x40c43e40798d4a 0xc01a85f31286 0xc03c81af00a2) (w 0x14401a8d890616 0xc09a8197026a 0x144396858880a3 0x137c15f4079806a))) (q (q (w 0x1a9427b80790006 0x250c27b8e1880f3 0x144396871300f2 0x18f2001c003006a) (w 0x17cc3a4403584fe 0x1e63be800280a3 0x34c2081c6ad0005 0xa1c1124135862e)) (q (w 0x3e409a413f83ea 0x2c8c43e4135845a 0x4441f984cc82eb 0x6ce28987368223) (w 0x77626f86ad1071 0x38f211ec6a700f1 0x40c6cc425f8a6a 0xab635380028557)))) (q (q (q (w 0x1e215fcb6711d1 0x19646ec42d5855a 0x2af475689fc861f 0xcbe1fb8bfe8623) (w 0x8b21a4c55d1a2d 0xe740c240f381e6 0x2c7462c43538136 0x1b040a38c2118c6)) (q (w 0x59c0438c62873f 0x9d405d43b186a6 0x35721eace2b0cc6 0x2c22043d7821a) (w 0x193c7f3843e881f 0x108600886fe8823 0x10d62978f2f0a42 0x12a2210c0150841))) (q (q (w 0x1438581690102 0x19642af8a92887f 0xde626f83788883 0x16ea222c4ef0006) (w 0x1f9a234c5bd0ace 0x3c1c07d80e703f6 0x2c645e9800f1522 0x8f209fc00f027e)) (q (w 0xc04b85ed1cd2 0x8bc11684450556 0x1a545e58236812f 0x37b43f38239050e) (w 0xd7407c8a3d1522 0xabc09f81d3001e 0x14618b80510bf6 0x14409fc1a310bd)))))) (q (q (q (q (q (w 0x1114155809709be 0x14600186ad045a 0x152a04bccbb1035 0x8be2a083ef13ce) (w 0xaaa11bc0f90459 0x14453e8445035e 0x4420740518206 0x1116279848c881f)) (q (w 0x14ac29b813f12f5 0xb0411388b10e56 0x1e4155813300a2 0x6bc4bd4079855a) (w 0x24c423ac4ef055b 0x144160822700f2 0x3c4203cc2ab0266 0x198c7158c7504e2))) (q (q (w 0x1e626f807884e3 0x123629185330841 0x29d402844a98e56 0x13bc02c44bd8556) (w 0x1e425e8988899b 0x16d225ec4df099a 0x75c2d086b50cea 0xd1c1f382c4899b)) (q (w 0xaac26f847487cf 0x1412a8ca088eb 0xabc1c7850309fe 0xc1718f5b0e2e) (w 0x160c27980510582 0x13bc4bd8da70bda 0x95626f84751262 0x2e4442d84c31455)))) (q (q (q (w 0x10bc32e81fb0c0a 0x1cb4266827108d2 0x13cc03c8eff063e 0x369c2f685831162) (w 0x12f442f84ef12f6 0x95426f84751262 0x131c54d841084e3 0xb043288acd1722)) (q (w 0x12f442f88b100a2 0x140c00284751262 0xaac0cb888304e2 0x13bc4bd8da70bda) (w 0xb8c2c184df09e6 0x2abc5b0431f8006 0xc7c2b3820116be 0x9c42818005012a))) (q (q (w 0x6b4441880f04aa 0xaac00182e3032e 0x13cc03c80510582 0x160c25e885f1162) (w 0x13bc4bd8da70bda 0x80626f84751262 0x25ec15581971105 0x3efa12ac4df09de)) (q (w 0x159476083251bde 0x1c4c12a8349071e 0x1dc43268d17077e 0x4cc00182e3068a) (w 0x22c402882c10556 0x17cc26f84ef12f6 0x23e2001c003047a 0x1f241e0876f04f2))))) (q (q (q (q (w 0x17c540858d0682 0xe3c15788df1c16 0x65c49888830e2e 0x187c2ec8051035e) (w 0x2624001898505aa 0x25ec100897d00f2 0x13cc4b382ab09de 0x8b2001c10309be)) (q (w 0x400c49b40518632 0x48c09487be80f3 0x80608c8d8e8207 0x274779843502dd) (w 0x8c01480bf0136 0x3542014c081005a 0x1aa446f402d8522 0xd74116423d89be))) (q (q (w 0x9c618b889a84ab 0x62148c3330d8d 0x239200cc61f0c42 0xb6211ec003047a) (w 0x38120edc1db06b6 0x48c5a142ab854a 0x338a157c38f0ac6 0x144416ac0f707ca)) (q (w 0xd0436b88e2862f 0x14d407b8b9711e6 0x8f435088ec8633 0xc9611e8412863f) (w 0x38b402283170f4d 0x19146428569030e 0x214c1c4812b055e 0x31cc47784af0a32)))) (q (q (q (w 0x55c50a8220862f 0x13841ba41578b86 0x23b40cb882b0667 0x158c18b4345847a) (w 0xd1443b832511be 0x1c6c45c431791ae 0x66c242880311d6 0x287444e853d0ae2)) (q (w 0xc5c1d181971056 0x55c35887e10f7a 0x137446e889911ae 0x1e9a192c23d11da) (w 0x6b440180950632 0x2354475882b1c5a 0xabc0c38569113a 0x21dc2b1812b0852))) (q (q (w 0x1ac43ec89e9064a 0x23b444c84dd02ae 0xc5c46b8389047a 0x55c6d188ee82af) (w 0x20ac2b1889c82af 0x214c0c881a310ee 0x8b20abc8d702ae 0x55c1ba4317989a)) (q (w 0xc662b28bc882af 0x14d40448c05042d 0xd162b28d7a864b 0x8f4476831f02ad) (w 0x36409c415791e2 0x136c1ba405780ae 0x238411e88ed063f 0x1ea0abc69b02ae))))))))) (q (q (q (q (q (q (q (q (w 0x30ba1a4c0bd1aa2 0x21c53780b5007e 0x1da468a435d8476 0x20467188f307ca) (w 0x1b5411643758296 0x104659e822c877f 0x13215bc2b70459 0x1c9c445404d81f2)) (q (w 0xc5618a822c81f3 0x8b21b3c3670459 0x73411641d983b2 0xb6616c822c839b) (w 0x8b216ec2dd0459 0xb6c116441393aa 0xc16182822c85b7 0x8b21adc35b0459))) (q (q (w 0xb8411642df85be 0x11a64fb822c85c3 0x3f223ac9d90459 0x3d411640fd8582) (w 0x38e071822c81eb 0x8b206fc0df0459 0x3bc11640e781ce 0x3ee07d822c81df)) (q (w 0x8b2189c3130459 0xc0411641d383a6 0xc0e181822c8603 0xdda159c2b30459) (w 0xad411643778582 0x7560ea822c856b 0xcaa0efc1df0459 0xb04193432b8582)))) (q (q (q (w 0x78616081e0864f 0x78a0f4c2c103d1 0xb041b941e38582 0xdc6160837086e7) (w 0x8b2168c2d10459 0x2bec116436b86d6 0x133659c822c897b 0x8b2281cabb0459)) (q (w 0x2c441164521963a 0xcee19d822c8a8f 0x8b22a5cbc10459 0x2cb4116455d97fa) (w 0x15ae5cd822c8acf 0x8b22bccbf70459 0x2fb4116458797e6 0x1636634822c8b13))) (q (q (w 0x8b22c7c94f0459 0x333c116459d9966 0x172667f822c8b6b 0x8b22eccc7d0459) (w 0x3324116447f88fe 0x17b6638822c8bb7 0x8b22f9cd4f0459 0x313c11641b98372)) (q (w 0x1816699822c8bf7 0x8b2309c89b0459 0x37a41164621961e 0x193e6dc822c8c4b) (w 0x8b2339cdc30459 0x38dc11646759756 0x19ee713822c8cf3 0x8b210ec21d0459))))) (q (q (q (q (w 0x39a411646b59482 0x1b56735822c8d8f 0x8b236bce590459 0x241411646ff9caa) (w 0x1c56576822c8e17 0x8b22cbc5970459 0x3b8c11647219e1a 0x1cae775822c8e47)) (q (w 0x8b2396cc630459 0x3a4c11647399d1e 0x1d26521822c8e77 0x8b23aace9f0459) (w 0x278c11640eb81d6 0x89e16082268ebb 0x8b23b0c2c11eb9 0x16bc116423f847e))) (q (q (w 0x16b62d6822c8b5f 0x8b2158c2b10459 0xb041ac47639886 0x1d9e1608e3886b3) (w 0xb5a3b8cd830459 0x33e411642d78582 0x1dee1608f728ef3 0x8b23beca110459)) (q (w 0x32a4116477f9a5e 0x1e5e51f822c8f03 0x8b23d3c2c11839 0x411647ab9a96) (w 0x5460a8822c8003 0x8b205cc0b90459 0x166c11647ad973e 0x36e06d822c8b37)))) (q (q (q (w 0x164a064c0c90459 0xb9411645938582 0x122e245822c85cb 0x8b212cc2c104b1) (w 0x1e2411642c18f1e 0x1e3e517822c8f13 0x8b23e1cd2b0459 0x230c11641f383e6)) (q (w 0x1f2647d822c8f8f 0x8b23e7ca670459 0xc4411647ed928e 0xe7e1cf822c8623) (w 0x8b21d8c3b10459 0x76c116427184e2 0x136026822c83b7 0xb2a116c78d144d))) (q (q (w 0x48442d41c5838a 0x3e8c683478d824e 0x3b6a401c193101e 0x382a1d9cb910766) (w 0x9e433b84e50b4e 0x11643d383b30782 0x203646f88b108aa 0xecc259862915b5)) (q (w 0x1204406816f13e6 0x155c441880301a6 0x23f46508cd50936 0x14b42068389085a) (w 0x1cc475d89931072 0x1ac43f1874f0ede 0x2c2c1e588b11df2 0x1ca441c43b3930a)))))) (q (q (q (q (q (w 0xdbc4c4885f09e2 0xecc35887e30e9e 0x25f418389208767 0x17a42ee897f11be) (w 0xecc20688b10ba2 0x22c439d89851616 0xc6aa43b3930a 0xe8c3558b4e885b)) (q (w 0x10822e8c00312fe 0x1692401c5250a6a 0xc6a4480d9ad2 0x213e13c879c9027) (w 0x25ea429c7171ab5 0x29dc2df487789e2 0x196452c868d0d26 0x16fe1fe855f0dbe))) (q (q (w 0x1a4e008800b1f79 0x26f2445ca3b130d 0xad434c48999bf2 0x36d417046998d86) (w 0x22761a08c329137 0x1cb244dc61f1136 0x8fa450c52116fe 0x13b430748bd8e92)) (q (w 0xe8c380871f0e7a 0x18f444d87cc8e3f 0x26c4610871f0c86 0x1a54159892503da) (w 0x1b2413f82db0d22 0xd041a3847f0386 0x187c4768c790746 0x388a0f6c9c7134a)))) (q (q (q (w 0x82c0ec81eb1e06 0x26c43b7865b10f2 0x190c31e8ba50faa 0x269430f8c791196) (w 0x1392105c1c30566 0x1cf427689751cce 0x11fc0e1820b0e0e 0x9fc1d1868d0d1e)) (q (w 0x211c1a383410d92 0x269430f88ed18f2 0x11fa105c39b138e 0x25d43b784e50386) (w 0x1cf431e84ed0faa 0x82c32087050c86 0x1b2413f83a30736 0x269442383470682))) (q (q (w 0x82e4e388ed18f2 0xe8c105832903d9 0xec41a9852083db 0x140422589548417) (w 0x112e350891c8763 0x1f9a38fc8731279 0x156438047cd8286 0x423248738d82)) (q (w 0x230e1a08b969137 0x178c49a8ab51279 0x1776001893f0bba 0x8d440e8c6b195d) (w 0x2336106816e9193 0x114a46bc23506c2 0x12941a444538e22 0x18a4300859e8693))))) (q (q (q (q (w 0x1c6c66843dd87ba 0x16c44c248d98542 0x2bc43f1876f0d5e 0x17a43ef87d10fc2) (w 0x22ec34785da91bb 0xdac11b853703e6 0x22ee1e5898683e7 0x1ba4351897f0006)) (q (w 0x2396204833a91c7 0xef2474c28d0775 0x25fa475c71b051e 0x261a477c0031a86) (w 0x129c13448139026 0x2044f984390866 0x1c00280e90402 0x261c0998d98800f))) (q (q (w 0x8060998d7c81d3 0x245a21cc1a910bd 0x1a8407448f19026 0x23ee15a8b8091f3) (w 0x1f2607486af0f91 0xc2438d88b1162d 0x24c4074898515b2 0x262247ec0e91816)) (q (w 0x22c46088b9115de 0x341c0d6880e920b 0x1c6c4a5889b120a 0x25ec41c88df0712) (w 0x17046b28e7691bf 0x25fc50a81ff0bea 0x371c381868d0d3a 0x1c6c45888df0caa)))) (q (q (q (w 0xe241d988fd130a 0xd5a2facc0b1262 0x1c844828655182e 0xe244bd85f511b2) (w 0x1c6c4588c0b0766 0x23f441c89851262 0x19dc1c483c28767 0x22c438d85d10d72)) (q (w 0x261c001897f1a86 0xece4c289310766 0x1d2a2fac27b0c91 0x1aac4924649869a) (w 0x217c32489888cef 0x3efc31380a88c93 0x29d441c46b98a76 0x20fa390c85f1312))) (q (q (w 0x1a744c7474b8d3a 0x10bc2e9840a91b3 0x2d441eb89168ba7 0x23f626e8ad891bf) (w 0xf2a482c69f10bd 0x107426e88fd1716 0x324c0ba8858883b 0x14dc29186b882eb)) (q (w 0x12cc258840e8d73 0x13b426e8c66881f 0xf401d82fc91fb 0x124433491b8856) (w 0x1a0423986b890cf 0x236c51b870d1c26 0x13b430083df0c4e 0x28e41b98b4a8d03))))))) (q (q (q (q (q (q (w 0x14942808507198a 0xf2a1b9ca5f0d82 0x1a041e546b989ba 0x2b6461c83ca923f) (w 0x248627984dd186e 0x24ae26e8e7d15b1 0xdcc00583f715b1 0x8421585d30d72)) (q (w 0xf7c00781e1000a 0x24ac20e84dd0c02 0xcac6cf43739242 0x2b621fbc71b0dea) (w 0x247c26e8373059a 0x137461b841d09ba 0x456c437389e6 0xdce1b984dd0ba7))) (q (q (w 0xdcc26e869f122d 0x137461b43738d42 0x194c63b46b989e6 0xfdc34546f59ada) (w 0x169c34a82471c4a 0x3adc166862b0b3e 0x180427a83df0462 0xfde35c841d09e6)) (q (w 0x3dc42d890315b1 0x13d434f87210c32 0x1a0435c88fd09ba 0x219c48d4681883a) (w 0x9dc022842a8e43 0x195414581f100d2 0xae4541824103c2 0x18041ef87210d2a)))) (q (q (q (w 0x3c1fb8a5f083a 0x6ec17e48fd8d72 0x228c10f82150856 0x107430083df03c2) (w 0x1ae400783f714be 0x137434088fd1452 0x1bd420541bb89ea 0x102e38d8d40842b)) (q (w 0x10ac10d832b040e 0x1a547c882fd042a 0x28a40dd8a830d1a 0x180427a83df11fa) (w 0x1a0420e84f309ba 0x1ae400783f714be 0x2a0c10a842a8377 0x6ec002802b003e))) (q (q (w 0x107426e860107be 0x1ae400783f714be 0x6ec2c184008377 0x1ae4300800f07ee) (w 0x6ee26e83cb097e 0xf742078dcd15b1 0xf7c0dd8d691cea 0x1ae42e9837309ba)) (q (w 0x39f451d41bb89ba 0x13cc26e81bb130e 0x86e52f8702842b 0x13744c380011475) (w 0x137461b84f30376 0x68c436437389e6 0x1034504853707ef 0x13cc0dd84ed132e))))) (q (q (q (q (w 0x10760d189968803 0x2e4414786570d09 0x174e0d78a048857 0x14d424b89550856) (w 0x165420e886d0a4a 0x10345048601001e 0x13cc0dd84ed132e 0x93c75e8370883b)) (q (w 0x207463f88908857 0x2e4414781ad032e 0x14940b2849712aa 0x59475e837682cb) (w 0x3c20e83dd0856 0x13b44cb840d1412 0x13cc0dd84010976 0xdc2147c24f06e6))) (q (q (w 0x1b0c1ee853b02ca 0xa3c34685050522 0x1034504800f049e 0x6ec20084ed132e) (w 0xfda127c37309e6 0x3cd42e9899702ca 0x1034504800f049e 0x13cc0dd84ed132e)) (q (w 0x1c0c2808f3082cb 0x93e1c1871b198a 0x280c1dd8619064d 0x255437082a50906) (w 0x65c292881d1122 0x68c23c886d035a 0x93c4e7854313d6 0x187431581af127e)))) (q (q (q (w 0x3cd454185a70d1a 0x180427a83df001e 0x13b44cb840d1412 0x273428884dd130e) (w 0xdcc27981bb0802 0x32b40f0416582ca 0x207444886e1054a 0x255424b81ad032e)) (q (w 0x1a341d88898849f 0x91c2cf868b1c12 0x306c38d83df0c56 0x6ec26e898702ca) (w 0xfda147c60109e6 0xfdc4cb42918a4a 0xdc429a824e86e3 0x1034504828f0522))) (q (q (w 0x6ec1b984ed132e 0x28242e9816509e6 0x6ec2768997081a 0xf74207416589e6) (w 0x5941ef8e751ad2 0x10342e98a08849f 0x13b427981bb132e 0x3ba418383c2851f)) (q (w 0x13744c3800f137a 0xf7c75b84f30376 0x2932148c28f0542 0x261c14883778e36) (w 0x13cc0dd828f09ba 0xf760d6881c8523 0xeb2200c7210946 0xc9c2008389075e)))))) (q (q (q (q (q (w 0x19dc1c48a4c875b 0xeb41bb83bc875f 0x91c3bd8a2d12ba 0xebc315859f0d2a) (w 0xa440f082cd1362 0xf7c300816509ea 0x13744c38373051e 0x103450484ed132e)) (q (w 0x28241fb84f30376 0x13cc2768997081a 0x373451d428f8376 0xa3c0158d69049e) (w 0x13cc0dd898707be 0x261a0b2c16509ba 0x59410a424f8d52 0x24fc0d78fcc82cb))) (q (q (w 0x30b210ac4f5108e 0xa46492828f89ba 0x51c501817f024e 0x17fc03284211192) (w 0x8540b2800f012a 0x65c44881ad103a 0x211c7e681a310da 0x289410b42cd89ea)) (q (w 0x49c4de43738fce 0xb3424784830702 0x271c0078373012a 0x6b440e821502ca) (w 0x68c43681971122 0x261c27a88471f9a 0x2c6c49242cd89ba 0x16940b387a7051e)))) (q (q (q (w 0x18fc1a881451ce2 0xa6462e829f1406 0x14d429b848f0906 0x3c1668803098a) (w 0x207410a816507be 0x21b40cb8891035a 0x13d44238fcd0346 0x85430c8290842b)) (q (w 0x65c44881a310da 0x85627a88471f9a 0x1672147c61d1019 0x1bdc7844291954e) (w 0xc1415842cd8d76 0x171c0dd82208563 0x88638c8dda8377 0x14fa1b9c1d905bd))) (q (q (w 0x34fa1bbc67b0102 0x4a41ff43ad8a6a 0x20ac0ab844e875f 0x55e18f88e10666) (w 0xc7e29b8365172d 0x55e0ab823d11d9 0x8f604080f502dd 0xcce25b812509b1)) (q (w 0xf7e392836b0dcd 0x3e320eec1dd108d 0x366c4c343ff8aaa 0x13bc61b440192ea) (w 0x20e220ec2e309b6 0x55a215c69f09b6 0xc755431d863a 0xd64510444f92aa))))) (q (q (q (q (w 0x1a8435688e688f3 0x125e35088128907 0x5b2251c1191829 0x14dc6f381451cf6) (w 0x3dc1ba44c58d7e 0x21140d7899486eb 0x128c4c34505927a 0x1d2417a411b8236)) (q (w 0x7f470744a38566 0x1a6c423453b825a 0x1a6c55288468a87 0x212a2aac3891096) (w 0x10ac41d45438a86 0x1554418839b1516 0xbf2215c69b1096 0x190c71744d589aa))) (q (q (w 0x3a40d188388aab 0x171e0ca88828b2b 0x174e4588d7715b1 0x282c24683f9186d) (w 0xe8c1d986670d5e 0x2c6c42f45d38ba6 0x72c39c46018a32 0x2b6436683eb0fde)) (q (w 0x3bc30f86010566 0x21dc21388e51312 0xecc47c85d7122e 0x25f407481331162) (w 0x262c49883150f92 0x3a41d181cb8d36 0x72e0e580e8884f 0x175e48c86a1132d)))) (q (q (q (w 0xb82213c4e1084d 0x1a5416d460184aa 0x7560ea81568c57 0x167204bcb33012d) (w 0x5442ce463f9dd2 0xcfe15a833e8b3b 0xb6a32bcc1b084d 0x2f5c1de46778d22)) (q (w 0x109a340c3830482 0x13dc3ae82b3182a 0x1b3634f84268d73 0x109c26584f7186d) (w 0x21840c688108dc3 0x32f20c6cc99110a 0x1a8448c46f58d36 0x1c8610a89a48def))) (q (q (w 0x22420ddc1bb07b5 0xcec2ae80ff13c2 0xacc18a84270432 0x146427b886c8433) (w 0x1fdc10c865687b7 0x30341a086d10fd2 0x288c36683db0dc2 0xfc435c825506be)) (q (w 0x1b345034219884e 0x13dc10c89b087b7 0x1ae460688ff07d6 0x1b3437082b3062a) (w 0x1b3427b899707b6 0x19c0ab421989e2 0x2fc23580aa80cf 0x1ac1188299082e)))))))) (q (q (q (q (q (q (w 0xd3428c86d2862b 0x8a6114815687b7 0x157c36f868d0a39 0x17dc2268e33082f) (w 0x22d46b98c290c46 0x109e326871b10e6 0x1a3426c83b70b81 0x14744f8838d0712)) (q (w 0x19342af83fd1202 0xe2437b43b78e36 0xc4cb890108d7 0x175e00185d68a3b) (w 0x127c1e083610319 0xbf2311c6310d0e 0x188c43c81ff0c2e 0x175c346868f0d22))) (q (q (w 0xedc7198d730e06 0x193438d8873084e 0x11ac28e8563116a 0x311a1dbc003132e) (w 0xede1db897b0006 0x3f5a213c1cd0dad 0x20ec1db89330ac6 0x11ae001899718ce)) (q (w 0x1a3423586411fad 0x20ec1db89330c9a 0x10ee184843a88d7 0x61c0c180951e71) (w 0x17342f189b08a3b 0xbd40f885208b9b 0x175e18082b3194e 0x21fc040806b0169)))) (q (q (q (w 0xbd408e811504de 0x1b942bc85d7175a 0x157415983670a42 0xc0c15987710606) (w 0xb8c3aa855d0ffa 0x364a30bc8290dd2 0x20d439680810042 0x1c8c09085470ace)) (q (w 0xc140dc841105ea 0x2d2311c39b0566 0x7c42c7c2650b1e 0x193c040872d0136) (w 0x48439188350826 0xacc50d82f5024e 0x25410346578736 0x158c56b81870462))) (q (q (w 0xbf41b486b98736 0x211c1cd88290566 0x15940a581768d9b 0x1b3409583688daf) (w 0x188c42386570602 0x185c54587f91e3e 0x20a40d4819d0362 0x4ac35488388c2f)) (q (w 0xbf232bc83f0c47 0xe6c32b870b0eca 0x185c41d82b30aae 0xc6c34e88468caf) (w 0xbe218dc83f05c6 0x10ac1038847060a 0xc6e159831b0732 0x133418282471895))))) (q (q (q (q (w 0x10ac1b38087108e 0x1c22123c2b314be 0x4457c816d0a1a 0x124c24e84350cc2) (w 0x21c60280b7053a 0x42330c043007a 0x1b3611084a5156e 0x2b0c05e84930021)) (q (w 0xcfc0a686cd0552 0x14843308ad10482 0xbf401e804303fa 0x20a4159831b048e) (w 0xc8a0a6c8230746 0x124c25280110afe 0x91e56180bd15f2 0x8c4135850d1cc5))) (q (q (w 0x1340b489f315f2 0x14b400680b3093a 0x1b0400840b3846e 0xaa413584771cc6) (w 0x21c0448af9118a 0x14b412380b3016e 0x104024803b0167 0x208c1d18829048f)) (q (w 0x63c0cc87f9029a 0x185c41d8657104a 0x21c02988cc8637 0x398a191c23506ce) (w 0x127471e86c10a9a 0x2d405b826b0926 0x9ac25282a884d7 0x9ae41480b5016e)))) (q (q (q (w 0x124c2a9865f08ed 0x13b42908e3d07f6 0x334296816b0a1e 0x22404088350196) (w 0x1ea135c82904d6 0x2df2154c83b09da 0x20ec13582a909b6 0x27c71e426b8646)) (q (w 0x398c154c6c115a2 0x14365be84810aa2 0x38a41548e511cc5 0x12e428688350196) (w 0xc6c391832304d6 0x20ec1d18829029a 0x1fe40c788230c2e 0x53632b88250332))) (q (q (w 0x90441a80cb067d 0x7c419184750cee 0x1d2425189d70bae 0x9ae18088230e46) (w 0x297c14a81cd0efd 0x9ac0fb806305ea 0x6643fc814d0602 0xacc32b8825031e)) (q (w 0x73433a414d9052 0x3982135c3030566 0x231c21b82a30eda 0x4542a480750fce) (w 0x9ac52f857905ea 0x157430b88290566 0x9ae0a6877d0606 0xaa6400819910fd)))))) (q (q (q (q (q (w 0xaa408a80df0f9d 0x1df42ae83a30a92 0x2212135c14d04d6 0x185c0c782a989e2) (w 0xaa218dc14d0aba 0x13c40a642a98aba 0xbd43d18d9e867f 0xc8c0358a5f175a)) (q (w 0x204446389630102 0x47408a833f10c2 0xc0c2ae88290566 0x9ac18d82a90332) (w 0x502154c617029a 0x1c54103803d01e6 0xc0c13582a90dfe 0x26c66f414d829a))) (q (q (w 0x155c1cd81870e16 0xb8c198884d1086 0x6840ca86e90566 0x1a74448426b829a) (w 0x222410383990822 0x132154c2b30ffe 0x15342a986930a5e 0x21d452f80870732)) (q (w 0x32218dc817032a 0xc6c296816f118a 0xbf452f8367010e 0x1ffc43a88170552) (w 0x5340ca82b304d6 0x21c296804c8553 0x21d4198ca5f0732 0x2ca19fc2b30ffe)))) (q (q (q (w 0xbf4433803d0086 0x205c43a82a9067e 0x6541d182b30ffe 0x21fa021c26b029a) (w 0x1d240fb841301c6 0x286c50082f90af2 0x9ac02183010e16 0x10e0a681950566)) (q (w 0x104438586b918b5 0x2044442839b1c46 0xacc0218861116a 0x6840ca81af0356) (w 0x40044bd4043829a 0xdca135c12b0167 0x2212154c72d0a42 0x109c396426b84d6))) (q (q (w 0x175c65382f503e2 0xcfe1cd82b30602 0x20043f3852d1119 0x335427f800a884f) (w 0x8862ab87190442 0xcc2c084490da9 0x197c15444758016 0x2e4c6e8868f08ea)) (q (w 0xaa607a80090aae 0x28c13b8ced00fd 0x840ef872d0c0a 0x3d400482df03b2) (w 0x11dc03783fa83b3 0x2dd403f8d1319da 0x76429080a304ee 0x1be00485570dda))))) (q (q (q (q (w 0x1cb4290808b17e1 0x3d4004806f1e66 0x88424882a90746 0x1eb431d406f8aae) (w 0x241f28d6908b6 0xc203fc08d01ea 0x1fc24e844900fa 0x13b404680f50c1a)) (q (w 0x2340b7836705a2 0xbbc037800b0066 0xcfc08582b3060a 0x109c110849101ea) (w 0x9ac2ab81270242 0x6ac0d781950086 0x1be1cd814d0266 0x6145e681630da9))) (q (q (w 0x9bc34787c30cee 0xbd43718d9f0c82 0xcfc21380f500de 0x155c1cd81270242) (w 0x654021826b0566 0x1be0a681ab035e 0x197c23b84ed07f5 0x14842a98493013e)) (q (w 0x38a40b5850f0d26 0x21fc51480cb019a 0x21d41238b7d10ea 0x17cc0f884a280ff) (w 0x14b403f8301046e 0x136c43a83a30566 0x10c135806f102e 0x53409981af032a)))) (q (q (w 0x4ac354885e80df 0x10c0378865109a 0x10e0a681950342 0xc0d0890510d9) (w 0x10c001862d0086 0x2c343218c7680df 0x1fc43b787d1006a 0x183c02f8baf0fea)) (q (w 0x2694276861f12ea 0x413f869f03da 0x32411f81570006 0xe6c66b85571276) (w 0x358566 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127008962437172),(1,2040039),(3,326708295090608247005702492863723866226821),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,6653432572926306143540192479879238),(13,8523224525002509590663),(18,990895282651873413),(20,39881403930750900836600231248417398917),(22,72845455315074671814230149),(23,17047003262),(25,1013431426018943109),(26,190834756708894597860427018741765078538824184381210649),(33,1148544361098125364),(38,8117351107838344265780),(40,136901614182452),(41,846763051743076492),(42,99136086609449551411879943),(43,10330505473188882989061),(44,136904230830166),(51,84121834545192),(55,77076917031140661492457524),(59,7181353014),(60,139653413339200),(62,900812294652559497),(66,8707854109071897665669),(72,108313439240333),(73,8523364137141049639047),(75,1080973871396167761),(82,62266801009150399167463567),(83,113260906021007),(84,8707908163813708087502),(89,126458871332960),(92,7084378487251285475380),(100,1080950232232017972),(103,66799645494767073151221893),(109,9335083923479846879284),(110,9150292209824074612856),(111,84122639949876),(113,86321663205428),(115,10000425012),(116,117658012811350),(117,55617007907890002828402740),(119,84122639835188),(121,10268876852),(122,86321663090740),(124,1139543211641413805),(125,10000310324),(126,5756068780064155664437),(128,14647012049144898576388),(129,7932964730244871258176),(133,1148557008301383839),(136,12617996332615961337863),(141,1116980129031184504),(152,963870386419851397),(154,1121502421094473780),(159,963856088674517017),(165,121509860581509),(167,968376734893375635),(168,8449478085502699847732),(169,77078282306397989200248994),(171,1376296),(174,8892262976071775912072),(176,136902150586440),(178,16175112393),(186,5172559206024668032593786094993436),(187,67405731727066671241920652),(198,123155906789520),(210,138552827412601),(217,4612122919274396909628),(218,995397782834733202),(219,138554573168781),(220,1121500773101920308),(221,126455112474729),(223,7932969247040450379935),(224,127558718431395),(226,11363464594522804396052),(229,963854438668697652),(230,95119098552372),(233,92919806599220),(234,125905154768936),(237,8449478081654073696308),(238,83570937225240),(239,125905155432500),(240,774711505958502453),(241,1026915284316102709),(242,1026915284316102788),(243,89464975092337560468619289),(244,1026915284114505781),(247,9408879933364500881543),(249,76776124679019517407633460),(256,10268639318),(258,819750800968704134),(259,1035923583082487942),(261,5172564143275981133106339327909940),(262,547226323740560419559297925260),(266,136354811420792),(267,66497856770734981546819697),(268,12953264180),(269,77380661420844620061180066),(270,140754468184116),(275,9335092916379678318617),(276,8560118003803140194344),(278,633883637795502617563283824790),(279,31435650370187261385031688),(281,4612194980714175078429),(283,10537312308),(285,126457260597391),(286,8117414155483543019572),(287,1040435979809529908),(288,102266259734690),(290,1711436584655921197),(295,136353804124263),(298,106115556941876),(299,139648178266136),(300,623994324093756124719643525173),(303,8154442778558623580184),(307,105016045478050),(308,62871743390167550533894278),(310,1148557009375518910),(312,9408961006403191062580),(318,111225787599515054718165033),(321,123615026459538941398024208),(322,9408708775686329204889),(327,8449599685440142737517),(328,72543482146128639558713396),(339,107599010140683813456879657),(341,72845455400660107969831048),(342,1008923970047057945),(343,9408807857625299656851),(344,9408979025199075967028),(345,12282388532),(346,12550823988),(347,12013690932),(351,517249969199440316075822910370519823327278),(352,58337423106472138188800052),(358,77078356057357582922604706),(359,139652406165600),(361,711654507393810457),(362,990910129280098437),(363,623988277804234892915739033653),(364,846777896962129972),(365,846777896961998900),(366,828760198978109492),(367,846774597487591476),(368,846777896022474804),(370,69217939977452939333476404),(371,1153061707440677054),(372,9408979015306289889439),(373,1135012667535925273),(376,8191322751510859112615),(383,106115288719412),(384,101717107875892),(385,101717107744820),(386,136901614297140),(391,9445881510652964102334),(392,77380661164109753077604404),(393,106115288604724),(394,477897147035715376582063341701),(395,846777896961876020),(396,9408965491310919409814),(397,42373706459984005556040425360922673177),(398,106115288473640),(399,1139516819134095493),(400,833250051756654632),(401,52291871576608168582717492),(402,507612242114533902785096851569),(403,9150418326557834805301),(405,9150449853404493840437),(406,279807093712908614959100010513),(407,9408879922918737567889),(408,631417429160377747049467224116),(409,999917328065290387),(410,1153061709319733421),(411,1153061707239088283),(412,1139548160517578940),(413,1148524020133707828),(414,8523395679382683246727),(418,9408771827179013193873),(420,4888617847950515984628706677211270),(423,117658348363806),(425,9408839372927086575761),(426,1148524020670759033),(427,869295345343258793),(428,1139537709519003701),(429,106115557072948),(430,69520614221783755847344273),(431,139101174472756),(435,103915459944500),(436,117657945710616),(437,139100905775156),(439,139103321989303),(440,1117015863360159769),(441,6936777507566152359988),(442,64987363763652033661509765),(443,5172611198598000137694654288142388),(444,136904230830135),(446,117661166936136),(447,8855513638850856026253),(448,477898356109135971996419629198),(449,1148524020670759074),(458,8191210155471250104462),(463,42373828151974209093470763408252084276),(464,8449613206687204286623),(467,1116978479696379969),(468,7674561686727914750087),(470,923341288241266833),(471,8191322758109539328135),(472,9150589484786903531640),(473,1148535560240545856),(475,9408924972110694588512),(476,594270765464190063395082387588),(479,3732404118460760474107254697328692),(482,77380587498735597725876386),(483,66525352976425),(484,1335449),(485,17047404665),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(490,76775645059159007155069068),(491,963857185367072791),(492,1787970838340345860),(493,14020088505352818434077),(494,1116971880478941209),(495,76473450484242045186842676),(496,9408879910273146044591),(499,563009331411722276),(501,8523265057949247488175),(507,1116978477548707865),(508,1148557007093506231),(509,126457260597399),(511,9445746396615620681873),(512,846825948168123464490605592598),(514,963883583378350214),(515,1035941177416278150),(516,824242854582845526),(517,9408965510002818662575),(519,14161658060),(520,1121500773102043188),(521,828757449729155124),(523,77077913376038259464462529),(524,136352327458880),(525,77077544251975361669415054),(526,1843255),(528,131956026753228),(529,8117454704923425013893),(530,1148557009375166637),(532,77077913330981368912666781),(533,860288144343244824),(534,136903559995478),(536,923326993851793540),(538,1080987620459790493),(539,932334193106534532),(540,963856088674517057),(541,7932969250889076621465),(542,986377388634980484),(543,39881302521181483182778977934707425413),(544,9445881522747994726607),(546,16710811720),(549,126456051998822),(551,981897982155620454),(552,1139536063473451095),(553,9408978994412817670317),(555,77078356138415229255475362),(558,13577312604388730724423),(559,13577312604388730724400),(560,623986464415239727803475075113),(561,1139543210634780829),(562,8412152194057900466201),(564,6936691930377072246836),(565,631422266339593923933139828832),(566,77078245336349749439611014),(572,9335169477575558488117),(573,62645041934840539475104434952243642416),(575,614076294861622585172696399924),(576,8301958157964865077381),(577,15101247543),(579,99135754568056224505733137),(581,1031425481684066356),(582,139104328851662),(587,14362001463),(596,77078356133924824908570786),(597,77380661335251488196714671),(598,96718677764131257546350633),(602,1139531116677685405),(606,846777897297674292),(608,4464440867097980248089),(610,76473413554704757569085597),(614,1121499673590530100),(618,64987548226606215304986790),(619,14429741176),(626,89464347903039054343864345),(629,999903582089371783),(637,1139534415145738326),(641,6789226065278165745716),(642,1080987068757377136),(644,9335137974920974426269),(645,1004404982089474194),(653,262472305979671133941301526556),(654,5030587284512900177438913567162488),(655,30528070408617470172774420),(656,851275997957562420),(659,9445872513898667016349),(668,76473450412166856949645469),(669,7932924208295196221575),(671,8892262985418564313228),(673,139654620971032),(675,1121496923536261172),(676,100616656429108),(677,846777894210412596),(682,111229993457177056246308912),(686,1148518520964980788),(691,828760199582089268),(692,9408807865323961442454),(693,614075085788296564800222068788),(695,8892253977669553758348),(706,15436906723),(707,828762948495392820),(708,8449437545956878884916),(709,8191322748762079879322),(710,968361341596360756),(711,310368094486501170988467951046497781514292),(712,107599010140684363212816420),(713,702645114753835061),(714,963836297465217053),(715,9371774752391269875764),(717,8449626711987856973876),(718,8449478081103243952180),(726,72846082535910471099473972),(727,68916889186249586003648564),(728,500950148459655933253254766961217501470737),(729,619042261483807790925434208406),(730,1139516820879081524),(731,5172633488774476053746941877870742),(735,9408884439713444389047),(739,963857187447775257),(740,990910128676118580),(741,1080990367828877417),(742,1117019159009239113),(744,1121513967912951894),(745,9408979005958293233750),(747,7010614028955859263540),(748,869298094457782324),(749,68916889231292180689297460),(750,69823509791008055605403712),(758,968380035038961716),(759,1040457422434017446),(761,6789203555527171481652),(762,111225344837137533896089641),(764,544759510679549846363074371724),(765,564567155771016736374351102004),(767,7564070381167729320071),(768,7121271964953813876788),(770,564557483995452874225209212980),(771,16710696984),(772,71939609694265668510605484),(776,58337460022479383659036822),(777,9408924951217289052212),(778,500914421643819640010504582637496452988972),(780,100615985537171),(781,12987016787982040137801),(784,8449437548707335872564),(785,6752224486891465793560),(786,9187347846801478688820),(789,1022420481855356980),(790,136353804386328),(797,1135039063399366828),(798,111225787599531549271654441),(799,7121267465752568578100),(800,9408965508355497320607),(802,140202430685341),(804,126039814817694329013182484),(805,13503584176538181550126),(807,8449437545957482864692),(817,1144046262788145326),(818,1144045712428351662),(822,80273342496881),(825,66498668580611456309968948),(827,1130506872912248884),(828,1121496923536334900),(829,631422264347052794260856381492),(830,1148550411634614491),(831,9445746396065931976861),(832,5192928283519848188376467065110690),(833,1387177408666705940),(836,7932964725840985636894),(844,1148542163887808564),(857,32071479521656860587651390155357560972),(858,896305396288897076),(859,139652339056761),(866,8560329705974398378119),(867,1148554809747972148),(875,631416823516759219379238961285),(876,1153060608667033757),(877,77075920911479125554020514),(878,99136086636478846428848196),(882,140200551833772),(885,9150553421901131186296),(888,77378373754329416970027165),(890,16644489343),(891,123157517115488),(892,9408852909568586023105),(903,13577884560991651110985),(911,131948912115776),(912,136352931709028),(913,5608481308422950846488),(916,1387177408263856153),(917,1040432130579152948),(918,77075441242078467832651828),(919,1148557009375387855),(923,4612122919274464018492),(925,8892344059559316570164),(927,1135012671898640540),(928,1787965337157812228),(929,277330607695589446404731625488),(930,1823994134176776196),(931,77078355922212204396666904),(933,126454038732824),(934,1148548761762881695),(935,3547445),(936,864791190523265049),(937,72845898136035275568423052),(939,37783101282031963524636692),(940,3514649),(941,3547417),(943,569519521387309359252769267859),(944,619038332069011620116506787893),(945,101166008926236),(947,5756068781163868618805),(948,986375740105851020),(949,9445818464106941358256),(951,3547433),(953,1783483730447679532),(954,1819512527466643500),(955,5608467797629438009409),(956,1126024165750923316),(960,75262753538477518205648948),(962,89464347903039054343880729),(963,1080995317645107374),(964,9335065897534787518516),(965,3547457),(966,7896030709700805820502),(967,828762947891413044),(968,8117414164280441520273),(969,131955757621360),(970,1144000075715584025),(971,103366442246196),(972,13614165544744260255752),(973,3481929),(974,89464679944432381115809817),(976,80273342496875),(978,14610298737421724516418),(980,1026900988382969956),(981,1148524020133584948),(984,1153051809688305837),(985,963859941059395735),(986,900800198816596040),(988,1085494519158989007),(989,257520848090887012944982867976),(990,3514721),(991,864771401797632064),(992,3416421),(994,77077913299456171521073309),(995,100616321048628),(998,8855153314043402436740),(999,7084373967158983688244),(1000,3481969),(1001,8892344049661161619596),(1003,1134987379439861884),(1005,6014296167251048366201),(1006,77380144655275689210273949),(1010,1143994578694602878),(1011,131951194325124),(1013,37783101322569309785497660),(1014,1085494519158644788),(1017,9150553435095270719608),(1019,3383639),(1024,657604719426961424),(1025,131956228079773),(1026,5172608729671458850694393765396642),(1029,8523251547150365327510),(1035,86871082803225),(1036,89464347812963213304201221),(1043,77078282130749906077515828),(1044,1335320),(1046,8892267487368790024334),(1049,9408789837729701814422),(1050,684627416702812184),(1056,105563720646681),(1063,89467041307831544928583705),(1064,69822587354720235020370070),(1065,9482747967854621810774),(1066,1148541614736023735),(1069,963850593599782998),(1076,1711436585125765173),(1081,1153061708313092311),(1083,117658012614742),(1084,77077359874610465344946338),(1087,711649014467035166),(1093,136354878636152),(1094,9408924968811890991249),(1099,7674561691126296838279),(1101,69822218027972258880102425),(1102,1878104956851855461),(1103,812155164623856634980152320021),(1104,5172559195142712139902418035023924),(1106,114856402490096809503858748),(1107,819735405523927094),(1108,633894519456098771227909783725),(1109,99136086532888357612363801),(1110,139654083846256),(1111,923346238124040346),(1113,7932955736241568268423),(1115,77380661164109754017267869),(1116,77378373727311666691154065),(1117,139654621478998),(1118,631419242253896213419093295156),(1119,633901773527669423098173825172),(1120,9335178530957926088861),(1121,990878239416164413),(1123,1008886589873487968),(1124,614076596539625614927100575760),(1128,633902377990552206066352316566),(1130,9408825870374541697174),(1131,58337054081510423905058956),(1132,126458870571104),(1133,140204713058509),(1134,7647062701014435656743972065583121),(1135,963870386418819095),(1137,14362337366),(1140,7121298999747529793681),(1141,77077913200375332196516015),(1143,136903560446038),(1144,117659958968406),(1145,1031445275376517253),(1146,631421963886624947013768462493),(1147,9408978994412817670306),(1149,5172586445540940328912192267370548),(1151,869298643609600052),(1152,9408924972110560370878),(1154,117658214146076),(1155,9408970012505484394658),(1156,9408852910117939150934),(1157,968375087236694163),(1158,9408839391622005768371),(1160,136902083346496),(1161,1387164214124421140),(1174,1387212595857367081),(1181,77077913371531361771774111),(1193,1878056573977665577),(1194,1117012568181407864),(1195,1878060425221546020),(1198,1116972980930379896),(1199,1148557009375428796),(1200,9150409303414520447096),(1201,86321931657268),(1202,238048294379556),(1208,9408924972110761615519),(1230,136902084051008),(1231,14362632313),(1232,77078356052819889910890526),(1233,1080989268317249641),(1235,1148557009375469775),(1237,1035908187637710969),(1241,138553901154425),(1243,1387177408263987241),(1244,206716306792489),(1246,136351656640599),(1247,819735405523927161),(1248,67704494910301063121977368),(1257,1080969471202172953),(1259,855785096552300596),(1261,779213455781740692),(1266,2810185),(1268,3416445),(1270,131401304367238),(1271,1071984270166614182),(1273,66498963570875804693971084),(1274,9408965504507206820030),(1276,138555109851260),(1277,981885336094474395),(1279,9408708759741464232078),(1280,101167352012950),(1281,869299742987010207),(1284,8053653528),(1286,8892371100950639263949),(1287,9335137989766461898914),(1289,111225640025578959729721392),(1290,77077913376038257987870882),(1291,9445881521099398504638),(1292,9408668240539762811030),(1293,9408668240540568117398),(1294,833201119059836952),(1296,136354877866071),(1301,990895282786115731),(1302,1031445274437066899),(1304,9445872508951536042172),(1305,66498963570875804693921925),(1306,9408708772936409096342),(1309,16644882519),(1315,9408924951217289167007),(1316,855785096552300691),(1317,5030631864864080937448332884230327),(1318,139654620708951),(1320,105015844151461),(1321,4464621028124498665492),(1322,7674638255618497020039),(1323,1387177409069359124),(1327,1148522920622260386),(1328,120959433859220),(1330,4888610422728648514998616997470353),(1332,950360688727212182),(1333,4462608014786254088084278891085960),(1334,101166009729078),(1336,131951932645510),(1337,563000534983155732),(1338,563003283292266521),(1340,1711436584387518493),(1341,89464237222577360865640473),(1343,544751954487240799467821211788),(1344,4612194980714644938793),(1346,9408979020803647176866),(1348,9408668240539762811033),(1349,86871619936321),(1350,1130507421997170850),(1351,3449161),(1354,126458199769116),(1357,986391683158745236),(1358,3914975527847423274356054047203469),(1360,115461875015701),(1361,262474118076966323544475885574),(1362,136899399245848),(1363,1080982120351064196),(1364,7121303503895436451997),(1365,229256563753020),(1367,549703714644382320567417708686),(1368,9408708772937214402710),(1369,11990861078954968186946),(1372,1139514621251829917),(1375,1126024165750956215),(1376,89464348029142593159110694),(1380,77380144655275690619584669),(1383,9408884439714383716527),(1384,1148555905367113890),(1385,1144046262788145343),(1386,963875879883816985),(1387,549710363957796167558068674705),(1388,15436791929),(1390,137454121574547),(1392,7121271975400583823510),(1393,77077802650515278864507046),(1394,1044961022799282309),(1400,3514697),(1401,9408839379524156366998),(1402,1144019866924883993),(1404,1148541615004549255),(1406,402911604467305548626650698080924291088388),(1407,15975348768584749072392),(1408,855785096552194183),(1409,77077913330981370321977396),(1410,6789226065278367072392),(1411,99136086609449551411879944),(1412,99136086609449551411879961),(1413,15100485704),(1417,99136086640987943144570948),(1418,126457259958344),(1421,106115154288692),(1423,9150485859658302169097),(1426,126458199482470),(1427,125358687854692),(1429,7379454324941129851014),(1432,67404108413587084887031944),(1434,8117414155484079988869),(1435,4868332964281059952613237246247048),(1440,105563586043929),(1442,7895909108658213396501),(1446,1153061709319880894),(1451,103669558433004410817028104),(1453,828746454008922135),(1454,594278926303840326245927731336),(1458,124258908332187),(1460,1080950779504500761),(1461,136353804181624),(1464,631424382291869182459486142654),(1465,1139543212379906212),(1466,1148531716178305178),(1468,1044962122512515238),(1470,963857191877664901),(1471,8117414164280441471121),(1472,631419243840446821342454792354),(1477,1148550411634647238),(1478,900799093062967305),(1479,8523224525002106986646),(1480,869298643609600157),(1482,1148522920622260288),(1483,990895282651799685),(1491,139654621479032),(1492,77378373727311667630719133),(1496,1116972980930379863),(1497,77378373745326614956466321),(1498,9408807852129016660127),(1502,75564874335441879278280861),(1503,9408708773487305965734),(1505,626464157218722869561510830228),(1506,139648580919326),(1510,108312969494662),(1511,1843224),(1512,77380661366797577248817318),(1516,1085494519158849702),(1518,1044962121505898659),(1519,8818399452329718177942),(1522,549700692145365843257385468049),(1532,8117414159882394960005),(1537,99136086609449551411879953),(1538,792725353370058887),(1539,9408884439712303341743),(1540,118207298977924),(1541,14362787961),(1547,1153061708312854707),(1549,17047683159),(1551,1080973869852729385),(1552,9408965504507206557855),(1553,8560329705973458854023),(1554,125355601207437),(1555,77075810226508334890238102),(1558,136353804124215),(1562,77075773310498890396647488),(1563,16644751542),(1567,279807093712985176152765308945),(1570,139653010104416),(1571,136354475016279),(1572,8228216230858358964254),(1576,139654620708919),(1577,99136086640987943144554504),(1578,1121476580557750358),(1581,136354475982944),(1582,869296994543485073),(1583,1139540462862303411),(1586,1143994578694602873),(1587,123159664599136),(1589,9150454357554480742416),(1591,80273342496889),(1593,1148557008100139191),(1594,76775645027646455489872070),(1595,1148548762098712766),(1596,1117018059497611305),(1597,869299739899117598),(1601,5030587284512900145911517152313464),(1602,8191322758108935544991),(1603,1026918033095172228),(1604,136354877923448),(1605,17047142521),(1606,139652406165576),(1607,139648446701596),(1608,1148557007630377119),(1613,126456723087424),(1614,136353871233096),(1615,9150589481488032718968),(1618,999917328065290399),(1624,6383334645262242160775),(1627,8228216236355917185054),(1628,1387177408666705956),(1630,136351656697976),(1631,5111781310923520682971924176232624),(1632,54503459566394956265015547319466401817),(1633,138550679928953),(1634,9408924967160811716770),(1635,9298163434072474353694),(1638,9408852908468268966047),(1641,122060220711062),(1643,8523251546600273862791),(1644,1157494381789184064),(1645,136355548889175),(1649,120960709066900),(1651,99135754491495030974652441),(1653,1116979579208007745),(1655,8523251546600273993878),(1656,1148555359034024095),(1658,76473265944715673285705885),(1659,8301967182757513912470),(1661,136354877866039),(1664,8781690634858913194150),(1666,1139547059999326328),(1667,9445818439365111021713),(1669,927837191354343567),(1673,1013429776952729733),(1676,8228216240753963761694),(1677,9408807852679108116639),(1679,111225787599528250737033264),(1682,1085473625552068770),(1683,69219342092158518741409940),(1686,1116998268757467161),(1695,8117490733720443977873),(1699,8892267488468435869836),(1702,8523224525002509770911),(1704,936845489248256133),(1705,6493970066010503446663),(1714,122608969900183),(1715,981886983952621719),(1716,124809335308436),(1719,8191250689517163823239),(1721,9408924972108614082722),(1725,8191286718314182787217),(1726,8053768216),(1731,77078356138428975969394850),(1733,7895895594564756512854),(1740,16710811672),(1744,77378373727300121617735825),(1745,140204712665245),(1751,633902377326298265033976938658),(1752,58337681405932864185581713),(1757,594274090083926928477748560008),(1758,1126026915805282482),(1759,4612194980714980483113),(1760,126454038454296),(1763,9445881516150320775343),(1764,139653412798551),(1767,9408884439714182586569),(1774,8301967182756440096913),(1776,1153060609606557853),(1778,1035908187637710935),(1786,1387144422915022873),(1787,1153045214564843677),(1788,9445881521098123124919),(1791,1157564208629350464),(1793,111225344864159681416273961),(1795,8892253978219175354504),(1801,1148557009375502556),(1808,1144001175227211801),(1809,9408663734191356371094),(1812,8301958157414907936913),(1813,1144046262788145329),(1815,111225344864159682557190192),(1817,1008926177124515936),(1821,206716307120201),(1822,981897982155882520),(1825,77380661434355418943291554),(1827,100065759666200),(1830,131957436235919),(1833,17047535737),(1835,7933050317332106633369),(1841,77078245444448234050519202),(1847,13577880060690827116624),(1849,1144037459110666265),(1851,1130507972356915350),(1853,131957302001805),(1854,127008962584740),(1855,138003474841748),(1856,9150598493085333971064),(1858,1148557009173881015),(1859,1085497268072390852),(1860,932341889620869256),(1861,7932928714643804045465),(1869,828748653367836808),(1873,111225344855152482161532969),(1876,1135026966690889852),(1888,1148522919883980959),(1889,59243416400319521383055493),(1891,5132068672287477190466748827205777),(1892,539804123523457941504101761078),(1894,1035913686403563617),(1895,684626312559845400),(1897,626464157218677831915835392145),(1898,860288145685758111),(1906,69823804974946434722029711),(1907,126456722808896),(1908,869299743725289634),(1910,1116971880478679065),(1914,8264965591174996852832),(1917,549700692219197857197899096214),(1920,631425893485965129096285642909),(1921,9150409306713055330424),(1923,76775645027646455489609894),(1931,9150301217023463555192),(1933,9150598491985956544632),(1934,9150598490336890331256),(1935,85772108308545),(1936,9408956492908697215096),(1937,77380587539282836839481501),(1941,9482747976646218530880),(1942,62568921720526025079791752),(1947,631424986754742959875395149974),(1953,1116971880478400537),(1956,15436529751),(1964,7637857366808550580360),(1970,864777996383813657),(1971,1148557007965921437),(1972,1153061709319626942),(1974,1080995317645164711),(1975,8523301086194899755143),(1976,77078356138431724748464290),(1978,9150666049822886010953),(1991,1085495618804056136),(1993,5030582337589516297595148469174392),(1994,77078356138405333248000157),(1995,1008892084880941081),(1996,1116998268758007833),(1997,67102135271651103913197710),(1998,5030582332148280126112698943594616),(1999,75566055071188231870718099),(2002,8523413689382341042342),(2004,8523220018653901873302),(2007,71334740861516989099909265),(2009,74959046177398833338679416),(2016,1153060608063275196),(2018,139651466641528),(2019,139653077254264),(2020,9408978994411071586332),(2022,136352931709024),(2027,1008893184392568857),(2028,1116979577060335641),(2029,77078356093389128183595165),(2031,1008928926440464542),(2033,9372026963314640625769),(2035,125908712800453),(2036,633901773564576422044139577501),(2038,819742000110026777),(2039,8855337975369738035254),(2040,1044961022799651021),(2047,71939646596776410226475208),(2048,126458870366295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b40268e7f1841 0xe7c0408d130052 0x3c2ab881b0053 0x335c064803500ff) (w 0x24ec1cd823f0566 0x207a01ac3a30aae 0x22e00785570052 0xc03f8c790069)) (q (w 0x32404581570002 0xe6c11f82b319ae 0xe8c08585571276 0xd4014880e806b) (w 0x1bc064862d0356 0x24ec11f800f0fce 0xe6c66b812b0242 0xe8c15981190aae))) (q (q (w 0x2242014c0430006 0x10c0018195069e 0x10c001862d0052 0x15cc2bd8336806b) (w 0x9c2fd81670482 0x1f9c07585210826 0xc0c00d896307c2 0x4159800f006a)) (q (w 0x8d410d40358086 0x30940b386771ace 0x258c1f080eb0a42 0x415983030792) (w 0x23c24d875280ff 0x359c57c88af0a5e 0x297c1c9870106ce 0x1242e08bd10d1a)))) (q (q (q (w 0x1fc3d9812f008e 0xd4326867d0e32 0x17ca01ac0290086 0xc041f0807f801e) (w 0xd602182b3006a 0x297c29089db05c1 0xb82045c2ed0732 0xf842908053184a)) (q (w 0x30c45e80010566 0x107c30740538026 0x1c1c0a985bb0e32 0x4c001870918ee) (w 0x21047678824813f 0x15342a980151c52 0xd9c290865b013e 0x22c02982ef0c0a))) (q (q (w 0x30c08a80cb117a 0xe8c15980350026 0x4e01480430002 0xd60d0818f1049) (w 0x14e01a82d31045 0x4e014801309e2 0x17ec2a5857d1b75 0xf846d785210e32)) (q (w 0x20445e80010566 0x196436187088117 0x8f40b38033036a 0xff421040338102) (w 0x1c1c36081530e32 0xcc290865b0e12 0xc8c019c08b05de 0x1c8c3fc84810856))))) (q (q (q (q (w 0x6644148847106a 0x10c00183a3032a 0xd409681250aa2 0xa4009811f00a6) (w 0xc8c52f8032806b 0x21fc40b80f50902 0x14c01a882510ea 0x47c2a88125025a)) (q (w 0x10c1d180290026 0x22140ca883a8027 0x47c09580299516 0xc0d78c5a8067) (w 0x18b402180130066 0x4c01980430006 0xf241f085f2806b 0x10c15980350606))) (q (q (w 0x6a40ce884c806b 0x27040c788608117 0xb8c099855d0116 0x27e01a80130dd2) (w 0x28e78f8f971075 0x4e0098035013e 0xd605184db00dd 0x3240a183730fcd)) (q (w 0x24ec0c18efb0a42 0x3ea47118557037a 0x1be159839b19ae 0x90411e814910fd) (w 0x14b40b5816f010e 0x80c0ff80c90a42 0xcc417e409f90ea 0x21d440b82b3013e)))) (q (q (q (w 0x10c0ca801300de 0xc6c6778520813f 0x14b42768df70b5e 0x21d404f8719094a) (w 0x41598195102e 0x10c009806f0e56 0x14b427685ae80df 0x10ac17e81ff0a42)) (q (w 0xacc0378829108e 0x4c39580010006 0x2282037c0350086 0x6c43fc834504be) (w 0x23540ac883b0e46 0x3d41d6409f8052 0x21c7198469118e 0x6ac0d78811068a))) (q (q (w 0x6f43968521013e 0x335c7d48e2311aa 0xd403780290736 0xd602180130566) (w 0x1be18189630171 0xe8c00987cf0069 0x5c0c7887e813f 0x1bc04f80ef01be)) (q (w 0xd42ae83030036 0xe8c15980430026 0x67427b89968027 0x13dc448401b89e2) (w 0x311200dc1190036 0x13c400d8013033a 0x47c08c801b069e 0x3cc18180130b2e)))))) (q (q (q (q (q (w 0x4c0ca82568037 0x4c5e240358036 0xf41d44035806a 0x2d45c6820e8087) (w 0xf3c3f180270ede 0x9bc13284c90d62 0x13b40dd8b2b03d6 0x175c17a8bcd02ae)) (q (w 0x35341cb81c3024e 0x186416e850305b6 0x14b411b87630be6 0x6c00982b304ae) (w 0x2042037c03502b2 0x20ea04fc7f9035e 0x17ca065c1ab0362 0x33645a82b30b0e))) (q (q (w 0x17cc2a4809b0b1d 0x104c0408ed505ea 0x3bd407a80df8b12 0x22d415980cd01d7) (w 0x32c04f8257035e 0x6c009806f0052 0x13345288c0480df 0x38c2908087118e)) (q (w 0x161c76a839101ea 0x265c208859705f2 0x1332066c2b3116a 0x21c6588c05190e) (w 0x3d439185210c42 0x165c17c85871daa 0x6bc41488470822 0x56400982b3019a)))) (q (q (q (w 0x32c04f802900de 0x37c41a40cd8036 0x56415988290e46 0x6bc45a80ea81bf) (w 0x334093812101be 0xacc01480cb013e 0x10d421f409f8036 0x1f4c249849d0942)) (q (w 0x26c07a80811aa2 0x1f9c27c83488197 0x7c413280cb1e06 0xbd404d8121024e) (w 0x17ca065c2b3072e 0x32e065800f0566 0x222400986a31129 0x32c67581950006))) (q (q (w 0x33600d806f013e 0x3344258aa519d5 0x6c037809f0196 0x188c412409f8026) (w 0x1fe40018199107e 0x27c037801b108e 0xc35188148197 0x32c0d5881d1042)) (q (w 0x1be0378013013e 0x1bc00982370b2d 0x1bc0d08c8e80df 0x136c482409f8026) (w 0x27c12b40cb8342 0x28a04fc01b0026 0x1bc04f83a709de 0x32c051406f8036))))) (q (q (q (q (w 0x6c0378305074e 0x6c00983a704ae 0x150a04fc06f060a 0x4c00d806f060a) (w 0x14c431783de8197 0x8dc06d81f2819b 0x4c1d182b3019a 0x18cc19c40cd813e)) (q (w 0x33dc0fe84211cee 0xdac11b8a9b1786 0x7cc76a81270a62 0x5ac01387cc81b7) (w 0xdac064878908fe 0x872064c0db0a62 0xe8c06680c90e4a 0xc14180801b0026))) (q (q (w 0x326007809f00de 0x14745f283670479 0x8f4021895c819b 0x3a040448d470a42) (w 0xbf46ee8f1b019a 0x5b2021c4a50566 0x20b429f81791e36 0x3b542908087053a)) (q (w 0x10a066c4a5072e 0x10e066823d1e06 0x26c3e980891d01 0x36e252852114ca) (w 0x27478183950059 0x14bc78d8e811bba 0x38c0b5402d894a 0x36c01680430286)))) (q (q (q (w 0x602016c81d019a 0x132021c18505da 0x23e1cb8ed5011e 0xc1400983cb0059) (w 0x32c0d5809f00de 0x1a6c465402d89b6 0xc14009802d11a6 0x99417e402d80de)) (q (w 0x1340bb817b0176 0x10840448e29011e 0x3c15985810cfe 0x27c29683ff046e) (w 0xe8c00980c90e6a 0x136016806f060a 0x51c2a780950085 0x127421f84210fce))) (q (q (w 0x186427683ff009a 0x1cd404f852d046e 0x3240378305005a 0x2082016c3a30026) (w 0x4c016881d0d36 0x32c0d5806f060a 0x265c0098c44805b 0x6bc0378305005a)) (q (w 0xd467540138196 0x6c03783050026 0x6e34e88888027 0x229a016c3c71289) (w 0x379201ac36f083a 0x13646580438006 0x135a037c04310b5 0x267c026408f8fb6))))))) (q (q (q (q (q (q (w 0x231a026c08f10b6 0x5c3eb80350346 0x3194047c7d71b46 0x11441ab88a6813f) (w 0x137c348885b0d4e 0xd946f08a0f1462 0x1f943f387270a6e 0x25540b0840d011e)) (q (w 0x10c421b843d013e 0x23e3eb866d009a 0x231c04781a3002d 0x216a01ac7d7006a) (w 0x13dc4ae869f09c2 0x10dc01a8e3d011f 0xd60268431087a 0x216c34f84f712a9))) (q (q (w 0x10c421e843709c2 0x1aa4227409f809a 0x10c421b843d0d3e 0x27c3bb404d809a) (w 0xd43df84db118e 0x125a01ac04d10b6 0xc795404d8d5a 0x3260998226813f)) (q (w 0x1e32065c5511211 0x119c1d840cd8256 0x37e2178a0c81b7 0x23aa071c49f0555) (w 0xe3420540eb871a 0x42e15982c081df 0x1842097c4b70ebd 0x173c2fa41499402)))) (q (q (q (w 0x54e0028314829b 0x33a0b0c0031495 0x2aa454e40cf8102 0x5ae0018b7082cf) (w 0xdda0bbc0f70dad 0x2a3433b40098012 0x55a0bcc6910ace 0xa540ab417b8526)) (q (w 0x63e14b81568303 0x55a0ccc1cf02ad 0xa1c0ab41a1839a 0x6ee14f8156836b) (w 0x55a0dec2a102ad 0x17c40ab41cd8c06 0x7662fb8156839f 0x55a0f6c5fd02ad))) (q (q (w 0xc4c0ab41f3860e 0x876151815683fb 0x55a110c28b02ad 0x1d40ab42278512) (w 0x1c6038815680eb 0x55a036c06d02ad 0x1a40ab406380c6 0x74e0e9815680d3)) (q (w 0x55a11ec30d02ad 0x7c40ab423f8602 0x7d60fa815683e3 0x55a0fdc1fb02ad) (w 0x7440ab41f983f2 0x75e0eb815683a3 0x55a039c07302ad 0x7dc0ab421f843e))))) (q (q (q (q (w 0x146028815683ef 0x55a112c22502ad 0x8ac0ab42238446 0x816104820482af) (w 0x792103c209040d 0x8240f041e58412 0x78e10481e283c3 0xca203ec20900f9)) (q (w 0x824307422b8412 0x97e104860a848f 0xcaa03dc20900f5 0x824193426b8412) (w 0x9be33385b08413 0xf343f38b8b18c9 0xa260b287b4850f 0x2572143c2871355))) (q (q (w 0x782143c28709be 0x94e2cf85a304a6 0x16f2145c1bd02ad 0x305c17a429383f2) (w 0xa5e18e88b6852b 0xa7e5558aa10595 0x177c2f482890f51 0x70c45242898fce)) (q (w 0x16e214fc9e9053e 0x1f9c326800f079a 0xbea150c7e507a2 0xa8e1c381f903e6) (w 0xa1e3d4800f050d 0x84c10782450e85 0x84c09b89128427 0x1dbc3a789e91972)))) (q (q (q (w 0x72435887e30fb2 0xd433687a10512 0x20d40d684df12ba 0x2e4209bc287011e) (w 0x29b417d83bb03e2 0xb8c0f9812b070e 0x200415289bf048b 0x65c43f87e7035a)) (q (w 0x1efc09b8a75002e 0x20d426f895d006a 0x7641504017811e 0x6bc00b40358fce) (w 0x231a00bc08f106a 0x1bc00bc01709b6 0x5e00b885b1762 0x2572037c1f30785))) (q (q (w 0x10e4ae8c550086 0xf441498bdd0799 0x23e3f381d91812 0x302209bcc6f0085) (w 0x86010821f1216 0x3ba210fc1f30515 0x7cc11482f50332 0xa2611e8e8a850f)) (q (w 0x28d455886910b6d 0x3174192428b9cae 0x2bcc0ff80a71722 0xa861cd8569030e) (w 0x6fc34b8cc11909 0x51c2b48ea90542 0x21bc3f0858b15e2 0xa2c42481a30d62)))))) (q (q (q (q (q (w 0x23442f2871d1332 0x273446789011392 0x1ba4663839b0006 0xd94293417182e2) (w 0x13dc41f428b8d7a 0x88412042a18006 0x7cc5df4221831e 0xf8c2d342a983f2)) (q (w 0x1cc434542ab8c52 0x37c56c42c1837a 0x178c3c984db0866 0x26f2165c4db1616) (w 0x27cc5c8827319ae 0x12cc0b78fff0086 0x35c264886d0d2e 0x261c0e0842f01a6))) (q (q (w 0x13c4423852909b6 0x75c2cf8633036e 0xf8c2c185a303aa 0x37c4e385e70b86) (w 0x13b416589750866 0x6ec05f42d189de 0x1d6409c804f163e 0x43608682c90f06)) (q (w 0x7cc20280491015 0x432024c2931dd2 0x10bc024892505a2 0x211c26d89870382) (w 0x18dc0db8ff109e2 0x179c2d181d50386 0x25d421980df138e 0x160c2cf863309da)))) (q (q (q (w 0xb2c27783e30b86 0x17741f389cc821b 0x18cc0e181d5021a 0x167c2d185e70c3a) (w 0x10bc06f8583138e 0x25d41f185c30866 0x43627784ed0596 0x15dc13a82730311)) (q (w 0x1a143458665018a 0x87444680fd0ece 0x6ac448881d0112 0x211c217893f1a5a) (w 0x2a46b482c10936 0x18a422d81d703aa 0x17544e3849b0556 0x25d408689b10b9a))) (q (q (w 0x10cc21785c30596 0x13b4278852907c6 0x136c44540c589de 0x254103410d89de) (w 0x87653f8a548383 0xe605f80390175 0x1c12139c001186d 0x90213ac707120e)) (q (w 0x1b0c32d8b911152 0xe242c18df90e0e 0x24fc05b8eec8557 0x124202803f008a) (w 0x18dc61689250526 0x2a47f88633036e 0x37c465842f039e 0x3c0a01fc5830866))))) (q (q (q (q (w 0x18dc12c8b8f01ee 0x207424e808908b6 0x9ac1d38ceb0356 0xfc21980df127e) (w 0x13c442380c909da 0x14a41f184db130e 0x4da022c10d09de 0x2bfa054c619043a)) (q (w 0x2fc3fa81eb04f2 0x31c03d86cf05fa 0x21b407e8593069a 0x17c4658f030152) (w 0x5b2063c84712ea 0xe46358b6506a2 0x62c43680e5026e 0x13b425f80c71122))) (q (q (w 0x2b427784f1108e 0x27cc0c5886c815b 0x1a5c1e78cd71122 0x232c73f84c915ba) (w 0x22446668c1a818f 0x2b440e819301fb 0x187431b8ee9018e 0x10cc2c188cb08b6)) (q (w 0x273427680c5007e 0x261c27888470192 0x13bc29483e309b6 0x782056c045021a) (w 0x2b422c85a504a2 0x211c086803f0b06 0x136c27684ef09e2 0x9c2d240ad87c6)))) (q (q (q (w 0x3dc43640c588b2 0x207403e819f0062 0xf5430440c7908e 0x2e5c2408351199a) (w 0x10cc06f842f01ee 0x160c062845b0c6e 0x3f2064c3e30a52 0x166463a40fd8316)) (q (w 0x32424080c7199a 0x116c07e886d01ee 0x2b40028405018a 0x10cc06f8583085e) (w 0x13c442384ed007e 0x14a41f184db130e 0xfe022810d09de 0x67c43682ab1835))) (q (q (w 0x15fc2ba8f1d103a 0x10cc4658045007e 0x136c4c384f1108e 0xfe277810d07c6) (w 0x116c128802703c1 0xfc4de40458b4a 0x9cc27784db130e 0xfe26d84ef021a)) (q (w 0x1ea056c2370c01 0x75c11240c5803e 0x3260cc8222818f 0x37e0fb812d05f5) (w 0x2b22037c38900dd 0xc80040fd8612 0x4740fb8a34821b 0x160c0eb8ae4823b)))))))) (q (q (q (q (q (q (q (w 0xe2414841b7839e 0x7861db88d883af 0xa1a139ca811319 0x6d40f482410572) (w 0x7e40ab822902f6 0xc0c2cb415783da 0xbec0f8824083d3 0x8a66138a5f0572)) (q (w 0x2b02143c10d188d 0xa4613d863d04c6 0x2ac2041c08302a5 0x1c406441538576) (w 0xaec43c813702f6 0x4740fc86950d2e 0x85a155c31d0552 0x7b423642c19006))) (q (q (w 0x1a4434a8b810b76 0x7e411882390cb6 0xe2415582a9023a 0x45608a8152823b) (w 0x81a0a9c0631aa5 0xa6c36d8149008e 0xef407581bd1a4a 0x7c408540eb8712)) (q (w 0x3aa085c35b11fe 0x7cc06f40eb83e6 0x65c42440df8712 0x1c0c3488ab10537) (w 0xa6a155c64d0712 0x240466382ab023e 0xaae4d98cc30712 0xa52165c1a10449)))) (q (q (q (w 0x8a214ac65503e2 0x7cc639845309a2 0xb4622084a88453 0x18a40e681d50b4d) (w 0x5ec12041cd9fce 0x1c1c1e086c30cb6 0xb9c21041d58e0a 0x5ec1e142d3861e)) (q (w 0xaa425582b90482 0xb9e1c4800f03e6 0x54008800b026d 0x126c31886868017) (w 0x5604d81c08023 0x2d20e0cb010445 0x284c13c80bd06fe 0x168205ac6431c9a))) (q (q (w 0x5a177c63503a2 0xb72033c06700e2 0xe6c79b407183a6 0x1c3c4b743018ac6) (w 0x7dc096878e860f 0xa1c4bd430d847e 0xe6c09588d0850f 0xd7476043138ac6)) (q (w 0x15a446a800a862b 0x22404c84208637 0x108204cc039017a 0x2f604c849d0926) (w 0x1cb2191c11713d9 0xe3c1dd817b036a 0xca60f988f4864f 0x144c28b86cb0c29))))) (q (q (q (q (w 0x1c6c08580ea8657 0x23541a2800a81d7 0xbcc13382228663 0xa6e14d889285e7) (w 0x112a19bc1bb0775 0x7f4193433f8d3a 0x1134253432784aa 0x21c05f8e8904b6)) (q (w 0x21e434b84d484b7 0x2b3c2c182ef0dca 0xbbe0fc81cf16f2 0x86c065818f0021) (w 0x7e42dd868d0e02 0x32e38c81d90c9a 0x1c6c43984170015 0x1cc01a418f8c9a))) (q (q (w 0x60405f403580d2 0x1dac0c74069810e 0x6f438d864d03b2 0x7e421d811c80e7) (w 0x3b45ad411d8712 0x26c1138276831f 0x86e32d81f5073a 0xe4c52f82210595)) (q (w 0xacc11f81f905ea 0x2f7c731422183b2 0xbc2113c2310732 0xbec17b87090f0e) (w 0x3db451a4277844e 0xfd402a42cb9d0a 0xbc62e9893080ab 0x29a13bc69104ed)))) (q (q (q (w 0x15a40c38e77002a 0x561cd812b0602 0x2342180c2b91869 0xe8c256873d06f6) (w 0x1a5c2db43498d92 0x4ac0b843519432 0x4ac348835082e3 0x1a6412043519a36)) (q (w 0xbfc32781d686af 0xd6e43d884d0566 0xd7665b81971061 0x3d607a8bf905bd) (w 0x9d2134c07b04d1 0x117415f427586aa 0x20ba15fc2910c3e 0x215a1b3c90f0432))) (q (q (w 0x243c43d8c490852 0xd0c368436b8dd2 0xcc608c833086e7 0x2c00882670dcd) (w 0x9b47b88e430a56 0x19f43268719134e 0xe942aa87068023 0x1b43f3426786f6)) (q (w 0x13843a5406380c6 0x326c46c81af06ef 0x2a14291800a86f7 0x54a1bfc8db0e5e) (w 0xdd400581370112 0xacc11f8070871b 0x7c45714391954e 0xbda05ac0b51722)))))) (q (q (q (q (q (w 0x11bc384869107f6 0xe760408e888727 0x5ec0da83551009 0xc5c0eb439f801e) (w 0xdea1d2c2b30216 0x3fb448c43a989b6 0x246453a88568763 0x18c7648a6a876f)) (q (w 0x48c0948645042e 0x6b4403819710f6 0xf0e00788031232 0xf1e020803b16b9) (w 0x368c4d0819110ad 0xe8c48c89271922 0x6ec031839c8793 0x1f9c0d68807073b))) (q (q (w 0x65c43d83af055e 0xebe2578919076e 0x31cc099829b1331 0xf460cb88d8879b) (w 0x1ff465f80630169 0x121453a81ad109a 0xf341e888851112 0x4bc1cf8407190a)) (q (w 0x1f7c3e884af0d5e 0xe242e583770d62 0xcfc63980df03e6 0x26ca05ac00f0752) (w 0x4be1d4833f18e6 0x1f9c0d6839d0ff9 0xe4c0cb884d0666 0x7cc1c4837714ea)))) (q (q (q (w 0x2d419f83a901be 0x9dc17b40b5825e 0x2d446c412f801e 0xe240f9812f0256) (w 0x265205ac33f0752 0x4ac1bb80b516d2 0xea41c481f3025e 0x2d626d8b15067e)) (q (w 0xe92097c3550e11 0xcfc13bc00f03fa 0x2d626e83a9016a 0x24521aac6a10ea1) (w 0xd5472343938d42 0xe7e37b84e1073b 0xb421d2c6a11fdd 0x85a168c00f0e22))) (q (q (w 0x201c1d8821b1722 0xfb4201841500b6 0xedc1e1880309b2 0x20bc4938485075e) (w 0x13742578923122a 0x2bc405a839f05a2 0x3c27086b10fc2 0xea61f28e7e80b7)) (q (w 0xe9437b86a100b5 0x338a02dc4db09ba 0x2c4c04783d301ca 0x2a9c26c83ed0806) (w 0x2a2a1d2c4dd095e 0x123457883a506ea 0x21243f081b10ff2 0x137441b88450d62))))) (q (q (q (q (w 0xebe02d84e1016a 0xbf420182bb011d 0xec60fc8aa709b2 0x20c441d83af0145) (w 0xc4c41240a389c2 0x1abc364873d033a 0x2a9a1d7c83b1062 0xbb40c080630192)) (q (w 0x398c19984d90ff2 0x19641fe81b102d6 0xebc42480a30d76 0x7e4257883b1062) (w 0x3c02d84e1016a 0x2d02064c1af0147 0x5ae26e892f074a 0x338c1f2819702e9))) (q (q (w 0x1234257815901ee 0x28c064816b1682 0x16c35887e115e2 0x3e7a0b5c48d016a) (w 0x100c460808f0c72 0xec426c839914be 0x1aec26e84af154e 0xa20bac00f091a)) (q (w 0x338c1f284210c8a 0x37d4430817501ee 0x2d4246816b1266 0x1ac43f1874f0146) (w 0x26620b5c05b09c2 0x5ae051816b05d6 0x28c0b589d31329 0x28c0648f6482d7)))) (q (q (q (w 0x1abc364873d0626 0x3f5c49940c980b6 0x1b2439e83130192 0x326051805b0d5e) (w 0x24ca0bac1af1ec9 0x32140ba82eb8052 0x28c064816b07fa 0x16c27080b5095e)) (q (w 0x338c401818c8147 0x88c031801f0046 0x196c43c817b0332 0x2b8c1a886950cb2) (w 0x7cc15483b11216 0x137425780a30712 0x3c02d80b503f2 0xaec2d940a389b6))) (q (q (w 0x1b142dd808f0df6 0x6dc2c18aa70762 0x7e405185c31346 0x2d426e84af00b6) (w 0x28e2708e4680b7 0x18ac0fd840311f5 0x200c33981a105b6 0x12bc0568255046e)) (q (w 0x4ba064c00f03fa 0x3240d086770cb2 0x2d40568255046e 0x215a064c05b03fa) (w 0x1bdc06486a10346 0xe42064c39f0146 0x242c3c7808f01f6 0x23e0fc823f061a))))))) (q (q (q (q (q (q (w 0x16c04784db0191 0x20ba02dc0b509ba 0x340aa40b5876e 0x8ec1fd84070312) (w 0x4be1bf8cc28193 0x16c27080730739 0xa20aac6f7067e 0x3dc479416b89c2)) (q (w 0x16c1bf89b28313 0xd841de418d801e 0x1c6c662838903e6 0x3c49b8865037a) (w 0x5ac3a58a750d3a 0x554270805b031a 0x8ec0c3416b91b2 0x4ac1cd84af190a))) (q (q (w 0x1ba0b5c15502d6 0x13740b5406f8e36 0x10ac0ba846a82d7 0x16ec4f78c77176a) (w 0x19340ec807303f2 0x554270805b02d6 0x2e435a84d882d7 0x1c20bac00f095e)) (q (w 0x5d4092813701f6 0x2c0c159823f061a 0x3c02d815502d6 0x14441b9405b89b6) (w 0x20bc1e4875080e3 0x55637b84e10d42 0x30841a981631cfd 0x3dc04086b31722)))) (q (q (q (w 0xf4c0d687e7100e 0x31ec455833d055e 0x65c242875110f6 0x248c48a882f016a) (w 0x1abc10484af0dd2 0x1ac43f08af102aa 0x137402d8c1f09c2 0x1bdc350800f067e)) (q (w 0x190c3208028816b 0x20c435d84851c06 0x1f7c3e88849106e 0x55602d84e10d62) (w 0x6bc0cb868909b1 0x1f845788b0907da 0x12bc0aa8b1502d7 0x307c05a86b105c6))) (q (q (w 0x321414d417580b6 0x25dc4248b0907da 0x2bc4257817518e6 0x2d427086b10fc2) (w 0x274a0bac05b183e 0x13844e4884518e6 0x5ac0d7892e831b 0x1ac417184af02aa)) (q (w 0x2d40c6805b183e 0xb440b8829a82ab 0x16c0c6817502aa 0xa20aac0b509c2) (w 0x1e140f580331432 0x9ac499876f04fe 0x20ec3588c730fc6 0x5544ca89691332))))) (q (q (q (q (w 0x16c35784dd183e 0x22020aac0b509c2 0xc4c1d7819702d6 0xb8c25786af0e7a) (w 0x307c35881550d92 0x5ae02d80b509c2 0x338a0b8c583053d 0x2c4c40183d314e2)) (q (w 0x13641f6840307fa 0x8e41064175895e 0xfa414f88790682 0x1f64257858311e6) (w 0x63600787e30e9e 0x16fc5c88803172d 0x134c0c68247180e 0x494538808111ae))) (q (q (w 0x1fe40ba812d154e 0x20940c8819b1046 0x1ac43f08af10d5e 0x138441b805b183e) (w 0x208a0fdc00f06ee 0x7ec095817514f2 0x1f644f4883706ee 0x138435887e115e2)) (q (w 0x1dd20bac05b183e 0x221c3a288f300e2 0xa9c02a814d01aa 0x222402b813914e2) (w 0x3fc0968aa7109a 0x2c241f684d9190a 0x12bc242827d00be 0x15626582e300ee)))) (q (q (q (w 0x15602a80151101 0x72453d803715f9 0x35446b818d110e 0x15c09c8a710102) (w 0x4b4553884d0ffa 0xccc26c8c8501fe 0x17c58483ed035a 0x1dbc3ad82e3095e)) (q (w 0x16a43f08af10fc6 0x14d4046816e80af 0xc6c53887e7076a 0x4ac19e83510c32) (w 0x15c440885d0626 0x5d453a819700aa 0x554257816b0712 0x1f043f1875b005a))) (q (q (w 0x1f8457887d913d2 0x2d435887df0fa2 0xeb202ac05b183e 0xd4404b8a71076a) (w 0xfb400a8ce7067a 0xc4c0958c850636 0x14141c48197111e 0x25cc4228a7510d6)) (q (w 0x1ac43f08af100aa 0x138402d84af183e 0x5626e8155016a 0xcc1a4405591b2) (w 0x1e2c0aa80b50d5e 0x26542f286b10fc6 0x338a019c01500b6 0x100c02bca711006)))))) (q (q (q (q (q (w 0x1c625784d907fa 0xd3454081711319 0x13041e9807110c2 0x55425784d907da) (w 0x1d3c3ec84e11076 0x26542f286b10fc6 0x15400a896900b6 0x2a0440188c280e3)) (q (w 0x634123898d0b7e 0x2044430808111ae 0x22140c980d301ae 0x2a9c092812b0272) (w 0x17c02a807101fe 0x20ec0aa86af12d2 0x1f8c3ad80b509c2 0x16c4ca85e50d62))) (q (q (w 0x137400a80331266 0xce007812f002b 0x29d40cb86a106d5 0x28c1aa83a3001e) (w 0x81a019c0150066 0x2864348804b044e 0x21f43448c851a36 0x12bc3a581af032e)) (q (w 0x16c357826b05c6 0x156007803309c2 0x10ac41883510051 0x138402d86af04d6) (w 0xd42038c0550066 0x6bc0cb887d0736 0x1384135805500e2 0x156357805b0066)))) (q (q (q (w 0x8d464287c50191 0x24046fc86c1198a 0x1c6c1c487070ca6 0x65c00d4071801e) (w 0xe2448080710e96 0x138400a84af00aa 0x81a00dc4dd0066 0x1a44025822706a2)) (q (w 0x4ac6428d1b1432 0x138413580290736 0x78449986a11232 0x6c02d84af0d5e) (w 0x25a200ac00f002a 0x24346a8401b89ba 0x58c172403385be 0x8dc43e81290416))) (q (q (w 0x2d040cb84d90b92 0x314c1f6880907a6 0x6bc49e8b0904de 0x132c23284af00be) (w 0x1f8c3b781330456 0x1f7c3e887e115e2 0x3c357805b0d62 0x307c00a80a30726)) (q (w 0x2abc019404b80b6 0x200c336809d03be 0x95411b81290246 0x13642e4835b18f6) (w 0x201c1e9819710ae 0x9bc62981a307da 0x1ba435789231612 0x17c2658465095e))))) (q (q (q (q (w 0x1f8457887e30ede 0x16c35887df0fa2 0x307c05186a1001e 0xce00a804b00b6) (w 0x2c2c1859b06ad 0x15a411d809b1fce 0x3c25784d9030e 0xce01983928097)) (q (w 0xc52004c00906e9 0x4dc02584d9067a 0x242c686450206 0x65c404887d0cf6) (w 0x12bc0d781ad1682 0x3c02d84cb08ca 0x33143f6833e8013 0x3c02d84cb08ca))) (q (q (w 0xcc00a80a30012 0x138400988308013 0xce00a84dd0012 0x17b441181911049) (w 0x2427080331636 0x326a019c01509ba 0x16c00984cb1136 0x2c0c24581d68097)) (q (w 0xcc232804b05fe 0x24159805b0996 0x26007801509ba 0x4c49940338dee) (w 0x5401988611636 0x4c019404b8012 0x62c4424055802a 0x12c02a89330bda)))) (q (q (q (w 0x5401984e11076 0x34fa004c4db0012 0x65c624401581da 0x242a886e91232) (w 0x28c025c6a10067 0x16e007822880ab 0x1c6412819d1061 0x1bcc19a40779076)) (q (w 0x1a5415c81611702 0x236c26784d105fa 0x15640058533059a 0x7e4177800f0abe) (w 0x242a8805b06f6 0x338a02dc00f081a 0x138414d40979fce 0x154402a805b1332))) (q (q (w 0xeba02dc0090ac6 0x28e004855109c2 0x27cc5c881f11215 0x1fe405ac089066e) (w 0x3c41281f30336 0x2c2b1880314e2 0x37c004855f0ab2 0x16c051838909c2)) (q (w 0x64441140a380aa 0x158c27088250146 0x138441d40a38012 0x242a880a30193) (w 0x65c0d78cb68147 0x35600480a30dd2 0x1ff44018a710169 0xe240d68197109a))))))))) (q (q (q (q (q (q (q (q (w 0x29d406a81f301be 0x157c2ac800b0ac6 0x28c02a805b0012 0x292400b40b5801e) (w 0x1ca44304017954e 0x1d3c00b83e500ae 0x1f8c0f980df0712 0x26540ca8e3b1266)) (q (w 0x154405180b5110a 0x157c2ac800b0ac6 0x5e02a805b0012 0x158c2a884e100ed) (w 0xa465b40578012 0x4cc2b185510dd2 0x15c0cb80570012 0x242a880c880af))) (q (q (w 0x15c4428933032a 0x16e00485630aa2 0x5c02d81bd00dd 0x12c03b401780aa) (w 0x158c2a8837b011e 0x2400b84e1081a 0x13842b180708097 0x312202ac1970012)) (q (w 0x2437480550d42 0x5e407d813680ab 0x1bbc4eb8295024a 0x8842c287790dfa) (w 0x73402a823f061a 0x156400584af0096 0x3c00b80090abe 0x13842b1855105d6)))) (q (q (q (w 0x9dc019404b8012 0x1a84051804b002e 0x1cc075833e8067 0x3c00b804b0066) (w 0xce0d7835c802f 0x138442487471049 0x12e02b80090ac6 0x64428c861b111d)) (q (w 0x9f419582c680ab 0x39ba02dc683090a 0x80c14f85c10d96 0x20bc02d883f0b06) (w 0x34c53884cf0d42 0x15642578fe7012e 0x1f8c3a787d9005a 0x200c20687df0fa2))) (q (q (w 0x158c02580551046 0x211424285710abe 0x1ac43f087bd09c2 0x2429e80170bd2) (w 0xd0406983ac80df 0x20f40e48a810592 0x208c0cd87f900de 0x1542708845104a)) (q (w 0x2c2b1853d0096 0x1d3c004855f0ab2 0x1ac43f087bd0fc6 0xa6a025c0170bd2) (w 0x4cc0d181971f92 0x5b45b2850a80ab 0x22242c1829f0682 0x25c44f80e500b6))))) (q (q (q (q (w 0x221a02dc485095e 0xf4c289805b057e 0x314c04488030ae2 0x1ff442684851612) (w 0x1540cb8a75111e 0xc1c025805f035a 0x27a457887bd0fa2 0x1f843ef876f0e9e)) (q (w 0x1ac401687e30fb2 0x2c22185630a7a 0x1034004855f0ab2 0xb602b80170bd2) (w 0xeb2025c4d10675 0x208c02ac23704aa 0x12c723405b8ff2 0x2401684e100ae))) (q (q (w 0x213440185c88097 0x11947f381a3032e 0x158c265802d0096 0x5c004855f0ab2) (w 0x250466c82aa805b 0x156400588db0cce 0x67437480090abe 0xb446d86e9198e)) (q (w 0x242af85590016 0x3141d480ee8097 0x2ec01c80ab00f6 0x8c4685882c80af) (w 0x14d407682d713e6 0x202442c849f0112 0x2c0cd8191033a 0x3b404b888680df)))) (q (q (q (w 0xd1c04589530a6a 0x1dc005806f196e 0x22429a805680df 0x208c24f82a501c6) (w 0x20940cd81910ff2 0x1f64025806f09c2 0x158c2a886e90d62 0x236c00b85e9081a)) (q (w 0x157c2ac800b005a 0x16c418404b8012 0x2094014819b0322 0x158c2a8804b09c2) (w 0x242af85590016 0x9a40628a328053 0x38c04485350072 0x1ff4426849f054a))) (q (q (w 0x2c0d181970066 0xb401481ad0266 0x158c2ac855f0dd2 0xa600b840d0012) (w 0xb600485510192 0xce0f5884f1809 0xb1c285834102d9 0xe2401988b30572)) (q (w 0x39409c81071232 0x158c44280d314e2 0x2c044853500be 0x15444ca855f0ab2) (w 0x25c1a082728067 0x7844ca8033075a 0x20446d185351332 0x62c0c9893310c2)))))) (q (q (q (q (q (w 0x157c2ac800b032a 0x1dbc3ad8563110a 0xb435887e30e9e 0x154401480170bd2) (w 0x15440840338012 0x62c0c9893310c2 0x22140168033032a 0x2c2b185510052)) (q (w 0xa6004855f0ab2 0xa427084dd106d 0xce26e8d18805b 0x22c42c819110f9) (w 0x1ba40cb80328073 0x6c0048029005a 0x2600485510052 0x1a5426c84730b81))) (q (q (w 0x47c0fc828914d2 0xeea00dc3fd047a 0x158456b4029863a 0x18cc31a84b50842) (w 0x15bc005402d801e 0x2b5c0bf856102be 0x2ae41b683970136 0xce00784b50256)) (q (w 0x27441685611f35 0x12e007812b092a 0x138402ac1af108d 0x1c844ba405789be) (w 0x16e4d885cd0b8a 0x2692037c2d512a9 0xae417b40718fd6 0x1de0078ed50482)))) (q (q (q (w 0x96a03dc5610741 0x50c03181370056 0x8c4769816d02a6 0x3c043818106da) (w 0x124c24e800a8057 0x22e26d8996810f 0x10a02bc4df00ae 0x18c74480bd0102)) (q (w 0x2fc044800a811f 0x23e0318f1d011e 0x22fa051c4cb0401 0x2ae3738e7b0bf2) (w 0x3c1c3812b0459 0x2f61a581c4816b 0x26c41fe81ff1f49 0x3c8c31989550d46))) (q (q (w 0xd947e086d90516 0x2fe0078511127e 0x31600785091fb1 0x29c460281bf0155) (w 0x30fc0b7881d18d6 0x178406289c71cf6 0x25d405f89a50392 0x137430e86910d7e)) (q (w 0xd9414586d91bc2 0x15c49f89970a22 0x137c423899707ee 0x33d2055c4df197a) (w 0x25429d803d1192 0xb410b8c5f1166 0x22441c381ad103a 0xd944e38511032e))))) (q (q (q (q (w 0xb60078057127e 0x87473b844d0671 0x61c64f8089064a 0x20746358217012a) (w 0xe1c09584c5035a 0x271c28881971122 0xb402b893f06ca 0x211c4cb8cbd001e)) (q (w 0x137c02b80ab1bfe 0xb41fb8846805b 0xf02016c4df132e 0x7cc1e2403d8716) (w 0x144465e800f06ca 0x4da055c057127e 0xe3205fca7111e6 0x18c0158a031e5a))) (q (q (w 0xd9451584b50376 0x144409483dd001e 0x108c671402b932e 0x28ac0158a71026e) (w 0x3f6426e851106ca 0x265c0558dff127e 0x211c016837100ae 0x3d9c1fb402b89be)) (q (w 0x265c288802b139e 0x137c4238057127e 0x327c6bd89548057 0xb625a83870256) (w 0x50c5158aa90305 0x7cc05a8fd88157 0x15c49f86a7124a 0x2d64e6851910da)))) (q (q (q (w 0x2ae00781230155 0xf4050815b02fd 0x170467186631c56 0x80c201856100f6) (w 0x1a8c4d8833d0b06 0x1ba42578511017e 0xe1c28c886d0c32 0xf60958057127e)) (q (w 0xf0410b80950701 0x2a0461f8341103a 0x269463c861f0392 0x14441c3812b007a) (w 0x14644368057127e 0x24947ec800f138e 0x1ccc05a89cd0d4e 0x265c423802b0dd2))) (q (q (w 0x127c7d7403d89be 0x1b453540a18c52 0x2d60078b970102 0x1a9c49282451fb1) (w 0xd843c840bf837a 0x24fc05f8996818b 0x273428c886d00ae 0x35bc64240bf932e)) (q (w 0x127c044821c8193 0x35e1ee80d5801e 0x24941c380c9193e 0x62437584af0d4e) (w 0x2ac03d8ce281bf 0x62406f804301ca 0x51c238806e81bf 0x4ac642858b030e))))))) (q (q (q (q (q (q (w 0x12bc3538925070e 0x4dc19e8c8880df 0x146443684af00de 0x1be2888057127e) (w 0x78c018856f00f9 0x5bc26e8b9106c2 0x3c07b808d07ca 0xc406b81368063)) (q (w 0x2fc06f806f193e 0x273428c886d007a 0x15c49f88470056 0xc626f8511132e) (w 0x1a5464f84550ec1 0x34405581690d22 0x48c30c8143029e 0x24fc288803101ca))) (q (q (w 0x12bc28c886d00ae 0x137c4cb802b139a 0xf665c82128063 0x265c42380311fb1) (w 0x3f64423403189be 0xf7203ec99700df 0x15c49f8fd9016a 0x273428c886d108e)) (q (w 0x144426f89970056 0x4dc6b78cd2817f 0x158c1c782af0dd6 0x273c05f807d01af) (w 0x273428c886d0062 0x15c49f89970056 0x85c40e407d89be 0x724540832d0682)))) (q (q (q (w 0x140c489a50c3e 0x12147ec800581ae 0x273464e89c70bce 0x21b402b893f0a22) (w 0x1ba05fc9cd0a32 0x15c49f800f0f8a 0x21b4423807d017e 0x273401889cf0a32)) (q (w 0xae26f89970056 0xc620e836f1249 0x31a015c4db0055 0x16ec1fe81371c56) (w 0x7e414986c51216 0xca202bc1cf0b06 0x2a044d2407d801e 0xae051802a817f))) (q (q (w 0x211a006c00d13e5 0x1b474440c786e2 0x2740c386eb0102 0x6d403b406d8376) (w 0x7cc122812b02f6 0x2d4036880280ef 0x20742b1838f01ae 0x273c0cb81ad1122)) (q (w 0x265c06388470d4e 0x249403b8fd880db 0x211c063806d00ef 0x1cc4d8406d932e) (w 0x1b435389cf0d56 0x14d4292800a80db 0xd0c1a5877280e7 0x38e29f895481bf))))) (q (q (q (q (w 0x211c063806d00ed 0x3e644cb406d932e 0x33ea036c06d108e 0x280c062817d067a) (w 0x3c17182090776 0x2a42268c5e80ef 0xb41928089037e 0x2541c08077124a)) (q (w 0x207418f82170dd6 0x14dc0cb81ad1122 0x12bc4cb884706ca 0x29fa016c00f00da) (w 0xe04058809d1006 0x36c04b4077801e 0x269406985610ab6 0x29cc04d8ad70176))) (q (q (w 0x2e441b081671502 0xe1c03b83c10682 0x20746d082090256 0x1ccc0cb81ad1122) (w 0x1b4015802d139a 0x211c4cb80c7138e 0x58c1dd402b801e 0x4ac0c28aaf0412)) (q (w 0x14d4401831b013a 0x20741c78563000a 0x27340cb81ad1122 0x12142f3802b1b46) (w 0x1b44cb884712ea 0x137400780c7138e 0x211c4cb81af127e 0x341c1c38208800b)))) (q (q (q (w 0x352015c00f1766 0x10c0648c9f0a6a 0x12c095838706ea 0x207465e84af0c32) (w 0x31c3e289cf035a 0x3c4238997000a 0x13744cb88471fb2 0x265c42381af127e)) (q (w 0x1d5c4d2400589b6 0x10e0078382805b 0x2b42025c00f0481 0x3c47f406d801e) (w 0x2a60078b90812f 0x317205dc00f1751 0x3c1e740c5801e 0x3260078b02818f))) (q (q (w 0x35ca06ac00f0c25 0x3c47b40db801e 0x3ae0078db081cb 0x2e02077c00f1b41) (w 0x3c73140f7801e 0x41e0078ee88207 0x2f92091c00f0e75 0x3c7ca4129801e)) (q (w 0x53600782e8825f 0x283a0a7c00f1fb5 0x3c7694153801e 0x56e007853882ab) (w 0x21420afc00f08ad 0x3c1584163801e 0x5ae0078a1482cf 0x22e20b6c00f116d)))))) (q (q (q (q (q (w 0x3c3c04171801e 0x546007815082eb 0x23020bcc00f1509 0x3c3ee417d801e) (w 0x6ee00786b2831b 0x9c20dfc00f155d 0x3c2d641c5801e 0x75e00782cc839b)) (q (w 0x16720f0c00f0c7d 0x3c78041fb801e 0x82600786808403 0xc9a024c00f0091) (w 0x3c6c3420b801e 0x75600781d4841b 0xa5a109c00f0de1 0x3c07e4221801e))) (q (q (w 0x89e00782f281fb 0xc420abc00f02ad 0x3c0854229801e 0x32e00780ca8217) (w 0x872115c00f0db5 0x3c08e421d801e 0x8b60078274823b 0x12007c00f0021)) (q (w 0x1c6c11040058146 0x1626f80048023 0x16ec118865d0091 0x160c0e781f91e0e) (w 0x349c01382d68093 0x1f9c12c83e90b4a 0x145d340a394e2 0x8e60028b6a8463)))) (q (q (q (w 0x27346d1803106e1 0xc6423893f0462 0x754383865b0151 0x279458941d58e3a) (w 0x30da088c3f30222 0x15b427e423b800a 0xfc4d24241800a 0xb4c1738a81048b)) (q (w 0x904123c9970e3a 0xe24018825b938e 0x1e62137c93f0462 0x146c22f83ef08fa) (w 0x110c02f85e704f2 0x1c74169807d0782 0x1b2c4368241132e 0xe241378341069a))) (q (q (w 0x261c4dd895b0476 0x144ba893f138e 0x8c44d88031108e 0x335c5388e7e84e3) (w 0x33c466686910892 0x9ce38e838905a6 0x1dbc09c82c309c9 0x31aa13ac05f0eb6)) (q (w 0x190c24487030d86 0x9d43ea866b0ce2 0x9e413988910212 0xd0436585e70782) (w 0x8ec1c4826f00fa 0x14544cb886d0e3a 0x271c4c382710a26 0x211c0028975127e))))) (q (q (q (q (w 0x144411889b10062 0x9c60028c2c84df 0x37e437c84491cfd 0x9de00284fc84eb) (w 0x8c41c4825b1361 0xfc069802c84b7 0xb4c03e852d04ea 0xd3443682770e3a)) (q (w 0x26c44e3853d04b6 0x1cda016c2310712 0x91c4e3825b890a 0x8c41c48975138e) (w 0x25d428f8244848f 0x34c1d68f42848b 0x9cc4488109048a 0x1c74169807d0a5a))) (q (q (w 0xd041a6886d04ee 0x144c3802d048e 0x8c41c489b1108e 0x9bc018893f0476) (w 0xc6002824e805b 0x144c386a90059 0xcbc7b782c0805b 0x7cc01a815680fb)) (q (w 0x1ba415482bb006b 0x65c03e88908213 0x8cc61f886d103a 0x31e40e48a810682) (w 0x8544d2861f0212 0xb449f8231108e 0x8ec4d88359139a 0x1f64e38005130e)))) (q (q (q (w 0x1f44cb84ed0059 0xb600289870d52 0x26c203ec847035e 0x11e44c341578062) (w 0x7bc4aa4233800a 0x14b42c1803f0146 0x1f44cb82330746 0xe9c322823b0c32)) (q (w 0x255201fc02d0462 0x4a432c8f03010a 0x60431d806d0206 0x26946df821b011e) (w 0x191440e8087007e 0xe9c0d5852d0c32 0x8ec01689c7108e 0x8c42ab8233139a))) (q (q (w 0xb4675807d132e 0x306a016c0311362 0x9044cb823b12e2 0x14016898702ae) (w 0x1f605483ba807f 0x306a042c6951dc9 0x3e3c002898702d6 0x8ec0ab803f081a)) (q (w 0x1bc047c02d127e 0x23c0c5889080df 0x359407b408f908e 0x1b0c1b081ff186a) (w 0xf04109868d0d22 0x19341c487031202 0x55c01687310462 0x24fc047886d0476)))))))) (q (q (q (q (q (w 0x306a047c06f132e 0xb40ab808f01b6 0xb649f8005130e 0xb6016806f1f99) (w 0x1be46d8f210401 0x33aa047c12f12bd 0xb201fc02d007e 0xb601f8fcd00aa)) (q (w 0x30da01fc619026d 0x156002802d0612 0x1402640f7927e 0x4be0d3886c8207) (w 0xeec1268c6b02fa 0xbdc11a83630d22 0x1a8c4d8816303fe 0x4641c389cf05f6))) (q (q (w 0x3dc138892501ca 0x3964e6893f005a 0x6444368da31499 0x261c49f80e51122) (w 0xa0a072c005139a 0x192c02587cb0486 0x347c32182610e9a 0x1fc410d87d10cd2)) (q (w 0x187c0d383db103a 0x271c24289a51eea 0x151444885410a7a 0x273c2d48005130e) (w 0x168c0e8804a8303 0x12fc2638b651dca 0x3c5c0a08183030e 0x73e0e781b70b06)))) (q (q (q (w 0x7460da81f50835 0x74403e817b0095 0x5ce1c78173028a 0x746610868d1dc9) (w 0x5ec4f6874d0095 0x744054807d066e 0x50408b8173030a 0x73c0c0886d01da)) (q (w 0xb429e89750642 0x261c2a28891071e 0x45e4e7893f000a 0x20740c18143025d) (w 0xb403380750226 0xe3c29e8157022e 0x144c385451122 0x24fc0728239139e))) (q (q (w 0x643238ab28227 0x3c5a00cc6710cde 0x197c1e340b5816a 0x132425980c70e12) (w 0x119c04c41179cfe 0x12c425980c7081e 0x2a408b8fdf0992 0x50405a80050052)) (q (w 0x10a014c02d01da 0x4c2021c3ab16fe 0x2d40218029000e 0x9e40578221103a) (w 0x21b407681410032 0x13c28885170a32 0x1b7420a857107a6 0x1fdc3cd87d10f6e))))) (q (q (q (q (w 0x16c1f884010f5e 0xb44dd895b1362 0x15b40d98239139e 0x261c4e38975090a) (w 0x2dd44aa4019800a 0x940b480a9011a 0x342012c1731e2e 0x50c05489ff010a)) (q (w 0x50403384b31456 0x3b40028645004a 0x47461b4025805a 0x273c002802d0032) (w 0x39449f81130472 0xb200cc02d0642 0x6600c802989ea 0x10e0de8a470461))) (q (q (w 0x13240b483610121 0x16e0a184b31456 0x10e02181911121 0x21b45d381bd0021) (w 0x6401680050086 0x4649f802d0642 0x384078813b1905 0x6418c80a48033)) (q (w 0x2ac40a081870d22 0x15408189250232 0x8c4016838f0a7a 0x141c2644019927e) (w 0x7c011869713f6 0x2c043f38ab10306 0x40c49281150232 0xe3c29e80550032)))) (q (q (q (w 0x6649f8231005a 0x40c49281191d35 0x5ba00fc02d00aa 0x2a403e804b0496) (w 0x4f40c38af303a2 0x812021c0ed071e 0x4f4558818703a2 0x2c1c1f685c109d6)) (q (w 0x1a4436887ef151e 0x200c32c8c770e12 0x271c4ba80430a22 0x7c021c04f071e) (w 0x1429e81570032 0x44118802d00aa 0x55a00cc93f01ca 0xb402a80050086))) (q (q (w 0x2d5c20040438462 0x1f64c3897507e2 0x4640b183611f25 0x1f44d88103124a) (w 0x7c02780430aca 0x144428c886d01da 0x14016801904b6 0x8c402a89c712ea)) (q (w 0x6649f80e50022 0x1c00fc19b1039 0x504138892512c2 0x1464436802d01da) (w 0x15b42a2825b0a22 0x144c389c712ea 0x21c0551122 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127008962437172),(1,2040039),(2,14429388853),(3,326708295090608247005702492863723866226821),(4,17114521721),(5,14631420108),(6,66498963570875804693921927),(7,9408979020804251197623),(8,614054530839093668889917456406),(9,12281454644),(10,8117490733720444018833),(11,1148536110600233000),(12,41210936142861343404057019720889966614),(13,8523364149785433153576),(15,1116971880478941215),(16,64986515060305552884154408),(18,2843682611306561025138162119030429269868585000),(20,136352931708981),(21,42540326499444450090228590834505654313),(22,136349643374645),(23,17047003262),(24,136347495751733),(25,626470505591985433147398660241),(26,4685801179857093704423741577404456),(28,105563720745057),(30,284377895766299540824219170094193011852618574971666440),(31,824246153520398468),(33,337599988882404316574940918541515823218741),(34,4787215711312213236697871264686121),(36,5152326320370296925625431593771048),(37,12483674284),(38,1753143),(40,136901613223976),(41,86871888822337),(42,1116998822876086325),(43,628946084029577261977567682600),(44,136904230830166),(45,66498041238175718843768976),(49,1080944184649654312),(51,689131016530862120),(52,7674624743720103247912),(54,140204578291884),(55,631425893744305114520938061944),(56,5030602120146887989046360723234876),(57,14832746653),(58,84122371432488),(59,72542670417314758125600913),(60,139653413339200),(61,1031446924644360351),(62,337595668891237262750985233759904618168328),(63,828760199649271860),(65,7121222422059109458053),(67,123709689569425),(69,136353871233120),(71,9408979020803512656029),(73,8523364137141049639047),(75,106115557081140),(79,1157562001888428096),(80,72846230231471797868667025),(81,41875550212574576816316232073428910133),(83,113260906021007),(85,67103500524384384827236499),(86,869295894159401012),(89,126458871332960),(92,7084378487251285475380),(93,9445602261634725052573),(94,11363757328498583478292),(95,614087172869493162722030166057),(98,106115355779217),(100,9408924967160811806772),(101,77077913371531359153733672),(102,824246153117728854),(103,8154253600435433701509),(106,1148550409084141620),(107,631424381369329281052286419064),(109,1148550411634352305),(110,9150292209824074612856),(111,14610384314609596538926),(113,5030634334698534051731738538901624),(114,9150143572890939293749),(115,10000425012),(116,117658012811350),(117,7121298999747664085137),(119,9445602261633114284177),(121,10268876852),(122,8117414167029220417588),(123,1116994420467040309),(124,1139543211641413805),(125,10000310324),(126,9445818439364641005721),(128,14647012049144898576388),(129,8053514293),(131,106115691372716),(132,631419243914247312285203079208),(133,869298644212678696),(134,136904230830167),(136,2292169806060729622397137614987271),(138,1148524020133732499),(141,1116980129031184504),(142,9408879915220948164648),(145,1085491218207924276),(148,67102135271649454511538321),(154,1121502421094473780),(155,9798992004),(159,963856088674517017),(164,7121271975400315388054),(165,121509860581509),(166,1148557008704381087),(167,9408979015306290061469),(168,1031430430359216180),(169,1139543211641413806),(170,76472675441731484377055377),(173,9335137989766462029981),(174,8892262976071775912072),(175,9408979020802640289975),(176,594283158466672309414565298359),(177,8523265057949247438998),(178,16175112393),(179,1148557009911996468),(181,9408924972660920164535),(182,9445881489759491457181),(184,9445602261634724896913),(186,9187347844052431306804),(187,77077248964448146896814213),(188,1148557009375445212),(189,106114751766568),(190,1139548160517324957),(196,1031445275376590981),(198,9445818439364708130973),(199,828748653367722007),(204,95118829854760),(208,95118829191208),(210,138552827412601),(217,4612122919274396909628),(218,106114751782952),(219,127008962027560),(220,1121500773101920308),(221,3914975527546003476191639839580300),(222,132504104607784),(223,67102504229048926839382158),(224,470472832268447833186288853032),(226,1148554810351951924),(229,963854438668697652),(230,8892344059559383654452),(233,90718635196456),(234,631419243803661423435591163944),(235,9408979010907908071607),(236,132506789404712),(237,8449478081654073696308),(238,83570937225240),(239,125905155432500),(240,869295344940400692),(241,1026915284113858601),(242,1026915284114505769),(243,89464975092337560468619289),(244,9371770232298968088628),(246,128108608430120),(247,9408879933364500881543),(248,100617059360808),(249,106115288719400),(251,100616522227752),(252,127005875298344),(253,1031430429822074932),(254,106115287646248),(259,1035923583015108649),(260,633902378359356468307674202284),(261,9408708759741664755752),(262,9408979020804318355639),(265,9445602264932790157469),(266,136354811420792),(267,66497856770734981546819697),(268,12953264180),(270,544756488549346652786732925063),(271,72846340790326953545629736),(273,6789194543930004275240),(274,8560118009300832780328),(275,472950223541218124266982146088),(276,9445881489759491203124),(277,9408681751889541693606),(278,77380661335267431719207033),(279,31435650370187261385031688),(280,139654620708917),(283,10537312308),(285,136351656640565),(286,101717107744808),(287,101717106917416),(297,70126147164355527891656745),(298,106115556941876),(299,139648178266136),(300,623994324093756124719643525173),(301,37783101264018667144290364),(303,8855486620552901754921),(307,61149680734381184569168795737793241151),(308,34564106562009938832096501841584488489),(309,9150449853403419287593),(310,1148557009375518910),(313,5172608729973801049114537970884765),(322,9408708775686329204889),(323,15034138720),(324,7932924208294592192552),(325,1153060607526183069),(327,8449599685440142737517),(328,7464659632430172956683038963916841),(336,16710942744),(337,8523265057397880832040),(342,1008923970047057945),(345,12282388532),(346,12550823988),(347,12013690932),(357,5172640919135089967524943303483542),(359,139652406165600),(361,77380661375804778315612350),(363,623988277804234892915739033653),(364,846777896962129972),(365,846777896961998900),(366,828760198978109492),(367,846774597487591476),(368,846777896022474804),(371,9445881510650816421928),(376,9408979005953461108800),(383,106115288719412),(384,77075920906969478209912896),(385,101717107744820),(386,136901614297140),(390,968374534258720808),(391,9445881510652964102334),(395,846777896961876020),(396,9408965491310919409814),(398,106115288473640),(400,833250051756654632),(401,8818259823696691724431),(408,631411082262931280449613537425),(410,1153061709319733421),(411,7121298999747529547816),(413,1148524020133707828),(414,8523395679382683246727),(418,9408771827179013193873),(423,117658348363806),(428,1139537709519003701),(431,139101174472756),(435,819690320177823768),(436,117657945710616),(439,139103321989303),(441,1711436584052023349),(444,136904230830135),(446,117661166936136),(458,8191210155471250104462),(473,1148535560240545856),(476,594270765464190063395082387588),(479,3732404118460760474107254697328692),(485,17047404665),(491,963857185367072791),(492,1787970838340345860),(501,8523265057949247488175),(507,1116978477548707865),(508,1148557007093506231),(512,846825948168123464490605592598),(516,824242854582845526),(519,14161658060),(524,136352327458880),(526,1843255),(530,1148557009375166637),(534,136903559995478),(540,963856088674517057),(541,7932969250889076621465),(546,16710811720),(553,9408978994412817670317),(560,623986464415239727803475075113),(561,1139543210634780829),(562,8412152194057900466201),(573,62645041934840539475104434952243642416),(576,8301958157964865077381),(577,15101247543),(579,99135754568056224505733137),(581,1031425481684066356),(598,96718677764131257546350633),(602,1139531116677685405),(606,846777897297674292),(608,4464440867097980248089),(637,1139534415145738326),(675,1121496923536261172),(691,828760199582089268),(693,614075085788296564800222068788),(706,15436906723),(712,107599010140684363212816420),(714,963836297465217053),(715,9371774752391269875764),(730,1139516820879081524),(739,963857187447775257),(744,1121513967912951894),(748,869298094457782324),(749,68916889231292180689297460),(759,1040457422434017446),(767,7564070381167729320071),(771,16710696984),(780,100615985537171),(781,12987016787982040137801),(786,9187347846801478688820),(802,140202430685341),(804,126039814817694329013182484),(828,1121496923536334900),(833,1387177408666705940),(836,7932964725840985636894),(859,139652339056761),(866,8560329705974398378119),(867,1148554809747972148),(882,140200551833772),(890,16644489343),(911,131948912115776),(916,1387177408263856153),(927,1135012671898640540),(928,1787965337157812228),(935,3547445),(941,3547417),(948,986375740105851020),(951,3547433),(953,1783483730447679532),(965,3547457),(969,131955757621360),(970,1144000075715584025),(971,103366442246196),(974,89464679944432381115809817),(978,14610298737421724516418),(981,1148524020133584948),(984,1153051809688305837),(988,1085494519158989007),(989,257520848090887012944982867976),(990,3514721),(992,3416421),(995,100616321048628),(1000,3481969),(1011,131951194325124),(1017,9150553435095270719608),(1019,3383639),(1025,131956228079773),(1036,89464347812963213304201221),(1043,77078282130749906077515828),(1049,9408789837729701814422),(1065,9482747967854621810774),(1066,1148541614736023735),(1076,1711436585125765173),(1083,117658012614742),(1099,7674561691126296838279),(1102,1878104956851855461),(1103,812155164623856634980152320021),(1110,139654083846256),(1117,139654621478998),(1131,58337054081510423905058956),(1133,140204713058509),(1134,7647062701014435656743972065583121),(1135,963870386418819095),(1137,14362337366),(1140,7121298999747529793681),(1143,136903560446038),(1144,117659958968406),(1145,1031445275376517253),(1154,117658214146076),(1157,968375087236694163),(1160,136902083346496),(1174,1387212595857367081),(1193,1878056573977665577),(1194,1117012568181407864),(1195,1878060425221546020),(1200,9150409303414520447096),(1202,238048294379556),(1208,9408924972110761615519),(1230,136902084051008),(1243,1387177408263987241),(1244,206716306792489),(1246,136351656640599),(1268,3416445),(1274,9408965504507206820030),(1276,138555109851260),(1277,981885336094474395),(1279,9408708759741464232078),(1284,8053653528),(1291,9445881521099398504638),(1293,9408668240540568117398),(1294,833201119059836952),(1296,136354877866071),(1302,1031445274437066899),(1306,9408708772936409096342),(1309,16644882519),(1315,9408924951217289167007),(1321,4464621028124498665492),(1323,1387177409069359124),(1328,120959433859220),(1338,563003283292266521),(1341,89464237222577360865640473),(1344,4612194980714644938793),(1348,9408668240539762811033),(1354,126458199769116),(1361,262474118076966323544475885574),(1368,9408708772937214402710),(1375,1126024165750956215),(1385,1144046262788145343),(1386,963875879883816985),(1388,15436791929),(1390,137454121574547),(1392,7121271975400583823510),(1400,3514697),(1401,9408839379524156366998),(1402,1144019866924883993),(1408,855785096552194183),(1410,6789226065278367072392),(1412,99136086609449551411879961),(1421,106115154288692),(1426,126458199482470),(1427,125358687854692),(1432,67404108413587084887031944),(1434,8117414155484079988869),(1435,4868332964281059952613237246247048),(1440,105563586043929),(1442,7895909108658213396501),(1446,1153061709319880894),(1454,594278926303840326245927731336),(1465,1139543212379906212),(1470,963857191877664901),(1479,8523224525002106986646),(1482,1148522920622260288),(1502,75564874335441879278280861),(1511,1843224),(1516,1085494519158849702),(1537,99136086609449551411879953),(1541,14362787961),(1553,8560329705973458854023),(1563,16644751542),(1570,139653010104416),(1576,139654620708919),(1577,99136086640987943144554504),(1583,1139540462862303411),(1587,123159664599136),(1589,9150454357554480742416),(1597,869299739899117598),(1605,17047142521),(1606,139652406165576),(1618,999917328065290399),(1628,1387177408666705956),(1630,136351656697976),(1643,8523251546600273862791),(1645,136355548889175),(1664,8781690634858913194150),(1666,1139547059999326328),(1679,111225787599528250737033264),(1704,936845489248256133),(1726,8053768216),(1733,7895895594564756512854),(1740,16710811672),(1758,1126026915805282482),(1759,4612194980714980483113),(1760,126454038454296),(1763,9445881516150320775343),(1764,139653412798551),(1767,9408884439714182586569),(1774,8301967182756440096913),(1795,8892253978219175354504),(1801,1148557009375502556),(1808,1144001175227211801),(1809,9408663734191356371094),(1815,111225344864159682557190192),(1821,206716307120201),(1833,17047535737),(1849,1144037459110666265),(1854,127008962584740),(1859,1085497268072390852),(1873,111225344855152482161532969),(1889,59243416400319521383055493),(1891,5132068672287477190466748827205777),(1894,1035913686403563617),(1907,126456722808896),(1956,15436529751),(1964,7637857366808550580360),(1972,1153061709319626942),(1998,5030582332148280126112698943594616),(2009,74959046177398833338679416),(2016,1153060608063275196),(2018,139651466641528),(2019,139653077254264),(2028,1116979577060335641),(2033,9372026963314640625769),(2035,125908712800453),(2036,633901773564576422044139577501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d043cf81c712c9 0x13241e9811118a6 0x1ac3f380c10966 0x256c0cd881d00c2) (w 0x15144e385e7005a 0x1860278005130e 0x7446b813d02c5 0x4541c48b010fce)) (q (w 0x1e944d88061124a 0x10c027822f00fa 0x145c28c886d01da 0x15140d9825b0a22) (w 0x15411880191122 0x256c4ba84850bce 0x39449f802d1376 0x144c389c70022))) (q (q (w 0x6410a80be8033 0x4600880e5138e 0xa9443681a71039 0x8c438d8a47031a) (w 0x644436401980aa 0xc44d880db02da 0x224402a82310e36 0x4649f80110032)) (q (w 0x504033807500b5 0x144428c886d01da 0x58c1654019805a 0x2494118845307f2) (w 0x24fc01689cd0206 0x7607b801101fe 0x132458080230771 0x146443680ed0282)))) (q (q (q (w 0x2ac434b83890a22 0x14040a589fa8063 0x29c26489ff030e 0x3c40a0806b0046) (w 0xc6451082030fce 0x1a441c48a35022a 0x96a011cab10d2e 0x10e4ba89c70a8a)) (q (w 0xc402180231121 0x7408189250462 0x24fc0168005130e 0x7607b801101fe) (w 0x314452380db1441 0x144c3810f1122 0x1a4450b8a208047 0x8c438d8ab10712))) (q (q (w 0x261c00e8023124a 0x3fc49f802d000a 0x4601480f70022 0xd042888f9d0031) (w 0x24fc008834d10da 0xe5200cc02d0642 0x7657987090646 0x10044d880730049)) (q (w 0x1edc3fb818f000a 0x7429e85650c36 0x2ef415e80670032 0x5ec036804b028a) (w 0xe3c1dd8337036a 0x21b411889750682 0x24fc00880e5069a 0x7a00cc02d0642))))) (q (q (q (q (w 0x224411d8389066e 0x24fc01683210032 0x271c00882310682 0x5640180148033) (w 0x10405880dd0375 0xeec07581bf15e6 0x1a4418c401d871e 0xbec5588187014e)) (q (w 0x7408189250232 0x14f42a28891071e 0x8c41a08005130e 0x44072834d10da) (w 0x7607b802d127e 0xc6407688030991 0x1eec348869707a6 0x121408c80311562))) (q (q (w 0x7e1c48975138e 0x17400f819b1121 0x7e4e389750bce 0x130c6de81e31d85) (w 0x81c59a806b0976 0x524023896101ba 0xa64361822b0572 0x7c40e8c6b11d2)) (q (w 0x40c4928389050a 0xd0400c80f7003a 0x3941a6886d0462 0x66016893f0022) (w 0x6438d80fd186d 0x8c4072834d10da 0x4449f802d000a 0x1ac7d940118052)))) (q (q (q (w 0x760ae80728033 0xb5c14e8e0701c5 0x7e01680ed0ed2 0x7a011c53702a9) (w 0x7600883a3003a 0x5e438086531a09 0x12a00fc70d0d76 0x384c19a8585157e)) (q (w 0x2d34682840f0caa 0x1c3435d826d1ed2 0x6a4008402591b6 0x13241f180708063) (w 0x1914076807312aa 0x92459840418d1e 0x14d400a816905ae 0x298200ac08901da))) (q (q (w 0x99405b8e230892 0x641988b370112 0x18641cd83190136 0x2074448811b0046) (w 0x3b411d81b1033a 0x8c401685370d76 0x44018886d0ada 0x1c1432180408047)) (q (w 0x1061a289750e0e 0xb430c80190029 0x46419883450082 0x67440e88910736) (w 0x1cf41a3823b0362 0x271c2428023139a 0x4411883a3005a 0xc4436856d12ea)))))) (q (q (q (q (q (w 0x8e29b806e8033 0xb403580810039 0x224401181b1103a 0x21b400c8011033a) (w 0x23a00ec2310062 0x7401f40238a6e 0xcc424f8089112e 0x67444882310736)) (q (w 0x64018886d0476 0xb400881b1103a 0x57c68240118052 0x9437281d7084a) (w 0x13c40164019803e 0x26ba008c011132e 0x14143401d8d52 0x960018dc8803f))) (q (q (w 0x2472014c0031e91 0x142ca402d8d52 0xc3548ecc8063 0x76001801c807f) (w 0xfe018803f0021 0xfc35481330541 0x1454a80110062 0x25ea018c0110006)) (q (w 0xc400f403f821a 0xc627b884a803f 0x42020c6a90541 0x7e00f804389de) (w 0x20e2023c0031dcd 0x13cc4b6404b81d2 0x156247800a809f 0x220c407885301dd)))) (q (q (q (w 0x7c2e88197035a 0x14008800312fe 0x3d2202dc00515aa 0x1a9404f80ef0616) (w 0x7c49b81ad102a 0x4400181971112 0x7e02d86a9035e 0x4400f8005007d)) (q (w 0x12c0018dc0803f 0x7c00884f7000a 0xb0c36940058086 0x13bc4c7401192ae) (w 0x13a00fc6a90006 0x1a84002403f8006 0x12e09582a28087 0x12602481f300ad))) (q (q (w 0x3882027c69b0009 0x27441ac898b0096 0x21c413c80ba8097 0x1b2453a8d1f0e66) (w 0x1240f989a90096 0x10c49489b50d5e 0x1f7c3e889cb090a 0x10340278fe30d62)) (q (w 0x1a740278af5000a 0x95c0028c45000a 0x227c1634049800a 0x144403b83c10682) (w 0x4ac652853d0c36 0x1ef43f1874f0bd2 0x2bc458483ed090a 0xe1c00289b90fc2))))) (q (q (q (q (w 0x16e64580048097 0x22462f844d0439 0x14dc10b800b19ae 0x32941b284b50ac2) (w 0x21c463d88951042 0x68c0cb81ad1316 0x2c241f689d10d3e 0x144dc87e115e2)) (q (w 0x2082030c2e3136a 0xf2c02481ad0096 0x65c3998871112a 0x16c03086c90346) (w 0x124357804f1286 0x13c4e54049800a 0x1434e81af0092 0x1412b8005188a))) (q (q (w 0x12e0048c0a8093 0x13f202dc69f0009 0x1abc02480618012 0x30da024c005081a) (w 0x136c024406b8012 0x24c2037c0050796 0x136c1e5407189f6 0x2a8c40c810080eb)) (q (w 0xbd203ec1050ee6 0x1c44c4408583e2 0x10741b7892880e3 0x1c40a685c6811b) (w 0x23e00280091312 0x24c4048c38f03a9 0x243948a5710be 0xb9a04cc557000a)))) (q (q (q (w 0x14a4022409f8e3a 0xb4c7f380870f62 0x1438e8855045a 0x295c49840458b06) (w 0x245c1cd8ddd008a 0x3fc46e880f0086 0x17c529813912fa 0x1f8c3a7875b0132)) (q (w 0x1404780091c76 0x11603780490aae 0x332048c5570121 0x1a409482d70102) (w 0x10c48b861900c6 0x24c40d5880f010e 0x155c36480090122 0x14322852d01a6))) (q (q (w 0x28c0f78fe680c7 0x79c2c181c30b4a 0x118412c827f12fa 0x245c30c82731262) (w 0x14b432280630086 0x1dbc02280d3168a 0x1b240048e3b0fc6 0x1240378005011e)) (q (w 0x24c404f8c36808b 0x244bf86af032a 0x7ac1804063800a 0x84c3ce8299018a) (w 0x1f438e825d04f6 0xf5c498880f0712 0x64c42f80ff11be 0x2f40c58139032a))))))) (q (q (q (q (q (q (w 0x178c341806300be 0x1f8c3a7876f0eb6 0x220c4a489811c76 0x9a2034c0050012) (w 0x203c0438089001a 0xb4c18784810326 0x103438e838910aa 0x10c48b852d01a6)) (q (w 0x220c0348b4500c6 0x1244bf808f008a 0x36002806f0012 0x220c00681951261) (w 0x1bc004897f008a 0x36002869d000a 0x32008c9e90021 0x22b2006c0050d3e))) (q (q (w 0x1e4c00680050012 0xda2006c00d000a 0x14027884b0012 0x2412b400d801a) (w 0x12600280459072 0x18e4da801712fd 0x24a2034c3b31315 0x140218917002e)) (q (w 0x245c0048928802f 0x5e027801680df 0x8436286950125 0x6f40f9821f044a) (w 0x266a010c1f903b2 0x14004802115ea 0x2624106898a80fb 0x1403181d900fa)))) (q (q (q (w 0x26d4004897e80c7 0x20626d898a80fb 0x13c031807d0196 0x5e002800d002e) (w 0x18e4e880091311 0x5e002869f002d 0x13040f583ed17b1 0x3a1c0e183d3041e)) (q (w 0x17c2f4862716e6 0x21e4dc87e30ede 0x3fa400586511a01 0x118c1b281531f82) (w 0x24d429b87270516 0x24b4015408990c6 0x14357884d0ff6 0x56c07c81068057))) (q (q (w 0xae393802b0a6e 0xbe4019862f18bd 0x21f44048537171e 0xac1358b410d12) (w 0x29ec0f58197035a 0x1d3c3b786af0112 0x3404389b90fc6 0x6bc0d182e3000a)) (q (w 0x244cd80431252 0x5c027806300fa 0x6bc1784017800a 0x18c00b8c671316) (w 0x245a00bc005009e 0x136c241898b001e 0x13c03e8063002e 0x3e02d800d000a))))) (q (q (q (q (w 0x1ec19e80ab026d 0x17ac039818904a6 0x5e25787b90b06 0xae44180091129) (w 0xce4a180091261 0x7640b580211315 0x84350806e8043 0xf203dc0050066)) (q (w 0x5c0d689a90392 0x68c0cb88710056 0x1a400489c30066 0x1dbc02f85e90cce) (w 0x1f644f487e30e9e 0xb3c002807b1372 0x3433380690012 0x14027807d001e))) (q (q (w 0x25ec004899a801f 0x140048e72802f 0x25c4156403d89b6 0x1f4015803d1316) (w 0x3c006804300de 0x3c0ca8005009e 0x270a006c0050d3e 0x32007c9810012)) (q (w 0x1402280050d3a 0x2b82006c0050d3e 0x25ea01ec1250576 0x242c01a405f80e2) (w 0x24046899a806b 0x25f202fc06300be 0x4da031c9a90012 0x272a038c1b7145a)))) (q (q (q (w 0x323203dc9850012 0x14027800d0012 0x160c6118070810f 0x1c46e7880280e3) (w 0x1c60f681650b06 0x152044c0091ca5 0x70c73e40558932 0x53c0a68052811b)) (q (w 0x10c48b81af12f6 0x141ac898b05e2 0x140438b25009e 0x14e0028087034a) (w 0x3d640bf81470015 0x49c032809500ee 0xe1c33382170bfe 0x17e02f80328017))) (q (q (w 0x14e002869d00a5 0x1964b3800912f1 0x1de438800910bd 0x7cc0fc85ef0069) (w 0x262c0388108806b 0xcc021806f006a 0x1dc006806500fa 0x140298a75009e)) (q (w 0x1a74002869f035e 0x13b40324035800a 0x14006804f00e3 0x5a047c05b010f) (w 0x1404780918d36 0xa3a01ac05b006a 0x32e443485110386 0x27a43f1874f06e6)))))) (q (q (q (q (q (w 0x1374034408f8fb2 0x24e0028065035e 0x4406c844707b1 0x187c529859101be) (w 0x1dbc54081c90522 0x1f443ec87c10fc6 0x142f286b10fbe 0x2b6404682c48023)) (q (w 0x1f8c3a784dd000a 0x23600285e50d62 0x159406681bf1aa1 0x2c4018345013a) (w 0x262c407864500aa 0x199c0378c7b09ba 0x1940d686a10056 0x2341a080050066))) (q (q (w 0x1dc032801100c6 0x6bc007819714ea 0x21c00b80050126 0xd40298005001a) (w 0x124002869f009e 0x139c005c0050d3e 0x3e270800a801b 0xa1a008c4f512cd)) (q (w 0x34005802b89e2 0x100c0cc8136801b 0x19c0bd81610446 0x242c0b1869515a6) (w 0x13a400d82890876 0x1400481f9023e 0x24200dc00b063a 0x1434f8005001a)))) (q (q (q (w 0x2a240ce8882801b 0x7e4005823d1316 0x14027806f09c2 0x1434f800d0016) (w 0x6a006c0050d42 0x474010898b00ae 0x287402d806f0066 0x2c09980050086)) (q (w 0x36002869b001a 0x1a00dc00515b2 0x22400d4021819e 0x12006c005001a) (w 0x302a00dc00f069e 0x10e201ac005001e 0x13c4c580690046 0xa1c4c48035130a))) (q (q (w 0x9944194023801e 0x362c1f18b5d0992 0x186419883450136 0xe640ce801b0232) (w 0x1214751861d02fa 0x3b433384f512ce 0x1f440d8880f0a6e 0xd435886bb0fbe)) (q (w 0x2624027898b05e2 0x3c1438005001a 0x24b4763401b8016 0x6c4407801b164e) (w 0x14dc35887e30e9e 0x2c143890501da 0x262c17886bb0cce 0x140078989009e))))) (q (q (q (q (w 0xbc40d48023001a 0x14143804f1316 0x2c278800f1312 0x1cc7f380a08037) (w 0xe6c1a286450662 0x220c08c804f1316 0x26140d8880f033a 0x2c01a800f10be)) (q (w 0x8c4a9897c8047 0x1400686b10fb2 0x8e00d8347001e 0x8c021c3b30795) (w 0x3c1438005001e 0x99c00a83308047 0x362c256839b068a 0x18643c587d11316))) (q (q (w 0x1f7c027880f0232 0x1ac446e88830fc6 0x25f427a8967033a 0x1abc1d18dbf0e7a) (w 0x1b2401a8005001a 0x3c143885f0036 0x5601186670016 0xa34288806d08f5)) (q (w 0x20c010800704f2 0x362c0a081190812 0x5c439981150712 0x199c00d86c90d5e) (w 0x14358830901da 0xd427a8967090a 0x1e005800f050e 0x98c01b808f1545)))) (q (q (q (w 0x8441e985ab12fa 0x121c6018d1f1c5e 0x1c407828100ba 0x1d3c57887d1136e) (w 0x1f8c3f087df0ede 0x13d44b386b1090a 0x3407680151262 0x260401a82e3000a)) (q (w 0x3c143885f0036 0x2c27880230016 0x2c01581a9000f 0x10c0024015801e) (w 0x2c144414021801e 0x4540c880d31b16 0x23744c58649101e 0x259c358869b0fb2))) (q (q (w 0x199c540897d09ea 0x24c418488770042 0x14006800b002a 0x5643648035001e) (w 0x1a7c00d8007069a 0x13d41be4007800a 0x1c2f4800f0016 0x7a2002c00d000a)) (q (w 0x1ab46be4007823e 0xb72006c6a10017 0x2b2007c2b701ce 0x32f200ac00503fa) (w 0x14007401b85c6 0x860d78996801f 0x8e350800d09b6 0xb7c039869113e9)))))))) (q (q (q (q (q (q (q (w 0x35c2b181df11e6 0x273c0cb8891071e 0x95435589b10d4e 0x136c4cb8023127e) (w 0x34350886d046e 0x68c0064023800a 0x22c35089870046 0x3635686a1130e)) (q (w 0x8e002871d0451 0x1a015c69b00dd 0xaa003c00501e6 0x1f2015c69f001a) (w 0xac000869b0d3a 0x4b409b402b800a 0x76c0f0803d0916 0xacc42f885905fe))) (q (q (w 0x1a7c0154035800a 0x3400989248057 0x1fca01bc0050056 0xbfc0ed8ae10916) (w 0xacc4c38037127e 0x14006802b124a 0xac49280011476 0x3664000c005001a)) (q (w 0x23bc26f8000801b 0x40018f490002 0xde0dc81368057 0xf600280130055) (w 0x24c458d81a30069 0xac006803d09be 0xda006c0050002 0xacc1cd8a1b0242)))) (q (q (q (w 0x201ac005060a 0xd443e40378082 0xd60018079032e 0x4840cb81a31099) (w 0x5440fd81b9026e 0xf401b80351636 0xc14159848b001a 0x36002802b0002)) (q (w 0x137c00684ef050d 0x72c41c40018002 0x1416c400d800a 0xd600282dc8057) (w 0xbfa01bc00505b5 0x1416f403d800a 0x10e00282e08083 0x39a024c005046d))) (q (q (w 0x1407d404f800a 0x15600282b280a7 0xd7a02bc0050569 0x1425e405b800a) (w 0x18e002854680bb 0xcea033c005012d 0x142b3406d800a 0x1de002856a80e7)) (q (w 0x16d203cc005104d 0x142ec407d800a 0x21e00285da8107 0x1192044c0050191) (w 0x1403f408b800a 0x23600281b880ff 0xc5a047c00501a9 0x143124091800a))))) (q (q (q (q (w 0x25600286788127 0x165a04bc0050d8d 0x140914099800a 0x27600281668137) (w 0x1e5a04fc00502e9 0x143d540a1800a 0x29600280b88147 0x1f1a053c005077d)) (q (w 0x1409a40a9800a 0x2b60028b1a8157 0xc0a057c00501e5 0x1418240b1800a) (w 0x2de00281c4816b 0x73205cc00504a9 0x1402840bb800a 0x2f6002821880a3))) (q (q (w 0x74a05fc00503f9 0x1400940c1800a 0x316002823e8027 0x82a063c0050341) (w 0x1418640c9800a 0x336002810a8197 0x3d2067c00506cd 0x2e401b4005800a)) (q (w 0x34600b8996806f 0x81a019c033127d 0x24409b40d38e7e 0x14c09b40918142) (w 0x30401a40d5809e 0x13c05240d780a6 0x32c06b87f3026e 0x1c423808b018a)))) (q (q (q (w 0x1ba437a80550d36 0x1e37488bb0002 0x1e003869b132d 0x242021c0c10085) (w 0x2fc02a80cb019a 0x4dc0298042809f 0xde02480368087 0x2492021c0a10085)) (q (w 0x265c045801b009e 0x2f434d8847130e 0x137c003c001000e 0x352003c007085a) (w 0x1a00dc2f903ee 0x1cc0f240078d4a 0x14e04680d4809f 0x262039c4f304bd))) (q (q (w 0x24fa00dc0550036 0x136c003409989be 0x792003c6a511c6 0x5bc002804104a2) (w 0x2ea002c0010092 0x13c01a4041807a 0x2f442340358002 0x34c048404f927e)) (q (w 0x154001808d05ea 0x13b4043408d816a 0x2e429680050d2e 0x33402140058002) (w 0x4dc03c8adc8087 0x1541cc808480f3 0x35403c4085818a 0x31c113805c80f3)))))) (q (q (q (q (q (w 0xbe417a803b0dca 0x35c03f807903ee 0x17604280c500aa 0x35f403cc06b1915) (w 0x136c0d780d0810f 0x1c03c8087130e 0x1e60098079137a 0xac09b803b044d)) (q (w 0xae0628055001e 0x1e201dc6a91b31 0x245a026c04d09be 0x13448e84df0d52) (w 0x266a026c0790006 0x14a043c00709f2 0x6c06b80630056 0x13402a8051005e))) (q (q (w 0xe8c02e800700f2 0x13403c80030b0a 0x322c4e7401b8002 0x702029c007009b) (w 0x19c0fb81b5070a 0x35c041800f026e 0x6c4a180bf005e 0x3e003805300aa)) (q (w 0x31c104405380d6 0xdc05c80150d22 0x3247ec4015817e 0x6c49f804f001e) (w 0x14c00d804f07ee 0x1ae26d8c3680c7 0x14e0318053132e 0xbe45ca80c70055)))) (q (q (q (w 0x35c00d81f905ea 0x10a015c0c500aa 0xac2c2805d0146 0x40078053018a) (w 0x17400d899d001f 0x3c4a180030b0a 0xae00080070036 0xac01780ab0f29)) (q (w 0x266c003800f0062 0x15c00a4031800e 0xac38b8051006e 0x1ab40064015801e) (w 0x33c00d800f09be 0x1aa409f401b8036 0x6c00a800f09be 0xdc0d18864806f))) (q (q (w 0x5400780030036 0xc26f80b30062 0x30c09b4015801e 0x28c0668093013e) (w 0xac02a808500da 0x13bc0188015001e 0x13dc026400f801e 0x6e3508a08802b)) (q (w 0x1ba015c045108d 0x1c00d89250d3e 0x47c008401b8c0e 0x2f405780b1014a) (w 0x282400d869f0056 0x1ab404540118c0e 0xae000800f0037 0x4007801b0021))))) (q (q (q (q (w 0xde34f808a8063 0x3f14021c001001e 0x11600389790022 0x1c4bc84e30d6d) (w 0x14404389ce80a3 0x1c4bc80451336 0x22a028c04b008b 0x2492029c00f0002)) (q (w 0xc602884f30062 0xc402bc4f3132d 0xdc008403180a2 0x5a01bc001001e) (w 0xde00380370d3e 0x23a028c1af0021 0x1c7c279893f007a 0x174028805680bb))) (q (q (w 0xc60228031006e 0x22a022c69f00c9 0xfc4b480110d52 0x3c018803712ea) (w 0x5dc5be40118002 0x2941cc8dc7004e 0x254024807f006a 0x3c05a80550e26)) (q (w 0xc62768010804f 0x25d201bc69f00d1 0x4401884ef008a 0x544254011800e) (w 0x24a44cd801b000e 0x56000800f000e 0x4c4a180ad0f29 0x266c00a80a91096)))) (q (q (q (w 0x12c00ac007005e 0x13dc00589248037 0x2c0ee882e8017 0x182005c0130036) (w 0x6e099840d0d5e 0x3c018c9bd0115 0xac016403f8002 0x4045803f0006)) (q (w 0xa427e402b801e 0x4cc206808b0996 0x265a016c001001e 0x6c016891906f2) (w 0x4c00880150016 0x6604e80188037 0xb6027803b0541 0xee00d80150096))) (q (q (w 0x1c01bc009006d 0xa601489bc807f 0x1a2015c03f0055 0x24644cb84df0d5a) (w 0x5401d803f0056 0x52015c0070036 0xde003801b006e 0x222016c01b005a)) (q (w 0xee04c806d09a2 0x2b4013404589fa 0x2df406a8034804f 0x4cc01c806d0146) (w 0xe60078055016a 0x3c1cd80b70119 0x12401c801e8093 0xec0348045004e))))))) (q (q (q (q (q (w 0xb4099803f0032 0x103400a801b0056 0x35f2008c0070022 0x336a00ac00700f6) (w 0x5435489af0006 0xdc00e89c6802b 0x444ca80150116 0x132008c001001e)) (q (w 0x1ab4003898b09be 0x4200ac0071252 0x2f44a14019979e 0x3f1a00dc0071096) (w 0x76003801100ea 0x12c01484db11e1 0x4c00ec011003a 0x4404d8942803f))) (q (q (w 0x9e003801d003e 0x3542a88b7d0069 0x1b405180890082 0x13bc01f893f007a) (w 0x9c00780550266 0x4400c801f003a 0x271c66d807a8033 0x1c008801909de)) (q (w 0x5602580148023 0x3c000808b002d 0x273a00bc69f000e 0x66003899b0086) (w 0x640258031132d 0x16200cc001001e 0x3d2400780010116 0x22c068401d8006)))) (q (q (q (w 0x2c00b8020803f 0x5c009801c802f 0x2e03c84ef0016 0x13c004869f0019) (w 0x64006c00b0036 0x1c00f800c8027 0x24200bc00f0002 0x1f402d802f0146)) (q (w 0x132c20c803d13f2 0x2c0098055002e 0x2b44314019800e 0x24200dc001126a) (w 0x2b443880a3113a 0x760038055007a 0x26c200bc69f002d 0x146403380a707d6))) (q (q (w 0x28c436807701aa 0x269401e80ad00da 0x5c49f89cf132e 0x4400c801300aa) (w 0x4e00380010016 0x6a00bc00700e2 0x660058011003a 0x4a00bc69f002d)) (q (w 0x203a00dc0070102 0x6c0048023033e 0xcc02f803d0032 0x1f6400a856d0016) (w 0x3400980171c76 0x2634f80070022 0x207200ac06b0025 0x5401e8023033e))))) (q (q (w 0x24fc4e7800510da 0x2c00680130012 0x3664002c007001e 0x2c02989108013) (w 0x97a004c009000a 0x262c2228097081a 0xc008866709be 0x3c0008009000a)) (q (w 0x2c0234009800e 0x22005c009000a 0x1e0038005004a 0x443338073012d) (w 0x4002800b0006 0x7001e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h16 h28 h44 h59 h64 h106 h108 h122
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3899,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,Z1810,Z2685⟩,⟨⟨Z284,Z3969,Z284,Z284⟩,Z1201,Z2022,Z2906⟩,⟨⟨Z513,Z4043,Z513,Z513⟩,Z1422,(R u101 Z2304 101),(R Z3258 u123 123)⟩,⟨⟨(R Z772 u80 80),Z4127,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1582,(R Z2485 u80 80),Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1030,(R u108 Z1853 108),Z2767⟩,⟨⟨Z343,Z3986,Z343,Z343⟩,Z1226,Z2055,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z550,Z4060,Z550,Z550⟩,Z1439,Z2359,Z3302⟩,⟨⟨(R u16 Z789 16),Z4143,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1603,(R Z2589 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,Z1288,(R u106 Z2152 106),(R u121 Z3143 121)⟩,⟨⟨(R Z612 u80 80),Z4077,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1500,Z2387,Z3321⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4159,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1656 u80 80),(R Z2646 u123 123),Z3776⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,(R u21 Z1133 21),(R u37 Z1970 37),Z2855⟩,⟨⟨(R u106 Z489 106),Z4025,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1340 u122 122),(R u108 (R u106 Z2253 106) 108),(R Z3206 u122 122)⟩,⟨⟨Z706,Z4100,Z706,Z706⟩,Z1540,Z2426,Z3500⟩,⟨Z930,Z1754,Z2663,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,Z1815,Z2692⟩,⟨⟨Z288,Z3974,Z288,Z288⟩,Z1214,Z2030,Z2910⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,Z1426,(R u101 Z2316 101),(R Z3263 u123 123)⟩,⟨⟨Z776,Z4131,Z776,Z776⟩,Z1586,Z2560,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3921,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1039,(R u108 Z1859 108),Z2791⟩,⟨⟨(R Z350 u69 69),Z3992,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1230,Z2060,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z556,Z4064,Z556,Z556⟩,Z1445,(R u106 Z2366 106),Z3306⟩,⟨⟨(R u16 Z793 16),Z4147,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1634,Z2594,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z2813⟩,⟨⟨(R u65 Z441 65),Z4011,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R u106 Z2168 106) u122 122),Z3158⟩,⟨⟨Z650,Z4083,Z650,Z650⟩,Z1516,Z2400,Z3328⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,(R u37 (R u1 Z1672 1) 37),Z2651,Z3783⟩⟩,⟨⟨⟨Z177,Z3956,Z177,Z177⟩,(R u85 Z1158 85),(R u101 Z1987 101),(R Z2880 u64 64)⟩,⟨⟨Z496,Z4029,Z496,Z496⟩,Z1370,(R u108 Z2258 108),Z3211⟩,⟨⟨(R Z719 u80 80),Z4105,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1544,Z2430,Z3510⟩,⟨Z934,(R u106 Z1758 106),Z2667,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1014 u28 28),(R Z1839 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3978,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1218,Z2045,(R u121 Z2941 121)⟩,⟨⟨Z532,Z4051,Z532,Z532⟩,Z1430,Z2329,Z3294⟩,⟨⟨(R u16 Z781 16),Z4135,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1591,(R Z2567 u58 58),Z3635⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1890 101),Z2795⟩,⟨⟨Z382,Z3998,Z382,Z382⟩,Z1234,(R u121 (R u106 Z2096 106) 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z564,Z4069,Z564,Z564⟩,(R u85 Z1481 85),Z2371,Z3310⟩,⟨⟨(R u16 Z797 16),Z4151,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1641,Z2630,Z3742⟩⟩,⟨⟨⟨Z149,Z3942,Z149,Z149⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z2839⟩,⟨⟨Z455,Z4015,Z455,Z455⟩,Z1325,(R u108 Z2203 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4087,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1529,Z2414,Z3341⟩,⟨⟨Z922,Z4167,Z922,Z922⟩,(R u101 (R u65 Z1704 65) 101),Z2655,Z3829⟩⟩,⟨⟨⟨Z181,Z3960,Z181,Z181⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R Z2885 u64 64)⟩,⟨⟨(R u106 Z500 106),Z4033,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1381,(R u108 (R u106 Z2262 106) 108),Z3241⟩,⟨⟨Z724,Z4109,Z724,Z724⟩,Z1548,(R (R Z2456 u44 44) u64 64),Z3517⟩,⟨Z967,Z1773,Z2677,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,(R u108 Z1846 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z3982,Z333,Z333⟩,Z1222,Z2050,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z544,Z4056,Z544,Z544⟩,Z1435,Z2345,Z3298⟩,⟨⟨(R u16 Z785 16),Z4139,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1597,Z2580,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u101 Z1895 101),Z2799⟩,⟨⟨Z402,Z4002,Z402,Z402⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4073,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1488 85),Z2375,Z3314⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4155,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1650,(R Z2641 u123 123),Z3759⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,(R u85 Z1112 85),(R u101 Z1941 101),Z2849⟩,⟨⟨Z473,Z4019,Z473,Z473⟩,(R Z1336 u122 122),(R Z2222 u123 123),Z3186⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,Z1536,Z2420,Z3437⟩,⟨Z926,(R Z1734 u42 42),Z2659,Z3859⟩⟩,⟨⟨⟨Z189,Z3964,Z189,Z189⟩,Z1182,Z2011,Z2893⟩,⟨⟨(R u106 Z504 106),Z4038,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1391 u123 123),(R u108 Z2266 108),Z3251⟩,⟨⟨Z764,Z4113,Z764,Z764⟩,Z1552,(R u108 Z2472 108),Z3545⟩,⟨Z971,Z1799,Z2681,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,Z1811,Z2686⟩,⟨⟨Z285,Z3971,Z285,Z285⟩,Z1203,Z2025,Z2907⟩,⟨⟨Z516,Z4044,Z516,Z516⟩,Z1423,(R u101 Z2307 101),(R Z3259 u123 123)⟩,⟨⟨(R Z773 u80 80),Z4128,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1583,(R u121 Z2516 121),Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,Z1854,Z2768⟩,⟨⟨Z346,Z3987,Z346,Z346⟩,Z1227,Z2056,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z551,Z4061,Z551,Z551⟩,Z1440,(R u106 Z2361 106),Z3303⟩,⟨⟨(R u16 Z790 16),Z4144,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1606,(R Z2591 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z1905,Z2806⟩,⟨⟨(R u65 Z434 65),Z4008,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1305,(R u108 (R u106 Z2154 106) 108),(R u121 Z3144 121)⟩,⟨⟨Z645,Z4078,Z645,Z645⟩,Z1507,Z2388,Z3322⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,(R Z1657 u80 80),Z2647,Z3778⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,(R u21 Z1142 21),(R u37 Z1972 37),Z2856⟩,⟨⟨Z491,Z4026,Z491,Z491⟩,Z1341,(R u108 Z2254 108),(R Z3207 u122 122)⟩,⟨⟨Z707,Z4101,Z707,Z707⟩,Z1541,Z2427,Z3501⟩,⟨Z931,(R u106 Z1755 106),Z2664,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1011 u28 28),Z1817,Z2696⟩,⟨⟨Z290,Z3975,Z290,Z290⟩,Z1215,Z2031,Z2911⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,Z1427,(R u101 Z2317 101),Z3291⟩,⟨⟨(R u16 Z778 16),Z4132,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1587,(R (R Z2562 u49 49) u58 58),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1040,Z1867,Z2792⟩,⟨⟨(R Z352 u69 69),Z3993,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1231,Z2062,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,Z1446,(R u106 Z2367 106),Z3307⟩,⟨⟨(R u16 Z794 16),Z4148,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1636,Z2613,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1105 85),(R u101 Z1933 101),Z2832⟩,⟨⟨(R u65 Z443 65),Z4012,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1314 u28 28) u58 58),Z2170,Z3178⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,Z1518,Z2408,Z3331⟩,⟨⟨Z899,Z4164,Z899,Z899⟩,(R u101 (R u65 Z1692 65) 101),Z2652,Z3825⟩⟩,⟨⟨⟨Z178,Z3957,Z178,Z178⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R Z2881 u64 64)⟩,⟨⟨Z497,Z4030,Z497,Z497⟩,Z1372,(R u108 Z2259 108),(R u59 Z3228 59)⟩,⟨⟨(R Z720 u80 80),Z4106,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1545,Z2432,Z3512⟩,⟨Z936,Z1761,Z2674,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1015 u28 28),(R Z1842 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3979,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1219,Z2046,(R u121 Z2942 121)⟩,⟨⟨Z539,Z4052,Z539,Z539⟩,Z1431,Z2332,Z3295⟩,⟨⟨(R u16 Z782 16),Z4136,(R u16 Z782 16),(R u16 Z782 16)⟩,Z1592,Z2571,Z3641⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R u85 Z1061 85),(R u101 Z1891 101),Z2796⟩,⟨⟨Z395,Z3999,Z395,Z395⟩,(R u121 Z1265 121),(R u121 (R u106 Z2100 106) 121),(R u108 Z3095 108)⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,(R u85 Z1482 85),(R u106 Z2372 106),Z3311⟩,⟨⟨(R u16 Z801 16),Z4152,(R u16 Z801 16),(R u16 Z801 16)⟩,Z1643,Z2632,Z3752⟩⟩,⟨⟨⟨Z150,Z3943,Z150,Z150⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z2840⟩,⟨⟨Z459,Z4016,Z459,Z459⟩,Z1326,(R u108 Z2205 108),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4088,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1530,Z2416,Z3420⟩,⟨Z923,Z1712,Z2656,Z3830⟩⟩,⟨⟨⟨Z183,Z3961,Z183,Z183⟩,(R u85 Z1170 85),(R u101 Z1998 101),Z2886⟩,⟨⟨(R u106 Z501 106),Z4034,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1384,(R u108 (R u106 Z2263 106) 108),Z3245⟩,⟨⟨Z761,Z4110,Z761,Z761⟩,Z1549,(R u108 Z2462 108),Z3521⟩,⟨Z968,Z1774,Z2678,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,Z1848,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,Z3983,Z334,Z334⟩,Z1223,Z2051,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z545,Z4057,Z545,Z545⟩,Z1436,(R Z2351 u42 42),Z3299⟩,⟨⟨(R u16 Z786 16),Z4140,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1598,Z2583,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u101 Z1896 101),Z2801⟩,⟨⟨(R Z403 u80 80),Z4003,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1277 121),(R u108 (R u106 Z2144 106) 108),(R u121 Z3132 121)⟩,⟨⟨(R u108 Z595 108),Z4074,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u85 Z1490 85),Z2379,Z3315⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4156,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1653 u80 80),(R Z2642 u123 123),Z3760⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,Z1128,Z1957,Z2850⟩,⟨⟨(R Z484 u42 42),Z4021,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1337 u122 122),(R u108 (R u106 Z2250 106) 108),Z3192⟩,⟨⟨Z703,Z4097,Z703,Z703⟩,Z1537,Z2421,Z3439⟩,⟨Z927,(R Z1737 u42 42),Z2660,Z3860⟩⟩,⟨⟨⟨Z191,Z3965,Z191,Z191⟩,Z1189,Z2016,Z2894⟩,⟨⟨(R u106 Z505 106),Z4040,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1392 u123 123),(R u108 Z2268 108),Z3252⟩,⟨⟨Z765,Z4124,Z765,Z765⟩,Z1553,(R u108 Z2473 108),Z3551⟩,⟨Z972,Z1801,Z2682,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,Z1813,Z2688⟩,⟨⟨Z286,Z3972,Z286,Z286⟩,Z1206,Z2028,Z2908⟩,⟨⟨Z517,Z4045,Z517,Z517⟩,Z1424,(R u101 Z2310 101),(R Z3260 u123 123)⟩,⟨⟨(R Z774 u80 80),Z4129,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1584,Z2537,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3919,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1037,(R u108 Z1855 108),Z2771⟩,⟨⟨(R Z348 u69 69),Z3988,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1228,Z2057,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,Z1441,(R u106 Z2362 106),Z3304⟩,⟨⟨(R u16 Z791 16),Z4145,(R u16 Z791 16),(R u16 Z791 16)⟩,(R u16 Z1614 16),(R Z2592 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u37 Z1906 37),Z2811⟩,⟨⟨(R u65 Z437 65),Z4009,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u108 (R u106 Z2156 106) 108),(R u121 Z3150 121)⟩,⟨⟨Z647,Z4079,Z647,Z647⟩,Z1512,Z2389,Z3325⟩,⟨⟨Z894,Z4161,Z894,Z894⟩,(R Z1658 u80 80),Z2648,Z3780⟩⟩,⟨⟨⟨Z174,Z3954,Z174,Z174⟩,(R u85 Z1156 85),(R u101 Z1985 101),Z2858⟩,⟨⟨(R u106 Z492 106),Z4027,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1368,(R u108 Z2255 108),(R Z3209 u122 122)⟩,⟨⟨Z717,Z4102,Z717,Z717⟩,Z1542,Z2428,Z3505⟩,⟨Z932,(R u106 Z1756 106),Z2665,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1012,Z1818,Z2698⟩,⟨⟨Z291,Z3976,Z291,Z291⟩,Z1216,Z2043,(R u121 Z2939 121)⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,Z1428,(R u101 Z2322 101),Z3292⟩,⟨⟨(R u16 Z779 16),Z4133,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1588,(R (R Z2563 u49 49) u58 58),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1041,(R u37 (R Z1888 u5 5) 37),Z2793⟩,⟨⟨Z353,Z3994,Z353,Z353⟩,Z1232,Z2063,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z558,Z4066,Z558,Z558⟩,(R u85 Z1475 85),(R u106 Z2368 106),Z3308⟩,⟨⟨(R u16 Z795 16),Z4149,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1637,Z2626,Z3718⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,(R u85 Z1106 85),(R u101 Z1934 101),Z2837⟩,⟨⟨(R u65 Z447 65),Z4013,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1315,(R (R Z2192 u41 41) u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z654,Z4085,Z654,Z654⟩,Z1519,Z2411,Z3333⟩,⟨⟨Z920,Z4165,Z920,Z920⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3827⟩⟩,⟨⟨⟨Z179,Z3958,Z179,Z179⟩,(R u85 Z1166 85),(R u101 Z1995 101),Z2882⟩,⟨⟨(R u106 Z498 106),Z4031,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1373,(R u108 (R u106 Z2260 106) 108),Z3239⟩,⟨⟨(R Z721 u80 80),Z4107,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1546,Z2435,Z3514⟩,⟨Z945,Z1765,Z2675,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1017,(R Z1843 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z331,Z3980,Z331,Z331⟩,Z1220,Z2047,(R u121 Z2943 121)⟩,⟨⟨Z541,Z4053,Z541,Z541⟩,Z1432,Z2339,Z3296⟩,⟨⟨(R u16 Z783 16),Z4137,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1595,Z2574,Z3652⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1892 101),Z2797⟩,⟨⟨(R Z400 u80 80),Z4000,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u108 Z3097 108)⟩,⟨⟨(R u16 Z566 16),Z4071,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u85 Z1484 85),(R u106 Z2373 106),Z3312⟩,⟨⟨Z830,Z4153,Z830,Z830⟩,Z1645,Z2636,Z3756⟩⟩,⟨⟨⟨Z151,Z3944,Z151,Z151⟩,(R u85 Z1110 85),(R u101 Z1938 101),Z2841⟩,⟨⟨Z462,Z4017,Z462,Z462⟩,Z1328,Z2211,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z669 u69 69),Z4090,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1532,Z2417,Z3433⟩,⟨Z924,Z1724,Z2657,Z3832⟩⟩,⟨⟨⟨Z184,Z3962,Z184,Z184⟩,(R u85 Z1171 85),(R u101 Z2000 101),Z2887⟩,⟨⟨Z502,Z4035,Z502,Z502⟩,(R Z1389 u123 123),(R u108 (R u106 Z2264 106) 108),Z3246⟩,⟨⟨Z762,Z4111,Z762,Z762⟩,Z1550,(R u108 Z2466 108),Z3524⟩,⟨Z969,Z1775,Z2679,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3915,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1026,(R u108 Z1849 108),Z2753⟩,⟨⟨Z335,Z3984,Z335,Z335⟩,Z1224,Z2052,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z546,Z4058,Z546,Z546⟩,Z1437,(R u106 Z2356 106),Z3300⟩,⟨⟨(R u16 Z787 16),Z4141,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1599,Z2586,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3932,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u101 Z1898 101),Z2802⟩,⟨⟨(R Z404 u80 80),Z4004,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1280 121),(R u108 (R u106 Z2145 106) 108),(R u121 Z3137 121)⟩,⟨⟨(R u108 Z600 108),Z4075,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u85 Z1493 85),Z2382,Z3316⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4157,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1654,(R Z2644 u123 123),Z3762⟩⟩,⟨⟨⟨Z160,Z3949,Z160,Z160⟩,Z1129,(R u37 Z1959 37),Z2851⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,(R Z1338 u122 122),(R u108 (R u106 Z2251 106) 108),Z3193⟩,⟨⟨Z704,Z4098,Z704,Z704⟩,Z1538,Z2424,Z3473⟩,⟨Z928,Z1750,Z2661,Z3861⟩⟩,⟨⟨⟨Z192,Z3966,Z192,Z192⟩,Z1195,Z2017,Z2896⟩,⟨⟨Z506,Z4041,Z506,Z506⟩,(R Z1393 u123 123),(R u108 Z2274 108),Z3253⟩,⟨⟨Z766,Z4125,Z766,Z766⟩,Z1563,Z2475,Z3564⟩,⟨Z979,Z1808,Z2683,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,Z1814,Z2691⟩,⟨⟨Z287,Z3973,Z287,Z287⟩,Z1213,Z2029,Z2909⟩,⟨⟨Z518,Z4046,Z518,Z518⟩,Z1425,(R u101 Z2311 101),(R Z3262 u123 123)⟩,⟨⟨(R Z775 u80 80),Z4130,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1585,Z2541,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1038,(R u108 Z1858 108),Z2790⟩,⟨⟨(R Z349 u69 69),Z3990,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1229,Z2058,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,Z1444,Z2365,Z3305⟩,⟨⟨(R u16 Z792 16),Z4146,(R u16 Z792 16),(R u16 Z792 16)⟩,(R (R Z1628 u28 28) u64 64),(R Z2593 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u37 Z1910 37),Z2812⟩,⟨⟨(R u65 Z440 65),Z4010,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u108 (R u106 Z2158 106) 108),Z3155⟩,⟨⟨Z648,Z4080,Z648,Z648⟩,Z1513,Z2395,Z3327⟩,⟨⟨Z897,Z4162,Z897,Z897⟩,(R u37 (R u1 Z1666 1) 37),Z2649,Z3782⟩⟩,⟨⟨⟨Z175,Z3955,Z175,Z175⟩,(R u85 Z1157 85),(R u101 Z1986 101),Z2859⟩,⟨⟨(R u106 Z495 106),Z4028,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1369,(R u108 Z2256 108),(R Z3210 u122 122)⟩,⟨⟨(R Z718 u80 80),Z4104,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1543,Z2429,Z3509⟩,⟨Z933,Z1757,Z2666,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1013 u28 28),Z1825,Z2699⟩,⟨⟨Z293,Z3977,Z293,Z293⟩,Z1217,Z2044,(R u121 Z2940 121)⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,Z1429,Z2325,Z3293⟩,⟨⟨(R u16 Z780 16),Z4134,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1589,(R (R Z2565 u49 49) u58 58),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),Z2794⟩,⟨⟨(R u16 Z370 16),Z3997,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1233,(R u121 (R u106 Z2093 106) 121),Z3052⟩,⟨⟨Z560,Z4067,Z560,Z560⟩,(R u85 Z1478 85),Z2370,Z3309⟩,⟨⟨(R u16 Z796 16),Z4150,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1639,Z2627,Z3721⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,(R u85 Z1107 85),(R u101 Z1935 101),Z2838⟩,⟨⟨(R u65 Z449 65),Z4014,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1319,(R u108 Z2201 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z656,Z4086,Z656,Z656⟩,Z1527,Z2412,Z3339⟩,⟨⟨Z921,Z4166,Z921,Z921⟩,(R u101 (R u65 Z1703 65) 101),Z2654,Z3828⟩⟩,⟨⟨⟨Z180,Z3959,Z180,Z180⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R Z2884 u64 64)⟩,⟨⟨Z499,Z4032,Z499,Z499⟩,Z1375,(R u108 (R u106 Z2261 106) 108),Z3240⟩,⟨⟨(R Z723 u80 80),Z4108,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1547,(R u16 Z2450 16),Z3515⟩,⟨Z962,Z1770,Z2676,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3912,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,(R Z1844 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z332,Z3981,Z332,Z332⟩,Z1221,Z2049,(R u121 Z2944 121)⟩,⟨⟨Z543,Z4055,Z543,Z543⟩,Z1433,Z2343,Z3297⟩,⟨⟨(R u16 Z784 16),Z4138,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1596,Z2577,Z3653⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u101 Z1894 101),Z2798⟩,⟨⟨(R Z401 u80 80),Z4001,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u108 Z3098 108)⟩,⟨⟨(R u16 Z576 16),Z4072,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u85 Z1487 85),(R u106 Z2374 106),Z3313⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4154,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1647,Z2639,Z3758⟩⟩,⟨⟨⟨Z156,Z3945,Z156,Z156⟩,(R u85 Z1111 85),(R u101 Z1939 101),Z2842⟩,⟨⟨Z471,Z4018,Z471,Z471⟩,Z1331,Z2214,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4093,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1533,Z2418,Z3436⟩,⟨Z925,Z1728,Z2658,Z3854⟩⟩,⟨⟨⟨Z186,Z3963,Z186,Z186⟩,Z1180,Z2009,Z2892⟩,⟨⟨(R u106 Z503 106),Z4037,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1390 u123 123),(R u108 (R u106 Z2265 106) 108),Z3247⟩,⟨⟨Z763,Z4112,Z763,Z763⟩,Z1551,(R u108 Z2467 108),Z3525⟩,⟨Z970,Z1797,Z2680,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1029,(R u108 Z1852 108),Z2764⟩,⟨⟨Z336,Z3985,Z336,Z336⟩,Z1225,Z2053,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z548,Z4059,Z548,Z548⟩,Z1438,Z2358,Z3301⟩,⟨⟨(R u16 Z788 16),Z4142,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1600,(R Z2588 u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3933,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R u101 Z1901 101),Z2803⟩,⟨⟨(R Z405 u80 80),Z4006,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1282,(R u108 (R u106 Z2147 106) 108),(R u121 Z3138 121)⟩,⟨⟨(R u108 Z611 108),Z4076,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1496,Z2385,Z3319⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4158,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1655 u80 80),(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨Z161,Z3951,Z161,Z161⟩,(R u21 Z1130 21),(R u37 Z1961 37),Z2852⟩,⟨⟨Z488,Z4024,Z488,Z488⟩,(R Z1339 u122 122),(R u108 (R u106 Z2252 106) 108),(R Z3205 u122 122)⟩,⟨⟨Z705,Z4099,Z705,Z705⟩,Z1539,Z2425,Z3498⟩,⟨Z929,(R u106 Z1752 106),Z2662,Z3862⟩⟩,⟨⟨⟨Z193,Z3968,Z193,Z193⟩,Z1200,Z2019,Z2903⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,Z1421,Z2276,Z3257⟩,⟨⟨(R Z771 u80 80),Z4126,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1580,(R u108 Z2478 108),Z3566⟩,⟨Z980,Z1809,Z2684,Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
