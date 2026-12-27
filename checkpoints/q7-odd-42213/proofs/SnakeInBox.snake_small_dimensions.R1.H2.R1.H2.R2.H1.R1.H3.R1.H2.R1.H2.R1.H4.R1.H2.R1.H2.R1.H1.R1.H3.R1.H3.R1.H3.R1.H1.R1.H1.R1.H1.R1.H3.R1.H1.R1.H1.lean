import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2722853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 14362894422) (lf 106113677910173) (lf 106113677910173)) (lf 869299194305052832) (lf 53332690034775)) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 483373) (lf 16913358972) (lf 483373) (lf 483373)) (lf 647245) (lf 130857387475110)) (node (node (lf 954862087250813074) (lf 100066027552796) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607913) (lf 53331750363153) (lf 141303419363565)) (node (node (lf 981886983952629915) (lf 1335422) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311925) (lf 123709622509721) (lf 141304224555201))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1543577607) (lf 1543577607)) (node (lf 123708011454617) (lf 125357748158536) (lf 123708011454617) (lf 123708011454617)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 97316510998665) (lf 3408255) (lf 97316510998665) (lf 97316510998665)) (lf 4094009381) (lf 5436448837) (lf 1925347)) (node (node (lf 100615985504407) (lf 98966650126366) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674337476644) (lf 132506252353737) (lf 1859763)) (node (node (lf 6936696433977169445004) (lf 16912810108) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557073053) (lf 1794139) (lf 3293443))) (node (node (node (lf 40133852209159) (lf 3473749) (lf 40133852209159) (lf 40133852209159)) (node (lf 10773132750418740527108) (lf 14228111444) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 127007486189767) (lf 141302345490593)) (node (node (lf 12013723795) (lf 125353990062096) (lf 12013723795) (lf 12013723795)) (lf 3288719375) (lf 15906611405) (lf 130307497500845)) (node (node (lf 31337759301641) (lf 1376419) (lf 31337759301641) (lf 31337759301641)) (lf 104465887019158) (lf 51132995510293) (lf 17181909208)) (node (node (lf 122608365609119) (lf 105565330604086) (lf 122608365609119) (lf 122608365609119)) (lf 69823350956087) (lf 68725718605909) (lf 3457297))) (node (node (node (lf 756688309946753158) (lf 3539297) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 127005875364007) (lf 15301697636) (lf 127005875364007) (lf 127005875364007)) (lf 12101424440460528091144) (lf 1603340847951945796)) (node (node (lf 46732801155093) (lf 109961363914776) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446929) (lf 16040714439) (lf 132507192058031)) (node (node (lf 972865490711117960) (lf 15033172003) (lf 972865490711117960) (lf 972865490711117960)) (lf 12685107379) (lf 119311441748119) (lf 141304224653533)) (node (node (lf 53328528793625) (lf 109964048269376) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 123709890928845) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 876611) (lf 123705863954585) (lf 123705863954585)) (lf 1153027620231053472) (lf 69825498701911)) (node (node (lf 113809185431687) (lf 3539313) (lf 113809185431687) (lf 113809185431687)) (node (lf 1433773) (lf 138554572243056) (lf 1433773) (lf 1433773)) (lf 876635) (lf 57731273498697)) (node (node (lf 17044108140563) (lf 116558702215196) (lf 17044108140563) (lf 17044108140563)) (lf 12282405043) (lf 123709085573321) (lf 141303419347121)) (node (node (lf 51129237069845) (lf 1376323) (lf 51129237069845) (lf 51129237069845)) (lf 33538661785629) (lf 123709622493385) (lf 141303419248833))) (node (node (node (lf 9597689991) (lf 3457353) (lf 9597689991) (lf 9597689991)) (node (lf 8265006124671624773784) (lf 136352864600136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 954875284611965122) (lf 1004422578034032798)) (node (node (lf 7674566190327676371080) (lf 83572547584016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 6241755205) (lf 68727060930605)) (node (node (lf 118209782161559) (lf 109961766567966) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608667668) (lf 8855446076609906966728) (lf 991335)) (node (node (lf 8117414155484147122316) (lf 13087703092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 14967087323) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 3178845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229469349) (lf 14362173526) (lf 125906229469349) (lf 125906229469349)) (lf 127007083520135) (lf 9445746397716005191888)) (node (node (lf 7748434236364146507923) (lf 138548129792016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 10330320810210796666888) (lf 12215148598) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737953558581) (lf 1531274456545656852) (lf 16980598971)) (node (node (lf 8191075032088930599054) (lf 116560447045686) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823216705567) (lf 53332555702301) (lf 3293463))) (node (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 15301853284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912455614661) (lf 130307497681093)) (node (node (lf 86321931657363) (lf 125354526933016) (lf 86321931657363) (lf 86321931657363)) (lf 97318524493969) (lf 16040714383) (lf 1080995317913600174)) (node (node (lf 50031738724379) (lf 15436374118) (lf 50031738724379) (lf 50031738724379)) (lf 16845889723) (lf 122609976533143) (lf 1153060609606910172)) (node (node (lf 18143888220177) (lf 125357211287616) (lf 18143888220177) (lf 18143888220177)) (lf 11806208975238779568176) (lf 123709890863261) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 16643981379) (lf 88521223381137) (lf 88521223381137)) (lf 1614019) (lf 69825498701855)) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (node (lf 1532067) (lf 16912466044) (lf 1532067) (lf 1532067)) (lf 1794253) (lf 62129454227529)) (node (node (lf 47830836387863) (lf 126454307012636) (lf 47830836387863) (lf 47830836387863)) (lf 12282388627) (lf 123709085573265) (lf 1085498367919390896)) (node (node (lf 85837127663781805736230924) (lf 14362673238) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187741) (lf 119311307448473) (lf 1157563658807279808))) (node (node (node (lf 11208351879) (lf 3195211) (lf 11208351879) (lf 11208351879)) (node (lf 303139) (lf 123159530176596) (lf 303139) (lf 303139)) (lf 47834058006599) (lf 1585320401457348688)) (node (node (lf 7674638256168252833928) (lf 11275468816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 7315496973) (lf 139104396091621)) (node (node (lf 100615985488007) (lf 125354929586206) (lf 100615985488007) (lf 100615985488007)) (lf 99517749035156) (lf 8855446076609772716176) (lf 1040471)) (node (node (lf 52228882915351) (lf 123157382692916) (lf 52228882915351) (lf 52228882915351)) (lf 9298023808194401632412) (lf 16846151899) (lf 3547567))) (node (node (node (lf 110510650499207) (lf 3211615) (lf 110510650499207) (lf 110510650499207)) (node (lf 1026915284316102818) (lf 138552827412566) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 127008023044231) (lf 9445746397715736690848)) (node (node (lf 46730922074131) (lf 10200834072) (lf 46730922074131) (lf 46730922074131)) (lf 12819226767) (lf 6375989319) (lf 62129856897071)) (node (node (lf 84122774184073) (lf 1597475) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136281) (lf 990910679573217476) (lf 208915598770268)) (node (node (lf 8191210140077751713934) (lf 126456051843126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691372719) (lf 105181121531399715726917660) (lf 3424537))) (node (node (node (lf 9887797121270329483268) (lf 3309933) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318121808009) (lf 136354877866086) (lf 97318121808009) (lf 97318121808009)) (lf 119310502125705) (lf 125909249589412)) (node (node (lf 117108525670547) (lf 136349643374616) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849681) (lf 62127843434569) (lf 62129856913489)) (node (node (lf 102815008792731) (lf 1925283) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 999917878962077846) (lf 1153060608667254972)) (node (node (lf 53328528777233) (lf 131954281152576) (lf 53328528777233) (lf 53328528777233)) (lf 11806208974138999439392) (lf 139103053717661) (lf 3195179)))) (node (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938193) (lf 1597566) (lf 123705863938193) (lf 123705863938193)) (lf 1613893) (lf 123710025195679)) (node (node (lf 44533509398541) (lf 3506557) (lf 44533509398541) (lf 44533509398541)) (lf 3288703013) (lf 1925327) (lf 893035)) (node (node (lf 84023517546408279781031942) (lf 138548935098396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538930286629) (lf 114912724066449) (lf 2056419)) (node (node (lf 86322065875085) (lf 1376363) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021021) (lf 136904298930329) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 1859747) (lf 15772319828) (lf 1859747) (lf 1859747)) (lf 56630687948871) (lf 1585320401323032608)) (node (node (lf 10403094675) (lf 109960827043856) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 14027432077) (lf 139104396091565)) (node (node (lf 6715326495144419672198) (lf 136350046027806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841255) (lf 14698602707) (lf 712759)) (node (node (lf 86441664369572614550765582) (lf 131953475846196) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356244511) (lf 1810525) (lf 3293449))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 136354475212896) (lf 127005338443943) (lf 127005338443943)) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622097) (lf 14966989007) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 14227767331) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023577) (lf 990910679573102740) (lf 1711436585126035516)) (node (node (lf 35736342749213) (lf 136351656640566) (lf 35736342749213) (lf 35736342749213)) (lf 105015642808479) (lf 123709890977949) (lf 3244315))) (node (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 92919873962120) (lf 16108052592) (lf 92919873962120) (lf 92919873962120)) (lf 936859236700815496) (lf 131407143297191)) (node (node (lf 117110136316053) (lf 10469269532) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766673) (lf 62127843418185) (lf 13577312605488510992432)) (node (node (lf 102815008776339) (lf 16644333688) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504349) (lf 136903762043093) (lf 141304224751841)) (node (node (lf 53330676293657) (lf 13422362691) (lf 53330676293657) (lf 53330676293657)) (lf 141300197744817) (lf 9298167940976811344028) (lf 3326251))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 123705863954589) (lf 15033983072) (lf 123705863954589) (lf 123705863954589)) (lf 1153027620231151792) (lf 69825498701915)) (node (node (lf 25840603766799) (lf 3457393) (lf 25840603766799) (lf 25840603766799)) (node (lf 483375) (lf 1032299) (lf 483375) (lf 483375)) (lf 876621) (lf 1071983720075411622)) (node (node (lf 954862087519248530) (lf 105563585773596) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030800529) (lf 62127843385361) (lf 132507192107217)) (node (node (lf 981886983818403986) (lf 12080971828) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221912093) (lf 136903762043081) (lf 141303956250849))) (node (node (node (lf 4764803079) (lf 3375433) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454609) (lf 126457259802696) (lf 123708011454609) (lf 123708011454609)) (lf 125907840344261) (lf 122609976598687)) (node (node (lf 97317584773257) (lf 3441023) (lf 97317584773257) (lf 97317584773257)) (lf 3020201997) (lf 6241787981) (lf 2056427)) (node (node (lf 118208171548823) (lf 100066161770526) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674337476628) (lf 123709085524113) (lf 1728691)) (node (node (lf 8117288054694580748428) (lf 1376382) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472877) (lf 6376104027) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 3490133) (lf 13745036271621) (lf 13745036271621)) (node (lf 10773348923200854310916) (lf 123159664394326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 113812943986823) (lf 123709890961569)) (node (node (lf 14161207443) (lf 126453501706256) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 15906480269) (lf 139104127393965)) (node (node (lf 31338296188949) (lf 12080021539) (lf 31338296188949) (lf 31338296188949)) (lf 100617260679318) (lf 186923151433796) (lf 2040024)) (node (node (lf 105014032031887) (lf 12214362166) (lf 105014032031887) (lf 105014032031887)) (lf 35738356146207) (lf 53332555767885) (lf 3522833))) (node (node (node (lf 900803498022609030) (lf 3391845) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 127005875298439) (lf 131956697071716) (lf 127005875298439) (lf 127005875298439)) (lf 12101532526851584983048) (lf 1603340847951945764)) (node (node (lf 29139004465157) (lf 116558433779736) (lf 29139004465157) (lf 29139004465157)) (lf 11215908654132681342992) (lf 13893165199) (lf 132507191861423)) (node (node (lf 17044376608787) (lf 15033720928) (lf 17044376608787) (lf 17044376608787)) (lf 12685107355) (lf 122610110881991) (lf 141304224653501)) (node (node (lf 35736342749201) (lf 116561118134336) (lf 35736342749201) (lf 35736342749201)) (lf 35738356228129) (lf 139103322218709) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 106113677910161) (lf 1597547) (lf 106113677910161) (lf 106113677910161)) (lf 1153027620096835744) (lf 53332690001951)) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 1532077) (lf 16107159664) (lf 1532077) (lf 1532077)) (lf 12175328519692063703106) (lf 66528037642343)) (node (node (lf 30238247673875) (lf 117658213859356) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 132505178595529) (lf 132507057660081)) (node (node (lf 33537050976269) (lf 1597608) (lf 33537050976269) (lf 33537050976269)) (lf 68723570810925) (lf 136904298930389) (lf 1157563659344281824))) (node (node (node (lf 10134560903) (lf 3490121) (lf 10134560903) (lf 10134560903)) (node (lf 8265006124671624773776) (lf 138551887888456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1026932878649893058) (lf 1843297)) (node (node (lf 7674638247921714299016) (lf 85771570872336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 7315497029) (lf 68726792429645)) (node (node (lf 100615985488019) (lf 116558836432926) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 8855378520966094717072) (lf 991319)) (node (node (lf 8117414157133615890572) (lf 109963242962996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 16846135515) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 3277149) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 15772336214) (lf 125906229502117) (lf 125906229502117)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 1220629) (lf 9664708624) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 6376005711) (lf 1957999)) (node (node (lf 10330428900450345598996) (lf 12885426211) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772813337) (lf 119311307530389) (lf 16846119099)) (node (node (lf 8191210140627843104918) (lf 117659958689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216607263) (lf 68725987057693) (lf 3326231))) (node (node (node (lf 15944059559941) (lf 3539301) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318121824421) (lf 15435915366) (lf 97318121824421) (lf 97318121824421)) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 99516071190675) (lf 126454038577176) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 8781650092566125265038) (lf 1076488969238724782)) (node (node (lf 10404369013426366930962) (lf 876579) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12550824091) (lf 999917878962176198) (lf 1153060609606910140)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 11806208975238779568160) (lf 139103322218653) (lf 3227941)))) (node (node (node (node (lf 106663500726406) (lf 3473729) (lf 106663500726406) (lf 106663500726406)) (node (lf 106113677893785) (lf 16644595832) (lf 106113677893785) (lf 106113677893785)) (lf 1630403) (lf 69825364353055)) (node (node (lf 927837190414786694) (lf 3391869) (lf 927837190414786694) (lf 927837190414786694)) (lf 1925307) (lf 1925325) (lf 66527500738633)) (node (node (lf 30238247673863) (lf 10469859356) (lf 30238247673863) (lf 30238247673863)) (lf 12550824083) (lf 132505178595473) (lf 9445818464107209818288)) (node (node (lf 88521223397525) (lf 15033761888) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472891) (lf 136903762026649) (lf 1157561459784024256))) (node (node (node (lf 13355835527) (lf 3244363) (lf 13355835527) (lf 13355835527)) (node (lf 1351843) (lf 125358553464916) (lf 1351843) (lf 1351843)) (lf 56630151028807) (lf 1585320401457348640)) (node (node (lf 1204243) (lf 98965710602256) (lf 1204243) (lf 1204243)) (lf 11611185293) (lf 14027432133) (lf 132507057823949)) (node (node (lf 118208171532423) (lf 126454441230366) (lf 118208171532423) (lf 118208171532423)) (lf 846776247694688404) (lf 14430150867) (lf 1040439)) (node (node (lf 52231030431771) (lf 125356405981236) (lf 52231030431771) (lf 52231030431771)) (lf 9298010295745849426076) (lf 14967070875) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (node (lf 1026919682631049378) (lf 14362329174) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8486466157489772093634) (lf 9445746396616225063072)) (node (node (lf 29139004465171) (lf 10939990040) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 7449731143) (lf 69826572574799)) (node (node (lf 119307280507029) (lf 1597603) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542169) (lf 990910679573217428) (lf 208915598770236)) (node (node (lf 1318945) (lf 12214689846) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 105181121517887267174711324) (lf 3473689))) (node (node (node (lf 9887797121271134789636) (lf 3342701) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 792726454291169416) (lf 138553901154406) (lf 792726454291169416) (lf 792726454291169416)) (lf 119310502109321) (lf 129757741613220)) (node (node (lf 117110136283283) (lf 138548666662936) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 62128917192783) (lf 62129722695729)) (node (node (lf 120407194837147) (lf 16107044899) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026805) (lf 999917328870719638) (lf 69826438225983)) (node (node (lf 53330676293661) (lf 136352327729216) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421857) (lf 139103053652125) (lf 3244331)))) (node (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454621) (lf 116561655005256) (lf 123708011454621) (lf 123708011454621)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 44533509398537) (lf 3539325) (lf 44533509398537) (lf 44533509398537)) (lf 4094042157) (lf 1794243) (lf 909419)) (node (node (lf 100615582834835) (lf 10470015004) (lf 100615582834835) (lf 100615582834835)) (lf 33538930286613) (lf 132506252353741) (lf 2056403)) (node (node (lf 103914654638229) (lf 1925288) (lf 103914654638229) (lf 103914654638229)) (lf 106115557138605) (lf 136903761928345) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 98531217785703672605851654) (lf 123710025212065)) (node (node (lf 12013707411) (lf 116557896908816) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488437388) (lf 14832738501) (lf 132507057627309)) (node (node (lf 7895918115861830975622) (lf 138549069316126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 14430134419) (lf 2039929)) (node (node (lf 88521357615255) (lf 136351522422836) (lf 88521357615255) (lf 88521357615255)) (lf 69823350956091) (lf 53332555817045) (lf 3178765))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 100616656707719) (lf 138553498501216) (lf 100616656707719) (lf 100616656707719)) (lf 1646665) (lf 59930430971941)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446959) (lf 16040730831) (lf 69826438094895)) (node (node (lf 972865490711134356) (lf 14228414548) (lf 972865490711134356) (lf 972865490711134356)) (lf 1531963) (lf 1761367) (lf 141304224768237)) (node (node (lf 53328528793629) (lf 138550679928886) (lf 53328528793629) (lf 53328528793629)) (lf 864796144299327662) (lf 139103053766869) (lf 3277083))) (node (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768366002312) (lf 16643981419) (lf 96768366002312) (lf 96768366002312)) (lf 972888033719779464) (lf 130857387704518)) (node (node (lf 117110136348821) (lf 10940022812) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607917) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 120409073901723) (lf 16912449571) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 119311441764505) (lf 141304224751809)) (node (node (lf 53330676293649) (lf 13423370312) (lf 53330676293649) (lf 53330676293649)) (lf 141300197744801) (lf 9298167940976811278492) (lf 3178801))))) (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 88521357598865) (lf 15435874371) (lf 88521357598865) (lf 88521357598865)) (lf 1153027620231151776) (lf 53332690034719)) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (node (lf 876591) (lf 1925246) (lf 876591) (lf 876591)) (lf 745551) (lf 62129454243941)) (node (node (lf 954862087519273109) (lf 13087506460) (lf 954862087519273109) (lf 954862087519273109)) (lf 8855234388183685070992) (lf 62128917192721) (lf 141303419363505)) (node (node (lf 981886983952621714) (lf 12215189558) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311917) (lf 119311441666201) (lf 141303956250817))) (node (node (node (lf 1543626759) (lf 3408201) (lf 1543626759) (lf 1543626759)) (node (lf 7084274890716363292816) (lf 13422649416) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377215173) (lf 1008928926708973774)) (node (node (lf 114910844690577) (lf 3506559) (lf 114910844690577) (lf 114910844690577)) (lf 7315365933) (lf 7315529805) (lf 1941613)) (node (node (lf 100615582834823) (lf 105563719991326) (lf 100615582834823) (lf 100615582834823)) (lf 1387139475112755220) (lf 132505178546321) (lf 137454121795762)) (node (node (lf 8117414157133615939732) (lf 100067638165556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 6241869851) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 3539285) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517413531813) (lf 125358687682646) (lf 99517413531813) (lf 99517413531813)) (lf 127008023060679) (lf 141302345441489)) (node (node (lf 12013756563) (lf 131951059927056) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (node (lf 31338296188937) (lf 12080930868) (lf 31338296188937) (lf 31338296188937)) (lf 104465886920854) (lf 186923151433748) (lf 17181909208)) (node (node (lf 122606218076303) (lf 13087719478) (lf 122606218076303) (lf 122606218076303)) (lf 69823350956079) (lf 68725987057749) (lf 3227927))) (node (node (node (lf 900812294115631238) (lf 3424613) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 6715398561535624495238) (lf 136354743648356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12101532530700077023240) (lf 1603338648727093284)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914795126800) (lf 16040845519) (lf 131407143362735)) (node (node (lf 32437673631771) (lf 15301640227) (lf 32437673631771) (lf 32437673631771)) (lf 16845873339) (lf 122610110881943) (lf 141304224522429)) (node (node (lf 53328528793617) (lf 117660629778496) (lf 53328528793617) (lf 53328528793617)) (lf 35738221944865) (lf 123709890928797) (lf 3359007)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 16107044931) (lf 123705863954577) (lf 123705863954577)) (lf 565315) (lf 69825498701903)) (node (node (lf 113810124972175) (lf 3449251) (lf 113810124972175) (lf 113810124972175)) (node (lf 1433763) (lf 138555109113976) (lf 1433763) (lf 1433763)) (lf 1695949) (lf 62129454243913)) (node (node (lf 17044108140551) (lf 123155772080156) (lf 17044108140551) (lf 17044108140551)) (lf 12148170899) (lf 114912858284177) (lf 141303419117745)) (node (node (lf 85835946946058649289785356) (lf 13423149128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570810909) (lf 123709622493337) (lf 1157563659344281792))) (node (node (node (lf 11208302727) (lf 3539273) (lf 11208302727) (lf 11208302727)) (node (lf 8265006124671490523280) (lf 13422805064) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1026937276964839618) (lf 53332690051153)) (node (node (lf 7674638256168252850316) (lf 86871082516496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 5167947789) (lf 110016382146554406048989228)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (lf 103366241173668) (lf 8855446076609906966672) (lf 991287)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 14832853147) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 3293533) (lf 84122371432583) (lf 84122371432583)) (node (lf 810742502202319010) (lf 131955757547606) (lf 810742502202319010) (lf 810742502202319010)) (lf 118211393151111) (lf 9445746397716005191840)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 11745419407) (lf 7449747535) (lf 69826572574823)) (node (node (lf 10330428900450345598984) (lf 12886237248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953558553) (lf 121510599237829) (lf 1135045110511911098)) (node (node (lf 8191210140627843104910) (lf 123157516910646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691405495) (lf 68725718556749) (lf 3375385))) (node (node (node (lf 24740957921293) (lf 3342697) (lf 24740957921293) (lf 24740957921293)) (node (lf 92919941079177) (lf 15772467302) (lf 92919941079177) (lf 92919941079177)) (lf 110514274869385) (lf 129757741859012)) (node (node (lf 117108257235091) (lf 10201423896) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783057) (lf 1712209) (lf 1974385)) (node (node (lf 10404369013426501148690) (lf 1925155) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16845856923) (lf 999917878962176150) (lf 1153060609606779068)) (node (node (lf 53328528777241) (lf 12885778496) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779502624) (lf 139103053717709) (lf 3309861)))) (node (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 123705863938201) (lf 16913031292) (lf 123705863938201) (lf 123705863938201)) (lf 1728707) (lf 105785658223678075989245982)) (node (node (lf 927837191354310790) (lf 3416479) (lf 927837191354310790) (lf 927837191354310790)) (lf 1053944579064430754) (lf 1695939) (lf 66528037642313)) (node (node (lf 47830433718279) (lf 131951865233436) (lf 47830433718279) (lf 47830433718279)) (lf 6863008549520194945170) (lf 123709085556937) (lf 1153054011731607728)) (node (node (lf 103914654638235) (lf 15302197348) (lf 103914654638235) (lf 103914654638235)) (lf 103916399665309) (lf 136904298930377) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3260747) (lf 11208417415) (lf 11208417415)) (node (lf 1368227) (lf 126458065109076) (lf 1368227) (lf 1368227)) (lf 56630687899719) (lf 12986944728738600452128)) (node (node (lf 1812127763) (lf 100065222246416) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 14832771277) (lf 132507057823917)) (node (node (lf 118209782210711) (lf 10604077086) (lf 118209782210711) (lf 118209782210711)) (lf 103366241058964) (lf 14698586323) (lf 843863)) (node (node (lf 86441664369572614550798358) (lf 126455917625396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564735) (lf 16846119067) (lf 3178761))) (node (node (node (lf 110511187370119) (lf 3375457) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 7896134315035445444742) (lf 15504023779)) (node (node (lf 46732801122323) (lf 11275534360) (lf 46732801122323) (lf 46732801122323)) (lf 16040452239) (lf 7449862223) (lf 69826572574767)) (node (node (lf 119307280490633) (lf 13422362659) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023605) (lf 972894631594852500) (lf 208915598639164)) (node (node (lf 18144022470681) (lf 15772074038) (lf 18144022470681) (lf 18144022470681)) (lf 106115691307167) (lf 123709890978005) (lf 3490073))) (node (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768366002340) (lf 15436071014) (lf 96768366002340) (lf 96768366002340)) (lf 972891882211819716) (lf 1892455)) (node (node (lf 99516339658901) (lf 10201579544) (lf 99516339658901) (lf 99516339658901)) (lf 97318390276241) (lf 53331750412305) (lf 62129722499121)) (node (node (lf 102814874558611) (lf 16107462768) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026781) (lf 123709622509781) (lf 1720444884026638398)) (node (node (lf 35736342700049) (lf 138551351017536) (lf 35736342700049) (lf 35736342700049)) (lf 141300197744829) (lf 9298167940976811344076) (lf 3260715)))) (node (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 106113677861009) (lf 117661166649416) (lf 106113677861009) (lf 106113677861009)) (lf 55531042086981) (lf 123710025162911)) (node (node (lf 82209907356971112272592904) (lf 3359103) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288702989) (lf 1053962173398220994) (lf 1941739)) (node (node (lf 118207768879251) (lf 10940039198) (lf 118207768879251) (lf 118207768879251)) (lf 31339638464533) (lf 123709085556881) (lf 2056371)) (node (node (lf 121506840682645) (lf 16107503728) (lf 121506840682645) (lf 121506840682645)) (lf 106115557138589) (lf 8265118743802991411352) (lf 3252619))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 136353669906516) (lf 55528894341157) (lf 55528894341157)) (lf 98531217821735768159698950) (lf 123710025179297)) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 15906480325) (lf 139104127590605)) (node (node (lf 1253401) (lf 10604232734) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 14698569875) (lf 17181909208)) (node (node (lf 105014166282395) (lf 138550545711156) (lf 105014166282395) (lf 105014166282395)) (lf 35738356211759) (lf 68725987057755) (lf 3244301))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005875314855) (lf 15033417824) (lf 127005875314855) (lf 127005875314855)) (lf 57729796874249) (lf 57731139018789)) (node (node (lf 29138736029701) (lf 10201096216) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605713) (lf 14027448463) (lf 110620845065368920025317422)) (node (node (lf 972861642219094152) (lf 14362001443) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228341787) (lf 1540282755446259734) (lf 141304224768221)) (node (node (lf 18144022437905) (lf 12214845494) (lf 18144022437905) (lf 18144022437905)) (lf 864796144299262110) (lf 121510733455517) (lf 3326235))) (node (node (node (lf 112160656195725) (lf 3375473) (lf 112160656195725) (lf 112160656195725)) (node (lf 96768365985928) (lf 16644923512) (lf 96768365985928) (lf 96768365985928)) (lf 972891882211819656) (lf 130857387704486)) (node (node (lf 810733705035423890) (lf 11275567132) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030833297) (lf 53331750395921) (lf 13577312605488242360368)) (node (node (lf 120409073868947) (lf 16912769148) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977645) (lf 123709622509769) (lf 141304224686305)) (node (node (lf 88521357631641) (lf 14228676692) (lf 88521357631641) (lf 88521357631641)) (lf 106115557105825) (lf 9298167940976408625308) (lf 3211569))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910169) (lf 15436636262) (lf 106113677910169) (lf 106113677910169)) (lf 9445602264933595480224) (lf 53332690001999)) (node (node (lf 96216999387271) (lf 3506545) (lf 96216999387271) (lf 96216999387271)) (node (lf 10994736881380318609442) (lf 136355548954736) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 876623) (lf 66527500755045)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 101553901283135817486237712) (lf 141303419347153)) (node (node (lf 1286173) (lf 12886278208) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 136903762043033) (lf 141303956119745))) (node (node (node (lf 4764917767) (lf 3424585) (lf 4764917767) (lf 4764917767)) (node (lf 8264866511433774596240) (lf 131954818023496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377247941) (lf 1008928926708908190)) (node (node (lf 6493974569610265067656) (lf 3539327) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234829) (lf 5436448781) (lf 68727060930661)) (node (node (lf 118207768879239) (lf 13087522846) (lf 118207768879239) (lf 118207768879239)) (lf 1387141674136010772) (lf 132506252353681) (lf 1040505)) (node (node (lf 8117414157133615939724) (lf 105565196386356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 6376087579) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 118210990497927) (lf 141302345441441)) (node (node (lf 14161240211) (lf 136349106503696) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 84626873552489231146975240) (lf 12214255651) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 855784546461073558) (lf 186922681532436) (lf 16980599003)) (node (node (lf 7010483411371519295630) (lf 109963377180726) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 69823350956063) (lf 53332555767837) (lf 3277079))) (node (node (node (lf 900812294652502150) (lf 3457381) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8486285992611741450374) (lf 138553766936676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12101532530700077006856) (lf 13134568226422339960868)) (node (node (lf 46732801122309) (lf 123155503644696) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783081) (lf 14966972559) (lf 1080995317913796782)) (node (node (lf 50029859676187) (lf 15435874339) (lf 50029859676187) (lf 50029859676187)) (lf 12819325083) (lf 119311441649815) (lf 139104127525053)) (node (node (lf 53330676293663) (lf 123158187999296) (lf 53330676293663) (lf 53330676293663)) (lf 96716463925156082222497824) (lf 139103322218701) (lf 3522847)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 16107724912) (lf 123708011454623) (lf 123708011454623)) (lf 581699) (lf 53332689936415)) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (node (lf 1532079) (lf 16644030584) (lf 1532079) (lf 1532079)) (lf 1679555) (lf 66528037642341)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 132506252353743) (lf 1153054011731837136)) (node (node (lf 85837127663781805736280084) (lf 14228455508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187765) (lf 136903762026697) (lf 1157563659344150720))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 53332690051105)) (node (node (lf 7674638256168252850312) (lf 10939924496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 7315628109) (lf 110016824868412175078228012)) (node (node (lf 118209782145171) (lf 123155906297886) (lf 118209782145171) (lf 118209782145171)) (lf 103366241173652) (lf 8855446076609906933904) (lf 1040487)) (node (node (lf 34636696870935) (lf 117659824472116) (lf 34636696870935) (lf 34636696870935)) (lf 7084401006900703232156) (lf 14967070931) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 3342685) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526040113757855906) (lf 136353804124246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 127007486173319) (lf 9445746397716005126304)) (node (node (lf 29138736029715) (lf 86871619387416) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 5436465167) (lf 62129856897103)) (node (node (lf 10330428900450345582600) (lf 548899) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524816023607) (lf 121510599237781) (lf 2072701)) (node (node (lf 8191210140627843072142) (lf 125356540198966) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691405471) (lf 68725718556701) (lf 3408153))) (node (node (node (lf 42333143965709) (lf 3178861) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121824393) (lf 131956831289446) (lf 97318121824393) (lf 97318121824393)) (lf 114912455614601) (lf 129757741858980)) (node (node (lf 99516339626131) (lf 131951596797976) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 53331750412361) (lf 62129856946257)) (node (node (lf 87421711769747) (lf 1335403) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 972895731106496662) (lf 1139548160517701820)) (node (node (lf 35736342732817) (lf 15772155968) (lf 35736342732817) (lf 35736342732817)) (lf 11806208975238511067168) (lf 121510330736797) (lf 3162411)))) (node (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 1032259) (lf 106113677893777) (lf 106113677893777)) (lf 1859779) (lf 123710025195735)) (node (node (lf 26939175837705) (lf 3441021) (lf 26939175837705) (lf 26939175837705)) (lf 1417261) (lf 1794255) (lf 13282196226605860044872)) (node (node (lf 47832447000599) (lf 136349911810076) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 132505178579145) (lf 1153054011597390000)) (node (node (lf 121506840682651) (lf 15436415078) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021045) (lf 123709622395033) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3293515) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 14227955796) (lf 1466531) (lf 1466531)) (lf 47833655336967) (lf 1585320401457250336)) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 15906513101) (lf 139104396091597)) (node (node (lf 118209782145159) (lf 131951999451166) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 14295916691) (lf 843831)) (node (node (lf 86441664369572614550798350) (lf 12080472116) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356244535) (lf 9224371956933029675162) (lf 3211529))) (node (node (node (lf 110512261111943) (lf 3408225) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218610196615) (lf 15033262176) (lf 96218610196615) (lf 96218610196615)) (lf 8486430125394151096454) (lf 8634112179769926238370)) (node (node (lf 15944596496389) (lf 98966247473176) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 14027448519) (lf 69826438291535)) (node (node (lf 720660063086346376) (lf 13423108168) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279119897) (lf 990909030104334484) (lf 1711436585126035516)) (node (node (lf 18144022470673) (lf 131953610063926) (lf 18144022470673) (lf 18144022470673)) (lf 105015911309471) (lf 139103322218715) (lf 3522841))) (node (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 16107044971) (lf 792726454291169416) (lf 792726454291169416)) (lf 7969930299079227113608) (lf 127008828350631)) (node (node (lf 117108525703317) (lf 86871887822876) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 53331750395977) (lf 13577312605488510992464)) (node (node (lf 120407060603027) (lf 16643981347) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311931) (lf 119311441764553) (lf 141304224751857)) (node (node (lf 53328528744465) (lf 12885934144) (lf 53328528744465) (lf 53328528744465)) (lf 106115691323553) (lf 8265136760400524181660) (lf 3309867)))) (node (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 123705863905425) (lf 123158724870216) (lf 123705863905425) (lf 123705863905425)) (lf 97926681079912863791333380) (lf 123710025097375)) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315267629) (lf 1679437) (lf 1958123)) (node (node (lf 87421443301511) (lf 11275583518) (lf 87421443301511) (lf 87421443301511)) (lf 33538661720085) (lf 132505178579089) (lf 1859795)) (node (node (lf 121508719730829) (lf 16644374648) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472885) (lf 9150593986187708924056) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3424597) (lf 13745036271623) (lf 13745036271623)) (node (lf 55528894275589) (lf 138552693194836) (lf 55528894275589) (lf 55528894275589)) (lf 118211393167559) (lf 123710025113761)) (node (node (lf 10403111059) (lf 123154966773776) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 13758931085) (lf 139104127590573)) (node (node (lf 31338296188951) (lf 1376291) (lf 31338296188951) (lf 31338296188951)) (lf 104465887019174) (lf 1744981) (lf 2097401)) (node (node (lf 105014166282391) (lf 12080627764) (lf 105014166282391) (lf 105014166282391)) (lf 35738356211743) (lf 53332555816989) (lf 3293453))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774343) (lf 126459138850916) (lf 127004935774343) (lf 127004935774343)) (lf 12101532530700077023300) (lf 59930162274341)) (node (node (lf 46730922074117) (lf 13087473688) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446957) (lf 14966972615) (lf 132507192058063)) (node (node (lf 972865490711134344) (lf 14362632278) (lf 972865490711134344) (lf 972865490711134344)) (lf 12819341499) (lf 119311441748167) (lf 141304224768189)) (node (node (lf 35736342749209) (lf 13087801408) (lf 35736342749209) (lf 35736342749209)) (lf 860289795624386718) (lf 139103053766813) (lf 3440925))) (node (node (node (lf 112161730035853) (lf 3408241) (lf 112161730035853) (lf 112161730035853)) (node (lf 385069) (lf 16912449643) (lf 385069) (lf 385069)) (lf 972891882211803272) (lf 127008761233574)) (node (node (lf 954848893111279762) (lf 98966515908636) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751733905) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 837756402579759250) (lf 1032227) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977629) (lf 136904298930391) (lf 141304224686273)) (node (node (lf 88521357631633) (lf 14362001475) (lf 88521357631633) (lf 88521357631633)) (lf 141300197630113) (lf 1826911) (lf 3244337))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdfc3b785f1122d 0x223442c4a9386e2 0xc241a04a958fa2 0x1eac44b8750952f) (w 0x1a4433388651533 0x218a54dc6a70836 0x2a7e43f8a9d912a 0x1f343d988470ab9)) (q (w 0xc8a550c14d0f67 0x227c4234aa381c2 0x2a9e44a8892954b 0x2aae3a88aa990ae) (w 0xb540494aad8c66 0x2ac6390867c955f 0x1da42a886b10855 0x5fa559c5350e8e))) (q (q (w 0x6120c9c1930172 0x68e0d181ab06c6 0x2ad62a980f10025 0x15c255bc89f1139) (w 0x21fa55cc61b087e 0x3641914abb954e 0x60a55fc37f157b 0xa52560c311061e)) (q (w 0x57a1eac3cf07aa 0x163c4d64ac3840e 0x278a562c9bb1356 0x2b1e4f989e10b1e) (w 0x2b262c9859b1435 0x2b2451485911479 0x23842c788e29593 0x287a564cac911e2)))) (q (q (q (w 0x28a2565c59b0b32 0x2b2e5658a590b2e 0x23c4470859511cd 0x22343ef4acb9596) (w 0x225440747df900a 0x2a443bd89f6959b 0x2b464488830959f 0x2274569c89f10a9)) (q (w 0x22344024ad58c6e 0x2b5e42b8634900b 0x20543d7885d0c6d 0x2b6e5678a8e95b3) (w 0x215c56ec8951079 0x2b4e569884695bf 0x20f43d488570c71 0x2b8e40783ec95c3))) (q (q (w 0x1114572c25d0cfd 0x2ba642f885c95cf 0x2b344014aeb902a 0xc92577c3e715db) (w 0x2bce3d48af19006 0x20fa57ac4450add 0x225442b4af7911a 0x2bee210855095f3)) (q (w 0xea57ec4470ae1 0x227c4064aff84be 0x2c0e12282949603 0x1562582c2f30529) (w 0xc042054b078842 0x2c2e0fe81c89613 0x1dba586c5210ca5 0x21f2587c5b90d4a))))) (q (q (q (q (w 0x1ac43b8487d913e 0x1e8e3d187c89623 0x1f823e4c71d0ed5 0x214c41b47e18f5e) (w 0x2c4e143848b0fee 0xcba58ac25b0685 0x2c660798b17861a 0x100a58dc0f30025)) (q (w 0x111c0094b1d8602 0x2c861cf876c963f 0x1fe614387a70ff1 0xd12591c5330aa5) (w 0x3a40ab4b2584b6 0x2ca61888340964f 0x2a3a595c25b0075 0x1d2414a4b2d8e62))) (q (q (w 0x1f1644587c4965f 0x1272598c5f10aa5 0xcba599c5dd0bde 0x12cc23e4b358612) (w 0x1e9c3e54b3788f6 0x2ce615482948f97 0x4a59dc8951005 0x1dc2509c9791426)) (q (w 0x2cfe2f98b3d8d6e 0x210c5a0c85f100d 0x2d162a383251687 0x166c5274b478692) (w 0x161c50e4b498b0a 0x21025a4cb491452 0x151c5a5c867110a 0xc440094b4d8cca)))) (q (q (q (w 0x2d4612e8680969f 0xd125a9c3ab065d 0x20f42a34b5584aa 0x2c0444e4b578f52) (w 0x2d6657085489603 0x2c7a421c85f1085 0x19043b64b1f8826 0x8cc11a82788c83)) (q (w 0x2d76352877096b7 0xd0a5afc61d0ae1 0x1d1c2db4b618e46 0x2d962f3864896c7) (w 0xa1a5b3c5df0939 0x21f444e47f78fee 0x227612f827a90fb 0x1c525b4c4e10dd5))) (q (q (w 0x2d3c1a14b6b8f12 0x16da5a7c25d0892 0x4a5b6c53d02ee 0x252248ec91d124e) (w 0x249e11a82370686 0x4a5a9c30916a5 0x9ea5b7c1250236 0x2dbc4ee4b718602)) (q (w 0xe942054b739432 0x1ccc5164b758426 0x2016402889696ef 0x2dee3aa8b798646) (w 0x2df606c85cb071a 0x225a55acb331569 0x20143aa4b33911a 0x1d525c0c32916ff)))))) (q (q (q (q (q (w 0x14dc0094b838b96 0x2c1a5c3cab5170b 0x2bb41914b898bde 0x2e3612e89909717) (w 0x224a5c7c87f0dfd 0x2e4e1f58b91959a 0x1b1a5cac25d131d 0x16cc3124b97897a)) (q (w 0x71e0e781c709be 0x1896392875d0aa5 0x1c925ccc4250ce1 0x163c3a14b9b8e96) (w 0x2e7e39888f4973b 0x233a5d0c1d1119d 0x14cc55a4ba383ce 0xe411a841308aa))) (q (q (w 0x2e961e383ee956b 0x22344134ba783ce 0x11945d5c8591753 0xad43634bad8c6e) (w 0x9f25d7c66d0ce2 0x2ec636382af056a 0x2ece1cb83a90529 0x1c941a083690e99)) (q (w 0x1cc44724bb58622 0x2ee65558630976f 0x18e45ddcaa90ea9 0x2c0e5818330977b) (w 0x19825dfc88b1065 0x20945e0c7a910c6 0xc241984bc388be 0x20f444a8824978b)))) (q (q (q (w 0x1d0a5e4c45f178f 0x177c2db4bcb8b3a 0x1ccc46c4bcd82e6 0x23d446a825d179f) (w 0x2f4e185829497a3 0x19ba5eac6bd0cd9 0x1d243924bd78d7a 0x4c14a8bd98626)) (q (w 0x2f6e35e866f048e 0xa525eec1d3039d 0x2d9a5efc399075a 0x2e40094b678be6) (w 0x2d9c5ef81ab034e 0x4c3a38b6c97c3 0x2d9c5f08077093a 0x2f8e11a82cd0126))) (q (q (w 0x73c0e4836707b5 0x1e963d387a487b7 0x20ba3d3c30d0191 0x2f9624587bb111e) (w 0x19c41578709172d 0x2e5e124866f04fa 0x100406581d316b1 0xdb41b287910192)) (q (w 0x159c189872506d2 0x9ac3a180130abe 0x1b0425e82950ce2 0x8d431584131762) (w 0xd9419646c18072 0xbdc14a830b0e4a 0x20f42a14be784fa 0xac414a4be98f52))))) (q (q (q (q (w 0x2a5c198832f07ae 0x3bc58b4beb8612 0x2d4a5f6c013162f 0xc3c14a4bef81de) (w 0x171c072854497e3 0x1274361829497e7 0x1dc43b687470e92 0x200a5facb6717be)) (q (w 0x2aa431c4af995f2 0x10125fcc75117ef 0x1ce44d74bfb879a 0x2b7c3194bfd934a) (w 0x2be657c832297ff 0x30064e786a713ad 0xfaa5c9cb930ea9 0x30161918c0395da))) (q (q (w 0x18e2603c0e10a89 0x1ce44d24c0989fe 0x2eee5dd86329817 0x1d4a606c5790e79) (w 0x1cc44d14c0f9722 0x304e39989d69823 0x20aa60ac7331309 0x1ce44ee482b90be)) (q (w 0x1f5a60cc731182f 0x306e0a787d78f62 0x102c20483a107a9 0x141431b4c1d8402) (w 0x308639989be983f 0x2692611c41b0a85 0x36c47f4c258e66 0x30a657b8896984f)))) (q (q (q (w 0x1064615c7510a92 0x30b633786710d4a 0x30be1c08b7f1545 0x30c644c88430a89) (w 0x17141c08c338eaa 0x1e6c0034c3581c2 0x2f1c230479b8f3a 0xb14201479d8a92)) (q (w 0x1a943a84bc78596 0x5c40e54c378cde 0x30ee1b887549873 0x294a61ec731135d) (w 0x1ccc4e34c3f8e72 0x1c4425984289883 0x127429c8b9a9887 0x1a7435a86b3052a))) (q (q (w 0x26ac20d89b29737 0x311e1c08b7a988b 0x1d4427686a50e21 0x215c44b8c498c72) (w 0x20f441f87a90f56 0x106c4e34c4b8b8a 0x9744c64c4d939e 0x1ab432c841b189a)) (q (w 0x122c417879710de 0x1a6425586030c1a 0x1d543a88633070a 0x1ea43d7889310ba) (w 0x17141f7880f102a 0x2174624486f881a 0x20543d487af1126 0x23f23d7c5c5101e))))))) (q (q (q (q (q (q (w 0xc24197801301de 0x3114626825d10bb 0x2c5c4804c49846a 0x2176124885d0026) (w 0x313e4d2825d1305 0xe1c624867110ba 0xb5c3d783eb06e2 0x7e411a873310de)) (q (w 0x1d3c1f087910dda 0x171461784190c56 0x9845f883408f5f 0x9244c2485d846a) (w 0x159c42e886f934a 0x1ad43a186710d3a 0x312620c86770cda 0x313454b85670e85))) (q (q (w 0xed41e08c49188a 0xe42098c2f0f5e 0x171422286770cf2 0x18ac3a783e10f22) (w 0x263420d89948f5f 0x3146626825d1893 0x98442e83391735 0xce634e86b5046a)) (q (w 0x1d0c338856710de 0xd4c1a68c510cda 0x19dc20984190f5e 0xf843c8844b088a) (w 0x26923d7c62b0e9e 0xa542a4830b01c2 0x1c2435a8b9b1896 0x310a437c9d50b8a)))) (q (q (q (w 0x21bc336866f04d6 0x261429f823504b2 0x111433b86790826 0x1e440fc87330896) (w 0x21be315874f07c2 0x10a424884931769 0xce45cdc66d0026 0x1d0c2b3855f10de)) (q (w 0x19dc01c82350826 0x1e4429f844b088a 0x1ebc315874f07c2 0xdc459a89828673) (w 0x215c3d488930eaa 0x152427680e10c72 0x21be2e28c4b0e22 0x2a5c35183690529))) (q (q (w 0x93e12783090e4a 0x312c43780cb0a91 0xaa4127486f8b8a 0x2ed6184832c849f) (w 0xe044d585011165 0x20fc3d588970eaa 0x310e2e28b590a92 0x310c629c0e11305)) (q (w 0x7e417e82ab176a 0xc3c1b487249887 0x98411a829510ba 0x93c621899b18ab) (w 0x8d42b3855f10de 0x7e422286770cf2 0x311a127c26104ba 0x260c437c0e106a6))))) (q (q (q (q (w 0x3092623c5c51887 0x17144378c4704ba 0x313e1a68c4e988f 0x8d4135826f17cd) (w 0x315e186801297cf 0x1d541b88c59865e 0x18e442b87a91126 0x1c442a484ed0196)) (q (w 0x8d44ea8be71896 0x7e412c87330b8a 0x316e625854297cf 0x93c5f38265058a) (w 0x104c62387430abe 0x19dc33c8039046a 0xf843c881f90b8a 0xce43d7862b0e9e))) (q (q (w 0xce612c8294849f 0x1ebc127870918b5 0x18ac1f081f90f22 0x1cfc3a78bd10cf2) (w 0x314c2a4424f8b8a 0x1d4444b87ab107e 0x1a9c3c289b88e13 0x261a3d7c9b3134e)) (q (w 0x1a9c4ce8be78f0a 0x1c263848c47932a 0x1d0c2b3855f1735 0x1a943848b9b8826) (w 0x20fc3d588970ea2 0x19dc01c82350a86 0x97429f84450e9e 0x159c2af8c548e13)))) (q (q (q (w 0x19c43a1869d056a 0x1c2420c8c510cda 0x17142228677066e 0x314e60389a48e13) (w 0x316e070834b0649 0x1eac41f873318a5 0x19b43528751112e 0x1ec44044c538b8a)) (q (w 0x261417f80b08f63 0xf425984bf116a 0x1e7421481d303ee 0x3844eb84ff16b2) (w 0x27044d289c70f0a 0x104c62984190e66 0x20262e2853f085e 0x1e1441f8c011531))) (q (q (w 0x1e72600c9c10a8a 0x1ccc6004c5389fe 0x31762e280e11803 0x13fc3d4882508bd) (w 0x1d444dc88930d22 0x269c3d78c450f0a 0x202462e89ab1366 0x111433b842f0e12)) (q (w 0x93c39f8bd10b8a 0x1ebe1258bb48e13 0x19bc33884bd0851 0x2e6c13248098492) (w 0x1244392874d051e 0x4c214853b061a 0xe411a84130cda 0x2e6e39989c09127)))))) (q (q (q (q (q (w 0x1d342488baf0f0a 0x1d3c11a8265051e 0x31740978c5498bb 0x4c29d830d0e4a) (w 0x317611a86710496 0x9941448be70d8d 0x12f42a480cb178a 0x20fc62e84190cd6)) (q (w 0x20243a888970f56 0x8d4209869d0d4a 0x111429f86770072 0x93c39f85c50e9e) (w 0x124c44942658e12 0x19b433782490852 0x19dc209870904ca 0x9963a784450a7e))) (q (q (w 0x224e20988091345 0x1b02621cc43130d 0x19c420c879d007a 0x27da360c42f0cde) (w 0x151262ec5c510de 0x215c62fc7a9107a 0x26fa631c63918c3 0x74c2004c5d98ba)) (q (w 0x215c392863906d2 0x4c14a87a90626 0x9ac123837115e2 0x157c3608b7b0476) (w 0x1d0c070834b09fe 0x28b44df89dd1516 0x96462e8785150a 0x99444989a304ba)))) (q (q (q (w 0x19dc01c82350826 0x1d3c222853f17a2 0x1522132c73f0b8a 0x1a4427f841b1792) (w 0x9ae5168a8b14d2 0x27da360c4ff08bd 0x1c24135c26b0f0a 0x10bc18b80e110de)) (q (w 0x1cfc2e2844517a2 0x1fcc143489384ca 0x2f2627f8c628fe7 0x275a62ec1f90b8a) (w 0x318e1a6899d04ba 0x1d5415282410cc9 0x1e543cb87e90ea2 0x9744eb810b000e))) (q (q (w 0x114020845d133a 0x219c631814f0296 0x1eac3d687cf112e 0x20f441f88410f52) (w 0x25cc20d854916b2 0x171462e8a63141a 0x2a6441f424183f2 0x2a6661887508fd3)) (q (w 0x28843538c318b8a 0x263412e89c698bb 0x90462e8a2698c7 0x9744ee4241888a) (w 0x312a62ec34d1346 0x140446589a30606 0x29a420d854916b2 0x9ac0fc8241145a))))) (q (q (q (q (w 0x17142228679085e 0x225c62387508483 0x9ae2e2883f0f56 0x1522419c8330915) (w 0x9ae2e2826b1892 0xa5241fc39d17d9 0x9746004c49871e 0x2f44120824f04d6)) (q (w 0x99439f85c5088a 0x2a9c41242419126 0x1a9c20d845f0ea2 0x2454483869109fe) (w 0x273a135c5c5121e 0x20fc1354c018e66 0x18ac21784130f22 0x9ae3a78039046a))) (q (q (w 0x20fe1d383950529 0x240c5f3825918b2 0x1c24135878513de 0xe411a8413049e) (w 0x32c132873f088a 0x93e5e8824101b6 0x246a132cb910eb1 0x2c0a135ca85107e)) (q (w 0x1c26351871d06ca 0x104c12c826b18b1 0x220a135c039046a 0x2c0e42d8883910a) (w 0x2f9e31c8bab08bd 0x312e27f841b0d22 0x9ac4d14c65932a 0x93c4df80db0196)))) (q (q (q (w 0x9065e888930482 0x93e20d869108bd 0x9ae54887771515 0x29a41358c4b1459) (w 0x10bc39f8acf03f2 0x3845ab88249127 0x31a601e814e98cf 0x26fa635c41b0a8d)) (q (w 0x151c06580e118b2 0x246c4d1825917be 0x1ea441e8a91150a 0x106c27f824f104a) (w 0xe411a842f0826 0x1cfc5348a2d04d6 0x224e22288930b8e 0x4c14a853b17b1))) (q (q (w 0x1af42144bd9848e 0x9645ec866f0ce2 0x8d42098a851346 0x2a4422286770072) (w 0x2d62449c53f1126 0x22543e74c6d89fe 0x2a7441248959006 0x2654127899c98df)) (q (w 0x21643d58827131a 0x2632638c1f90c6e 0x36c4834c6598ca 0x31d620c866c98e7) (w 0x10642e380db18a5 0x12745f084c511fa 0xc44392875d0e8e 0x14bc45880470026)))))))) (q (q (q (q (q (q (q (w 0x18ac2178413014e 0xad415982a91336 0x92c2e38c6497c3 0x314e29f810511fa) (w 0xfbc566cacd15e1 0x2fbc458898305c2 0x3240658c5303fe 0xd041da83dd037a)) (q (w 0x10bc20980130622 0x3220dec28b0476 0x2f8c04a81c318a6 0x6f41888be10682) (w 0x30541308c550026 0x10bc4c381f91336 0x158c3bb877b046a 0x159c2af898d00ce))) (q (q (w 0x904449873f0e86 0x19dc5e884450896 0xcba0dec4130072 0x315462981c38562) (w 0x260c4c28bef0612 0x261c0fc8353069a 0x10bc20980131336 0x6f433b8039046a)) (q (w 0x1cfc3bd8bd1088a 0x26743a1855f0ace 0x304a0dec73f0eee 0x218c3324af184ba) (w 0x1a4412788250f52 0x1ccc62848639802 0x2692431c4ff10c6 0x269a5f0c353069a)))) (q (q (q (w 0x2fbe5f089c10696 0x124c34e84290cd9 0x218c620449397b2 0x10bc2098af10926) (w 0x14fc33b8039046a 0x96412e823b088a 0x224c39f8777037a 0xc920decbd10482)) (q (w 0x1ddc39f449381c2 0x97439989d710c7 0x2bc65e882411126 0x1c925ecc77b0e7d) (w 0x312a600c32d0ebe 0x271c48089cf0b8e 0x315c6004c518e66 0x300601c82350826))) (q (q (w 0x240c4928be307b5 0x7e40f681e113de 0x221441443db83a6 0x243a5f1c7d313df) (w 0x11842e384190ce2 0x216427f824f0c72 0x1eb441487d10f56 0x309a3d6cc410fa6)) (q (w 0x1eb40a7482981c2 0x31418a47ad9052 0x106c633824e984f 0x22e446088b309fe) (w 0x2f7c03a82ba9183 0xbd413e803d0f5a 0x1dbc5b38c508f5b 0xa543a4872506c2))))) (q (q (q (q (w 0xd8621784130f5a 0x1eb611a83130025 0x309c36185b70939 0x1d6c39287ad052a) (w 0x8d420983610ec2 0xe412c825d0cee 0x1c941b5829486c3 0x1d843ad86bf0b6e)) (q (w 0x1eb65ed866f093a 0x2fbc3d683611181 0x3004209803907b6 0x8d433b825d04b2) (w 0x1ccc4ea4361885e 0xd8612e83611183 0x3841278be3029d 0x271c4d289cf008e))) (q (q (w 0x141446087ad0e66 0x30045f783db06c2 0x1d0c2b185670abe 0xe411a842f0826) (w 0x97422584450cee 0x52a1b0cbd904b2 0xd821edc24f17c6 0x9044498af1037a)) (q (w 0x15221b0c73f17a2 0x215c20c87a9107a 0x36c63286390ce2 0x13fc0fc88fd0b8e) (w 0x16dc0b9891e8f5b 0x1b0c638849d0c22 0x1bb4217876f0d7e 0x20f6209899b16ce)))) (q (q (q (w 0x1eac578c81107dd 0x93c15d882705ae 0x12741da899500f6 0x1d6c3a383410cde) (w 0x157c62a883d0e3a 0x13fc3a185630ace 0x104c2258bf503f2 0x2f7c5da898306a6)) (q (w 0x19dc22287ad04c2 0x305421782351336 0x2f441208893130e 0x6f65ec8361037a) (w 0x53c2afca950c71 0x1eb635f866e8f57 0xd8422281bd1319 0x1cfc3bb899c837b))) (q (q (w 0x7e40f68902907b 0xd840de883c96cf 0xd8656e87ce837b 0x1e563cb8795000d) (w 0x1e5e449873313b5 0x6f43cb825d1341 0x1c920decbd10482 0x171c31942418186)) (q (w 0x20f639889dc8f2f 0x224e2a283610295 0xcba5edc3610a89 0x8c42494bf59876) (w 0x310612e89a29803 0x294a628cc190e62 0x6f46288c538e66 0x2e340de8c511396)))))) (q (q (q (q (q (w 0x272a0dec1bd18a2 0xd344c34c5198a6 0x31745674c55930a 0x319612e898698bb) (w 0x272a633c7311321 0x1cc44f24c718e62 0x1f4644687d098ef 0x31ee0a58c799022)) (q (w 0x1ce44c24c7d87de 0x171c5ff8bf298ff 0x320e3988a8a9903 0x30444c84c85949a) (w 0x32262e38900990f 0x104c517858f08a9 0x323615b83ae9917 0x2902647c045029d))) (q (q (w 0x163c5174c918e62 0x1ccc5204c93888a 0x15e46434c959392 0x2e540de8c94992f) (w 0xa4c24e4b95837a 0x12ec06085db062a 0xa4e2aa86250aa6 0x15b414980b70025)) (q (w 0x104c22585790a66 0xa4e33b8039046a 0x319a18ac5330ad9 0x1d0c12e8b950af2) (w 0x287427f8a4c8c4b 0x32663998c70992b 0x2e5431287430af2 0x1ea440183228c4b)))) (q (q (q (w 0x13fc57c86368f53 0x200e06c837f03f2 0x15e45168ab51236 0x1ce452984450896) (w 0xa4c61f4af9950a 0x2e544ee8af90bfe 0x2b3c4df8c5d04d6 0x2f4439f874f0c4a)) (q (w 0x3162149c6251882 0x189611a82591766 0xe458d8a851346 0x127257cc413046a) (w 0x15542a984bb0bb6 0x104c22a85790a66 0x31042258c669883 0xe458d899b173a))) (q (q (w 0x1892620c413046a 0x2be4620825d1182 0x104c5ca82931636 0xcc2149c039046a) (w 0x189658d824518ae 0x18945e98b850e49 0x15e42c784550932 0x96462c87430e12)) (q (w 0x8d401c8b1b0cee 0x31fc4c846258826 0x2be664b87429183 0x31e40a646258c4a) (w 0xf045c94b1b87e2 0x2f4e27f8bbc970b 0x27241a68b851481 0x172c1c3898f04ba))))) (q (q (q (q (w 0xa4c0de8625147e 0x2fb2620cbd103f2 0x2fb611a8259107e 0x104c6208909131e) (w 0x6f43128a390072 0x6f43128c909883 0x7b42e58bf898af 0x2fb451989090d4e)) (q (w 0x13fc51f8a391012 0x104c649898f1436 0x1d0c5e886770072 0x31044f187851476) (w 0x6f431282930e7e 0xe043a9462598ae 0x2fb62bc87429013 0x322c5c34bf9972a))) (q (q (w 0x292c01c82350826 0x315e0b781a49883 0x261445a82ff015d 0x18dc01e804703a6) (w 0x271c20c84ff08c2 0x138c26b8441175e 0x1bb44ea842f091a 0x2e1a62cc8551046)) (q (w 0x8d420984550b1e 0x2fe464c4b878072 0x1d417a80b097f3 0x1d40564c5d83fe) (w 0x322e1da8c0498ff 0x2e1c22285791569 0x2e1e5fc89dc956b 0x324e2098bed08a9)))) (q (q (q (w 0x1ce46204c978072 0x30fa620cc97088a 0x6f46208c978896 0x6f65c38bf9172a) (w 0x2e5439c8bed1215 0x2f445be81bd170e 0x1f545a08322837b 0x31060838b418296)) (q (w 0x36440185ff0ada 0x28ac55a891906fe 0x111422585790a66 0x2a045e881f9172a) (w 0x1ce452848038526 0xa4c0de826b1006 0x2fe44fb8b8717f2 0x246c64b8ab4837b))) (q (q (w 0x2a145ca8bd116fa 0x2e1c0de83e1159e 0x4ac00941bd97f2 0xe411a8413123e) (w 0x71e1e981c69007 0x2a062ae8ad30c6d 0x2be45ca4ab58c12 0x2b2569c1bd04ba)) (q (w 0x6a447b4af985fa 0x264430489a28353 0x14dc1888724970f 0x3c40b780c897f3) (w 0x18945698982992f 0x9740de8bfc95a7 0x6f6225862515a6 0x10643488baf1365))))))) (q (q (q (q (q (q (w 0x227c411846108ca 0x157455a8847028a 0x13fc304848d0932 0x8045604ab59372) (w 0x71c1a08ad383a2 0x24844d281c787a6 0x2ad40838111022e 0x313c4d38785137e)) (q (w 0x19dc21789af1356 0x18941498bd10c56 0x112c27184df092e 0x247a312c1bd0882) (w 0x137c24b825d038e 0x273a0e3c44b09c6 0x119420c8691175e 0x2164446882708c2))) (q (q (w 0x71c4eb84ff0c6e 0x41c0a08111027e 0x12643158677085e 0x514232413f891a) (w 0x13fc4e786370d22 0x208c21789d718b2 0x200c0e3414190aa 0x267427f863703c2)) (q (w 0x227c42a814104ba 0x1e4409f855d108e 0x4fe3158677085e 0x26420a0cc651381) (w 0x318c2258b87027e 0x18244ee41458882 0x51412e89cb027e 0x1e142208c630896)))) (q (q (q (w 0x18941a583530282 0x1cfc1498bd1037a 0x4fe01c8b951926 0x4fa0a2c8070645) (w 0x18e209fcb95173a 0x1ccc13541bd95d6 0xa4e39889be838f 0x2a4224cc5c711f9)) (q (w 0x161c3a146258e62 0x321c09fc13f0cef 0x1cc4516480384ba 0x209e2c987429047) (w 0x2bc05384b90a51 0x4fc4018c988973 0x2ad63bb8714908f 0x211c5298803182d))) (q (q (w 0x166c3a1413f827e 0x211e5708bf29007 0x3945bd4aeb8b8e 0x1cc45344b95871a) (w 0x2ff605c81c897a3 0x2eea627c739145d 0x32c2a24c5983ce 0x300e601832098c7)) (q (w 0x2eea632cb7f064d 0x242a649c38d03b6 0x1a9c3a84c998e62 0x32762c389909937) (w 0xdb61b6836b0e49 0x18542458ad110a1 0x24e16680928c2b 0x26ba428c05f02c1))))) (q (q (q (q (w 0xe6c6244ad18526 0x327e15883b09893 0x319a650cc91145d 0x15fc61f4ca38b0e) (w 0x329e30e864a994b 0x9744ee8ca50e85 0x329609f8a5d1346 0xfc2654c5990e85)) (q (w 0x2e52655c38703d6 0x1fa42a14b958b9e 0x30aa656c6a70836 0x173c615c6a70836) (w 0x1a9c3a94caf81b6 0x223443286609963 0x173c6194cb3912e 0x32d616680949867))) (q (q (w 0x32de22584410b39 0x32e6007800b0275 0x36c65dc5cf0a89 0x32fe05b80fe997b) (w 0xcb2660c57f0e81 0xabc3b5871d0552 0x331628184649987 0x331e0b281671625)) (q (w 0x11ea43ec87d0df9 0x162c3a04cc98afa 0x1cfa666c7871997 0xa2c1ee4ccf8f06) (w 0x195433f4cd18512 0x33563c38cc099a7 0x1d4c599cb3310c9 0xd7c1d84cd78cce)))) (q (q (q (w 0x14e430b856a99b3 0x337629d856e99b7 0x4bc5094cdf825e 0x15cc31e856e99c3) (w 0xe441d082948c7b 0x33965ed814899c7 0x30ca673c5950e85 0x9441964ce981b6)) (q (w 0x102a675c28b0616 0xe41a14ced8436 0x8ec19a4cef806e 0xcbc05b8a1299e3) (w 0x13843744cf38612 0x31be637846299eb 0x33de36b86d91625 0x57a67cc6550cf9))) (q (q (w 0xf446714cfb805a 0x2fea67ec4090816 0xbec177829519c6 0x14543294bfb99fa) (w 0x22344324cff8bce 0x22365a5866090cb 0xf52680c167031d 0x340e202840b05f6)) (q (w 0x1942682c129124d 0x1932683c50f0c36 0x335a684c6170bb2 0x219a66bc41b0d4e) (w 0x1e0c3a24867910a 0xcbc1af8c9e9a17 0xbe41ea4c9f8662 0xd02686c4050816)))))) (q (q (q (q (q (w 0xcba687c3b5020e 0xbec14a4d118e3a 0x101420583cd07a2 0x3456130833e9a27) (w 0xdba68bc3cd0529 0x190c2b64d1982e2 0x34762ba83149a37 0x19fa59cc2c71671)) (q (w 0x28045b74d1f805e 0x3e42aa4b6f8252 0x1d4455d86fe9a43 0x348e390832c9577) (w 0xcc2692c50308cd 0x12dc3294d278e42 0x1e963d280069a53 0x63c0c8806d198d))) (q (q (w 0xbbc6244cc783ae 0x34b601683429a57 0x3122697c2630685 0x34c6205840907a2) (w 0x2ba699c08b039d 0xd7c1ee4d35810a 0x34e62e787549a6f 0xd0a69dc2cf067d)) (q (w 0x34f61848a970596 0x34da69fc749052a 0xcc26a0ca971a7a 0xdc467841c38386) (w 0x205e40c881699e3 0x73a6a1c3c707d9 0x35161ec8345059a 0x1bfa6a3c2c50689)))) (q (q (q (w 0x2fac6a04d498a06 0x2fae184832f1a7a 0x29a6a5c7870e81 0x1c926a6c02d0062) (w 0xf542044d4f817a 0x2407f4d51841e 0x355601a833e9aa7 0x154a682c3371a09)) (q (w 0xe4c14a4d578bc6 0x1a0c5384d598746 0x35760728cba9ab7 0xece144828f0765) (w 0x351e1e88d470811 0x1d123f3c8190fcd 0x1cac5964d5f8b2a 0x276c1c389009ac3))) (q (q (w 0x29cc1c389109ac7 0x28ac1c389069acb 0x122c5df881a9acf 0x34ac689441f883e) (w 0xbec205481b9a62 0x106c5334bbf8736 0x13a45574a679456 0x32d60188cb4955f)) (q (w 0x1d32018c0310125 0x1a7c37540938d46 0x116620984588d47 0x114a373c69f0dcd) (w 0x104c22b44538826 0x195e20b865688af 0x10b222ac41308a9 0x1044214442d8822))))) (q (q (q (q (w 0x10ae208842a8853 0x9a2375c57d1571 0x8d41334269846a 0x1ba634f86e884cf) (w 0x1b1a362c69d0d89 0x1a7436446c78d3a 0x94611982508d93 0x94a126c2330499)) (q (w 0x1a7c5b442538466 0xdae1b58c268e9b 0x33d255cc2331671 0x1a643574b398d3e) (w 0x1ab634c86ac8d5f 0x10ea21ec40f0879 0x1a6c36e443b881e 0x90e11882428dbb))) (q (q (w 0x22725b4c34b1545 0x26045b94c2780ae 0x33d62c1874296e7 0x2ec2661c3a91985) (w 0xa44675469d8d3a 0x82e1058d0c9763 0x2aca66bc69119ad 0x104c5a74ab38936)) (q (w 0x324e2e58c92969f 0x1a675c69b19ed 0x1e6400347a18f42 0x1e3cf80068f33) (w 0xa1a3cfc7ef050d 0x1fd414347ef8fe2 0x1fc6417848a850f 0x122a3fac8310915)))) (q (q (q (w 0x20dc245482f906a 0x122e41c848a9063 0x1f023f2c89f0fc9 0x217c3ea47c1910a) (w 0x1f8e40c87e28fab 0x1e7a3e1c8190f85 0x223c3f8479f911e 0x1e6644887988fe3)) (q (w 0x1fd23f7c8910fdd 0x222c3f547f59122 0x2066445881e8fd7 0xa1a003c877000d) (w 0x21dc417428790ee 0x1ee642987b8903f 0x20823dfc8530f7d 0x214c426482190a6))) (q (q (w 0x1e8642987a0905f 0x1f72418c8531061 0x202c40047dd9016 0x125624a80129003) (w 0x4a20ac4150025 0x254400944118822 0x20d650580129017 0x4a209c4130025)) (q (w 0x123c0094417882e 0x126e24d8012891f 0x4a41bc98b0025 0x27f4009483993f6) (w 0x214e4ef8012909b 0x4a42fca150025 0x283c00948779432 0x222e5008012910b))))))))) (q (q (q (q (q (q (q (q (w 0x4a447c9c50025 0x237c0094891940e 0x237e5018012913f 0x4a4a8c9a90025) (w 0x241400948b7916e 0x46008849c8027 0x1272482c9530939 0x25c4482400d801a)) (q (w 0x195e11c8656893b 0x202a1b5c23706d5 0x25bc41a480b845e 0x105e11c8416906b) (w 0x20e241bc941106d 0x256c426483992ae 0x214e4a68852909b 0x21da42fc97d10bd))) (q (q (w 0x25d444248779302 0x222e4af888a910b 0x2242447c949111d 0x234c44f489192d2) (w 0x237e4b188de913f 0x22da482c94512a1 0x23ec00948af915e 0x217642e83448027)) (q (w 0x214a45bc4911565 0x24624a8c1250236 0x11fa4a9c37f0702 0x25c62908957884a) (w 0x262e19881c304a1 0x29f400680111425 0x49408d84109353 0x277e64f833e938b)))) (q (q (q (w 0x27ee36282b70ed9 0xcba4fec2c7060d 0xcc21d8c1c30762 0x3522500c249061a) (w 0x28b2501c2e10d4e 0x2772503ca690836 0x24a2505c3c7077e 0x29ba349c9310d26)) (q (w 0x23fa343c6870d1e 0x1052347c381070e 0x1da2498cb6104b6 0x143c32449fb93f6) (w 0x28565538cb0941f 0x2866092811b106d 0x29f651382e11171 0x345a559c25d0cf9))) (q (q (w 0x102c20282ed05f2 0x34361e8840899ef 0x345e67b8d5905da 0x15ba695c1f91811) (w 0x2ec414a4d31820e 0x102c2028cc3058e 0x352654e86629763 0x119a6b4c0db0a91)) (q (w 0x36c5ac4d6b89fe 0x15226b7c5c71adb 0x35c60a7836186c2 0x1dc43b682af165d) (w 0x2ec61cf8bb0965f 0x1c7419682b504a1 0xa526b9c7710eda 0x2c26bac2f905da))))) (q (q (q (q (w 0x42c3cd4d77807a 0x35ee077884c9af3 0x18ca6bec71b0add 0x1dcc31b46058c0a) (w 0x1a6c37c47738dfa 0x14e45e646f98d32 0x22225e6c7470c42 0x4b40644d7f8fae)) (q (w 0x3bc0b7830d0a76 0x218444487729b03 0x46400387c68ee7 0x20c443886ae8f8f) (w 0x36161e983409b07 0x36261848d87826a 0x150a6c5c9d91272 0x180c3194d8d8b76))) (q (q (w 0x18126c8c5bb1b1f 0x4240a546058b76 0x31843194d9381a2 0x365e08788929b2b) (w 0x9426c7c5bf1b1d 0x12fc03f4d998552 0x367622184769b37 0x26a26cfc5ed15f5)) (q (w 0x15b46d0c6230c42 0x14cc2bb8d9f026a 0x369606687a09b47 0x11146d3c72f14e1) (w 0x2a1400688769b53 0x34d60288d349b57 0x36b60428075014d 0x53a6d7c4fb0c71)))) (q (q (q (w 0x198c4b24d779aee 0x44c6bc4db18462 0x36ce09b88769af3 0x18e257ec13315f9) (w 0x1d4c53f4db58b8a 0x1a9c6a44db78d32 0x36e62bb85529a93 0x284a6ddc6230ae1)) (q (w 0x4cc5094d359a6a 0x4dc6704dbd825a 0x36fe065814e99c3 0x141e28387f11075) (w 0x15b241dc4450ad5 0x1d426e0c5330aee 0xa6c3ac4dc38d32 0x37161bb87548537))) (q (q (w 0x2cd26e3c6ab0ea1 0x5ac0db4dc9873e 0x373627788329b97 0x174a6e7c39f1769) (w 0x1e6c42580d1019a 0x36e2066c833103e 0xb040dc4db98a66 0x111433d4dd1857e)) (q (w 0x375629985569ba7 0x119a6ebc2c11b95 0x9841a34dd98a02 0x377606885449bb7) (w 0x375214dc29f0535 0x15dc57a4ddf8832 0x8cc2084de18a66 0x379609a83469bc7)))))) (q (q (q (q (q (w 0x4626f3c3c307dd 0x112c27547c58f8a 0x188c04685130dbe 0x37ae00884129bd3) (w 0x21c641888710d59 0x20ca43dc87b0db9 0x19f26f6c43d1032 0x222a6f7c6e104c2)) (q (w 0x292e5258011001a 0x119a6f8c3d10805 0x34ca5d5c6371756 0x1cbc36e4df383fe) (w 0x7fc69a4df58eea 0x37de670856c9a6b 0x37e622381370add 0x10643eb8dbf1ba9))) (q (q (w 0x36fe31b8bab10c2 0x2c4c43a83bb1be9 0x20441f547f58fea 0x31e40a748758fa2) (w 0x37ee55b87749beb 0x2c061f78b010ee9 0x37f62f985df1351 0x24e26ffc7490edd)) (q (w 0x36842b84e01826a 0x27bc2334e039b7a 0x112c3414e058fa6 0xe7407d8b349c0f) (w 0x382e24f89a89c13 0x20ee2bb85331075 0x26a2706c44508f9 0x10aa707c50b0a2e)))) (q (q (q (w 0x38462a985550976 0x1d243b54e1381e6 0x24ec3088a909c2b 0x9461288bb49277) (w 0x159c70bc6e10d01 0xdc45da4e198e86 0x18445dd4e1b8476 0x350466882509c3b)) (q (w 0xe1c5c94d41952e 0x303c1f54e1f8b96 0x18343018830981f 0x183430188329c43) (w 0x171c06d8d949c47 0x2a140088daa9c4b 0x37ee6fd88549b57 0x389e29985790aa5))) (q (q (w 0x18ca698c42f1a61 0x17146ca4e298b8a 0xbec17782949c57 0x8dc119832c9c5b) (w 0x38c610b840a9c5f 0x38ce083842f0ae5 0x38d60a78a950c6d 0x15ba71bc5c513b5)) (q (w 0x17145f44e3988a2 0x38f61ce83349c77 0x23ee47d839d1c5d 0x37ae21f84471bd5) (w 0x29e4008800d1109 0x38fe079841294f3 0xe14354826507e1 0x1aa6430863884cb))))) (q (q (q (q (w 0x195a578c7d115e1 0x10b423a46578d42 0x390e07985549c83 0x2f145da83ab01fd) (w 0x111c09b85709c8b 0x392629d84149c8f 0x2b2725c0770355 0xf6468a4e4d8116)) (q (w 0x3ec41f832e9c9f 0x394e04280a69ca3 0x395630883c71601 0x2a6a72bc4db0dd1) (w 0x11c6ec4a9b8b8a 0x117c26886369bb3 0xb646f34e5989de 0x396e25e842a9bcf))) (q (q (w 0xfc26e3caa71b8d 0x183c31b4e5d85ba 0x398612a833e9cbf 0x104a731cca50cf9) (w 0x15a422a4e65816e 0x1d02733c03709be 0x12442fc4e698b0e 0x182c48f45f98bfa)) (q (w 0x39ae2e58aac8bfb 0x18da3a2c58f0e89 0x2b2736c1f70a02 0x7cc3cb4e6f80fe) (w 0x39c607a832e8f2f 0x1d02739c5090ca1 0x1cbc4cb4e758ef2 0x39e639789a29cef)))) (q (q (q (w 0x268a73dc4df08b1 0x111466f4e7d8e4e 0x3a0639589909cff 0x265a741ce7d133d) (w 0x18ec3204e799cf2 0x3a163be87688c83 0x1da2743c5991ce9 0x240324e898d62)) (q (w 0x3432745c15f0206 0x344c1c98d591c5a 0x3a366608c869a27 0x30ca747c7431d05) (w 0x220c37e4e91870e 0x3a5639a89909d27 0x347a74bce81133d 0x1acc38b4d1f805a))) (q (q (w 0x3a6e696815e9d33 0x268a31acaa90c69 0x32c2554c91f0c22 0x32cc3ac4e9d8702) (w 0x3a7e3bd87409967 0x3a862e5838d1775 0x2642751c6111925 0x19e413345fd8bfa)) (q (w 0x344a752c039059e 0x171c6ca4d138efe 0x3aa63bb87409d4f 0x268a755c3810ea9) (w 0x3aa44ce82e11a86 0x3abe09f83429d5b 0x15ba758c5c51775 0x1052759c12916c2))))))) (q (q (q (q (q (q (w 0x10d45404eb580aa 0x115a75bc4ff0c16 0x15bc75cc56d09be 0x47c0af4ebb8a76) (w 0x1dd275ec04d040a 0xf1c3088ebf8d9a 0x3b0e20d8b589d83 0x2eea762c3870ea9)) (q (w 0x2ccc3ac4ec7870e 0x56c01581609d93 0x2fde5fb87589d97 0x268c3938ca3133d) (w 0x15144c74ca39d1e 0x3b3620d8be89d1f 0x19f2575c1f315d5 0x18da767c67b027e))) (q (q (w 0x19ba768c1e70c16 0x219c3324ed38caa 0x19543364ed59082 0x321a76cc6a51daf) (w 0x23f407d8edb9c4e 0x18cc76ec5b90b96 0x7e442b8e29131e 0xd644cf83531306)) (q (w 0x34ea76fcca311aa 0x3b744c14d3b85a6 0x23541ac899f06a6 0xc245fa4edd9946) (w 0xd4c4c183e118aa 0x3b8665188d517eb 0x3b8407d8ec511f9 0x328c46a83531306)))) (q (q (q (w 0x3b1676e8edf154e 0x3b7604b80a71161 0x2fd2770c5330add 0x263c2e28edf154e) (w 0x318c65188d51d8a 0x263c2e28edf15ba 0x3bc41b4bf59d8a 0x8a476e4c6391fa)) (q (w 0xf6416882c707da 0x1a401e83e1076a 0x3ab42c1898c85a3 0x8a405388b1008e) (w 0x1cd44c88135123e 0x98416682c5132e 0xf403482d1067e 0x1f5c3f181490322))) (q (q (w 0x36c3198861102e 0x2d4c47e81f90c56 0x2ecc69e810706e2 0x26844cd8309065e) (w 0xf8462a894117ea 0xd4c4c18359133e 0x389a034cca311aa 0xcbc6438c0d0eca)) (q (w 0x1a44c782d18612 0xf8462a8bf51342 0xd644cf83531306 0x3152034cca311aa) (w 0xd4c4c183e105a2 0x328c46a8359133e 0x23f403485c7131e 0x260c1f08c5516a6))))) (q (q (q (q (w 0x268465188d506a6 0x3cc41b42d197ea 0x3bc75388fc9d5b 0x32c756898f106e) (w 0xd4c4c181f905a2 0x334a762cca311aa 0x4dc74a4edd84c6 0x32c0fc8d949d2b)) (q (w 0x2a5a76fcca311aa 0x39da6aac3091aaa 0x3344098834304c6 0xc241f082511346) (w 0x11e44c64ee39aaa 0x2ba431b84ed09fe 0x19ac4ce8ec1114a 0xf5c3b7891f0d62))) (q (q (w 0xd0c14a802d06d2 0x268c1848cef1a7a 0x19ae4cd89410496 0x3b8c76e89971d2a) (w 0x7e41958edf0b72 0x39146aa830919de 0x31541a989830a7e 0x23545fa89a107c2)) (q (w 0x391676280091946 0x39145a9849900d1 0xd4c4c183e118aa 0x2fd44d08ca311aa) (w 0x3b1409b8c6680d3 0x328c46a83e118aa 0x19ac4cb44999346 0x2ecc1318bb51dc6)))) (q (q (q (w 0x266c24c8d3d0686 0x268418481f91282 0x260c7628d5517ea 0x23541f08c5506a6) (w 0x153c3a144999946 0x1a44c782d10932 0x328c46a8359133e 0xb4620d8d6880d3)) (q (w 0x2aaa24cc03504cd 0x35d460e466b8d4e 0xd441b43918722 0x2aae1a0833f016e) (w 0x311a5fac6551d9d 0x263c14a8c0d0496 0x2aac65d83d1079a 0xc245da8b350196))) (q (q (w 0x1cc43998991130a 0x1a44c389411336 0x2ab4319885715ba 0x260c4d18bbb06e2) (w 0x32c7474c479d06 0x1ccc4c28b351c12 0x261c4c18c4711fa 0x18cc42b8add00d2)) (q (w 0x311e4d18bbb06e2 0x264465dcbed131d 0x311c18d87310a8a 0x215c56e8e831776) (w 0x2682623c9a30c66 0x261c6238d6997b2 0x3032623ce8300d2 0x17146b44e098ef6)))))) (q (q (q (q (q (w 0x30444c88bed131e 0x311c7418069130e 0x35a65f68c66988f 0x3a0a722c5330aa1) (w 0x26326b4c9a31ad2 0x318431884ff19ea 0x3a3e2e287311322 0x26747478d69131d)) (q (w 0x261c3bd87851342 0x50c74189a300d2 0x50e65188d5188e 0x23f40a183910415) (w 0x247c0fb88b103da 0x328c46a8c4703c2 0x1a44c3899b1282 0x50e20d8b4c80d3))) (q (q (w 0x8ec12589950d12 0x3fc4c683a7176a 0x265c2bc8583131e 0x2467782630ae2) (w 0x32c18483431946 0x15cc05e88368417 0xa541058267027e 0x34f454b834307ae)) (q (w 0x184448f813517d6 0x267c18489a3170e 0x31541a983591306 0x23544a0899b130e) (w 0x82e03485ff1946 0x247c5c38d891829 0x82c4d180690c22 0x265e2bc83148723)))) (q (q (q (w 0x1c8c01c8573170d 0x30562ff8341068a 0x17f2554c3d31551 0x17f660a81370262) (w 0x7440e782010305 0x99c22b82cd092e 0x15cc2b6813f0b06 0xd14391830f0622)) (q (w 0x184448f81350682 0x2aa42fe89a3170e 0xe444c1834b130a 0x1a42ff8ca311aa) (w 0x362448f42cd8416 0x1a44d18b870c22 0x260c1a889850416 0x2354166899f06ae))) (q (q (w 0x2aac59a40699946 0x10942a8420b8612 0x11c69242cd8b12 0x1e1c6608c6686a3) (w 0x3a0c4d180691326 0x2ed41e68ab88723 0x2aa62f187708bfb 0x345a555c5210e2d)) (q (w 0xe9c3d74c158446 0x1a474689928f5f 0xe444c38359133e 0x260a623cca311aa) (w 0x31544c383530416 0x82e65188d50722 0x162c68bcce9131d 0x266c41f88fd0e86))))) (q (q (q (q (w 0x311c3bc89a11282 0xd4c4c180691326 0xe444c38359133e 0x82c1b88ca311aa) (w 0x34960978c668417 0xcfc10582611ced 0x31541a989830612 0x23541c889871346)) (q (w 0x34945f5420b9946 0x25044cd883701de 0xd4c4c18c551346 0x328c46a8391130e) (w 0xe1c7568d169a4b 0xc2469288fd193e 0x26841a9898318aa 0xd644cf8c470ef2))) (q (q (w 0x328c46a8391130e 0x82e10580691326 0x39da68bc1371dc1 0xc241058cef1dba) (w 0x268c62a83531306 0x328c46a8391130e 0x15c430e8d408417 0xc24677857f026e)) (q (w 0xd4c4c18c671a4b 0x267c10589a318aa 0x23541c8898706b2 0x350603489931946) (w 0x1cc44c8812f106d 0x23541c889a318aa 0xcba6b4cd411946 0x318e1b8838718c6)))) (q (q (q (w 0xd4c4c18c550612 0x267c62387791342 0x23541c8898706b2 0x350403489931946) (w 0x263c635898c9b13 0x2fac0658ead19ce 0x1d4c44b8d6915ee 0x26543538d411b12)) (q (w 0x1de44ce89a10416 0x260c4cf8c470f06 0x261c62a835306b2 0x235403489930722) (w 0x1a64a0899b1946 0x198a105c41b0a91 0xa6c1f843918d0a 0x1954392429b870a))) (q (q (w 0x31561b0814a988f 0x52a651c1ed0c71 0x7e40a54d4181b2 0xd341f74d69869a) (w 0x36c2e385489b13 0x3a363988a169cef 0xc8a3cbc6090f2d 0x79460f4e8f9686)) (q (w 0x14842be86489d2b 0x1df4293864e9d5b 0xe1c2e78b928a4f 0x3b163dd80709d83) (w 0x3b7e30d85090c95 0x932771c0e50645 0xe943b84ee5856a 0x3ba6103815a9dcf)))))))) (q (q (q (q (q (q (q (w 0x1552775c3a50ed9 0x17c43b74eed884a 0x15f435b8e409ddf 0x285a778caab0a42) (w 0x14443284ef38e66 0x21ae3d8886a9deb 0x3bde2b684df0add 0x63a77ccadf1ced)) (q (w 0x55a3efc3230fbe 0x39da102c20500b2 0x1d5277dc80f15ba 0x79c3194efd9136) (w 0x3c060f086329dff 0x3c0e2b580370ad9 0x103e206840f0d81 0x3c0a782c44d0ae1))) (q (q (w 0x15ca783c5330af2 0x15fc6854f098266 0x3c3601a856e9e17 0x2a7e3308a9f0ded) (w 0x3c3e20680e10a8d 0x3c4635886b70855 0xc8a789c0470299 0x2040e74f1586fe)) (q (w 0x15dc6cf4081876a 0x7dc60f4f178a66 0x3c662268572983f 0x14cc2bd80f71661) (w 0x3c761ea84009e37 0x1db278fc50b08fd 0x112423d4f218e36 0x34a669487709e47)))) (q (q (q (w 0x192a792c61d15f9 0x77c1f54f278a2a 0x3221dfc3bf1e53 0x474075830d0a76) (w 0x3cb629b85529e57 0x3c1270ac6b11c29 0x3cbe30d8f05824e 0x19c2798c5371dd9)) (q (w 0x185c5b14f338caa 0x3cde78184129e6b 0x154479cc71b0ed1 0x1a0279dc4b3096e) (w 0x140c37e4f3d888a 0x3bcc4e14f3f85c2 0x3bce2c187409387 0x10a27a0c3810641))) (q (q (w 0x2fb43388bd797ae 0x2b543ba4f438492 0x3d1603b80b095ab 0x17fc31b4f478a3e) (w 0x142c21284749e93 0x7cc1f54f4b887e 0x15426c84769e9b 0x15aa7a7c1270ae2)) (q (w 0x97c13c4f5188ae 0x3e42bd8b229ea7 0x39162128e449647 0x285a7aac5390ad9) (w 0x1c7c3364f578e4e 0x3d6e18483429eb3 0x3d763388ee50cd9 0x97413c4f5f8e3e))))) (q (q (q (q (w 0x3d8e0768f309ec3 0x3d96092805502bd 0x189a7b3c21502b5 0x1cbc5024f698b52) (w 0x3d5c33b8a109ed7 0x1542746ce8d13fe 0x9741a14f578bc6 0xb40178eb29edb)) (q (w 0x3dc624886269edf 0x14f47b9c1770191 0xdbe0bc836e8a7b 0xd0a7bac2491789) (w 0x444264f778ace 0x213251cca39001a 0x11447244f7981d6 0x2bfa724c5710ada))) (q (q (w 0x1ba257fc451010a 0xc2c1964f7b8592 0xb9c5824f7d8492 0x964175827a960b) (w 0x138401784589eff 0x2ffa7c0c47508fe 0x3e0e2e38bf303b6 0x5227c2c5c51559)) (q (w 0x19545724f87807a 0x7ec0f388ac9f13 0xd4c1a488d89f17 0x2e8e0fc8ba29f1b) (w 0x37fe14a8bdf1bfd 0x3e3e06a80e70f49 0x3cd25fec0b717f9 0x60a79ac5d70a72)))) (q (q (q (w 0x1454006418386ce 0xd7c14a4f918a12 0x3e4e3b68769056e 0x7226a0c1d51a81) (w 0xe345c141838306 0x14040f286369707 0x4a42c085709f2b 0x3e662f08afa9f2f)) (q (w 0x25727a0c2311e81 0x3e762c38f9b8e62 0x3e7e4b6822f17d5 0x25fa039c4b100e5) (w 0x3e8e4ae8fa18e62 0x3e7a7d2cf75127d 0x53c0a680cb020e 0x3b1e2e58ec69f3f))) (q (q (w 0x202a7d3c25d067d 0x9545d9832f016e 0x8bc54b8d55067e 0x9ea7d4c30912da) (w 0x4bc7cd4fab8056 0x24fc7d5cfab1016 0x34f416582c712fe 0x202c09b8f9a8597)) (q (w 0x2ecc184832f016e 0x3e6e117896d0596 0x195c6a7c3691a9d 0x96c12e82951016) (w 0xc244b6822f048a 0x3e6c1a1893f1f5b 0x2ecc196832f12fe 0xc24117896d0596)))))) (q (q (q (q (q (w 0x3e6c124893e9f37 0x8bc1658bb3065a 0x24fa165c30912da 0x3e8a165c2cb1f52) (w 0x3e6e05b880b026e 0x259a43ac8750295 0x2ccc6d849678e5e 0x259434886a71962)) (q (w 0x25cc67389551f4a 0xdc4165897b0f06 0x36c639f8309065e 0x9ec3e8803d1f3d) (w 0xd7c1f58ab91022 0xc244b6833f076a 0x9027cfc37107c2 0x97440587090cae))) (q (q (w 0x3e7c120c03504aa 0x7e4117893f1eea 0x2f141978db112c2 0x9026d8c3091f36) (w 0x3dd4184832f045e 0x2ae47d5897e8483 0x1a4120833f06be 0xc24197896d1b62)) (q (w 0x9ea120cf9b178a 0x355401580350bfa 0x25b419780b71016 0xf4473045fd8612) (w 0x24fc2fe8c491b63 0x25b411782411296 0x33a44ac42418612 0x23e41b8897b01e6)))) (q (q (q (w 0x312454b883f193e 0xb2c1178d3d12da 0x96c40583090482 0x24fc12083090686) (w 0x24fc1248fac845f 0xd0c117832f065a 0xc241208a971a7a 0x9063538662845f)) (q (w 0x8bc4688f9d0e85 0x4a42b7422f92fe 0x17f609b8b148597 0x8bc405c72712ed) (w 0x23e620d8664845f 0x25b60a58d0f07d5 0x9f2117c22f12fd 0x98467c4977807a))) (q (q (w 0x33e63918330962b 0x343e2f386c50ed5 0x3e6e29985771dd9 0x30da57fc04f15fd) (w 0x1ccc4bf4c37954e 0x10a2117c22f128e 0x32c6164f9d897a 0x3e7e2e58638985b)) (q (w 0x18e27d1c5c50a89 0x96470b4fa58a02 0x3c761038f1c9c2f 0x53a7d4c38f1ef9) (w 0x138422a4fab83d2 0x1b2c37b4fad8cfa 0x250c1a98f409f5f 0x10942ab4f41845e))))) (q (q (q (q (w 0x3ece187833e9f63 0x1b12586c5971619 0x2142261c4c30572 0x170c6d748518b2e) (w 0x3ed626c86529b5f 0x34627dbc4a30ba5 0x19dc4684d19861e 0x226c3d88f411f73)) (q (w 0x25ec1c085c50eaa 0x258411789430eee 0x1cfc7d0895d1e16 0x3d045f689589e83) (w 0x1cfa7a0cfa112ba 0x3d044a58fbb8f0a 0x3e845f6895c9e83 0x3efe2e28b7a9f7b))) (q (q (w 0x1ccc30887c51c45 0x52c31b85c312fe 0x7e407084ff1a56 0x160c4b088d112aa) (w 0xc3a1857f0b0e 0x250c4b5894f000a 0x25cc7d0895d045e 0x1f547de89591e82)) (q (w 0x3ee2001c80715d2 0x8bc4a1800306a6 0x2342001cfa112ba 0x17143a18587180e) (w 0x1dec3c3897b12c2 0x25647d0895d0e7e 0x210c11789431f7a 0xe001894b100e)))) (q (q (q (w 0x8bc4a183531801 0x160018fbd12b2 0x159c59c83d10689 0x195412e8ae51d9e) (w 0x25ec54d896512ce 0x1dec4b0895512fe 0x1d0c39f857f0b06 0x25cc7d0895d0462)) (q (w 0xd2c4a3893f1e82 0xc7de89591802 0x25747dc822f1286 0x147dc40039f42) (w 0x3e844ae80031296 0x195457340039016 0x1adc28d8716800b 0x8c62f38d28845f))) (q (q (w 0x1f1629985751aad 0xd12405c03d08cd 0x25fa468c15f07f6 0x3a3446e40038006) (w 0x24fe2be8f2491bb 0x3de24a1cf0f11b9 0x15dc722494781f2 0x253e2c88f629297)) (q (w 0x3cea4aac58912e1 0x15f476f4959896a 0x25860998afe92bb 0x22da4b2c5771e95) (w 0x1a4450148b78bb6 0x25ae2e68dc692cf 0x379a4b8c0091d75 0xd341df497383c6))))))) (q (q (q (q (q (q (w 0x25ee34c8d82877f 0x39524bfc1f31c3d 0x1e0460a4a0383ce 0x2bfe0f68d6e95cf) (w 0x3892132c2df04c9 0x33546924c0183da 0x34963be8ef0982b 0x14be298848d0a5d)) (q (w 0x231a298c5371c25 0x284a694c99f00ba 0x33726b7c99f00ae 0x9146e74cdd816e) (w 0x16ec2e1848a9b07 0xc06b8da49b8f 0x369626181aa81af 0x8fc1924de78ee2))) (q (q (w 0x387e32b87249c27 0x194a712c4bd0ee1 0x12ec2144e458a46 0xc9443586649cab) (w 0x1cac39a8a708ccb 0x14c12d827890d7 0x155c23585529d1b 0x3ac0ad446b9c7e)) (q (w 0x1cd45394e3f823a 0x3b7e39b8a749d77 0x3bc6308860b14a5 0x3bc449686091279) (w 0x1c9c39689dc9de3 0x3c963988a4e9e1f 0x3d067878f3b951e 0x2a3a7a5c7271279)))) (q (q (q (w 0x3de64ec8f638e66 0x290a7d0c72714b9 0x1cc452e4fb98e56 0xe427e0ca431f7b) (w 0x7c447b43919d92 0x79445548ad915a 0x289a0f2c8ad03b6 0x1932456c5050a02)) (q (w 0xf4c1a24ec99f6a 0x3f0e2ba8f569f6b 0x1bdc37e829f12f5 0x39760fa8e5c92f7) (w 0x15c27e2c95f16dd 0x1dd27e3c02b005e 0x111466d487d90fa 0x3f2e10681c89f93))) (q (q (w 0x3f364fd86bf0ed1 0x3f3e31b84a30c65 0x33aa663c003198d 0xc3ca4ceb8006) (w 0x1e00180068f2b 0x1e923ccc0030f31 0xc3cd47a58006 0x1e8600187a08f37)) (q (w 0x1fe23fbc0030fed 0xc3f947f98006 0x1e7e001879e8fe7 0xa1a3f7c0030fdd) (w 0xc3e342878006 0x1fd600187f48f8f 0x332589c0031625 0xc6bc40cd8006))))) (q (q (q (q (w 0xe0018f8e9af3 0x293a794c3c71e51 0x23927c7c8f10af6 0x3e3e7c785790b26) (w 0x3f46029825b04f5 0x3f4e517858711c5 0x212a7eac0e91425 0x2bb41904fd7903e)) (q (w 0x1e92576c3531e52 0x34c0da81b7004a 0x6da069c0e30312 0x5ac012c1b5004a) (w 0x34c7db80d50006 0x122c3f887dd1092 0x18cc31b8fcf099a 0x2ba440687e50d36))) (q (q (w 0x137c7b440d3902a 0x38e299856d0aa6 0x1d0c2c387311499 0xb74589418991de) (w 0x218c47942dd8a0e 0x1cec7c78fd29093 0x1a045588f769f6f 0x28d44c7825d0e86)) (q (w 0x32527bbce271392 0x29445178863173a 0x18cc31b85b91eee 0xc741f5881515d2) (w 0x3edc3a14c958196 0x32547e9caed1eef 0xf1c3ba86cb03ce 0x1ccc39787310c22)))) (q (q (q (w 0x3f663988fd2992b 0x111401e84631435 0x2ea43408279085e 0x204432f865b04ba) (w 0xc741f58c0f131e 0x2fd45198fd90476 0x1b2c71389c9146a 0x1ccc39783c70eea)) (q (w 0x32545dd85b90196 0x28727ecc1e70c22 0x2e74217803d08c6 0x9745d4868104f2) (w 0x2644408865f0cb6 0x8ec18e83eb181e 0x28bc5fa8a451fa6 0x32547ec89cb148e))) (q (q (w 0xf1c3ba86cb03ce 0x1ccc39787310c22 0x4a4071856e8cb7 0x6b457688f11f1e) (w 0x14cc39989d90c56 0x38e3938731149e 0x1c543888f110f1d 0x13fc4638a870606)) (q (w 0x3e3c2bb8a291cda 0x14cc3158dd50aa6 0x16e44cf84ed149e 0x205457486330c6e) (w 0x28f4071831d07d6 0x79c1f080cb0cb6 0x18441e387750d96 0x104a071c7270e62)))))) (q (q (q (q (q (w 0x3acc1a184510622 0x9747c781291a0a 0x29c44ec8a3d11e2 0x2ac41a1431d949e) (w 0x1a47bb831c8cb7 0x79c0718c0506a6 0x1c9c3978731078e 0x38443a40e38e66)) (q (w 0x159c5b788e506a6 0x8e41a18743020e 0x97476786811562 0xd4c0708c04863b) (w 0x2bb633b88ea8cbf 0x1dd4365831d148e 0x38c32f872f0e62 0xc761e381e70c22))) (q (q (w 0xc7446c86771395 0x38c32f87330e62 0x23a218ec3c703ce 0x28865fa8a211006) (w 0x288447588031445 0x1bc427f86ef0cc2 0x34c14082830fea 0x3f3c2e28541099a)) (q (w 0x2ba430286330c6e 0x30144078815153a 0x1b2c18e806907d6 0x237439787750d36) (w 0x79c30880e30cbe 0x97432d40d3878e 0x2aca140c9d9133e 0x4a4140431d8caa)))) (q (q (q (w 0x293c53889d911e2 0x79c071865f01a6 0x18441e387750d96 0x1ccc393872f0e62) (w 0x38e43189da81a7 0x275c41389c90b8a 0x200c4e3428189fe 0x184431986370502)) (q (w 0xd244528ae91f1a 0x34c453881707d6 0x288a140c1e7078e 0x1cd447246ef8e5e) (w 0x21242e288e317da 0x184431b84ff11de 0x288611d83268de3 0x23843a18583176d))) (q (q (w 0xd4c4528ae90de2 0x34c453881707d6 0x372a378c1e7078e 0x227c14182c10166) (w 0x1f74400804f05ca 0x13bc280848b1152 0x1bd414f8b9d11c2 0x17142de875311c6)) (q (w 0x23b446e86111926 0x238402e88a89003 0x212447784ff05c2 0x9ec31b8fcf1002) (w 0x1f9c37888eb04ba 0xd4c03482810c66 0x205c1f682d707d6 0x229457483c7114e))))) (q (q (q (q (w 0x79c06988a1154e 0x84459346f18c22 0x46c28089191192 0x28fc42f8a2b0b8e) (w 0x2c4c1ad83dc9003 0xc4408d85bb0682 0x13cc51288391592 0x62427f82db05be)) (q (w 0x237440088630e86 0x96c1f08803104e 0xd5416b827b04aa 0x3f3c0d683530c66) (w 0x18444528ae90c6e 0xfac03482810de2 0x34c453881707da 0x23220c4c1e7078e))) (q (q (w 0x2312140ca2b0a02 0x218c4568a7d09fe 0x200c0c480590502 0x18444528ae90c6e) (w 0xfb41f580690de2 0xf1c06988a7102e 0x13a465a418983ce 0x164108827b015e)) (q (w 0x140451d88bb0e22 0x242450d86a50dea 0x62464985c50ea6 0x18cc31b84ed1006) (w 0x2ba41f682d700d2 0x18444508aa7114a 0xfac3788827035a 0xf1c06988a7102e)))) (q (q (q (w 0x9746d3418983ce 0x23c402f828184f6 0x1bc6351871086b7 0x3e5446380590501) (w 0x2ba4308835b1452 0x1a41f682d7114a 0x624478834913b2 0x205c1f5835306aa)) (q (w 0x79c1e380d3114e 0xad4154871081a7 0x12c3ca87b48313 0x1fdc3ec8dd68503) (w 0x57a1adc7a10f36 0x39d237ac21100b2 0x13fc43e47b58afe 0x200627f86fc8fb3))) (q (q (w 0x365241cc6091b29 0x33b243ec6010b76 0x4bc2b648ad99c6 0x12ec71248bb8a76) (w 0x1dc43a385f69193 0x1c743b44a7d8ed6 0x7740f488f6964f 0x1c9c3948a7483bb)) (q (w 0x324e06c890896df 0x8d419c4c9581c2 0x198265ac6810673 0x4a418a4c6f98de) (w 0x392422b8570862b 0xa2414783ae99db 0x97c228867e9b97 0x1b7616186dc9baf)))))))))) (q (q (q (q (w 0xd141a0825517e1 0x38961bf8ee297e3 0x2aea736c5c51dfd 0xbc22a4ee38d4e) (w 0x20cc40c843a9eef 0x3c262288f088877 0x5827c6c1290685 0x2a127e9c15f016e)) (q (w 0x3d42536ca6d0e5e 0xd027a8cf070a66 0x19ba24cc33f0932 0xd467d4fd9849a) (w 0x474076815c99f7 0x3f76094815e9fb7 0x104a7efc0b90825 0x566108815901d2))) (q (q (w 0x2aca108c42f049d 0x2a1234fc6a10d3e 0x14cc7e146a18e66 0x1a7e34f899a950b) (w 0x27524cdcb610ad9 0xd1234fc6a10d3e 0xc2419f46a18242 0x2ace091815693ab)) (q (w 0x3f0e1b9837d0ff1 0x7e41f74fe19b8e 0x1a7e34f8a6c9fc7 0x115a536c0391e19) (w 0x1b445894f0d8072 0x3f9671d88568da3 0x3f927f3c41b0c62 0x3843d44fe58836)))) (q (q (w 0x56a7f5c3531fd3 0x37d41f84fed81ee 0x3fbe026815e9beb 0x115a3b9c8170ee5) (w 0x3846354ff18066 0x3fd61b883229fe7 0x325a7fbc10b0295 0x325e29b83110256)) (q (w 0x11402087990ff9 0x15f46534ff985ca 0x3fee6ee87c6994f 0x1152291c5230c95) (w 0xb7c1f44ffd806e 0x40062e186389fff 0x801c4d50c29 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,8523427204579471057065),(3,1805979735667294212),(6,1053962173398220935),(8,1053962173398220947),(9,85771705958428),(18,86441664369572614550798343),(24,113260906021007),(52,1376313),(57,9887945740058838016004),(64,8191075032088661450767),(73,138555311210682),(102,168797668150216573936684183442075429158916),(105,4685909879624235917343),(107,14942159953224739758086),(113,1121528810581229622),(159,1121523314164293729),(160,1040437078246555702),(161,3837377677628094578708),(162,1927573629621936148),(172,4381493223491685054086858595696774),(193,4503234731599910820776388678795406),(196,1085498366040055973),(201,837758051981418645),(209,544759509646406076895413289100),(212,544750442628953971534915158044),(222,1445708812874547232),(225,99517749108884),(227,1157562001754292279),(238,711654505246302225),(242,711654512695975969),(258,6235715653377287422097),(261,12544240884268099248148),(264,99139259521503217662427209),(279,9445872508951267483824),(280,77380587521266241387331744),(288,13134644792564009181220),(289,1315106069726666756),(294,98967590600869),(295,99136086627470547662479430),(296,8412562074958963245224),(297,125356406571173),(306,37783101241484723672686624),(307,1035923583082487942),(308,1035927981531652230),(309,1157562001888608368),(320,21763099804354644795244548),(323,1806001728584532012),(329,12080308276),(333,940931148534558564588303261728),(357,7969961829224420925593),(358,8449622216635707965641),(360,102762421323924269040902169),(366,1248986025796747394734326425294449235749904430),(394,8191327264458348617881),(398,1071983720276615337),(412,8634116660276118233255),(424,99136086640974748669124625),(429,1753254225954763819422961832527388271059811970501207703556),(432,1265562078530797588),(437,100067639189659),(438,124258908332187),(439,75564874335441879278280851),(456,309519165960709828213360525348),(472,76169411023214990914191508),(473,1135011022027219100),(479,11806208974138932191257),(490,8633945526239057166495),(493,153824413075913878830497384359270262423572),(519,12101573076292473528387),(520,108312768168070),(521,109412279795846),(522,116009349562502),(523,15234908294),(527,2150183033198643116711202311913476),(532,116561924391109),(533,125358017413317),(534,125358554316997),(541,2150187984958800258232302042628102),(542,12027736550504854511622),(553,1035945575865450695),(554,963883583378350214),(555,1035941177416278150),(556,1035945575865442438),(565,544758000333999643855835906182),(581,15053020595190753755202),(583,112710814679174),(585,11363577186163292930073),(586,113810326306950),(588,8486358058452854882472),(589,120407396073606),(590,119860593524899),(604,4868332964281059952614886513688712),(609,131957302001805),(643,2271892346101135253292025345753104),(657,68010268698602296885641361),(659,76473450434700800018350225),(663,1080987069898621072),(664,8412688192242479177875),(670,8080475631340185878675),(687,1265564827779727392),(764,1135030266232471708),(766,968374537145360519),(770,12986944727088862855199),(778,2555846082063747991168796903096350),(786,16912449623),(794,14056855885013754445856),(798,8302003222551192674454),(800,9335178524913900683425),(811,15436906723),(813,1071983717189468310),(815,25692072022796618007052313),(818,31435797858558812415623188),(821,1589839395522650204),(827,16711868569),(835,1080990362527146085),(839,810733703222796349),(841,8412616104406569263134),(846,9298240007366002417800),(847,235),(848,855784545655709849),(849,131407076245678),(852,1945608371512672288),(854,13429734148748914294828),(855,13429788191944442740780),(864,99136086640987943144570948),(866,1080994217999302828),(867,1135039063399170220),(868,1135037413527748780),(872,18777597050402363529304283675741339692),(878,13503521126143398363185),(883,131957436235950),(884,131957436039342),(885,1013428127551529110),(887,126457260007496),(888,72846488530926476014780590),(890,7969754634501483577489),(892,1657386792460812336),(900,75867068865325044331724948),(930,140754200207561),(934,131407076188334),(953,6510967953698156456450646360850464),(970,1751936540138848260),(971,106390158035979087915786269),(972,1769950938648330244),(973,1787965337157812228),(974,227806659853984634505198206984),(975,1751958533056086060),(976,1823994134176776196),(977,3318039),(978,1842008532686258180),(979,7748447747163028619411),(980,1878034033720860692),(981,240188175866946180767973277704),(982,1139536614974136484),(983,1031424932129906845),(984,3547445),(985,1265563178176659478),(986,139104932864215),(988,3318025),(991,3318029),(992,3481873),(993,3547409),(994,1139534415213011092),(995,212945636025492529259076435972),(996,1153060608666992819),(997,3350807),(1000,3449113),(1002,3514649),(1003,3547417),(1004,2576145827361938038853907807453232),(1006,3350811),(1007,227799103182078234648912281620),(1008,3514653),(1009,3547421),(1010,3383583),(1011,3547423),(1012,187475122028636),(1013,3252517),(1015,1769972931565568044),(1016,14352044320389790793794),(1017,1783483730447679532),(1018,4259615214973086965939501976721855834537443372),(1019,1819512527466643500),(1020,1842030525603495980),(1024,111225344864159682557190192),(1025,16711753881),(1026,3121461),(1028,1711436585125814325),(1029,12101681162682389569604),(1035,3547457),(1036,3252551),(1037,633898146528692003997742284960),(1039,14794766178158820032578),(1040,3318087),(1041,13422485576),(1043,16711852185),(1044,810733700538114069),(1045,3514697),(1047,3318109),(1048,14942340130748496445506),(1049,14610298737421724516418),(1050,9798991979),(1051,11275485318),(1052,38386973855493776128344084),(1053,1040453574143418569),(1054,12214526006),(1055,8633927506343123763357),(1057,3514709),(1059,29319845709414272392757277),(1060,1121528808567963672),(1062,116558031536212),(1064,8301940149613870915732),(1065,105562915258432),(1070,8634116662475879710870),(1071,138548264091772),(1073,16980582641),(1074,3449189),(1075,3481957),(1077,16644882519),(1079,4612100396326712680473),(1080,2271899778577775274351287710793772),(1082,160950945671164970507236982804),(1083,9798991998),(1085,15053047628335000698926),(1086,3579078225700204052500),(1089,3481969),(1090,131951194325104),(1093,117657543163990),(1094,1535786853541388356),(1095,100065357119542),(1096,126453636186214),(1097,27808430049848174638710804),(1098,2531609),(1102,1040428282288341127),(1103,83572682702872),(1110,633896030576466281221154160797),(1111,80274013601808),(1115,77380587593325485431103688),(1117,999917878961954963),(1120,14362788008),(1124,1153060606586691772),(1128,636366469308212113727013699720),(1134,548888),(1135,123155101302880),(1148,13134550210373489336356),(1149,106115020120092),(1154,98965845491764),(1166,86871217586206),(1171,10939973686),(1176,7785350250756844994706),(1181,1134993975838253151),(1183,1013428127148531847),(1185,186922681524277),(1187,815235655193903188),(1189,1031445275377049801),(1191,1031441426146336915),(1192,864791744037969984),(1193,1134992872366907445),(1194,8892362091552025682056),(1195,8449581680390435315848),(1196,9445872495206566863053),(1198,8302025743298712903840),(1200,8523364128893101547655),(1202,8892362086054467592393),(1203,111225787599526599590420497),(1205,1878069770868924493),(1206,53174799359225511359639995601284964372),(1208,8486475169636828758163),(1209,11806208971939372064785),(1211,96768365985801),(1213,500916249433740747871160036878566971506754),(1215,4612122903329531953181),(1221,1026920232789541012),(1227,1121518367436087446),(1229,8191327264456335212694),(1236,1117012568181407864),(1249,1491011),(1250,887309742778818711),(1258,104465887043750),(1263,623979814991496741127470678164),(1271,3481929),(1277,77380587633869427754893516),(1278,8855301951524280041616),(1280,1031423831812767891),(1281,38387453493345594139607071),(1283,1026930674659663941),(1285,100059920719903),(1287,77380144799411771899838671),(1289,136349240836216),(1290,1878069771674361916),(1292,100616589484183),(1296,1387199398966370324),(1308,981901280825409620),(1317,981902380337037398),(1331,9298185943824139460677),(1334,972895731106242695),(1340,1080983771162443888),(1342,633901773380077451713015414940),(1344,29319919505397767626555414),(1346,1139534415213011140),(1353,5132068674705623946038599567777845),(1354,2892057),(1355,104465887043734),(1356,563009333223923732),(1357,37783101282034714451451940),(1358,3416421),(1359,34156213174255431426113604),(1360,232759024105024499357919133704),(1361,11363577188362517651481),(1362,3383639),(1363,3416445),(1364,9445872506202488479932),(1365,9445818463006959935664),(1366,4612172460519766851616),(1367,131401304367238),(1368,130857387319462),(1369,7932820615056929751176),(1370,9335174030111373131952),(1371,3383679),(1372,1053947328648847525),(1373,37783101313563760603562032),(1374,11363464596172608610329),(1375,11363487114170745462809),(1376,981885336094474395),(1377,7969862721992052097160),(1378,8006697641899207491636),(1379,8006751685094735937600),(1380,977347095474798616),(1381,977347096280104984),(1382,1445686270268571668),(1383,1157562001888608320),(1384,14362771508),(1385,36890498926227297430136111252773191822),(1386,38387453493361538668937248),(1387,15348127970173423058976),(1388,1445708813008764960),(1389,1157494381789249600),(1390,3416405),(1391,2892117),(1392,1535780805421957152),(1393,15347983837391013412896),(1394,1040455772025577641),(1395,76473192180267822683013265),(1396,3514721),(1397,3579051200252807127069),(1398,1121522765481689112),(1399,93391917921215851992055840),(1400,10367362937489166041120),(1401,1878031834496139284),(1402,8523368657784919367830),(1403,3449173),(1404,72845455256526777146785932),(1405,8117540287063797637321),(1406,8191327264457543114887),(1407,3579051200253008257049),(1408,314470018906806646048475709472),(1409,3023201),(1410,8633945523490613698722),(1411,8117540287063462060180),(1412,9445818439364976648352),(1413,67101249760377172994998414),(1414,77380144799410671112683673),(1415,1139548157295566941),(1416,9445872508951536042172),(1417,262470492037476332793191841836),(1418,1071983720276615343),(1419,103366241001619),(1420,117110606307475),(1421,160950341060645181805954252808),(1422,9445818439365111021737),(1423,968384434159239314),(1424,9445872513898734166197),(1425,990910129817165977),(1426,855784545856962695),(1427,1153060608667254963),(1428,104465886789779),(1429,59848580340445931772117127),(1430,16643981399),(1431,633901773306272447823716139170),(1432,9335025395928627650708),(1433,3121509),(1434,103366375415956),(1435,972890232944377992),(1436,131957435981998),(1437,3416373),(1438,9445872508950931939516),(1439,9445872508949925167261),(1440,18135953568264067204956180),(1441,2793781),(1442,3136252768095167610900),(1443,25692182716769110367436820),(1444,977365239832690760),(1445,2924885),(1446,3837377677627759034388),(1447,69822882570179408582426774),(1448,1071983718196240553),(1449,1139511323186667668),(1450,855784546259771542),(1451,229253879201812),(1452,29319845709414273399390228),(1453,11342733448),(1454,1153060607593250925),(1455,8302007728899599098006),(1456,116010759012502),(1457,9335052421375286984858),(1458,77380587521269540660576461),(1459,864776896871931929),(1460,11363577188362450542617),(1461,8892402623948336406704),(1462,9224371956933029240979),(1463,1884281),(1464,1085473624411127944),(1465,84122773995574),(1466,9445872482559699689625),(1467,13422362679),(1468,1715904447135522836),(1469,4612100382582213353492),(1470,4612122898381125427225),(1471,169882935853116),(1472,37782326334113491791937556),(1473,1711436584387518493),(1474,314474552304843223513531080736),(1475,117659019255903),(1476,7969952819276588228756),(1477,1445688469493293076),(1478,1040449173949046870),(1479,15348200035464847687728),(1480,3121473),(1481,37782326356634788933599264),(1482,562996686424023069),(1483,636377351153428858003856367752),(1484,1031448573777617060),(1485,105565331120192),(1486,16711852233),(1487,10201260056),(1488,549702807101422341259813699608),(1489,711652310518341665),(1490,96718751334929821528752159),(1491,96718751479049957943935007),(1492,3449161),(1493,257520848090832965900827885576),(1494,257520848090832965900962103304),(1495,76171182126845240645615812),(1496,5192923326925279062997258722361504),(1497,9335106447525834768546),(1498,103366375415972),(1499,117657945759768),(1500,4612172460519766851664),(1501,4612122919274463854624),(1502,4612122918174146920480),(1503,9445818439364506919072),(1504,1878060425221546052),(1505,32644834507269867032854596),(1506,100617461989524),(1507,1153027620096827559),(1508,34155733486841473699938324),(1509,9187487472685860585624),(1510,1139531116677685405),(1511,100065759715352),(1512,15301640279),(1513,37783101264017566357487648),(1514,1139536614974398660),(1515,76473007717341131716468900),(1516,16980582593),(1517,154487558414356),(1518,8191210140077483212833),(1519,9335106447525364908189),(1520,819754092590473241),(1521,2695449),(1522,9924825742699498405954),(1523,257520848017045989606124191776),(1524,229254349103172),(1525,70729244821438359672111252),(1526,16711868629),(1527,864791196093325337),(1528,70729171034457117501440150),(1529,1531277205324603421),(1530,1121527164602982497),(1531,37782916796576829731733536),(1532,1126024165952250003),(1533,633898146528692003996467200157),(1534,8191075032088595030158),(1535,1535780805556273184),(1536,436900846605934617),(1537,19647332235249631598247968),(1538,19647332235249631598215188),(1539,1531274456545533977),(1540,12987016787981905764384),(1541,100067638435892),(1542,140754200223957),(1543,37782916652445147639250976),(1544,1376343),(1545,131953610186864),(1546,616563056637840618469367021703),(1547,12214845527),(1548,1491031),(1549,15975132587005468377096),(1550,77379886400854259230040221),(1551,12987016787982039588881),(1552,12080046132),(1553,1531279404817883209),(1554,100067638763572),(1555,1040442026653720711),(1556,3121493),(1557,37783101282031965672382484),(1558,69219341839931097863651413),(1559,37782326446708430479990809),(1560,563009333559468052),(1561,562996686692261908),(1562,4612122914324849532953),(1563,15385616006044254707804),(1564,67102393593621030745907350),(1565,208919893876828),(1566,117659824807988),(1567,14362329143),(1568,45639163551971814829924372),(1569,58035080926042198874169369),(1570,8412616116498780954676),(1571,1126026915805282482),(1572,8633945525140149616802),(1573,279804977834523939713378205728),(1574,8412616117598292582454),(1575,117661971939383),(1576,14362787926),(1577,14362001463),(1578,227806659411186194648897077268),(1579,66497856775239681491239059),(1580,37782510954696408232853535),(1581,11363577185613537116185),(1582,62870525954605979326881928),(1583,229254349103124),(1584,194069977014292),(1585,54710461135130623822274621),(1586,4612100382582011887636),(1587,14362673279),(1588,10330793705214771929108),(1589,1531279404348022804),(1590,279803768724205352552310767636),(1591,32644834507266018540814344),(1592,117659959025718),(1593,7379400237759766667285),(1594,129757741858885),(1595,117660630114368),(1596,2629913),(1597,11843061914494528831508),(1598,160950945523554989120541605908),(1599,62870636653085369849487502),(1600,3579091735397427052573),(1601,16107044951),(1602,16107880560),(1603,1753256),(1604,6715317457704702353462),(1605,57728606233574892858769428),(1606,8744621485983115149468),(1607,84627500849877976820645893),(1608,14227791956),(1609,7822122094977765023765),(1610,954848886466486293),(1611,959367336615452819),(1612,117658214195228),(1613,1711436585461653596),(1614,1121515615502409814),(1615,76169411045732989051043988),(1616,14363033684),(1617,12986944727638283100185),(1618,1121523314164293758),(1619,68010194889103605864071327),(1620,16711950489),(1621,96718677547953526690521113),(1622,4612194980716792684617),(1623,37783101282028116576018457),(1624,1711436585461653564),(1625,37782916828106975731023932),(1626,71939720383737310022566057),(1627,69823731201487537983512728),(1628,963859941059395735),(1629,136903627440212),(1630,1531292598487195673),(1631,954848893111296149),(1632,140754200305879),(1633,1153060604975915181),(1634,99136086640974748803276808),(1635,3166850113202627131669033295454382120826470417),(1636,8302003217603390636168),(1637,140754200305877),(1638,136904298897601),(1639,16712081633),(1640,105565935476894),(1641,127008962560166),(1642,136904298913985),(1643,37783101282028116576272420),(1644,9298023809294114586780),(1645,1013430327178879174),(1646,972895730300788883),(1647,972895730301067411),(1648,1117010917370028152),(1649,8633945525139679756445),(1650,27808429941757935089778696),(1651,16711950537),(1652,562996686692261913),(1653,314470321470415540720478142508),(1654,549710667369995835211026448518),(1655,109413689344135),(1656,99515734925349),(1657,74960337616136971368841336),(1658,16711868617),(1659,633896029395852146353091379345),(1660,116010624778388),(1661,972869339471618183),(1662,633896029395829624506663829661),(1663,77380587521266241387438240),(1664,703177750965524787600768081940),(1665,633898146528692006745246269599),(1666,118209782243481),(1667,77380144799408473029337248),(1668,77379554476576516559077533),(1669,136905372737752),(1670,9445602261084499468448),(1671,5192923331761425220963724221186220),(1672,138001327235220),(1673,76473450475217251263070368),(1674,1040435979809603759),(1675,7969961830873688367239),(1676,75564874335441879613825181),(1677,68010268703105347361185942),(1678,1013431976379195542),(1679,127008760733831),(1680,7969952822025031950489),(1681,124807187701924),(1682,5132046385739881891808669817422000),(1683,124806717800596),(1684,1117003217701371920),(1685,106389641527147772022104089),(1686,824256598411124871),(1687,1040432131183132807),(1688,972895731105456151),(1689,67102393539577835217404049),(1690,5030552625516973389041000359534712),(1691,864796144500588702),(1692,1711436583582269469),(1693,131403921899695),(1694,100617462079638),(1695,626473528607483721824894992534),(1696,84626873647068122326442006),(1697,96718751334932020552007711),(1698,8191178623676855869590),(1699,9445602261084432236694),(1700,15385147569556574478372),(1701,136904298922177),(1702,6494006103054195196039),(1703,8338788611661828890771),(1704,633896030576466281221019943071),(1705,954848893111279751),(1706,104465887043719),(1707,9335065929974743187604),(1708,9335106449725394895010),(1709,74962182484208473156288614),(1710,1531292598487392285),(1711,140754200305865),(1712,2031703),(1713,9297978754048064987190),(1714,9298194926832661831741),(1715,9298059818841827450941),(1716,84628386334138555909193748),(1717,99136086640987943144554504),(1718,240188176051521727687804821529),(1719,1117003218305491064),(1720,227806659411186194648897060872),(1721,77380587534779238151790760),(1722,8633945523490613641361),(1723,46527199029472871310506186181634629652),(1724,14647012062339038109700),(1725,7822234725107067043924),(1726,1130522268155822230),(1727,3023129),(1728,968373436358566035),(1729,9334921796642577686697),(1730,869295345343127702),(1731,968380035039117471),(1732,96716463925153332906426393),(1733,74961333785352945877303326),(1734,1531277205727518788),(1735,12987079838376621506589),(1736,12987079838376621940768),(1737,84627943571735746252578835),(1738,3579091739247865233428),(1739,227806658968459833280643145748),(1740,125356205211813),(1741,108313439338637),(1742,65289669037080275546341511),(1743,9335025395928628043977),(1744,9150589481488032718968),(1745,626472621212277855036726567032),(1746,594282856124500891624589729940),(1747,136354877923448),(1748,9150553444994096554104),(1749,119860593524862),(1750,435807185773826451725500874887),(1751,12987016787981436035104),(1752,869295345343258793),(1753,968374535333232766),(1754,12987070831176964505632),(1755,208924121587772),(1756,990910129817329812),(1757,7969961827575153287318),(1758,1117010915759415416),(1759,2453374650066725551208452731874227051252883464),(1760,999917329072070806),(1761,208915598762076),(1762,1711436584052072507),(1763,123314344747336099095494722),(1764,1139516820879220884),(1765,864795044384989340),(1766,980480551227314684194674253890),(1767,1139516820879220900),(1768,86441664311034065799340054),(1769,1071983720075550921),(1770,990910129817288852),(1771,1040455773166313607),(1772,99135754568056224505602065),(1773,8523251546600273993878),(1774,1531274456545304595),(1775,990910129816895557),(1776,1040449725718405270),(1777,108312969494662),(1778,7932955736241568268447),(1779,5192923328738667914020240177209492),(1780,8892371093253319286929),(1781,70730204196258027646017698),(1782,2150187984959095415146879673450502),(1783,1085494518957400239),(1784,9445602263833748308143),(1785,67102393539577285327372433),(1786,160950341060645181805954236424),(1787,74961592143371466979074168),(1788,7969961829224622252167),(1789,1589840494832894014),(1790,9335169515514481582200),(1791,626468995135826796303411855517),(1792,9150553435095270621214),(1793,74961370777932934717628536),(1794,10367538587771379154952),(1795,8781690634858913194150),(1796,1139547609352544449),(1797,1117012568180719693),(1798,8523368657784785150088),(1799,9150670547930928717944),(1800,8412688192243150422164),(1801,11363649243757330726917),(1802,9445872508951535780027),(1803,1085494517078286505),(1804,75264524642103917297320087),(1805,100617461145637),(1806,38388006895682649101434911),(1807,1126026365982359730),(1808,122408425186410819356295234),(1809,119688342092277903713206338),(1810,11363577191111296720925),(1811,1121517267924459668),(1812,12987070831177568526368),(1813,4612122919273993863188),(1814,8892384591956164354210),(1815,12617949347),(1816,9445602263833278390417),(1817,999917328869679127),(1818,240188780329855988082560630792),(1819,9297978721614351212598),(1820,8523368657784918950023),(1821,1878069770600489028),(1822,869294244891959444),(1823,7969961813278951940243),(1824,68916741666351189388239046),(1825,7969952822025031950483),(1826,77379554481080115246923921),(1827,8191327264457543311495),(1828,8523395679932774629526),(1829,66498484090639526938181777),(1830,62870636662092569238446220),(1831,1040432131183337631),(1832,70730019575680607756501149),(1833,53198639737299335484866695),(1834,121510263587013),(1835,131957436063918),(1836,871608923411475773052359835680),(1837,130307430351045),(1838,96716463916146683206115345),(1839,12986944721041146249247),(1840,855784546461147305),(1841,9187550532427432124542),(1842,896305396423237766),(1843,122608969900183),(1844,140754200223897),(1845,4612172460519766360093),(1846,106390084249006641368277023),(1847,515044718053547161499015979150),(1848,846776247694631065),(1849,77379554490087314904653984),(1850,139104932864216),(1851,12544222866020157857817),(1852,1884328),(1853,1035950524204638342),(1854,1376377),(1855,8523368657784315240595),(1856,14362673273),(1857,2031784),(1858,9335178533710866424028),(1859,139104932864153),(1860,9445872513900143747292),(1861,294039193618506762628252517960236076802192),(1862,824251651548455047),(1863,1535760462040702996),(1864,562996687027806228),(1865,15680241429891131244592),(1866,12987016787982039638033),(1867,16644751528),(1868,9445818459157528420528),(1869,65288746569249658001080455),(1870,14020088508101866037301),(1871,139104932790465),(1872,4612122919271846379549),(1873,4686035998005518393373),(1874,131404995559591),(1875,3579091735396017741844),(1876,139104932995288),(1877,1711436584052072501),(1878,77380144799411771899830473),(1879,75264155563089663045582945),(1880,4612122919273994092576),(1881,7969961822626344386713),(1882,7785431311701242953865),(1883,279805582297411222430007156758),(1884,569517707998579934010404946054),(1885,138553901154391),(1886,972864940955279495),(1887,14093884491596093440062),(1888,37782068102217756731244573),(1889,250093207781356229803358027796),(1890,14315015698960621871108),(1891,4612122919272651685917),(1892,9445746396616225054880),(1893,972865490711117959),(1894,1878056576125411401),(1895,1121527164602957921),(1896,12986944724889504325663),(1897,129757876101284),(1898,1535784654316535844),(1899,129757876101316),(1900,127008962543725),(1901,1121517267789873300),(1902,1040457421293019271),(1903,15436070967),(1904,972895731307823254),(1905,37783101295547712826638384),(1906,130304208863397),(1907,9445872506202152771741),(1908,7969862721992052097172),(1909,9445872513898734166173),(1910,8449581680390569533588),(1911,9335178530960543547549),(1912,117658348167263),(1913,140754200223945),(1914,77379554490087314904318097),(1915,972895731106570390),(1916,13023838211936606199833),(1917,11843246591219194896409),(1918,237502900961340),(1919,12986944728738600329247),(1920,12986944728738600050713),(1921,999917878962176135),(1922,8191327264457945718919),(1923,1121518367436087431),(1924,8523395679382683246727),(1925,136905372737751),(1926,1035941177416278183),(1927,1491065),(1928,1139543212782321861),(1929,84627500849877976820662289),(1930,11363487114170745462804),(1931,1139528917520589001),(1932,8191322758109539254407),(1933,1139528917520195737),(1934,579414275993122874328551252121),(1935,8892303534860459868296),(1936,1153060607593439420),(1937,8523368650087397916807),(1938,136353804181624),(1939,68010268698602297154412704),(1940,96718751334932021088870425),(1941,968373436022988947),(1942,990910679572709523),(1943,8302007728900203028615),(1944,8449581680389965119635),(1945,127008962543780),(1946,1139534415481462938),(1947,67103352950441143684055186),(1948,1153060608667254995),(1949,16644751480),(1950,1071983719337238694),(1951,111225344864159680946511889),(1952,16644751542),(1953,626472923960300147250765930665),(1954,62871706577752443885592712),(1955,72845344589573134576918664),(1956,1585389670891126816),(1957,10604191774),(1958,96717644530288698296041501),(1959,534855084371945943980223701127),(1960,616563660990074482535658275016),(1961,1040424433662099591),(1962,999919528296767638),(1963,9335065929974743187652),(1964,129757741736132),(1965,100617462005910),(1966,1031448572636594344),(1967,1031440326299386024),(1968,1040432130579267720),(1969,16643981367),(1970,7969898763983680381063),(1971,8302007697010741919892),(1972,1008928926910234782),(1973,15436079171),(1974,1040432131183288470),(1975,7969961814377993674887),(1976,1008928925903593630),(1977,66196437058138960729112723),(1978,1031424932129874068),(1979,963883583378350217),(1980,16644489336),(1981,131957436039345),(1982,1031427681311695017),(1983,1085494515534733448),(1984,72241804197143180798927044),(1985,3579091735397427044381),(1986,4612172460519766794272),(1987,10330793692020162609172),(1988,1040457421293019305),(1989,711647912471830561),(1990,968374537145335961),(1991,977398225181523992),(1992,8634089656273023344775),(1993,633901773896631326170330546338),(1994,12986944728737324982289),(1995,8302034750497363517593),(1996,8302007727800893153481),(1997,1031442526463664276),(1998,130306356609221),(1999,12987070831176628568093),(2000,15033376864),(2001,1531292599292960788),(2002,12986944727637813362705),(2003,1040435979809603753),(2004,1031430430090764457),(2005,84626873538978432130621448),(2006,69823804974946436332699782),(2007,13577880060690827116624),(2008,8449599694789079015572),(2009,104466155495590),(2010,869295344537821334),(2011,1121515609998917656),(2012,123159664599136),(2013,16712081601),(2014,15033172055),(2015,37782510914146418796437524),(2016,15034138720),(2017,15089914069593136472110),(2018,963870935840120918),(2019,999917878961578119),(2020,8523409192380991725769),(2021,68010268423848631332905102),(2022,77380587633869427217891501),(2023,1585320401457225760),(2024,824255500174696583),(2025,972865490711109768),(2026,9150292209824074612856),(2027,12876304794493026664514),(2028,8707894651362471149736),(2029,7969961830870668173448),(2030,7969961814378463568008),(2031,896305396691673222),(2032,17614238568164229386743457245607403566),(2033,96717644530288698027540505),(2034,13023964321524212211785),(2035,309515538777382077359308013641),(2036,15384967396431199903769),(2037,15384967399180247408665),(2038,7969952794534623781014),(2039,7969714099905612619911),(2040,1035941177416278159),(2041,12544240880419003080729),(2042,1387212592837468180),(2043,84626873656075871068520467),(2044,18610672720312785016853349397329739785),(2045,462799306878925532512718438117670727499780),(2046,963883583378350231),(2047,96718234826099057001693229),(2048,12986944723789992796192),(2049,2555858464788871334371309776289822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722853,get4 s2722853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a802c4a30dfd 0x1fda268c4cb09a2 0x1022803c3c50776 0x84c7f6500987a6) (w 0x402e073879a9fdb 0x135626a84cb0df9 0x174269cc3871a71 0x174240fc81f1096)) (q (w 0x3fc6e4500d890a 0xe7c3c08d72a01f 0x404e37b8a76a023 0x8f61be823d0651) (w 0x1c5a80ac52108e9 0x3d45a950178d62 0xe7c3c0840aa033 0x34fe34f8d3ea037))) (q (q (w 0xa5280ec2630cfd 0xd0c1e683d1046a 0x1bda80fc69f0682 0xea264c4c909a6) (w 0x170441944d3810a 0xf0c3f945cd8b9a 0x120480643b98772 0x207c2579004a01b)) (q (w 0xcfa26ac4d50b46 0x632802c237046a 0x1c64336502180e2 0x409635f824ca047) (w 0xf5214ac69f0529 0x1a7c42e43d58d3e 0x307634f8c1c90bb 0x2f7a5cbc69f172d)))) (q (q (q (w 0x1a7c41f4bdf8d3e 0x2ebe34f8bae907f 0x338a624c69f1891 0x1a7c67e4ce38d3e) (w 0x340e34f8d0299fb 0x2ae240dc69f1035 0x1a7c6a84ab98d3e 0x356634f8d589aa3)) (q (w 0x2faa5d9c69f1765 0x1a7c5d84beb8d3e 0x33de34f8cf69763 0x35d2597c69f165d) (w 0x1a7c0064d758d3e 0x4634f8010801b 0x38b2728c69f1ca1 0x1a7c6894e2d8d3e))) (q (q (w 0x2fee34f8bfa9a27 0x2b9a6f5c69f1bd5 0x1a7c7c94ae78d3e 0x2c1634f8b049f27) (w 0x37fa7c8c69f1f21 0x1a7c78e4dff8d3e 0x2fc634f8bf09e3b 0x32d2456c69f1159)) (q (w 0x1a7c19c4cb58d3e 0x1a7e3c4881a8673 0x1d6240dc3bd0fed 0x38bc5d84cf199e2) (w 0x444475027873e 0x440068890a053 0x91c35a866ea057 0x8dc1198330a05b))))) (q (q (q (q (w 0x40c61c98b04a05f 0x2cbc7d487491a1d 0x2c241738cc3160a 0x2c12584c39f2036) (w 0x330e2058405079a 0xe4c6ac8b051a19 0x60c0e74d0d9986 0x236208fc11f0122)) (q (w 0x1d620c1c9a501c2 0xdf43fb4d0f8702 0x3844d8501b86e6 0x3844dc503391ce) (w 0x39446b503591de 0x11e281bc829119a 0x58281cc50d0882 0xd3c46c503b80b2))) (q (q (w 0x924799434f86b2 0x8d465c8342a07b 0x2c960928b249973 0x40fe17582f70529) (w 0xa52820c1111a81 0x6ac0d2807502e2 0xf0c589504397be 0x41161248bb48787)) (q (w 0x411e1ec83d70529 0x4022824cf8914e9 0x9145da5009a062 0x412e25b8478a063) (w 0x413646680ef113d 0x24167b683111209 0x9ca38ac5210e29 0x1c841a3504f8056)))) (q (q (q (w 0x414e1888f6ca0a3 0xa52814c00d2051 0x171c48d5055879a 0x10d48248a06a0af) (w 0x3db2824c42f08b6 0x414c43b50598612 0x3db43908ae4a0b7 0x2c263c08b08a0bb)) (q (w 0x3e061808f810e29 0x417e1198dcf12f9 0x2c82804d0091985 0x9ea688c39f1a22) (w 0x83c8045061a07e 0x2c1413e50098f02 0x41527d4c2491f52 0x38bc584505587a2))) (q (q (w 0x418e2cb8f649613 0x419641f90471cc1 0x419e095813111bd 0x41a606880df0f49) (w 0x2d52350d0470d41 0x2ce418e506b87b2 0xc3c830506d9f12 0x97482e8f6d08e2)) (q (w 0x2fee3c48bfaa0c3 0x30e68238c390529 0x25a2837cd590809 0x23aa838c2371eda) (w 0x2d3c82e50738e52 0xa861508242969f 0x330c67e82e719c5 0x484104815a9987)))))) (q (q (q (q (q (w 0x277e18489dea0eb 0x41de1198bc51289 0xc2419781c320c9 0x4c40958a12a0cb) (w 0x41ee39a89b4a0f3 0x19f27d6cfad0cfd 0x36c478507d9672 0x1cbc4da507f922e)) (q (w 0xf43538c6ea103 0x32d413d8a8b085e 0x28b439a8a75199e 0xcfc1638a0714d2) (w 0x20fc1ca82551a76 0x2a3c19781c319ce 0x420e39583091eea 0x421610a859902b5))) (q (q (w 0x421e83b9083137d 0x421c4df8b531521 0x41947788a5ca10f 0x422658186fca0cb) (w 0x156c8439065137d 0x36c47a5065a0ee 0x2fac5b990879236 0xf84845c0cb066e)) (q (w 0x41dc3989065137e 0xb4c59c508d8196 0x41747b68ab1068a 0x7e4758508f84ba) (w 0x2dcc84188f514ba 0xdc441f8d3d1522 0xc2419b8b53065e 0x1c94061841496a7)))) (q (q (q (w 0x2d4c8454eb18cae 0x1cc44df83e10196 0x420e0659077211a 0xc240e1901f17d5) (w 0x42361ce89f6a117 0x27dc6d8cdb11891 0x26fc0658309065e 0x32c83b90830e62)) (q (w 0x411c41f9030a107 0x171c630509187b2 0x91419647978f2e 0x494398887698c3) (w 0x41dc41f8d3d0236 0x39c618480f51ce2 0x4ea41cc5c51071 0xcfc84882c7209e))) (q (q (w 0x413e184883f04aa 0x3dec246842d2071 0x1a043bc859d13fa 0x2d4a849c74304f6) (w 0x413a5a9d07720ca 0x21da832c0ef0656 0x1c343c850958262 0x339c23c873f04f6)) (q (w 0x50c5a68a2d0832 0x424c39f414394d2 0x50c431873514ea 0x355412d8cef0056) (w 0x8ec12290950276 0x14fc8328bb5208a 0x260407783090ab6 0xd0c12d88768287))))) (q (q (q (q (w 0x1cc45a980ef0286 0xf8418490831ce2 0x11c422a470d9ac2 0x9ec3408779196e) (w 0x1c247584b538e86 0x2dca384c25504ba 0x1d7c39f4cb7866e 0x1d7e18486570e4a)) (q (w 0x30c3af8b530e7d 0x2ecc55c88771a76 0x14fc19f89df06be 0xc241978f750ab6) (w 0x3dd43848bc5196e 0x9ea384c309065e 0x96c015835f1572 0x2f1419787091aaa))) (q (q (w 0x21da384c30920ee 0x1cd453a475f816e 0x1cd4619891093bf 0x2d4e5d98ebb06e2) (w 0x1cc41f0875f0e11 0x3fa3afcd610e1a 0x1d7c65bc0b7024a 0x35841f0853f0e12)) (q (w 0x327a3afc7310e1a 0x2d4a738c32f1766 0x34f41a1823520b2 0x353c43b4b538612) (w 0x41141228657052a 0x96c7388b53176a 0x2a5c69e8343046a 0x1c34398875f20b2)))) (q (q (q (w 0x1c36184908307c2 0x42323afc24520a9 0x2d4e184832f0e62 0x425482a8d550275) (w 0x2ed412287310286 0x3bc07a855b20ca 0x23ee47d894c8287 0x96c5da875f10a5)) (q (w 0x2a5c69e8343107e 0x2d4c07788fb0286 0xc2484181871ac2 0x1cc438441438e1a) (w 0x1d7e39a89ea8e13 0x14fc3848951197d 0x415473047099ac2 0xc2419781c31892))) (q (q (w 0x214e1848db08387 0x2dc07f81530e85 0x358429f87090386 0xfd40a987408387) (w 0x40bc8028e2f01fe 0x14fc0e1800f129a 0x41643af41c39ac2 0x214c818901e87eb)) (q (w 0x70c1a1823507ea 0xa4c184870d0286 0x70e7bb827a8287 0x138414a82f720c2) (w 0x2b943a182d31672 0xc3c39083451562 0xeac4be43f58686 0x3fc1249045209e))))))) (q (q (q (q (q (q (w 0x3dd43a180b702a6 0x2ecc548415394d2 0xd0c11a8a69208a 0x54e18481531a7a) (w 0x19f2384c2470f59 0x17644d4470d8dc2 0x144428e89a891f7 0x2d4e0fd8fa492a3)) (q (w 0x1c4a6a7c61f1351 0x13fc57046e38dc6 0x14c5094ae19846 0x2fa620c8be89b63) (w 0x28a26d6c04f1b59 0x1afc14a4eb19812 0x3e963d682949d77 0x3e92818c55b1e81))) (q (q (w 0xb145d98f7d1a46 0x10027bec27904fa 0x50c41e4fa5842e 0x3e7433741438e72) (w 0x171c0f98ae09f3b 0x413e40b888895c3 0x19ba830cadf1845 0x419619a8d270ec6)) (q (w 0x3df61248b5b1ef9 0x420e12c82e904e9 0x1ccc846c72f13a1 0x42567ce8670a127) (w 0x425e39a873913a1 0x11e27a9c0571ea5 0x3dec72b848d085a 0x309c22486810592)))) (q (q (q (w 0xa5284cc05704be 0xcbc19a830b048a 0x36b284ec83f2137 0x10e45404dad85ea) (w 0x2e5a21cc60709e6 0x22342a14b9788e6 0x413c1f7509f8d4e 0x428e00c8546a143)) (q (w 0x532852c2db07dd 0x10a45d74e059c0a 0x342e2cc8d0aa14f 0x23ea661c21b1985) (w 0x108c33948fb8bd2 0x348c84a50a98d66 0xa5419c870ca157 0x70a856c7190e92))) (q (q (w 0xc3c55884e1207e 0x70e12e8f6d20ba 0x281a81fc73913b1 0x225c432866119ce) (w 0x1cc454586a71962 0x21960a183810f06 0x11ec23f84d708b1 0x42c63658680a15f)) (q (w 0x1892859c25d07e9 0x21965e88d6110ca 0x3eb285ac5151351 0x42e632a90b784ba) (w 0x29d485dcf89006e 0x1cc460b855b0e6a 0x411c5f850bd99ce 0x260485989de97e3))))) (q (q (q (q (w 0x306485fc55b0e62 0x358443290bd2183 0x21941f0878e90cb 0x3164398893ca17b) (w 0x156c7de85c51de2 0x31640908c1898b3 0x306643281430702 0x306660c90c12179)) (q (w 0x3ef262cc60b1dfd 0x30d45cf486590ca 0x21960a18c1910ca 0x2eb260cccef0825) (w 0x2d0c7124bad83f6 0x219643286249dff 0x124a134c2c504d1 0x1cc44fb50bd8476))) (q (q (w 0x430e7de87872183 0x27dc862c72f13d5 0x43263978a54a18f 0x430e43290c31ac1) (w 0x427a865c6d31625 0x106476c509f8836 0x7dc28286389db3 0x171c0f68bfea19b)) (q (w 0xfe47d94bf397e6 0x78449e4bff960a 0x23d409580e119ca 0xf40158b7310ee) (w 0x9740838bff04f6 0x27dc4c089dd217e 0x1ce45678a750b8a 0x430c6b087310e6a)))) (q (q (q (w 0xee2432c8650286 0xb846fa4b738f36 0x231c6fac1f5008e 0x433e1ec8346a187) (w 0x194a868cfe90f9d 0x145c38b50d38a36 0x219439f8d60a1ab 0x3fae7f587ce90cb)) (q (w 0x23d286bc1171125 0x436639890bf0242 0x9d286dc73113bd 0x9ea86ec233046a) (w 0x437e12e8ae508e2 0xd12858c42f2161 0x97418e906d05a6 0x438e75f8a70a1c3))) (q (q (w 0x43960fd82e107dd 0x439e17a82e90529 0x14140fd8ad921c9 0x43ae3048a8ea1d3) (w 0x26a2876c73115b5 0x371a877c5d70bce 0xedc40d40038006 0x206e7c18916876f)) (q (w 0x1c84187870d0529 0x1da2878d047068e 0x408e35e84232046 0x1ae4879d0550805) (w 0x1de47de50f58602 0x21da7dec8651ac2 0x42fc87bc1310256 0x18242ad8ef113ba)))))) (q (q (q (q (q (w 0x43e639c8d611f7a 0x10c456e80030a85 0x2a0442b9049086e 0x2eb2001c1e71da2) (w 0x29d4465803d086a 0x7f4859820502ae 0x32c001893d0242 0x246c4c090f90ab6)) (q (w 0x200c51684ff15d6 0x3ef43a78acf04d6 0xe6b088650286 0x2a0442b904916ad) (w 0x24f2218c1e71da2 0x43e4001843121b2 0x200c51684ff11ba 0x2b3c13588f513ba))) (q (q (w 0x21943988fbd0e9e 0x41c85f40039ac2 0x1cc44ee80030863 0x2f2a001c7391ac2) (w 0x156c29f843588b6 0x232c62e8bf095d7 0xf42768505127a 0x53c31b81070222)) (q (w 0x2b743eb88570296 0x10ea5d6c981108a 0x21842ae863709e6 0x1cd43e687d7154a) (w 0x10c650b84310296 0x14147b0805d1195 0x218424986370476 0x1f3c3eb8a751676)))) (q (q (q (w 0x10c408a814b0e6a 0x28b45d685450b86 0x9ac4ee891b15d6 0x1ce40fc887d0e62) (w 0x21943bc874f06a6 0x2fcc070813d1ac2 0x50c7de90f90006 0x21943a7872b21da)) (q (w 0x45627c881e8007 0x10c66b080030e7d 0x10ee37b8b030c6d 0x35ca27cc2c7165d) (w 0x21961cf8bb10c86 0x126243ed00520dd 0xa5224cc33f178e 0x2b3c39f4aeb8dca))) (q (q (w 0x271a5d6c74f0e62 0xa525f9c9cd0b2a 0x171c48b4c5d811e 0x3ef636a8b129da3) (w 0x19c25d6cbad1ac1 0x2a1a812c66d204a 0x101a824ca650d22 0x2c1413d44079ab2)) (q (w 0x17c5ad506f96b6 0x81c0908d46a17f 0x6440378cc6a1b3 0x331e83e867e80df) (w 0x415283ec6c50edd 0x148480b50f99b06 0x43ee0158062a02f 0x297a802c3d32009))))) (q (q (q (q (w 0x38b2345ca630d16 0x9248554e159c2a 0x2f562118bd4a157 0x27ca87ec6b70e2d) (w 0x1ae414a50ff8e56 0x346668c8294a203 0x177e3a385df0edd 0x1c643a48def0529)) (q (w 0x441682381cea207 0x57a883d04710b9 0x1b5486551098242 0x3aee3a48ebaa197) (w 0x1dbc35f90471a31 0x1af42f987689a33 0x443625b89faa217 0x2f7c3b68ebb0ee1))) (q (q (w 0x443e1af83ae9d77 0x1dc2886d10d0ed1 0x44465ef82950d86 0x4092867c261219d) (w 0xb6c80d51138852 0x1b3e36786d0a22b 0x17cc28c80770989 0xfc2368c6bd0846)) (q (w 0x61288bc1fb15b2 0x2e2c1f445b38b66 0x15f47e451198782 0xc562bd83149f93) (w 0x3f6a117c77d045d 0x17481c4fdb8af6 0x405e3be9016a073 0x32e27a8c5791ea1)))) (q (q (q (w 0x86c5fd4cb9846e 0x4276817909c97f7 0x426a74ac6111d29 0x103420f4e2f9c5e) (w 0x47e004811e881b 0x1b3a20fc77f21e9 0x40bc5f546cf8d36 0x349680b8d2497d7)) (q (w 0x2192738d02f1ce1 0xd2488c48658f02 0x135637c84d4a137 0x332a37cc3ab162d) (w 0xe7c5844ccb8ef2 0x36b60ff8dac9613 0x346208fc497023d 0x33bc76e4d1997be))) (q (q (w 0x44662ca8e74a1eb 0x35ca88dc797120d 0x124a6b9c3ab0bd6 0x2b742a38b3b0cba) (w 0xd4c0fc814b0f9e 0x41b416490de8cbb 0x1974534831d0caa 0x166c001810711ea)) (q (w 0x28b44ee8a5d2166 0x26043a18a83137e 0x2eb42ad88630e7e 0x1de439f465d93be) (w 0x1ce4608865d223b 0x28b440188f48cbb 0x1dc43a49100a23f 0x44865ef91018eda)))))))) (q (q (q (q (q (q (q (w 0x1c643a487090529 0x2b2c3a151239a32 0x1976398865c9597 0x1be484890990275) (w 0x9147b05091a11e 0x3394778803d208e 0x424448d85c71b2a 0x974847833f020e)) (q (w 0x7e432c868514ea 0x50c54581530612 0x28b443189dd14ba 0x156c29f874f1302) (w 0x4f45d6911d062e 0x1d8c239867282a7 0x33968228f7d0492 0xcfa0a9c73102a5))) (q (q (w 0x23ac466825d2122 0x339447486850f2e 0x1cfc3a188ef0286 0x236442488d30612) (w 0xc5c2ad853f0e9e 0x446a3cbd11f1006 0x1e5c4e388e12032 0x2eb40a98acb223e)) (q (w 0x54e39c8c110cba 0x14fc3a1911d0b39 0x197609e845b0ab6 0x2a0c54586910861) (w 0x42cc09290b88f2f 0x23d4218868d14ea 0x2a0c4ee8a8b14d2 0x212622d855b1302)))) (q (q (q (w 0x197439c88630f2e 0x53a0a9cc1102a6 0x167232ec1f5008e 0x1cc40a94acb8ef2) (w 0x1e5e431879682a7 0x41943a181551595 0x2b2e7be82490e7e 0x2b2c398879714d1)) (q (w 0x2b2e29f855b08b6 0xd1a0a9c1531ac1 0x18646a74bad8e3a 0x70c2708ffc99cb) (w 0x30e26a7c31d1f12 0x52a61cd0471a66 0x1c643d64d3383d6 0x415455c86bf0ed6))) (q (q (w 0x1eb62058405079a 0x3ff60f981f91199 0x439280cc73114e9 0x6f60fd8505037a) (w 0x2c02639cc7311c1 0x88481350658daa 0x2e7c0708292a11f 0x42e6401909182a6)) (q (w 0x218c51687971091 0x30448488739027a 0x29d23cbc7312172 0x92484c8a690d0a) (w 0x1be40a1833510ee 0x14fc8438a8b0756 0x1e5c18b81530196 0x208c43187311822))))) (q (q (q (q (w 0x54e2ad853f086a 0x2b2c0a988031045 0x2f0a0a9cc110f2e 0x44740a944358836) (w 0x1e5e39b8a7082a7 0x1fe20a9c1531659 0x38ba424c2df05b6 0x1cac0a94acb9766)) (q (w 0x2f0e390834082a7 0x195476982b11fb1 0x42662248412a123 0x235a85cc17b0b6d) (w 0x3ddc65a50e586b2 0x3dfe14786e11efe 0x446e0068011082d 0x1db2343c6870d15))) (q (q (w 0xb4c836468b8e32 0x43961aa90e4a23f 0x1fda892c153131d 0xdcc1be900720ca) (w 0x1ece3d9814aa0cb 0x27ea832d11520c9 0x144432551278e8e 0x42268448636a253)) (q (w 0x44ae07885371661 0x44b64d68ccb1361 0x18dc897ca950295 0x44ce30581112263) (w 0xd0a773c5f11dcd 0x2b289ac237046a 0x44541f751379aea 0x44e6803911587d6)))) (q (q (q (w 0x441a722c5891c89 0x2340e75107a26a 0x19545cc513b8c3e 0x73c26c80aea27b) (w 0x3f42a9513f811a 0x45063a3853517f2 0x13e620284f90815 0x245a8a1c1531921)) (q (w 0x3c5639f89f31e2a 0x2d6e12e8b5b07e9 0x2d6c4f98a930645 0x2d6e3eb814f007a) (w 0x97433a907107e9 0x18cc3048a8f20e3 0x1d743b08b5b10c2 0x16e42ad81071e2a))) (q (q (w 0x43aa3aec5f116ce 0x34ac5164b5b8e7e 0x2a3c3a7826b173a 0x18cc3048b5b15b6) (w 0x1d740a587d710c2 0x1d3c2dc85f116ce 0x2d6e39f8b2c8ebb 0x3c5685b803715c9)) (q (w 0x42de13a82b504a5 0x2b1c49284ff2265 0x1f5440a8fe313e2 0x7844924ac78296) (w 0xabc8238ac71746 0xcfc1da90b705ae 0x1c8411c86550ede 0x2e740838f150e32)))))) (q (q (q (q (q (w 0x156c431874320e2 0x1d746b0825d02a6 0x26a23aecc112286 0xa52492c5db0bda) (w 0xcfc1af8ac7858e 0x3c5415587210472 0x9748388b9d04ea 0x1d767fa875ca1d7)) (q (w 0x41c0a581f921d9 0x2d6c6b0855b20e2 0x1d3c3ae88070faa 0xb5c85b475d9822) (w 0x205448683ef1dde 0x52c43a87d506fe 0x33440ef825321d6 0xcfc1da9067125e))) (q (q (w 0x41c38c87210caa 0x279c5ce83f51e2a 0x450c3ae8a5912c6 0x1d76608825d0ab6) (w 0x41c27f86092261 0x26e41fa8ac5137e 0x26c4431874303f2 0x1d744dd8945134e)) (q (w 0x304412e81530ab6 0x27cc876873e87eb 0xd4c149475d8e9e 0x20f41fa875d8eba) (w 0x1d1c6cf89a887eb 0x44746b048758e36 0x367e1e38c0496b7 0x2cb21facb5b07e9)))) (q (q (q (w 0x401a1fac3f517b2 0x104c5724b5b85be 0x4c40958ff5882e 0x43ae88f831ca16f) (w 0xdd61ba83830fed 0xe0e1f58b5b07e1 0xde61bc83890fed 0x32e21c4c4b30855)) (q (w 0x9fc80d4b5ba00a 0xfd21c1d1390706 0xfd639c8b9f0e56 0x284a62bc0f118ad) (w 0xa641f84cb981e2 0x426a14cc37d0652 0x149a802c37d05be 0x864293509b841a))) (q (q (w 0x3400884108a4f 0x27ca876c427093a 0xd1288ec35706a6 0x10dc550511f806e) (w 0x401c7f144378082 0x1e0410d84f89543 0x1cec3ae5131874a 0x1274209475d97b2)) (q (w 0x112421085370a6a 0x11f423f85530882 0x8d420a51338b1e 0x1c7c29b867f1a3e) (w 0x44cc2a9855908da 0x407420a446d8b1e 0x11b438f853708d2 0xa52234c5590aa6))))) (q (q (q (q (w 0x43dc838446d8d86 0x11a62c784689a3f 0x347e2ad8d1f1345 0x9ec7b082f504a5) (w 0x268c465825d1f12 0x3582899c03d008e 0x53268fc7311a3e 0x218421787d72266)) (q (w 0x156c77886371502 0x44ce49e81e10222 0x448417886e11569 0x14041358a8b1196) (w 0x347c89984ed09fe 0x1d3c2348a2d0eba 0x32c6b08ccb14ba 0x1cc448d85f11302))) (q (q (w 0x1cc460b83f501b2 0xa4e14982f1a286 0x37321fac1ff2085 0x11a67e786371b1e) (w 0x414a149c293173d 0xc3c646475d8236 0x2eb41a3876d0ed2 0x1a0c274803a956b)) (q (w 0x33444fe444f889e 0x323604280a893fb 0x32043c087014d 0x3d5a68fc4b309b6) (w 0x4424e84150822 0x3b2445b851b001a 0x16342f18b0d0ca6 0x1fe443d4b0d8efa)))) (q (q (q (w 0x363e82a885c90f7 0x1ac42128f591dd9 0x176c29a85509b9b 0x410e00e82429eb3) (w 0x2d025b8c05f16e1 0x28a2829c11101b2 0xf7a899c8c7008e 0x155a1efc2890516)) (q (w 0x44006841501fa 0x44e635e90ed093a 0x23d28a1c5f11dd5 0x22d28a2c9dd0696) (w 0x88458651478a02 0x45262728712961b 0x21a880cd592201 0x884764404d809a))) (q (q (w 0x2dc07e40878b1a 0x31843628aa8a297 0x178c4fd871d073e 0xbb4026841093f7) (w 0x154c6ac8d9b01da 0x3d643b68fcd2286 0x14ac4d487470a6a 0x884043865312b2)) (q (w 0x1364bc85e30b1a 0x43b489c8f391ead 0x127420a40878bc6 0x1c6c8858959801a) (w 0x43b40438f572256 0x366e1108d12810f 0x23aa79cc30304f5 0x18e27e6c91103da))))))) (q (q (q (q (q (q (w 0x453627b91398b92 0x4154176821d0811 0x10942c885508813 0x45462c88eeca29f) (w 0xfc41f582df076d 0x44e627d9138a2a7 0x3bba7ebcfd70ba5 0x1dd26d2c5f11b4a)) (q (w 0xef485251558796 0xdd6418915306ea 0x10942c8805f08fd 0x1a6434d9012a2af) (w 0x456627f8a8aa027 0x456e418901b22a5 0x23aa1bad13906e9 0x109423c51398e5e))) (q (q (w 0x43e43bf8b1ca2bb 0x9246e74b1d873e 0x109484c847aa1f3 0x42662c8805f129e) (w 0x14a425b84b30cd9 0x8ae350822aa2bf 0x3eca350c0b901f9 0x11d27d9d06f079a)) (q (w 0x39828b0c47f005e 0x39863918d5907e6 0x1e82291c2190a45 0x1dba06bc0d7191e) (w 0x9744ea4c8f897a 0x1ddc3bf89f293ab 0xb943cf87faa2c7 0x1fd627787f48f3f)))) (q (q (q (w 0x1fee0f981fb1155 0x404a455c41b1c75 0xd12809ca7709fe 0x15845b051659e1a) (w 0x22364468c6a8ac3 0x459e29985750ad5 0x29ea8b4c72f14d5 0x45b633b916b8e4e)) (q (w 0x20d28b7c57f22d5 0x1c9c5415171826e 0x45bc3a1916aa2e7 0x45c28b5ca491506) (w 0x26641848f6d025e 0x45be524872f14d6 0x29aa8b8cf6d22d1 0x45c4390872f15ca))) (q (q (w 0x44ba8bac13522e3 0x13fc4f6863706a6 0x218c39f8a770ef6 0x28dc0708f8514fe) (w 0x18448b8810717da 0x26648ba893503c2 0x45c653d89b70d32 0x30c607086991861)) (q (w 0x1a34835906d14d5 0x2984441897b1332 0x121c6048c4b10b6 0x282434d84890906) (w 0x10d2241ca7709fe 0x448a21ac6990d22 0x10d4530899920d6 0x120c2dc85c71226))))) (q (q (q (q (w 0x29fc4318a7709fe 0x4d44cb8a371862 0x25bc2ff8611126a 0x10d62178a25136e) (w 0x97487585670689 0x218c3a1872f14d6 0x11448b444839332 0x389c2a880f10822)) (q (w 0x28dc48985330af2 0x2ab47c285cb0b72 0x1a642418a7f090f 0x1a64243448392de) (w 0x2c0c809448792de 0x29dc27f86910c6e 0x29842438a7f10c6 0x10d651284350906))) (q (q (w 0xd1418880391069 0x27b409a83d31b0a 0x10d40f081f9126a 0x10d653d8a2522e2) (w 0x10d2241c0e10295 0x45bc8b98a7b19ea 0x45b4476916b14ae 0x10d64e98a491506)) (q (w 0x622243c731145d 0xa2424685170d46 0x122630f91288313 0x1ab2258c4b100e1) (w 0x1cd451744ab8956 0x20d63978a348d5b 0x115a489c1fb0c6d 0x24d62b6856f0c46)))) (q (q (q (w 0x28d2356c6ad1469 0x33bc22a496f8e6a 0x19fc1a186df0ace 0xe3c716497b8cfa) (w 0xe3e5df8d031aa2 0x2fc1b1819502fd 0x26663b681958376 0x124424b88b70a55)) (q (w 0x1484166910c916f 0x22de2eb8747116e 0x266679a89991ea9 0x28f445bc535116d) (w 0x3cd40dd8f549413 0x19245048153149e 0x28962eb864d041a 0x1bea51bcea90a55))) (q (q (w 0x357c51b4a57a09e 0x19245128491092e 0x28962eb864d041a 0x3d5451bc72714a5) (w 0x19340dd8a250e56 0x3cd451b41bb8bae 0x6ee512872b0376 0x2662148c29102fd)) (q (w 0x26662eb864d0e8e 0x28964cc8153146d 0x293a530c729148d 0x28940a989990e7e) (w 0x29fe39989d8944b 0x22dc581c72b145d 0x1924326821f116f 0x2efe4cc8a250bae)))))) (q (q (q (q (q (w 0x26bc2db83970325 0x1d1c39585351aae 0x1c9c52043978bae 0x1d1c3b683971863) (w 0x26642eb864d0376 0x1a842db4397944a 0xc5c58185351aae 0x2efc45b8219072e)) (q (w 0x175c32686490e8e 0x64a1cbc999144a 0x14d46ab85b706c6 0x28f20c9c5d70e8e) (w 0xe5c3b681930e7a 0x6ec2eb864d0e8e 0x1cac51b4193944a 0xca4151818c8377))) (q (q (w 0x38945a18c6a831b 0x19263938980872f 0x8de11b82390e49 0xfcc6ac819516a9) (w 0x3c14841958eda 0x5fc1b1876c8523 0x376c14a417f8e8e 0xe8c3b64363a0aa)) (q (w 0x3142b9845706c6 0x5fc00480bf02fa 0x125c107821b0522 0x14e43a38f350bae) (w 0x1e0430b81930afa 0x1cf61d187708d43 0x115c1b188b78d72 0x2fc0be80c50ae6)))) (q (q (q (w 0x125c295817f0012 0x3cd457385390922 0x175c32781930afa 0x101a062c7810c2e) (w 0xd1a0bec08b1aea 0x5f40188aaf1562 0x73c2b9803308ae 0x125c0bd83d3026a)) (q (w 0x3bac06240318a72 0x15f479a87470062 0x185c2eb87810326 0x1a8429c8747046e) (w 0x1e0414881948063 0x1a410785d70e8e 0x5ee730876c818b 0x5f64d68153135d))) (q (q (w 0x1a40bd86410b6d 0x3142eb87470f02 0x2d5487d827a818b 0xfcc1fe8d5904aa) (w 0x1a41108223018a 0x9ec02b813a818b 0x9545aa833f0622 0x1db41f983fd1ab2)) (q (w 0x1a45ad80c502f7 0xc43c087470bae 0x4502062c221041e 0x26420bfc2cd0cae) (w 0xc4107822102f6 0x5ee3a385d70f02 0x28f42c4853502fd 0x5ec0a982930e56))))) (q (q (q (q (w 0x1e043a385d71642 0x53a0bdd1190442 0x1db4517837121a2 0x294c3938a4f1996) (w 0x239450e80d9008e 0x2c844d7890b117a 0x1e043a380310bae 0x314110822303a6)) (q (w 0x245c665890882ff 0x24e4665892a832b 0x23c466588e2846f 0x414c89689ba8523) (w 0xdc40ca82370522 0x175c590862b0eda 0x83c0e987810e8e 0x5fc0a980c50442))) (q (q (w 0x257a062c17f0e56 0x5ec4bc817f8e56 0x31601880c52232 0x5ee4af8d0d1321) (w 0x65606280310f02 0x8de4bc8d0d133d 0x2d6c1b1cd0d131d 0x1e0411b8e750b16)) (q (w 0x314018813d046f 0x3562203c19502a6 0x25e44788a090812 0xe8c06287410ca6) (w 0x1e040ca81530eda 0x31620387470bae 0x23c451e8b0d0099 0x3a1c148404d8f02)))) (q (q (q (w 0x314564845b009a 0x1cac0ca8153080e 0x54c0bd40c5832a 0x1e0401880c50436) (w 0xc44ad83628063 0x1d1c062821b2286 0x34345d840318f02 0x92c82a8404818b)) (q (w 0x8da0bdcdcf073e 0x35820cac55b0e56 0x360c80f42379996 0x403c05b898f0612) (w 0x8dc0ca821b1b92 0x654149896e832b 0x2f1c19f4195846e 0x41542018e15060a))) (q (q (w 0xc241cf87810496 0x1d3c82f8ae71b9e 0x28bc45d900e846f 0x404443285e30c76) (w 0x417c11b80c51ae6 0x3160ca87810e9e 0x2a145548de11cb5 0xa241d18267131e)) (q (w 0x1e04097901f0686 0x6544c883110012 0xa4621f856a846f 0x14cc2ba80fd1aad) (w 0x178c8988991060b 0x3140ca8237131e 0x2324764849c846f 0xc142f183a50436))))))))) (q (q (q (q (q (q (q (q (w 0x257c4ad8575150a 0x8dc1b1c781001e 0x8de0188195018a 0x15d46fb861b010d) (w 0x3cda203ca4f0a66 0x21c30d91671176 0x2644043c5330aea 0x8dc4c787810062)) (q (w 0x65401880c506c6 0xd8c0438a36818b 0xc43c090f9080e 0x21e66580c5032a) (w 0x332c11bca37149d 0x23244fd4407832a 0x1d3c82f839f163a 0x232400844098f02))) (q (q (w 0x22ec1a0861b07e6 0x34341828311025e 0x2a1420483631986 0x1e0404384070aea) (w 0x21e06281950062 0x3163da8c311479 0x360c807812f203d 0x31451743058612)) (q (w 0x602043c195010e 0x4bc1a080c9079a 0x15ba062c3110a76 0x151a0c0c57d0826) (w 0x1f3c56e8727140e 0x369c5474195829e 0x31ba0cac19506c7 0x29c451486890836)))) (q (q (q (w 0x31bc4d5440794ca 0x1a1c1ab8c451366 0x25da0cac195080e 0x1afc20f8195056a) (w 0x15b432187710d4a 0x18f42178f0d0c36 0x34340e987b50302 0x24c43c08cc31052)) (q (w 0x407c1a183f307ee 0x34342fe8f6d0682 0x1e046619009018a 0x2d546ac41818062) (w 0x346c3b6419587e6 0x1c7439181950c82 0x6063c08d0d0302 0x6564d487271b55))) (q (q (w 0x652203c7271459 0x6563da8495091e 0x1982204c06304f5 0x4dc0ca463b8836) (w 0xc1408280c50302 0xc43c08cc32012 0x25e2062c0870a7e 0x3163da80c50c92)) (q (w 0x1c4a082c72711e9 0x414478418189c2 0x31606287b5032b 0x293a182c7810e7d) (w 0x294c182863d8e4e 0x314043c08702a6 0x19bc1598fd8818b 0x190e0a98990860b))))) (q (q (q (q (w 0xa4630d857d0521 0x1052324c7811981 0x15f41488e471176 0x3144cf46878c36) (w 0x39f2043c0870c92 0x39ca043c087018a 0x4052062c57d0c36 0x4453c84111bd6)) (q (w 0x257a350c57d001a 0x178c4c748659a0a 0x351c09482369193 0x3a1c3c087ad1ab2) (w 0x21940a980870442 0x1eb604388c902a6 0x3140ad80110205 0x23262cb82210252))) (q (q (w 0x23244b7c643131d 0xc42cb8cff0bd6 0x1e043d690270bc6 0x256a3d6c0870442) (w 0x40a464c95f02a6 0x17c4288b091fa6 0x8842f185eb0f5a 0x292a081c0870b2e)) (q (w 0x3d5c51c81530596 0x442088413082a 0x33fc0818ec9093a 0xc43c0859720c6) (w 0x18a2081c0870442 0x356486c8d470252 0x3b24329852b0462 0x88401887810c9a)))) (q (q (q (w 0x21c5738d9b0206 0x263c0a982368063 0x1e0468680310b02 0x8c604382211d0e) (w 0x8c4295cd051191 0x1cac4324231810e 0x14fc2c6804d0062 0x21c743813d0462)) (q (w 0x343432140318206 0x1e0401885e30a56 0x423a026c0870442 0x178c2958d0d02f6) (w 0x21c11087810062 0x44940268a2e82f7 0x178c29587811a1a 0x13604382210062))) (q (q (w 0x16040948e8b02b5 0x3434573817b009a 0xc42f185eb0a56 0x1e0404382210206) (w 0x13638f856a8063 0x21e26b800d08ad 0x26fc081c7271375 0x8c630d8ef482f7)) (q (w 0x2762295c72d1ec5 0x190e29586299e1e 0x1e063c08e690062 0x64a3d6c733111d) (w 0x1c9c53f41938c2e 0x1da66be876890a3 0x15c42b785af0c4d 0x183436987748b5f)))))) (q (q (q (q (q (w 0x53c00c854890cb 0x2b7443087d701be 0x1094339401990ae 0x4dc09784109193) (w 0xa6c6e287f292ef 0x27ee3948a549333 0xdba504c6550cf5 0x15421b7c7490726)) (q (w 0x3a821c9d0ed0bc2 0xb6c2834a2583e2 0x4bc0644a3985b2 0x15aa53cc53b0622) (w 0x2722557c413082a 0x1aba564c9cb02a6 0x2902357c7f910e6 0xdfc0694ae7906a))) (q (q (w 0x2174169865a9607 0x28ba42ec28904c2 0x34a584cc910cee 0xc3c7164b0d8702) (w 0x2d6e6718404963b 0x1bc25d8c0b70275 0x8aa378c48d0966 0x91c1fb80a501ee)) (q (w 0x3a347e88f6502ba 0x42bc01c8037164a 0x109484c915708f6 0x318482a40a580be) (w 0x8ae54b830910a6 0x1e441fbc6c90e21 0xcc43b2835f1572 0x2a942ae89af065e)))) (q (q (q (w 0x3344778863310aa 0x1cfc5fa833f0b72 0x135c2c58107085e 0x10ac2ab813f0182) (w 0x115424684e117ea 0x30c05b858f006e 0x4ac2c98ba307c2 0x1d9618090dc8abb)) (q (w 0x2a9633b873512bd 0x234a592c38107d1 0x3eb2552c979154a 0x8e411a800b217e) (w 0x19dc5528969106e 0x2c00788d312f2 0x2efe3588ed2954b 0x3eb2622c72d111d))) (q (q (w 0x312e11c82350016 0x2c0078d051889 0x17a47934c4582fe 0x31be06a900a98c3) (w 0x2a92677c4f71625 0x2e62469c8d3188a 0x2e0a552c2390466 0x13fc7cf4805900a)) (q (w 0x33fe22b8572988b 0x3d22681c4d708ad 0x42844004d0595d2 0x346e71090069a1b) (w 0x3f9a6a8cfaf0d05 0x22426abc4ff0b8a 0x2cec7094d738e5e 0x8d43768cc69b07))))) (q (q (q (q (w 0x3c6b9828d0472 0x223a11cc9810016 0x1754326428d8e6e 0x7d41f84d9b8c2e) (w 0x175424e4dcf85c2 0x1ca44484ddb8bc2 0x30e609a8c389c2b 0x2d7a712c7271425)) (q (w 0x21da5afc5810246 0x433c5ef4e2d8e4e 0x1d52730cb270ee2 0xe141db45c18b82) (w 0x3fd46b943b7a2a6 0x1eb443b8239106e 0x37c3d047ad90ee 0xb3c3744d7381a2))) (q (q (w 0x1542167c67f0cf6 0x214c8224e738aea 0x3a2e2c785509cfb 0x1d4a746c72f10ed) (w 0x2a9c6358667063e 0xc7e20d8add153a 0x47a764c8270525 0x3c0a08fc61f0412)) (q (w 0x185c781461f8c36 0x1c6425d8c8e9da7 0x13240118dec991f 0x16ec27f824f1ad6) (w 0x222a6f6c41b0b86 0x1446464eeb81d6 0x3bd62208e40991b 0x54c793c5c51521)))) (q (q (q (w 0x3cde4138a8e9e6b 0x29027a4c21f1195 0x1cd45294f65904e 0x3eb652085791f3f) (w 0x2fc64c090f717e1 0x34ec0658e511ce1 0x10bc3eb86810292 0x14047ca8a8110c2)) (q (w 0x21da738c1e10612 0x9ec340802b0aba 0x297414a90e71a76 0xc242bc90b30b16) (w 0x275482a89f704ba 0x3e564ee8981137e 0x218479c91590c6d 0x52443b87d7009e))) (q (q (w 0xd7c71780cb01e6 0x39c44658f95051e 0x974529858f145a 0x275482a90b3020e) (w 0x15e47788981137e 0x27745f8893d03c2 0x4222738c58b14ba 0x1a4427f8a812162)) (q (w 0x232c16b83031516 0x39c401e804704f6 0x41c49e8ef103c2 0x27748598bf104ba) (w 0x29742c78a2d1302 0x2fc62bc8a530b16 0x2c6a738cacb0f21 0x13c44e4b1b869a))))))) (q (q (q (q (q (q (w 0x1d0c2bc8c3e913b 0x3eb453a8bf1151e 0x9241228a690e86 0x3d9447a89bf1482) (w 0x43dc1a14bf1951e 0x2fc65f889a2987f 0x29a79cc4251ebd 0x5327b2c0b109ba)) (q (w 0xc8608b8321112a 0x3bb2176c2ed19c5 0x7f40d54f399e72 0x3eb63108f549f2b) (w 0x1d42601c3811805 0x29d27d7c7b11136 0xd2c1904fd19f3e 0x3f9e5f68a528643))) (q (q (w 0x1d0a804cb9d1459 0x403e52e900b8b16 0x1ce44ee90f72165 0x2604529873514ea) (w 0x290454789a317da 0x29d475b9008a023 0x77c18b81110526 0x29743a7826b11ea)) (q (w 0x1a1433250098ef2 0x389c065894b14d2 0x15e429985510832 0x52c698845ea027) (w 0x218442c87d71752 0x28b434684ff0c6e 0x106471380cb2026 0x34c62bc85330aa2)))) (q (q (q (w 0x94c27282890dd1 0x29d42288cd30d02 0x3c1c53685ff1a62 0x15e4299912b10ee) (w 0x9ac52e900914a6 0xc5c11d87790eee 0x77c1a985f10e9e 0x1cfa698c73f11ea)) (q (w 0x1d3c698900995b6 0x34c649e8f37151e 0x3e2453486910481 0x215c2178a9d182e) (w 0x3adc53a86371502 0x23d40f081110c16 0x2a067f3824189fe 0x29745458b9d145a))) (q (q (w 0x8ec39f87870f0a 0x1d145164c17927a 0x1e446068a530482 0x18ac49e823b0dda) (w 0x300a120ca91182e 0xd4c6014a0b9416 0x94c6a789de9d6f 0x1e6c75b83b9052e)) (q (w 0x2d0421b80cf01ba 0x294c7788a2d0222 0x2a2c5058bed173a 0x285c54189810482) (w 0x77c1a983170476 0x27dc1c0893d11ea 0x34c48078a91182e 0x90679b89a3151e))))) (q (q (q (q (w 0x201c3ea90411fcd 0x8ec1a9837f0652 0x2a2a1dcc93d01b2 0x27dc56787851502) (w 0xee45ce8a2d0e7e 0x24f4120891b201e 0x268c79b88f52022 0x8ec5208a8f17e2)) (q (w 0x407c18782948483 0x10de71c8b6e8773 0x277e33d84e50ad5 0x416a505c12f1b65) (w 0x11145b74a8188a2 0x2fc62f090d29683 0x3c3c5b78a8120b9 0x9044d18f0f1416))) (q (q (w 0x2dc05f81a09503 0x3641c68328982f 0x6162d681849a63 0x294a6a7c5371c85) (w 0x9061208a810e56 0x2a061c381ef07e1 0x3d5208ac4f10229 0xc0413a4db38c2e)) (q (w 0x3ade22290149c87 0x154a79bc5dd0aa5 0x28227aac53701e6 0x104a504c6551cc6) (w 0x18746764e638176 0x403e3978a729fcf 0x17ea808c6bb21a9 0x2eea809c48d092e)))) (q (q (q (w 0x1cbc4df50278c12 0x123426d8ef4a083 0x2e4a26dc67b059e 0x413e1c38ef5878e) (w 0x33d40be50538b9e 0x416e4de89ab0a7e 0x416c39d8ac50e85 0x5f4764907a958b)) (q (w 0x1bd20bec9bd0ab6 0x248445985870246 0x79c0fd88ff11ae 0x43f237ac1f303f2) (w 0x157c32e4ec98a3e 0x2ce432d455f8a02 0x2b5282dc56710ba 0x4d41da89210c22))) (q (q (w 0x1c843658f6d1f4e 0x97482d8ae50d02 0x1bd44df8c25137e 0x26d44de8bd9134e) (w 0x13fc0be89af2082 0x5f63a18ac51372 0x3924099812d155d 0x26f4431817c825b)) (q (w 0x1bd68a58e1082fb 0x26ba0bec17d1305 0x41044da82931982 0x5f44d88ca90ef2) (w 0x30a4168417d937a 0x2abe67389aa937b 0x3472562c1df1749 0x17146564ba5826a)))))) (q (q (q (q (q (w 0x215c5f48ed69853 0x2ee431889b30d4a 0x13fc0be85c51aae 0x114468b4be9a102) (w 0x1a9c34286609983 0x2c7658e84029a3b 0x26ea5f4cbe91359 0x3eec4dd4d578e86)) (q (w 0x26ac2c18c3ca083 0x2b4c0e7505d9376 0x4fc786849709c6 0x4d439183450ae6) (w 0x18444908d8707a6 0x26fc2bc8be90bfe 0x269482089b91aae 0x2b4422d89bb1842))) (q (q (w 0x4fe6ab89bf20ba 0xbb667e82ed19ed 0x26ec09f8cd51361 0x1c942da8092827f) (w 0x4fc56845b586da 0x18c627a8630827f 0x1c92064c3130191 0x2dc05d856d0b62)) (q (w 0x2b4e3598ed69377 0x1e6a610c1350ae5 0x3b8a6abc0450082 0x14cc2b54ee38d22) (w 0xf1c3ba456b8af2 0x48c5614f0d8c22 0x18440f086369587 0x1c8c19d8572a083)))) (q (q (q (w 0x3dc62468f708677 0x117c23380230879 0x30e60ff8c38a0bb 0xd0a82fc6551bad) (w 0x4572835c311025e 0x155a836c0570886 0x41ee212853701e2 0x259c3538bc110fd)) (q (w 0x39944cb49678d12 0x3c022b5c56b1e0e 0x1d0c08149978c22 0x399600480fc9783) (w 0x40a780cfdf0b6d 0x3c4a081cbc10af2 0x388c2344bc183ee 0x3c1e671840088d3))) (q (q (w 0x26fa789cce30349 0x133c58941038206 0x3f7e2b58e26899f 0x192a231ce3308c5) (w 0x13bc72f4e338432 0x42267c785529cbf 0x3622847c2d30dd1 0x25dc6f04d898782)) (q (w 0x1c2632a8708a133 0x31aa850c4bf0851 0xaac56350b195ba 0x4dc6504ac786be) (w 0x416471780b7109a 0x256c4ea8ac7058e 0x146628c8c8c909b 0x323647280d91215))))) (q (q (q (q (w 0x7cc76350bf935e 0x123426b83f69d8f 0x39441758e171efe 0x2e745f68ecf0e42) (w 0x394609a8f6c87ef 0x2dce084810d16e5 0x1e6e084810d0f35 0x391610c85e51c89)) (q (w 0xd1a7bfc4492039 0x2c561308b1505a6 0x2a5a867c35f1669 0x433e05e90cf0186) (w 0xda459a80b7152d 0x1954867872506ca 0xadc5da43698612 0x98414a824b0cde))) (q (q (w 0x433e1b4800f0caa 0x433c18480b70685 0x19bc15b8332a1a3 0x34ec14a424b8496) (w 0x433c33e90d10496 0xc2432a800f06d2 0x8e45df89748497 0x104a15bc97d0466)) (q (w 0x19f433d823504c6 0x43d211ac24b0caa 0x3fd441b43698612 0x25e2125c24b06d2) (w 0x19bc380873f0e4e 0x8cc11c89751302 0x8d632a82350496 0x2212125caa51895)))) (q (q (q (w 0x114480e43698f5a 0x8e611c8974910b 0x27924bac4e5211d 0x125c3744bbfa1fe) (w 0x208c50e40938126 0x40760928d2e9897 0xda2867c1371a5d 0x78c49750d181de)) (q (w 0x21cc25550d3917e 0x21ce876866c8957 0x436651e8153149d 0x3992873c2931321) (w 0x14d42aa85510bba 0xafc2528b128aab 0x37141f883eb0eb2 0x3647d5429b8536))) (q (q (w 0x1cf6361873c894b 0x39563588e551dad 0x3eae197830d0f59 0x17f47b684570add) (w 0x8242cc9108a1ef 0x17542f089a8a1f3 0x7360b881cca1fb 0x8e2258c2a70961)) (q (w 0x4a47e247658eca 0x2e9630e8ba49f8b 0x2d52119c2331cc5 0xc5c0a14b5587a2) (w 0x43fe106913a9cc7 0x3e62293c5eb0a4d 0xf3c1b74f998b12 0xf3e29c8ed286df)))))))) (q (q (q (q (q (q (q (w 0x444275bc57d1d6d 0x1dfc8804ed38be6 0x1abe34c86aea203 0x6ea4efc44b13bd) (w 0x1a6c43d4437886e 0x21ee817908a8d37 0x1a821c7c789071d 0x12f437846a1893a)) (q (w 0x2962c880a48de3 0x157a142c2851471 0x75c037455f83ee 0x75e14282dc80df) (w 0x456a142cdc31331 0xd4c55f42dd8692 0x28e60708b569333 0xa6a1bac1f306e9))) (q (q (w 0x3c4583429b9b86 0x104c060833e957f 0x438412e90eb1efe 0x30611c86551f12) (w 0x3e9a5abc31106d1 0x108c5694dc3a0aa 0x14f6188853c95a7 0x40be35a82f71555)) (q (w 0x3e72845ce172139 0x3e7632a903d0492 0x104c20a82cb111d 0x43862d187548597) (w 0x53c0a6811320d1 0x400627b90008227 0x1046bc80cd1ad1 0x20cc2458113008a)))) (q (q (q (w 0x170c2dd85c503f2 0x1e948348ff6819b 0x3fde08980450082 0x33fa886c34b0645) (w 0x2af267fc009025e 0x1dc28c4abd871a 0x444603a81a68a33 0x3cb2554c77d1551)) (q (w 0xbc7f34f2d81e2 0x2d7c2c0820902be 0x1cbc4ee4b5f8246 0x446639689d09fcf) (w 0x1b9a891cd570fe5 0x11340e784eb05a6 0x5bc7e544eb8266 0x144430d864a8dcf))) (q (q (w 0x449651c87ce9f97 0x1c84187902d0529 0x3bbe5ef8eeea05b 0x316a894c6910005) (w 0x1894528512d8476 0x44ee2bf8742a263 0x87c81d5141a262 0x7d41708d88a077)) (q (w 0x11d425d8e409b13 0x5cc2ec85b69c83 0x14d42ea82cc8b6f 0x97486f897a859b) (w 0x437c82d8f768bb3 0x2b94582906f09c2 0x1c841878ab10e86 0xecc5e3497b84ba))))) (q (q (q (q (w 0x1b942fa8f12978f 0x19b22fac48d092e 0x2a42789c4232096 0x3ac60c504b8e4e) (w 0x1ca453951538612 0x5e46c083b0a2af 0x5e6186853b0f4e 0x294482586771519)) (q (w 0x19dc52843b18c4a 0x8ec1c847a78c4a 0x1a9c197833106e2 0x412e11a8a468723) (w 0x36d27d9c25d1f65 0x40c4d64db583f2 0x339c85d41038b8a 0x26cc3488aaea177))) (q (q (w 0x42ee4a290b32176 0x42ec4da868d155d 0x402c4d689830286 0x15124c1c55b1816) (w 0x333c4dc49b59ae6 0x40dc61949839306 0x269c0be88ff0d1e 0x26ba347c73b027e)) (q (w 0x429247fc9832276 0x355c3d08285076e 0x35a40a680d10082 0x215c40b87d7154e) (w 0x3461a68c0910c2 0x23fc4d8810302f9 0xa168308e6c8207 0x16e223805b02b1)))) (q (q (q (w 0x5662a18adf1c51 0x26fc3a185871879 0x150c3fc84aa876f 0x1b2c3ba83c51846) (w 0xe1456e8ab71d9e 0x2eec42b885506ee 0x26dc5f48e291f0a 0x269c47f89b103f2)) (q (w 0x5f44d6873b027e 0xe1642b900086ef 0x150c3a88ed91365 0x40c56e8aa71846) (w 0x5f43a18579135a 0x2c448280668957 0x30e40ff82fd00ea 0x13b428088b3110a))) (q (q (w 0x215c6958db51372 0x1a3c4d281350956 0x4fc4d389450e66 0x17fc0be89ad0e76) (w 0x40c1bb86111242 0x235c3a18ad10af2 0x19e47f89b11356 0x26fa081cff70915)) (q (w 0xef47f1406780ce 0x3446bc87f305b6 0x218440b82650032 0x302442b8aa71b8a) (w 0x12ac42b40d183f2 0x23fc4d881f91c52 0x26b439d813f134e 0x4fe0be87430af2)))))) (q (q (q (q (q (w 0x309409a8eaf1841 0x4fc2ff86111242 0x1c7c39088ff1362 0x26ac0338ad1137e) (w 0xe12033c3b711ae 0x19c840413f92d6 0x13bc2198be680cf 0x19e03389be82fb)) (q (w 0x1d0c033858315a1 0xbf603a8af880cf 0x328a033c06702f5 0x13045d7417b8b96) (w 0x43483443778cda 0x20cc6ab814f029a 0x400472f8d930916 0xa6c31c43858c0a))) (q (q (w 0x3ec214dc5cb070e 0x396406643b78a6e 0xe160f083848867 0x3fc2026c04d1ba5) (w 0x12746f544ab89c6 0xc34075832e893b 0x3d04394904a8a87 0x3124033468f949e)) (q (w 0x235e2908f809167 0x23fe1bf8aef0645 0xe7c033490581ca 0xf3c30f800c873f) (w 0x24862ba8d9a8c3f 0x1324a2c5c7147d 0x2d92026c4450afa 0x163c215496b8efa)))) (q (q (q (w 0x29124c1c5530aae 0x8ec15d49a597a2 0x147c35b84c4934f 0xbe41ea81cc898b) (w 0x6c03941cd9aea 0xcfa00dc2a50316 0xda2039c25d21d6 0x49c71c418b9c72)) (q (w 0x211e2e28846854b 0xda24d5c7871abd 0x3847df49ad81e2 0x26c61a58b7a935f) (w 0x129655e88950949 0x291a44ac6111b29 0x160c64249b38e5e 0x26de7dd8a270e86))) (q (q (w 0x29ba402c8051a61 0x18642db49b98e5e 0x18663938a8a8b6f 0x11d24dfc5e1160d) (w 0x186454344438886 0x18447c14619936e 0x2b4654b8066955f 0x2b7e09b812f06d1)) (q (w 0x2a5c1a28bc70771 0x2c7424c4aefa0aa 0x19c4148c928933 0x29863958a609053) (w 0x405217dc2fb2021 0x1cac48544418882 0xb4015834495f3 0x1a8c12e8e42960f))))) (q (q (q (q (w 0x2aac3648289056a 0x1e2401883010e2a 0x100c1d986a28d93 0x39f4002902f20aa) (w 0x1d9434386c8800b 0x330c38a8687000a 0x1e2401883010eca 0x25dc2098474800b)) (q (w 0x11d21d9c137025e 0x3400886c98822 0x1a1c1d98db31bd6 0x148400289410afa) (w 0x337c6d98dea800b 0x6ea4bbc57d025e 0x2502002c619000a 0xb41a347658eca))) (q (q (w 0x383466f87230822 0x2dbc2228af51d6e 0x14843c482fb20aa 0x123a4a0c7650afa) (w 0x1d944a08137025e 0x25062c489be8ecb 0x3a024dfc72b148d 0xc444df82fb1b86)) (q (w 0x3ecc74042fb8f12 0xbec247802b137e 0x1c5217dc17f0e52 0xc045a78b550d46) (w 0x5fc740848d0f12 0x1864002876505f6 0x396c2ab4005880e 0xc447b9417f8e36)))) (q (q (q (w 0x101e1ab8b7c85f7 0x24222abc3b111e5 0x6ea38ac5c50b96 0x37ac2b9471b9416) (w 0x26fe3488c4a8ecb 0x1e42505c83d1395 0x1e143744aab8b16 0x19bc21386c6963b)) (q (w 0x201a5a7c6551e66 0xdac1928b631a0a 0x1d6c3b090290e4a 0x2d3a1b5c0670d7a) (w 0x2e44404424d849a 0x15e45054809964a 0x444a5a7c743164b 0xa247ec4b658caa))) (q (q (w 0x2d9424686bd0dd2 0x39547444b658caa 0x2d625c8c709215a 0x2f1e2dc876118ea) (w 0x1c941b5831315d5 0x1d6c11d888f0a76 0x7e44a48ed71e66 0x2f644e08be10306)) (q (w 0x275c27f89c911b2 0x1ddc5b28dd70e12 0x1d0c76785870e7e 0x271c5a78ac90caa) (w 0x2bae35e842886d7 0x7fc71a86111245 0x10248af803d015a 0x1b9416482d504f6))))))) (q (q (q (q (q (q (w 0x24045758dff04b2 0xdac20c90a115fe 0x13fc3848dd7178e 0x1ddc4eb89dd16ca) (w 0x25240c18be10e7e 0x272432a8ecf0c56 0x23645ec89c103f2 0x271c5a78ac90b0e)) (q (w 0x3d0c4c2436b8e86 0xdac5a78ac90caa 0x163c2c18ac886d7 0x162c2bf8ac88e13) (w 0x1d0c384836b139a 0x2bae01b81ce86d7 0x1d0c4e6857f1415 0x236433b8c70969f))) (q (q (w 0x19bc1248067186a 0x27743c287011382 0x2d3c767836b13b6 0x282a5b2c73f0caa) (w 0x2e5c7ce4bc78cee 0x282a5cbc655207a 0x161c0c14bd18b06 0x41bc01e8f770f3a)) (q (w 0xb3c1478259085e 0x271c27f85c5163a 0x10a4246841913ae 0x2d3c7678b9717a2) (w 0x2d943a1873f13b6 0xa3e32a836b1392 0x27045e38c3511b1 0x2e5c0338b4f13b6)))) (q (q (q (w 0x1d0c1b589c90e7e 0x18e42b38bdc8f3b 0xb5457489231396 0x22642ff86110c12) (w 0x2ee458e82cf211e 0x2ebc352848d0ea2 0x1e7414789dd1dae 0x275c5e889c709fe)) (q (w 0x27242e2873f16ca 0x3b3c1b589db0e86 0x1d0c5928655169e 0xdae52b83f0851f) (w 0x2a8a147c28f1309 0x160c73f475186e6 0x295e81685d88f3b 0x1cfc38289a10e86))) (q (q (w 0x19546f78ecf056e 0x1c1486e8a56856f 0x295e32a8def0e7e 0x2c96131911f1db9) (w 0xc446018de3076a 0x2d3e11d823500ce 0x24ac763854d0351 0x2dc09580bf1de2)) (q (w 0xed460140bf825e 0x43d420880bf0682 0x8ec1208b0d169e 0x19b43379091060a) (w 0x19547678a570e02 0x19c1a981f9186a 0x92a05fc73f046a 0x30d405f895b0af2))))) (q (q (q (q (w 0x235205fc23500ce 0x2c2447141a98b26 0x246a0d4c1a90497 0x3164398893d1f2a) (w 0x38ec21488570976 0x19b484883050832 0x3b3c401873f0e02 0x32c5ca853f0caa)) (q (w 0x1a41c085c516f6 0xc165cf823500ce 0x3b3c52b80bf11a9 0xc1464e82b70caa) (w 0x3b3c52b80bf0352 0x2fe3a182b70caa 0x18ac0d4c7910e7d 0x23ca05fc0bf07c2))) (q (q (w 0x3c5483842b78f4e 0x19540498bf8860b 0x8d4126828b0512 0x12ee3638fd8849b) (w 0x23bc5448c351475 0xda43ce896e8a9b 0x30432a8f7f017e 0x3e2482d83048183)) (q (w 0x164e32a825d0e86 0x444a363cea520b5 0x167436382cf091a 0x1954767862b0e86) (w 0x30411a8593017e 0x164c4b740c1851e 0x3043a188030b0e 0x2642060c28f017e)))) (q (q (q (w 0x2fe41b447018b26 0x1ba41448fd90eb6 0x3034442853313be 0x8d45ce85930af2) (w 0xa4c380479d8caa 0x2e743ce8235017e 0x195476780c1104e 0x2fc431828f017e)) (q (w 0x14ec62340bf851e 0x19544428de30622 0x1c0652b87428183 0x2fc32a8ecf130e) (w 0x261a3cec28f1f76 0x43044f285830b26 0x2fc147879d0e86 0x3b741268494817f))) (q (q (w 0x1dec11c8b1d1672 0x2c9422a424d8e7e 0x98437282d319a6 0x1d0c2bc8b9d049a) (w 0x17147d78492849b 0x3ccc898823b131e 0x334c35284bd20b6 0xa241308fd90976)) (q (w 0x1a439f877b0e86 0x3b3c126823500ce 0x365465042618caa 0x2bc0f287151052) (w 0xfec1fc8ef10bea 0x31c05e83411b0a 0x125418887250186 0x8d42ce913108e6)))))) (q (q (q (q (q (w 0x1cfc3bd87430c56 0x195476784e9027a 0x30c67a90a68187 0x12ec5d7828b0126) (w 0x2ce472b848d1dba 0x8d41268261163a 0x1e7411c86551d9e 0x2fc147873f0ef6)) (q (w 0x8e44bd80728187 0x1a943088bb8818f 0x19bc46785c509fe 0x3edc47788f511c2) (w 0x19dc67a80c11b0e 0x2ebc15b87430ab6 0x123425d828b0126 0x34ec11a80c7163a))) (q (q (w 0x1cfc3bd86551d9e 0x200c5db88f48127 0x123404990a70183 0x31c1268d3b163a) (w 0x1cfc3bd86551d9e 0x3b5c7728f328127 0x123442e86e884c3 0x167413090a7138a)) (q (w 0x8e431582350182 0x3b3c063824d0e86 0x30639f877b0caa 0x19fc16784e50675) (w 0x30c04980c10d8e 0x1e7405f8743018e 0x24e14786551d9e 0x1d0c39f857f0f21)))) (q (q (q (w 0x1d0c2bf8992817f 0xa4c3c840c18126 0x1cc450440c39486 0x9368a08a5a818f) (w 0x1954167848d214d 0x12ea15bc5950b16 0x2ce41448fd9097a 0x8d432a8261056e)) (q (w 0x24c3a180c71326 0x31e0608991051e 0x2c24130c1531485 0x31c8738599104e) (w 0x24c11a80c10e86 0x333c4c940c1851e 0x2d5a049c0930182 0x1c042c980731efe))) (q (q (w 0x19541478093063a 0x437c2708f7a80e7 0x24e12e8ae50cfa 0x33447a9812b082d) (w 0x3063908fa70552 0x304183842d2071 0x123412e823917fe 0x3063908d3b0dd2)) (q (w 0x8e46e18e7104a5 0x23d44148148818f 0x21543eb8ab70eea 0x79438a863310c2) (w 0x305c8988fc11de2 0xac41228bd907f6 0x2dc0638cd10566 0xf402e84170256))))) (q (w 0x30413a827b184e 0x2e7412e86cb1a76 0x41c39f8ce71006 0x3e9c1da8cf520e2) (w 0x3063a180930e42 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9482387620504831451221),(2,8301904128510815764552),(3,1805979735667294212),(6,119860593524871),(8,119860593524883),(9,85771705958428),(12,106691098164737344025075717),(13,1207024627612819469),(18,86441664369572614550798343),(24,139103321989303),(38,8781690634309627207881),(45,4381532849361518494536726897410193),(51,1474612),(52,1376313),(55,386578382959305066761281567924922548912145),(57,136904701681718),(64,8191075032088661450767),(67,8486484173537817460935),(73,72544072590572630582943913),(82,4645226461059222945129278226055321),(95,1135044011402911936),(96,616566683931880378755150438569),(97,5213173549181067469452137332932704),(98,9445746393866841956512),(99,2865972467469512496943795572534881374545682580),(100,7748474768760792842387),(102,3122248623636637641182137018831449457473019929),(104,1393950400152250776219816961068337711733465113),(105,4685909879624235917343),(107,67297846542059583611342566561849425926),(113,1121528810581229622),(129,3122248622473400868261741403772090590672715801),(130,10201538584),(137,8296198800007641905608786759065608),(138,20605326109423714648438051064108302364),(143,8301967165713808564359),(150,8523395679932774629535),(159,37782658542155949306093600),(160,1040437078246555702),(161,761165517469425716),(162,1927573629621936148),(169,16979255381),(172,37782510954696409575096352),(188,623986766647000908125562896531),(189,12987070831176628543513),(190,257522661590296898781246423072),(191,75868839964450594655633556),(192,77380144848943670346965168),(193,6715425574331791884309),(194,995397782834733202),(196,8892366584155731239077),(197,72544072545535535401320594),(198,51181038190616429812474762027075846164),(201,9445872500154771898583),(202,16644243480),(209,544759509646406076895413289100),(212,1135044011402985664),(221,1753209),(222,34155733486830477845659665),(225,596756922297743321426036015254),(227,1157562001754292279),(230,4503172830366779974592985813885070),(235,152464114477142015958780081212701322723377),(238,711654505246302225),(242,711654512695975969),(258,6235715653377287422097),(261,12544240884268099248148),(264,99139259521503217662427209),(277,7121267470700840763542),(279,1139543211977056432),(280,77379554463065167384281233),(281,896314743211597958),(282,127008962437301),(283,16644751446),(284,1966243),(286,93091014645394101443600404),(288,11073994836),(289,1315106069726666756),(293,136903425425432),(294,138555176222816),(295,99136086627470547662479430),(296,8412562074958963245224),(297,125356406571173),(304,1139533865389129813),(306,37783101241484723672686624),(307,1035923583082487942),(308,1035927981732978822),(309,1157562001888608368),(320,21763099804354644795244548),(322,2535551293664313977727450777919519),(323,1806001728584532012),(326,100065357119591),(328,1013428127752904905),(329,1139537711398584407),(330,102266259734690),(332,792374714829082662683344633876),(333,4237620758465098451033005608500179732246298653),(336,1315106070867517444),(338,8523368657784918974599),(357,65289927088808932613865526),(358,1031448024424554697),(359,1080990919330218182),(360,102762421323924269040902169),(366,3568273057008844520987282489614878585668354080),(374,77378373722796522057474193),(376,76473081297118850762317849),(381,66196437080656958865965203),(382,72845455256526777952116878),(386,75264155684703896891482281),(394,999917329071923353),(399,1032479775680835256241130905653),(400,215419702752330945951726510088),(412,1040433780048076967),(423,819738703185846329),(424,99136086640974748669124625),(429,1753254225954763819422961832527388271059811970501207703556),(432,1265562078530797588),(433,16644882552),(436,16107323526),(437,2292184664665230442980263334379552),(438,124258908332187),(439,9334921798841399500947),(442,3925366735148544090211014647609288722303344669),(443,9298240002969432727748),(444,14905446626656480772125),(449,8194885799887981708993058002346016),(450,58491711151697928791387780509860093977),(452,125358352957637),(455,72846082535908821832040607),(456,448188096881079768412525994076),(457,567044548113810799563835556045),(459,250089580302831025926841802772),(463,139101174472756),(472,16912687228),(473,65289927296000906235232407),(475,8449599694788474601619),(476,7121267466852751392918),(479,11806208974138932191257),(481,17614096554156082120668585983861948447),(487,1013430327178879111),(490,869299742987010207),(493,153824413075913878830497384359270262423572),(495,105015575683230),(506,626464157218677831915835392145),(507,23021427558810688954749620821546803987767299907681),(515,4612231007312170688537),(516,60452784995845011189923974),(518,262473514794756239832910438404),(519,12101573076292473528387),(520,108312768168070),(521,109412279795846),(522,116009349562502),(523,15234908294),(527,626470506403660189539518193826),(532,116561924391109),(533,125358017413317),(536,761166618121920597),(537,17678329330529067413020104088523130923054683670360979182714905),(538,7181353014),(539,972892978300379257),(540,34155954870289456265691158),(541,279807698323500492044639010848),(542,12027736550504854511622),(544,72846304040972138896236740),(545,7969930302377963323527),(551,69823804943402543954854023),(553,1035945575865450695),(554,963883583378350214),(555,1035941177416278150),(556,1035945575865442438),(561,6653180060362701513108527769640968),(564,65803925514002631188444720421774032925),(565,544758000333999643855835906182),(566,9335119967121145446562),(577,84627943571747291191779350),(579,117661972291668),(580,68010194893606652984156305),(581,15053020595190753755202),(583,112710814679174),(586,113810326306950),(588,5192893615154119108663922715328674),(589,120407396073606),(590,8043748803320638677191),(594,37780998137000142026448904),(597,126457260597391),(600,1207024624592855044),(604,4868332964281059952614886513688712),(609,131957302001805),(610,76473450412173454421926028),(612,13577312604388730724423),(615,2150158271677700482952799449350159),(616,12101532538946816909380),(617,59847953106111429574983815),(618,61147003104702867452716371966354128924),(621,594281042735798506675244703942),(629,39881505377466680951602715807198593159),(636,77380587498735597725696160),(643,2271892346101135253292025345753104),(652,61964864567030738534408327),(657,68010268698602296885616785),(659,9335137992517186986129),(661,2031671),(663,1080987069898621072),(664,8412688192242479177875),(670,8080498149338322731155),(673,103366240968851),(678,623994323171112632275012427829),(682,66196658576715274691739783),(683,16912449560),(686,2776757234183747877005069140354759433713623092),(687,240188175608732309326825422865),(688,977399330800853158),(693,9187478466036428456085),(727,67707815860246259181011094),(729,1004404982089474194),(730,1135031365005623451),(731,9224385467181551575197),(736,1711436583985127484),(742,119688268305299409180672066),(748,596756922740541740389334646953),(751,1139540462795194525),(764,1135030266232471708),(766,968374537145360519),(770,12986944727088862855199),(778,2555846082063747991168796903096350),(780,131954348261448),(783,8302007728900404772999),(786,16912449623),(788,16644489270),(792,12986944728738600443921),(794,14056855885013754445856),(797,13134568226422340100169),(798,136353804181590),(800,9335178524913900683425),(801,2031798),(804,1139547610023649473),(811,15436906723),(813,1071983717189468310),(814,84627500890423567606513681),(815,25692072022796618007052313),(818,31435797858558812415623188),(821,1589839395522650204),(827,16711868569),(835,8302003220902126739618),(837,1153060608063275196),(839,1117018616032043094),(841,8412616104406569263134),(845,33854018585804027250196524),(846,9298240007366002417800),(847,72846082535909922618753184),(848,68010121102126211715899504),(849,131407076245678),(852,1945608371512672288),(854,126458200227924),(855,37480722248663321169739820),(864,99136086640987943144570948),(866,1080994217999302828),(868,65289669010057026233057414),(871,279808000370424893023302664236),(872,9335083938325132976273),(878,13503521126143398363185),(881,77380144848943670346776751),(883,557140118928181498678174949518),(884,131957436039342),(885,1013428127551529110),(887,126457260007496),(888,8892366584155462828206),(890,4624924244112600568747583270486167),(892,139100368904339),(900,9335174016914750357558),(902,1085494518957334694),(906,954848891298914397),(909,100615448412281),(926,9445872497405053116589),(930,140754200207561),(934,131407076188334),(936,93090424349585392206782489),(942,1040432130579177619),(943,126456722808896),(946,549711271832923659125763883158),(948,633901773380059439514267467926),(953,6510967953698156456450646360850464),(960,1139534415212847257),(970,1751936540138848260),(971,136354877866039),(972,1769950938648330244),(973,14647012049144898576388),(975,33853833920188962826453008),(976,1823994134176776196),(977,3318039),(978,1842008532686258180),(980,1878034033720860692),(981,240188175866946180767973277704),(982,9798991985),(983,1031424932129906845),(984,3547445),(985,232759024105024499357919133716),(986,139104932864215),(988,3318025),(991,3318029),(992,3481873),(993,3547409),(994,1139534415213011092),(995,212945636025492529259076435972),(996,1153060608666992819),(997,3350807),(1000,3449113),(1002,3514649),(1003,3547417),(1004,2576145827361938038853907807453232),(1006,3350811),(1007,227799103182078234648912281620),(1008,3514653),(1009,3547421),(1010,3383583),(1011,3547423),(1012,187475122028636),(1013,3252517),(1015,1769972931565568044),(1016,14352044320389790793794),(1017,1783483730447679532),(1018,285857938153959657355948328153388717142769378552823852),(1019,1819512527466643500),(1020,1842030525603495980),(1021,702640713217089569),(1024,111225344864159682557190192),(1025,16711753881),(1026,37782510783538179969622041),(1028,37782916652445147370790960),(1029,12101681162682389569604),(1035,3547457),(1036,3252551),(1037,614065412020169065424677675039),(1039,2515281263158786803703400460992540),(1040,3318087),(1041,13422485576),(1043,16711852185),(1045,3514697),(1047,3318109),(1048,14942340130748496445506),(1049,14610298737421724516418),(1050,126458065313876),(1051,11275485318),(1052,38388006895679902000087060),(1053,1040453574143418569),(1054,12214526006),(1055,851279847053607069),(1057,3514709),(1059,37782510914157413711216669),(1060,15089945617330784911409),(1062,69823288326490337179934804),(1064,16644489343),(1065,7121294493398921978018),(1071,138548264091772),(1073,16980582641),(1074,14093884491595690663998),(1075,3481957),(1077,16644882519),(1079,4612100396326712680473),(1080,2271899778577775274351287710793772),(1081,8707894651365021622478),(1082,626473529124141192270933729400),(1083,9798991998),(1085,100617461874836),(1086,77380587377136758183805088),(1089,3481969),(1090,1040455773166428295),(1093,117657543163990),(1094,32644834507272615811907604),(1095,100065357119542),(1096,126453636186214),(1097,27808430049848174638710804),(1098,38386973855492673059938324),(1102,1040428282288414855),(1103,83572682702872),(1109,15385147562959034818633),(1110,77379554359460933263442077),(1111,80274013601808),(1113,869298643609600052),(1115,9445872508950931841197),(1117,999917878961954963),(1120,14362788008),(1124,1062975420436652196),(1128,636366469308212113727013699720),(1129,1335320),(1131,42540184495352216104079567238062416041),(1134,548888),(1135,123155101302880),(1148,13134550210373489336356),(1149,9150598491985956544632),(1151,160950945523577515915241299988),(1154,210469454010731880316336865309),(1161,12986944728737795022865),(1166,86871217586206),(1168,9445746396066402181280),(1170,9335169515514951745656),(1171,10939973686),(1176,7785350250756844994706),(1178,569517707998579934007720591494),(1181,1134993975838253151),(1183,1013428127148531847),(1184,1013427027905683604),(1185,186922681524277),(1186,9298113844446847803421),(1187,815235655193903188),(1189,1031445275377049801),(1191,1031441426146336915),(1192,9150598490336890331256),(1193,1134992872366907445),(1194,8892362091552025682056),(1195,8449581680390435315848),(1196,981900731069595794),(1198,8302025743298712903840),(1200,8523364128893101547655),(1202,8892362086054467592393),(1203,309519165776233364882236907537),(1205,76473450434700799750308045),(1206,53174799359225511359639995601284964372),(1208,8486475169636828758163),(1209,11806208971939372064785),(1210,131957436178623),(1211,68010010372119423368839315),(1215,4612122903329531953181),(1217,75264044977217307785396372),(1221,1026920232789541012),(1227,12987079838376688607257),(1228,1387144422915022873),(1229,8191327264456335212694),(1234,15302574180),(1235,8707709976289488240677),(1236,1117012568181407864),(1237,136904298799297),(1238,1080981019094589574),(1239,37782510914146418796437529),(1240,37782326334112942036033556),(1241,126458199531606),(1242,122416283436329225825755142),(1243,136902150586440),(1244,131956831412336),(1245,68312389455026564260602003),(1246,115153910974974218081640473),(1247,963880279004225637),(1249,1491011),(1258,1040435979809628329),(1271,3481929),(1277,126458870571104),(1278,8855301951524279926928),(1280,1031423831812767891),(1281,38387453493345594139607071),(1283,1026930674659663941),(1284,1121527164602982526),(1285,14362787894),(1287,77380144799411771899838671),(1289,136349240836216),(1290,1878069771674361916),(1292,100616589484183),(1296,1387199398966370324),(1298,4612122919271846354961),(1307,14362288214),(1308,1878047778421514265),(1317,981902380337037398),(1328,15436791929),(1331,9298185943824139460677),(1334,972895731106242695),(1340,968374535534575763),(1342,633901773380077451713015414940),(1343,136351656697976),(1344,96718677547953526690521105),(1346,1139534415213011140),(1353,5132068674705623946038599567777845),(1354,2892057),(1355,104465887043734),(1356,563009333223923732),(1357,37783101282034714451451940),(1358,3416421),(1359,34156213174255431426113604),(1360,67132504472680230207845412227055452185),(1361,11363577188362517651481),(1362,125908377215139),(1363,3416445),(1364,9335137998564702724284),(1365,77682782190781337263841472),(1366,4612172460519766851616),(1367,4685909890618882252829),(1368,130857387319462),(1369,7932820615056929751176),(1370,42540427859498684541034913448173207702),(1371,3383679),(1372,105015844151461),(1373,37783101313563760603562032),(1374,11363757330148387692569),(1375,66498890031623881197068435),(1376,981885336094474395),(1377,7969961819875954598024),(1378,96718751334929821528743961),(1379,105016045478050),(1380,1139528367697477686),(1381,9334867748498441519252),(1382,1445686270268571668),(1383,1157562001888608320),(1384,104465886789684),(1385,1085494519158907081),(1386,38387453493361538668937248),(1387,15348127970173423058976),(1388,1445708813008764960),(1389,1157494381789249600),(1390,3416405),(1391,131955825238167),(1392,34155881083312061513474077),(1393,15347983837391013412896),(1394,1040455772025577641),(1395,15436775508),(1396,3514721),(1397,67102725648525156399825031),(1398,1121522765481689112),(1399,633901469562017888138926719126),(1400,10367362937489166041120),(1401,1878031834496139284),(1402,8523368657784919367830),(1403,3449173),(1404,117658214146076),(1405,8117540287063797637321),(1406,8191327264457543114887),(1407,3579051200253008257049),(1408,314470018906806646048475709472),(1409,4685909879623765975069),(1410,869296994543542434),(1411,104465886683271),(1412,136903425990740),(1413,67101249760377172994998414),(1414,4686035998006323879967),(1415,1139548157295566941),(1416,9445872508951536042172),(1417,262470492037476332793191841836),(1418,8523427186985741443222),(1419,103366241001619),(1420,117110606307475),(1421,160950341023751693658535149576),(1423,968384434159239314),(1424,9445872513898734166197),(1425,990910129817165977),(1427,1153060608667254963),(1428,104465886789779),(1429,59848580340445931772117127),(1430,16643981399),(1431,77380587498732848208527522),(1432,9335025395928627650708),(1433,3121509),(1434,103366375415956),(1435,972890232944377992),(1436,131957435981998),(1437,3416373),(1438,9445872508950931939516),(1439,9445872508949925167261),(1440,118210990497913),(1441,2793781),(1442,3136252768095167610900),(1443,25692182716769110367436820),(1444,977365239832690760),(1445,2924885),(1446,3837377677627759034388),(1448,1071983718196240553),(1449,12986944727637813633041),(1450,869295345141883030),(1452,29319845709414273399390228),(1453,77378373754328316653076637),(1454,1153060607593250925),(1455,68010010381126071458455705),(1456,116010759012502),(1457,9335052421375286984858),(1459,864776896871931929),(1460,11363577188362450542617),(1461,8892402623948336406704),(1462,9224371956933029240979),(1463,1884281),(1464,8892235973167320187033),(1465,2150098845719631791801134525636612),(1466,9445872482559699689625),(1467,13422362679),(1468,1715904447135522836),(1470,4612122898381125427225),(1471,169882935853116),(1472,37782326334113491791937556),(1473,1711436584387518493),(1474,314474552304843223513531080736),(1475,117659019255903),(1476,7969952819276588228756),(1477,1445688469493293076),(1478,1040449173949046870),(1479,15348200035464847687728),(1480,5192923329041010089933933198516386),(1481,37782326356634788933599264),(1482,562996686424023069),(1484,1031448573777617060),(1485,105565331120192),(1486,16711852233),(1488,549702807101422341259813699608),(1489,711652310518341665),(1490,1013428127954034847),(1491,96718751479049957943935007),(1492,3449161),(1493,257520848090832965900827885576),(1494,1130507972356915350),(1495,9298240002969432588484),(1496,7895918115861831000198),(1497,1139514621721690274),(1498,103366375415972),(1501,4612122919274463854624),(1502,4612122918174146920480),(1503,136353804714048),(1504,84628386370167902683971601),(1505,124807321936022),(1506,100617461989524),(1507,136901412724790),(1508,34155733486841473699938324),(1509,9187487472685860585624),(1510,1139531116677685405),(1511,100065759715352),(1513,37783101264017566357487648),(1514,1139536614974398665),(1515,76473007717341131716468900),(1516,16980582593),(1517,154487558414356),(1519,1139514621251829917),(1521,2695449),(1522,9924825742699498405954),(1525,864791745917010068),(1526,16711868629),(1527,864791196093325337),(1528,77380144799408472895103136),(1529,9187455929888497270838),(1530,1121527164602982497),(1531,37782916796576829731733536),(1533,8892344059559316570269),(1534,8191075032088595030158),(1535,77680605177708426292412578),(1536,436900846605934617),(1538,19647332235249631598215188),(1539,1531274456545533977),(1540,12987016787981905764384),(1542,140754200223957),(1543,37782916652445147639250976),(1544,1376343),(1545,131953610186864),(1546,616563056637840618469367021703),(1547,6936696433976968110220),(1548,896316943107375250),(1549,15975132587005468377096),(1550,9445602257235269116061),(1551,12987016787982039588881),(1552,8191322758108935544991),(1553,1531279404817883209),(1555,1040442026653720711),(1556,4612194980717128228937),(1557,37783101282031965672382484),(1558,69219341839931097863651413),(1559,37782326446708430479990809),(1560,14228070484),(1562,4612122914324849532953),(1563,15385616006044254707804),(1564,549710363957796167558068674705),(1565,208919893876828),(1567,824256599485046910),(1568,45639163551971814829924372),(1569,58035080926042198874169369),(1570,106390084321065883868069917),(1571,1126026915805282482),(1573,14362935368),(1574,8412616117598292582454),(1575,117661971939383),(1576,14362787926),(1577,14362001463),(1578,227806659411186194648897077268),(1579,66498779238544706425299091),(1580,12986944727638753157151),(1581,11363577185613537116185),(1582,6862963503626974257287),(1583,229254349103124),(1584,68010268680581851062206621),(1585,54710461135130623822274621),(1586,4612100382582011887636),(1587,14362673279),(1588,10330793705214771929108),(1589,1531279404348022804),(1590,279803768724205352552310767636),(1591,14647097636781151133702),(1592,117659959025718),(1593,7379400274594278998037),(1595,117660630114368),(1596,2629913),(1597,11843061914494528831508),(1598,160950945523554989120541605908),(1599,62870636653085369849487502),(1600,3579091735397427052573),(1601,16107044951),(1603,1753256),(1604,6715317457704702353462),(1605,57728606233574892858769428),(1606,7895909108658213396501),(1607,1139535514053419196),(1608,14227791956),(1610,954848886466486293),(1611,959367336615452819),(1612,117658214195228),(1613,1711436585461653596),(1615,76169411045732989051043988),(1616,14363033684),(1618,1121523314164293758),(1619,68010194889103605864071327),(1620,16711950489),(1621,96718677547953526690521113),(1622,4612194980716792684617),(1623,37783101282028116576018457),(1624,1711436585461653564),(1625,37782916828106975731023932),(1626,8781690619463803961513),(1627,7822243731756700311687),(1628,9150544413602230616184),(1629,136903627440212),(1630,1531292598487195673),(1631,954848893111296149),(1632,8523368657785120546951),(1634,99136086640974748803276808),(1635,1080990919329956006),(1636,8302003217603390636168),(1637,139104932864213),(1638,136904298897601),(1639,16712081633),(1640,105565935476894),(1642,136904298913985),(1643,37783101282028116576272420),(1644,9298023809294114586780),(1645,1013430327178879174),(1646,972895730300788883),(1647,972895730301067411),(1648,1117010917370028152),(1649,869298643609600157),(1650,9150598493085333971064),(1651,16711950537),(1652,562996686692261913),(1653,314470321470415540720478142508),(1654,549710667369995835211026448518),(1655,17614238560735380225243086713983975468),(1656,114854631251345926030852133),(1657,74960337616136971368841336),(1658,16711868617),(1659,77378373745326065200660625),(1660,116010624778388),(1661,972869339471618183),(1662,77378373722804218773110941),(1663,569519521387309359252769267859),(1664,703177750965524787600768081940),(1665,1035942826683719814),(1667,77380144799408473029337248),(1668,77379554476576516559077533),(1669,136905372737689),(1670,18777576763039185704515063686598361120),(1671,14020088505352482988085),(1672,9445872497404247711892),(1673,9335137974922383736992),(1674,1040435979809603759),(1675,7969961830873688367239),(1676,5132068668962635871980456785469597),(1677,2576128492272046993798201755557932),(1678,13134644792563942072388),(1679,1076480171736342663),(1680,7969952822025031950489),(1681,124807187701924),(1682,626470505961037424157638836400),(1683,124806717800596),(1684,1117003217701371920),(1685,106389641527147772022104089),(1686,824256598411124871),(1687,1040432131183132807),(1689,84627205701971148200394772),(1690,5030552625516973389041000359534712),(1691,864796144500588702),(1692,1711436583582310429),(1694,100617462079638),(1695,76473819180408546650243222),(1696,84626873647068122326442006),(1697,96718751334932020552007711),(1698,8191178623676855869590),(1699,9445602261084432236694),(1700,15385147569556574478372),(1701,136904298922177),(1702,6494006103054195196039),(1703,972894630655205523),(1704,7464498730753579028238997021065296),(1705,954848893111279751),(1706,104465887043719),(1707,14647043593583743614985),(1708,1139516821281816738),(1709,74962182484208473156288614),(1710,1531292598487392285),(1712,2031703),(1713,9297978754048064987190),(1714,9298194926832661831741),(1715,9298059818841827450941),(1716,84628386334138555909193748),(1717,99136086640987943144554504),(1718,240188176051521727687804821529),(1719,1117003218305491064),(1720,227806659411186194648897060872),(1723,46527199029472871310506186181634629652),(1724,14647012062339038109700),(1725,7822234725107067043924),(1726,1130522268155822230),(1727,3023129),(1728,968373436358566035),(1729,15385039451826012979205),(1731,968380035039117471),(1732,96718751551107551914565649),(1733,74961333785352945877303326),(1734,1531277205727518788),(1735,8523265057398753345686),(1736,12987079838376621940768),(1737,84627943571735746252578835),(1738,3579091739247865233428),(1739,227806658968459833280643145748),(1740,125356205211813),(1742,65289669037080275546341511),(1743,314456417236916847111951343636),(1744,9150589481488032718968),(1745,626472621212277855036726567032),(1746,5132068672287477158941551637012628),(1747,136354877923448),(1748,9150553444994096554104),(1749,119860593524862),(1750,6383334645262242160775),(1751,12987016787981436035104),(1752,9150346253019401756792),(1753,1013430327178879126),(1754,106390084249001693230407705),(1755,208924121587772),(1756,990910129817329812),(1757,7969961827575153287318),(1758,1117010915759415416),(1759,2453374650066725551208452731874227051252883464),(1760,999917329072070806),(1761,69822587350213886613987490),(1763,123314344747336099095494722),(1764,1139516820879220884),(1765,864795044384989340),(1766,76473450452711899523522708),(1767,96718234826097957221376017),(1768,86441664311034065799340054),(1769,1071983720075550921),(1770,990910129817288852),(1771,1040455773166313607),(1772,99135754568056224505602065),(1773,1013431426489106595),(1774,1531274456545304595),(1775,990910129816895557),(1776,1040449725718405270),(1778,7932955736241568268447),(1779,5192923328738667914020240177209492),(1780,8892371093253319286929),(1781,8043748802220925706402),(1782,275400254543043811059959277212338185418049960224038978),(1784,9445602263833748308143),(1785,67102393539577285327372433),(1786,279796514173050885457527865361),(1787,74961592143371466979074168),(1788,7969961829224622252167),(1789,1589840494832894014),(1790,9335169515514481582200),(1791,76473265944715673285705885),(1792,9150553435095270621214),(1793,74961370777932934717628536),(1794,2109568691251464602314677927723016),(1795,8781690634858913194150),(1796,1139547609352544449),(1797,1117012568180719693),(1799,9150670547930928717944),(1800,8412688192243150422164),(1801,11363649243757330726917),(1802,126453636186233),(1803,1085494517078286505),(1804,75264524642103917297320087),(1805,100617461145637),(1806,38388006895682649101434911),(1807,1126026365982359730),(1808,122408425186410819356295234),(1809,119688342092277903713206338),(1810,136349240836223),(1811,1121517267924459668),(1812,12987070831177568526368),(1813,4612122919273993863188),(1814,9798991993),(1815,846776247426293908),(1816,9445602263833278390417),(1817,68010268698602297355378833),(1818,240188780329855988082560630792),(1819,9297978721614351212598),(1821,1878069770600489028),(1822,869294244891959444),(1823,7969961813278951940243),(1824,68916926151808524284928198),(1826,9445746392766927315089),(1827,8191327264457543311495),(1828,8523395679932774629526),(1829,66498484090639526938181777),(1830,62870636662092569238446220),(1831,1040432131183337631),(1832,8523364136590958207135),(1833,53198639737299335484866695),(1835,131957436063918),(1837,130307430351045),(1838,96716463916146683206115345),(1840,42540427899124553931712959405897261206),(1841,815244448266641493),(1842,810733705035423879),(1843,122608969900183),(1844,140754200223897),(1845,4612172460519766360093),(1847,515044718053547161499015979150),(1849,8302025743299115630788),(1850,139104932864216),(1851,12544222866020157857817),(1852,1884328),(1853,1035950524204638342),(1857,2031784),(1858,9335178533710866424028),(1859,139104932864153),(1860,9445872513900143747292),(1861,9187469457737461080260),(1862,9798991975),(1863,1535760462040702996),(1864,562996687027806228),(1865,15680241429891131244592),(1866,12987079847173117173777),(1867,16644751528),(1868,9445818459157528420528),(1869,65288746569249658001080455),(1870,14020088508101866037301),(1871,139104932790465),(1872,4612122919271846379549),(1873,4686035998005518393373),(1875,3579091735396017741844),(1876,139104932995288),(1877,1711436584052072501),(1878,77380144799411771899830473),(1880,871584748436961944105837625376),(1881,7969961822626344386713),(1882,7785431311701242953865),(1883,8892371098751414640836),(1884,569517707998579934010404946054),(1885,77380587539282836839481501),(1886,972864940955279495),(1887,14093884491596093440062),(1888,37782068102217756731244573),(1889,250093207781356229803358027796),(1890,14315015698960621871108),(1891,563003286044024861),(1892,9445872508949925068945),(1893,972865490711117959),(1894,1878056576125411401),(1895,1121527164602957921),(1896,9150287688079015387221),(1897,77380587431177754084917405),(1898,1535784654316535844),(1899,129757876101316),(1901,1121517267789873300),(1903,15436070967),(1904,972895731307823254),(1905,37783101282031965336838192),(1907,9445872506201683009693),(1908,7969862721992052097172),(1909,7896021699202881994838),(1910,8449581680390569533588),(1911,76473782525628771802038429),(1912,117658348167263),(1913,140754200223945),(1914,314474552304843223513530892319),(1915,972895731106570390),(1916,13023838211936606199833),(1917,11843246591219194896409),(1918,237502900961340),(1919,12581062299976127127581),(1920,5071152112789361013403091452731526),(1921,999917878962176135),(1922,8191327264457945718919),(1923,58337681351883070110957725),(1924,8523395679382683246727),(1925,136905372737751),(1926,14093884489946423107615),(1927,1491065),(1928,1139543212782321861),(1929,8449626711988192723080),(1931,1139528917520589001),(1932,8191322758109539254407),(1933,1139528917520195737),(1934,58337607564905675761115289),(1935,8892303534860459868296),(1936,1153060607593439420),(1937,8523368650087397916807),(1938,136353804181624),(1939,1134976381840236629),(1940,96718751334932021088870425),(1941,968373436022988947),(1942,990910679572783251),(1943,8302007728900203028615),(1944,8449581680389965119635),(1945,127008962543780),(1946,567506885604466773),(1947,8080646798916378140820),(1948,69218973125754596407705748),(1949,16644751480),(1950,1071983719337238694),(1951,111225344864159680946511889),(1954,62871706577752443885592712),(1955,72845344589573134576918664),(1956,1013398437113085968),(1957,10604191774),(1958,96717644530288698296041501),(1959,534855084371945943980223701127),(1960,75264118773201901591314632),(1962,990910679572979859),(1963,9335065929974743187652),(1964,1139531116745236676),(1965,100617462005910),(1966,1031448572636594344),(1967,1031440326299386024),(1968,1040432130579267720),(1969,16643981367),(1970,7637744768020833730696),(1971,8302007697010741919892),(1972,1008928926910234782),(1973,15436079171),(1974,1040432131183288470),(1975,7969961814377993674887),(1976,123160269267102),(1978,1031424932129874068),(1980,16644489336),(1981,131957436039345),(1982,1139536611954204808),(1987,10330793692020162609172),(1989,711647912471830561),(1990,968374537145335961),(1991,977398225181523992),(1992,1013429776953188487),(1993,77380587633858430155210914),(1995,8302034750497363517593),(1996,1013427028241260745),(1997,1031442526463664276),(1998,8523427202930136490153),(1999,14362329191),(2000,15033376864),(2001,1531292599292960788),(2002,7121298999746992775313),(2003,1040435979809603753),(2004,8449478080004202184840),(2005,846776245681176689),(2006,986407080079646870),(2008,8449599694789079015572),(2010,869295344537821334),(2012,123159664599136),(2013,16712081601),(2014,21103786620225480697445307646606786604),(2016,15034138720),(2017,15089914069593136472110),(2018,100615582834774),(2019,999917878961578119),(2020,1040455223679312073),(2021,68010194893611054184792209),(2022,8486204919017993150497),(2023,1585320401457225760),(2024,15436791934),(2025,972865490711109768),(2026,9150292209824074612856),(2027,2515281262251981731506388558430236),(2029,968391028141875336),(2030,7969961814378463568008),(2031,9187478468785342161058),(2032,17614238568164229386743457245607403566),(2033,96717644530288698027540505),(2034,13023964321524212211785),(2035,12214657078),(2036,15384967396431199903769),(2037,10367453011131249369113),(2038,7969952812676565639318),(2039,7969714099905612619911),(2041,12544240880419003080729),(2042,8523220013705227026566),(2043,8296198800007900205062366265868313),(2044,18610672720312785016853349397329739785),(2045,462799306878925532512718438117670727499780),(2046,702645111263600673),(2047,96718234826099057001693229),(2048,12986944723789791436832),(2049,2555858464788871334371309776289822),(2050,38387564029689350561570836),(2051,14905541226988472623148),(2052,1121465584770285632),(2054,12839492374438441771036),(2055,138553901179004),(2057,1135030266232430748),(2059,9335137994716411928752),(2060,15435874391),(2061,14905446628856040955950),(2062,1040432131183157383),(2063,869295345343234198),(2064,386605299501656585157741767432309592686596),(2065,9445872502353862172873),(2066,9335083949869669712040),(2067,38388006895682650913603616),(2069,1035947774888738918),(2072,16644489303),(2073,8264952076524132671509),(2074,8855247886883912065045),(2075,810733705034899477),(2077,8302007703607811670161),(2078,1040457421158785193),(2079,136351656640599),(2080,12987079838375883300889),(2081,1315106069726666765),(2082,1031427681043259561),(2083,860288145685758111),(2084,9150666049822886010953),(2086,6678405983748827086872),(2087,314474552304843221312897015837),(2088,1022421581300023446),(2089,314474552046588804280963293213),(2090,869299743725289634),(2091,702630817612669013),(2092,1040432131384615062),(2094,6653437518339196800118881595760708),(2095,1040457422433755271),(2097,8301940157310452310151),(2098,67128589932964404224782481017440477216),(2099,1008906932516479072),(2101,118209782268051),(2102,69218862422775455957721223),(2103,869296994006646920),(2104,9187518997881305768086),(2105,126454038732824),(2106,8302007711304795758740),(2107,100616253898804),(2108,1116993323573371000),(2109,8449599694788474675347),(2110,626473226597592430477972045996),(2111,9150287705672744869909),(2113,1040427732532756625),(2114,9187491944945446731924),(2115,702645113209921557),(2116,66498779337617298539855896),(2117,72846303919355704953249940),(2118,126456052047926),(2119,131957436039359),(2121,15436529791),(2122,1031448573710500004),(2123,15436529751),(2124,69823399142073764716929186),(2125,76473450434700800018342033),(2126,815247201408360596),(2127,37783101295547712826679369),(2129,1531270603892400133),(2131,76171182104325592301797576),(2132,1085493418036633764),(2133,8449563658843757912233),(2135,69521204585161854402232454),(2136,1878056575655550996),(2137,75264155630643656852258966),(2138,74961702832839809687953528),(2139,8523220013705227133079),(2140,75566055071195379099197599),(2142,11363937490076602638361),(2143,7896017197252722999317),(2145,41208988833455082176971848249331884052),(2146,126456723136576),(2147,15436611648),(2148,126458870620256),(2149,2576145827664243249198766473297964),(2150,12987016787981905371153),(2151,1040449723704950919),(2152,1080963426908545158),(2153,8264852992934283845665),(2154,9445818463005617758384),(2155,227807264501285313114462691348),(2156,1139547059529613432),(2157,1884247),(2160,1711436584253612092),(2161,945861151900920934069114224702),(2162,810731503931105337),(2164,34155733495837677100400657),(2166,1031444175731146949),(2167,9335169517714511872120),(2168,596756921153919078720158818454),(2169,77378373745326066140283042),(2171,4381532852081860014237755643338902),(2172,9187491959239500570760),(2173,900803498492428425),(2174,9150598491986426708088),(2175,8301967182756440096913),(2176,9335137989766461898914),(2177,76473819441644813566705826),(2178,549700692145365843807275499662),(2179,1040432130780553366),(2180,7969817686545936883848),(2181,9445872513899338244253),(2182,11363464595622852763668),(2183,7084410015749225414812),(2184,66497856833787026402918545),(2186,8194885795656482901275589967519776),(2187,240188780329896535874450358289),(2188,126456051998822),(2189,124809201172684),(2190,1116998264529788953),(2192,77380587593326032367927453),(2193,2150116177182228783602249391816713),(2194,1265558229099126809),(2195,77380587588826833874542796),(2196,636352261478005777130817495113),(2197,1139529467276009619),(2198,11363937490076535529497),(2199,13023653535211940134932),(2200,16913186940),(2201,9150485859658302169097),(2202,12282257558),(2203,515041393876433066745964642444),(2204,126454038781976),(2205,16711950551),(2206,1040457422299799716),(2207,512564606734553706001419346056),(2208,138555177050236),(2209,9445872513898264404125),(2210,819738703521325109),(2211,6715263414508368502838),(2212,77380144848951916751347888),(2213,810733705035440277),(2214,12986944719391476154397),(2215,8449599694789079015577),(2216,8449568167941815607444),(2217,7342628399584885547157),(2218,14093884489946221633567),(2219,138553901154425),(2224,972891882211803271),(2225,1157564208629350464),(2226,69520835587228885514117270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722853 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc15482c7018d 0x11c47fa8f6104f6 0x3e9c0608b510892 0x33d483880930e42) (w 0x8e43a1873f19ce 0x159c182409384ba 0xcfc1a2872115ca 0x3f8a060c74304ba)) (q (w 0x3db2063c35318f6 0x2ce4572872115be 0x1cc04980c105a6 0x7e43488d0c851f) (w 0x29344728a1d06a6 0x30c1498a4513ca 0x41f2158c79100ce 0x2b2c196854f0552))) (q (q (w 0x8e42ce87910562 0x1a4464142a985ae 0x2d32158c41b169a 0x106c1588a4d0d22) (w 0x27a2158c9a51896 0x27c44f089e52252 0x8ec15842b793da 0x2134717832d0196)) (q (w 0x2ffc56382a90b16 0x1c84147825d0472 0x123459c8ae50e32 0xed436582d3211e) (w 0x24c39f87430182 0x26fc47742b180e6 0xfa46db83530006 0x211442188171132)))) (q (q (q (w 0x305c81b882318d6 0x3d8401580a11fea 0xed44fe8cd104a6 0x2b1c12e8bff05ae) (w 0x1d0c32380c10472 0x1de48a080670702 0x3db485b80930e7e 0x162c64882390e42)) (q (w 0xd4c40440038e86 0xc52688e50d4e 0x450416b80c1076a 0x19c049873f0ef2) (w 0xadc4f14003934a 0xaa42c582b10006 0x97411c8bff158e 0x1b2c1da87430e7e))) (q (q (w 0x1c8438c908f091a 0x3041698b3915ca 0xa3e14780730126 0x334415983fb0159) (w 0x94c1af8e2e8553 0x4ac05b82a9052a 0x9ec01580631fea 0x97411c828f04ea)) (q (w 0x423c2748e570e7e 0x2ce457287211eda 0x1cc04980c105a6 0x1d740928ff480c7) (w 0x2b943908f6d00c6 0x30411c82d31672 0x3062031c0730126 0x31a147c2390eba))))) (q (q (q (q (w 0xa4c5d188e5217e 0xed400187910186 0x8e45ff82d70182 0x19c12e80930e7e) (w 0x278c1498aaa8007 0x305c00182b713ca 0x94c7b080a30142 0x27f466880b7166a)) (q (w 0x2ffc08387430276 0x8e4563825d0e7e 0x8e485b80930182 0x1d0c01b8567051e) (w 0x293466b8a2e8007 0x44a454540a1948a 0x28464887311506 0x45044c18c4b134a))) (q (q (w 0x2b437c819f0f22 0x1e42050c3711cde 0x28432382290df2 0xaa46e18253065e) (w 0x104c11d812b016e 0xa3c00182750812 0x30439f825d0472 0x138c26b848d0e3e)) (q (w 0x24c3a1856708aa 0x19f432d8ab1006e 0x1cc12e806316a2 0xb5c405827c8007) (w 0x22ac55d823b104a 0x13fc54d841b0b8a 0x15e44e389c90d22 0x277463886a719ea)))) (q (q (q (w 0x27344ed8073139e 0x20f2031c00313ae 0x10c44e540938006 0x274c41385871392) (w 0x28e37c87ac8143 0x203a060ce210705 0x2d642e180c12162 0x30e0fc841b09fe)) (q (w 0x4ee31b90b110ad 0x30e0fc84ff0186 0x19c0c18bef13ba 0x2f644e089d31386) (w 0x67e03989cf11b2 0x21fc3b786a51bd9 0x21a454e85b91056 0x8ec06588f916b2))) (q (q (w 0x1c643908d23065e 0x67c1d580a31bae 0x272420d8aff1202 0x7e404989cb0af2) (w 0x1a4427f80a111b2 0x1c245ec89c71382 0x270c33a89cd00c6 0x275c03989cf13a6)) (q (w 0x1a9c44640638006 0x106c73186250306 0x27244e58ac90d22 0x162c2cc857f17e6) (w 0x1cc4e780630c56 0xe3a1800313ae 0x194a031cf2d0f59 0xc4c240938a3a)))))) (q (q (q (q (q (w 0xc41388d48143 0x1a45bc8cb08307 0x210c44c8752833f 0xa3e4c6822998d6) (w 0x67a149c381033d 0x4212154c3810006 0x32c07288fd1432 0x92c00188d50552)) (q (w 0x2382154c0a10306 0x8ec1b88ca919ae 0xc241258bc5065e 0x40743d642b180ce) (w 0x339c15888d501d6 0xc15480670612 0x261a0c1c0a10306 0x26546a581830006))) (q (q (w 0x23520c1c00300e6 0x60e00181830b32 0xa3e3538595051d 0x3a72114c6a70451) (w 0xe0403480e116f2 0xa4c0658eda8553 0x2654154898f0bca 0x140c8588b8e8527)) (q (w 0xb5c4c688b10d22 0x86c67e89ab19ee 0x8e41b889870f0e 0x2844ca86a70526) (w 0x60c07080730006 0x261c1478d4a8553 0xc4ca82930552 0xa3e0c180e100e6)))) (q (q (q (w 0xa3c4c38ccd131d 0x60c00180730526 0xc2407d898a851f 0x8ec1b88cd68527) (w 0xaa61848bc5065e 0xaa48688c1518cd 0x339c4c689951346 0xa3c0338293131e)) (q (w 0xa3e00180a100e6 0x4c46688cd904a1 0x9461848d551a5e 0x22643338e1b0ead) (w 0xb44420884310ce 0x26344c7841b0b9e 0x352c12888368527 0x1a44149858b0a62))) (q (q (w 0x265447e898d0d4e 0xc050807319ce 0x94614781830e9e 0xe3406c819f1329) (w 0x60c001807311fa 0x60e1288067051e 0x450460887b51321 0x34ba0c1c0030306)) (q (w 0x20fc58b83690262 0x67e18482391c9e 0x60e00181831339 0x62a11cc3d11a29) (w 0xc4ce418b95be 0x160c22284da84a3 0x160c56f8af4851f 0xa4e4c480c3131a))))) (q (q (q (q (w 0x30c38f828f1319 0x26544c789a30526 0x30a44c640c39312 0x268465d899519ea) (w 0xf2c14f82e2851f 0x21942648f0d1002 0x1ffc40e843d0da6 0x364c1278d570f32)) (q (w 0x1f5c55b8ba91106 0x216c02380450082 0x2eac430885510b2 0x13fc34886112082) (w 0x19d44d181e10836 0x93e03489890ab6 0x1dec1e9820110f9 0x19c07080c3130e))) (q (q (w 0xa2457f88fd033e 0x93c48f8135220e 0x13fc5f6898f0836 0x1a41478cf5131a) (w 0x19dc46a40c3932a 0x28400180730186 0x2862ad843504a2 0x62c3d6826316c1)) (q (w 0x184456c8ba68187 0xc0508c86833f 0x6160c281a08143 0xc0c180a11325) (w 0x22fc4b08ff48007 0x1f3c794865d125e 0x40cc1a98fe9101e 0x28618b896311ce)))) (q (q (q (w 0x19dc0508cf5143d 0x9745f6906b1462 0x218c1268a5d0702 0x264c4e680031f82) (w 0x2847dd89e68143 0x1c142ec40a18006 0x30620c1c25d0cfa 0x2b1c5a88b35016e)) (q (w 0x41644ea83090e0a 0x4bc3988a428343 0x68413d802b082e 0x258c12e90590306) (w 0x1cfc52e87430612 0x273405080671326 0x333c00140a18006 0x77c6cf40a18142))) (q (q (w 0x9465e388d8849f 0x31c2131cfbb0005 0xa3e61a89c917da 0x2fb44e485c51845) (w 0x225c57b87311396 0x451c5ac429393ba 0xcbc38280cb113a 0x375c22887210d02)) (q (w 0x358c58b888f04be 0x171420d875506e2 0x7e43a78bed1392 0x277414780670e7e) (w 0x94413189c10526 0x28403989cf130a 0x1b841fb42938006 0x240407d909d0512))))))) (q (q (q (q (q (q (w 0x272c2ce86091d8e 0xa3c03387430526 0x2524315800313ba 0x261422d80730e9e) (w 0x27040508251027a 0x33d44e5425184c6 0x38c41e8251138e 0x112c34042518006)) (q (w 0x2fb463b42638dbe 0xa3e001873f0f0a 0xa4e050862b1795 0x41ac57288850825) (w 0x17f47fa429f84a2 0xaa6835829f0e42 0x261c0a0828f0526 0x1e144a6825108b6))) (q (q (w 0x50609e80030e7e 0x5044f08cf518ed 0x506001873f0f0a 0x236c398867713c9) (w 0xc39f87850282 0x3bc4142892c8283 0xa162e283430242 0x944390830518cd)) (q (w 0x19dc5c68250851f 0x2841288141050a 0x291450e8677051e 0xa4a142c0730cee) (w 0x4d454b428f8a7e 0x38745c9891f076a 0xc248678c6300d2 0x94446a8c4303f2)))) (q (q (q (w 0x504001873f0f0a 0x60a149c0a10b8a 0xc243a190cf082e 0x974835873f0006) (w 0x1c8414f418384a2 0x233c469829f9ca2 0x60c0338b0d186a 0x50412880a104ba)) (q (w 0xa16142828f0526 0x327a147c9911976 0x3fd4079855d2116 0x32840d0827b0056) (w 0x41640c1874312be 0x284033830913aa 0xc39f87850eee 0x24b2149c25104ba))) (q (q (w 0x9444af90b3216e 0x256c14f892a8563 0xa4c58682b117da 0x50412880a104ba) (w 0xaa2142c28f050a 0x25f452889a104ba 0x1cfc3bb8251050a 0x222a142c7310006)) (q (w 0x1824778812b0262 0x44c40a080a11d8e 0xc39f877704a2 0x42cc5c38ec6851f) (w 0x504050828f226a 0x1cfc3bb82512262 0x35ec484428f8006 0x32c82681f91c56))))) (q (q (q (q (w 0x42cc5f58d2f170e 0x5043c280a1226a 0x44c4401828f0612 0xc39f877719ea) (w 0xa4e1428251173a 0xa7e05b87311115 0x393c7788ba31c51 0x242a154c89915d2)) (q (w 0xaa441f8ffd204e 0xcbc83b83710eaa 0xaa62e28309062e 0x4c47788ba31b29) (w 0x171415480cb053e 0x44c41478293090e 0x28467a8b9d1006 0xc39f877704a2))) (q (q (w 0x1d0a147c2850282 0x1cc439d88e51692 0xa4e8988487186a 0x2841498cf50509) (w 0x504001873f0eee 0xa3c033828508b6 0x2bd20a0c285173a 0x60c4d142858766)) (q (w 0x9ac0508c3500ce 0x1e140a089f70dda 0x268a0c1c0030e7e 0x316449e81212166) (w 0x3cd46118add10ae 0x166c5848a53145a 0x260412888270cee 0x27dc0398a690142)))) (q (q (q (w 0x1d0c00187850282 0xc0c87d40738e7e 0x15e413a8f610386 0x260452082410b1e) (w 0x268c12e80730e86 0x70e12880030282 0x2ec4238908b210d 0x3bc4613827b1c56)) (q (w 0x42cc1848c3f0342 0x30d40c1859d00ce 0x268c12e81c30a7e 0x1d0c03988f503f2) (w 0x5044c0826b13ee 0x18ac128873f0f0a 0xe00186ed0142 0x1892039ca530e72))) (q (q (w 0x1ca050c1531f46 0xe0411441418cee 0x1874096418381c2 0x2cec40783bf127a) (w 0x39d48a08381221a 0x27dc0a088f501c2 0x1cc4c0857f1a96 0x85c204412d8006)) (q (w 0xb3c7bd8401194a 0x417c853848d211e 0x1cc29f86551412 0x6847718a688343) (w 0x2e544fb83711236 0x23d48a28c35135e 0x2a442e287430b0e 0x268c0018073066e)))))) (q (q (q (q (q (w 0x4b452e84ff0dda 0x2ba421941c3945a 0x220444387d71752 0x7e419b89c31112) (w 0x420c6fa88ca8453 0x1dbc11d837117be 0x1a9476787190cca 0x8a440086ff0d96)) (q (w 0x2d6457f85b91236 0x2a0c4c0841b0d22 0xc19b914509fe 0x19dc47a81f901c2) (w 0x9465ec89f700e6 0x19bc20c823b168d 0xc5ec89f71dae 0x1cc33b88f501c2))) (q (q (w 0x42c891428f8caa 0xfbc6b4814f077a 0xdcc1be88170fae 0x270c37d836b1112) (w 0x42e0fc84ff066e 0x1b2c08586a5051d 0x2a0c1288a691412 0xc19b9145145a)) (q (w 0x1cc33b88f501c2 0x2f644fb812d14ba 0x37b2085c9a30386 0x198411488691056) (w 0x29a4503869116b2 0xcdc4e1867517ea 0xd24039855b1506 0x38451684ff0006)))) (q (q (q (w 0x8a437b412d83f2 0x13fc20d869116b2 0x37cc37441c383f2 0x131c49e85ff211e) (w 0x3341c28637020e 0x270c3ea8ae91ad2 0x246c0fc8a83066e 0x2f5c79940cd8b8e)) (q (w 0x3344038c5b0476 0xb8446586ed0a7e 0x30d454884ff0216 0x1b2c0e18a690caa) (w 0x28b41a480e1025a 0x3cca114c0031506 0x218420c87b1225a 0x29a41148d2b16b2))) (q (q (w 0x2a0c09686cb0386 0x28b427f80030692 0x281a096c1f901c2 0x3812114c4191dae) (w 0x384c6bc8277007a 0x1ba435787f304b2 0xc8c263823b06e6 0x205440382dd18b6)) (q (w 0x2a0c19b89c3019a 0x170c61a83490dda 0x7e40708b590b76 0x209410840cd89fe) (w 0xe641d68fe9196a 0x29a438c876f06e2 0x246c0668bf51d9e 0x8a45ac8aff0b72))))) (q (q (q (q (w 0x2a4409686a50de6 0x268c0708c3503f2 0xb6c001834905ae 0x42c17088cb05be) (w 0x23d2066ca2d09fe 0x1cc066810b8cee 0x15fc73a80be819b 0x1cc1f080cd14ba)) (q (w 0x30ac53440bf8dda 0x26bc48d83710342 0x23d48a280e1172a 0x29743a185c50b0e) (w 0x27dc5ec8a9119aa 0x1cc19b86ed017e 0x2fe4d18003145a 0x24f45e68de91b55))) (q (q (w 0x3154023810f1196 0x96438640cd9ae2 0x3342dc91210d16 0xdc41bf891b167e) (w 0x33607083491302 0x24f42638bcd1b55 0x371c48d83031d92 0x82c73b88cb021e)) (q (w 0x210c32e8d691fee 0x2da47f488070f9e 0x2e445348a07019a 0x30d40fc8a9104d6) (w 0x260419b89c301c2 0xd24039853f1506 0x2fc5458fbb13ee 0x42c0018a2d1346)))) (q (q (q (w 0x3c2c52e40cd80e6 0x1cc05f8a8b019a 0x33689d8072817f 0x2a6c6eb823b1a45) (w 0x42ac58b8a690f5a 0x2b6c7dd839d1516 0x1cc29f873b13ee 0x1cfc0668a5d145a)) (q (w 0x43e4d180bf00ce 0x32c0e18b0f16b1 0x1c84340832f0d96 0x11445348a070e32) (w 0xeac82f825f1bae 0x2a2c3c884ff0146 0x1cfc51680731506 0xf844d180bf00ce))) (q (q (w 0x43c0fc8003069a 0x50447a80cd14ba 0x9ec01e8d708147 0x1a0419787050196) (w 0x97c6eb84510e42 0x24f2096cb1710ee 0xefc43b832b02f2 0x3864407845104ea)) (q (w 0x38ec19c8e1705d6 0xdc41d3883f072a 0xf840398981025a 0x43c0fc8003069a) (w 0x1714431814111ea 0x1cfc05186ed04d6 0x29744d180bf00ce 0x40f450340a3819a)))))))) (q (q (q (q (q (q (q (w 0x19c4d180a30832 0x3e744d140a3817e 0x2fe05f80670a7e 0xd341c390e10535) (w 0x9ac2778fbb13ee 0x302431c86331516 0x205c42b88990e7e 0xb444228add1086)) (q (w 0x7b42e380bf14d2 0x50447a80a31236 0x270c51680cd14ba 0x1cc67a8003066e) (w 0xc3407983328147 0x19c07d8e3c817f 0x43e3d88abc819b 0x28c096cbed1481))) (q (q (w 0xb8488b407380e6 0x1a0468f847c8147 0x1ccc039414188f6 0xdf486540038006) (w 0x1a44353831e80e7 0x6865998c9a82f3 0x28c20e1c5b3034d 0x48c6dd421184c2)) (q (w 0x94629a8f368453 0x3522130c32f00cd 0x17143538aa719e2 0x67e0f3819e84d7) (w 0x33a20d1c5f30345 0x1442964277870e 0xa3e23a847b096a 0xd601580350281)))) (q (q (q (w 0x2bc05482ad00fd 0x44006836880ff 0x24e10c80928153 0x24c68482310151) (w 0x147471941418432 0x13c4264845e8463 0x342149c87f104a 0x1b4c56a40d18b8a)) (q (w 0xa7e71188330537 0x34619b89c301a1 0x3f8a154c0cb1531 0x37ec31942ad902e) (w 0xade2d480a88563 0x13bc163c6db15a9 0xb761b98c0485a7 0xb8e2ed85ed0151))) (q (q (w 0x2782182c5150151 0xd2c5be4307936e 0x3843e7865c863b 0xcae00186ee863f) (w 0x3b7a197cfe713a1 0x1ccc4fb43338006 0xcee00191388673 0x43121b5c2e11a85)) (q (w 0x179479643a78006 0xfa63978a5e8767 0x424a1fbc73313a1 0xc4dc44098006) (w 0xe345bf8abc885b 0xc41a44318b9e 0x10f61e08c048867 0x24a22ac00307d1))))) (q (q (q (q (w 0x3c042a940938bd2 0x39e2238c7470bb6 0x188485c44878006 0xe7403344938a72) (w 0x12ee8768550873b 0x449a264c5330521 0x2b747d144db8922 0x13c62ed84da89d3)) (q (w 0x3ba22aed12f0c71 0x15dc55f458b8246 0x121c74145938bde 0x8a621f8228890f) (w 0x340a2cac43f1e9d 0x1d463f80a7005e 0x3ec03340a78956 0x166e28d896a81f7))) (q (q (w 0x19a1c8c39100cd 0xc3403340f581ea 0x16f62de8bba861b 0xa622ecc77f116d) (w 0x6422f6c1eb01b2 0x17ce2e78efd0fc6 0x19a122c24500cd 0xcc4033432d865a)) (q (w 0xe6e1cd80668663 0x19a07cc0f900cd 0xc5c07e4335866a 0x40618b810081fb) (w 0x19a077c0ef00cd 0x3cc03340eb81d6 0xc26184806681e7 0x19a1d7c317075d)))) (q (q (q (w 0xe54033430b8616 0x9261248066872b 0x19a129c31704a5 0xea403343ab8756) (w 0x17d65da80668753 0x19a323c31717dd 0x2f140334661907e 0x199e69080668ccb)) (q (w 0x19a348cbb300cd 0x34f403346af99e6 0x1b7e69180668d8f 0x19a370cd2700cd) (w 0x360403346e59b16 0x1c0650080668de7 0x19a382cdc900cd 0x355403345318a62))) (q (q (w 0x1ce63d780668e1b 0x19a3a9cb2100cd 0x251c03347579e56 0x1de618b8f5e8ebb) (w 0x19a3c2cf7500cd 0x11ac03347879646 0x1e7671f806688d7 0x19a3d3c3171b95)) (q (w 0x3d6c03347af9a7e 0x200643d80668fff 0x19a403c85300cd 0xc5c81b48099f52) (w 0x208e82680669017 0x40d2413d05900cd 0x2c5c0334829862e 0x20de82280669057)))))) (q (q (q (q (q (w 0x19a34fc69f00cd 0xc5c812483d9a22 0x1be637c8066907f 0x4392178c31705e1) (w 0xc5c55a4841862e 0x214e18b910e909b 0x19a42ecf7d00cd 0xe3c033422b8456)) (q (w 0x219e18b8f5c871f 0x19a434c3172295 0x353c033487b9eaa 0x21fe58c806690fb) (w 0x19a37ac3170de9 0xc5c2aa488197d6 0x221e86880668aab 0x19a444c3171cc9))) (q (q (w 0x8d4033488b9f56 0x223667c8066846b 0x19a447d15300cd 0x3bac033468f8d1e) (w 0x2fe05f8066913b 0x3ce22a1c54300cd 0x9ac0334317862e 0x28f40018a3480cf)) (q (w 0x22ae6a38b5a84d7 0x22c62ee85ef0151 0x16e431d8b4b05a1 0x1dae3b5876d0d4a) (w 0x284a45bc72f14a5 0x21ac52748f980a2 0xc16284830491fb 0x194a284c21b122d)))) (q (q (q (w 0x15f447d8d09216a 0x14cc25d40c5818a 0xbc1b444bb8aea 0x247e43e847508fe) (w 0xfba338c6e10ce1 0x27ca040c09f0102 0x12d44d4409f873e 0x172c31a8b82928f)) (q (w 0x2526078848e8c6b 0x25342478b4119b9 0x3a2c4a08df913e6 0x2536299857d0842) (w 0x246a4adc5331f31 0x1eb4002495f8e4e 0x15f42998df908b6 0x146668a12800b))) (q (q (w 0x162be85331bf2 0x14007895b12ed 0x23c488e824e800b 0x2dbc3d6ca8f1272) (w 0x3a2c06580ed12a6 0x10844a0894d0b26 0x337c4bb84451e2e 0x14cc2be800f10f6)) (q (w 0x2bea002c005174a 0x227a43dc57d0a66 0x38924a6c8d30596 0x37e41b488771e16) (w 0x16002857d0a66 0x1a8635086ed0151 0x25a47ef872d14e1 0x147e489d10c2e))))) (q (q (q (q (w 0x254e002911890ef 0x1a8626488770d41 0x1084745895314e1 0xda243bc5330d42) (w 0x111405b84770056 0x250443b8eb71bc2 0x15f435085150842 0x1a863978a8e8a2b)) (q (w 0x4f407688d30825 0x36cc24e856e90ef 0x15f4148861f0272 0x4e643d80050a66) (w 0x2dc3758db30021 0xa3224ec87b0afa 0x4e449f8515000a 0x5446644005893a))) (q (q (w 0x187c43b84111dc2 0x3b443d85330afa 0x154c002813d11a6 0x3472002c5330afa) (w 0x273c4eb89db0342 0x14cc14880108273 0x54600285e10baa 0x175429982910151)) (q (w 0x1b220d0c0050bc2 0x13240068ddb0826 0x17840a881a10a42 0x162be80050baa) (w 0x5462eb85e71bd5 0x145548f111509 0xa360a986248343 0x2a1477b8db321d9)))) (q (q (q (w 0x27ca148c5330aea 0x1e0c73444118e4e 0x132657c8916893b 0xc242fe86af0455) (w 0x1002115c979100e 0x1e489b4515a0aa 0x43dc4d480650a3a 0x36cc0af8ef7012a)) (q (w 0x14ec4bc82210b02 0xc4480f828b0512 0x3a9a03cc1291426 0x32c7ea891703b6) (w 0x1e452c861102b6 0x17560948a8f035a 0xa2404a894718fd 0x13642738c7e812b))) (q (q (w 0x6ac04a844b0ae6 0x55403282fb00ea 0x256509853b0252 0xe8404a8fd502ad) (w 0x29645478aaf122e 0x99c2ea81ad00f2 0xc4480f828920d6 0x206a04ac1291426)) (q (w 0xbe403281571faa 0x2964308901f012a 0x2a3c22d81ad00f2 0x1960948a130622) (w 0x2a3c0328f6d1b4d 0x1960948a130622 0x74c1098c81122d 0x1e452c861100ca))))))) (q (q (q (q (q (q (w 0x1960d6845b151e 0x96c6d8830f20dd 0x194004899f0bfa 0xe840c281aa80cb) (w 0x3a8c54740798516 0x27640328a4e812b 0xd2421e40659ac2 0x341c8778652830b)) (q (w 0x108c359866c84cf 0xbe612486728517 0x294c17dc0031365 0x293a21eca4f0847) (w 0x1a3484f45d585f6 0xb840fd8d0c8c3f 0x187e2e2861e8c4b 0x1a3e21e873b0d1d))) (q (q (w 0x18f2357c0f502c1 0xe3a31ec43d0e76 0x3dc8a8420f841e 0x253c75a8956871f) (w 0x17ea364caa50b22 0xe343d4481b896a 0x12dc26b895890ef 0x1644212866d08f6)) (q (w 0x2a9475a85350e3e 0x2a2364c6c9129e 0xb342f08f911b3a 0xda402a914f084a) (w 0x21ee2c886c9129e 0x11dc17185a91035 0x49c22385950ae2 0x3c8c53080550b22)))) (q (q (q (w 0x253c1b4887b00aa 0x1b241c7914f0b22 0x200c1b14595884a 0x253c1b480551e46) (w 0x16562ca84250b22 0x21dc0ed860b15ad 0x296448b8a8d1272 0x11d402a841283b7)) (q (w 0x17c433480388fe 0x2a94209841708f6 0x1b242128667129e 0x16443a1481b8b22) (w 0x76c1da81d090cf 0x27644f9834912fe 0x2a344cf80a516e2 0x10f44338a59122e))) (q (q (w 0x111c01b80390066 0x11ec2d485ad0bb6 0x199c40d8055001a 0x16e477680cb071e) (w 0x14848a784b509da 0x164436488030a16 0x16545528425129e 0x11ec2238a608067)) (q (w 0x10942c880551e46 0x17c41f40338066 0x126c20b847b0bf6 0x12d429080330826) (w 0xe3c8a785951006 0x253c2c886c90cce 0x21ca019c425154a 0x1562fd911b0d62))))) (q (q (q (q (w 0x242c528840711c9 0x231c3048a24814b 0x1d145478a8d122e 0xc820edc5250e0e) (w 0x245c4ec81ed071a 0x1d0c1a188f1151a 0x76c464823b04da 0x293a0edc03d0066)) (q (w 0x1d0c52c43218e86 0x2984290832103b6 0x2ec2b887250caa 0x3bb407e806110d2) (w 0x14d42d485db0b56 0x1484292850b00aa 0x109423d8475096a 0x8cc62341db8066))) (q (q (w 0x17ec29a85ab1dda 0x404c22c913d15a6 0xc8639489108467 0xe3e019840720e5) (w 0x109478b8f5900a9 0xe3c8ab840792ca 0xe3e31584450642 0x2943588ed714c1)) (q (w 0xcc212872b071e 0x178c7dc40a583b6 0xe3c11981da871f 0x7444964233814a) (w 0x29241f583b516e6 0x1e2446b459193fe 0x1ac2c889e50b2b 0x7a40a3819100da)))) (q (q (q (w 0x22f479880b9016e 0x203c4c8805d0826 0x5143d487d50fc2 0xe3422084df09c6) (w 0x32344858a511496 0xb340198425154a 0x1b61ab8955007a 0x1654328822300c1)) (q (w 0x148401984251cf6 0x1b20a3c78912aa 0x2941c785b90e56 0x1b60ed82330bc2) (w 0xfac03783b51741 0x22a454081ef05b2 0x1f8440788d500ba 0x236c42081450f52))) (q (q (w 0x137c271838d028e 0x233406584c70882 0x4446e88f311da 0x1b479880b9016e) (w 0x255416685e10826 0x1094552838f0466 0x2940ed85b90066 0x76c22289fa80db)) (q (w 0x1b6052806d000a 0x296448b831d13b1 0x15ac45d88f1151a 0x3e6c0198aa50826) (w 0x407c4ec406f800a 0xd4c1a58cf513e6 0x42a411d88050312 0x16a42fd828b0e42)))))) (q (q (q (q (q (w 0x245c52c8005080e 0x15a43a188f1151a 0x14222840700de 0x1be03681db0066) (w 0x1b6037806d1e75 0x1c3a052c7830e89 0x29480986b10eee 0x42bc22c846f09c2)) (q (w 0x76c037806d0006 0x25542fd406d884a 0xc5c38f80570516 0x22242aa8eed1b9a) (w 0x1b6019842500da 0x15442ac853701f9 0x1b6019842500da 0xa2c02b8f1f0019))) (q (q (w 0x1c7c29a8779082a 0x109455285511e5a 0x142c836406f80da 0x14dc4ac8779082a) (w 0x110a052c425154a 0x284a0a3c00d0a16 0x9b43a286811c2a 0x1494381870700c2)) (q (w 0x11ec23a8b990cda 0x3bb40788413082e 0x51c0198aa5014a 0x1b403785ef0bba) (w 0x51c24a4061884a 0x2e24776825112b2 0x18443e8aa501f6 0x148402a406d884a)))) (q (q (q (w 0x125420a84750aa2 0x21f45528413091e 0x156036842500c2 0x1540a3851722c1) (w 0x30644604055884a 0x2a9424d8f030e42 0x1842a885a910fa 0x1be02a8535084a)) (q (w 0x1bc17c870b04f5 0x126c8b0802f0072 0x18402a887d154a 0x182471a406f884a) (w 0x7740f288be814b 0x264a0a3c1d30392 0x51c0a787d70d52 0xa403484ed11aa))) (q (q (w 0x11ec01e80570056 0xb34036803300de 0x16a42dc8eed0196 0x149429a85510b5a) (w 0x2a9402a849b22c2 0x1b6212806110fa 0x3a5c2238fc708f5 0x19b412487070e8a)) (q (w 0x16a48b0806d1732 0x15429a849b0aa2 0x1094552806110fa 0x14dc29a895880ab) (w 0x1542bb81ba80c3 0x1be02b880880db 0x3cc5094147933e 0x32c33241898f0a))))) (q (q (q (q (w 0x9244cf41db8292 0x7962bb8f3a83bb 0x15602a858f00da 0x122405486d10f19) (w 0x162416685e51c8a 0x296448b88c71272 0x7e40f581f503be 0xcc478805513e6)) (q (w 0x4584509406d83a6 0xc142c484250766 0x8ce02a8a59059a 0x2a9407e81471425) (w 0x15442ac85370066 0x1b452c8589084a 0x2ff479841478466 0x23403f805106d2))) (q (q (w 0x51c2f090fd19ca 0x7540f48939118e 0xb341828233122e 0x23c402a8a590b12) (w 0x3cc2028c1d30066 0x23e423b407f81e2 0x23469a81cd09be 0x146403041478a1a)) (q (w 0x51c458855100c6 0x2a1c2128aa500fe 0x231c03681d300aa 0x245c0f0893903ee) (w 0xcc478805103da 0x1954435405183ca 0x3c47cd8a4f175e 0x35bc02a85f1084a)))) (q (q (q (w 0x41ec6b74061891a 0x18a030c06100c7 0x18602a80611162 0x34a428280a5151d) (w 0x245c06c803d00a2 0x23c402a8a8700c2 0x16e41db40638066 0x34a402b90cd06d2)) (q (w 0x2a1c01988f1090e 0x45c58d406d80aa 0x35bc05f89d906e2 0x15c124818905c2) (w 0x154543899f1a52 0xf4028803311e2 0x19c203fc06313e6 0x1bc1248a1301e6))) (q (q (w 0x2a94031807f090e 0x3bdc15b4063884a 0x15446484c11b82 0x1be2bb85331296) (w 0x9b47b1906b13b1 0x267c6b780b700de 0x18e0318a4f1f36 0xcc478803d0949)) (q (w 0x245c29b8f57151a 0x10946b7887d00c2 0x34a40318a590b12 0x1be0028f3a80c7) (w 0x17422c852d08e9 0x2405b80691b82 0x284c017828e80ff 0x17ec80985a900fe))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c32a8eed0aa2 0x18c0308055084a 0x1542128baf00de 0x1fe87989d880df) (w 0xd2c3b3876104e2 0x21f42a8911d00d2 0x19b415a8d6f0a6e 0x23c42128aa51732)) (q (w 0xaea052c0630066 0x3564136826f0d7e 0x1f45aa8343203e 0x1a41a5805d13b2) (w 0x35bc43e80b7223a 0x294390871f1dda 0x23c42128aa500de 0x1be03180610066))) (q (q (w 0x19cc5aa82470771 0x1a41a584c113b2 0x3cc405b8551223a 0x1094552853710fa) (w 0x1bc6b7803311e2 0x2a54036406f80c6 0x14408388690292 0x1bc2c48a59007a)) (q (w 0x23c4030891701b2 0x2f0c5cc406d8066 0x1f67da83d304da 0x182c0a48a95183d) (w 0x1b403e89390222 0x1a41a58d2913b2 0xcc478911d01b2 0x18448b803d00a2)))) (q (q (q (w 0x29642bb8a4f00c6 0x154543806f0b12 0x3cc380899e80c3 0xdda030cd6f00c2) (w 0x267a031ca710caa 0x1b60308aa51012 0x16241668305123d 0x40fa037c055084a)) (q (w 0x223203ec55116c2 0xdd2052c54b03ba 0x1f5c300881510c2 0x52c3d989170faa) (w 0x2947d880cb01f6 0x28441a681170872 0x154543805114f6 0x252c527806d13e6))) (q (q (w 0xcc478806f14b2 0x27641848c1880db 0xe4538807d00da 0x2a9400480370892) (w 0x10bc4a58a4f084a 0x11ac29b8368806f 0xde02a8aa5006e 0xbe442e84b70d39)) (q (w 0x11e44cf8055084a 0xde01b8061084a 0xbe442e84c10d39 0x1542128037133e) (w 0xc1423f403780c2 0x109452c8589059a 0x18a01cc06100aa 0x1542128a8f0e5e))))) (q (q (q (q (w 0x2a3c3048aac80c7 0x41ec1b4406d951a 0x112403685cb122e 0x2ebc3368f130d4a) (w 0x18402884250caa 0x252c5278a8d00aa 0x293c435803900c6 0x21aa01cc0631296)) (q (w 0xcc478803705e2 0x10fc23d40338072 0x10944a58577124a 0x293a01bc03900c2) (w 0x1e92019c0370066 0x140448940378046 0x1462f78e4a8073 0x2b52030c1331e31))) (q (q (w 0x1b60fc806389fe 0x1be1b88aa30755 0x115a03ec0e10cb9 0x3ab2052ccdb079e) (w 0x35fc79f40b78efa 0x44613b828c817f 0x15ca0a3c37f0309 0x3d320c4c53b025e)) (q (w 0x79677d81dd8782 0x452037c7b100dd 0xe4024411589fe 0x1e6441987b709a2) (w 0x384a01cc0d518de 0x8c01c404981ce 0x36346b585c308be 0x7ac86b402389fe)))) (q (q (q (w 0xe614685cf01b6 0x7a62e381f318d9 0x10f2119c5e71679 0xb9c24342518376) (w 0x26a4001902a84db 0x9c630b89a884df 0xa2e64a880b11c5 0xa3e3968ccb1ec5)) (q (w 0xade39686491ec5 0x313c15b815318a5 0x982147c2b7051e 0x40ec4634261873e) (w 0x40c215bc2e1090e 0x1a2476a42cd8242 0x121a105c20b0836 0x130c0d342e79bae))) (q (q (w 0x48c1668a4e85e3 0xc247b69072859b 0x236c1a7806906aa 0x17f4097889e85f3) (w 0xc24034872b146e 0xbe446d834f06aa 0xbe63fa863680d3 0x121a18bc72711e1)) (q (w 0x15f42914247848e 0xd3e41b8486863b 0x18ea12ec25d090d 0x5c01b43558d12) (w 0x272200bc46708be 0x251448c40379c6e 0x32244e443578e2a 0x29040a98a5286eb)))))) (q (q (q (q (q (w 0x14140f8863886ef 0xe3e02c848683e3 0x1f1a1d9c5811e49 0x35e42344027804e) (w 0x53c0a5914d008a 0x17da1dbc7d515d2 0x18c21dcc48d092e 0x9f424343cf8c1a)) (q (w 0x916122848684fb 0x57c029c053090d 0x29543978a5c880f 0x121a20ac0030827) (w 0x1c7c227425f84be 0x9261248486882f 0xbbe3c482ef0815 0x1096075830d0661))) (q (q (w 0x209a103c2071565 0x121c7878b6f0252 0x8ac53f443984a2 0x94421c8677151e) (w 0x10e609486c68457 0x28a45a48b1f0add 0x10fe509812712f2 0x110608e81271425)) (q (w 0x121a115c22b090d 0x964243427384e6 0x87610e8fee84b3 0x43a42dd85c32005) (w 0x8aa0dec625037a 0x1cac1154443965a 0x9ae397826a8893 0x2992227cb05090d)))) (q (q (q (w 0x201c24344598066 0x119e1258a3c88bf 0x7c2234c7350455 0x1124221446b90ae) (w 0xc80c822a8887 0x436a115c4690886 0x19dc21e44438006 0x11a622184498e76)) (q (w 0x25c2237c72f1221 0x11de2c38003023a 0x11ee001872f1265 0x2a4423fc003201d) (w 0x9be1c9826e8913 0xe4e1c685cb0eb1 0x18d41e88f931519 0x296428088d1068a))) (q (q (w 0x245c21f89d9118e 0x189c7b485b1086e 0x3c0c5368ef70bfe 0x8742ad84690456) (w 0x57c0e982211fda 0x4f446982cb024e 0x121a093cac31fb6 0x11a43cb421d84f2)) (q (w 0x49c39682a5024e 0x146028842a824f 0x14cc78b84711bd5 0x21d43b64279888e) (w 0x8e424c42cb924a 0x1764880841f20aa 0x2a3c0318a868473 0x172c0f68bbc80c7))))) (q (q (q (q (w 0x10de0018a46883f 0x10fe346869514e1 0x11c608d80eb1101 0x1236496872b1271) (w 0x239a24cc44b0151 0x12965d1892f03be 0x130646f81f30025 0x13460f981e711ed)) (q (w 0x4e00981d91239 0x76424644df81d6 0x12362cc85810992 0x56c765811b0025) (w 0x32dc74d401383a6 0x123400980f909be 0x231a009c1d30612 0x34b2246c8bd0e56))) (q (q (w 0x137e00981210612 0x138e0428b2b090d 0x43e426481ef091a 0x418c5af845309be) (w 0x74c184811f1a5e 0x4c090813d11a6 0x284c395889c823f 0x57c87c80eb0b02)) (q (w 0x26a2229c12102ae 0x126c685889d0e56 0x123c1b48495129a 0x234c19b80eb02aa) (w 0x814243448f827a 0x13240f7848d040b 0x123c83a85990b02 0x4c090811f08a6)))) (q (q (q (w 0xf84440401383a6 0x47e009812101ea 0x24ac49686930285 0x16424681e31272) (w 0x1634842811f0f0a 0x3d40ad85810b2e 0x16624381d30026 0x3f1208fcd0b06d1)) (q (w 0x47c50981438e56 0x16602c81250236 0x74c02c814302ad 0x2a3a08fc01301ea) (w 0x5842cc811f0766 0x74c00980f500b2 0x237c0f3891c8027 0x47e7c590d280b3))) (q (q (w 0x484092811b00b1 0x3d444040598026 0x7bc10288be8237 0xf8402c811b121a) (w 0x3a441d841218026 0x121a0a1ca310422 0x13040a182058bfa 0x48406580f901d6)) (q (w 0xc24497811b121a 0x46e02c801307c2 0x3d41848d2f0641 0x245c2c38c988243) (w 0x246c2608ebd0242 0x3d407584d10ff6 0x20040f980590026 0x55a08dc0590236))))))) (q (q (q (q (q (q (w 0x47c48680f5071e 0x46c0d681d903ce 0x4e0e9801300b2 0x81202cc1df020a) (w 0x1647a5411b8612 0x411c6d6848680b3 0x30844988486823f 0x187437991351832)) (q (w 0xc2402c81bb026a 0x22a40fc88be80b3 0x7d40fd88e68243 0x4140fc8fa08287) (w 0x353202cc01300b2 0x1d446f85f51572 0x411c1eb80ef0cc2 0x2b4440083430d8e))) (q (q (w 0x17d20ddc30912c6 0x1d46d68d4d1b32 0x411c41186610e72 0x2b4440083430d8e) (w 0xc240dd81f911a6 0x484252818703a6 0x419a090c0130286 0x4c4095889f03f2)) (q (w 0x48600984a50242 0x4c483c8ccf06d1 0x77c478412b8256 0x11ec49e41319272) (w 0x484095813103be 0x23d20a1c01300b2 0x4c40a181bb8676 0x48402c80130256)))) (q (q (q (w 0x50e12d84868257 0x20041a180ef115e 0x816095830903ea 0x20041a181431045) (w 0x4c18482050423 0x842102c12b030e 0x4ac0c380130612 0x3bc0a183688423)) (q (w 0xc244008343199e 0x284a090c12b0242 0x25e41ec86611056 0x47c568425b95a2) (w 0x48449c897904b6 0x4ac102821103be 0x7ac478405980b2 0x50c1a1411f922e))) (q (q (w 0x4ae12285f48243 0x41402c81eb12bd 0x6ec08f41058026 0x77e0098059020a) (w 0x7ac48d800308dd 0x164082811f03be 0x1df411940138026 0x41639389dc80b3)) (q (w 0x22420d1c4910345 0x25e20efc0031d1a 0x217c1b48e2d10c6 0x81620d8a3883d7) (w 0x7aa108c5210609 0xc53a41eb801e 0x96e189836e8467 0x124a114c5850451))))) (q (q (q (q (w 0x32f414643058e96 0xc860018f508627 0x8c21b7c8390519 0x85c17642318bd2) (w 0xece715828c85db 0xe2229c53b19fd 0x146924039869a 0x2f605e89ba891b)) (q (w 0x16a247c69910e1 0x8040e6405b8b0a 0x78e0f1836a839b 0x23fa061cadf0185) (w 0xd24482436b8692 0x28e28280a28923 0x93a249c09109d5 0x7e4063424f86a6))) (q (q (w 0x37e06f90a2818f 0x121a0f2c34d03c9 0xbd424342f385e6 0xbde17b848685eb) (w 0x121a17fc2ff090d 0xc0c24343018602 0xbae17584868607 0x121a174c2e9090d)) (q (w 0x17c243405d80ba 0x13e027848680bf 0x121a02bc057090d 0x95c243425584aa) (w 0x9d613a848684af 0x1daa13dc27b090d 0xf843d644878d12 0x15f41088474892b)))) (q (q (q (w 0x1296180827a8937 0x19fa260c1091aad 0x415478344c984ba 0x77e0ef8a1289a3) (w 0x9741a244df9c5a 0x100412a8ce289d7 0x4d41e98927068a 0x91c1394401866e)) (q (w 0x41ac26f450d85ee 0x1466044803a8a2f 0xd341de8af10225 0x245c83f8d008227) (w 0x129c2568d6c877b 0x12b61b885c30322 0x27cc3fb829d07e1 0x2da4348839f057a))) (q (q (w 0x29ec1de81690f8e 0x1ec440b815312f2 0x2d40c880150f42 0x171c1b887e3031e) (w 0x52c0a78021122e 0x1f5c09e806f20fe 0xe7c1f589f282d3 0x1f1c0b68b6906ba)) (q (w 0x1f6c3d8881702a6 0x2d40c88015000e 0x171c1b887e3031e 0x52c0a78021122e) (w 0x1f5c09e806f20fe 0xf9c4f9400782d2 0x1c415e80971ab2 0x25e453d83710fee)))))) (q (q (q (q (q (w 0xca404f4071802a 0x1c414e82a307ce 0x1c0d78165095a 0x2d43ca87a10f76) (w 0x171c0c8818f002a 0x41fc0a7814b0042 0x1ec43f1806f122e 0xdc409e88170fae)) (q (w 0x29ec0018a6a800f 0x18dc3068dc6802b 0x11a4475406f8c72 0xbac14a40718006) (w 0x50c759409785ee 0x4a40ae8fd5088e 0x32ca02fc05f0b0a 0x125204fc5cf0836))) (q (q (w 0x9c20a9ca8d0702 0x37e465c415d8c36 0x5a629985771662 0x120c086810906b5) (w 0x5a451e80491b22 0x2ba45d3873313b2 0x205c3eb87e70f62 0x284453d88a7114a)) (q (w 0x2c3454683c706a6 0x245c069837d06e6 0x3744267416d9606 0x6e43028c7d0c6e) (w 0x9c427983c284e3 0x18143e687e50c6e 0x7840a587d710c2 0x1acc213867284e3)))) (q (q (q (w 0xca62998e72853b 0x28a446391331989 0xef61748e4c86b7 0xa605880290159) (w 0x3f4c0af812509bd 0x49602984de815b 0x1d426843c3815a 0xbfc13980b104aa)) (q (w 0x111e03a905487cf 0x49a074c0e909bd 0x4dc1a2412780a6 0x3bdc8b244ad8286) (w 0x3ffa267c5331dc2 0xe3c0af44d186fa 0x56c7b780e88a47 0x137a074c12902be))) (q (q (w 0x33c192452581da 0x3260ba80c8864b 0x133a0bac3710669 0x3ae477044cf8252) (w 0x49e29981268a5b 0x9ec10e82f304a5 0xc3c04b425384ba 0x16ba29acf8d04f6)) (q (w 0x105e1528451082e 0x14de60c8d1703bd 0x145a296c5330a59 0x9a410e454b84ba) (w 0x31740ef426984fa 0x72c0e7816f02e2 0x155612486648397 0x196a2acc25d04f5))))) (q (q (q (q (w 0x3a44486456984ba 0x16260278e528ad7 0x163619f8ac704e9 0x15ca0c0c4d70301) (w 0x6060c085132292 0x2dd226bc24520a9 0x2c0f5458f8602 0x15c0a184a483d7)) (q (w 0xa54122827c8b23 0x137a016c257005a 0x175c006c00d0022 0x8bc21440118bce) (w 0xd9438c80970cda 0x1d3c0f58b111d12 0x186c50741eb8d62 0x165604b871286cb))) (q (q (w 0x59c00e8be50961 0xa520b3c18f0322 0xb413a44b185e6 0x24845f8800c805b) (w 0x17d22cbc5751a0e 0xc0422f840309ae 0x1d417a82ba89af 0x91c33745a9848e)) (q (w 0xad413e45ab8d7e 0x1e8488a42af855e 0x4ae1d4812a8b5b 0x122a1d4c35900d1) (w 0x1504011448b9092 0x3542a080168047 0x7e400988d8802f 0x2b61c780ac81ab)))) (q (q (q (w 0x2bc03b80890151 0x144405440898052 0x2dca044c0890a3a 0x32288c2df008a) (w 0x2c26f451d811a 0x1243d0400b801e 0x25cc3f9400fa036 0x364c086879b0502)) (q (w 0xa643a8894301be 0x844653404981c2 0x150635f85a88503 0x9f22d4c2150d5d) (w 0x2b1c13945af807a 0xbfc7d2433d867a 0xbfc02e827c8b63 0x175e22f834e80bb))) (q (q (w 0x3d9415d84b70a51 0x152a25bc0750162 0x57a294c655110a 0x2cdc05445db824a) (w 0x23bc61488e88bc3 0xc2c19645e791c2 0x1d417a80b08bd3 0x4cc26945ef83fe)) (q (w 0x134e228825f009e 0x4252236c46d0edd 0x221c44545f78dbe 0x4a456845fb873a) (w 0x18160238ff88bfb 0x133a1b4c04f06d1 0x1dc2c444cf8af6 0x7fc304c00d09be)))))))) (q (q (q (q (q (q (w 0x12ac57584568c17 0x10640788dd48c4b 0x10bc22886c109be 0x18c62998adf0ae6) (w 0x133a31ac4c70019 0x3752267c12909d6 0x41ac0c544eba1da 0x192659484de8c77)) (q (w 0x17fc750465195be 0x154c4a488688ccf 0x378423a8035096a 0x10842bb8533088a) (w 0xacc82a40358016 0xbfc1f385b10162 0x6dc05a816a8163 0x415c520416b8372))) (q (q (w 0x50c2b08572836f 0xa8419241b9889a 0x388c7f987eb1aae 0xf4c25642a181be) (w 0x14d483581248567 0x1dfc2c7432584ba 0x55e094815687cf 0x7fc7a3851d015d)) (q (w 0x32210c303015f 0xc0c7a380af0a26 0x1ec36182ba889b 0x11d600583a51e3a) (w 0x10d225ac4ad0c91 0x5bc092451d8e66 0x81e10381a5834a 0x233a29ac82120b9)))) (q (q (q (w 0xbfc2004561826a 0x27dc46589dd0b1f 0x9546ac4649927a 0x1a4e1be83228cdb) (w 0x398234ac5ab1bfd 0x188c88246998016 0x4d4289808d05fa 0x2c4a17ec00b03fe)) (q (w 0x2a3a289cceb22aa 0x1a761a9810b8216 0x183c71a84c104e1 0x16ec16d848b0fe6) (w 0x9c60fc84ff0b86 0x1f441c2cae90709 0x9c2260c811102a 0xb7426083ef09a2))) (q (q (w 0x402138c0e103f2 0x2f7c1fa81a70172 0x1dc0ff83d907eb 0x2f7c23644d18016) (w 0xd1438e830f04aa 0x131c05484d10682 0x1a4a054c00b0916 0x3f8c367880f1676)) (q (w 0x2f3446580a91a1a 0x9c449e81bd026a 0x16e429f855b05ba 0x2a2c50b85c30b76) (w 0x2a60fc80e1027a 0x2a41da84ad0ca1 0x2a3c0018a750216 0x1a742ad843513ba))))) (q (q (q (q (w 0x1b2054c5c51522 0x2c4a036c60d0da6 0x203c36a8b3b0d26 0x20c424583831a1a) (w 0x7e416e806d0217 0x1b4c21d41bd9ed6 0x401c5898e2104e3 0xa543b782970d4a)) (q (w 0x1c74187825517be 0xeec1da8341068a 0x18da21dc00b078a 0x1f5c40a88610182) (w 0x10ec08384830faa 0x13fc0018f6b037a 0x3ef2236c1f901c2 0x122c8838d0d052e))) (q (q (w 0x7e416e806d037a 0x284449c81350876 0x10d407081f908da 0x6f627f855b066e) (w 0x42a14dc60d0535 0x20445d4801705ba 0xa6c6e388310706 0x5e27f85c30b76)) (q (w 0x23ac46185870159 0x39c01140ad8006 0x2b745d48ae90646 0x228c45283e50f62) (w 0x3afc3ec88a71142 0x7ec31780ad0d9a 0x156c19b843503a6 0x4a42b0402391ba)))) (q (q (q (w 0x10d4011801681cf 0x5e46e855b066e 0x74c0fd872f0159 0x16ec2dc80170876) (w 0x156c19b84350b86 0x5e07388dd09fe 0x26a47ea81b91e09 0x3aec7698de71b42)) (q (w 0x12d41ec83d717be 0x1e4c011cbcd03fa 0x39c00b88f11272 0x18ac1f085b9037a) (w 0xcdc05485c30b76 0x2ea420740178016 0xa6c1b988590916 0x34c0cf81e70c6e))) (q (q (w 0x13fc00b8611078e 0x156c21a85c30b76 0x18d200bc3370152 0xa5c3b78b130d86) (w 0xc3c12a829517be 0xf141a083450e3a 0x42e00583b50776 0x11dc0fe81252211)) (q (w 0x10b454341bd8b0e 0xcdc054801707af 0x116c0de9138802f 0x6f623d800306a6) (w 0xdcc14dc29b1f79 0x34c0f38ad506fa 0x170c2dd81bd0c22 0x23742ad8337086a)))))) (q (q (q (q (q (w 0x10ea0dec4ff06a6 0x6f41f183c701ce 0x10d42e185bb0b72 0xd4c46e855b066e) (w 0x4a401140e789fe 0xa6c56a40238016 0x79c1be8373078e 0x8c49c861101a6)) (q (w 0x13fc07388f10f26 0x16ec31583e10b72 0x2a42ad84350b86 0x5c1a988dd066e) (w 0x2a1c33b88ee8047 0x5e00b83530046 0x8e5168cf5151d 0x1ec456e80490905))) (q (q (w 0x218442b88170fae 0x7e407086371c6a 0x39e00b80228093 0x2b5458084f30915) (w 0x122c7498812837b 0x6f4306862d0182 0x27e40018a230d9a 0xb742e185bb1452)) (q (w 0xa6e1a980e103f2 0xb7460280730379 0x1b3434c8a7080e7 0x220c37f86fd0d4a) (w 0x18b4060848b1026 0x24e409a80730c1a 0xa6c67a8a110f26 0x18ac1f085b905ba)))) (q (q (q (w 0xcdc21a85c30b76 0x38407380170ab6 0x42a0dec35303f2 0x24a4085c135179a) (w 0x156c19b843513f2 0x20c4352827087c7 0x205c00383830ee2 0xd4c0fc863710c2)) (q (w 0x1b4453242719422 0x30e459d8da1047a 0x231c1c18297101e 0x13cc28288311626) (w 0x28442ad8337086a 0x122c3b9423d8016 0x8f4138860d0182 0x33d450887931272))) (q (q (w 0x6f41dd83c507c6 0x16ec31583e10b72 0x156c19b84350b86 0x7e407080e7002e) (w 0x33d450841bd86a6 0x18441e380730536 0x3840fc8353037a 0xcdc21a85c30b76)) (q (w 0x6f607380170ab6 0x17e67a805f11e1 0x6f402f832b1451 0x2a1a073c01701ce) (w 0x5c0738a2719ea 0x39e091815e802f 0x57e0fe838f0b0e 0x6f649e88cb11ea))))) (q (q (q (q (w 0x48c2c384770bb5 0xccc547423d83fa 0x1b3468640a98152 0x270c21a89d10916) (w 0x2c4c36a8d0c84e3 0xc138429b8916 0xb7414d900513b2 0xf8432389c300da)) (q (w 0xc4e8427183f2 0x9c41e0872f13b2 0x7f4073427181c2 0x18440f38ad481cf) (w 0x1b3409280e71246 0x23644e8858708ee 0x116c39989d90006 0x16ec2e1827109fe))) (q (q (w 0x8f4491429b8ab6 0xf041e389d911b2 0x2a428e82710536 0x5c2e185bb0ab6) (w 0x1cdc53740a988b6 0x275c543823d8006 0x37a054c0170152 0x44c4078d7915ba)) (q (w 0x122c5899115018e 0x16ec6e388311066 0xdf407082dd0b86 0x8a089c1f90cbe) (w 0x183403940238152 0x3842e185bb0226 0x1d0a089c3c103f2 0x24a2138c9c70e12)))) (q (w 0xa6e47088b902be 0x8c53f873304e1 0xa6200bc0a9002e 0x1132011c8170f62) (w 0x9c601e80a983fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,123709488275657),(3,589411101372937675994863181484364958793753),(5,163),(6,14631420108),(7,3434459057080518056733614853211940116658012166),(8,139103322218702),(9,100609676443681),(10,8053940326),(11,344405636524970086730178915594238870167605),(12,106691098164737344025075717),(13,1207024627612819469),(17,130868618302243909614698516),(18,86441664369572614550798343),(19,212947147625596995554257289220),(20,7674638256168252833927),(22,6862981519125196628020),(24,139103321989303),(25,1117018615965098104),(26,571994192540074015422585962549),(27,9298113876332685008950),(28,3210116310531607601177),(36,144295842370683777344538342913413424078873),(38,8781690634309627207881),(39,9731907719),(40,4624916812542876273318282031956113),(41,10268778631),(42,132506520821961),(43,13490004103),(44,1139543211977056444),(45,532374972757682964120619630737),(46,110513871945873),(47,7933005275836059680792),(48,8191322758109539328135),(49,5030631829196304556706807041998880),(50,5030515472806618623608389731000351),(51,8458131272757476334895087089262644),(52,864774699459485720),(54,314470925711914877905315282969),(55,8276094666464844360088008698380320),(56,16710942744),(57,95043005503189821555879122235817306332295289561677844),(60,477897147109524877472645136524),(62,693272114366997164340728242193),(63,5192910935131920742052522055630902),(64,29233065950162388139804532558261400851117229875208),(67,8486484173537817460935),(68,4868335443787030466444542472159367),(73,9445746394416463192209),(74,74958013042610721375117341),(75,132503634845858),(79,309517654655852341340592898077),(80,1531277205459083284),(81,34155733495837676966182929),(82,69521536649081426923864264),(83,569512871704852527901645709457),(84,8892312515668482334856),(86,75263565195209060816977936),(87,596752993067360545410701729928),(88,4219219099240977364856799338045576),(91,76473450434700800018800841),(94,8338914728396796895379),(95,84931208287541496396652561),(96,3568292113984791155454160513537519604778573856),(97,72544072545535533589348465),(98,633900261816934025358023565432),(99,240180014953567493364711079956),(100,7748474770410060284051),(102,959372834509135924),(104,20771479608897131068781455433684934681),(105,4685909879624235917343),(106,5608247083309310836769),(107,67297846542059583611342566561849425926),(111,1531270604227944453),(113,1121528810581229622),(115,7969961801184122708104),(116,7969961814378463600793),(117,84122639949876),(119,86321663205428),(121,117107988783156),(122,86321931657268),(124,117108257234996),(125,117108525670452),(126,702645114753925173),(128,954846693886672949),(129,3122248622473400868261741403772090590672715801),(130,12214804534),(133,23112448014939985630343872415688148233686002180159),(135,15975443348575775596569),(136,391859901187727385),(137,1416251145350781401837232499652821043607150617),(138,2515298597341651348065471051612188),(141,118209782014004),(143,9150287705672744706081),(144,100617260548231),(146,10268852361),(147,7969961830873352577159),(149,139100503253044),(150,136903627096148),(152,9150296712871999447073),(156,623994323761543545674401349686),(157,250093207855143206098196234260),(159,37782658542155949306093600),(160,633897843965317322347839201425),(161,12282290311),(162,1927573629621936148),(163,38385793097221177249865748),(168,76472860120872193237770402),(169,623996739030503505968629194772),(171,7932924198398115086472),(172,37782510954696409575096352),(174,9150598493086072537208),(175,9187446910048953114769),(179,212523987742980980700956184073507477238047535863595024),(180,626472621212277855036726550648),(181,47525620721578902731620967879989755918),(182,286617280747023084612276932642139142755258430031912985),(186,90169886089268),(188,126035128889805807785943093),(189,12987070831176628543513),(190,257522661590296898781246423072),(191,75868839964450594655633556),(192,5192893616968319584907547135623313),(193,309519165702374330993159348249),(194,38385793119740276307656724),(196,999917328065290387),(197,72544072545535535401590930),(198,51181038190616429812474762027075846164),(201,9445872500154771898583),(202,16644243480),(207,38386973801438484025966623),(208,9335137992516717682876),(209,626459623230327427493937692812),(210,544750442702763470776565923977),(212,1135044011402985664),(219,954848891366023261),(220,67103389843927640761876615),(221,16711352344),(222,75263565078096773975834640),(225,4523522092057984503206996150993036),(227,1157562001754292279),(229,4503165401215386987793049950797944),(230,549703714644382320567417708686),(235,152464114477142015958780081212701322723377),(237,693301736406826584179472515080),(238,792320012116377257676275900445),(239,9798991992),(241,96718751551107552250159121),(242,2576106205723566224386490624090137),(244,279803768465896889575868178452),(245,633901773564567417596147302600),(248,12987016787981905403921),(258,15385039467770274029593),(259,4462662485357867699627536468353172),(261,31133566511757490439618580),(263,8892344059557907259444),(264,123709689569481),(270,11141415048),(276,968387732828315801),(277,12953264180),(279,1139543211977056432),(280,8302034751047588880529),(281,16711139430),(282,127008962437172),(283,16644751446),(284,42540427911505767713341234390186213538),(286,136905304703031),(288,11073994836),(289,1315106069726666756),(290,11611185204),(291,15369347237),(292,15369281588),(293,136903425425432),(294,138555176222816),(295,38385793119739175319576596),(296,1753174),(297,8523422688884007436341),(298,12282355879),(299,11745419399),(300,15503581351),(301,1139516821147476115),(302,15503646887),(303,15503515783),(304,1139516820543406132),(305,1085494518219399334),(306,37783101241484723672686624),(307,42540427928838137373727211241558245496),(308,1035927980860309638),(309,116556756353108),(310,12953460911),(311,4645228938148338070026940874424422),(312,8892312515668482334729),(313,96768164659336),(314,11812520100),(315,562996687027806233),(316,626464763231352861892042875042),(317,11812520072),(318,11812503688),(320,68010194902618253036880031),(322,571993588077150698958384193698),(323,1806001728584532012),(325,954848893110493205),(326,8322211925),(327,139103321989175),(328,9335083949321189236886),(329,125732454690528032190963780),(330,102266259734690),(332,792374714829082662683344633876),(333,616559126706328397427654197264),(334,1085493418573537444),(335,539028372989374369486206884551102074175520),(336,2084424420141660699288849713443125230917396864533950308361),(338,8523368657784918974599),(340,671105071203450965),(342,130869798934401972212989977),(343,15906218120),(344,38387453493361539474243616),(345,968380035038961799),(347,5030594720010932315737876614094897),(355,314466089897960461844319952928),(357,5192923331156076799876430462156920),(358,1116980129031184504),(359,1080990919330218182),(360,102762421323924269040902169),(361,314466089897955954946157699104),(366,19647332230746031970844692),(369,1139542661952872654),(371,127008761372807),(372,11879702673),(373,16174686383),(374,9445602261083559796881),(375,8892344059559652221088),(376,594282856124500891624589729946),(377,12953460909),(378,11879686289),(379,16174686381),(380,2341916595716082732560086597214793787911407724474088652832),(381,136903559995478),(382,72845713664078841734471825),(383,12953460881),(384,16174817457),(385,16174686353),(386,990912328974688415),(387,1121506265894813760),(388,12282388532),(389,12550823988),(390,12013690932),(393,1531271707766267929),(394,999917329071923353),(395,136349643431960),(398,68010268698601747129802897),(399,1029991805052620599113290031121),(400,9187478466036428816584),(402,8892371093251708698777),(404,1013430876867567812),(405,136902620471368),(406,103366039732276),(407,15436529718),(408,97867541938228),(409,16711139383),(410,103365100077108),(412,12885426231),(413,136899399245848),(414,57733181580107307937882248),(423,125906699345972),(424,99136086640974748669124625),(426,13134568225872584286281),(427,1135023664799686749),(429,6653244428708837631189820144926745),(432,1265562078530797588),(433,16644882552),(434,77380144799410672119767247),(436,131951194415241),(437,160950945486684027767822196756),(438,124258908332187),(439,4685909891720541372436),(442,7822239228153448603702),(443,139102583947390),(444,14905446626656480772125),(449,8194885799887981708993058002346016),(450,71285530611127744068086923465058410521),(452,125358352957637),(455,10268844169),(456,440751388853116100960460701748),(457,14020088505352818434077),(458,103916399468596),(459,250089580302831025926841802772),(461,106115557072948),(462,106115556941876),(463,139101174472756),(467,136902083600448),(468,864774699459551289),(469,139100905775156),(471,7084401006900166230069),(472,16912687228),(473,3579091736499086163988),(475,4783682726141453019239735569762428659135881236),(476,1008927826794635420),(478,7674633752569565028492),(479,11806208974138932191257),(481,972878135564640402),(487,12987079838376689000465),(490,869299742987010207),(491,131949919142000),(493,153824413075913878830497384359270262423572),(495,105015575683230),(499,1139543209829179545),(500,126459139055716),(506,2821343751325085681964357781768769993740222517),(507,126456052047974),(512,64986884071754269598146717),(515,972865490711134343),(516,16711598207),(518,262473514794756239832910438404),(520,136352327786560),(521,15436873824),(522,16711942240),(523,38386002172895746663391643459847782535),(527,4612122911575734722585),(528,72845824349033689345302664),(529,16711860310),(530,90170222338100),(532,116561924391109),(533,125358017413317),(536,4612068855185596981273),(537,136903425777748),(538,7181353014),(539,136903559790678),(540,968374536943902772),(542,14362280022),(543,1117019159009239113),(544,1117010915356762232),(545,2039895),(547,58337718276889817516220557),(548,16711360598),(550,72845824132860907231518856),(551,106115355779234),(553,69521425950597087592112275),(554,136904499519588),(555,1035941177416278150),(556,1117009819066105956),(559,869298644213579828),(561,6653180060362701513108527769640968),(563,116556286296088),(564,2039961),(565,15348200029416728010769),(567,126454307217436),(568,864791744037937204),(570,626459624447893605001089753241),(571,1121514518138265747),(575,138555176247420),(577,84627943571747291191779350),(579,42540427933773874762235299084995108889),(580,16913473660),(581,2292174755704676234238833057022001),(582,76473450434696950452895920),(583,277331515718263861816842534956),(584,210469454010727376716709494813),(585,4868347824397788202099940894433415),(586,614066017663774060303509528596),(588,8855477606755704864967),(589,8302016736099055485124),(590,1121528813467656345),(594,132504104517768),(597,126457260597391),(598,118210252169351),(600,869296994543583394),(602,118210252169366),(603,326708294684930341953505692676495208751240),(604,4868332964281059952614886513688712),(605,69219305198682468769243342),(608,6510915955380102107651694827659289),(609,131957302001805),(610,76473450412173454421926028),(612,127008761233591),(615,7933059328379652071577),(617,1040449722094067847),(618,61147003104702867452716371966354128924),(619,9445818439364641046580),(621,9445872508401713119451),(623,1196166),(625,59848580295409935699738759),(628,1878069770600488980),(629,69219120722232883017269396),(632,9445872508401713111253),(636,77380587498735597725696160),(643,2271892346101135253292025345753104),(644,9150598476589773553692),(646,1085493415888863368),(648,153825243599987664419887988331581316194313),(649,4259615213976105121872004117032728697103548447),(650,58337607596433072847077536),(651,118209782268038),(652,62569216823390260020969607),(654,8523702358),(657,972865490711134353),(658,117108257235078),(659,9335137992517186986129),(660,127008962699447),(661,2031671),(662,69521204589672051367919750),(663,1080987069898621072),(664,8412688192242478899252),(666,8215188009580532564283919541280836),(667,534855084593225797074047615096),(670,8080498149338322731155),(672,9335083928977405091985),(673,103364361871412),(677,127008022913158),(678,623994323171112632275012427829),(682,125906363514932),(683,16912449560),(684,127005875372168),(686,240188175866946180767973294100),(687,240188175608732309326825422865),(692,130857387352214),(693,67705601845572966847881236),(708,6493974577307047788679),(709,7969961819875954598036),(710,6973693516461695598754),(711,64986884071745473437999249),(712,1085478024068391047),(713,7933059331129169125523),(714,77380144857966262831497378),(715,9445818456958974992544),(717,9335137992517187469517),(724,8302007697010741805108),(725,139103590695085),(726,3568273057008357710966122218747228185696452612),(727,11812503561),(728,869299194304897169),(729,1004404982089474194),(730,1135031365005623451),(731,9224385467181551575197),(734,4612122919274396745760),(736,1711436583985127484),(742,119688268305299409180672066),(746,117656267980886),(747,1031430429822173236),(748,1139543211641413805),(749,972865490711134354),(751,1139540462795194525),(752,72543592930184670547067016),(755,594280135008082811167705833496),(756,103366643712052),(758,792374714829082662683344609305),(759,7674624744820420255880),(761,37782068079683264107937804),(762,103366375276596),(763,8449563658843757772852),(764,1135030266232471708),(765,8855306436429323575348),(766,968378385771470900),(770,2271810634803806764752606127603721),(772,539804123302110530566368673937),(773,65894058020276614485655697),(778,2555846082063747991168796903096350),(780,131954348261448),(783,37783101291044113534853193),(786,569519521055222926080761659551),(788,16644489270),(792,29963459969165131072445186414820054343057981317193),(797,72544072545535535401590950),(798,14362337366),(800,9335178524913900683425),(801,2031798),(804,532362579718343231259455766544),(808,1080982120821088390),(811,15436906723),(813,1071983717189468310),(814,84627500890423567606513681),(815,25692072022796618007052313),(816,851275997957562420),(818,100616321007668),(819,8227810860157752311837),(821,1589839395522650204),(822,9334921799941246738594),(824,1031432077814431796),(827,16711868569),(835,8302003220902126739618),(837,1153060608063275196),(839,125908443381812),(840,1139514621251829812),(842,626468994951386402452982218909),(845,33854018585804027250196524),(847,72846082535909921343668276),(848,16643981415),(849,131407076245678),(854,126458200227924),(866,1080994217999302828),(867,100617059221556),(878,13503521126143398363185),(879,124807187562548),(880,124805576818740),(881,77380144848943670346776751),(882,74961333785319406343454750),(883,557140118928181498678174949518),(884,131957436039342),(885,1013428127551529110),(887,126457260007496),(888,8892366584155462828206),(889,968361341596360756),(890,4624924244112600568734388862509109),(892,139098758209588),(898,1139516820878950452),(902,104465886666804),(909,100615448412281),(926,9445872497405053116589),(934,131407076188334),(936,93090424349585392206782489),(937,9445872513898734166068),(939,968358592548855860),(942,689132665597231156),(943,126456722808896),(946,549711271832923659125763883158),(948,633901773380059439514267467926),(960,1139534415212847257),(963,990910129816936500),(973,14647012049144898576388),(974,7969961801733610037300),(975,33853833920188962826453008),(976,1823994134176776196),(977,3318039),(979,864795044049289269),(980,1878034033720860692),(981,240188175866946180767973277704),(983,76473819180403598176731188),(984,3547445),(986,139104932864215),(988,3318025),(991,3318029),(992,3481873),(993,3547409),(994,1139534415213011092),(995,212945636025492529259076435972),(996,1153060608666992819),(997,3350807),(1000,3449113),(1002,3514649),(1003,3547417),(1006,3350811),(1007,227799103182078234648912281620),(1008,3514653),(1009,3547421),(1011,3547423),(1012,187475122028636),(1013,3252517),(1015,1769972931565568044),(1016,14352044320389790793794),(1017,1783483730447679532),(1020,1842030525603495980),(1023,100616455241780),(1024,100615381483572),(1035,3547457),(1036,3252551),(1039,2515281263158786803703400460992540),(1040,3318087),(1041,5608481308422950846488),(1044,8855121764102300934165),(1045,103364630306868),(1047,3318109),(1048,14942340130748496445506),(1049,14610298737421724516418),(1050,126458065313876),(1053,1040453574143418569),(1054,9445872497404247441460),(1057,3514709),(1059,37782510914157413711216669),(1062,42540427859498684541034905750920675381),(1064,16644489343),(1065,7084410015748688412725),(1073,16980582641),(1074,14093884491595690663998),(1076,702645114888167477),(1079,4612100396326712680473),(1081,8707894651365021622478),(1087,117110606028852),(1088,864791743836618804),(1089,3481969),(1090,1040455773166428295),(1091,1080950232232017972),(1092,702645114753835061),(1095,7342628389138921070644),(1097,27808430049848174638710804),(1098,38386973855492673059938324),(1109,633883637795498102418650144918),(1110,77379554359460933263442077),(1113,869298643609600052),(1115,14362140758),(1117,999917878961954963),(1134,548888),(1149,9150598491985956544632),(1150,136354878636152),(1170,9335169515514951745656),(1178,569517707998579934007720591494),(1181,1134993975838253151),(1189,1031445275377049801),(1192,9150598490336890331256),(1198,8302025743298712903840),(1203,309519165776233364882236907537),(1206,53174799359225511359639995601284964372),(1210,131957436178623),(1227,12987079838376688607257),(1228,1387144422915022873),(1229,8191327264456335212694),(1235,8707709976289488240677),(1236,1117012568181407864),(1238,1080981019094589574),(1240,37782326334112942036033556),(1241,126458199531606),(1242,122416283436329225825755142),(1243,136902150586440),(1244,131956831412336),(1246,115153910974974218081640473),(1249,1491011),(1271,3481929),(1278,8855301951524279926928),(1281,38387453493345594139607071),(1283,1026930674659663941),(1285,14362787894),(1289,136349240836216),(1290,1878069771674361916),(1296,1387199398966370324),(1328,15436791929),(1331,9298185943824139460677),(1340,968374535534575763),(1342,633901773380077451713015414940),(1343,136351656697976),(1353,5132068674705623946038599567777845),(1356,563009333223923732),(1358,3416421),(1359,34156213174255431426113604),(1360,67132504472680230207845412227055452185),(1363,3416445),(1366,4612172460519766851616),(1371,3383679),(1376,981885336094474395),(1378,96718751334929821528743961),(1379,105016045478050),(1382,1445686270268571668),(1383,1157562001888608320),(1384,104465886789684),(1386,38387453493361538668937248),(1390,3416405),(1391,131955825238167),(1392,34155881083312061513474077),(1393,15347983837391013412896),(1395,15436775508),(1396,3514721),(1398,1121522765481689112),(1399,633901469562017888138926719126),(1401,1878031834496139284),(1403,3449173),(1406,8191327264457543114887),(1407,3579051200253008257049),(1408,314470018906806646048475709472),(1409,4685909879623765975069),(1411,104465886683271),(1413,67101249760377172994998414),(1414,4686035998006323879967),(1417,262470492037476332793191841836),(1418,8523427186985741443222),(1423,968384434159239314),(1427,1153060608667254963),(1431,77380587498732848208527522),(1437,3416373),(1439,9445872508949925167261),(1441,2793781),(1442,3136252768095167610900),(1444,977365239832690760),(1449,12986944727637813633041),(1454,1153060607593250925),(1456,116010759012502),(1457,9335052421375286984858),(1459,864776896871931929),(1461,8892402623948336406704),(1462,9224371956933029240979),(1463,1884281),(1467,13422362679),(1472,37782326334113491791937556),(1473,1711436584387518493),(1474,314474552304843223513531080736),(1477,1445688469493293076),(1481,37782326356634788933599264),(1485,105565331120192),(1486,16711852233),(1490,1013428127954034847),(1492,3449161),(1493,257520848090832965900827885576),(1494,1130507972356915350),(1501,4612122919274463854624),(1502,4612122918174146920480),(1503,136353804714048),(1504,84628386370167902683971601),(1508,34155733486841473699938324),(1509,9187487472685860585624),(1510,1139531116677685405),(1511,100065759715352),(1513,37783101264017566357487648),(1514,1139536614974398665),(1516,16980582593),(1517,154487558414356),(1519,1139514621251829917),(1521,2695449),(1526,16711868629),(1531,37782916796576829731733536),(1533,8892344059559316570269),(1536,436900846605934617),(1538,19647332235249631598215188),(1539,1531274456545533977),(1540,12987016787981905764384),(1542,140754200223957),(1543,37782916652445147639250976),(1545,131953610186864),(1549,15975132587005468377096),(1550,9445602257235269116061),(1552,8191322758108935544991),(1558,69219341839931097863651413),(1559,37782326446708430479990809),(1560,14228070484),(1562,4612122914324849532953),(1563,15385616006044254707804),(1564,549710363957796167558068674705),(1565,208919893876828),(1568,45639163551971814829924372),(1570,106390084321065883868069917),(1574,8412616117598292582454),(1576,14362787926),(1578,227806659411186194648897077268),(1579,66498779238544706425299091),(1583,229254349103124),(1584,68010268680581851062206621),(1586,4612100382582011887636),(1588,10330793705214771929108),(1589,1531279404348022804),(1593,7379400274594278998037),(1596,2629913),(1598,160950945523554989120541605908),(1605,57728606233574892858769428),(1607,1139535514053419196),(1611,959367336615452819),(1616,14363033684),(1619,68010194889103605864071327),(1621,96718677547953526690521113),(1622,4612194980716792684617),(1623,37783101282028116576018457),(1624,1711436585461653564),(1631,954848893111296149),(1632,8523368657785120546951),(1635,1080990919329956006),(1639,16712081633),(1640,105565935476894),(1642,136904298913985),(1645,1013430327178879174),(1647,972895730301067411),(1648,1117010917370028152),(1649,869298643609600157),(1651,16711950537),(1652,562996686692261913),(1654,549710667369995835211026448518),(1655,17614238560735380225243086713983975468),(1658,16711868617),(1661,972869339471618183),(1665,1035942826683719814),(1671,14020088505352482988085),(1673,9335137974922383736992),(1676,5132068668962635871980456785469597),(1677,2576128492272046993798201755557932),(1684,1117003217701371920),(1685,106389641527147772022104089),(1689,84627205701971148200394772),(1691,864796144500588702),(1692,1711436583582310429),(1696,84626873647068122326442006),(1698,8191178623676855869590),(1704,7464498730753579028238997021065296),(1705,954848893111279751),(1707,14647043593583743614985),(1708,1139516821281816738),(1709,74962182484208473156288614),(1710,1531292598487392285),(1714,9298194926832661831741),(1715,9298059818841827450941),(1719,1117003218305491064),(1720,227806659411186194648897060872),(1723,46527199029472871310506186181634629652),(1726,1130522268155822230),(1729,15385039451826012979205),(1731,968380035039117471),(1732,96718751551107551914565649),(1735,8523265057398753345686),(1736,12987079838376621940768),(1737,84627943571735746252578835),(1738,3579091739247865233428),(1739,227806658968459833280643145748),(1744,9150589481488032718968),(1745,626472621212277855036726567032),(1746,5132068672287477158941551637012628),(1747,136354877923448),(1748,9150553444994096554104),(1751,12987016787981436035104),(1753,1013430327178879126),(1754,106390084249001693230407705),(1756,990910129817329812),(1758,1117010915759415416),(1759,2453374650066725551208452731874227051252883464),(1760,999917329072070806),(1763,123314344747336099095494722),(1767,96718234826097957221376017),(1769,1071983720075550921),(1770,990910129817288852),(1772,99135754568056224505602065),(1774,1531274456545304595),(1775,990910129816895557),(1776,1040449725718405270),(1778,7932955736241568268447),(1781,8043748802220925706402),(1784,9445602263833748308143),(1786,279796514173050885457527865361),(1787,74961592143371466979074168),(1788,7969961829224622252167),(1790,9335169515514481582200),(1791,76473265944715673285705885),(1792,9150553435095270621214),(1793,74961370777932934717628536),(1795,8781690634858913194150),(1796,1139547609352544449),(1797,1117012568180719693),(1799,9150670547930928717944),(1800,8412688192243150422164),(1806,38388006895682649101434911),(1807,1126026365982359730),(1808,122408425186410819356295234),(1811,1121517267924459668),(1812,12987070831177568526368),(1816,9445602263833278390417),(1818,240188780329855988082560630792),(1821,1878069770600489028),(1824,68916926151808524284928198),(1827,8191327264457543311495),(1828,8523395679932774629526),(1837,130307430351045),(1838,96716463916146683206115345),(1843,122608969900183),(1844,140754200223897),(1845,4612172460519766360093),(1851,12544222866020157857817),(1858,9335178533710866424028),(1859,139104932864153),(1863,1535760462040702996),(1864,562996687027806228),(1866,12987079847173117173777),(1868,9445818459157528420528),(1871,139104932790465),(1872,4612122919271846379549),(1876,139104932995288),(1877,1711436584052072501),(1880,871584748436961944105837625376),(1885,77380587539282836839481501),(1887,14093884491596093440062),(1888,37782068102217756731244573),(1889,250093207781356229803358027796),(1890,14315015698960621871108),(1891,563003286044024861),(1894,1878056576125411401),(1896,9150287688079015387221),(1907,9445872506201683009693),(1911,76473782525628771802038429),(1913,140754200223945),(1914,314474552304843223513530892319),(1915,972895731106570390),(1916,13023838211936606199833),(1918,237502900961340),(1919,12581062299976127127581),(1921,999917878962176135),(1924,8523395679382683246727),(1925,136905372737751),(1926,14093884489946423107615),(1927,1491065),(1931,1139528917520589001),(1933,1139528917520195737),(1934,58337607564905675761115289),(1936,1153060607593439420),(1939,1134976381840236629),(1940,96718751334932021088870425),(1942,990910679572783251),(1943,8302007728900203028615),(1946,567506885604466773),(1949,16644751480),(1950,1071983719337238694),(1954,62871706577752443885592712),(1955,72845344589573134576918664),(1956,1013398437113085968),(1958,96717644530288698296041501),(1969,16643981367),(1971,8302007697010741919892),(1976,123160269267102),(1980,16644489336),(1987,10330793692020162609172),(1990,968374537145335961),(1991,977398225181523992),(1995,8302034750497363517593),(1999,14362329191),(2006,986407080079646870),(2013,16712081601),(2017,15089914069593136472110),(2020,1040455223679312073),(2021,68010194893611054184792209),(2022,8486204919017993150497),(2023,1585320401457225760),(2024,15436791934),(2026,9150292209824074612856),(2027,2515281262251981731506388558430236),(2030,7969961814378463568008),(2031,9187478468785342161058),(2032,17614238568164229386743457245607403566),(2033,96717644530288698027540505),(2034,13023964321524212211785),(2036,15384967396431199903769),(2037,10367453011131249369113),(2045,462799306878925532512718438117670727499780),(2048,12986944723789791436832),(2051,14905541226988472623148),(2052,1121465584770285632),(2054,12839492374438441771036),(2057,1135030266232430748),(2059,9335137994716411928752),(2061,14905446628856040955950),(2063,869295345343234198),(2064,386605299501656585157741767432309592686596),(2065,9445872502353862172873),(2067,38388006895682650913603616),(2080,12987079838375883300889),(2081,1315106069726666765),(2083,860288145685758111),(2084,9150666049822886010953),(2087,314474552304843221312897015837),(2088,1022421581300023446),(2089,314474552046588804280963293213),(2090,869299743725289634),(2094,6653437518339196800118881595760708),(2098,67128589932964404224782481017440477216),(2101,118209782268051),(2111,9150287705672744869909),(2115,702645113209921557),(2116,66498779337617298539855896),(2118,126456052047926),(2119,131957436039359),(2122,1031448573710500004),(2123,15436529751),(2124,69823399142073764716929186),(2125,76473450434700800018342033),(2142,11363937490076602638361),(2145,41208988833455082176971848249331884052),(2146,126456723136576),(2147,15436611648),(2148,126458870620256),(2150,12987016787981905371153),(2151,1040449723704950919),(2154,9445818463005617758384),(2156,1139547059529613432),(2161,945861151900920934069114224702),(2167,9335169517714511872120),(2168,596756921153919078720158818454),(2175,8301967182756440096913),(2176,9335137989766461898914),(2177,76473819441644813566705826),(2178,549700692145365843807275499662),(2181,9445872513899338244253),(2182,11363464595622852763668),(2184,66497856833787026402918545),(2186,8194885795656482901275589967519776),(2190,1116998264529788953),(2193,2150116177182228783602249391816713),(2194,1265558229099126809),(2197,1139529467276009619),(2200,16913186940),(2201,9150485859658302169097),(2204,126454038781976),(2205,16711950551),(2207,512564606734553706001419346056),(2208,138555177050236),(2209,9445872513898264404125),(2214,12986944719391476154397),(2225,1157564208629350464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722853 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1132169c60d05a5 0x231c49c838f179a 0xf8e0e981fb03ce 0xf9600b88631ef1) (w 0x19740a78271118d 0x1fe4277806e84e3 0x205443082991626 0x1f3c3ea87d71676)) (q (w 0xf1c49c8bcd04e2 0x3845088a7b0776 0xb94156406f86a6 0x38d431b804710c2) (w 0x1fbc71084ef0ffa 0x197c1be901b1626 0x29ec376806f05ba 0x1be1a980e11422))) (q (q (w 0x2b744f782a108c9 0x1f3c3e9842f1676 0x24e409a82710ae2 0x170c2ff86110c5a) (w 0xd4c0708a1114f6 0x2cec85e82ba855b 0x43c43e782f700f6 0xd4c070813504e2)) (q (w 0x2c12e82631352 0x22943eb83848577 0xfbc36e8775114e 0xaec49c84c1070b) (w 0x97413189a90d6e 0x1bb4156872f14e2 0x197c15e8bdf06a6 0xf94547806f078a)))) (q (q (q (w 0x29ec508883110f2 0x16ec2e1801710c6 0x1cbc1c242ad8016 0x2f3449c86110982) (w 0x1bb44188879055a 0xf141a98a1114f6 0x5c4318a8f00de 0xf1416985bb0b86)) (q (w 0x18ac09e859f00de 0x218c5148a8f0a7e 0xab62dd85c3002e 0xaee09483b50969) (w 0x229c16087e702d5 0x9fc36c85131602 0x9fe005832482d7 0x2b52160c61102d5))) (q (q (w 0xb4e30684ef0dae 0x2a3c192c27f1b4d 0xe1600b886307ca 0x55a207c71d0edd) (w 0x3e340a18fd5034a 0x411c5ef86b9081e 0x4a40fe84b507b2 0x15046ff41578016)) (q (w 0x6960058a650d62 0x218c156838511e1 0xf8c47841fd802e 0x2bc46342ad83f2) (w 0x397416b80af9a52 0x3f0c3d4880f07e2 0x170c2dd8dc71626 0xd4c0708a1114f6))))) (q (q (q (q (w 0x17bc87843859c1e 0x13d412e8d29118e 0x2184397863714e2 0x137a1ecc00b0c1a) (w 0x4641f1c1430166 0x401c0108de50f46 0x8c0a78483081e 0x1adc1ec87d7000e)) (q (w 0x383c1c284c71352 0xf1449c8135179a 0x156c1da83bb078e 0x2a3c19b8a1114f6) (w 0x7f402f835301c2 0x5c2dc8863055a 0x3f0c602442d87ca 0x1b2c56a443b9b8e))) (q (q (w 0xb5c172871109ea 0xf6435b881707de 0x4d45e68e0f1352 0x183426382ad0dda) (w 0xb9450143d9951e 0x24e402484cd09ea 0xdf43f787fd07b2 0x1bb421d860d180a)) (q (w 0x116c5478a1114f6 0xd4c070842d05ba 0x218c15681fd00be 0x3012172c3e5002e) (w 0xb6405743d986a6 0x11e2057ce0f05ae 0x2cc2a38419163e 0x53c01e80210232)))) (q (q (q (w 0x203c4088add0fa2 0x383c0578fe3018e 0xab42ad81ad179a 0x31e005835301c2) (w 0x280c12e86cb1e79 0x1240b581d714e2 0x1f2c06389390c22 0x16ec0c38dc70fba)) (q (w 0x284453d86ed0b86 0xb7422d8a8f066e 0x17c1a980e1055a 0x24e45e680ae8093) (w 0x231c0d280af82da 0x2b543ba8b0109ea 0x2f7c024860d0db6 0xd4c21682e5057a))) (q (q (w 0x2a3c15681fd00be 0x5c2dc886307ca 0x3f8406940178016 0xaec538893905a6) (w 0x1bc478827f02ae 0x284453d85c30b76 0x3de454785b9055a 0x5ac3ee8dc680df)) (q (w 0x29c449c82d30c22 0x61c478827f02ae 0x284453d85c30b76 0xf1414185b9055a) (w 0x31e7bc8a8f00de 0x1dbc6ff87190b55 0x2c5ef8a650d62 0x1ec4d38af282af)))))) (q (q (q (q (q (w 0x26a417b86b90f9e 0x4d45e690f104e2 0x2c070825d04c6 0x229c22e8c1a82d7) (w 0x2b141618f0d15aa 0x5ac49c86110982 0x284453d80c701c2 0x3de454783c5055a)) (q (w 0x55c3448a7117be 0x5c2dc806f057a 0x9fc47840c78016 0x1a2453880c706a6) (w 0x3de403782bd02ae 0x1e7a037c0170b72 0x301458084f506fa 0x10ec30686d715aa))) (q (q (w 0x108446340c785ba 0x37920b5ce0f1a52 0x120c20787c707c6 0xfc02187d7000e) (w 0x13d431b8e3510c2 0x18344d486b702d6 0x24e45e68385098e 0x156c1da83bb078e)) (q (w 0xcdc2dc82ad1422 0x17c1a980e1151e 0x1e0378a291ef2 0x1a5c6028fc310d9) (w 0x284453d8007018e 0x2a3c00b82ad0dda 0x3de402f835301c2 0x2c02003c06f1452)))) (q (q (q (w 0x183436d8775015e 0xaf41e2804902ae 0x17c5478353000e 0xab40378a291ef2) (w 0x2eb488540078b72 0x2f344ec89a9026a 0x18c30889390e66 0x12631583e10f26)) (q (w 0x2f345d6910b1351 0xf1c4ec8939026a 0x1b2c84780490782 0x96433f867d0896) (w 0x16e454787931d76 0x412432a862b07c2 0x2a1c00b8a29087e 0x3aea024c00b000e))) (q (q (w 0x12e2037c00b0f26 0xb5446388f1071e 0x7ec0fc844b0592 0x12433f867d03a6) (w 0x10fc32a806f04b2 0xf842dc8a292092 0x1c54380170c56 0x2f7c5ae86fa8093)) (q (w 0x204c15e86d51106 0x18b4060843b0916 0x16e403982dd0c1a 0x2be00585c30b76) (w 0x36843b28723068d 0x2f3475d902304aa 0x1322063c00b026a 0x29c4222825d20a2))))) (q (q (q (q (w 0x4d40638a650d0a 0x2bc1da83c71272 0x276402f80e106a6 0x16e454787930e66) (w 0x29ec00b862b07c2 0x1240038a871422 0x2f3411485e080bf 0x24e4166805b0b0a)) (q (w 0x79c69488c711e2 0x12402f81fb03f2 0x29d2003c00b000e 0x8f4024ca2d0d1a) (w 0x44c576405b8006 0xd24001868d14d6 0x16e399805a80bf 0x275c4e3868d13a1))) (q (q (w 0x1a5202dc00300b6 0x24dc68c87190eb6 0x1f747e182bd0582 0xb4c16e83d91b8e) (w 0x170c2dd81870b72 0xd4c5068337086a 0x42c49b40af8016 0x1a2453180af078e)) (q (w 0x289c545882911de 0x16ec2dc8a0d14de 0x156c19b84350b86 0x1f44150814e815f) (w 0x203c4088b3b15ba 0x16ec03980c107b2 0xd4c07084350b86 0xf1c085893280e7)))) (q (q (q (w 0x1a3450288eb00e6 0x10d42e185bb0b72 0x124377855b066e 0x16c33b873f015e) (w 0x5c00388630006 0x24da024c00719ea 0x16e47788c502be 0x1a3402f80ad13a1)) (q (w 0xa6a02fc8dd0006 0x6f402d805f19ea 0x74c0fd81f903ce 0x5c00388630092) (w 0x4d414b90f0800f 0x34c1f58939200e 0xb1a00bc00b14f6 0x5c1be8fc3200e))) (q (q (w 0x205c3978a7104ba 0x213c417863710c2 0x182a00bc60d09de 0x12664b830305fa) (w 0x231c89985011b7d 0xb0c34d405b9452 0x67c56a837d06e6 0x24e430883c701a6)) (q (w 0x177c38382ca80bf 0x11f41b88e0f0a16 0x35bc58f89d9030a 0x36e40b48f2d0196) (w 0x1ce0058a8f0aee 0x3f5c2e9801713b1 0x5e5088a7b0e66 0x98c4d48bcd00bd))))))) (q (q (q (q (q (q (w 0x27643508a7104ba 0x120424f84f71ec6 0x28a454786ed06a6 0x3c6c47881f900e6) (w 0x17e2dc8007147a 0x2a4c8818cd11759 0x2a3c1f081ad01a6 0x1c6477740ad8016)) (q (w 0x43c426f828905ce 0x33840568939192e 0x97413189a90d6e 0x1ccc4ec86a114e2) (w 0x28a402f80170b42 0x1d3c2dc8a8f00e6 0x23c41a981f9030e 0x2c0038a3d1e36))) (q (q (w 0x6d408487a0802f 0x961a99115004a 0x34c5d485352035 0x18c49c88590daa) (w 0x156c2ff8da11f9e 0x127c54384ff14f6 0x20845d4905c80bf 0x34c820906510b2)) (q (w 0x13fc1a981f90c22 0x1ce24c8c2080c7 0x17c0318939179a 0x1b47eb849f0952) (w 0x284453d81870ab6 0x19d451481f90a66 0x3c6c4788a871b4e 0x16a02fc74f147a)))) (q (q (q (w 0x3f5c26f860d09a6 0x61c3a785b9093e 0x3c6c4788a1114f6 0x36840394063947a) (w 0x24e45e68c9700c6 0x3d8c4ec805f078e 0xd4c0fc85331b4e 0x1c51e8f1b11e2)) (q (w 0x189a02fca8f002e 0x13c318803b09ce 0x26b409b845109a6 0x417412e84191baa) (w 0xe0c399882113b2 0x216453888171752 0x18dc02d872f10c2 0x17c24285a10c06))) (q (q (w 0x16e42ad8a2909fe 0xd4c0fc8a7b0c56 0x1c51e8f1b11e2 0x17e5478017150e) (w 0x2d8a031c16914fd 0x154c27581770ac6 0x112c22889ad03be 0x195403782590cfe)) (q (w 0x28a402f9049087e 0x5c5438a8f00c6 0xf842dc8a3d0a66 0x290200bc0070c56) (w 0x2fb4003805f84d6 0xedc40a4007802e 0xd0200bc1f303ba 0x1b61888c05076a))))) (q (q (q (q (w 0x1b2037c04f09c5 0x3792036c91706fe 0x137a039c25d1916 0x159402d806f00da) (w 0x24e40f985ff0ac6 0xd4c00b89d91606 0x28a42ad8f8f01b2 0x29ec508837f151e)) (q (w 0x9541a3406d922e 0xa5c560836d052a 0xf641da900703a2 0x3640f9837f0cae) (w 0x2c0c49c89d9026a 0x131c4188497122e 0x1be0058a7b1422 0xc0c17b822d2209))) (q (q (w 0x1ac438840ad8016 0x115c68184e100de 0x24e44ec8c210956 0x1892037c9171606) (w 0xf6405583b5045a 0xf841c4842b097e 0x24e40f9837f0c56 0x12ac48b80d91606)) (q (w 0xc141d7876e8157 0x1ac4275850d0e8e 0x50c0178dd50156 0x2b4037888900c2) (w 0x308409a862b0956 0x3641a9801713b2 0x28441bf83e11452 0x2c0c49c853314f6)))) (q (q (q (w 0x3792037c917151e 0x30141da84df0622 0x401c1ec40ab86a6 0xc440ef40ad9c42) (w 0x30141da8de5015f 0x1b4037825d1e12 0x3641a9801713b2 0x29ec2ad8f8f0af6)) (q (w 0x14cc0f9837f1422 0x245c5478b031272 0x7047ee406d9452 0x31e0c289d9099e) (w 0x31c6fb818513b1 0x7cc1bf80ed024a 0x32c58189390a66 0x14b412e80aa818f))) (q (q (w 0x22241a9801713b2 0x36f406580c711e2 0x29ec514806d0aa6 0x14cc0f9837f1422) (w 0x245c5478b031272 0x368413c8e0280db 0x1b42bb80ab9e2e 0x245c5478b031272)) (q (w 0x1ec44cc406d8016 0x1efc05a90208217 0x8c1c1814b01ae 0x11440b87d70fc6) (w 0x18dc71a88610082 0xdfc06c8df503e6 0x302089c4ff06a6 0xd4c51481131716)))))) (q (q (q (q (q (w 0x156c7c7857701b2 0x7cc1bf8a1114f6 0xa946d34157947a 0x57e29980ed03be) (w 0x5c2ff8df713b1 0x284453d8a290226 0x380a089c35306fe 0x3c5c278816d9bd6)) (q (w 0x57c47881130066 0x24e40ab85530196 0x2a1c5478b030f26 0x245c31583e100da) (w 0x1b60058a3d0a66 0x97426487211bc9 0x1a246028a71076a 0x1c84823834082af))) (q (q (w 0x299414e8873048e 0x188431186b702ae 0x3e3c1a98da10ac6 0x4d42bb8a290ab6) (w 0xf1417c41578016 0x42c6028861114e 0x9748788297015a 0x276409a815700de)) (q (w 0x3641a98a29002e 0x156c7c785770af6 0x7cc1bf8a1114f6 0x2a3c58189390dda) (w 0x2bf2037c00b122e 0x31c0ef8f171b42 0x2b6581893901da 0x5c4ec80731269)))) (q (q (q (w 0xdfc5088a7b1452 0x2c0c49c853303e6 0x222405d80ab06a6 0x32c05688f101fa) (w 0x24e403785531b7a 0x14cc48b8a8f1606 0x974426406f8016 0x24e44ec8dbd208e)) (q (w 0x2a3c3c98b03002e 0x10fc82486550b56 0x15dc06c83531452 0x18ac1f0855b1f1e) (w 0x245c1bf8a1114f6 0x28a2039c00b150e 0x29c421f868508b2 0x3b415281de8157))) (q (q (w 0x44c54740ad8a66 0x2b447888691bc2 0x1cc2a980cb0156 0x14cc036806f150e) (w 0x171c2e485bf147a 0x1b600385b9122e 0x6dc00185c708dd 0x1b400381b704d6)) (q (w 0x3432b80bc80df 0x14b477b8f171296 0x14cc434888901fa 0x15e4713867700e7) (w 0x1c036800300de 0x3dc84440078b72 0x1b6299855b11e2 0x44cc71a80cb1ba9))))) (q (q (q (q (w 0x1c5c27684b30a3e 0x1be2ff8da10d76 0xbdc0378f0903bd 0x97464b813521e2) (w 0x7e41a9873313b2 0x24e42998da700da 0x77a037c00b161a 0x27646fc80bb992e)) (q (w 0x24e403785770e66 0x16e45478b0d0f1e 0x172c48b862b07c2 0x2a342e28a3d0a66) (w 0x34c54740bd800e 0x134c0ef40c78702 0x28e2ff80a3118e 0x14cc0518f0909bd))) (q (q (w 0x1ccc4ec8da7192e 0xd4c0638939151e 0x2a1c51e838100da 0x17142e58917017a) (w 0x1b600385b9151a 0x28e03685c50259 0x1b40518bed04d5 0xc3c1a040a38b8a)) (q (w 0x2f60059047052a 0x1c03680a30911 0x1b67858a30800f 0x28e1a980bf00f9) (w 0x137a05fc3ad0a81 0x7fc0d3858902de 0x31e03a82f5075a 0x93a076c0070829)))) (q (q (q (w 0xf1c32f410b81c2 0x3b689d80ec8227 0x165a096c7b50499 0x1f140d0877d0336) (w 0x55c0c58a7e82af 0x28f42ba85332256 0x369c00380ed14b2 0x154a0afc0ed151e)) (q (w 0x4c41e38c050196 0xd4c2dc8ba51272 0x14cc2ba838111e2 0x1c0768a59147a) (w 0x3b40af8a8d14fe 0xc7a0afc0ed151e 0x43545328a29040a 0xe6446380971d32))) (q (q (w 0x2cfc35b851b0126 0xd4c0c983651352 0x31a2049c00b0efa 0x18740ae8f470262) (w 0x231c29382190606 0x23c4070835300fa 0x299420d912502ef 0x24c2be8a2903d6)) (q (w 0x66e29f88f10efa 0x3624040813513b1 0x1f4c3ea87c1102a 0x7d4170807d0103) (w 0x254451488c72266 0x2f3432584ed0422 0x67e1a9861d0406 0x229c16b87d71aed)))))))) (q (q (q (q (q (q (q (w 0x1dc2ff8ebf1602 0x2944a889a90c96 0x28c46382191f96 0xd4c33a86cd0d1a) (w 0x2c52052ca2901c2 0x103c66382cf1cce 0x68612e86bd0caa 0x8fc40b87e70049)) (q (w 0x106c6358b45108a 0x17442d281a114ca 0x127c1b89065105e 0x17fc30d815d180a) (w 0x29ec0038a590b72 0x1d3c07083531422 0x276451483c7150e 0x77a012c0ed0e66))) (q (q (w 0xf6a0d0c655110a 0x336c6d9842f020e 0x8c4325800d09da 0x2f8c1a841a58432) (w 0x6920dac35300fa 0x6d446382191f96 0x68453290490836 0x29453880251176)) (q (w 0x61c514873313b2 0xf1c09880e106a6 0x66c543819f1272 0x1c52c88f102be) (w 0x3d12052c0ed0b72 0xb8469488c70432 0x574580821105ae 0x1bea0d2c5ff0c2e)))) (q (q (q (w 0x220c40f84a3095e 0x2c0440985a30c26 0xc7446382e1158a 0x29ec52c85b9034a) (w 0x6d61e381871422 0x57412c8bdf191d 0x134340849b1ba6 0x1b3453884451f92)) (q (w 0x4c405281b50d96 0x23c41a9819f1272 0x57c0cd8a870e9e 0x3b42dc800714b2) (w 0x1b9c26f404d8016 0x23424980a59b7a 0xef41fa41b58432 0x25440da800d00ee))) (q (q (w 0x6d60058219179a 0x22610c808903bd 0x2c04409888309a9 0x2220dec3c7158a) (w 0x3b46d3408986d2 0x29630e80a483a3 0x5c41b485ef0529 0x3403b81a702de)) (q (w 0x294045808d17be 0x2f3410184d312a2 0x140c040408b8016 0x44cc0fa82e100fa) (w 0x1874101808b118e 0x2065148a8706a6 0xba417a86c51bfd 0x112c0c480890342))))) (q (q (q (q (w 0x68a045c00b1352 0x22c83580770202 0x52a045c21904ba 0x20946c187d70f36) (w 0x2074806905d105a 0xa1c3f787f31096 0x4541a982df05b6 0x2cec0078fe8811b)) (q (w 0x203c36a810d0212 0x23456281bd18fa 0x68453290490836 0x156c2d0874716da) (w 0x28a43a78a1114f6 0xb740c380250cea 0x2a1c0708353078e 0x4c449c873313b2))) (q (q (w 0x1342be81d10102 0x1c52c88f10336 0x3e076815f0b72 0xb8403e8c791589) (w 0x2764007808b118e 0x24e40988733004a 0x15f451481d10102 0x16e40cd8a87009a)) (q (w 0xd4c0c3800714b2 0x3b4478815f0a7e 0x962908ca6801f 0xd4c4638feb00f9) (w 0x152a026ca290702 0x9402681d109a6 0x16e40038a590406 0x23c40af800f151a)))) (q (q (q (w 0x12540768a7f01da 0x57c1c088f101c2 0x136076800f151a 0x16dc12387192129) (w 0x27644a88c390a72 0x37d45328733118e 0x3143278a290306 0x29642dc861d0406)) (q (w 0x38429f8353000e 0x2a341c088f102be 0x3c026878d150e 0x13600583e101da) (w 0x13449c81310225 0x57c0078a8d0702 0x53a007c0ed11e2 0xfac1f8814b0a22))) (q (q (w 0x2a3a026c80f0f9e 0x29fa007c0ed001e 0x146c0ae408b862a 0x2363be82670c9a) (w 0x160410a80e914fd 0x3b4007800714b2 0x214a007c0ed151e 0x93c49c40a599a2)) (q (w 0xdfc30e8a8f01d3 0x44e48b88f101b2 0x1ccc51e8ba513b1 0x245c0038a590b9e) (w 0x3208ac0ed001e 0x1df42cd819306ca 0x2a3c08a815282bf 0x23c406c815f151a)))))) (q (q (q (q (q (w 0x29640078113122e 0x4562dc80ed000e 0xdfc7f4880f1e51 0x426c49c8a8f06a6) (w 0x3fa43e7807d118e 0x28f451485cf151a 0xdfc08a85750afa 0x44c48b88f106a6)) (q (w 0x3b40038a59001e 0x21a42a941158b72 0x2e940a389d882a7 0x245c47880d9023e) (w 0x25448618a2882df 0x28a20c1c64b0502 0x20443e8807d1b52 0x60c10688c71b9e))) (q (q (w 0x276409a85711b66 0xdfc0b78a3d030a 0x23c406c8353023e 0x3a40b7c113122e) (w 0x245c47880d906fe 0x16e40038a59001e 0x60e0768115150e 0x2140cdc45303bd)) (q (w 0x30141da81cf21fe 0x276409a8a59041a 0x2c5466341a3830a 0x9740d086550622) (w 0x4d42be8a650346 0xdfc52c818513b2 0xd4c1cb41a3922e 0x68c07441bd81b2)))) (q (q (q (w 0x28a46fa88c7037a 0x60c2ba857d147a 0x3641a9811f06fe 0x3c089891711e2) (w 0x454543800714b2 0x3a60768a8f01da 0x2b43a486a30b29 0x1df451e87c51d0a)) (q (w 0x1adc046863f0c36 0x2c2c0815f02ba 0x1c4c16b8490822b 0x60e1a086a313b2) (w 0x19e42488f8d13b1 0x60c38b870f05ae 0x60e35b8b270ed2 0x60c0d1c12914fd))) (q (q (w 0xf1c3d380a5022a 0x74c31f893900b2 0x1df430d861d02ba 0x245c1f0815f011a) (w 0x87c291408d8b02 0x4944fe8272814b 0xc9c1a2906b0476 0x203c5388b3b04ba)) (q (w 0x29446381e30e5e 0xf840d1818513b2 0x764543858106fe 0x28f2052c61d1272) (w 0x39606580e50f8a 0x266c08ac25d1b4d 0x16041bf818513b2 0x231c6d989508307))))) (q (q (q (q (w 0x60c0e981ef0c96 0x23407280a50346 0x160400789170b72 0x1c0768a5901d2) (w 0x1ccc19289d8811b 0x2b8a052c0ed01d2 0x2b45328a15056e 0xf1c3978a7104de)) (q (w 0x185c30e893903b2 0x14cc2c0837f0c36 0x28f4052808b150e 0x245c0468a8d0b9e) (w 0x3b452c80e9001e 0x1e0768a8f000e 0x1f3c41284630291 0x18dc1028856801f))) (q (q (w 0x2f641d3408b89fe 0x804455408d800e 0x29600583d3026a 0x2b653985c51469) (w 0x6aa072c0030e5e 0x1d41b481a70172 0x16c482a8247096e 0x2e6005821705fe)) (q (w 0x2345f680e52191 0x1d3c804408d8006 0x3c9c52040e5800e 0x2340728bed01d3) (w 0x1ca046c08d14ba 0x15dc6dc85512132 0x37c2039c00b0a66 0x3aec53f80e584da)))) (q (q (q (w 0x3b600589f3074a 0x74c824861100b5 0x13e41768a291272 0xe940b48d870472) (w 0x2c8a1871d1dce 0x27cc2dc80ed14fe 0x433c4d640ed800e 0x3aec397817f14e2)) (q (w 0x27640b480e50472 0x450c38e80ed0696 0x27cc1d285b91dce 0x1942076c00b000e) (w 0x41aa0bfc3d30566 0x2ac0c1c1a104ba 0x5fc49c861100b6 0x296405c88c703ee))) (q (q (w 0x6160198a87074a 0x18340308e0b1fad 0x284453d85ff0c06 0x1822030c5330a7e) (w 0x29fa0d1c3d5227e 0x458c4f985b9030a 0x61652c800701da 0x12b40d083b521c5)) (q (w 0x2eaa0d0ca870012 0x41ac20c825d0156 0x6844d684df1baa 0x18448208855156e) (w 0x231c899893903ee 0xd2c4ec80b902fe 0xcc51484ff030a 0x2a1c4f983a50b72))))))) (q (q (q (q (q (q (w 0x1c52c80ed22c6 0x26b438e8da48157 0x8041d282b31b0e 0xda406381a28173) (w 0xe9462b8bcd05fe 0x16a0c2c00b0402 0x614463806103ee 0x1d3c52c85b90266)) (q (w 0x28a48248bcd030e 0xe941008c5709be 0x3c5c0b640618b72 0x2c5e680610aee) (w 0x69c83585b280c3 0x29c403a825d0c62 0x16c43979055079a 0x85c5d4873313b2))) (q (q (w 0x4124820805b10b2 0x2a1c1d28a2909fe 0x2c49c81e10c22 0x27cc2dc806100c6) (w 0x1c52c80ed22c6 0x70c31840618156 0xfec2078a710572 0xd0c3979055079a)) (q (w 0x240a18137095a 0x5a45148a87074a 0x85c02840098016 0x375420c8bab2266) (w 0x21645d48009135a 0x4124820861103c2 0x2e4514893909fe 0x1841a589d902d2)))) (q (q (q (w 0x3b48b18a870156 0x27cc52c85b9074a 0x6343f94051800e 0xf2c1e481af06f2) (w 0x4243cd80d7053e 0x38d46a080450082 0x1f5c30880d903da 0x410443087e30f62)) (q (w 0x60c6d3406189fe 0x1d639989d900c7 0x2ae399817f13b1 0x276403980611451) (w 0x16e405589390e66 0x284453d800713e6 0x14448b85bf0b92 0x23452c8a8711e2))) (q (q (w 0x26a412e8e0680c3 0x1bdc39e8a710d96 0x1d2435282950e5e 0x1db43b8868b01ca) (w 0x216c4418a8709b6 0x3542055c00b2082 0x1c8420785670d4a 0x103a05cc33f068a)) (q (w 0x3f41a18dd51cb6 0x35e835807315be 0x8ec0838f8704e5 0xe8c193826d1b1e) (w 0x29c406b83711ab2 0x1f5c3d881150e5e 0x5fc49c904110c2 0x27640398a2909fe))))) (q (q (q (q (w 0x16e454380610696 0x29640f6800713e6 0x1d4028891701b2 0x186005808d11e2) (w 0x9541b88c410689 0x1ccc4ec905501ca 0x245c06c8a5903da 0x17648b188f100a2)) (q (w 0x27cc2dc80612202 0x1460058007011a 0x954256906b03bd 0x1441a589d920aa) (w 0x16e403085d92202 0x234478800713e6 0x1460468a8f0016 0x1dba030c08d00e9))) (q (q (w 0x1ce3a4817105e2 0x10040398d450961 0x184449c8201026a 0x35e00583a50bfe) (w 0x369a076c4ff0275 0x38471a803d04a6 0x85c05840fd947a 0x13b428288c71a52)) (q (w 0x28f40458a2901fa 0x22e0058a65150e 0x7dc49c858f118d 0x35c04581d303c2) (w 0xe942dc873313b2 0x296451e85c7122e 0x2a1a045c00713e6 0x113a058ca6501da)))) (q (q (q (w 0xe94100840100e6 0x41ac6b740738016 0x369c076c25d04a6 0x2c409bca2901fb) (w 0x24e40f089d901c2 0xd2c4ec80d700e6 0x23c42dc80610116 0x14451e85c7122e)) (q (w 0x1c04689f314b2 0xc04399807e80c3 0x458c00585d9074a 0x171c48b85b900c2) (w 0x27cc52c8051147a 0x2345478007011a 0x1ccc05289d880a3 0x1c4f986111272))) (q (q (w 0x137a030c5cb122e 0x16a039c655110a 0x1cc0768a292092 0x1cbc538825d20d6) (w 0x294176893903c2 0x16e4030873313b2 0x171451e800713e6 0x16e00585cb122e)) (q (w 0x28a418c90490cc5 0x299407686a71962 0x2a9c12e906b00e6 0x1cbc42b8a71153a) (w 0xbb449c88c71d2a 0x16c1a589d9014a 0x172c48b800713e6 0x1e2c546800b150e)))))) (q (q (q (q (q (w 0x23452c805111e2 0x8042008a7e80b7 0x1c4f986111272 0x1002030c5cb122e) (w 0xbc25240738402 0x21c388402f8286 0x14f412e84270e9a 0x37542da82550cd2)) (q (w 0x3c4188906b14f2 0xc04299802f03be 0x9d4123905480ff 0x21e0058143095a) (w 0x19a427284d90e21 0x14f46ea85b51352 0x77c078831114f2 0x1fc2b98f71010e))) (q (q (w 0x1cc299803319c2 0xbc2b9407f8602 0x27642998ce109be 0x85c888402f8e66) (w 0x1cbc6ad40878742 0x231c2808ad50d96 0x16cc2a88563010e 0xed482a83cd0e42)) (q (w 0x10ac0a184ad0686 0x14cc5148ce109be 0x2764039893903c2 0x2c01783010e66) (w 0x21c2c884de810f 0x2764039802f1ee2 0xbe1808a590e66 0x1fc017811520d5)))) (q (q (q (w 0x18451e873313b2 0x1c4f985b90602 0x2a342e285cb122e 0x14f46f5402f94b2) (w 0x23c4017805a80c3 0x234547808d00a2 0xa3c01889d8805f 0x14cc6fb8a7e8063)) (q (w 0x245c2e78a3d0aea 0x1c4f98031151a 0x186c25d4051805e 0x43c44d405b8c2e) (w 0x16e402d8a651962 0x2a342e78a3d071a 0x14400389f30062 0x2a1c017891711e2))) (q (q (w 0x1fe78189ac80a3 0x37da043cba514fd 0x18ea045c5750a66 0x27643978a7104ba) (w 0x23629985750e66 0x4152052c075151d 0x2243288189014e 0xbfc10d84970372)) (q (w 0x111c01440898016 0xa600582ff095a 0x13b483580a789be 0x1cbc538905d04ba) (w 0xd442e688c71032 0x106c0bc88250526 0x2994353855b2092 0x2a1c51e873313b2))))) (q (q (q (q (w 0x1c4f98a7b1422 0x29439989d9026e 0x2a3c028808d0436 0x27cc0188a8d11e2) (w 0x137a028c02f000e 0x454538906b1982 0x173c51e85750e5e 0x2a345478917014b)) (q (w 0xbc00389f30062 0x23c4028834b13b2 0xa4044819a8163 0x2a3a014c21b0c96) (w 0x2a7a031c9d900c6 0x29c401486cd09da 0x2a1c0188a8d0d4e 0x1914053402999c2))) (q (q (w 0xa412e8e4920d6 0xd4446382ed19c2 0x412420d8179104a 0x22c51e821b08b6) (w 0xc45468a650b72 0x2c543800713e6 0x26a46d48cda8053 0x28a42be895d18c2)) (q (w 0x2a3c2dc80630052 0x1c4f9821b13b2 0x1ec08080788053 0x33840618d8f0aea) (w 0x1cbc538825d20d6 0x23c41a589d9150e 0x18740ae800b0436 0x1441a580b10052)))) (q (q (q (w 0x1c4f988f1151e 0x22246764029805e 0x2c299855302a6 0x173c51e857506ca) (w 0xc454685b9122e 0x1c4f9802f0f12 0x2c5fd40518052 0x14403cca7f00c7)) (q (w 0xa400389f3005e 0xca2028ca8f08b6 0x173c51e8717097a 0xc454685b9122e) (w 0x1c4f983010f12 0xa4028815d0a36 0xa45478079005e 0x146017800713e6))) (q (q (w 0x28f432985cf0a11 0x16e4002857d0a42 0x1e63c48031151a 0xa403c80511451) (w 0xa6017800713e6 0x1c863802f19aa 0x1492014c0290006 0x3e3c844802f824e)) (q (w 0x4f42ad8a3d0a66 0x2a3c2948a7e80a3 0xbcc1fc81ca80f3 0x84c249800d08ea) (w 0x1ee0058bcd0246 0x11d4179826d1bfd 0x1622044c00b0d7a 0x14bc58581cd0332))))))))) (q (q (q (q (q (q (q (w 0x36844d4807b09ba 0x84c1d284f90112 0x2c7ea8bcd0246 0x37fc35e8da080f7) (w 0x3c741ea826d0396 0x48c103807b048e 0x171c48b8213074a 0x27cc52c85b900a2)) (q (w 0x1ee0058029000e 0x19649c873300c9 0x144547807900f6 0x1c4f985b9151a) (w 0xa42ad8b490b0a 0x130c0e281a680f3 0x1c6438f876f1e12 0x24404786e90d06))) (q (q (w 0x55412f84510076 0x16e409182071faa 0x1c4f98213074a 0x171c48b80650052) (w 0x1c4f985b900a2 0x2a3c014855b1692 0x2964546807906c6 0x162c0298fd48077)) (q (w 0x97c20b406581ce 0x14e7ea844100a6 0x14c03cc44102b5 0xec0328a8f1b4e) (w 0x1442e389170426 0x1c4f980290b72 0x3b44028403b94b2 0x2a3401d85b907ce)))) (q (q (q (w 0x296400389f30052 0x56c08e81248077 0x14e014816100a3 0x245c7c780f70426) (w 0xec2e285cb147a 0xa409e855b14b2 0xba01dc00713e6 0x1104203402f8b02)) (q (w 0x28f42e789171faa 0x8842c08053005e 0xa401d8781151a 0xa4234800713e6) (w 0xa63978070800f 0xfec1a280b902a5 0x8ec19383710156 0x89c17f836904e6))) (q (q (w 0x412427f906b01b2 0x216c44188610f62 0x28f40bf89390a66 0x299442b8add05a2) (w 0x28a4604825d151e 0x7b4003818301da 0x276454388f1122e 0x19ea017ca591ec6)) (q (w 0xd0c1a2872112ea 0x52421781070ae6 0x4124543913306b6 0x103c1a1403b9452) (w 0xdc428a82b519c2 0xda4139823b064e 0x14cc017803b05fe 0x2b745d482d1147a))))) (q (q (q (q (w 0x215c42c87d70f62 0x3b45148c0910c2 0x2a1c003818314ca 0x245c06c8a5903da) (w 0x276412e906b11e2 0x3ac2017c00b1ec6 0x14a444c80ed15d2 0x2a1c0f680071706)) (q (w 0x27640178a8d00a7 0x23c448b8a591ec6 0x2f4c514402f86c6 0x338428c84de80cb) (w 0x1f5c5d4803b06d2 0x28a4604886110b2 0x9740c1906b01da 0x2a3c225873313b2))) (q (q (w 0x2a1c003853305c6 0x3b0a01dc0d903da 0x29940768a2909fe 0x28f47b189d90306) (w 0x2a1c00383630076 0x245c06c8a5903da 0x116201dc02f11e2 0x30241c98a290d4e)) (q (w 0x1ea43d888571136 0x3640f6834b221a 0x14c4ec407b871a 0x17e4546836300f6) (w 0x1c48b802f0076 0xbe5438a5911e2 0x4124055800909bd 0x369c12e818320d6)))) (q (q (q (w 0x24e44cb88591752 0x5a4514817f09fe 0x17c45478f6313b2 0xe945438a59000e) (w 0xbcc13680bc8013 0x225201dc073026a 0x24e40f080e1000e 0x3d8c54789d90076)) (q (w 0x29644788009147a 0x188401a4009805e 0x2ab201ac83b1b42 0x14a43088a650d4e) (w 0x7840038a87151e 0x276401d893906c6 0xbc0048a8d1ec6 0x100a004ca5911e2))) (q (q (w 0xf4c017c3450cda 0xba029c00b026a 0x604492402f8016 0xbc82a85d90d72) (w 0x14cc1f091630602 0x29f2039cce10016 0xee435187130a3e 0xf441f985d90d72)) (q (w 0xba03dc00b20aa 0x89c039807b19c2 0xc041f0916300a6 0x642017c00b1a26) (w 0x13dc28087f11d8a 0x2ef4301860d0fc6 0xe345c18ea11136 0xacc0578d8680e7)))))) (q (q (q (q (q (w 0x1ec04a893880f7 0x1cdc4ec802f151a 0x2448b8a5914e2 0x458c0298a7e805f) (w 0x24547830107c2 0x89c027851680a7 0xc0412e85591a26 0x2a3c0298a7f0016)) (q (w 0x9d2029c009005e 0x44344ec825d1442 0xe345c1889b0f62 0x3640178053151a) (w 0xc0452c88f1122e 0x48426f402f8012 0x65c3e48a7919c2 0x41542ec86b9033a))) (q (q (w 0x3d8c4ec8d130806 0xc041f083a522c6 0x14e005802f0012 0x231c89985010f55) (w 0xe2c3f9407b9452 0x15a4538408986f6 0xed456a872f0d96 0x1f5c0a48107096a)) (q (w 0x784308863710c2 0x44cc280803b1272 0x23e5148a8f118e 0x29c412e8ce10cb5) (w 0xed4158872f0d96 0xec49c86110b62 0x365451e4091951e 0x24404780fd00aa)))) (q (q (q (w 0x2a3c70e83710c22 0x1c01d893903c2 0x6c041809c811f 0x2f043cd87bd0112) (w 0x29ec51491330a02 0xc6c46381e11422 0x15407e401b81ba 0x23c0708a3d0036)) (q (w 0x21843eb87c30122 0x38744cb8aad06e2 0x24e430881e1000e 0x3d8c4ec8a8f0076) (w 0x240178053151a 0x2a3a004ca5911e2 0x2f4a00dc0d9028e 0x2d4891402f8702))) (q (q (w 0x15740a782bf06ba 0x3d342f6818f07e2 0x14e0fc837f01b2 0x18241748bdf165d) (w 0x2f340638c390c46 0x15600581ff0be2 0x24e402a8eab1519 0x1e4c3d080b30212)) (q (w 0x44745088a7b0706 0x2a9c430881703f2 0x2a1c5148d2b10ae 0x2a3c00389f314b2) (w 0x15740a78021008a 0x14c48b81f900f6 0x205c3eb87b10fc6 0x2a1c27f8d2b10c2))))) (q (q (q (q (w 0x29644f9911d1452 0x1560038a7b1422 0x53408680bb1271 0x2a3a00fc01f0082) (w 0x33c00f87a10706 0x27640fc805501ba 0x1ec43f18053122e 0x34ac43088170fae)) (q (w 0x44745148a8709fe 0x29ec5088a5913e6 0x301c51e401f800e 0x34ac42b8add003e) (w 0x27cc54380071452 0xd41b1401f94b2 0x24e45818a8e806b 0x3a3c6034035806a))) (q (q (w 0xdfc06c8035147a 0x2a3a01ac8f1000e 0x205c57486330182 0x2fdc44d889909f6) (w 0x29941c086a71a1e 0x1c0b48033151a 0x7e488e8a1114f6 0xce52c89f3150e)) (q (w 0xe0c6d78e210c65 0x1f543eb881510c2 0x2b7442b90cc80a7 0x4640008ddd0096) (w 0x601087b90f46 0x203c56e80df1ff5 0x120c01080010706 0x3840fc8053029e)))) (q (q (q (w 0x607081f9112a 0x215c00c8add1ff5 0x28f40008a8e8033 0x116c01a89170066) (w 0x2a1c7b189d9003e 0x284453d80070ab6 0x23c400489f3223a 0x5c547400194b2)) (q (w 0xdfc88e8a1114f6 0x23c448b80d913e6 0x18cc8a68d1a802f 0x205443085ed1e9a) (w 0x1f3c3ea87d71676 0x1f7a00fc37f03f2 0x8402287c7016a 0x2c0c00f8d33029e))) (q (q (w 0x2a3c06c837f03f2 0x284453d80070ab6 0x27cc88e8917002e 0x28a452c88f10012) (w 0x7e5e68048802f 0x53c16181090c09 0x205c3eb83ef0296 0x265c1be82b110c2)) (q (w 0x7e406983c70c22 0x180c3068cee8043 0x2ef41e283bb0046 0x1d545c9889b1776) (w 0x24e400f8a8d0702 0x29ec003807b0042 0x28a437681f91422 0x2f0401384608067))))))) (q (q (q (q (q (q (w 0x218442c87d71752 0x231c8998b530a02 0x28442ad81ad003e 0x53200fc9d91452) (w 0xb0c30287f30f36 0x218440b87d7158a 0x265c1be83730562 0x7e406983c70c22)) (q (w 0x17c46ef801e804f 0x231c2ee8048803f 0xe045de850100de 0x24e400f8a8d0f1e) (w 0x32c06e80cf004e 0x284453d80070066 0x29644f981f9223a 0x3d8c4ec8a290dda))) (q (q (w 0x1064262401f951e 0x26a401e80771ae2 0x7fc17e844d1bfa 0x8449c81351f5a) (w 0x30d403d8a8d151e 0x7c51e859f01c2 0x7e488e8a11000e 0x28a43768a5913e6)) (q (w 0x400b8f6313b2 0x6a00bc8f10012 0x2a3200dc9f303f2 0x4d46d18dc10cce) (w 0x7e45478b031272 0x6e00d89d913e6 0x6c51e8e8f0a89 0x27cc1bf911d000e)))) (q (q (q (w 0x164c030401b81b2 0x338426f856f01e2 0x2a3c39989d91bf2 0x6c48b85330aee) (w 0x75c550401f8016 0x36441e784a11c42 0x1d442a486330c72 0x2b7440a88610532)) (q (w 0x1f3c3ea87d71676 0x2a82010c0e103f2 0x26c40b80231c42 0x18cc31c884509fa) (w 0x10c3e380191bba 0x84241814f007e 0x156c0d68bcd02d6 0x7e45088a7b000e))) (q (q (w 0x2a34070845b0dda 0x24e200cc733186a 0x3845478019112a 0x4474003801f147a) (w 0x6c48b89f303f2 0x29644788001002e 0x2a3c04680018012 0x32b403a8a648013)) (q (w 0xc45468007151e 0x28f45148a870002 0x3b2004c9f30012 0x27643978a710a52) (w 0x27cc54780090e66 0x1bac6d9800c8013 0x26c44ec40178afa 0x6e00582948033))))) (q (q (q (q (w 0x307200fc00b07a9 0x2c33040218016 0x9e00588b28047 0x1a42019c00b19c5) (w 0x2c59740358016 0xfe0058dea807b 0x1eba021c00b1159 0x2c34f40498016)) (q (w 0x14e00584f88097 0x30e202ac00b0d0d 0x2c56340618016 0x1d60058fde80df) (w 0xa1203bc00b111d 0x2c577407b8016 0x226005820e8107 0x175a046c00b02a1))) (q (q (w 0x2c29b408f8016 0x256005833c8123 0xb204bc00b012d 0x2c26b402d8016) (w 0x276005845e8137 0x1c5a005c00b0b19 0x20c0ae863f0d76 0x15d42cb8ce11bee)) (q (w 0xc418087890a66 0x247b189d900c6 0x28f2041c00113e6 0x225c57b80831aba) (w 0x245c1c680070eaa 0x247b189d900c6 0x44f98031151a 0x1f1443482908013)))) (q (q (q (w 0xc8c5a189b48063 0xd4c62f880f0706 0x1f3c0a78041151e 0x1c0188a3d18be) (w 0xd4c0008a1114f6 0x36408f8a871452 0x2448b837f11e2 0x1fac8218b808063)) (q (w 0xfac16d835d0fe6 0x203c0c781911956 0x5143d482650fc2 0x1c32c8031151a) (w 0x47c543835314f6 0x245c1bf88f101b2 0x44c2b640318012 0x28f429985750dea))) (q (q (w 0xb42031c0090002 0xd4c00380631d1e 0xdfc47880d91452 0xc45328009122e) (w 0x1f1402d807e8063 0x17ac51e85330aea 0x1874030407f8002 0x1344638939017e)) (q (w 0x29ec0038c5f1bea 0x241a980011422 0x231a026c8f101c2 0x10fc0da86cd0146) (w 0x23c430e808114e2 0x401885eb1452 0x18654380090a7e 0x1fb41c182431599)))))) (q (q (q (q (q (w 0x364c02080450f42 0xdf40708353029e 0x134030893917b6 0x29ec003873313b2) (w 0x196454380091422 0xc403f88f101c2 0x2a3c03081311452 0x106018800900fe)) (q (w 0x1ccc4ec818b06c5 0x429985752256 0x42402285ac809b 0x31546b88817021a) (w 0x24e40988845078e 0x38420d80610a92 0x29ec003804d147a 0x23c400483531422))) (q (q (w 0x29940188a871452 0x28f2020ca8f0082 0x62022c353185e 0x16c2a9808b0196) (w 0x241c088f1000e 0x42f285750a66 0x231c3c681408033 0x343c44d88171b9e)) (q (w 0x179400c8a650d4e 0x2a341c080450aea 0x1c54380310082 0x241a983e10002) (w 0x16c0af403191e2 0x231a020c5750bc6 0x143c03e87170606 0x7ac7f490ef0f9e)))) (q (q (q (w 0x1df43588041147a 0x23c400483530002 0x24e2020c0311452 0x1ccc77a89d9174a) (w 0x23c41a98001000e 0x2448b837f023e 0x1045468045151e 0x245c1bf88f1000e)) (q (w 0x3bfc16840418012 0x18c4788a2906a6 0x1c48b804114ca 0x1df40f540418012) (w 0x112026c5eb02ae 0x1c0268a8d0032 0xc447880090002 0xd840bb40198082))) (q (q (w 0x55c51e80e10836 0x2400088f1000e 0x3ca40438938809b 0x2a3c3aa889b102e) (w 0x23c41a98001000e 0x2a3402280090702 0x10400c8a65009a 0x23c400480070062)) (q (w 0x1c7c6fb40199452 0x338400b811317aa 0x400c857d0012 0x4d437590ee802f) (w 0x23c4085893902de 0x640028a3d0afa 0x2448b837f0002 0xc65478f79150e))))) (q (q (q (q (w 0xb5c4ec83c106d5 0x28f40709017002e 0x47c48b88f1000a 0x640188a8f0012) (w 0xfc24640178002 0x15f43be8193045e 0x2dc0468e40807f 0xfc18182250c3a)) (q (w 0x1df42908267002e 0x1400483e10062 0x5e00080190afa 0x245c00b84311519) (w 0xd4c0008005147a 0x5e00c800911e2 0x15f472388bb09bd 0x111412e86808063))) (q (q (w 0x69436586cd14e2 0x4c41e38a7f0062 0x17ac547819f1272 0x15f4478800906a6) (w 0x400c8005147a 0x312018ca87002e 0x373c46382190f1a 0x2a341c087a9101e)) (q (w 0xd4c1f08a870062 0x1451e80e10012 0x5c47880010032 0x23c42f580928063) (w 0x1451e857d0012 0xc400b80010032 0x24e41018024807f 0x205c02a8f2911f6)))) (q (w 0x1d544d8889b13b2 0x2a3c01f8a8d0702 0xd4c00380170062 0x1451e80e10012) (w 0x647880010032 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117010915289399349),(1,2040039),(2,123709488275657),(3,118205553811509),(5,851280946833703076),(6,14631420108),(7,566266748994562665654902269153990404112392),(8,139103322218702),(9,100609676443681),(10,8053940326),(13,12483674284),(15,106115691282591),(16,1153027619291390109),(17,103915527053364),(19,106115557081140),(20,16711147544),(22,837766298721116212),(23,309519165554831903600874528800),(25,106115557081245),(26,139100905914420),(27,9298113876332685008950),(28,3210116310531607601177),(29,968380035038961821),(30,9445872497403912134830),(33,9445746381770133455005),(36,9335183005420361007156),(37,8892344059559316553780),(39,9731907719),(40,7969961801733610045577),(41,9445872497404247769248),(42,1013428127551529143),(43,13490004103),(44,1139543211977056444),(46,110513871945873),(47,14228062292),(50,5030532795504688007743820351897632),(51,8458131272757476334895087089262644),(52,864774699459485720),(54,9187564034429280845908),(55,12819341489),(56,16710942744),(57,11602063187184792407277337686428250415243431411716),(58,1121518367771648213),(59,896316941429547060),(60,74961370777908742441828472),(61,69823436044574059931443383),(68,1085491218207727668),(71,125907034890292),(72,65289927318509008431759480),(74,7047507517102942773384),(75,16174760113),(77,1153054008711503924),(78,106115557154868),(79,309517654655852341340592898077),(80,1531277205459083284),(82,5030594719709807570905798967795741),(84,8892312515668482334856),(86,9298194957618987671645),(97,72544072545535533589348465),(100,7748474770410060284051),(102,959372834509135924),(104,20771479608897131068781455433684934681),(106,5608247083309310836769),(113,1121528810581229622),(114,1153027620096893103),(116,1135023662786420829),(117,84122639949876),(119,86321663205428),(121,117107988783156),(122,86321931657268),(124,117108257234996),(125,117108525670452),(129,3122248622473400868261741403772090590672715801),(130,12214804534),(136,391859901187727385),(138,1116993324110045304),(141,118209782014004),(149,139100503253044),(150,1121520016702799968),(156,623994323761543545674401349686),(159,37782658542155949306093600),(161,12282290311),(172,37782510954696409575096352),(174,9150598493086072537208),(175,76473450434700800018809047),(179,212523987742980980700956184073507477238047535863595024),(186,90169886089268),(189,12987070831176628543513),(190,257522661590296898781246423072),(201,9445872500154771898583),(202,16644243480),(212,1135044011402985664),(219,954848891366023261),(221,16711352344),(227,1157562001754292279),(235,152464114477142015958780081212701322723377),(237,693301736406826584179472515080),(242,2576106205723566224386490624090137),(244,279803768465896889575868178452),(248,12987016787981905403921),(261,31133566511757490439618580),(270,11141415048),(277,12953264180),(279,1139543211977056432),(281,16711139430),(282,127008962437172),(283,16644751446),(286,136905304703031),(288,11073994836),(290,11611185204),(291,15369347237),(292,15369281588),(293,136903425425432),(294,138555176222816),(296,1753174),(298,12282355879),(299,11745419399),(301,1139516821147476115),(302,15503646887),(304,1139516820543406132),(308,1035927980860309638),(309,116556756353108),(310,12953460911),(314,11812520100),(315,562996687027806233),(317,11812520072),(318,11812503688),(319,1085494518219202713),(325,954848893110493205),(326,8322211925),(340,671105071203450965),(343,15906218120),(360,102762421323924269040902169),(372,11879702673),(373,16174686383),(375,8892344059559652221088),(377,12953460909),(379,16174686381),(381,136903559995478),(383,12953460881),(384,16174817457),(385,16174686353),(387,1121506265894813760),(388,12282388532),(389,12550823988),(390,12013690932),(393,1531271707766267929),(395,136349643431960),(400,9187478466036428816584),(405,136902620471368),(406,103366039732276),(407,15436529718),(408,97867541938228),(409,16711139383),(410,103365100077108),(412,12885426231),(413,136899399245848),(423,125906699345972),(424,99136086640974748669124625),(426,13134568225872584286281),(427,1135023664799686749),(433,16644882552),(439,4685909891720541372436),(442,7822239228153448603702),(443,139102583947390),(456,440751388853116100960460701748),(458,103916399468596),(461,106115557072948),(462,106115556941876),(463,139101174472756),(468,864774699459551289),(469,139100905775156),(472,16912687228),(473,3579091736499086163988),(476,1008927826794635420),(479,11806208974138932191257),(481,972878135564640402),(491,131949919142000),(495,105015575683230),(500,126459139055716),(507,126456052047974),(516,16711598207),(518,262473514794756239832910438404),(520,136352327786560),(521,15436873824),(527,4612122911575734722585),(529,16711860310),(530,90170222338100),(532,116561924391109),(537,136903425777748),(538,7181353014),(539,136903559790678),(540,968374536943902772),(542,14362280022),(545,2039895),(548,16711360598),(554,136904499519588),(555,1035941177416278150),(563,116556286296088),(564,2039961),(565,15348200029416728010769),(568,864791744037937204),(571,1121514518138265747),(575,138555176247420),(579,42540427933773874762235299084995108889),(583,277331515718263861816842534956),(590,1121528813467656345),(608,6510915955380102107651694827659289),(612,127008761233591),(623,1196166),(628,1878069770600488980),(643,2271892346101135253292025345753104),(651,118209782268038),(654,8523702358),(661,2031671),(664,8412688192242478899252),(673,103364361871412),(678,623994323171112632275012427829),(682,125906363514932),(683,16912449560),(687,240188175608732309326825422865),(693,67705601845572966847881236),(724,8302007697010741805108),(727,11812503561),(734,4612122919274396745760),(736,1711436583985127484),(746,117656267980886),(749,972865490711134354),(755,594280135008082811167705833496),(756,103366643712052),(761,37782068079683264107937804),(762,103366375276596),(763,8449563658843757772852),(765,8855306436429323575348),(766,968378385771470900),(778,2555846082063747991168796903096350),(780,131954348261448),(783,37783101291044113534853193),(788,16644489270),(798,14362337366),(800,9335178524913900683425),(801,2031798),(804,532362579718343231259455766544),(818,100616321007668),(821,1589839395522650204),(824,1031432077814431796),(827,16711868569),(839,125908443381812),(849,131407076245678),(854,126458200227924),(866,1080994217999302828),(867,100617059221556),(879,124807187562548),(880,124805576818740),(881,77380144848943670346776751),(882,74961333785319406343454750),(887,126457260007496),(888,8892366584155462828206),(889,968361341596360756),(892,139098758209588),(898,1139516820878950452),(902,104465886666804),(909,100615448412281),(937,9445872513898734166068),(939,968358592548855860),(942,689132665597231156),(943,126456722808896),(963,990910129816936500),(974,7969961801733610037300),(986,139104932864215),(1000,3449113),(1003,3547417),(1009,3547421),(1012,187475122028636),(1023,100616455241780),(1024,100615381483572),(1035,3547457),(1041,5608481308422950846488),(1045,103364630306868),(1049,14610298737421724516418),(1050,126458065313876),(1054,9445872497404247441460),(1057,3514709),(1059,37782510914157413711216669),(1064,16644489343),(1073,16980582641),(1074,14093884491595690663998),(1079,4612100396326712680473),(1087,117110606028852),(1088,864791743836618804),(1090,1040455773166428295),(1091,1080950232232017972),(1097,27808430049848174638710804),(1115,14362140758),(1150,136354878636152),(1181,1134993975838253151),(1203,309519165776233364882236907537),(1206,53174799359225511359639995601284964372),(1210,131957436178623),(1241,126458199531606),(1243,136902150586440),(1244,131956831412336),(1246,115153910974974218081640473),(1249,1491011),(1283,1026930674659663941),(1285,14362787894),(1289,136349240836216),(1328,15436791929),(1331,9298185943824139460677),(1343,136351656697976),(1356,563009333223923732),(1358,3416421),(1363,3416445),(1371,3383679),(1383,1157562001888608320),(1384,104465886789684),(1390,3416405),(1391,131955825238167),(1392,34155881083312061513474077),(1395,15436775508),(1396,3514721),(1403,3449173),(1407,3579051200253008257049),(1411,104465886683271),(1449,12986944727637813633041),(1456,116010759012502),(1459,864776896871931929),(1461,8892402623948336406704),(1463,1884281),(1467,13422362679),(1474,314474552304843223513531080736),(1481,37782326356634788933599264),(1485,105565331120192),(1486,16711852233),(1490,1013428127954034847),(1501,4612122919274463854624),(1502,4612122918174146920480),(1503,136353804714048),(1508,34155733486841473699938324),(1509,9187487472685860585624),(1511,100065759715352),(1516,16980582593),(1526,16711868629),(1536,436900846605934617),(1540,12987016787981905764384),(1542,140754200223957),(1543,37782916652445147639250976),(1545,131953610186864),(1558,69219341839931097863651413),(1560,14228070484),(1562,4612122914324849532953),(1563,15385616006044254707804),(1565,208919893876828),(1570,106390084321065883868069917),(1574,8412616117598292582454),(1576,14362787926),(1586,4612100382582011887636),(1593,7379400274594278998037),(1616,14363033684),(1622,4612194980716792684617),(1623,37783101282028116576018457),(1631,954848893111296149),(1639,16712081633),(1642,136904298913985),(1647,972895730301067411),(1648,1117010917370028152),(1651,16711950537),(1652,562996686692261913),(1658,16711868617),(1661,972869339471618183),(1684,1117003217701371920),(1691,864796144500588702),(1692,1711436583582310429),(1705,954848893111279751),(1707,14647043593583743614985),(1714,9298194926832661831741),(1715,9298059818841827450941),(1720,227806659411186194648897060872),(1726,1130522268155822230),(1736,12987079838376621940768),(1739,227806658968459833280643145748),(1747,136354877923448),(1754,106390084249001693230407705),(1772,99135754568056224505602065),(1792,9150553435095270621214),(1796,1139547609352544449),(1800,8412688192243150422164),(1807,1126026365982359730),(1812,12987070831177568526368),(1816,9445602263833278390417),(1821,1878069770600489028),(1844,140754200223897),(1845,4612172460519766360093),(1851,12544222866020157857817),(1859,139104932864153),(1864,562996687027806228),(1871,139104932790465),(1876,139104932995288),(1888,37782068102217756731244573),(1891,563003286044024861),(1894,1878056576125411401),(1913,140754200223945),(1916,13023838211936606199833),(1918,237502900961340),(1925,136905372737751),(1927,1491065),(1936,1153060607593439420),(1943,8302007728900203028615),(1946,567506885604466773),(1949,16644751480),(1956,1013398437113085968),(1969,16643981367),(1971,8302007697010741919892),(1976,123160269267102),(1995,8302034750497363517593),(1999,14362329191),(2013,16712081601),(2022,8486204919017993150497),(2024,15436791934),(2034,13023964321524212211785),(2048,12986944723789791436832),(2057,1135030266232430748),(2063,869295345343234198),(2067,38388006895682650913603616),(2087,314474552304843221312897015837),(2089,314474552046588804280963293213),(2101,118209782268051),(2111,9150287705672744869909),(2115,702645113209921557),(2118,126456052047926),(2123,15436529751),(2146,126456723136576),(2147,15436611648),(2148,126458870620256),(2150,12987016787981905371153),(2151,1040449723704950919),(2156,1139547059529613432),(2200,16913186940),(2201,9150485859658302169097),(2204,126454038781976),(2205,16711950551),(2208,138555177050236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722853 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a0a004c45109bd 0x1c84004857312ea 0x41ac1a2834316c2 0x3d8c4ec812904ba) (w 0x1ca004c3630002 0x17cc63282a3003a 0x3d8c13f89d8802f 0x61b180090002)) (q (w 0x3cba004c01f0809 0x2f6486340198b02 0xbcc004401d8006 0x38c2004c0210402) (w 0x10ca012c8cb05fe 0x2f22018c0010af2 0x44e401fc0e103f2 0xc37780418006))) (q (q (w 0xc00380311372 0x15fc00190c90002 0xfc52040318002 0x23d452e8a8b145a) (w 0x15e4003801d0062 0x29ca00ec0010afe 0x1cbc7e68911108e 0x1bbc000800309fe)) (q (w 0x5a018c0010006 0x245454481ed071a 0x27c45068a770c32 0x20d4145803111de) (w 0x1c00080030af2 0xc60708bc8802f 0x784499803b07ed 0x1cbc00189eb0062)))) (q (q (q (w 0xc2bc88352272 0x5c4dc80030dde 0x5e0008003000e 0x286c51f81f9005d) (w 0x21bc515402f91c6 0x1534017804111c2 0x42bc8007002e 0x15fc00190c9003a)) (q (w 0x7b442340178002 0x7dc39b8648805f 0x246c01881d303c2 0x2a4427f8c35005e) (w 0x29745458a2d1482 0x7400b88f514ea 0x15fc2bc8003000e 0x5e00087430002))) (q (q (w 0x7652f8cad1469 0x5e0008677002d 0xbe5488c351481 0x5e00b8cf50001) (w 0xc6001873713d5 0x91c33986f10851 0xee14482f70d6a 0xfe0018fbb218d)) (q (w 0x5a020c86314e5 0x104a01fc001007e 0x30d402040458afe 0xbc3978003146a) (w 0x3aa2017cbed10c6 0x1060178003008a 0x104126886f00d9 0x1c0dd802f17da))))) (q (q (q (q (w 0x19dc01f80170002 0x1e79d80018002 0x5e2e581ed00c9 0xffc13683fd0079) (w 0x241368032805f 0xbcc00d40098042 0x422184228043 0x11a447a4001800e)) (q (w 0xce5ce8a40800f 0x28d201ec003065d 0x15c26f403f8222 0x1163af89e48083) (w 0x13640787cf12d9 0x202dc6010b79 0x1c9c00040618e5a 0x86136802080c7))) (q (q (w 0x186031806113b9 0x145c4428721219d 0x29d4529806584ba 0x4395806100c6) (w 0x407a000c0010e52 0x1ea030c12f0622 0x2daa031c4c90e3e 0x4bc26f406d8602)) (q (w 0xd0412a83dc80e7 0xc4429d906b0192 0x1f6094880080f7 0x137a03fc26d0035) (w 0x408d855501e6 0x411a8a7e8103 0x1cc421140839b4e 0x22e1a689d8810f)))) (q (q (q (w 0xcc2046c6df0cdd 0x332049c30d01e6 0x404940a38002 0x407c807c8127) (w 0x29e295810480fb 0x9d410e806f160d 0x20453040ab8286 0x2060538001046a)) (q (w 0xd3c04980ab1425 0x20429589d90492 0x31445f680818002 0x2060408003212e) (w 0xd3c04980ab09bd 0x20604080010492 0x9f415582af0119 0x40a046c0010492))) (q (q (w 0x23403f40a79b22 0xcb402b830b04fa 0x4124839d0bf6 0xcd436f8c2c80ff) (w 0xd3406840af8002 0x2ce84b843c8163 0xc33b90970d1d 0x2f3c05ac0010c86)) (q (w 0x17a205ac0b511ea 0x137a05bc001072a 0x1bcc05b8097005a 0x1cfa05cc0010492) (w 0x2ee32180e3038e 0x2f60408cf51941 0xcc4016830d09bd 0x224c05b80cb012e)))))) (q (q (q (q (q (w 0x294c08b80391236 0x17141248cf50e66 0x41a681f9017a 0xb622d89b70062) (w 0x409c018c371015d 0x92467a89dd1396 0x27243a780370c86 0x27040fc80010102)) (q (w 0x2d422d89b7005a 0x17a016c0bb0c86 0x2e1201cc0810e76 0x32c0ba40318062) (w 0x7e42608d97077e 0x53a02fc001069a 0x232c3eb83030b5e 0x421c1c3855f1dfa))) (q (q (w 0x17c49e80b91236 0x16745bb80311506 0x4f431582490e86 0x17141a681f90102) (w 0xce2018c0010072 0x270c01886431f76 0x190c05a802d0176 0xb401e8642805b)) (q (w 0x2ba480080a6805b 0x7e440888150fa2 0x8f44eb4031869a 0x2ba016c643005a) (w 0x17da01cc0010492 0x19c202fc0010102 0x92402b8473110e 0x32c37040578002)))) (q (q (q (w 0x18e442b8c3709d2 0x19dc321409789fe 0x4124805e814f 0x190c39b807080bf) (w 0x1c405388d880e3 0x190c39d80030166 0x2041bb81a880e3 0x6a053c3e10c56)) (q (w 0x9f4046821d058a 0x412480b700ae 0x1bb404380a680af 0x21e321802d19ea) (w 0x1d0a046c28d0845 0xc4483405780ae 0x106428e886503ca 0xeac4068673156e))) (q (q (w 0xf043c883eb0ec6 0x7e41f086ed0c56 0x29d40008371069a 0xa34124805f0e7e) (w 0x1cec00a8a230162 0x40018081146a 0x190c4e180870e6e 0x3be200ac02d00e2)) (q (w 0xdd43398c090832 0xb41d587631202 0x271c4e4807103f2 0x92439f805f002a) (w 0x43218081010e 0x276c01b80968063 0xb40fc82490062 0x271c03880811392))))) (q (q (q (q (w 0x560008015010e 0xdc41ce841f1211 0x2f450d805f09fe 0x40408bd9147e) (w 0x107a018c08113c6 0xdc448588bd0a0a 0x279401c807f00ba 0x171412486ed0e62)) (q (w 0xe60008cf5011a 0x11aa02bc6ed00ad 0x17418988cb15ba 0x15c4fb8a531236) (w 0x33d404685c50492 0xb403880150062 0xc401c80010c86 0x190c038802d002a))) (q (q (w 0x29cc20f89108063 0x288c5ec839d09fe 0x17c1b8873713d6 0xb400a80030062) (w 0xf400080710c86 0x419640158c86 0xc60008ad0805b 0xcd201cc0010735)) (q (w 0x407d403d8002 0x17600080ea80af 0xc3202fc00101e5 0x418440718002) (w 0x21e000830a80ff 0x17d204bc001073d 0x401140a78002 0x2be00086648047)))) (q (q (q (w 0xd2013c001004d 0x436340358002 0x2ce00086e48163 0x1c1205ac0010de5) (w 0x429840b78002 0x2ee000870c8173 0x1d5a05ec0010ea5 0x43c340bf8002)) (q (w 0x316000879c8183 0x1ffa024c0010091 0x440040c78002 0x33600088228193) (w 0x20f2025c0010095 0x441540cf8002 0x34e00086f881a3 0x220206bc00110fd))) (q (q (w 0x411a40d98002 0x37e000839081bb 0x19a03bc00100ed 0x407740678002) (w 0x38e000875c81c3 0xe72073c00101e9 0x444340eb8002 0x226000808881db)) (q (w 0x922077c00103b5 0x411540f18002 0x3d6000854281e7 0x4a07bc00104c1) (w 0x412240138002 0x3ee000843881f3 0x23a07ec0010849 0x41a7408f8002))))))) (q (q (q (q (q (q (w 0x40e00085548203 0x11c2082c0010b51 0x409541078002 0x26e000809a8213) (w 0x272085c0010235 0x406a409d8002 0x600085fc81ab 0x29540018f0f14b1)) (q (w 0x2e12086c737002a 0x43e2e7838703b2 0x2a32088c0811795 0x335451e4113849a) (w 0x335446d411793c6 0x23486c411991e2 0x10dc527411ba262 0x47e7878f62823b))) (q (q (w 0x1604073821500f1 0x43489d8fd080f3 0x436399811f0006 0x4344e6913b0c51) (w 0x560868a0b002a 0x20447180ab01c5 0x54081810101e2 0xd412a800a81c7)) (q (w 0x3c403f8557021b 0x28fa08fc0150202 0x3c403f8081021a 0x2a32090c0150202) (w 0x404078807f021a 0x3745b7410d802a 0x24ec6004125802a 0x6c1af8031026a)))) (q (q (q (w 0x2a2452d89190076 0x2c12a80350046 0x494086913b19ea 0x3c406e807f0102) (w 0x48408f80150202 0x434092811a821b 0x137a086c0810242 0x65407ec0f101fa)) (q (w 0x33208fc0150216 0x2ac07e80cd9d22 0x32c08080f101c6 0x38e08680150206) (w 0x5406e808115cd 0x3bc6ab81d68243 0x6c40b2816307da 0x20cc04186150366))) (q (q (w 0x63c26584a70b4e 0x215c3f1817b1c52 0x17cc77e880f0f9e 0x296448b85c509d2) (w 0x40c06583711422 0x43409080e30026 0xcdc2ad8435024a 0x3c400582550046)) (q (w 0x3be00a810100fe 0xd7c018812f01fd 0x3bc67a803b0036 0x20400582550046) (w 0x40407880dd00fe 0x54071813d0206 0xec0d48a868077 0x494086874f07c2))))) (q (q (q (q (w 0x44ec0418a8e8077 0x23f201dc1250076 0x1032041c01501ba 0x2bdc2838e7700d6) (w 0x180c2f98897094e 0x27fc48587550996 0x17145de8bbb086a 0xdc419b865906de)) (q (w 0x4c08180cb0202 0xec09080e3002a 0x40c065856b021a 0x8c09e811108b6) (w 0xec041800b04aa 0x4340718121024a 0x54080807f01e2 0x1d64153848e80d7))) (q (q (w 0x181c6da8899094e 0xecc2f988571086 0x246c27480a100b6 0x285c52e8a53036e) (w 0x2c12a802300d6 0x3c403f80810cb2 0x40c065810106e2 0xec08680150026)) (q (w 0x137a011c0e30242 0x54081805b81c2 0x49401d808280d7 0x3b474889148077) (w 0x8c01d8ccf0156 0x404078810d0242 0x8e00a81030196 0xc04013825504e9)))) (q (q (q (w 0x236c6748902804f 0x42c04e80fd00d6 0x8c00a810106e2 0x27da01dc10d0242) (w 0x279c46d8b6706de 0x3f4035802713ca 0x32c08080f10156 0x48401180150206)) (q (w 0x23c4f840838076 0x20e01180150106 0x3c46678027177d 0xec01180150202) (w 0x2744f840278106 0x540808023004e 0x9e0408c308047 0x2c12a80350f21))) (q (q (w 0x9c51e800b8e7e 0x404078807f0102 0x541f080230dda 0xd467080b0804f) (w 0x540808125151a 0x2a3c1e38e008077 0xb5c03783ed0682 0x215c0f88d2904fa)) (q (w 0x171c2748017101e 0x47c0928a59122e 0xdc4078807f0076 0x8c08180cb0202) (w 0x54085806b0026 0x3c403f800b004e 0xf8401186ed0202 0x38041a0400b802a)))))) (q (q (q (q (q (w 0xd8a00bc3b5078e 0x374005913b024a 0x204356400b802a 0x9e005801501ba) (w 0x3740408b6f0235 0xee013800b002a 0x5406e812511f9 0x32c066406f8016)) (q (w 0x3f401d80270206 0x5407881010156 0xee39a88b6804f 0xec08e803f1221) (w 0x1cec055806b004e 0x374040800b00de 0x2e00a810101e2 0x27d2013cadf0161))) (q (q (w 0x240c013803519d2 0x3f403588db13c6 0xdc4040810b013a 0x8c37680150202) (w 0x27402240238016 0x374080800b0046 0x5cc054400b802a 0x4cc042804f0392)) (q (w 0x35c26f401583fe 0x9e02f84de8047 0x137c02f812f01b1 0x3e400d403b8216) (w 0x17405f803d06ce 0x2d426f403f89be 0x34c26f40458216 0x5e03f8016809f)))) (q (q (q (w 0x17609a8115018d 0x8e085809d0045 0x42480f804f197d 0x3cc03f810b016e) (w 0x3e403084de809f 0x3fc07b405f8216 0x186079808704b6 0x107435587e91ced)) (q (w 0x194538406b8b96 0x1ccc4ec80658e5e 0x137a037c727149e 0x19dc19d4015802a) (w 0x20e00583e88103 0x42c02d80730191 0x31340fc815880e7 0x270401b89db1392))) (q (q (w 0x1d0c2c18bed0e66 0x2c03780730102 0x376400a88b4810b 0x1a2405a8e3b104a) (w 0x27444e38c4d1246 0x1ccc04189db1392 0x1cc04285ff0c22 0x2fb43a185830102)) (q (w 0x1754005806f0006 0x243a00ac06f0e76 0x2060058a3304ee 0x18cc4848fe5120d) (w 0x2641f640839d8e 0xc42838817076a 0x107c2f98efd00d6 0x359c6398907026a))))) (q (q (q (q (w 0x3544fc8929138e 0x2164de875480d7 0x1ac3978d651222 0x1844301860d0866) (w 0x35419d80810106 0x10d42c183570006 0x226461d80a680d7 0xb4410588430476)) (q (w 0xc1c4e0890301b6 0x27a44f589e311b6 0x160c399847f00d6 0x2fb433b874306ae) (w 0x5403786ed0006 0x50c01340158016 0x5421140838686 0x313409c401580de))) (q (q (w 0x1ccc01b89c913a2 0xc0398c0d1de6 0xde39d85d50016 0x246454480db03d1) (w 0x155c51f8a671456 0x1cbc00e408f8016 0x23c03586ef003b 0x2c39983570006)) (q (w 0x39a47798741218a 0x175401b8003181a 0x1bc39d80150f22 0xe1c2e78084802b) (w 0xc00a90c8806f 0x1024037401580de 0x1ae03784230076 0x1022042c00b08a9)))) (q (q (q (w 0x23e037842300e6 0x29bc4888ae11469 0x33d4001872f1446 0x108c035808510c6) (w 0x4314047806f002a 0xc864806f0006 0x404c190401580de 0x3eec4dc406b80ea)) (q (w 0x15c70840758006 0x15e00585330af2 0x2b452f8cad14e5 0xcac02b826b0e5e) (w 0x1d467a873b0006 0x15e005806f002a 0x24447e686a71cd5 0x17fc3978a5f14e6))) (q (q (w 0x33d4079800300d6 0x15c037801500ea 0x179c125406b8016 0x21600580f30aae) (w 0x28fc5338aff1231 0x13fc042801d0016 0x15c03583570dde 0x1d47dd8cf50006)) (q (w 0x4324005806f002a 0xb200ec06f0006 0x121c105871d0476 0x15cc1dc845680af) (w 0x1c743918d53017a 0x70407c802d007a 0x100c205801f037e 0xc00480610042)))))))) (q (q (q (q (q (q (q (w 0x1dec04b8cf501e6 0x13c20440099c12 0x54037801d1c12 0x32200ac06f05f6) (w 0x1cc400a401d8252 0x7e05d8026802b 0x322010c2e904f5 0x412013c07f0106)) (q (w 0x14610a80e700a2 0x29143938f0b14c9 0x1cc40058a63002a 0x3400c84de80c3) (w 0x1df40c9805901ea 0x3142ed400d8b02 0x662c082090246 0x443b3850f0dc5))) (q (q (w 0x572008c0350efa 0xbac008815f045e 0x1ed4543800d006a 0x3600a85570b02) (w 0x28f45c285b90181 0x245c087838703b2 0x5400c80791272 0x414c23340118cee)) (q (w 0x276448b803b0026 0x641f080791272 0x42c26f4059802a 0x3c2c67a89d708ee) (w 0x3400a801100b2 0x460738f66801b 0x28f40088ec1122d 0x4c03e8129002e)))) (q (q (q (w 0x4600a858113b2 0x344778f0b11e1 0x3600a8727087a 0x100a02cc52100d9) (w 0x27ca01cc03907be 0x1ae07989f1093a 0x3412887270232 0x97470f400d802a)) (q (w 0x14ec097906b0092 0x1fc085810909be 0x111403140498016 0x2702031c5210afa) (w 0x10a036c9e30076 0x1e2410d80eb05de 0x1244ec40438602 0x5431581130f6a))) (q (q (w 0x1c9c21e87270e66 0x1d620d8d7080df 0x16c670807b09bd 0x54021807b8216) (w 0x1f6393873313b2 0x27402c80e50d45 0x543c4806300aa 0x28f42e7904f13e6)) (q (w 0x245c0ea8015000a 0x54052904e800b 0x41fc2e7807480ab 0x16648b813d147a) (w 0x1642ba80b90121 0x27cc02582232266 0x7540028a2900aa 0x24e403f807d122e))))) (q (q (q (q (w 0x34030801513b2 0x2c399806f0e4e 0x2762002c0151e16 0x5c5c9400d808a) (w 0x3448b83870b9e 0x2e944f98a3d0026 0x540d689d90166 0x5439980051e16)) (q (w 0x293a002c06f0e4e 0x540028727199e 0x1439383d6800b 0x3603c88f0800b) (w 0x32025c58100a1 0x2762006c04b00d2 0x12c1d4834d00f6 0x104400a8043001a))) (q (q (w 0xfa006c0150086 0x42c00080fb1a6e 0x403488f08003 0x23c201fc3e110a2) (w 0x3cc000404380d6 0xfc39380428003 0x124089403f802a 0x28a40318da68087)) (q (w 0x1d5444b8af705a2 0xec51e83870b9e 0x18ac021891713e6 0x1e2404d4043802a) (w 0xfc3938a7f0086 0x540028061001a 0xd3402e89d8801b 0x22439388f113e6)))) (q (q (q (w 0x54002800d0032 0x3c2c4d9400d846e 0x3600a800d0006 0x293400c80011825) (w 0x28ea01fc00d002a 0x1cc01d8915006e 0xfc477834d13ae 0x33548a08a2713e2)) (q (w 0x1c9c54387b519ea 0x54002800d149a 0x22a002c73100c2 0x3cc478400d86b2) (w 0x190467d403793e6 0x1dc26f8f971afa 0x7408380c7006a 0x542c0812901f6))) (q (q (w 0xc5c42883e10c7a 0xcdc3938010803b 0x742ab863d062e 0x1cbc6b2401190a2) (w 0x44e42248010803b 0x52008c0110006 0xea44784035a276 0x64000403f87c2)) (q (w 0x94400a803f10a2 0x612880350022 0x1c9c089804910a1 0x1ea008c0150c56) (w 0x303c1c38917008a 0x1a9c00983e1002e 0x1c9c005800514ca 0x4502008c8510022)))))) (q (q (q (q (q (w 0x4200bc0150f6a 0x2a9c02640198812 0x243c1c38d3901b6 0x2c009807f1466) (w 0x1d3c00e8c0e806b 0x24aa00ec0050d4e 0x4d447b8929195e 0x741da83c70062)) (q (w 0xec0398cf5006a 0x5c001800507c2 0x400880190026 0x12400640118c7a) (w 0x5431581130f6a 0x441ac843d06b2 0x19400640178002 0x32bc488400d86b2))) (q (q (w 0x2043978a23146a 0x33d4846803b00e6 0x141f0800d0006 0xd6400b85d5069a) (w 0x30a000c0010022 0x542be844519be 0xda006c0050dda 0x27a2008c0010052)) (q (w 0x5e0058a6519aa 0x214200cc0011735 0x6600a801919aa 0x1cc4f08caf1205) (w 0x144f9806d19ea 0x7600a8017066e 0x32bc514800d1b4d 0x45c01e805b122e)))) (q (q (q (w 0x3354011805f013a 0x5c008810b003a 0x1c9c00280150002 0x1cc431e806f0032) (w 0x43948a8e8003 0x360008a74800b 0x9741a180010e35 0x190c002800d00fe)) (q (w 0x137c0158094800b 0x3603f8093005a 0x160008005151d 0x44ee80010666) (w 0x137c12b80208023 0x21c03880f90036 0x95c155801a802b 0xf4134821d04fa))) (q (q (w 0xc06f8087002a 0x28b467a8f9e802b 0x4002800314ea 0x1fc15480de802f) (w 0x3400f40198d4e 0x29041208027015e 0x1852006c0010022 0x1f8c44c81670b82)) (q (w 0x82c04f8efd1086 0x421c47a838705a2 0x294c03986771236 0x215c5a986330e6a) (w 0x3a409f8e3b02fa 0x4c54588631522 0x285c541853f0022 0x1a24006845b140e))))) (q (q (q (q (w 0x29a4002800314ea 0x4e0058001002e 0x187c48d80730119 0x29d4534801315c2) (w 0x5c00880050006 0x4e0058001001a 0x1200bcce70009 0x3d241e1401b999e)) (q (w 0x41c1d8859912ce 0x29d400883e11d0e 0x28b453480050006 0x2a2c0068017140e) (w 0x40098a5d0036 0x4b4046401d8016 0x7e0068013000a 0x32bc48d80731f3d))) (q (q (w 0x2a2c00e88f5003e 0x297400b8a2d0036 0x140018a7514d2 0x400680130022) (w 0x1fa4050400d8016 0x344fb40118d4e 0xcc00240138002 0x433446540178002)) (q (w 0x104033801510ae 0x3ac00880d10196 0x8cc5348685000e 0x5c0468a531e6a) (w 0x4c22d89b719ea 0x460058001000a 0x3cd407990871531 0x23453486a714a6)))) (q (q (q (w 0x116c4db8cf5002e 0x2c00080050026 0x5400c8010802b 0x294c00b808d1e6a) (w 0x26dc1198a6914ba 0x4c002845b19ea 0x12008c00b0002 0x2f200ac0131f76)) (q (w 0xb474f854f0e3a 0x2b3c5488097007a 0x29040098005001a 0x311200bc0010482) (w 0x2a2c00b85cb0cd6 0x246c0f68a69002a 0x4c52082410146 0x2c0008005000e))) (q (q (w 0x2a747b8800e802f 0x232c1aa86c5008e 0x85c35280cb0072 0x1dc40678f21005e) (w 0x2b3c503868900a6 0x2449e81e1012e 0x187c04680131522 0xc53a80151516)) (q (w 0x44516801714d2 0x2974002800d000e 0x92004c0010016 0x16e4766882506a2) (w 0x281c34480070012 0x2a4404b800d159e 0x5c00a8a8b0c3e 0x2974002800314ea))))))) (q (q (w 0x4c5348011145a 0x15a004c00b0002 0x3cc48d9087036e 0xc53a8a69000e) (w 0x25c00b853f000a 0x1e00580010026 0x2a44003804f0011 0x2a2c30f8acf011a)) (q (w 0x28b400b853f002a 0x345348a7514ba 0x4400980050006 0x3f42003c00b0002) (w 0xc009800719aa 0x1000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h20 h44 h58 h59 h64 h66 h92 h116 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z806,Z4084,Z806,Z806⟩,(R Z1653 u92 92),Z2383⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R u21 Z1046 21),Z4159,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1873 37),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z509 u66 66),Z3945,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1226,Z2029,Z2887⟩,⟨⟨(R Z668 u69 69),(R Z4016 u127 127),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1513,Z2256,Z3306⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z822,Z4106,Z822,Z822⟩,Z1749,Z2421⟩,⟨⟨Z391,Z3882,Z391,Z391⟩,(R u21 Z1081 21),(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z544,Z3964,Z544,Z544⟩,(R (R Z1310 u25 25) u58 58),Z2054,(R u121 Z2943 121)⟩,⟨⟨Z718,(R Z4032 u20 20),Z718,Z718⟩,Z1540,Z2276,Z3325⟩⟩,⟨⟨⟨Z150,Z3712,Z150,Z150⟩,⟨(R Z904 u20 20),(R Z4123 u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,Z1797,Z2471⟩,⟨⟨(R u65 Z446 65),Z3910,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1132 21),(R u101 Z1939 101),Z2798⟩,⟨⟨Z573,(R Z3982 u20 20),Z573,Z573⟩,(R (R Z1390 u92 92) u123 123),Z2135,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z760,Z4050,Z760,Z760⟩,Z1560,Z2335,Z3395⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3764,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z980,Z4142,Z980,Z980⟩,(R Z1840 u44 44),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z475,Z3928,Z475,Z475⟩,Z1202,(R u101 Z1996 101),Z2839⟩,⟨⟨(R Z617 u92 92),Z3999,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1478 85),Z2200,Z3198⟩,⟨⟨Z784,Z4067,Z784,Z784⟩,Z1606,Z2366,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,Z4091,Z810,Z810⟩,(R Z1657 u92 92),Z2388⟩,⟨⟨Z333,Z3832,Z333,Z333⟩,⟨(R u85 Z1060 85),Z4163,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1885 37),Z2650⟩,⟨⟨Z513,Z3950,Z513,Z513⟩,(R u121 Z1265 121),Z2042,Z2900⟩,⟨⟨Z678,(R Z4020 u20 20),Z678,Z678⟩,Z1517,Z2260,Z3310⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z826,Z4111,Z826,Z826⟩,(R Z1760 u66 66),(R Z2434 u127 127)⟩,⟨⟨Z401,Z3895,Z401,Z401⟩,(R u85 Z1103 85),(R u37 Z1910 37),Z2768⟩,⟨⟨Z548,Z3969,Z548,Z548⟩,(R Z1314 u58 58),Z2058,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z722,Z4037,Z722,Z722⟩,Z1544,(R u101 Z2304 101),Z3331⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3742,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z924,Z4127,Z924,Z924⟩,Z1801,Z2482⟩,⟨⟨Z455,Z3916,Z455,Z455⟩,(R u85 Z1159 85),(R u37 Z1959 37),Z2804⟩,⟨⟨(R Z587 u44 44),Z3986,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1395,(R (R Z2143 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z772,Z4054,Z772,Z772⟩,Z1569,Z2344,Z3428⟩⟩,⟨⟨⟨Z247,Z3782,Z247,Z247⟩,⟨Z988,(R Z4147 u127 127),Z988,Z988⟩,Z1845,Z2573⟩,⟨⟨Z486,Z3932,Z486,Z486⟩,Z1214,(R u101 Z2000 101),(R Z2856 u127 127)⟩,⟨⟨Z628,Z4004,Z628,Z628⟩,(R u85 Z1488 85),Z2214,(R Z3205 u122 122)⟩,⟨⟨Z788,Z4071,Z788,Z788⟩,(R Z1628 u64 64),Z2370,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z814,Z4097,Z814,Z814⟩,(R u101 (R u65 Z1692 65) 101),Z2392⟩,⟨⟨Z344,Z3868,Z344,Z344⟩,⟨(R u85 Z1069 85),(R Z4167 u127 127),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1891 101),Z2659⟩,⟨⟨Z519,Z3954,Z519,Z519⟩,(R u121 Z1277 121),Z2046,(R Z2908 u116 116)⟩,⟨⟨Z697,(R Z4024 u20 20),Z697,Z697⟩,Z1529,Z2264,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4115,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1770,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z405,(R Z3900 u20 20),Z405,Z405⟩,(R u85 Z1107 85),(R u37 Z1915 37),Z2790⟩,⟨⟨Z555,Z3973,Z555,Z555⟩,(R (R Z1338 u92 92) u122 122),Z2063,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z737,Z4041,Z737,Z737⟩,Z1550,(R u101 Z2316 101),Z3339⟩⟩,⟨⟨⟨Z174,Z3752,Z174,Z174⟩,⟨(R Z932 u66 66),Z4131,(R Z932 u66 66),(R Z932 u66 66)⟩,Z1811,Z2486⟩,⟨⟨Z463,Z3920,Z463,Z463⟩,(R u85 Z1169 85),(R u37 Z1969 37),Z2813⟩,⟨⟨Z593,Z3990,Z593,Z593⟩,Z1404,(R Z2164 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,Z1584,Z2353,Z3434⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3816,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1027,Z4151,Z1027,Z1027⟩,Z1853,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z492,Z3937,Z492,Z492⟩,Z1218,Z2017,Z2865⟩,⟨⟨Z647,Z4008,Z647,Z647⟩,Z1500,(R Z2221 u123 123),(R Z3210 u122 122)⟩,⟨⟨Z792,Z4075,Z792,Z792⟩,(R Z1632 u64 64),Z2374,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z818,(R Z4102 u127 127),Z818,Z818⟩,Z1712,Z2412⟩,⟨⟨Z369,Z3878,Z369,Z369⟩,(R u21 Z1077 21),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z538,Z3959,Z538,Z538⟩,Z1299,Z2050,(R u121 Z2939 121)⟩,⟨⟨Z702,(R Z4028 u20 20),Z702,Z702⟩,Z1536,Z2268,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4119,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1782,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z437 65),Z3906,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),(R u101 Z1935 101),Z2794⟩,⟨⟨Z559,Z3978,Z559,Z559⟩,Z1378,(R u121 Z2102 121),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z749,Z4046,Z749,Z749⟩,Z1556,Z2329,Z3357⟩⟩,⟨⟨⟨Z184,Z3760,Z184,Z184⟩,⟨Z969,Z4138,Z969,Z969⟩,Z1817,Z2541⟩,⟨⟨Z471,Z3924,Z471,Z471⟩,Z1190,(R u101 Z1986 101),Z2824⟩,⟨⟨Z613,Z3995,Z613,Z613⟩,Z1413,(R Z2169 u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z780,Z4062,Z780,Z780⟩,Z1596,Z2359,Z3445⟩⟩,⟨⟨⟨Z289,Z3824,Z289,Z289⟩,⟨(R (R Z1039 u92 92) u116 116),Z4155,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R Z1867 u116 116),Z2639⟩,⟨⟨Z501,Z3941,Z501,Z501⟩,Z1222,Z2023,(R Z2881 u64 64)⟩,⟨⟨Z656,Z4012,Z656,Z656⟩,Z1506,Z2252,Z3302⟩,⟨⟨Z796,Z4079,Z796,Z796⟩,Z1641,Z2378,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z807,Z4086,Z807,Z807⟩,(R Z1654 u92 92),Z2385⟩,⟨⟨Z308,Z3829,Z308,Z308⟩,⟨(R u21 Z1050 21),(R Z4160 u127 127),(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1876 37),(R Z2646 u123 123)⟩,⟨⟨(R Z510 u66 66),Z3946,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1227,Z2030,Z2888⟩,⟨⟨(R Z669 u69 69),(R Z4017 u20 20),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1514,Z2257,Z3307⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z823,Z4107,Z823,Z823⟩,Z1750,Z2426⟩,⟨⟨Z396,Z3883,Z396,Z396⟩,(R u21 Z1082 21),(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z545,Z3965,Z545,Z545⟩,(R (R Z1311 u25 25) u58 58),Z2055,(R u121 Z2944 121)⟩,⟨⟨Z719,(R (R Z4033 u20 20) u127 127),Z719,Z719⟩,Z1541,(R u37 Z2278 37),Z3326⟩⟩,⟨⟨⟨Z152,Z3713,Z152,Z152⟩,⟨(R Z906 u20 20),Z4124,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1798,Z2474⟩,⟨⟨(R u65 Z447 65),Z3911,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2799⟩,⟨⟨Z577,Z3983,Z577,Z577⟩,(R (R Z1391 u92 92) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z764,Z4051,Z764,Z764⟩,Z1561,Z2340,Z3399⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3776,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z982,Z4144,Z982,Z982⟩,(R Z1842 u44 44),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z476,Z3929,Z476,Z476⟩,(R Z1203 u20 20),(R u101 Z1997 101),Z2842⟩,⟨⟨Z619,Z4000,Z619,Z619⟩,(R u85 Z1481 85),Z2201,Z3199⟩,⟨⟨Z785,Z4068,Z785,Z785⟩,Z1612,Z2367,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,Z4093,Z811,Z811⟩,(R Z1658 u92 92),Z2389⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u85 Z1062 85),(R Z4164 u127 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2652⟩,⟨⟨Z515,Z3951,Z515,Z515⟩,(R u121 Z1268 121),Z2043,Z2901⟩,⟨⟨Z688,(R Z4021 u20 20),Z688,Z688⟩,Z1518,Z2261,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z827,Z4112,Z827,Z827⟩,(R Z1761 u66 66),Z2435⟩,⟨⟨Z402,Z3896,Z402,Z402⟩,(R u85 Z1104 85),(R u37 Z1911 37),Z2770⟩,⟨⟨Z550,Z3970,Z550,Z550⟩,Z1331,Z2060,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z723,Z4038,Z723,Z723⟩,Z1545,(R u101 Z2310 101),Z3333⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3746,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z927,Z4128,Z927,Z927⟩,Z1808,Z2483⟩,⟨⟨Z459,(R Z3917 u127 127),Z459,Z459⟩,(R u85 Z1166 85),(R u37 Z1960 37),Z2806⟩,⟨⟨(R Z588 u44 44),Z3987,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1397,Z2147,(R u121 Z3150 121)⟩,⟨⟨Z773,Z4055,Z773,Z773⟩,Z1573,Z2345,Z3430⟩⟩,⟨⟨⟨Z258,Z3783,Z258,Z258⟩,⟨Z1016,Z4148,Z1016,Z1016⟩,Z1846,Z2586⟩,⟨⟨Z488,Z3933,Z488,Z488⟩,Z1215,Z2009,(R Z2858 u127 127)⟩,⟨⟨(R Z643 u5 5),Z4005,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1490 85),(R Z2217 u123 123),(R Z3206 u122 122)⟩,⟨⟨Z789,Z4072,Z789,Z789⟩,(R Z1629 u64 64),Z2371,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3617,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z815,Z4098,Z815,Z815⟩,(R u101 (R u65 Z1698 65) 101),Z2402⟩,⟨⟨(R Z349 u69 69),Z3874,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1073 85),(R u101 Z1892 101),Z2661⟩,⟨⟨Z520,Z3955,Z520,Z520⟩,(R u121 Z1280 121),Z2047,Z2909⟩,⟨⟨Z698,(R Z4025 u20 20),Z698,Z698⟩,Z1530,Z2265,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4116,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1771,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z406,Z3901,Z406,Z406⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2791⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,(R Z1339 u122 122),(R u121 Z2093 121),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z740,Z4042,Z740,Z740⟩,Z1551,(R u101 Z2317 101),Z3341⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,⟨(R Z934 u66 66),(R Z4132 u127 127),(R Z934 u66 66),(R Z934 u66 66)⟩,Z1812,Z2487⟩,⟨⟨Z465,Z3921,Z465,Z465⟩,(R u85 Z1170 85),(R u37 Z1970 37),Z2814⟩,⟨⟨Z595,Z3992,Z595,Z595⟩,Z1406,(R Z2166 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,Z1585,Z2354,Z3436⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3817,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1036 u92 92),Z4152,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1859,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z495,Z3938,Z495,Z495⟩,Z1219,Z2019,Z2872⟩,⟨⟨Z648,Z4009,Z648,Z648⟩,Z1501,(R Z2222 u123 123),Z3231⟩,⟨⟨Z793,Z4076,Z793,Z793⟩,Z1635,Z2375,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z819,Z4103,Z819,Z819⟩,Z1726,Z2413⟩,⟨⟨Z372,Z3879,Z372,Z372⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z541,(R Z3960 u127 127),Z541,Z541⟩,Z1300,Z2051,(R u121 Z2940 121)⟩,⟨⟨Z709,(R Z4029 u20 20),Z709,Z709⟩,Z1537,Z2269,Z3321⟩⟩,⟨⟨⟨Z139,Z3689,Z139,Z139⟩,⟨Z883,Z4120,Z883,Z883⟩,Z1788,Z2465⟩,⟨⟨(R u65 Z440 65),Z3907,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1128,(R u101 Z1936 101),Z2795⟩,⟨⟨Z560,Z3979,Z560,Z560⟩,Z1381,(R u121 Z2106 121),Z3052⟩,⟨⟨Z751,Z4047,Z751,Z751⟩,Z1557,Z2330,Z3372⟩⟩,⟨⟨⟨Z185,Z3761,Z185,Z185⟩,⟨Z970,Z4139,Z970,Z970⟩,Z1818,Z2554⟩,⟨⟨Z472,Z3925,Z472,Z472⟩,Z1191,(R u101 Z1987 101),Z2826⟩,⟨⟨(R Z614 u92 92),Z3996,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1447,Z2170,Z3186⟩,⟨⟨Z781,Z4063,Z781,Z781⟩,(R Z1601 u127 127),Z2361,Z3446⟩⟩,⟨⟨⟨Z293,Z3825,Z293,Z293⟩,⟨(R (R Z1040 u92 92) u116 116),Z4156,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,(R Z1868 u116 116),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z504,Z3942,Z504,Z504⟩,Z1223,Z2025,(R Z2883 u64 64)⟩,⟨⟨Z660,Z4013,Z660,Z660⟩,Z1507,Z2253,Z3303⟩,⟨⟨Z797,Z4080,Z797,Z797⟩,Z1642,Z2379,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,Z4089,Z808,Z808⟩,(R Z1655 u92 92),Z2386⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,⟨(R u21 Z1052 21),(R Z4161 u127 127),(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u37 Z1879 37),Z2648⟩,⟨⟨(R Z511 u66 66),Z3948,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1231,Z2031,Z2894⟩,⟨⟨(R Z670 u69 69),(R Z4018 u20 20),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1515,Z2258,Z3308⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3653,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z824,Z4108,Z824,Z824⟩,Z1752,(R Z2429 u127 127)⟩,⟨⟨Z399,Z3885,Z399,Z399⟩,(R u21 Z1085 21),(R u37 Z1908 37),Z2753⟩,⟨⟨Z546,Z3966,Z546,Z546⟩,(R (R Z1312 u25 25) u58 58),Z2056,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z720,Z4034,Z720,Z720⟩,Z1542,(R u37 Z2285 37),Z3327⟩⟩,⟨⟨⟨Z156,Z3715,Z156,Z156⟩,⟨Z920,Z4125,Z920,Z920⟩,Z1799,Z2478⟩,⟨⟨(R u65 Z449 65),Z3914,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1156 85),Z1957,Z2802⟩,⟨⟨Z582,Z3984,Z582,Z582⟩,(R (R Z1392 u92 92) u123 123),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨Z765,Z4052,Z765,Z765⟩,Z1562,Z2341,Z3425⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3778,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z983,Z4145,Z983,Z983⟩,(R Z1843 u44 44),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,(R Z1205 u20 20),(R u101 Z1998 101),Z2851⟩,⟨⟨Z621,Z4001,Z621,Z621⟩,(R u85 Z1482 85),Z2203,Z3200⟩,⟨⟨Z786,Z4069,Z786,Z786⟩,Z1620,Z2368,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,Z4095,Z812,Z812⟩,(R u37 (R u1 Z1666 1) 37),Z2390⟩,⟨⟨Z335,Z3861,Z335,Z335⟩,⟨(R u85 Z1065 85),Z4165,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1889 101),Z2653⟩,⟨⟨Z517,Z3952,Z517,Z517⟩,(R u121 Z1271 121),Z2044,Z2905⟩,⟨⟨Z692,(R Z4022 u20 20),Z692,Z692⟩,Z1519,Z2262,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3660,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z829,(R Z4113 u127 127),Z829,Z829⟩,(R Z1763 u66 66),Z2437⟩,⟨⟨Z403,Z3897,Z403,Z403⟩,(R u85 Z1105 85),(R u37 Z1912 37),Z2776⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,(R (R Z1336 u92 92) u122 122),Z2061,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z724,Z4039,Z724,Z724⟩,Z1546,(R u101 Z2311 101),Z3335⟩⟩,⟨⟨⟨Z172,Z3747,Z172,Z172⟩,⟨(R Z930 u66 66),Z4129,(R Z930 u66 66),(R Z930 u66 66)⟩,Z1809,Z2484⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R u85 Z1167 85),(R u37 Z1961 37),Z2811⟩,⟨⟨(R Z590 u44 44),Z3988,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1400,Z2154,(R Z3155 u127 127)⟩,⟨⟨Z774,Z4056,Z774,Z774⟩,Z1580,Z2346,Z3432⟩⟩,⟨⟨⟨Z261,Z3800,Z261,Z261⟩,⟨Z1018,Z4149,Z1018,Z1018⟩,Z1848,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z489,Z3934,Z489,Z489⟩,Z1216,Z2011,Z2859⟩,⟨⟨(R Z644 u5 5),Z4006,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1493 85),(R Z2219 u123 123),(R Z3207 u122 122)⟩,⟨⟨Z790,Z4073,Z790,Z790⟩,(R Z1630 u64 64),Z2372,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z816,Z4100,Z816,Z816⟩,(R u101 (R u65 Z1703 65) 101),Z2408⟩,⟨⟨(R Z352 u69 69),Z3875,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2664⟩,⟨⟨Z521,Z3957,Z521,Z521⟩,Z1282,Z2048,(R Z2910 u116 116)⟩,⟨⟨Z700,(R Z4026 u20 20),Z700,Z700⟩,Z1532,Z2266,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4117,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1773,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z417 1),Z3902,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2792⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,(R (R Z1340 u92 92) u122 122),(R u121 Z2096 121),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z747,Z4043,Z747,Z747⟩,Z1553,(R u101 Z2322 101),Z3351⟩⟩,⟨⟨⟨Z176,Z3758,Z176,Z176⟩,⟨Z967,Z4134,Z967,Z967⟩,Z1813,(R u121 Z2516 121)⟩,⟨⟨Z469,(R Z3922 u20 20),Z469,Z469⟩,(R u85 Z1171 85),(R u37 Z1972 37),Z2815⟩,⟨⟨Z606,Z3993,Z606,Z606⟩,Z1407,(R Z2167 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z778,Z4060,Z778,Z778⟩,Z1587,Z2356,Z3437⟩⟩,⟨⟨⟨Z287,Z3820,Z287,Z287⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z4153 u127 127),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,(R Z1865 u116 116),Z2594⟩,⟨⟨Z497,(R Z3939 u127 127),Z497,Z497⟩,Z1220,Z2020,Z2875⟩,⟨⟨Z650,Z4010,Z650,Z650⟩,Z1503,Z2250,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z794,Z4077,Z794,Z794⟩,Z1636,Z2376,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z820,Z4104,Z820,Z820⟩,Z1729,Z2415⟩,⟨⟨Z375,Z3880,Z375,Z375⟩,(R u21 Z1079 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z542,Z3962,Z542,Z542⟩,Z1302,Z2052,(R u121 Z2941 121)⟩,⟨⟨Z710,(R Z4030 u20 20),Z710,Z710⟩,Z1538,Z2271,Z3322⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z901,Z4121,Z901,Z901⟩,Z1791,Z2468⟩,⟨⟨(R u65 Z441 65),Z3908,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1129,(R u101 Z1937 101),Z2796⟩,⟨⟨Z565,(R Z3980 u127 127),Z565,Z565⟩,Z1384,(R u121 Z2109 121),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z753,Z4048,Z753,Z753⟩,Z1558,Z2332,Z3375⟩⟩,⟨⟨⟨Z186,Z3762,Z186,Z186⟩,⟨Z971,(R Z4140 u127 127),Z971,Z971⟩,Z1837,Z2557⟩,⟨⟨Z473,Z3926,Z473,Z473⟩,Z1196,(R u101 Z1988 101),Z2829⟩,⟨⟨(R Z615 u92 92),Z3997,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u21 Z1461 21),(R (R Z2192 u41 41) u44 44),Z3187⟩,⟨⟨Z782,(R Z4064 u127 127),Z782,Z782⟩,(R Z1603 u127 127),Z2362,Z3449⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3826,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1041 u92 92) u116 116),Z4157,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,(R Z1869 u116 116),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z506 u66 66),(R Z3943 u20 20),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1224,Z2026,(R Z2884 u64 64)⟩,⟨⟨Z663,Z4014,Z663,Z663⟩,Z1511,Z2254,Z3304⟩,⟨⟨Z804,Z4082,Z804,Z804⟩,Z1646,Z2381,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z809,Z4090,Z809,Z809⟩,Z1656,Z2387⟩,⟨⟨Z332,Z3831,Z332,Z332⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4162,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1880 37),Z2649⟩,⟨⟨Z512,Z3949,Z512,Z512⟩,Z1232,Z2034,Z2899⟩,⟨⟨Z671,(R Z4019 u20 20),Z671,Z671⟩,Z1516,Z2259,Z3309⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3654,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z825,Z4110,Z825,Z825⟩,Z1755,(R Z2432 u127 127)⟩,⟨⟨Z400,Z3886,Z400,Z400⟩,(R u21 Z1086 21),(R u37 Z1909 37),Z2764⟩,⟨⟨Z547,Z3968,Z547,Z547⟩,(R (R Z1313 u25 25) u58 58),Z2057,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z721,Z4035,Z721,Z721⟩,Z1543,(R u37 Z2291 37),Z3328⟩⟩,⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z922,Z4126,Z922,Z922⟩,Z1800,Z2480⟩,⟨⟨(R u65 Z450 65),Z3915,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1157 85),Z1958,Z2803⟩,⟨⟨Z586,Z3985,Z586,Z586⟩,(R Z1393 u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z771,Z4053,Z771,Z771⟩,Z1563,Z2342,Z3427⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3780,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z985,Z4146,Z985,Z985⟩,(R Z1844 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z479,Z3931,Z479,Z479⟩,Z1213,(R u101 Z1999 101),(R Z2854 u127 127)⟩,⟨⟨Z622,Z4003,Z622,Z622⟩,(R u85 Z1487 85),Z2205,Z3204⟩,⟨⟨Z787,Z4070,Z787,Z787⟩,Z1627,Z2369,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z813,Z4096,Z813,Z813⟩,(R u37 (R u1 Z1672 1) 37),Z2391⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,⟨(R u85 Z1066 85),(R Z4166 u127 127),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1890 101),Z2658⟩,⟨⟨Z518,Z3953,Z518,Z518⟩,(R u121 Z1274 121),Z2045,(R Z2906 u116 116)⟩,⟨⟨Z694,(R Z4023 u20 20),Z694,Z694⟩,Z1527,Z2263,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z830,Z4114,Z830,Z830⟩,Z1765,Z2439⟩,⟨⟨Z404,Z3899,Z404,Z404⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z2778⟩,⟨⟨Z554,Z3972,Z554,Z554⟩,(R (R Z1337 u92 92) u122 122),Z2062,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z736,Z4040,Z736,Z736⟩,Z1547,(R u101 Z2313 101),Z3337⟩⟩,⟨⟨⟨Z173,Z3749,Z173,Z173⟩,⟨Z931,Z4130,Z931,Z931⟩,Z1810,Z2485⟩,⟨⟨Z462,Z3919,Z462,Z462⟩,(R u85 Z1168 85),(R u37 Z1962 37),Z2812⟩,⟨⟨(R Z591 u44 44),Z3989,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1401,Z2156,Z3158⟩,⟨⟨Z775,Z4057,Z775,Z775⟩,Z1582,Z2348,Z3433⟩⟩,⟨⟨⟨Z262,Z3810,Z262,Z262⟩,⟨Z1021,Z4150,Z1021,Z1021⟩,Z1851,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z491,Z3936,Z491,Z491⟩,Z1217,Z2016,Z2862⟩,⟨⟨Z645,Z4007,Z645,Z645⟩,Z1496,(R Z2220 u123 123),(R Z3209 u122 122)⟩,⟨⟨Z791,Z4074,Z791,Z791⟩,(R Z1631 u64 64),Z2373,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z817,(R Z4101 u127 127),Z817,Z817⟩,(R u101 (R u65 Z1704 65) 101),Z2409⟩,⟨⟨Z365,Z3876,Z365,Z365⟩,Z1076,(R u101 Z1895 101),(R Z2672 u20 20)⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,Z1288,Z2049,(R Z2911 u116 116)⟩,⟨⟨Z701,(R Z4027 u20 20),Z701,Z701⟩,Z1533,Z2267,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4118,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1774,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z434 65),Z3905,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),(R u101 Z1934 101),Z2793⟩,⟨⟨Z558,Z3977,Z558,Z558⟩,Z1341,(R u121 Z2100 121),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z748,Z4044,Z748,Z748⟩,Z1554,Z2325,Z3352⟩⟩,⟨⟨⟨Z177,Z3759,Z177,Z177⟩,⟨Z968,Z4135,Z968,Z968⟩,Z1814,Z2537⟩,⟨⟨Z470,Z3923,Z470,Z470⟩,Z1182,(R u101 Z1985 101),Z2823⟩,⟨⟨(R Z612 u92 92),Z3994,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1410,(R Z2168 u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z779,Z4061,Z779,Z779⟩,Z1591,Z2358,Z3439⟩⟩,⟨⟨⟨Z288,Z3823,Z288,Z288⟩,⟨(R Z1038 u116 116),Z4154,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1866,Z2636⟩,⟨⟨Z498,Z3940,Z498,Z498⟩,Z1221,Z2022,(R Z2880 u64 64)⟩,⟨⟨Z651,Z4011,Z651,Z651⟩,Z1504,Z2251,Z3301⟩,⟨⟨Z795,(R Z4078 u127 127),Z795,Z795⟩,Z1640,Z2377,Z3524⟩⟩⟩,⟨⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z821,Z4105,Z821,Z821⟩,Z1735,Z2417⟩,⟨⟨Z378,Z3881,Z378,Z378⟩,(R u21 Z1080 21),Z1905,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z543,(R Z3963 u20 20),Z543,Z543⟩,Z1305,Z2053,(R u121 Z2942 121)⟩,⟨⟨Z717,(R Z4031 u20 20),Z717,Z717⟩,Z1539,Z2275,Z3323⟩⟩,⟨⟨⟨Z146,Z3710,Z146,Z146⟩,⟨Z903,Z4122,Z903,Z903⟩,Z1796,Z2470⟩,⟨⟨(R u65 Z443 65),Z3909,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u101 Z1938 101),Z2797⟩,⟨⟨Z571,(R Z3981 u20 20),Z571,Z571⟩,(R (R Z1389 u92 92) u123 123),Z2117,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z756,(R Z4049 u127 127),Z756,Z756⟩,Z1559,Z2333,Z3378⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨Z972,Z4141,Z972,Z972⟩,(R Z1839 u44 44),Z2560⟩,⟨⟨Z474,Z3927,Z474,Z474⟩,Z1197,(R u101 Z1995 101),Z2838⟩,⟨⟨(R Z616 u92 92),Z3998,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u85 Z1475 85),Z2198,Z3188⟩,⟨⟨Z783,Z4066,Z783,Z783⟩,(R Z1605 u127 127),Z2365,Z3454⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3827,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u21 Z1044 21),Z4158,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z1870 u116 116),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z507 u66 66),Z3944,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1225,Z2028,(R Z2885 u64 64)⟩,⟨⟨(R Z665 u69 69),(R Z4015 u127 127),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1512,Z2255,Z3305⟩,⟨⟨Z805,Z4083,Z805,Z805⟩,Z1652,Z2382,Z3547⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
