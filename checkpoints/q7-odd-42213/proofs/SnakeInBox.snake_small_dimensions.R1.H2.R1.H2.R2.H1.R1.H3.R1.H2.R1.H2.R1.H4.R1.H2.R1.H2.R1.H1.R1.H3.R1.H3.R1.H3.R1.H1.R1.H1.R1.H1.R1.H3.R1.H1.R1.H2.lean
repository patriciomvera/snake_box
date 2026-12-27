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
private def s2722853 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136349911810076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 1695939) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 117659958689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 132506252353681) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 138553498501216) (lf 100615985488019) (lf 100615985488019)) (lf 16845856923) (lf 16846135515) (lf 3326251)) (node (lf 88521357615255) (lf 11806208974138999439392) (lf 1585320401457348640) (lf 3408249))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 11879653541) (lf 15906513101) (lf 69826572574767)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 186923151433748) (lf 141304224686273)) (node (node (lf 88520954929301) (lf 16644923512) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187741) (lf 53332555702301) (lf 3522881)) (node (lf 35736342749209) (lf 1630403) (lf 9445746397715736690848) (lf 3441023))) (node (node (node (lf 9740205138888510980100) (lf 16912769148) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7315267629) (lf 14966989007) (lf 16175177937)) (node (node (lf 99516071190675) (lf 1597566) (lf 99516071190675) (lf 99516071190675)) (lf 99517816152213) (lf 122610110881991) (lf 3293443)) (node (lf 102815008792731) (lf 9298023808194401632412) (lf 123709890863261) (lf 3391829)) (node (lf 106113677910173) (lf 47834058006599) (lf 1892455) (lf 85772107743256))) (node (node (node (lf 112711552868493) (lf 16107503728) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 62128917192781) (lf 1040439)) (node (node (lf 30238247673875) (lf 131955623329876) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 119311441666201) (lf 3424537)) (node (lf 85837127663781805736230924) (lf 106115691307167) (lf 69825364353055) (lf 3514795)) (node (lf 123708011454617) (lf 1477220814650114056) (lf 16711983305) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 11275583518) (lf 1335443) (lf 1335443)) (lf 1026919682631049378) (lf 1925339) (lf 139104396091621)) (node (node (lf 7674638256168252850312) (lf 131953610063926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 8855446076609906966672) (lf 139104127525053)) (node (node (lf 118208171532423) (lf 131956697071716) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311931) (lf 14967070875) (lf 3424565)) (node (lf 122606218076303) (lf 106115557105825) (lf 141302345490653) (lf 3539321))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 483373) (lf 13758931085) (lf 132507191861423)) (node (node (lf 29139004465171) (lf 13422362691) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 121510330785941) (lf 141303956119745)) (node (node (lf 720660063086346376) (lf 136355548954736) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 105181121531399715726917660) (lf 3293511)) (node (lf 53330676293663) (lf 55530505183301) (lf 1876069) (lf 85771570872336))) (node (node (node (lf 110511187370119) (lf 12215189558) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 16040714439) (lf 2056403)) (node (node (lf 117110136283283) (lf 125357748158536) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 999917878962176150) (lf 3449251)) (node (lf 102815008776339) (lf 35738356211743) (lf 139103053717661) (lf 3539285)) (node (lf 123705863954585) (lf 98531217821735768159698950) (lf 15503777959) (lf 98966247473176))) (node (node (node (lf 1171471) (lf 100067638165556) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 62128917192721) (lf 2039929)) (node (node (lf 30238247673863) (lf 123159664394326) (lf 30238247673863) (lf 30238247673863)) (lf 66524816023605) (lf 136903762026697) (lf 3277083)) (node (lf 121508719763613) (lf 864796144299262110) (lf 123710025162959) (lf 3457381)) (node (lf 8265006124671624773776) (lf 14027399365) (lf 16712081577) (lf 11275567132)))) (node (node (node (node (lf 1409359877) (lf 109961766567966) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 7315529805) (lf 139104127590573)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 14698586323) (lf 1139548160517701820)) (node (node (lf 7895918115861830975622) (lf 15435915366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738221977629) (lf 53332555817045) (lf 3211577)) (node (lf 8191210140627843104918) (lf 1153027620231151792) (lf 141302345490593) (lf 3416479))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 5436465223) (lf 1974385)) (node (node (lf 46731190542357) (lf 15302418532) (lf 46731190542357) (lf 46731190542357)) (lf 33538661720085) (lf 990910679573217476) (lf 1157563658807279808)) (node (node (lf 972865490711117960) (lf 16644030584) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557073053) (lf 123709890977949) (lf 3490121)) (node (lf 53328528777233) (lf 125907840344261) (lf 195719848296484) (lf 109960827043856))) (node (node (node (lf 110512261177481) (lf 13423149128) (lf 110512261177481) (lf 110512261177481)) (lf 15906218149) (lf 16040714383) (lf 1728691)) (node (node (lf 117110136348821) (lf 136352864600136) (lf 117110136348821) (lf 117110136348821)) (lf 104465887019174) (lf 123709622509781) (lf 3211529)) (node (lf 981871590655615122) (lf 69823350956063) (lf 1826911) (lf 3293533)) (node (lf 88521223381137) (lf 127008023109831) (lf 16712081639) (lf 109961363914776))) (node (node (node (lf 113810124972175) (lf 131953475846196) (lf 113810124972175) (lf 113810124972175)) (lf 8781505959783715618958) (lf 123709085573265) (lf 16980599003)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 11511308769138242404376) (lf 123709622395033) (lf 3359007)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 122609976598687) (lf 3211631)) (node (lf 1368227) (lf 7969930299079227113608) (lf 1117024664285675688) (lf 13087506460)))) (node (node (node (node (lf 1105927) (lf 125354929586206) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 7315628109) (lf 69826572574823)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 14698569875) (lf 141304224751857)) (node (node (lf 10330320810210796666888) (lf 138553901154406) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661785629) (lf 53332555767885) (lf 3408193)) (node (lf 1318945) (lf 1153027620096835744) (lf 9445746397716005191888) (lf 3539325))) (node (node (node (lf 40133852209159) (lf 15436374118) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 6375989319) (lf 1657386792662171696)) (node (node (lf 29139004465157) (lf 16643981379) (lf 29139004465157) (lf 29139004465157)) (lf 1387139475112755220) (lf 990910679573102740) (lf 3195139)) (node (lf 50031738724379) (lf 139100905971885) (lf 123709890928845) (lf 3244363)) (node (lf 53330676293657) (lf 1026932878649893058) (lf 15906676901) (lf 126453501706256))) (node (node (node (lf 1155085) (lf 15302197348) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 62127843434569) (lf 991319)) (node (node (lf 954862087519248530) (lf 123159530176596) (lf 954862087519248530) (lf 954862087519248530)) (lf 855784546461073558) (lf 123709622509769) (lf 3457297)) (node (lf 1286173) (lf 106115691405495) (lf 53332690001951) (lf 3408225)) (node (lf 123705863938193) (lf 8486466157489772093634) (lf 16711999657) (lf 125354526933016))) (node (node (node (lf 927837191354310790) (lf 12214362166) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446929) (lf 123709085556881) (lf 2072701)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 12685107355) (lf 1794139) (lf 3195179)) (node (lf 34636696870935) (lf 11806208975238779568176) (lf 53332690051153) (lf 3457393)) (node (lf 55528894341157) (lf 1695949) (lf 1958123) (lf 125354795368476))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 1794255) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 123157516910646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 8855446076609906966728) (lf 1711436585126035516)) (node (node (lf 118208171532435) (lf 15033417824) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029082) (lf 14832853147) (lf 3211569)) (node (lf 105014166282391) (lf 106115691421857) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 10134560903) (lf 10604232734) (lf 10134560903) (lf 10134560903)) (lf 11342749833) (lf 14027432077) (lf 69826438291535)) (node (node (lf 15944596496403) (lf 136352327729216) (lf 15944596496403) (lf 15944596496403)) (lf 12282388627) (lf 186922681532436) (lf 141304224555201)) (node (node (lf 119307280507017) (lf 16913358972) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472891) (lf 68725987057693) (lf 3547567)) (node (lf 53328528793625) (lf 1728707) (lf 9445746396616225063072) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 1032227) (lf 84122371432583) (lf 84122371432583)) (lf 3020201997) (lf 16040730831) (lf 17248952529)) (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 122610110881943) (lf 3326211)) (node (lf 120407194837147) (lf 1564735) (lf 139103322218653) (lf 3424597)) (node (lf 123705863954589) (lf 56630151028807) (lf 7449927751) (lf 86871619387416))) (node (node (node (lf 112711552966797) (lf 16644374648) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 62128917192777) (lf 843863)) (node (node (lf 17044108140551) (lf 136353669906516) (lf 17044108140551) (lf 17044108140551)) (lf 66524816023607) (lf 136903762043033) (lf 3473689)) (node (lf 103914654638235) (lf 105015911309471) (lf 105785658223678075989245982) (lf 3539297)) (node (lf 123708011454609) (lf 1477224663142154248) (lf 16711983273) (lf 10201579544)))) (node (node (node (node (lf 1597587) (lf 100066161770526) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 136351656640566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 8855446076609906933904) (lf 1153060609606910172)) (node (node (lf 118209782210711) (lf 136354743648356) (lf 118209782210711) (lf 118209782210711)) (lf 33539064504349) (lf 14698569883) (lf 3473717)) (node (lf 122608365592719) (lf 141300197728417) (lf 123710025212065) (lf 3187075))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (lf 483375) (lf 15906480269) (lf 1080995317913796782)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 33538930286629) (lf 121510599237829) (lf 141303419248833)) (node (node (lf 972865490711134356) (lf 138554572243056) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557138605) (lf 105181121517887267174711324) (lf 3408201)) (node (lf 35736342732825) (lf 55531042054213) (lf 195720318328900) (lf 86871082516496))) (node (node (node (lf 110512261111943) (lf 12886278208) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 13893165199) (lf 2056371)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 972895731106496662) (lf 3514795)) (node (lf 120409073901723) (lf 69823350956087) (lf 139103053652125) (lf 3359063)) (node (lf 106113677910161) (lf 118211393167559) (lf 1071983720075411622) (lf 100065759117336))) (node (node (node (lf 87420906365063) (lf 105565196386356) (lf 87420906365063) (lf 87420906365063)) (lf 12819226767) (lf 123709085573321) (lf 25233924152)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119897) (lf 119311307448473) (lf 3326235)) (node (lf 121508719730829) (lf 860289795624386718) (lf 123710025162911) (lf 3506533)) (node (lf 8265006124671490523280) (lf 14564270277) (lf 16174882985) (lf 98966515908636)))) (node (node (node (node (lf 4630585349) (lf 116558836432926) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 5436448781) (lf 139104127393965)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 14295916691) (lf 1153060608667254972)) (node (node (lf 1253401) (lf 15772467302) (lf 1253401) (lf 1253401)) (lf 68723839311925) (lf 68725987057755) (lf 3326265)) (node (lf 8191210140627843104910) (lf 1153027620231151776) (lf 123709890961569) (lf 3441021))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 6376005711) (lf 62129856946257)) (node (node (lf 29138736029701) (lf 15435874371) (lf 29138736029701) (lf 29138736029701)) (lf 11363464596172608667668) (lf 990910679573217428) (lf 1157561459784024256)) (node (node (lf 17044376608787) (lf 16912466044) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472877) (lf 139103053766869) (lf 3539273)) (node (lf 53330676293661) (lf 125908377215173) (lf 1603340847750348836) (lf 117657408552976))) (node (node (node (lf 110512261243017) (lf 14228455508) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 8781650092566125265038) (lf 137454121795762)) (node (node (lf 810733705035423890) (lf 138551887888456) (lf 810733705035423890) (lf 810733705035423890)) (lf 104465887019158) (lf 119311441764553) (lf 3326217)) (node (lf 981886983952629915) (lf 69823216705567) (lf 69825498701915) (lf 3211615)) (node (lf 106113677893785) (lf 118211393151111) (lf 16175128777) (lf 116558433779736))) (node (node (node (lf 96217938911367) (lf 136351522422836) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 123709085556937) (lf 16980598971)) (node (node (lf 118207768879251) (lf 136353804124246) (lf 118207768879251) (lf 118207768879251)) (lf 11511308769138242387992) (lf 136904298930329) (lf 3522847)) (node (lf 8117414157133615939724) (lf 35738222010401) (lf 1008928926708908190) (lf 3285391)) (node (lf 1466531) (lf 647245) (lf 893035) (lf 116558702215196)))) (node (node (node (node (lf 1543577607) (lf 126454441230366) (lf 1543577607) (lf 1543577607)) (lf 11342766245) (lf 7315496973) (lf 62129856897103)) (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 1744981) (lf 141304224751841)) (node (node (lf 10330428900450345598996) (lf 15436071014) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723570810925) (lf 68725987057749) (lf 3440961)) (node (lf 18144022470681) (lf 565315) (lf 8302034753247350751392) (lf 3359103))) (node (node (node (lf 40133852209157) (lf 1925283) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 46732801187861) (lf 16644595832) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 1761367) (lf 3227907)) (node (lf 10404369013426366930962) (lf 139100905971869) (lf 139103322218709) (lf 3260747)) (node (lf 53330676293649) (lf 1026937276696404162) (lf 15369543845) (lf 131951059927056))) (node (node (node (lf 9887797121270329483268) (lf 15436415078) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 62128917192783) (lf 991287)) (node (node (lf 954862087519273109) (lf 125358553464916) (lf 954862087519273109) (lf 954862087519273109)) (lf 35737953558581) (lf 136904298930391) (lf 3277079)) (node (lf 51129237069845) (lf 106115691405471) (lf 69825498701903) (lf 3440993)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 15503794345) (lf 126454038577176))) (node (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (lf 11215908654132681342992) (lf 132505178579089) (lf 208915598770268)) (node (node (lf 100615582834823) (lf 126458870415456) (lf 100615582834823) (lf 100615582834823)) (lf 12819325083) (lf 6376104027) (lf 3244331)) (node (lf 86441664369572614550798358) (lf 11806208975238779568160) (lf 53332690051105) (lf 3482023)) (node (lf 55528894275589) (lf 1679555) (lf 1925347) (lf 126454307012636))))) (node (node (node (node (node (lf 1335431) (lf 10470015004) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 1925327) (lf 68727060930605)) (node (node (lf 7674638247921714299016) (lf 125356540198966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 8265082710607389065360) (lf 141304224768221)) (node (node (lf 118209782145171) (lf 126459138850916) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 14967070931) (lf 3244337)) (node (lf 105014166282383) (lf 141300197744817) (lf 1585320401457250336) (lf 3473785))) (node (node (node (lf 11208302727) (lf 1376291) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 14832738501) (lf 69826438291503)) (node (node (lf 29138736029715) (lf 138551351017536) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 1531274456545656852) (lf 141303956250849)) (node (node (lf 88520954912905) (lf 1032299) (lf 88520954912905) (lf 88520954912905)) (lf 103916399665309) (lf 68725718556749) (lf 3211591)) (node (lf 35736342749201) (lf 1859779) (lf 15504023779) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 1335422) (lf 92918464454791) (lf 92918464454791)) (lf 7315234829) (lf 14027448463) (lf 9445818464107209818288)) (node (node (lf 99516339626131) (lf 117661166649416) (lf 99516339626131) (lf 99516339626131)) (lf 103366241173668) (lf 119311441649815) (lf 3350935)) (node (lf 102814874558611) (lf 35738356244511) (lf 139103053717709) (lf 3473749)) (node (lf 88521357598865) (lf 56630687899719) (lf 15504007335) (lf 10939990040))) (node (node (node (lf 112161729937549) (lf 16912810108) (lf 112161729937549) (lf 112161729937549)) (lf 12819226791) (lf 53331750363153) (lf 843831)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 123709622493385) (lf 3490073)) (node (lf 86322065875085) (lf 105015642808479) (lf 123710025195735) (lf 3391845)) (node (lf 8264866511433774596240) (lf 1477224663142137864) (lf 15369576617) (lf 86871887822876)))) (node (node (node (node (lf 106663500726406) (lf 105563719991326) (lf 106663500726406) (lf 106663500726406)) (lf 96218610196615) (lf 1679437) (lf 139104396091565)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 8855446076609772716176) (lf 1153060609606910140)) (node (node (lf 118209782145159) (lf 138553766936676) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860085) (lf 9224371956933029675162) (lf 3506485)) (node (lf 7010483411371519295630) (lf 141300197630113) (lf 123710025179297) (lf 3219847))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 1080995317913600174)) (node (node (lf 15944596496389) (lf 14362894422) (lf 15944596496389) (lf 15944596496389)) (lf 33538930286613) (lf 121510599237781) (lf 1157563659344281824)) (node (node (lf 972861642219094152) (lf 16107159664) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557138589) (lf 123709890978005) (lf 3424585)) (node (lf 53328528777241) (lf 55531042086981) (lf 195720318328868) (lf 11275468816))) (node (node (node (lf 92919001391241) (lf 1376323) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 16040845519) (lf 1859795)) (node (node (lf 117108525703317) (lf 13422649416) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 999917878962077846) (lf 3547567)) (node (lf 120409073868947) (lf 35738356146207) (lf 8265136760400524181660) (lf 3178845)) (node (lf 123705863954577) (lf 127008023060679) (lf 16711999717) (lf 105563317338136))) (node (node (node (lf 113809185431687) (lf 117659824472116) (lf 113809185431687) (lf 113809185431687)) (lf 16040583343) (lf 114912858284177) (lf 17249018073)) (node (node (lf 84023517546408279781031942) (lf 126458199326806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023577) (lf 136903762026649) (lf 3490077)) (node (lf 6936696433977169445004) (lf 1581121) (lf 123710025097375) (lf 3539301)) (node (lf 303139) (lf 119310502109321) (lf 16711753897) (lf 100066027552796)))) (node (node (node (node (lf 2483134469) (lf 117658348077086) (lf 2483134469) (lf 2483134469)) (lf 127005875364007) (lf 6241755205) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 14698602707) (lf 69826438225983)) (node (node (lf 31337759285257) (lf 131956831289446) (lf 31337759285257) (lf 31337759285257)) (lf 68723839311917) (lf 53332555816989) (lf 3350935)) (node (lf 8191210140627843072142) (lf 9445602264933595480224) (lf 141302345474209) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 15302156388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 7449747535) (lf 62129722499121)) (node (node (lf 46730922074117) (lf 15436636262) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674337476644) (lf 972894631594852500) (lf 3162371)) (node (lf 32437673631771) (lf 139101174472861) (lf 121510733455517) (lf 3162443)) (node (lf 35736342700049) (lf 125908377247941) (lf 15369789605) (lf 123154966773776))) (node (node (node (lf 900803498022609030) (lf 14362673238) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906218125) (lf 1712209) (lf 1040505)) (node (node (lf 954848893111279762) (lf 13422805064) (lf 954848893111279762) (lf 954848893111279762)) (lf 100617260679318) (lf 136903762043093) (lf 3178765)) (node (lf 981886983818403986) (lf 69823216672799) (lf 53332690034719) (lf 3318163)) (node (lf 123705863938201) (lf 127007486173319) (lf 16175128745) (lf 117657945423896))) (node (node (node (lf 113810124955783) (lf 12080627764) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446959) (lf 114912724066449) (lf 16846119099)) (node (node (lf 87421443301511) (lf 138552827412566) (lf 87421443301511) (lf 87421443301511)) (lf 4228341787) (lf 136903761928345) (lf 3227941)) (node (lf 8117414157133615890572) (lf 35738221944865) (lf 1004422578034032798) (lf 3375473)) (node (lf 1859747) (lf 745551) (lf 909419) (lf 117658213859356)))) (node (node (node (node (lf 4764803079) (lf 131951999451166) (lf 4764803079) (lf 4764803079)) (lf 11879653543) (lf 14027432133) (lf 62129856897071)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 51132995510293) (lf 141304224751809)) (node (node (lf 10330428900450345598984) (lf 16107044971) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570810909) (lf 53332555767837) (lf 3473729)) (node (lf 35736342749213) (lf 581699) (lf 9445746397716005191840) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 7449862223) (lf 1657386792661942320)) (node (node (lf 46732801122309) (lf 16913031292) (lf 46732801122309) (lf 46732801122309)) (lf 11363464596172608667668) (lf 1540282755446259734) (lf 3252619)) (node (lf 10404369013426501148690) (lf 139100905906333) (lf 123709890928797) (lf 3293515)) (node (lf 88521357631641) (lf 1026937276964839618) (lf 130307497435301) (lf 136349106503696))) (node (node (node (lf 95118293082253) (lf 1376363) (lf 95118293082253) (lf 95118293082253)) (lf 3288719375) (lf 53331750395977) (lf 1040487)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 123709622509721) (lf 3375385)) (node (lf 85835946946058649289785356) (lf 106115691372719) (lf 53332689936415) (lf 3473761)) (node (lf 106113677861009) (lf 1646665) (lf 16712081637) (lf 131951596797976))) (node (node (node (lf 26939175837705) (lf 109963377180726) (lf 26939175837705) (lf 26939175837705)) (lf 106114751783081) (lf 132506252353737) (lf 208915598770236)) (node (node (lf 118207768879239) (lf 131956428636256) (lf 118207768879239) (lf 118207768879239)) (lf 16845889723) (lf 6241869851) (lf 3260715)) (node (lf 86441664369572614550798350) (lf 11806208975238779502624) (lf 1585320401457348688) (lf 3539313)) (node (lf 10773348923200854310916) (lf 1794253) (lf 2056427) (lf 15771861020))))) (node (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (lf 1026915284316102818) (lf 1794243) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 8855378520966094717072) (lf 141304224522429)) (node (node (lf 100615985488007) (lf 15772450916) (lf 100615985488007) (lf 100615985488007)) (lf 35738222026805) (lf 16846151899) (lf 3391797)) (node (lf 122608365609119) (lf 141300197744801) (lf 1585320401323032608) (lf 3506553))) (node (node (node (lf 13355786375) (lf 1376419) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 46730922074131) (lf 12885934144) (lf 46730922074131) (lf 46730922074131)) (lf 6863008549520194945170) (lf 1531274456545656852) (lf 141303956250817)) (node (node (lf 119307280490633) (lf 1925246) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021045) (lf 68725718556701) (lf 3227975)) (node (lf 53328528793617) (lf 1613893) (lf 8634112179769926238370) (lf 83572547584016))) (node (node (node (lf 92919001325703) (lf 12080971828) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 14966972615) (lf 2056419)) (node (node (lf 117108525670547) (lf 123158724870216) (lf 117108525670547) (lf 117108525670547)) (lf 103366241173652) (lf 999917878962176198) (lf 3416479)) (node (lf 120407060603027) (lf 69823350956091) (lf 121510330736797) (lf 3490133)) (node (lf 106113677910169) (lf 56629748359175) (lf 16040911047) (lf 11275534360))) (node (node (node (lf 112161730035853) (lf 1376382) (lf 112161730035853) (lf 112161730035853)) (lf 11745419407) (lf 62127843385361) (lf 712759)) (node (node (lf 47830836387863) (lf 14228111444) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542169) (lf 136904298930389) (lf 3522841)) (node (lf 103914654638229) (lf 864796144299327662) (lf 123710025195679) (lf 3424613)) (node (lf 8265006124671624773784) (lf 13490512009) (lf 16712081609) (lf 10940022812)))) (node (node (node (node (lf 872488965) (lf 13087522846) (lf 872488965) (lf 872488965)) (lf 100616656707719) (lf 6241787981) (lf 139104127590605)) (node (node (lf 1812127763) (lf 12214845494) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 14430150867) (lf 1153060609606779068)) (node (node (lf 6715326495144419672198) (lf 15301853284) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738221977645) (lf 1810525) (lf 3522869)) (node (lf 8191075032088930599054) (lf 869299194305052832) (lf 123710025113761) (lf 3391869))) (node (node (node (lf 11208417415) (lf 14228414548) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (lf 31339638464533) (lf 119311307415701) (lf 1157563659344281792)) (node (node (lf 972865490711134344) (lf 138555109113976) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472885) (lf 139103322218715) (lf 3457353)) (node (lf 35736342732817) (lf 117111747322053) (lf 1603340847750348836) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 1597608) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 14966972559) (lf 1859763)) (node (node (lf 117110136316053) (lf 131954818023496) (lf 117110136316053) (lf 117110136316053)) (lf 105015642742935) (lf 999917328870719638) (lf 3178761)) (node (lf 837756402579759250) (lf 69823350956079) (lf 9298167940976811278492) (lf 3277149)) (node (lf 123708011454623) (lf 118210990497927) (lf 15504023721) (lf 13087473688))) (node (node (node (lf 96217938927759) (lf 126455917625396) (lf 96217938927759) (lf 96217938927759)) (lf 16040452239) (lf 132506252353743) (lf 17181909208)) (node (node (lf 87421443301523) (lf 15772336214) (lf 87421443301523) (lf 87421443301523)) (lf 11511308769138242404404) (lf 136904298930377) (lf 3522845)) (node (lf 8117288054694580748428) (lf 35738356228129) (lf 122610245099679) (lf 3178861)) (node (lf 1351843) (lf 13490495625) (lf 1117024664420122824) (lf 105563585773596)))) (node (node (node (node (lf 4630618117) (lf 123155906297886) (lf 4630618117) (lf 4630618117)) (lf 127005875298439) (lf 5167947789) (lf 1957999)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 8855234388183685070992) (lf 14430134419) (lf 1720444884026638398)) (node (node (lf 31338296188937) (lf 136354877866086) (lf 31338296188937) (lf 31338296188937)) (lf 68723839311901) (lf 68725718605909) (lf 3375425)) (node (lf 8191210140077751713934) (lf 1153027620231053472) (lf 141302345441489) (lf 3506557))) (node (node (node (lf 1122313) (lf 15435874339) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 5436465167) (lf 1657386792662171728)) (node (node (lf 46732801155093) (lf 16107044931) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674337476628) (lf 990909030104334484) (lf 3187075)) (node (lf 50029859676187) (lf 103915996946589) (lf 139103053766813) (lf 3195211)) (node (lf 53328528744465) (lf 954875284611965122) (lf 125909316706469) (lf 125353990062096))) (node (node (node (lf 900812294115631238) (lf 15033761888) (lf 900812294115631238) (lf 900812294115631238)) (lf 8707709976289488437388) (lf 53331750412361) (lf 991335)) (node (node (lf 954862087250813074) (lf 117661971955796) (lf 954862087250813074) (lf 954862087250813074)) (lf 104465886920854) (lf 119311441764505) (lf 3293453)) (node (lf 981886983952621714) (lf 69823216607263) (lf 69825498701911) (lf 3375457)) (node (lf 106113677893777) (lf 127008023044231) (lf 16711999689) (lf 123155503644696))) (node (node (node (lf 927837190414786694) (lf 105565330604086) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446957) (lf 132506252353741) (lf 1135045110511911098)) (node (node (lf 100615985504407) (lf 14362329174) (lf 100615985504407) (lf 100615985504407)) (lf 12819341499) (lf 9150593986187708924056) (lf 3309861)) (node (lf 1302559) (lf 96716463925156082222497824) (lf 1843297) (lf 3408241)) (node (lf 1351717) (lf 12175328519692063703106) (lf 1941739) (lf 123155772080156)))) (node (node (node (node (lf 1543626759) (lf 136350046027806) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 14832771277) (lf 69826572574799)) (node (node (lf 7748434236364146507923) (lf 15772155968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 186923151433796) (lf 141304224686305)) (node (node (lf 10330428900450345582600) (lf 16643981419) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115557187765) (lf 68725987057741) (lf 3506497)) (node (lf 53328528793629) (lf 1614019) (lf 9445746397716005126304) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 16644333688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288702989) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 86321931657363) (lf 1032259) (lf 86321931657363) (lf 86321931657363)) (lf 103915996995749) (lf 119311441748119) (lf 3260675)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 139103322218701) (lf 3342667)) (node (lf 88521357631633) (lf 1630279) (lf 1062975421309026468) (lf 9664708624))) (node (node (node (lf 112710479126669) (lf 1925288) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 62127843418185) (lf 1040471)) (node (node (lf 17044108140563) (lf 15772319828) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136309) (lf 136903762043081) (lf 3408153)) (node (lf 85837127663781805736280084) (lf 106115691372703) (lf 69825498701855) (lf 3490145)) (node (lf 123705863905425) (lf 1477224663142154308) (lf 16175112361) (lf 136349643374616))) (node (node (node (lf 82209907429036952849072136) (lf 116560447045686) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524493969) (lf 123709085524113) (lf 208915598639164)) (node (node (lf 118209782161559) (lf 136354475212896) (lf 118209782161559) (lf 118209782161559)) (lf 12550824091) (lf 14967087323) (lf 3309867)) (node (lf 86441664369572614550765582) (lf 11806208975238511067168) (lf 12986944728738600452128) (lf 3252619)) (node (lf 99517413531813) (lf 1925325) (lf 1941613) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6a49ac2e31091 0xb4a49bc6e10f06 0x93c0b649398536 0x1e4c33d493b849a) (w 0x1e443b246c98d92 0xada49fc777127b 0xcb41634941816e 0x25163ce874a9287)) (q (w 0x1d644a3c7910f1d 0x16044a5c67b1293 0x5d417c8156929b 0xa8c1b3494f82de) (w 0x1e743cd4367854a 0x4fc062816c92a3 0x15a41e584cc92a7 0x19ec4a3877692ab))) (q (q (w 0x2bc15b49578c6e 0x5524adc31112b3 0x22624aec2a30542 0x8da4afc69d0d36) (w 0x4ba4b0c35b06c2 0x13d44614963838e 0x13ac471496589da 0x12ca4b2c96511a2)) (q (w 0x1e4438c4967819e 0x24cc34e88a692d3 0x25b63c6873692d7 0x1e6c4b7c79d0ead) (w 0x1e0c38449718b0a 0x1b2c3af85848e13 0x24c24bac71f12e7 0x1c1c15d497792d6)))) (q (q (q (w 0x25e61be87190d8e 0x1d644bdc7910e81 0x1d2e4b7874a92fb 0x25be36387590b0d) (w 0x1d024bfc2df0571 0x1c641be496f92de 0x1d7e3b0875e9303 0x25d41be49838e3e)) (q (w 0x261e4b48706930b 0x1d7c2c1498986ee 0x1c1c15c498b8f46 0x263e1e684ca931b) (w 0x13224c8c7830e85 0xebc25849938ad6 0x265e1e784cc932b 0x8da4ccc79d0e2d))) (q (q (w 0xebc25c499b850e 0x267e1498398933b 0x1a424d0c1bd031d 0xb6c15949a38856) (w 0x214c06788468567 0x1dd63ce8774934b 0x239a365c6cb0dd9 0x1cf2376c875019e)) (q (w 0x8b41fb86ff0eaa 0x26a610782d4934f 0x3244d5c29f058d 0x26be1498390935b) (w 0x1a3a4d8c3cf0019 0x1b1438049b3865e 0x123c2594701845a 0x26de10782d6936b))))) (q (q (q (q (w 0xa8c16949b986be 0x26f610780349377 0x8da4dfc65f1261 0x152425949c18ce6) (w 0x271614d82c69387 0x1c1a4e3c247046d 0x22ec00649c98f22 0x182c34948bb907e)) (q (w 0x27363b0870c9397 0x128c15c89cf8e8e 0x138427a88f293a3 0x234427188c489eb) (w 0x1dec3a249d389ea 0x16c425189d58ed2 0x27661e784ca93af 0xb1a4edc5090ae5))) (q (q (w 0x82c16b49dd8676 0x1b1c3a084a293bf 0x26664cc879a93c3 0x129a4f1c9870701) (w 0x1d843a349e592de 0x26c61d089b08e8f 0x13324f3c5910d1d 0x194416a49e98ad6)) (q (w 0x27b6338850c93d7 0x8b24f7c53f0b31 0x1dd43cd46ff8dfe 0x12640a3850c8eeb) (w 0x74c06581308933 0x201c407800c8f37 0x7cc16a8828900f 0xa6c4ee480f83e2)))) (q (q (q (w 0x3ec078800c93bb 0x27ce460888f13e3 0x27d60e983350731 0xadc384c7090f25) (w 0xc744fcc67f13ef 0x1e4a4fdc0af0a46 0x1c2433f49fd8f06 0x19fa4ffc2bd0e13)) (q (w 0x261c15b4a018a46 0x28163bb863e9407 0xdec3c7c9690f1d 0x28265018380940f) (w 0xc7429187090569 0x283628784b09417 0x6a4507c35106fd 0x1cb63c1872c9423))) (q (q (w 0x16141f18a138eb6 0xc9c19c8236942b 0x285e4a5857c864f 0x161c50cc9490cfd) (w 0x1b1c3b285aa9437 0x287614d82c88ecb 0x161c50fc97d093d 0x50c29b850c9443)) (q (w 0xca419e82369447 0x1b0e36286c28653 0x1cd2362c29f013d 0x28961fb86d50f16) (w 0x289e3638741093d 0xb1c1b1824d046d 0x28a614d89390592 0x8da4d5c0c51355)))))) (q (q (q (q (q (w 0x2ec2504a2b8542 0x118c2c24a2d8a3a 0x28c64a48586945f 0x1602519c3590725) (w 0x281c33f4a3592fa 0x28de4c3837a940f 0x2dc2504a39856e 0x28f623185869477)) (q (w 0x19f250cca190b01 0x197c4334a3f8f1e 0x290e33088889483 0x1cc2522c6611091) (w 0x1b3437347318ec2 0xe5c19889608dcf 0x1612523c1c10732 0xeac24f4a4988d2))) (q (q (w 0x1fae05887ea9497 0x129c526c9910f25 0x1c244a04a4f8cf6 0x1d1c2504a518626) (w 0xc4c529c67f0f2e 0x252ac0b70a36 0xe4235dc6bd0d76 0x64235ec26504c2)) (q (w 0xc1433f4a578282 0x296e33388f694b3 0x46a52ec31313f1 0x28ac1694a5f81ba) (w 0xb12530c1f1042a 0xb9c52e4a638536 0x1a9c4254a5d816e 0x299642c860110c2)))) (q (q (q (w 0x21da366c6cd0e1d 0x284c2c3470f8cc2 0x1b1c3a084a094cf 0x161c534c7590e83) (w 0x29b623183de94d7 0x29aa37dc6fb0459 0x1b243a14a6f88c6 0x1ce639c83f68d93)) (q (w 0x22123a1c31f046d 0xc9411b4a718cc2 0x1e3c3414325866e 0x1de63bd87788f1f) (w 0x161c31f8a738eba 0x29de50983de94eb 0x29e623183ab0b0e 0x24b253dc3ab07bd))) (q (q (w 0x47a53ec9330d32 0xeac2514a7f806e 0x2a0e28e89e49503 0x1e4638387910dbd) (w 0xb1a4b4c9691319 0xb84434498d849a 0xb74435486985ce 0xae2434c86910ee)) (q (w 0x1dec397486b816e 0x1faa542c6e30e5f 0x27415347eb816e 0x29ec542811a854f) (w 0x29ec5098584950f 0x118c23487b09513 0x2a2e01e87ac8f63 0x2a3608f89370b0d))))) (q (q (q (q (w 0x128c547c97b0dbd 0x1adc35a80009523 0x1ade330888c8d6b 0xb1a549ca8f0941) (w 0x198447b4a5994b2 0x2124170884a952b 0x2a6632f8854952f 0x1c6c370c7830dc1)) (q (w 0x2a761bf811b1537 0x2a7e28e8a351459 0x2a86478865f1259 0x47a551ca4110a9) (w 0x123c2644aa58076 0x2aa60df8174954f 0x1b1e3638707056d 0x219a383c66710a9))) (q (q (w 0xd2c5034aab8cc2 0x2abe2318a1a955b 0x21a558c13f02e1 0x199c3fa4ab380ba) (w 0x1b944e682b6956b 0x2ade06e89cd8236 0x1d2e25e874b0b09 0x2ae642a855710cd)) (q (w 0x2aee063813f013d 0x161a55ec70d056d 0x14743f449839306 0x2b0632f8932957f) (w 0x22404084230905 0x2b164b78a2c9587 0x1282563c65f121d 0x132442a4ac98142)))) (q (q (q (w 0x28de51b82b49597 0x2862384c7090575 0x1fd2566c31d033e 0xbfc3294acf8cbe) (w 0xc6c33e43018602 0x25b43a94ad18c0a 0x1da2b1c56307ee 0x14c098407784ce)) (q (w 0x1d0e19587428ea7 0x285a4b6c24d0681 0x138c54c4ad38a46 0x23ac333888495ab) (w 0xc4c4fb867c95af 0x220a56cc601016e 0x15ac2cd4adb8cce 0x2b7e21f859a95bb))) (q (q (w 0x2b8618b81ab0701 0x18041d586c9093d 0x18041d58a4e8d93 0x2b8e0588527149f) (w 0x16aa572c6010cf9 0x2b9e3c987830ece 0x294a574c0f705a5 0xc7405d8a538a4e)) (q (w 0x24002811095d7 0x2bbe29384a095db 0x19ba578c09101a9 0x91c1624af389b6) (w 0x2bd6125868d0c96 0x18f21f1c46707c5 0x139c33747758eea 0xda257cc6a915ef))))))) (q (q (q (q (q (q (w 0x2bca57dc22f0462 0x27f43b34afd8d52 0xd024fec5b30cfa 0x1594263434185ee) (w 0x125c2654aff892a 0x22ea581c1051603 0x16342654b05820a 0x248c3a1458d899e)) (q (w 0xcc411b4923865e 0x2c45294b078642 0xa7410382c49613 0x76c1cc4b0b8462) (w 0xc401982d4961b 0xb1c04888ba961f 0x18944d34b118536 0x99410c46238c46))) (q (q (w 0x19444f582d30c4b 0x2c56012812e9627 0xb541698b0f0c49 0x2c1a312c0ff0996) (w 0x2c5e1cb839906ba 0xa1411b8b071465 0x168a519cb17051e 0x1d9a58cc53f08e6)) (q (w 0x4dc0af47678f06 0xe6414789608f07 0x3fc4074b1b8726 0x1682312c625163b) (w 0x167258fc46f0ad2 0x27f2590c5650a62 0x2c5a4fec3ab0c02 0xb52591c237051a)))) (q (q (q (w 0x1da2592c4cb0b92 0xbdc4b647698ef6 0x25824b6c2c9058e 0x2c9e1c98399051a) (w 0x2ca61a180dd05a5 0x8da595c64b058d 0xe641ac835d051e 0x8541684b2d8726)) (q (w 0x2cc61ac8236965f 0x1322599c1410605 0x13445534b358b26 0x2ce60a08170966f) (w 0x27c24e3c263138d 0x12d24f8c0ff115a 0xdac1c74b3b819e 0x2cfe32782c4967b))) (q (q (w 0xb225a0c46707c9 0x123c59d4b438c9e 0x2d1e21085a2968b 0x1d0a361c6c30001) (w 0x9416a4b49850a 0x2d3610b82d49697 0xe641cb835d0e85 0x2d460378194969f)) (q (w 0xda25a9c06b0111 0x149c33f4b5585ee 0x24e413282d496af 0x19cc11b82658536) (w 0x24e41328b5496b3 0x26364c682c896b7 0x1c825aec5950261 0xd441be47218e46))))) (q (q (q (q (w 0xb5c133819496bf 0x98416b4b6186ca 0x2d96233863e96c7 0xb1c1328a2916b5) (w 0xecc1034a298536 0x19ba5b3c2c9096a 0x25841cb4b698d52 0xc06a4b6b839e)) (q (w 0x2dbe01782d096db 0x2c723d3c4670f4d 0x14ec2594b1d859a 0xccc191823696e3) (w 0x2dd62e5891696e7 0xe5a5bbc0bb15dd 0x172a5b1c35d16c6 0x1c8c3794b798c2e))) (q (q (w 0x2dee07b812a8de7 0x1fea5bec659137d 0x2cb25bfc919062e 0xe625a4cb4f1692) (w 0x24325a7c32b051e 0x81a5c0c8d30756 0xac03b4b83849e 0x1de0f78b828057)) (q (w 0x18ba2fec5fd0ced 0x17e4315462f8bf2 0xf661d083d88c57 0x169a1edc3a107b5) (w 0xe7c1de43a5874a 0xede1cf83b6877b 0xeea1dcc39f0771 0x13644aa43bb873e)))) (q (q (q (w 0x8660f882188b4f 0x1852316c5f90c59 0x7bc10346158bee 0x8260f78208840f) (w 0x2d12153c2ff054d 0x7bc4e342ff89ae 0x250e06589428cef 0xf22303c5f30c0d)) (q (w 0x17d431343c9873a 0x7b60f681fc8c4f 0x26e20fec2dd1281 0x21144f94955820e) (w 0x271e19c8af49373 0x2c9a4f9c2351615 0x148c56641cb8396 0x188e2fa8622959b))) (q (q (w 0x189257ac1d71645 0x1b040004625859a 0x1ae635c80008d83 0x8b2000c6bf0001) (w 0x1bf411646bf8df2 0x1be639a83f6845b 0xfda37ec73707ed 0x1cf41fb47358e76)) (q (w 0xfde39f83f68e6f 0x1b62378c79d0de1 0x1d8437246d98ef6 0x1bbe39186ee8dcb) (w 0x1ae237cc78b0df1 0x1e3435f46b98f1a 0x1bf63c686fc8d7f 0x1c9a37ac77f0de9)))))) (q (q (q (q (q (w 0x1dcc00047238efe 0x8b63b9822c8003 0x1b5a393c7730e69 0x1d5439446d78eaa) (w 0x1cd63aa87508e53 0x1cda360c7550d81 0x1c5437547378eaa 0x1b4e38a86d28dd7)) (q (w 0x32389c7150e25 0xe8c00644018802 0xe7e1cf800c8747 0x321d0c3a10019) (w 0x101c00643fb87f6 0x1c56427800c880f 0x3239dc8b10019 0x2244006473d9156))) (q (q (w 0x1d4645e800c8e7f 0x323aac8c10019 0x21ec0064761915a 0x1dee45a800c8ee7) (w 0x323bfc7cf0019 0x1fc4006478b915e 0x2e005840a801b 0x102a3c6c82d0815)) (q (w 0x20ec3c64007800e 0xe960fa83a48817 0x1c52153c1f3054d 0x20d439d4715904e) (w 0x1cf6417873c8e77 0x1d4239fc82b0e7d 0x21143aa47519082 0x1d8641887608eab)))) (q (q (q (w 0x1dea3b9c8290ee5 0x1f143bf477b9072 0x1e2e419878a8eff 0xb5a006c7e70019) (w 0x2634103478d94c2 0x2c45d479d8592 0xe7a3e7c921000e 0x22ea3f3c0fb01e2)) (q (w 0x1a3a3f8c0fb01e2 0xa62414c61504a6 0xa7c164429984c6 0x30c38a482b8406) (w 0x9e43008b64905b 0x243c1d588d49067 0x27ac10783a29077 0x20a6414868a909f))) (q (q (w 0x2b9243dc46f0b31 0x3c438a4891928e 0xa3459848ab81f6 0x22b61cc83930506) (w 0xa0c457c35d072d 0x28f2458c8ad16e6 0x37426548b58372 0x98c4f98236917b)) (q (w 0x23061cc8393138e 0x129a530c93d0b59 0x118c1f24b0b8162 0x2c9e05889e49647) (w 0x2a3c2534b318a3a 0x2c45a2c11f151f 0x299c1f24b658a3a 0x2e0e2a884ce94cf))))) (q (q (q (q (w 0x1a4c347824b1381 0x270626a866e8497 0x81a460c32f1181 0x1a3c32582c504a2) (w 0xa0c11b4b858d26 0xdc0454b87851a 0x38607086ba9713 0xfda5c5c54b02e5)) (q (w 0x132a5c6c45b08c2 0x15542c04b8f8c92 0x18f434a85849723 0x17cc2fa86388d2b) (w 0x15bc24a8a228c73 0x1b9c3be4a238ce2 0x125c081809e9727 0x31409f829f172b))) (q (q (w 0x24845c387bc972f 0x27cc5c34b99907e 0x1d8c3be869493e7 0x3b400086da8d2b) (w 0x14642ad83f681db 0x1b6e5c685870b0a 0x42c5cdc35f05a5 0x207c5cfc29b173b)) (q (w 0x144424f4ba19116 0x2e962a985809747 0xd7c4114ba78a22 0x14445c84ba9911e) (w 0x29c06f811a9723 0x29a653485809757 0x2e9236dcba70db5 0x3442594ba58a2a)))) (q (q (q (w 0x26525d7c549175b 0x15bc3e74bb18a8a 0x28c3604bb38ae2 0x2ed632e89168147) (w 0x2c39f4bb7879a 0x1c3aa473f800e 0x1740404bb9924e 0x161a5dec06b1777)) (q (w 0x2e2408f446188c2 0x38607480e09713 0x265a074c10d0ea9 0x146c2c349978212) (w 0x2f0626984b2977f 0x22ea4ecc10913b1 0x2c125e1c1030212 0x28408f4b05821a))) (q (q (w 0x1be43b78606978b 0xc9a303c2410be6 0x1dbe0f885f904d2 0x1a0a33dc5f30cf5) (w 0xc2433f423d847a 0x2f1e19789c48613 0x1ce25e4c6e70f11 0xcbc5314bcb88ae)) (q (w 0x2f062478bc0979b 0x97612d825d02fd 0x19aa5e7c4190b55 0x123c25b4bd19792) (w 0x2eb62478bac97a7 0xb625eac46507c9 0x1c39d4bd7842a 0x90411e4bd98016)))))))) (q (q (q (q (q (q (q (w 0x123c269898e847b 0x2f76398878697b7 0x248e19788411245 0xb625efc1ef073d) (w 0x15442664be18216 0x1cfe44f873e97c7 0x153a44fc6510991 0xe825f2c4b5084a)) (q (w 0x1c3b04be78016 0xe423b0c8ef0016 0x284c1f24be986ba 0x189a5f5c5851427) (w 0x1322313c6970cba 0x26345b34bed960a 0x132a5b3c29f0192 0x2f4a5f7c3cf021a))) (q (q (w 0x1d8c1d386e7178a 0x189a5e2c58517d6 0x1bf44d38771068e 0x1dc654d811e8c4f) (w 0x26661bf89990d2d 0x207a5f8c6730d21 0x2ecc2664bf38216 0x8ec2d64bf59786)) (q (w 0x2fe61e885ca97ef 0x2fee19680d11389 0xee25fec40d0f9d 0x2ffe25984b5084a) (w 0x19cc3464c018192 0x30161038a629807 0x301e0fb830514c5 0x3012604c55f1431)))) (q (q (q (w 0x2d6e49c8b5b15f6 0x2862605c50f02e5 0x28fc1bd4c0d8a46 0x156c2a98736947f) (w 0x156c2a98738981f 0x14740588a689823 0x249c0058bb89827 0x123c26a84b29773)) (q (w 0x22f61df88bc982b 0x120a60bc6010c7d 0x146c2c04c19887e 0xa3c14282369837) (w 0x7cc0f782c4851f 0x307e0eb8398983b 0x308606e83bf099d 0x308e08f89370b09))) (q (q (w 0x15f2612c3d70995 0x146c5134a139426 0x30a619682ca984f 0x2f9e1e583cf17cd) (w 0x160a615c0c90741 0xe02616c63f14e6 0x181618a86050f1e 0x30b22fdc5fb0749)) (q (w 0xcec06a478f88d2 0x1a42617ca1d14c6 0x125c1d14c3184a2 0x30d602f81749867) (w 0x2cba61bc06f010d 0x1ac0404b2f86ca 0x110e221862c9873 0x16125eac03d17a9))))) (q (q (q (q (w 0x1fa261dc3df0872 0x30ea5d6c853175a 0x109c1dc4c3b88ae 0x30fe2ae8584987b) (w 0xe82620c20b05a1 0x138c3374c438122 0x311e2ac8808988b 0x2532624c75f0f0d)) (q (w 0x11ac2d04c4b8a46 0x255e30c8956989b 0x216a627c69b0cdd 0x19744334c518cba) (w 0x315632a886698a7 0x1c1a62bc65b1091 0x2152383c71501e6 0x31544314c598cb2))) (q (q (w 0x317607f8c5898b7 0x218a62fcc5310b5 0x162c4f34c618cb2 0x318e34f868a93cf) (w 0x19bc632c65510c5 0x9438a4c6790ce 0x31ae2798c4e98d3 0x4bc06c800300ad)) (q (w 0x132c013882c98db 0x3fc247812b025e 0x2dcc14788ae98df 0x316a596cb2d0646) (w 0x2bcc5514c7198d6 0x25b4455893898e7 0x31cc62d496d8536 0x31de2e6885898eb)))) (q (q (q (w 0x251c32e8ae510b6 0xd4413c837d0e32 0x316c352886710c2 0x1eb4425831718ea) (w 0x77c0f088090fd2 0x21940cc81c903aa 0x26943ce4c7598e2 0xc5c5294c79908e)) (q (w 0x2844d280cb0fd2 0x22ac52249a5908e 0x13cc43389a50256 0x2fc57587e8934b) (w 0x94416871510a6 0x18f2529c8ab05aa 0x132c54c4c7b8ef2 0x19441518715004e))) (q (q (w 0x22ac279886714a6 0x13cc455812b025e 0x198c42d4a53934a 0xb6c529884898fb) (w 0x219462a8863134a 0x12924d2cc7518e2 0x12962d5876b0e8e 0xf6a529c66310a9)) (q (w 0x2bf44254c71804e 0x269632f8855134a 0xb4c16b82a318d1 0x319263fc0ff18eb) (w 0x4ba4d2c867134a 0x20b44558c819696 0x216c5bc86969907 0x28543ab83c512a2)))))) (q (q (q (q (q (w 0x119443385570b0a 0xb5c3d683430362 0x94021802710a2 0x4bc32780370092) (w 0x31bc4558c8310aa 0x269442b8aab1092 0x2de606687e9105a 0xb7c4248c6f18b1)) (q (w 0x31be6378aa29907 0x177443084631425 0x143c21288510772 0x12d425983a707de) (w 0x1c5407984931572 0xdc0118c8310c6 0x215c5bc81310256 0xdc1f04b79934a))) (q (q (w 0xf1425e80dd025a 0x1d6c42d89450e5a 0xee42c085cd0eae 0x143c1d3819907ba) (w 0x12f625a84b3084a 0x1a5a4a2c3ef0969 0x218430c84691316 0xd542eb85e710b6)) (q (w 0x71c43387ad1012 0x212416d884b03ba 0x21444a2812d1156 0x215c259850f097a) (w 0x12f65bc8199134a 0x19fc4a2c9490b05 0x2194430831d08d2 0x1a7435387e90f5a)))) (q (q (q (w 0x25260cc81d303ba 0x22ac16a80250259 0x1fa429188649907 0x212c0e9869d1292) (w 0x1c54641884905b6 0x12f432884930cde 0x12f65bc89a510ae 0x12ec4d28ab910ad)) (q (w 0x111c27f800a990b 0x132c26480270742 0xb6c42488ab025a 0x12d44a484251096) (w 0x270460a848f0a1e 0x209c42f84bd10aa 0x12f64d2885716f2 0x132407e80f30e29))) (q (q (w 0x15446428855091e 0x219a25ec4bd190b 0x32264048c878abe 0x1a0a645c31315c9) (w 0xc4c573c60115ce 0x21442eb8c7c991b 0x32462e68c7c991f 0x98c04286431831)) (q (w 0x7a41b483fd00ce 0xb5c0c3857315f6 0xf4c019802d0542 0x132c2648bef161e) (w 0x269c1e0874a80cf 0x106c122834d02f2 0xf062318c2d130a 0x5e00b800f17d5))))) (q (q (q (q (w 0x61413582a106d1 0x85c01a82d705aa 0xf7c1df83c510b6 0x9d413b86fe830b) (w 0x4dc09983c10d82 0x5e2318017026a 0xb5c099c21718f9 0x1eb413c89850686)) (q (w 0x118c00b8809038a 0x6442e884d104a 0x19fc43240178332 0x5c43086990783) (w 0x1bbc4a3816102be 0x6642c087630eb2 0x19c42a8c8f0622 0x252442582db1092))) (q (q (w 0x49405089a510ae 0x1fa44168b790242 0x27aa00bc4bd019a 0xb6c42a88490266) (w 0x252400b884b091e 0x4844d288570cde 0x5e25e882d16f2 0x612033c48f00cd)) (q (w 0x16141d3875b0e5a 0x21444f584630962 0x197442d85d7042e 0x219c430806710aa) (w 0x215c337869d0d32 0x1a7433741338332 0x212416d884b030b 0x143c29188650266)))) (q (q (q (w 0x4944d28857002e 0x1fa44168b790242 0x5e64284bd019a 0x156442a80ff0991) (w 0x123c62c41258aa2 0x148c18e8a188267 0x20b66248584897b 0x316a566c55f1599)) (q (w 0x66425e4017802e 0x74c5bb87e896f3 0x3fc63f812e9833 0x2dea62ccc59185b) (w 0x156425088090142 0x146c60c8c2d10aa 0x3066623885496f7 0x3222616cc2d1571))) (q (q (w 0x1fa2616cc2d038e 0x215c61681d3153e 0x2cb63508b2c985b 0x214c4d28c2d18b1) (w 0xc7433f4c2d802e 0x2fc3a387e90f2e 0x9405087150942 0x311e097812b05ae)) (q (w 0x6644558c75025d 0x2dea616cc2d18b3 0x311c3ac894912f6 0x218442e884d0db6) (w 0x22ac433866f0d4e 0x21924a4cc590a36 0xbc43898949030a 0x215c0898c2d10c6))))))) (q (q (q (q (q (q (w 0xb3400b8853134a 0xab453442f186da 0x1eb24a4c51b1432 0x1fa44a48af5034e) (w 0x214c413885f159a 0x157c1ac835d002e 0x614432835f1012 0xbc443389a510ae)) (q (w 0x10c05f871495eb 0x69c097812b0f5a 0x2b344a487e91156 0x20242af801710a6) (w 0x215c0c2886506be 0x2bd41c38867134a 0x147453442f185e2 0x219c1788c649293))) (q (q (w 0x2bd634c866e85e3 0x146c231886510c2 0x19fa5bdc5810b0a 0x311e28d8c2d8626) (w 0x128c42d83ab18ed 0x219c1a886970c32 0x311c4328af510c2 0x25443ac894712f6)) (q (w 0x311e0d48b7b0eae 0x218413c8b5f10cd 0x146c33f4c5995ea 0x7443d68c5910ca) (w 0x2ec156812b0fd2 0x1c844a38c470142 0x3fc5bd87630eb2 0x5c4298a4110aa)))) (q (q (q (w 0x215c0d482e910c6 0x5e178884b134a 0x311e07f89eb0995 0x2144632c5d718bd) (w 0x212c1748863002e 0x1724589401785e2 0x3fc2668b0f13d6 0x156409288550ca2)) (q (w 0x215c41380170aa2 0x172462f4017934a 0x61c634812e824b 0x2c0c265865115d2) (w 0x49607b8125099a 0x61c09780270e29 0xb5416b84c90546 0x3dc0928c4713d6))) (q (q (w 0x5e00b88091546 0x2122092c66510b5 0x5e00b82f19556 0x8c38a829f1285) (w 0x32c0e9879b0256 0xeac02488508f37 0x16043ac8a270e2a 0x156456549438a36)) (q (w 0xeac5f54aab8aa2 0x1c54234804910a2 0x250c4328af510c2 0xa6c49a88631556) (w 0x20243d68651053e 0x6f40e880370f3a 0x215c095812d0332 0x1e6c42580cb134a))))) (q (q (q (q (w 0x214c42c8017108e 0x21944ee82f09287 0x29d2178c8470196 0x29d6300827908d2) (w 0x21441d584651441 0x146c53a88610bce 0x1e7414f87149443 0x32c0e881310046)) (q (w 0x212c0dd8a2094eb 0x211c42982f10f36 0x218c62e893485e3 0x250c53a87ad05e2) (w 0x212c4d2885710b2 0xbc600b88470f36 0xf162ac83c50e95 0x1734092474b88c6))) (q (q (w 0x250e4558849024b 0x212c455893510c6 0xbc400b88470f36 0x9c5f1898494eb) (w 0x2b2e1638057060a 0x2aac26583bf1429 0x214401b8acb0ca2 0x215407583c49557)) (q (w 0x3ae42883491556 0x9e40758a291091 0x1774428886108c6 0x217c2e6885b0bc2) (w 0x212c0dd807b104e 0x6f4404812d0f36 0x219a03dc0cb0256 0x2194182851b1812)))) (q (q (q (w 0x24d414d89dd058e 0x6f4404807b10c6 0x215c0dd8a750256 0x212c0658853134a) (w 0x5c42382f10f36 0x8c383884880f7 0x74409581311156 0x211c065807b0f5a)) (q (w 0x111c1ed407b802e 0x132c178c4c901d7 0x1c545298349892e 0x250c096804f0086) (w 0x1c52027c5cd10b6 0x71409580ef01ea 0x71407a812e878b 0x29bc43047078086))) (q (q (w 0x2842f085dd10a2 0x6cc429851d009e 0x287c6438b7a809f 0x250e42988510756) (w 0x157c50fc6190d2d 0x25444338a7586a2 0x321c2c04aab8eae 0x269442b81b30a3a)) (q (w 0x179c42d88611556 0x6cc28e89430bae 0x1fa43d6804f10b2 0x214c4d2885700f6) (w 0xf140608714809f 0x13c4048acb8e0e 0x13e00b88470f5a 0x2c4e31e8a730b0d)))))) (q (q (q (q (q (w 0x2dee13c84690c32 0x2bd442c8a2110c9 0x27922eec8530bba 0x21644288a218756) (w 0x2f8e42985cd0bae 0x2f8c42d8b7b10cd 0x14742ee886108d2 0x2dee05081b310a6)) (q (w 0x21425f1c1b30bb9 0x132c1df83e714f2 0x317642c879d0ca2 0x31a642d861910cd) (w 0x3e40968c5d0b9a 0x21442eb8c6898bb 0x127c64888590756 0x1d644bd8c5d10aa))) (q (q (w 0x161c3ae87790c7a 0x2f8c430846904f2 0x6cc429851d16f6 0x1ec3f489a510ae) (w 0x127e0278017108e 0x17342eb894310b1 0x2dee18b867e9287 0x216c0d98aab0b0d)) (q (w 0x177443084691286 0x1474027849f1012 0x269442b81b310a6 0x13e62d807b0fd2) (w 0x6c44048acb0f59 0x3f4097449f833e 0xc1419783c08bbb 0xf0405089c48783)))) (q (q (q (w 0x25ec4a384a11092 0x213436d87590cc2 0x19ba1e0c51d10ba 0xf0443086db8d4e) (w 0x212c4298867093e 0x315443182f30e26 0x44c03d87e9009e 0x5c42389a510ae)) (q (w 0x1ee0c28c60809f 0x1ec0f4846d0109 0x3d407e802910aa 0x91c024812d0262) (w 0x16ec03b82070772 0x2f7c2998545000e 0xa7c59d8967175e 0x217c16382cb0ca2))) (q (q (w 0x211c02780cf134a 0x16ec103407b802e 0x12e432882c903d3 0x1ec343833912ce) (w 0x211c02780cf18ce 0x126c63c407b802e 0x123c42a8c910ca2 0x179c57388608783)) (q (w 0x49442c83b908db 0x259c1d3850f084a 0x211c18283c11676 0x212403d8865002e) (w 0x13c425893510c6 0x15643c787ac8783 0x18044048855010a 0xdc407a80fd0052))))) (q (q (q (q (w 0x11b4096886106e6 0x12412385e707d2 0x109442c80770772 0xe9c5ef81e90a1e) (w 0xa7c59d8967024a 0xf0416382cb0ca2 0x215c424893510c6 0x211c02780cf134a)) (q (w 0x212c03d8865002e 0x12e40b4896c8053 0xb241638c6f03d2 0xa4067829b131a) (w 0x1ec00b8847009e 0x4c401187148053 0x124c163838b0256 0x81a03bc0cf0ca2))) (q (q (w 0xb244c686530b6e 0x211c0f48b3a82d3 0x211c102804f002e 0x8c0984371802e) (w 0xa6c62b43738256 0x140406781690783 0x1e6c59d84250a9e 0x1dc4b389a500f6)) (q (w 0x5c423804f0052 0x175c4ab885a87d3 0x21841dc8a65171a 0x1a9c092871310ce) (w 0xa6c43182f31092 0x13e4280816907d2 0x2cec4b384250a9e 0x1e6c3f4852300ee)))) (q (q (q (w 0x2174426802906da 0x33c4d288570226 0x219400b8847009e 0x1e6c3f4402980f6) (w 0x28640d4819f1096 0x3e409540778abe 0x15f42c38ab90332 0x20241e287ad08ca)) (q (w 0x19fc3cb875f00ee 0x2194067830510ce 0x5c423804f00f6 0xee2092c9a510ae) (w 0x194459d842506e2 0x13c06782c70596 0x19444b38017108e 0x211c02780cf058e))) (q (q (w 0x320c49a4169802e 0x1e6c164884b17be 0x12e43f486510926 0x215c287852312ce) (w 0x1ec43280cf134a 0x13c014866f10c6 0x5a2179c017108e 0x49617983dd024a)) (q (w 0x218c06783c1058d 0x211c02780290cde 0x1dc4334169802e 0x12409680f51012) (w 0x33c4138b670e2a 0x211c02789a510ae 0xbcc03d8865002e 0x5a4182812510a2))))))))) (q (q (q (q (q (q (q (q (w 0xa433788630266 0x28c43414017809e 0x195456a88628053 0x214a00bc01710ce) (w 0xeac513404f8942 0x128c15785b080ef 0x2ba203dc97b127a 0x1da42d8412586ca)) (q (w 0x148c5d641338e8a 0x305455141698a1e 0x148c3f480d105e7 0x214c2c083718a1e) (w 0x211c0dc87591836 0x1f1c176886305ce 0xdc442343c1802e 0x1f1c176886305ce))) (q (q (w 0xa6c52c4371802e 0xb9c423836d152e 0xfa600b87c7078b 0xfa40688b7b0fd1) (w 0x5c3e382e7108e 0xdc61b883c1128e 0xfa603e80810f59 0xf12236c48f0995)) (q (w 0x214c28d83c1128e 0x2b2400b87c706e2 0x214c28d83c112f6 0x31438a437186e2) (w 0x79c1f443c18fd2 0xd94135826306fa 0x16401b836d0686 0x316426f885084d7)))) (q (q (q (w 0x79c04087ad007a 0x198c42a810b1012 0x854133826110b6 0xdc02c826b05a2) (w 0x1b9c377811902c2 0x2c42c087630e42 0x27743f481b90aee 0xc9c13280dd060a)) (q (w 0x219442f829b058e 0xdb454b882706e2 0xb9c42382ed10c6 0x305202cc0170f8e) (w 0xb1c55189c10d0e 0x16442981e78536 0xdb454b837110ca 0xbb443182e7108e))) (q (q (w 0x2a5a02cc0170f8e 0xb9c423836d03ce 0x5c3e382ed10c6 0x1fa402c851d10a6) (w 0x211c1b68a9713ba 0x219400b87c705ce 0x32438a41e786e2 0x3144a487e884c3)) (q (w 0x28413088530e2a 0xb9c42381b903ce 0x294a135c0170f8e 0x6e453443c5821a) (w 0xfa600b87c70142 0x127e14d8b6f1271 0x41c16a821718a1 0xdb4602886715f6))))) (q (q (q (q (w 0x1a422dbc49f0536 0x99411b82fd0b72 0xbf642f8827040a 0x16dc2e6885b078a) (w 0x127c16183e90a1e 0xb9c423849b185e 0xdc4432836d152e 0x5c3e382ed10c6)) (q (w 0x1621e2c26b0006 0x2a5c1e289dd157e 0x1f1c173884706da 0x1661b88865002e) (w 0x2a5c135810d1531 0x219c00b87c706da 0x298c17e85b6878b 0x217c1e28265064e))) (q (q (w 0x127c1b88865104e 0x2a5c173884704d6 0x9ae00b87c706da 0xb542da85c50749) (w 0x1a1453183c50ca6 0x12b4254866f0d0e 0x16442981e704d6 0xa6c42f837110ca)) (q (w 0xb9c423836d152e 0x5c3e382ed10c6 0x79e1d58b0a80b3 0x291a135c6011295) (w 0x1c5217ec321170e 0xb4c1688091005e 0x27041028a648643 0xd741ac8853046e)))) (q (q (q (w 0x2714050832115de 0x2154424829b14c6 0x209c42f865f0cc2 0x1d644bd80591096) (w 0x2864182894d0b02 0xc8662d884710ce 0x27145fd80a1009d 0xc843f486611092)) (q (w 0x25ec02c884b108e 0x286418285810eb2 0x1734532404f90ce 0x215442d88531382) (w 0xab432f865d0942 0x16450c894d009e 0x16043ac897b18b6 0x173442d404f90ce))) (q (q (w 0x45450942ad8cba 0x2a62190c3ab094e 0xc8442983719382 0x1744428886108c6) (w 0x2164629885b0bae 0x13c432869d055a 0x1f1c2c0875912f6 0x219c02c884b002e)) (q (w 0x1a744e0404f98b6 0x16cc15588468643 0x21943008ae502d2 0x126c4e084d50d3a) (w 0x5a662d80591096 0x21540b484a310a5 0x25ec49e89470cbe 0x16145f58759022a)))))) (q (q (q (q (q (w 0x219c00b87c708c6 0x174462f4115809e 0x45662d811510c2 0x214c62d837110cd) (w 0x2a621b8c1150756 0xdc433684b1091e 0x4541d383ab10a6 0x13c2878c5b10ce)) (q (w 0x13c1568858809f 0xe62027cc5b10ce 0x316a08ac1d7170e 0x13e027885118ca) (w 0x9ea1b8c5d718a1 0x1da43bc863f17ee 0x211c4f9838e874b 0x217c11c831b12c2))) (q (q (w 0xbba18dc305104e 0xc6c4d3830d0cc2 0x1c441d2879515ca 0x187c31086fd0e06) (w 0x21643d6884b104a 0x12c2177c84d10ba 0x123c0b4831b874e 0x215449e894709aa)) (q (w 0xbbc31b865f0eee 0x144c28f851b10a6 0x21442318a170a1e 0x19a442c8a6506e2) (w 0x68c40481b70332 0x218400b87c7009e 0x212c34e88650d4e 0x5a64338c5b00b2)))) (q (q (q (w 0x5a2177c48f0961 0x5a64338c5b055a 0x1fa40b482fd0395 0x20240db87ad035a) (w 0x5c3e3804f0346 0x164425885f104e 0x21641d589d6809f 0xcdc53181f7040a)) (q (w 0x137c42980d510a2 0xc58784cd09aa 0x166050829b002e 0x172426780970e29) (w 0xd8c11b80590432 0x28a4132893905aa 0x2ae42af88090216 0x211c431829b10ce))) (q (q (w 0x212c54b82e705da 0x5c3e3882710be 0x291202cc04f0aa2 0x157c4048ab9173e) (w 0x5a602c8867009e 0x2ae217ec4d5154d 0xb5c3288033099e 0x322219bc55105a6)) (q (w 0x41c60c437186be 0x55219bc337021a 0x100c0cb81950382 0x137c10c83db04ce) (w 0xa8c26784c90b92 0xb4c16b86510542 0x2ae42af88090216 0x21241b8833710ce))))) (q (q (q (q (w 0x1f1c0b4884705ba 0x1640278551002e 0x157c5cf880882d3 0x16402788671572) (w 0xbac42382e51092 0x5c3e3816910c6 0x16601e8b40809f 0x215c3548af31531)) (q (w 0x5a662d8867009e 0x22c2133c53b0d25 0x31cc42b433783c6 0x212c1768863009e) (w 0xdc600b87c702d2 0x219a1d2c10d08d9 0x212c1768863055a 0xab600b87c702d2))) (q (q (w 0x434266856b16b5 0xf1614d8b0f09b6 0x2a5c17388471532 0xbb443182ad10ce) (w 0x5c3e381691096 0x1c521f4c04f10ae 0x2a5c32f8855020a 0x5c3e3816910ce)) (q (w 0xf0416344a987d2 0x2a5c14d8305062e 0x1a6c43282e7108e 0x212c176886306e2) (w 0x215c00b87c702d2 0x21421e0c3e9009e 0x9842eb88531502 0xb5451482190142)))) (q (q (q (w 0x1e4c254899104ca 0x18041f483c10cfa 0x218443282ad10b2 0xa6c1b886a50d36) (w 0xb9c176884710c6 0x215c0b4884b152e 0x217c00b87c7009e 0xeac2534017904e)) (q (w 0xc5411e8380809f 0xe4c17d867682d3 0x6b45b2423d8732 0xab6547811a84c3) (w 0xc562f685d907b5 0xdfa1b8c0af0235 0x273c15b43c185c2 0x12a60d38a4887d3))) (q (q (w 0xe6e1cd839d14d9 0xe7634f84810b3d 0xb2a2dac6d500b5 0x15a456f45b78406) (w 0x15a4235859a8b8b 0x19b605d82b68b93 0x5460e981c702a1 0x4aa342c3350d25)) (q (w 0x2640a84687838e 0x4b20a8c12d0262 0x14c0a846fd80a6 0x1c0e19a868e82a3) (w 0x19aa11ec23d0595 0x1524348471197ba 0x1e3e33088be8e27 0x1db22d0c4710b41))))))) (q (q (q (q (q (q (w 0x111c265479b8d9a 0x111c2b948278992 0x136c4c9485b8996 0x71402681289163) (w 0x12cc21284b4926b 0x252e5f284b29287 0x16024b6c7990cfd 0x176442649938346)) (q (w 0x131c01884c8934b 0x27761e984cc93af 0x27ce24784d513ad 0x132a509c109099d) (w 0x24fc31b4a27805e 0x182c1dc493f8b56 0x28415b4a318c12 0xd0c0348194948b))) (q (q (w 0x294e3c3866a80d3 0x2ec2388c7110735 0x133a52cc48f09a6 0x3344e14a6587a6) (w 0x2aae24784d7152f 0x1a3a55cc961071d 0x140c2594abf8c92 0x54627581510a16)) (q (w 0x265a285cb470d25 0x11cc2cd49978ad6 0x2b2e0d0837a9593 0x30414f8497013d) (w 0x18246014ad581e6 0x277607e89dc8c13 0x15944f64adf8ad2 0x2ba64eb83a095cf)))) (q (q (q (w 0x18f2577c6490d15 0x21e2585c27908ce 0x137c337478f8f1e 0x25c64b8869690f3) (w 0x22a5a3c0cd1829 0x11ee23d8b5b80be 0xfc25b2c1b306f5 0x3f426680490882)) (q (w 0x2dbe1ed84c696cf 0x2dee0e980cb02e1 0x26d606784d71369 0x1322177c3b305dd) (w 0x195445f43b3892a 0xb525d6c8b9173f 0x3044154baf8536 0x2ec615182d49057))) (q (q (w 0x3ec5eec049025d 0x2f8e276866e97bf 0x22ca5f2c4ff0ae5 0x22fc4d28bf78cba) (w 0x12c24d2cb9f1172 0x84416a4b9f8a76 0x300e06782c897f7 0x960128027188d)) (q (w 0x4ba60cc3fd0ae5 0x27a033c02500ce 0x5241814147828e 0x1c005873c8293) (w 0xf5c619430391be 0xb1239ec4cd0992 0x266a46fc203053a 0x67c51a499b84fa))))) (q (q (q (q (w 0x2532516c51d145a 0xdc08c4a358a36 0x6ec0d487aa9837 0x8dc1948bf0985f) (w 0x2ac05e86c297e3 0x3146174866a9867 0x1b1624980c90d89 0x2b9e297849515cd)) (q (w 0x8da0aac2fb02a9 0x1a3c345825305ee 0xdc60cd837098a7 0x28020aac155031d) (w 0x13ac0984a01863a 0x69c2c24c5780a6 0x13742664c5988ca 0x14e44ca4c5d81fe))) (q (q (w 0x20de32e883698c3 0x3102412c5d91049 0x157c2c04c6586ba 0x31a630085ac98cf) (w 0x20964218825106d 0x26a241bc0ff0995 0x195441e49a9821a 0x2ca41bd4825904a)) (q (w 0x2094421483d8236 0x210e012812e904b 0x2ca629f86150d19 0x161a637c5230b0d) (w 0x71c55c4c7388ca 0x237e18f88de9573 0x3ec63ac0470251 0x31e630b863698ef)))) (q (q (q (w 0x185263ec6cd0569 0x1d4a215c42b04aa 0x1464230475389e2 0x1043698b8c88c3) (w 0x1b4e22085a28083 0x263a63fc40f0a55 0x14fc2854c8389c2 0x123c2688b708a17)) (q (w 0x50c2fe8652990b 0xb5a0a1c301054e 0x265a153c12f070e 0x134c177499789b2) (w 0x172626c85c885df 0xd225bdc32d16f5 0x1a8c19b43498006 0x2cc60d68b30866f))) (q (q (w 0x304a302c2770c09 0x2bf41e24c13835a 0x12341fc848a878b 0x12362498c008917) (w 0x14643180510f79 0x213a580c0911601 0x300658184cb101e 0xfda643c1ff1799)) (q (w 0x28a644c5110a32 0x5d2051c825015a 0x323e34980ad8856 0x194a648c1fb0571) (w 0x109c3494c938bf6 0xae43cd85b0992b 0x16ee2dd83b8992f 0x326623186010051)))))) (q (q (q (q (q (w 0x1d62483c90717b1 0x29863008a3d14c2 0x2f6607e80f30ea9 0x8c4123836b0721) (w 0x940238207045e 0x132422389da840f 0x1d5456a84970996 0x7845ec812d040e)) (q (w 0x2df2103c2cb038e 0x81e10388f70cde 0x4aa123c6030b55 0x3022301c0f30182) (w 0x23d440a88f70a46 0x29c448749db8fea 0x6c41358a489937 0x327e3318918993b))) (q (q (w 0x199448d4ca191ea 0x249a652c88f1947 0x892653c9210caa 0x17e43a1899b04d2) (w 0xe7c2a784b684d3 0x17ba203c3fb080e 0xc42e582250526 0xa7c1348407005e)) (q (w 0xb245a181f30ca2 0x17e6196831f065e 0x1404654c3b9096d 0xc7c19785fd07fa) (w 0x157c2ac88f68a03 0x20542ab88228bfb 0x196c4474cab8bfa 0x23ca657c655195b)))) (q (q (q (w 0x32ce4988cb18cbe 0x135c07d8cb5995e 0x148c0144cb789da 0x25942318601033e) (w 0x24a449788011216 0x32644624029903e 0x28642ac88eb11e2 0x1fb24b2c19f0a46)) (q (w 0x20524b2c965156a 0x25964b2880b0cce 0xa44b2865b1119 0x198c2ea87fa8053) (w 0x30324b2c32d0fea 0xc142fe8965033e 0x2ad632a88228bfb 0x175464945fd8bfa))) (q (q (w 0x148c60489309973 0x32e2604c801033e 0x3c407780290a02 0x135c24d8cb7080e) (w 0x7bc196832f060a 0x13b409185f9057e 0x24ba15fc0cf09d6 0xcbc182881f1812)) (q (w 0x17f46504501865a 0x3ec01485d50a02 0xafc24983a301ea 0x33c24d85f903de) (w 0xc1427684d709d6 0xafe091832d065e 0x266c47786631225 0xbc01882250b96))))) (q (q (q (q (w 0x7cc3288269080e 0x20ac10182c91686 0x135c0678123057e 0x48e196831f065e) (w 0x1d0c4918c0d0ff9 0xe241128cab041a 0x11c0948199038e 0xb240f98651080e)) (q (w 0x135c067882b0406 0x48c196832f060a 0x17dc2428644857f 0x17bc3a183ff080a) (w 0xe2c1128213041a 0x4a413481dd0712 0x194414f8407008e 0x13ac06782c903e6))) (q (q (w 0xcb418f832f09da 0xffe2768ca684d3 0xc1450c852312c9 0x1016655832f193e) (w 0x222c242c6611261 0x172c20285ee8a03 0xc1413889db005a 0x9c6106832d065e)) (q (w 0xd42e3844907b1 0xe8c106827104de 0x10144ed426f8c9a 0xcb419783050bde) (w 0x9c42ea802884e3 0x9bc203820d05ae 0x13b426b84eb0936 0x1d0c196832f060a)))) (q (q (q (w 0x7bc18f83ff1336 0x71c0cc82bf04d2 0x33c09181290706 0xff42818ca88053) (w 0xa424986c502a6 0x13ac0678129038e 0xafc091832d063e 0x196432d88808053)) (q (w 0x9c60d887bc84df 0xafc13482230051 0x271465a40298246 0x13b426b80cf0052) (w 0x48e32a89028053 0x135c474865911fd 0x892014c4ed0052 0x197c481420d841a))) (q (q (w 0x54456a826991d2 0xa4067882b091a 0x23a407d8ada82a3 0x33c023812d01fa) (w 0x5460a8878b0052 0x25da15fc38b17c5 0x24f42d786610c02 0x6641b685830eb2)) (q (w 0xffc330820687ff 0x17ac2ac892908d2 0x3f43de881f11e6 0x242c44581dd038e) (w 0x14c2f68c57025a 0xee41d3839f0a1e 0x7dc4a184b512ce 0x27141658651053e)))))))) (q (q (q (q (q (q (q (w 0x33c2db82c7183a 0xafc3f88500840f 0x33c1118131025a 0xafe0148151040e) (w 0x11c4cd820d046d 0xa7c4a584070812 0xb24106c1f30ca2 0xcbc18f832d057e)) (q (w 0xa406782070656 0xcb4106415182a2 0xb24195832f063e 0x81e01480cf0596) (w 0x32d2106c3a3080d 0x11c09682bf81fa 0x194414f84b5073e 0xa406782c7138a))) (q (q (w 0x81c0f781510cd2 0x19a407d82be87ff 0x81c111812d02a2 0x9ba15fc029019e) (w 0xafc10680f301e2 0xcbc1968223025a 0x54410381ef07fe 0x233a014c0cf0052)) (q (w 0x16720a8c46908ca 0xd7c16b42078da6 0x9be2688b9e841b 0x1cf215fc83113e1) (w 0xffe004856b0206 0x2bfa202c7750d2d 0x7340c74407879a 0x161420785808813)))) (q (q (q (w 0x13ae41286228893 0x22d7c8250d69 0x209435c4001904a 0x171e41286c28b6f) (w 0x1b022fbc8250d75 0x209437f45f9904a 0x188e41287008bfb 0x1afa35ac8250df5)) (q (w 0x209411646b9904a 0x3b641280ec845b 0x269a313c8250c4d 0x209407046bb904a) (w 0x1afe4128c3281c3 0x2b2a360c4570d75 0x135c47946c386a2 0x13b43ea46c58fbe))) (q (q (w 0x2412362c6c509aa 0x822369c5d90bc6 0x29d448c46fb95f6 0x138c3e946ff9256) (w 0x13b4470470191ae 0x2fc45d47758fba 0x1ff6393874e8fe3 0xb9c36189870569)) (q (w 0x5f400f85c6904b 0x2e40ad80a902f6 0x5ec00f817c8153 0x2ac35f813b003f) (w 0x1bac3a680a918fe 0x112421a83f70df2 0x1bc42fa85810b0a 0x2a638f875f0e2e))))) (q (q (q (q (w 0x1324259844717c9 0x216c17e413b891e 0x305407f8533091e 0x19a4362870082b7) (w 0x23742ec885282fb 0x2152375cc150d7f 0x1bac380c8ed0bb2 0x1c7c3af85810a1e)) (q (w 0x1c5e05082af06f6 0x1f6c46e815b11d9 0x17a42ec86ff110e 0x209451b817d002e) (w 0x6a42bb81770e2e 0x197432f855f06a2 0x1baa0adc0a10cc2 0x286428780a10cba))) (q (q (w 0x1c040d4855f02b6 0x132a0adc65d0cbe 0x1f7c36280ff0276 0x222c2bb8177104a) (w 0x197c479848f0cc2 0x1754494413b8caa 0x12cc26988d108c6 0x143c43188f3091e)) (q (w 0x1c7c3af85810b0a 0x238c09d82af06f6 0x6a4050815b122e 0x197432f855f06a2) (w 0xa8c1d0413b8caa 0x2c7462382d507ae 0x1f7c10886c501fe 0x23cc48b888b11c6)))) (q (q (q (w 0x111c033831482b7 0x123c17e84cb00cf 0x1f6c4768aab01fe 0x17a42ec86b1110e) (w 0x176446e42af8cde 0x5c0ad817d055e 0xdb409d8a3905ce 0x197c1a881a90aee)) (q (w 0x4ee33086550cba 0x56e17380b71471 0x11c02983490ef5 0x9e44c2417d89c6) (w 0xf3c2f4891502a2 0x74460083a10f72 0x5f4096812f017e 0x1f6c27180ff163a))) (q (q (w 0x197c2ec88ed0ff6 0x56c51686610cba 0xd440d4855f0276 0x5f42ec888682fb) (w 0x23220bec6610cba 0x2412157c5cd0bae 0x16ac15788cb0bc2 0x8ac31384630c66)) (q (w 0x127421a80a90452 0x16042c284490a36 0x1c7c49e875f1722 0x5c1bd8a390e32) (w 0x197434b85f502fa 0x6a42af813b134a 0x84443140a986a2 0xf344c7864d0b96)))))) (q (q (q (q (q (w 0x5f647980ff09ea 0xefc49484631511 0xb5432785cb0baa 0x8a644588630422) (w 0x8a448585cf10c5 0x1f7c07f817d11a2 0x2a447989171116 0x185c0d4813b02b6)) (q (w 0x197c2af83510d2e 0x2a633086550cba 0x4ee23185e91111 0x161409d85ed10f9) (w 0xb6c3d1875f0abe 0x1e94390837b002e 0x4ee0d483510152 0xbf42658aab00cd))) (q (q (w 0x123c4e080ff0d62 0x19e2f488f111c2 0x146c1d586070b55 0x198c033417d9722) (w 0x17a42bb85d9122a 0x118c484817d0eea 0x16042c2844908ae 0x1e7c49e855f06da)) (q (w 0x26941be87a30ebe 0x178c2f4813b05ce 0x1e94390837b002e 0x19e0d483510152) (w 0x19c09dc65d1195 0xdec00b85ed0bb2 0xd4405487a50e42 0x28bc3ee40678352)))) (q (q (q (w 0x17a42f680670fa2 0xb9c3d1875f0abe 0x1e94390837b002e 0x19e0d483510152) (w 0x118c49485d51769 0x8a62ed8bb482fb 0x1614114817d11a1 0xdec174801700ce)) (q (w 0x1e943d187210ebe 0x6a42af83510152 0x2a62d786ce80cf 0x10120bec4db189d) (w 0x118c31e422988c6 0xabe023812e8457 0x132218acb071619 0x32521bec497020a))) (q (q (w 0x192c3454405884a 0x1f743d387d0884b 0x195432b891a886b 0x2dc05787f2888f) (w 0x181e07f8aa689eb 0x189e39e83db0999 0x8ce1178233067d 0xb5c169820b1455)) (q (w 0x1b3e188866c8c67 0xb52375c3d71425 0x24409846ff81fe 0x18042524701825e) (w 0x197449344a58a4e 0x123c5b747179226 0x1b941b8474d93e6 0xbc58a47758e1a))))) (q (q (q (q (w 0x3cc061812c805f 0x209607f812e8f4f 0x2482415c0930741 0x9ba42dc5d90caa) (w 0x216c42f426f891e 0x217e4f584c890b7 0xb5a42dc85b124d 0x3e4094488181ee)) (q (w 0xc1c18786229193 0x23be4eb8b6e91d3 0x24d2489c1b906fd 0xb5a490c0bf01de) (w 0x216c38b492381fe 0x216e0198a268e2f 0x1aea019c03307b5 0x2dc363461d8c3a))) (q (q (w 0x4aa4a5c2e7124f 0x1dc41c04965819a 0x259e07c873c8ee3 0x1a524c2c043025d) (w 0xb41ed46958e42 0x269e05b8a80930f 0x27162b584d10b35 0x124c15181011575)) (q (w 0xea45e7858693b7 0x136456e43a988ba 0x11fe23f859a93e3 0xde2186c30d0cf9) (w 0x14642c34a1384ee 0x28ae21e8562944f 0xf7a517c40f0c7d 0x17f221cc4330872)))) (q (q (q (w 0xe5a51bc34f068e 0x138437e439786be 0x25960e989648dfb 0x18f253ac0bd0bed) (w 0x2d5a21ec43d0866 0x1d3c2944a89862e 0xfd429447278e4e 0x2aee06a8bc6954f)) (q (w 0x2b2e19786a31709 0xaf256dc6371239 0xe620fcc30f03f2 0x2d6256ec32f0d46) (w 0x7c411b4b0d8e2e 0xb4c16a835906ba 0x10ec31b4b158e2e 0x1ac01a44318862))) (q (q (w 0x149428b87388877 0xd141a686b48a2f 0xfce1f98aa68a4b 0x13ec3938419145d) (w 0x7c41684a2f887a 0x16c0ae4aa783e6 0x8de38b82369687 0x1e324b0c71712c1)) (q (w 0x1c5c523478d8e2e 0xca638b8328948f 0x1d0a192c7170649 0x1c5c58347438e2e) (w 0x2c5e38b8b16960f 0x2d2258dc7171635 0x1c5c33b4b498e2e 0x72e38b81ca8cef))))))) (q (q (q (q (q (q (w 0x2dca5abc71716d5 0x1c5c1934b598e2e 0x28a638b8a28864f 0x22b2460c7171181) (w 0x1c5c12548ad8e2e 0x2dae38b8b868497 0x2a003c717000d 0x1c5c147400b8e2e)) (q (w 0x2cb638b8b2c851f 0x2f9a519c7171465 0x1c5c11e4b6f8e2e 0xcde38b8336847b) (w 0x314a08ac7170229 0x1c5c4cd4b738e2e 0x2e1e38b8bf09337 0x18ca55cc7171571))) (q (q (w 0x1c5c18a46338e2e 0x74c0f087f6862b 0x2d263558b488e2f 0x2f3e1978c1d1181) (w 0x2f9e00580070ef5 0x2fc60f981ef0591 0x2ca2600c3231335 0x266c12588df0ce6)) (q (w 0x2b744cf827d138e 0xd644cd499f865e 0x22ba4e3c3990726 0x271c1918b591336) (w 0x1d40aa8194915f 0xc4c341415581ea 0xc1c18785fc95bb 0x1f7405b88709653)))) (q (q (q (w 0x1f0405d87c890e3 0x17c30a47c98fd6 0x1fae0ba869100ba 0x1f2a604c04d0261) (w 0xb52171c2ed05c6 0x26da576c1f115da 0x39c1b849b781f6 0x1740a08236981b)) (q (w 0x30ce194817502e2 0x8da629c34d0d75 0x246a62bc36506c6 0x30041cb4c7f8b9e) (w 0x192c10187ea872f 0x1fae19d82c70596 0x3239fc5370e7d 0x1222600c00b000e))) (q (q (w 0x892244c3f10bd6 0xa8c5fd4c958046 0x32861ac8236993f 0x2fea653c51d1009) (w 0x2ce411b4ca98536 0x327c3aa4b398652 0x19432589a2993f 0x5d416387eb03fe)) (q (w 0x1a8c4cf40658596 0x7bc5e688408fd7 0xe5e1cb89c69083 0x267e1978b2b1365) (w 0xe5e35181cf072d 0x1faa4d1c35d1941 0x13c45ef47eb983a 0x29c05a85c69657))))) (q (q (q (q (w 0x28ce3558a3297bf 0x295e62b8a57046d 0x1f6a60ecb590725 0x9f45834ca18cae) (w 0x74c4e3c9c7162e 0x3dc0e4812a9957 0x200405887de996b 0x21be32e886e996f)) (q (w 0x198c65cc5d91235 0x32f632c89311977 0x32fe0ea84f30255 0x330640280b10fc5) (w 0x28a265ec65f1979 0x330e14d898d162a 0xb123a1cc650e85 0x32540884c6583fe))) (q (q (w 0x33162f688d4992b 0x352663c6631235 0x1d0a664c09101f6 0x14c43e747438536) (w 0x11c423c87ce9997 0x31ce0dd8c72999b 0x25ba314c6290c89 0x22ea4b7ca4b08c6)) (q (w 0x1145de4ccf808e 0x334651e88d0977b 0xe3a669c611046d 0x11c3aa4cd583ae) (w 0x14740d9896e99af 0x3366390877c92df 0x221a4bec97d1495 0x33763308cdb8cba)))) (q (q (q (w 0x2a5dec2891779 0xdfa298c5310a82 0x4c2514cd999b2 0x271e0ed89c68027) (w 0x1f3a665c5411995 0x315c3194cdf88e6 0x32ee32f8cba8c67 0x3be07a80ef0ea9)) (q (w 0x1b3a07acb0f0741 0x197444e4ce1939e 0x23ea672c8a719c7 0x9cc31e4ce78cba) (w 0x33ae30f86ba99d3 0x1dc2292c5f70a49 0x1dc60da803d04f2 0xd9416c4ced8f7a))) (q (q (w 0x33c649386de99df 0x1b7a679c4770b45 0x146c364494b9296 0x129605d84a499eb) (w 0x33de2f485d91229 0xdfa67cca1f122d 0x25d467dc1bb04f2 0x1f3a67ec4690376)) (q (w 0x287a67fc52f0a7e 0x28b44004d0186a2 0x34164d183909a07 0x1d52683c2930c1a) (w 0x1c9a684c1070202 0x2ec402445f88be 0x18dc53985849a17 0x1cfe2a5873e94e7)))))) (q (q (q (q (q (w 0x15f2686c2630495 0x32ec4334d0f92fa 0x164c5c24cbb8cbe 0x3072688c32f1182) (w 0x4fc49d4c1d954e 0x344e03982369277 0x1aea68ac51d1001 0x32ec5be4d178c42)) (q (w 0xe565ac83949a33 0x346e0e380f716c5 0x15268ecc871345 0xd7c55340558046) (w 0x1e463c882bc954f 0x8da304c609051d 0x14dc3484d1f8c1a 0x315c0ca4d218ce2))) (q (q (w 0x349662b878c9a47 0x33aa693c0f7025d 0x19cc6694ceb8c42 0x183c2a5868a99a7) (w 0x34ae21088289a53 0xca43478cd30d25 0xcfe17b833e99a7 0x1a4a695cd2b0d15)) (q (w 0x34b619482370c26 0x2ca210ac21519dd 0x186c30e4cef84ea 0x11d402f842c8c37) (w 0xec630783b10a96 0x11d60dd89750701 0xde2284c50902ad 0x101a1bcc34b1406)))) (q (q (q (w 0x135c303440789b2 0x187626b87a68c0f 0x2bb23a6c4d50e99 0x76c51947a783e6) (w 0x12a62af84a89467 0x5524b3c56b12cd 0x1a8468341558006 0x186e2fa861a95db)) (q (w 0x192514cbf11451 0x1a8c68840658676 0xde616d83789a0f 0x26aa31cc639145d) (w 0xfac1dc4a2f8676 0x12dc2de84b3084e 0xb1c32586910ca2 0xcec06882cb0a92))) (q (q (w 0x109e34d8af687d7 0x2ef22dec32f0fd5 0x13744b347eb837e 0x556201815492cf) (w 0x2e12277c4ef189d 0x347a5c2c33b0a86 0x2ef634786930ce6 0x34460da803d023d)) (q (w 0x295e62b8b5114ad 0x16fc1f787e7025d 0x19dc308868d0c8e 0xe641c983591346) (w 0x1f9e32f891a8cef 0x6ec234898319f5 0x2d4631089989307 0x245a67dc1e1179d))))) (q (q (q (q (w 0x9d43114d1f8cca 0x2f2408d462384ee 0x34be323868e9793 0xc3c51b8b510bf9) (w 0x20a25a8ccef060e 0x124c4e14d318ce2 0x24dc08d4d33818e 0x1a162a48684926f)) (q (w 0xb525e8cbd1023d 0x21a0f8c1f303e2 0x33bc1bf4d3596d6 0x34de51b8cef86f6) (w 0x652692c1f11a49 0xc0a69cc56d00e2 0x22269dc52f0a7e 0x34f603881950882))) (q (q (w 0x34361c98d0d0731 0x28e269fc263046d 0x15146004d4186a2 0x28da600c5490a66) (w 0x350e1bd838104ee 0xc2e18583190bf9 0x1e9a18cc41d0771 0x89c594441d954e)) (q (w 0x2ac2113cd371a86 0x31c45d47a7818e 0xaf411d8380954f 0x9dc1bc423b861e) (w 0x7341ce4379861e 0xe760ec839c9563 0xe7a69bc6410849 0xed420580070016)))) (q (q (q (w 0xbac17388a2876b 0x35160ed8d0c9a87 0x20b633584631059 0x351619a86a31a89) (w 0x219a6a3c613046d 0x312445a4d498bb2 0x6fc6194d4b8cd6 0x16145d28bca9867)) (q (w 0x114401a4ba58892 0xa621eac3d50b96 0x1ac041429995f6 0x1e364d1878c8107) (w 0x12c205cc0b91921 0x7b25e5c5330922 0xf44684d4d802a 0x8c41b54d4f8f7a))) (q (q (w 0x13b40c24d51845e 0x1e6e3cd85ac9aa7 0x1c1d180d3096d 0x183c1da840b0016) (w 0x2bc3c8811e9aab 0x152438147918622 0x223c16e87e29aaf 0x356e01e87be9ab3)) (q (w 0x34a5decb591779 0x18541334d5d8122 0x20a4325832f18ca 0x2bbc5cf48298a76) (w 0x2bbe29d83b51aaa 0x34a4003840b0745 0x2bbc5cf8d330c92 0x7845964aef876a)))))))))) (q (q (q (q (q (w 0x1fec0d687da965b 0x11742908586973f 0x14ae3fe852a9a53 0x2b62a480ad0e25) (w 0x1ff6402819f1045 0x16142c085151719 0x17cc2fa8ada9aab 0x17d6624866a8be7)) (q (w 0x26ba56dc65d0fb5 0x26be1978d1d0d42 0x1f8a624c2031799 0xe0c62046ed8dda) (w 0x1f8a620c65116b2 0x30c66b4d1d8cba 0x11fe0ec847e99af 0x28e0518aa50bf1))) (q (q (w 0x1a6634c86a11145 0x1ea60d981bb0f51 0x320a552c3ab184d 0x118c2f94c8381fe) (w 0xc4c51f45f3923a 0x358601982d69abf 0x131a25fc4bf13d5 0x24426b1c48f09a2)) (q (w 0x217642e85d90cba 0x217642e8655123d 0x357e0d083511abd 0x2492252c3ab0949) (w 0x2dc08d485d90ba 0x106e20d805a9acb 0x17646b3c65d11b9 0x35ae0dd85849ad3)))) (q (q (q (w 0xa3a6b4cd6911cd 0x2d3c58d8b57063e 0xbe40b1814e851f 0x1a3c0b1c1810132) (w 0xeca18fcae70766 0x34644798ae70302 0x121a58dc52f0b3a 0x178469546418c82)) (q (w 0x100c32085e188fa 0x19c4297868b07fa 0x7342cc8b1b0c83 0x23da58dc52f0b3a) (w 0x19641d98b4f8caa 0x14bc2ce81811636 0x6045738b4e8303 0x53a0c0cb1b0cb2))) (q (q (w 0x19c418f4235846a 0x2d3a58dc52f0b3a 0x34ae58d8b579a32 0x5a240c4810c81) (w 0x1df439086c30bc6 0x23b447b86190c6e 0x23c40f185cd112e 0x94c24084870c2a)) (q (w 0x1a3c34583050bfe 0x2c6c47988150faa 0x167433883fd0806 0x604297859908aa) (w 0x23ca0c0cd2b1a32 0x19c40c085e1063e 0x346429785990b3a 0x2c6c47941819a56))))) (q (q (q (w 0x34642cc86710bc2 0x215218fc52f1a56 0x222a240c8f30bd2 0x174428045e18cc2) (w 0x125447783b301fe 0x77c18f84870902 0x100c68c8d2b0302 0x14bc2cc859d07fa)) (q (w 0xc7e32a88e68303 0xfdc06f80e30b8d 0xaf4121815c8a03 0x1b3c4e78a8082bb) (w 0x190632a88448b33 0x7ce0f981f50ca5 0xe0c5ac816313bd 0x2411a41638d1e))) (w 0x53c17c868e83eb 0x14f8ce2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524871),(5,119860593524883),(6,85771705958428),(9,1531270603892400133),(11,1376313),(15,86441664369572614550798343),(18,7969961814377993674887),(20,8265100717857529208985),(21,113260906021007),(23,972869339471618183),(25,1035941177416278183),(32,153825244086824920865449173164300229984260),(39,12544240884268099248148),(40,1117003217701371920),(42,900803498492428425),(44,12101573059248096747537),(50,626470203544961933733667250324),(51,4685909879624235917343),(52,8191075032088661450767),(59,1878056576125411401),(61,15385039467769938518069),(65,62870046294216368882516103),(81,67297846542059583611342566561849425926),(84,1193490186344906756),(86,5132068672287477158941551637012628),(92,11363649243757330800645),(112,14647012062339038109700),(116,968374535333232766),(117,1035950523265114246),(118,212945636025492529259076435972),(119,87421443301502),(122,896316943107375250),(138,77378373745327714468077713),(145,15033376864),(146,824256600089026713),(153,187473511088164),(157,126457260007496),(161,623990091857092150154440712347),(163,66196437058138960729112723),(164,75564874335441879278280851),(167,633901772789759093666137464978),(168,1080973868241920017),(170,67103020661321796974485639),(173,25692072022796618007052313),(174,51181038190616429812474762027075846164),(177,42540427933783549489575490741018566811),(180,940931148534558564588303261728),(190,139104932864215),(192,9445872500154973249752),(194,139104932790465),(229,9445602263832338882705),(243,102762421323924269040902169),(244,108313439436965),(246,1315106069726666756),(248,12282257558),(249,16778936483),(250,89620802142363),(252,93091014645394101443600404),(254,11363577188362450542617),(259,9445746396616225054880),(260,125356406571173),(262,869295344537821334),(266,8523220018653901873302),(268,1035923583082487942),(275,8194885799887981708993058002346016),(276,314470926191611300160465256496),(277,13577312605487772540976),(278,1806001728584532012),(281,864795044384989340),(283,102266259734690),(285,792374714829082662683344633876),(286,77378373745324965554774164),(291,1603343596529492036),(293,77380587498732848208527522),(302,86441664311034065799340054),(304,29319587378422851043532808),(306,100617462079638),(307,9445872506202488479932),(308,15034138720),(309,1589839395522650204),(311,1139534415213011140),(312,9150233644883486449693),(327,633898146196650609570183643295),(332,8855301951524279926928),(339,636366469308212113727013699720),(342,227806659411186194648897077268),(343,7969754636150751019143),(345,93089686457302246463143956),(351,963870935840120918),(369,819738703185846329),(375,1031445275377049801),(376,569517707998579934010404946054),(377,1121517267789873300),(382,1121518367436087446),(383,968391031027835033),(384,124258908332187),(385,981901280825409620),(388,1711436584052072507),(389,14905446626656480772125),(390,1711436585125765173),(394,77379554359460933263442077),(396,125358352957637),(397,990910679573217349),(399,14228070484),(400,1139547609352544449),(402,851279847053607069),(403,1139514621721690274),(404,1139514621251829917),(411,9335065917328345809041),(415,7084410015749225414812),(416,9298023809294114586780),(420,8486475169636828758163),(435,864796143829500051),(440,84626873647068122326442006),(441,972865490711117959),(444,38387564029689350561570836),(446,999917878961954963),(458,633901771793504319193440600224),(459,76472859994753809337565343),(461,1477242806694649923),(462,76473450434700800018325649),(463,108312768168070),(464,109412279795846),(465,116009349562502),(466,7969961830873688367239),(468,107607384908446781919535136),(472,9335083938325132976273),(473,999919528296767638),(474,1031444175731146949),(475,116561924391109),(476,125358017413317),(477,125358554284229),(478,125358554316997),(480,96716463925153332906426393),(482,616563056637840618469367021703),(484,12027736550504854511622),(490,69823804943402543954854023),(492,1035945575865450695),(493,1035941177416278150),(497,12101573059248230899720),(500,1535760462040702996),(501,139102516584605),(505,12839492374438441771036),(507,15053020595190753755202),(509,112710814679174),(511,8523409190731656716435),(512,113810326306950),(514,1153060606586691772),(515,1040455223679312073),(516,68010268423848631332905102),(517,119860593524899),(525,9887945740058032709636),(526,963876435411624088),(530,1153060608667254963),(531,139104932864213),(533,131957302001805),(536,1657386792527716423),(538,8855337958878606925848),(540,1477232909882040388),(541,59847953106111429574983815),(542,1657386791655301168),(545,131957436063918),(547,1884281),(548,1585320401457225760),(559,168798831488399070400004514319924462108700),(560,12987016787981436035104),(566,972895731307823254),(570,240188780329896535874450358289),(573,72845344589573134576918664),(575,68010268698602296885616785),(576,132505513427030),(578,16643981367),(580,37222765392544992020978127761417830536),(581,1080987069898621072),(582,8412688192242479177875),(588,9224371956933029240979),(591,104465887043719),(594,37783101282028116576215069),(596,12987079847173117173777),(606,4612122919271846379549),(607,977399330800853158),(629,314470321470415540720478142508),(631,139104932864201),(634,954848886466486293),(640,2150158270771006118226982751887364),(644,1004404982089474194),(645,77380587521266241387331744),(651,119688268305299409180672066),(658,2150098845719631791801134055735300),(661,2515281262251981731506388558430236),(664,1013431426018943123),(689,2555846082063747991168796903096350),(710,8302003222551192674454),(716,250089580302831025926841802772),(720,77379554490087314904318097),(723,1013428127551529110),(727,1751936540138848260),(730,14315015698960621871108),(731,1769950938648330244),(733,112163609419941),(734,9335065917328211648672),(738,68010194893611054185111712),(739,1842008532686258180),(740,8302025743298712903840),(750,7969961801733609947271),(752,136351656697976),(761,1657456611449118793),(762,23690420280),(763,1787965337157812228),(764,1823994134176776196),(765,15436906723),(766,1819512527466643500),(769,7969961813278951940243),(770,37783101241484723672686624),(771,999917329071923353),(772,633901773564567400001813487778),(778,1080994217999302828),(781,279808000370424893023302664236),(782,968391028141875336),(785,15089945617330784911409),(786,569517707998579924663146971289),(787,549710667369995835211026448518),(788,77380144848943670346776751),(789,131957436235950),(790,131957436039342),(791,131407076245678),(793,6752283043033209102486),(796,7464233777429254097189286195888156),(800,1335417),(822,11363577188362517651485),(827,348491185207614334639823717896003029041305),(829,208915598762076),(834,9445872506201683009693),(835,7969862721992052097172),(842,794795892785387954768441638944),(844,1157564208629350464),(858,1783483730447679532),(859,138550679953532),(860,1769972931565568044),(861,262470492037476332793191841836),(862,1153027620096827559),(863,136903425572948),(864,17614238560735380151456110419145769004),(865,96718751334932021088870425),(866,977398225181523992),(867,1878034033720860692),(868,4612194980716792684617),(869,3514653),(870,3547445),(871,11363577191111296720925),(873,136900539891812),(875,3318029),(876,3481873),(877,136905372664001),(880,3449113),(882,3514649),(883,3547417),(885,8523395679382683246727),(886,671105619348324376),(887,3547421),(888,3383583),(889,3547423),(890,3252517),(892,14352044320389790793794),(893,8412580093755452072094),(894,7933005268139210096788),(895,968374537145335961),(896,972865490711109768),(897,9445872513898734166173),(899,972864940955279495),(900,4612100382582011887636),(903,105565331120192),(904,4464621025926817800248),(905,9335178530960543547549),(906,11275485318),(907,869283249036984348),(912,3547457),(913,3252551),(915,2515281263158786803703400460992540),(916,3318087),(918,3449161),(919,3481929),(920,3514697),(922,3318109),(923,14942340130748496445506),(924,14610298737421724516418),(925,125354124558436),(926,8523395679932774629526),(927,9335047910077265846336),(928,229254349103124),(929,7121294493398921978018),(931,3514709),(933,279805582297411222430007156758),(934,75264118773201901591314632),(936,138548264091772),(937,8301940149613870915732),(938,9798991998),(943,3514721),(944,981902380337037398),(946,229255422976068),(947,3449189),(948,3481957),(951,1139542110049312935),(952,279796514173050885457527865361),(953,100065357119542),(954,93391585839274183843061782),(956,3481969),(957,126453636186214),(959,83572682702872),(961,703177750965524787600768081940),(965,123155101302880),(966,8523265057398753345686),(967,1491011),(968,160949132024091059539262251016),(973,169881795076132),(974,1026920232789541012),(979,66498779238544706425299091),(980,702640713217089569),(984,900799097895395409),(996,810733705034899477),(999,1117012568181407864),(1011,15435874391),(1013,6383334645262242160775),(1016,9150292209824074612856),(1022,711654511488016417),(1027,86871217586206),(1031,10939973686),(1042,7969961814378463568008),(1043,972895731106570390),(1044,42540427909027167736233862451151937705),(1045,896305396691673222),(1046,36574175444404036694376480),(1049,111225787599526599590420497),(1051,7969961829224420925593),(1053,1026930674659663941),(1054,53174799359225511359639995601284964372),(1056,869295345544487036),(1057,65289927183388373549236359),(1063,7785350250756844994706),(1069,972895731106242695),(1070,107),(1071,8191327264456335212694),(1076,864791196093325337),(1077,11363577186163292930073),(1079,126455917830196),(1080,8855247886883912065045),(1084,140754200223945),(1085,77380144799411771899838671),(1088,855784545655709849),(1096,1878069771674361916),(1103,999917878961922198),(1109,100616589484183),(1110,77378373745326065200660625),(1111,77380587377132908953485472),(1112,9187491976835109216406),(1114,106389641527147772022104089),(1117,136349240836216),(1118,972895731105456151),(1120,633901773084789917900367741088),(1124,7932820615056929751176),(1135,1031430430090764457),(1140,15089914069593136472110),(1155,1026940575633997924),(1161,96717644530288698027540505),(1168,6235715655576511996049),(1169,968378385771577497),(1171,15384967396431199903769),(1178,6235715653377287422097),(1179,13023653535211940134932),(1180,104465887043734),(1181,52292129844540398049067155),(1182,3416421),(1183,4169459615997775970372),(1184,11363577188362517651481),(1185,972894631594926228),(1186,14056855885013754445856),(1187,3416445),(1188,3579091735396017741844),(1189,10367453011131249369113),(1190,4612172460519766851616),(1191,544759509646406076895413289100),(1192,3383679),(1193,56826191963905616159858828),(1194,869295344739147911),(1195,38388006967749042118557776),(1196,11363464596172608610329),(1197,11363487114170745462809),(1198,981885336094474395),(1199,1157564209166024768),(1200,869299742987010207),(1201,7969862721992052097160),(1202,7969952812676565639318),(1203,8523409190178344132761),(1204,1445686270268571668),(1205,1157562001888608320),(1206,237502900961340),(1207,34155881083312061513474077),(1208,38387453493361538668937248),(1209,1932097572764778528),(1210,1445708813008764960),(1211,1157494381789249600),(1212,160950945671151468505186172948),(1213,3416405),(1214,1589826199973699657),(1215,11363739315200122454036),(1216,15347983837391013412896),(1217,34155733486830477845659665),(1218,7969714099905612619911),(1219,1035941177416278159),(1220,93391917921215851992055840),(1221,14130642861308592652320),(1222,99517749108884),(1223,8523368657784919367830),(1224,3449173),(1225,12986944728738600050713),(1226,8117540287063797637321),(1227,1013428127148531847),(1228,314470018906806646048475709472),(1229,869296994543542434),(1230,8117540287063462060180),(1231,9445872497404247711892),(1232,67101249760377172994998414),(1233,869299743725289634),(1234,67),(1235,12544240880419003080729),(1236,968374537145360519),(1237,103366241001619),(1238,117110606307475),(1239,76473450290564168848580770),(1240,968384434159239314),(1241,9445872513898734166197),(1242,990910129817165977),(1243,855784545856987271),(1244,84122773995574),(1245,104465886789779),(1246,59848580340445931772117127),(1247,16643981399),(1248,140754200223957),(1249,9335025395928627650708),(1250,68010194889106355112902815),(1251,77379554359464781218594973),(1252,3416373),(1253,9445872508950931939516),(1254,18135953568264067204956180),(1255,2793781),(1256,3136252768095167610900),(1257,977365239832690760),(1258,2924885),(1259,999917878962176135),(1260,7969961829224622055559),(1261,959367336615452819),(1262,8191327264457945718919),(1263,855784546259771542),(1264,229253879201812),(1265,11400380604517389303840),(1266,29319845709414273399390228),(1267,9335178524913900683425),(1268,8302007728899599098006),(1269,116010759012502),(1270,9335052421375286984858),(1271,77380587521269540660576461),(1272,68010194889103605864071327),(1273,1121518367436087431),(1274,9445872482559699689625),(1275,1715904447135522836),(1276,4612100382582213353492),(1277,4612122898381125427225),(1278,37783101282028116576272420),(1279,37782326334113491791937556),(1280,1711436584387518493),(1281,1445688469493293076),(1282,1873559574641508400),(1283,37782326356634788933599264),(1284,19647258430257288647540756),(1285,4612122898381125484573),(1286,972894631594852445),(1287,96718751334929821528752159),(1288,96718751479049957943935007),(1289,96718234826099057001693229),(1290,29319919473868721944264712),(1291,4612172460519766851664),(1292,4612122919274463854624),(1293,4612122918174146920480),(1294,100617461989524),(1295,14093884491596093440062),(1296,250093207781356229803358027796),(1297,1139531116677685405),(1298,9924825742699498405954),(1299,12986944723789992796192),(1300,864791745917010068),(1301,2555858464788871334371309776289822),(1302,3579091735397427044381),(1303,139100368904339),(1304,1139543212782321861),(1305,8892344059559316570269),(1306,4612172460519766794272),(1307,14905541226988472623148),(1308,19647332235249631598215188),(1309,1531274456545533977),(1310,12987016787981905764384),(1311,37782916652445147639250976),(1312,1376343),(1313,131953610186864),(1314,1387190602873372725),(1315,9445602257235269116061),(1316,12987016787982039646225),(1317,1531279404817883209),(1318,3121493),(1319,37783101282031965672382484),(1320,37782326446708430479990809),(1321,28723585080),(1322,4612122914324849532953),(1323,4503148070054836992469201363058833),(1324,1139528917520589001),(1325,14362329143),(1326,4612100396326712680473),(1327,10330856755609555116052),(1328,309519165702428384634584989728),(1329,103366375415972),(1330,8191322758109539254407),(1331,29319845686892426971840520),(1332,3579091739247865233428),(1333,3579082728199984250900),(1334,12101573072442572193860),(1335,34155733486841473699938324),(1336,125356540420196),(1337,34156213174251582665654304),(1338,119989023840511190087385094),(1339,1589814653826416708),(1340,279804977834523939713378205728),(1341,12101519022650443767878),(1342,1157562001888608368),(1343,10330793705214771929108),(1344,1531279404348022804),(1345,29319587432472643843104788),(1346,2695449),(1347,16783227649693345052061800111030845460),(1348,1711436583582310429),(1349,756683907134595081),(1350,240188175866946180767973277704),(1351,1265562078530797588),(1352,154487088513044),(1353,154487558414356),(1354,14362001463),(1355,9335025395928627650713),(1356,14362673279),(1357,2629913),(1358,160950945523554989120541605908),(1359,3579091735397427052573),(1360,16107880560),(1361,1753256),(1362,15385147562959034818633),(1363,9150544413602230616184),(1364,66497856770734981748236428),(1365,1139528917520195737),(1366,314474552304843223513531080736),(1367,37783101264017566357487648),(1368,76473450434700800018342033),(1369,62870636653085369849487502),(1370,10604191774),(1371,45639163551971814829924372),(1372,58337607564905675761115289),(1373,626461740068109465145184551058),(1374,1927573629621936148),(1375,1153060607593439420),(1376,16912449623),(1377,4868332964281059952614886513688712),(1378,29319845709414272392757277),(1379,15301640279),(1380,68010268698602297154412704),(1381,76472970819353782246613160),(1382,4686035998005518393373),(1383,117658214195228),(1384,1711436585461260333),(1385,4612172460519766753309),(1386,968373436022988947),(1387,125358688354404),(1388,309519165702374326594508857369),(1389,126454038781976),(1390,14020088505352482988085),(1391,8302007728900203028615),(1392,96718677547953526690521113),(1393,37783101282028116576018457),(1394,1711436585461653564),(1395,1139534415481462938),(1396,67103352950441143684055186),(1397,68725181423645),(1398,626470506403660189539518193826),(1399,42540427881791579919349884147113296024),(1400,954848893111296149),(1401,140754200305879),(1402,139104932995288),(1403,140754200305877),(1404,136904298897601),(1405,105565935476894),(1406,136904298913985),(1407,1013430327178879174),(1408,972895730300788883),(1409,972895730301067411),(1410,1117010917370028152),(1411,869298643609600157),(1412,562996686692261913),(1413,13577312605486161862673),(1414,76473819180408546650243222),(1415,109413689344135),(1416,74960337616136971368841336),(1417,34156213124709237045723168),(1418,869295345343234198),(1419,77378373722804218773110941),(1420,77380587521266241387438240),(1422,118209782243481),(1423,77380144799408473029337248),(1424,77379554476576516559077533),(1425,12101573072442572177416),(1426,69823436044574058253533334),(1427,240188176051521727687804821529),(1428,14905446628856040955950),(1429,8301940157310452310151),(1430,76473450434684854616735897),(1431,1040432131183337631),(1432,3579051200253008257049),(1433,75564874335441879278280861),(1434,68010268703105347361185942),(1435,1013431976379195542),(1436,5131994375935777747448446611333268),(1437,7969952822025031950489),(1438,477901681540687221003109269662),(1439,124807187701924),(1440,12101573059248096681992),(1441,386605299501656585157741767432309592686596),(1442,227806659411186194648897060872),(1443,9187469458837173674137),(1444,72846082535909922618753184),(1445,824256598411124871),(1446,1040432131183132807),(1447,14362288214),(1448,67128589932964404224782481017440477216),(1449,62870636594538024132477063),(1450,864796144500588702),(1451,1753209),(1452,1139516821281816738),(1453,62871706577752443885592712),(1454,77681785940487368946647176),(1455,96718751334932020552007711),(1456,8191178623676855869590),(1457,9445602261084432236694),(1458,96717644530288698296041501),(1459,534855084371945943980223701127),(1460,136904298922177),(1461,869296994543485073),(1462,954848893111279751),(1463,8043748802220925706402),(1464,9335065929974743187604),(1465,77380587633858430155210914),(1466,74962182484208473156288614),(1467,1531292598487392285),(1468,5940414595020519546909),(1469,8117436686676624883865),(1470,2031703),(1471,9298194926832661831741),(1472,9298185943824139460677),(1473,968389381894357087),(1474,77380587534781986460991645),(1475,76473265944715673285705885),(1476,46527199029472871310506186181634629652),(1477,76472122102460217629556876),(1478,123314603042287727034376258),(1479,1130522268155822230),(1480,12986944727088862855199),(1481,3023129),(1482,7932901679850289528979),(1483,968373436358566035),(1484,9150454357554480742416),(1485,869295345343127702),(1486,968380035039117471),(1487,8486204919017993150497),(1488,74961333785352945877303326),(1489,1531277205727518788),(1490,65803925514002631188525785215066701853),(1491,12987079838376621940768),(1492,869299739899117598),(1493,84627943571735746252578835),(1494,2031683),(1495,100617462005910),(1496,100616455241875),(1497,9150589481488032718968),(1498,136354877923448),(1499,9150553444994096554104),(1500,119860593524862),(1501,53199119357155448965939336),(1502,77380587593326033643094178),(1503,12987070831176964505632),(1504,990910129817329812),(1505,1117010915759415416),(1506,299484210213206001819989677217936419528712),(1507,1139516820879220884),(1508,13909097250749998612500),(1509,1139531116745236676),(1510,1139516820879220900),(1511,77380587534764394274947232),(1512,4464364285010708168712),(1513,990910129817288852),(1514,12101501001654058819601),(1515,8523251546600273993878),(1516,118207768879230),(1517,1040449725718405270),(1518,7969898751338826875015),(1519,15089819494548301324294),(1520,7932955736241568268447),(1521,140754200207513),(1522,1008928926910234782),(1523,1035947774888738918),(1524,9445602263833748308143),(1525,29319919473868721810046984),(1526,74961592143371466979074168),(1527,7969961829224622252167),(1528,12148039828),(1529,9150553435095270621214),(1530,74961370777932934717628536),(1531,15436079171),(1532,8781690634858913194150),(1533,1040432131183288470),(1534,1117012568180719693),(1535,8412688192243150422164),(1536,1139532216055480348),(1537,959366238378950809),(1538,8412562074958963245224),(1539,100617461145637),(1540,7969754636150751002769),(1541,6936696433977169379421),(1542,84628017358723585962909721),(1543,122408425186410819356295234),(1544,119688342092277903713206338),(1545,436900846605934617),(1546,1121517267924459668),(1547,13577366650332836921392),(1548,1008928925903593630),(1549,10330793692020162609172),(1550,77380587377136758183805088),(1551,9445602263833278390417),(1552,999917328869679127),(1553,240188780329855988082560630792),(1554,8523368657784918950023),(1555,1878069770600489028),(1556,869294244891959444),(1557,7859209291242790887558),(1558,1711436584052072501),(1559,711647912471830561),(1560,9335178522162772680869),(1561,626464157218677831915835392145),(1562,66498484090639526938181777),(1563,62870636662092569238446220),(1564,53198639737299335484866695),(1565,106397573627092320303743008),(1566,130307430351045),(1567,12986944721041146249247),(1568,626461437836681584186039222433),(1569,896305396423237766),(1570,140754200223897),(1571,7969961822626344386713),(1572,9335083931726855446697),(1573,4612172460519766360093),(1574,77379554490087314904653984),(1575,139104932864216),(1576,206716306726965),(1577,17614096554156082120668585983861948447),(1578,1376377),(1579,860288145685758111),(1580,12986944728737324982289),(1581,2031784),(1582,8302034750497363517593),(1583,1884328),(1584,8302007727800893153481),(1585,9335178533710866424028),(1586,846776247694762153),(1587,12987079838376688615455),(1588,1603350194404761636),(1589,139104932864153),(1590,294039193618506762628252517960236076802192),(1591,12987070831176628568093),(1592,1035941177416278153),(1593,12986944727637813633041),(1594,6235720156976914792583),(1595,6752269527285920596103),(1596,1657456062096048208),(1597,1914091971422060592),(1598,1950091627758788644),(1599,125905423810662),(1600,65288746569249658001080455),(1601,8523364151435908800665),(1602,1139534415213011092),(1603,9334921796642577686697),(1604,123314344747336099095494722),(1605,14020088508101866037301),(1606,37783101282031964531466293),(1607,5192923328738667914020240177209492),(1608,11363649243757330726917),(1609,1126026365982359730),(1610,4340871461158526861009240978546834),(1611,3726548578453873262612),(1612,309519165702428384634585186336),(1613,15302312036),(1614,309519165702428385735371628561),(1615,8523220013704421621886),(1616,126454038732824),(1617,15436070967),(1618,15436529790),(1619,702630817612669013),(1620,1040432131384615062),(1621,77378373722800370482389145),(1622,12214845561),(1623,1491065),(1624,136353804181624),(1625,16644751480),(1626,8302007711304795758740),(1627,9150287705672744869909),(1628,136900540088422),(1629,2039895),(1630,1384535),(1631,9187491944945446731924),(1632,702645113209921557),(1633,824258248483979412),(1634,136900540088392),(1635,15436070999),(1636,7822243731756700311687),(1637,9150598491985956544632),(1638,9150598490336890331256),(1639,9150346253019401756792),(1640,871584748436961944105837625376),(1641,77380587539282836839481501),(1642,7121298999746992775313),(1643,7859074167859934470270),(1644,13613989894462047125536),(1645,126456052047926),(1646,15436529791),(1647,74961702832839809687953528),(1648,12581062299976127127581),(1649,126456723136576),(1650,15436611648),(1651,126458870620256),(1652,1657421977235603536),(1653,2576145827664243249198766473297964),(1654,41208988833455082176971848249331884052),(1655,8194885795656482901275589967519776),(1656,10367453008382201864217),(1657,77380144799410672119685280),(1658,4612194980717128228937),(1659,136900539973734),(1660,945861151900920934069114224702),(1661,633901773084934039686385827993),(1662,34155733495837677100400657),(1663,9335169517714511872120),(1664,115457101755155197461012511),(1665,614065412020169065424677675039),(1666,77378373745326066140283042),(1667,626466576952132673365372895394),(1668,100615985487998),(1669,702630816807034901),(1670,77380587498735597725696160),(1671,30528956037008634526957641),(1672,84627500890423567606513681),(1673,6862963503626974257287),(1674,9150287688079015387221),(1675,21103786620225480697445307646606786604),(1676,87),(1677,9445602261084432228505),(1678,10201391128),(1679,136354877866039),(1680,1139540462795194525),(1681,549700692145365843807275499662),(1682,1040432130780553366),(1683,7969817686545936883848),(1684,12986944719391476154397),(1686,633901772789696058665725083805),(1687,1153060608063275196),(1688,77380587588826833874542796),(1689,1139529467276009619),(1690,515041393876433066745964642444),(1691,9445872508950931972275),(1692,68009715161141307633746065),(1693,9335065932723455115348),(1694,512564606734553706001419346056),(1695,860289795288826018),(1696,314456417236916847111951343636),(1697,1116998264529788953),(1698,9335065932172423872669),(1699,9335119967121145446562),(1700,16711999614),(1701,299615645240548861401681559577),(1702,1315106069726666765),(1703,9150485859658302169097),(1704,105015575683230),(1705,1139547609218162841),(1706,8276094662233603991441753449431069),(1707,9445872513898264404125),(1708,819738703521325109),(1709,648587620473053193),(1710,810733705035440277),(1711,314474552895139031673011953689),(1712,69520835587228885514117270),(1713,1013431976379195590),(1714,84627943571747291191779350),(1715,126458065313876),(1716,136903426121812),(1717,12986944728737795022865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722853,get4 s2722853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d64d18bd7046d 0xf6c11a83330d1d 0x2640a6809d099e 0x76c0fa814f0006) (w 0x2b9c2978403039e 0x60426c84950ce2 0x1a4a17cc6a30aca 0x1836306877d8666)) (q (w 0x27426783db046a 0x53c0018099029a 0x12541fe8403090e 0x60426c8ae7066e) (w 0x1a8c2b2852f0b3e 0x1bc5b58394813b 0xac69b82d8829b 0x42c0ca814d090e))) (q (q (w 0xff4201814b06be 0xac381809c8057 0x60426c8ae70ce2 0x159429786a30b3e) (w 0xbe424a867103e6 0x1a8c0fa81628057 0x5c0e7852f0ce2 0x52e620868e813b)) (q (w 0x5c0a589e70a19 0x27429786710d46 0x8942dc8208813b 0x277c34580550297) (w 0xe0c1c48b590416 0x14bc4d9809d0666 0x7840f186a30ce2 0x12c0884055802e)))) (q (q (q (w 0x277c16882a30296 0xe0c1c48b590416 0x26cc347868b0666 0x5c20e80550097) (w 0xac35186710a5e 0x215202ac1e1039e 0xac0e781e10096 0x3464338852f0d46)) (q (w 0xc14678811e8097 0x23cc213868f11ae 0x2bc01e88f70caa 0x1fd43d987d5118a) (w 0xac29789b310da 0x78c0cc86a30ce2 0x15668c805503c2 0x20fc04ec6591061))) (q (q (w 0xac02a84ef0096 0x20c445788548097 0x12c01586a300ab 0x346402a404b9a32) (w 0x1a8c015804b03b6 0x12e45788c08057 0xcbc10289a30725 0x321c58a4055979a)) (q (w 0x1af416841118536 0x268c1c88609052e 0xa6c19786a3040a 0x19e44208337179a) (w 0x235c1be8aba8297 0x2b2c683853b0b16 0x21040a5804b170a 0x12e68c86a30cf2))))) (q (q (q (q (w 0x9bc1338bdb1879 0x8bc199821910a6 0x1a8c0828b1505aa 0x346442a82a30006) (w 0x5361e584c68297 0x123c26880d316e1 0x14ec6a28855029f 0x12c68c814b10a6)) (q (w 0x1014103840a8297 0x53c29d833503b6 0x20c441784d104de 0x52c0b1c6a30012) (w 0x52e0158d190096 0x13445f6856915dd 0x2ba20f9c8f3091e 0x2bbc2b48d6306fa))) (q (q (w 0x21540fac48f09a2 0x52c42986a30056 0x3464015804b02c6 0x58c0fa8b4e8097) (w 0xac3518c4903e6 0x52e213804b1a32 0x109c0f9cb4f11e5 0x101441441f59a32)) (q (w 0x19e4420832f135e 0x101400542058d46 0xdf416985690706 0x22bc0a782a3020a) (w 0x9bc1028163138e 0x1a8c0a581f509a2 0x12e0258d190056 0x52e0be831f11c5)))) (q (q (q (w 0x321c55d81051629 0x52c46b414f8536 0x54a025cd190096 0x414169809f06b2) (w 0x132a0a5c2a3092e 0x24c20a9c4d90742 0x2bb42f74163976a 0x13242c986930c22)) (q (w 0x54c2c680330ad2 0x213c35188af02fa 0xb4c58a82d50706 0x52c45789a917f6) (w 0xac35189c7072e 0xe0c4ef8b5882a7 0x279c59a868e83eb 0x54c325865103ea))) (q (q (w 0x2ee20a9c6a3115e 0x2352102c7cf0caa 0xfec10242358caa 0x16aa102c17d0802) (w 0x43410242978756 0x53c06d814b02a6 0xac35189c7072e 0x20fa06dc04b0936)) (q (w 0x36e0be80db0c82 0xa5a0a5c6550fc5 0x17fc0a7c72b127a 0xf41d586931682) (w 0x231447888eb0b26 0x13bc2f485e30cde 0xcdc3d986a3115e 0x4420a9cd191062)))))) (q (q (q (q (q (w 0x4465e38abb0122 0x54c102c65511e5 0x12c68c87d511ee 0xbac4e6415381b6) (w 0x8241518c9485f3 0xbe447985e305a2 0x2d640fa820b01ba 0xc1419983830712)) (q (w 0x2c4088886d02a6 0xe5c45787f50332 0x36c41887d5138e 0x12c68c849b0d46) (w 0x53206dcaa30097 0x2bca088c56909b2 0x12c431414d8d46 0x315206dc0db029a))) (q (q (w 0x3132025c0db0096 0x20c206dc4d90ad2 0x3fc0f94153963a 0x1a8c33b8b5916c6) (w 0x12c27881e118d6 0x12c68c81531a32 0x4ac00580d882a7 0x13c40f080ff01b6)) (q (w 0x13c458c85431546 0x54c5e7853b0056 0x54e02581e10d46 0x3620facd191061) (w 0x14c3a985bd0e02 0x78429d854302a6 0x1d820a9c04b09e2 0xe841d18d19106e)))) (q (q (q (w 0x54c103840b0016 0x1a8c2788b2b1632 0x54e02581e10056 0x346c5b180ff0ae9) (w 0x168c243850b16b2 0xac351859d040e 0xcdc596815303c2 0x34640f9402b8096)) (q (w 0x12c635802b09ba 0x7d658e81f48057 0x2a8a015c04b0056 0x78435181f5115e) (w 0x15467d42078096 0x78435181f5115e 0x31b409540558096 0x15410384dd01fe))) (q (q (w 0x150c0fa88af066e 0x7840a9802b0a76 0x21ca015c6a30096 0xe7c137404b8caa) (w 0xc0c003800b0816 0x15a42d0405588f2 0x7d632d848482a7 0x7d60fa8caf1115)) (q (w 0x81e3518c450056 0x17820c0c5650301 0x14142b942f98caa 0x1a5a181c4cd0996) (w 0xe7a19bc55b0c3e 0xda21bec10d020a 0xb5413182a11336 0xc8c0a4426385ae))))) (q (q (q (q (w 0x14e425841498ce6 0x19444a14323876a 0xe5e6b388e6872b 0x214a1fdc31100cd) (w 0x119450a44059ad2 0x121e32e88e6883b 0xe4a277c2731409 0xc4c15b44f1960e)) (q (w 0x1d0c63289a28a0b 0x1c52285c9390536 0x2432e88390bb2 0x20fc2bac845000a) (w 0x2c7432d87728b17 0x27604e80050012 0x3fc30380eb0995 0x2b22075c4d7091e))) (q (q (w 0x2ac53a458d8a82 0x1f1404e858a8b27 0x162e2318c6e813b 0xf6a2d0c3db099d) (w 0x3364115443f887e 0x16f663c85ca8b73 0x19aa304c65d0ef5 0x272464846779792)) (q (w 0x1af633287728d17 0x1c0e2b2852d0b39 0x1d4e13c81b50701 0x142ba86411175) (w 0x42c52b40058012 0x190632a88ba8aeb 0x1d8626e80f913d1 0xca23bdc6410ea9)))) (q (q (q (w 0x8562128693042a 0x1d5438a85d90c11 0x17e23bdc77b0c13 0x12c2053c0a7016a) (w 0xac433e44e989d2 0x24f44a38a810b66 0x17c2158c3ab12f6 0x5522f8c5cb0422)) (q (w 0x275a3e2c56d0392 0x15944eb47d58ad2 0x305406387549053 0x148c473880513e6) (w 0x12d2417c50f0a36 0x2ee22ddc9430b76 0x24ca418c47108f2 0x346447b48418a36))) (q (q (w 0x1f8a439c4d510db 0x346405b88f709c6 0x21ce43a887311ce 0x23da44bc1df0f7d) (w 0x230624788af8cc6 0x176448d85ed17fe 0x223c4d488ae918b 0x1d542ec891b0cca)) (q (w 0x80c46280c90582 0x239c26a88ae8583 0x21146848632918b 0xb044628cb88c67) (w 0xb06498887511ce 0x147e22e851f0b0d 0x23163df8aa91009 0x1e42160c2c110cd))))))) (q (q (q (q (q (q (w 0x111404047918356 0xa0c58348d78116 0x229c3548be291df 0x4bc66b812a9287) (w 0x7244e3c0ef135f 0x4b433289b8939b 0x1b34159888e93d3 0x16b43aa876d136e)) (q (w 0x180457d80a10186 0x88c487820913d2 0xdb418989cd0bc6 0x109c49689331286) (w 0x246c15481f70bd2 0x223a213c4ed0bb2 0x176465249438cca 0x27a63a588f6939b))) (q (q (w 0xb5a50ac0dd01fe 0x178c10d8a150df6 0x17a449689cd198a 0x246c154836d0352) (w 0x208c21389030bb2 0x86c4dc82a68df7 0x26e627682cd17c6 0x33415d831d1009)) (q (w 0x6644f449cd8142 0x23542dd8131091e 0x8c41268b3c93d3 0x27a40908209045e) (w 0x246c2f685e30442 0x208c4dc84ed0bb2 0x27a6481892d01ba 0x25dc4e686010f35)))) (q (q (q (w 0x8c4126836b0722 0x8844878209045e 0x26e44f4812d0bc6 0x109c27682a903ee) (w 0x24c443386fb114e 0x219c49885e9125a 0x25e21b5c8670446 0xaca213c8810686)) (q (w 0x109c44782db13c6 0x1efc45382790622 0x201438389630332 0x3343aa80ef138e) (w 0x16ea077c0a10186 0x86c49680ef1182 0x246c0fb85e90bda 0xdac11184ed0bb2))) (q (q (w 0x246a077c8671262 0x17644e0821b915e 0x50c6058a608567 0x17642f685fb11aa) (w 0x243c33388f7091e 0x25845d48201049e 0x7dc422838f06be 0x240c34e81770552)) (q (w 0xacc353892d0d52 0x20bc52d41438382 0x118c51e85850aa2 0xb7415a870d0ebe) (w 0x18cc447436b998a 0x50c182824d06d6 0x240c3f181f70442 0x229c353892d0d52))))) (q (q (q (q (w 0xc741b541438566 0x1d541518b9a8443 0x88444789551a12 0x1f8c0fb8143100a) (w 0x1a9c49686a91206 0x24ea0a1c2b3114e 0x8863f58755018e 0x8841b5c5e30411)) (q (w 0x6b40db88050f7e 0x1aa448181430332 0x1f8c15488a712ee 0x24c443380ef0566) (w 0x14f44e28a5a8287 0x20a452d44279206 0x124425980c70eaa 0x18cc44784271062))) (q (q (w 0x1efc273853d0442 0x6ac0da8903100a 0x1db2110c1990372 0x109e30085ad18fa) (w 0x109c248c5e3121d 0x24cc213c31305ce 0x240c352869b125a 0x18ce3f182b303ee)) (q (w 0x18d41d38a0d0b0d 0x1c2c3b485ad0b62 0x123c26a870d0ebe 0x7dc1c08d1911ee) (w 0x1c643f1822105ce 0x3bc0a186331392 0x239c49882c110ce 0x235468887be8443)))) (q (q (q (w 0x8243aa89d90fd6 0x123c60a8d330142 0x2014436854909aa 0x18c435882210622) (w 0xacc173836d0552 0x50c31985770fc6 0x239c498886701de 0x1c3437282c1121e)) (q (w 0x8842f4892c8443 0x270a110c93110ce 0x284499880510e6 0xad415c83130622) (w 0x16c617381f70552 0xc4449987131009 0x16c432482b50626 0x7dc1048251049a))) (q (q (w 0x1f8c11082e70552 0x24c416080ef0286 0x24c443385e311ce 0xbbc64b890e8287) (w 0x12c41d38c150142 0xf7a110c4d5091e 0x1b9c396811b117a 0x118c2c287630eb6)) (q (w 0x3054050822111aa 0x135424784b1074e 0x34cc3aa89f30aa2 0x240c68c88f709aa) (w 0x19e40fb869b14fa 0x1f8c0d082e70a92 0x8844e0886c8443 0x1a14128836a8443)))))) (q (q (q (q (q (w 0x19e411088a712ee 0x3bc43382a91262 0x68c3a542219046 0x2bdc2f48903125a) (w 0x246c07385ed11aa 0x1f8c4e085d911ee 0x31a4487436b9046 0x16143ac893d0b9e)) (q (w 0x39c2ac874b1236 0x39e23187e30346 0x16b42a889730ed5 0x243c3aa860113e6) (w 0x123c2dd85e3018e 0x118c07388f709aa 0x24b40d185ed11aa 0xdac35486a71206))) (q (q (w 0x39e41187e303ee 0xdae2f484271259 0x88449980e7114e 0x1f8c433893103ee) (w 0x313c49940e781de 0x139c57c88a706d6 0x8863f181f71206 0x15442f48d551259)) (q (w 0xec47b82fd0b8e 0x303406e80df01c6 0x17b446a83710f22 0xaf438686e50ebe) (w 0x22fc49282e70622 0x208c0cd80af03ee 0x24b4530849086d7 0x66c4b586a70a46)))) (q (q (q (w 0x235415988a70fc6 0x2014110836b0bda 0x1f8c0a1882301ce 0x24c4160886701de) (w 0x8da073c1f711ce 0x1dd2077cb150542 0x2bc175897f01ca 0x50e612844681cb)) (q (w 0x32ba110c82d1259 0xb0642282b386fa 0x39a074c10501d1 0xdae4338c7f0cae) (w 0x2ffc247898f088d 0x109e42282b3091e 0x1cc44ad8bd51189 0x31443c487870d9a))) (q (q (w 0x21d410488a7049a 0x111c1088ca9041a 0x330c43a424d874e 0x327a248c84505d6) (w 0x9342b984cf07ae 0x196c4478491088e 0xfe41fe84290582 0x1f8c46a83b91206)) (q (w 0x135c26984d10956 0x223a126c48f084e 0x1f8c40280e517f6 0x30c063809510ea) (w 0x132c1eb87551856 0x12bc24781f7108a 0x21d2072c823049a 0xbac44788a70a16))))) (q (q (q (q (w 0x111a160c2e505da 0x39c1b5886701ca 0x211416040e591ce 0xba40e388a68583) (w 0xb043f186ed138e 0x50c3aa42c191ce 0x12bc24787e30186 0x219c473836b049a)) (q (w 0x1754110442781ce 0x23542a88903035a 0x111c5ed873d07fe 0x1d540638805108a) (w 0x109c22384cb07ae 0x12bc24780e50582 0x39c1b58867049a 0x39c42282b311ce))) (q (q (w 0x240c505893281cb 0x31c29c8545100a 0xf4427f87551772 0x132c264814310ea) (w 0x12c465780e91952 0x111c24781f7096a 0xace29c8cf2849b 0x151407488271771)) (q (w 0xb062478bcb0962 0x39c43380e50499 0x152425b424d91ce 0x28418988051266) (w 0x1b3415c82b512b6 0xad64538c510f12 0x1d5411083d71705 0x111c5fd82a30baa)))) (q (q (q (w 0x83441181a3195e 0x7dc6548875056a 0x32bc2238211091e 0x135c3f18caf01d2) (w 0x134448184d311aa 0x39c43380e5049a 0xbfc43a420d91ce 0x88617282df0fc6)) (q (w 0x26ba126c1e1135d 0x2014126890316f2 0x24cc17488a712ca 0x3fc16088750aa2) (w 0x223c26b82ff0c0e 0x3a4285424d8442 0xbb417588a710ea 0x884447824d0fc6))) (q (q (w 0x211443380e5041a 0x5b2072c0e711ce 0x55a04cc0910132 0x196447b420d8a06) (w 0x117a072c0e701ca 0x15941d940e788b2 0x93636685048443 0x4aa15ac0cd1009)) (q (w 0x2541d042b989da 0xb7e2b586268583 0x300a172c65d1231 0xe7c1f7809b0b76) (w 0x165409583730262 0x12e204dc4b31676 0x300c1b981e90b2a 0x194424983a3131a)))))))) (q (q (q (q (q (q (q (w 0x100c2a7409b8136 0x1d9c14b41e987f2 0xc5c1a88a0685ff 0x2ffa1cfc52706d7) (w 0x29340f343b39aba 0xffe0d08a0e87df 0x15fa213c10b166d 0x1cac3ac83e5022e)) (q (w 0x117e1eb83a4822f 0x21ba248c6010b55 0x22b2249c8470bb2 0x27a255cb1711de) (w 0x141c329409f854a 0x25604880950992 0x17da257c10b099d 0x161a25cc03b0072))) (q (q (w 0x123c26345038bea 0x2a401f454f89aa 0x157c1a886968153 0x16c607c89628ab3) (w 0x16ee2af81a30b09 0xf222fac3f91831 0x189e1ef83e5003a 0x25c22bac1bf0ae9)) (q (w 0x41416a435586aa 0x9c26546338546 0x1d943bb4635891e 0x1aea329c8330c02) (w 0x1ac44e046678aaa 0x27cc62182fc8d2f 0x157c4c9454f8a9e 0x12e249804a8d37)))) (q (q (q (w 0x1432249c00301a5 0x30445d2450d9056 0x12e02588748ddb 0x305221bc4370d75) (w 0x30841f046fb8a9e 0x1c2e0ec859a87c3 0x12ca22bc457187d 0x9b4316470d8d8a)) (q (w 0xf061a583c08e27 0xeda1bec37d17b5 0x25ec54043b78852 0xbdc1248d3e8e97) (w 0x132c1f38c708493 0x38c29243e7904e 0x38c2fb452581be 0x173462d45f781be))) (q (q (w 0x195445347658b9e 0x1c4e22687128ecf 0x2d323b5c1a10fc9 0x4345a6477581f6) (w 0x1e6e062877a8f23 0x205a1dbc3b70b7d 0x10023f5c7b5034a 0x104435d44018186)) (q (w 0xe041bd868304b6 0x54a0b4c1690612 0x184c3be430983c6 0x161428986c08823) (w 0x132a289c4490b02 0x16064d48bfb07b6 0x1a0e0e484f31a4d 0x34ea360c1410325))))) (q (q (q (q (w 0x1a74622453b8a76 0x916122841a8efb 0x109a15fc0ff057d 0x7bc160441b8ad6) (w 0xb061ae89de83df 0xe72213c1cd1a71 0x1394630439d8a86 0x5261ad81489057)) (q (w 0x34b21adc4951051 0x1a845de48298a96 0x1562388054905f 0x2d5a418c0fb1085) (w 0x2fc466141438286 0xa3e355828e9087 0x256a131c1f104c5 0x2dc4f0484585ce))) (q (q (w 0x5a633d8168908f 0x1dca33dc2a30ef5 0xe861d083a3106e 0x19fa1aac55f06a9) (w 0x117451343a389f6 0xc08285a08ee7 0x20de18e89588b43 0x2c1c436c05d02e5)) (q (w 0x4ea1b0c36112c2 0x21be42888d50bb2 0xb7a133c69f04cd 0x13740e4812f004e) (w 0x245a16fc0f90ec2 0x196c4434761888e 0x21d625c86b490e7 0x654229826d0c55)))) (q (q (q (w 0x1022136c10907a6 0x15a42cd4409827e 0x3464476445388e2 0x1b7a315c76102fa) (w 0x19744994761908e 0x22f656088f49103 0x21942ec88811231 0x23160ef8c089183)) (q (w 0xf060da82790781 0x1d4607e80f30ea1 0x3d2477c6551265 0x24ba49dc29b0182) (w 0x23be47789559182 0x256607e84e117b9 0x12824adc72b1681 0x1ac433740a7814e))) (q (q (w 0x4740718bde8943 0xfdc39c84b9023e 0x2e443b984571756 0x5a60b485868d63) (w 0x1ac23b9c4e10b61 0x112c4c346b18346 0x102e2058b6e8897 0x108c241844102a9)) (q (w 0x1ac02180890102 0xa7c06082c68087 0x108e46f804a82ab 0x2ec1888989056d) (w 0xcbe197804a91bf 0x1f561ad87d5000d 0x2392381c4d10e05 0x1a7c4f749638a3a)))))) (q (q (q (q (q (w 0x25e662b8c9a92e7 0x159e2b3856d120d 0x15b62b8856f120d 0x23aa4bfcac711d5) (w 0xa4442c49878cbe 0x15b62b6897e9313 0x5ac599498d80be 0x1cec33a8499054a)) (q (w 0x1bc0358907046e 0x17c02e883500e2 0x4244bf416b931a 0x64c0ca813f0e76) (w 0x25e44c681bf02d6 0x326a0b5c83500ba 0x126652a889b06be 0x14dc298890d11f2))) (q (q (w 0x31402580bf0fb2 0x242a33ac0c711b6 0x197c32a88eb1162 0x243444d8a5511f2) (w 0x19d44f68361121e 0x4fc0df8835120e 0x236c04b818b00e2 0x12c05f87d9018e)) (q (w 0xfb41dd4675818a 0x22c11b8253085a 0x5cc2cd824905ee 0x12a129c53108f2) (w 0xca45c543bb8932 0x94c47c83bb121a 0x31446d87d90cea 0x6fc41a80c7017e)))) (q (q (q (w 0x1bc038813f02d6 0x2e544c3418b8316 0x248442c425386ce 0x243a1b3ca550fb2) (w 0x62c0b68b0704a6 0x5ac0df883500de 0x1104483418b827e 0x92427f8087083e)) (q (w 0x94e41a816d02de 0xfb60df856d031d 0x152c47c83bb1219 0xeee46d83ed0a82) (w 0xfb617381b91845 0xfb447c84790acd 0x204043803708aa 0x5cc1b082491136))) (q (q (w 0x3143ec804b0776 0x94c05080c7017e 0x20d40c5818f0aa2 0x62e09f816b037e) (w 0x40e080810315ad 0xd9c47c418b8316 0x14c4483854711b6 0x12c038819109fe)) (q (w 0x1bc194890d064a 0x20d40df813f031a 0x23e42b5897e831f 0x2fc46d87d914aa) (w 0x24340c7816f018e 0x1bc19283290096 0x20d40818191031a 0x62c09f816b037e))))) (q (q (q (q (w 0x13fc20f89068207 0x21c048844102de 0x1bc1418193031a 0x20d4081889b160e) (w 0x62c09f816b037e 0x29541c7889a8207 0x26243ec890d11f2 0x23e44868a551136)) (q (w 0x236c3ec85310a96 0x31c05f8071120e 0x6440c684ff0096 0x2640b9895302da) (w 0x6fc09f818b0206 0x2584360409982d6 0x1dea081cb6b051a 0x3f4612416b984a))) (q (q (w 0x62e28d8ac482df 0x1b6c46785ed10c1 0x63e2f48850831b 0x27e20c9c0c70ef5) (w 0x157c534425385ba 0x63e2f3818e8507 0x2a821b0c65d11d9 0x63c467818d09be)) (q (w 0x63e32e8914831b 0x26721b3c6551259 0x25643bd43bb8a72 0xdcc3bd43ed8c06) (w 0xfb627083ec885b 0x12660c683671251 0x2f6c3128bef0cf5 0x137e27080ff091e)))) (q (q (q (w 0x12a27fc55f1459 0x4143bd45319272 0x2e722b6c10d0acf 0x19643fa45e7913e) (w 0x2c0c1108b6e8c4b 0xeea33ac4d9020a 0x30f425b43bb89ca 0xa8c0a344b78c92)) (q (w 0x139617589fa828f 0x192628d85230fe5 0x2aca074c0e916ad 0x8bc221862d08a2) (w 0xc601881948887 0x1f744958a5511c1 0x19ee607822688a3 0x146433d874b0e31))) (q (q (w 0x6e41d5846313ca 0x16143a587588d83 0x1b060dc84630d82 0x168a39dc6e714bd) (w 0x2a4408f47f388f2 0x20d62ec88488feb 0x19bc3e380cf0135 0x212a04dc5d9000a)) (q (w 0xae2424caf70d52 0x1eb40ef8a451156 0x1e5436687791066 0x175c4288ae50f32) (w 0x12c42483130f8e 0x176400b88350136 0x5c4fb8ae48137 0x1d1c3cb867c8573))))))) (q (q (q (q (q (q (w 0xc4c15c467d9502 0xc4c2ec82b88f2b 0x1fa44558cbe9067 0x1f1c41980a10176) (w 0x20d404d84050bb2 0xc144fe886e9067 0x101450e82c703ee 0x1dea424c04b0536)) (q (w 0x1f1c06087758eea 0x12c14d85d71092 0x20d404d85d91066 0x26c2ec884a8137) (w 0x17642e6885916d2 0x26c27987c68137 0x180433e409b8bb2 0x2dc4fb8c8a8cfb))) (q (q (w 0xbca419c313002e 0x214c29e87950142 0x2812179c8591066 0x21443d684670e96) (w 0x2c5c2eb88ad04e6 0xc1442586a903b6 0x216430082f3000a 0x2dc2e685d9106a)) (q (w 0x2a2c4ad474b8136 0x21443d689270756 0x1aa40ed85d70956 0x5c002874b1096) (w 0x176441a885905e6 0x214a3a5c09b0b9a 0xbcc3a5884b15f2 0xbce04d85d90b9a)))) (q (q (q (w 0x1d2e14d80d10f39 0xb1c0fb830513f9 0x2a623cac29b143a 0x219c3ca879b078a) (w 0x214c2eb885110b2 0x1734179804b0e96 0x3012179c5d9106a 0x2d340838afb0682)) (q (w 0x1a021a0c29b093e 0x1da43cb85b3180e 0x149c0f387450e8e 0xf1642888530756) (w 0x12345b483410e29 0x1fa430083c509ce 0x20d42e685d710b2 0xbcc04d86790bb2))) (q (q (w 0x2bc15c88588683 0x17642e687e9063a 0xd0402582f30136 0x29040be88548137) (w 0x26e2ec809b1182 0x26ac3bd81071699 0xa6c0028b2f064a 0x176404d88608573)) (q (w 0x5ae2b6816a8137 0x15b40b582a31649 0xd062ec886085e7 0x21421e2c5491829) (w 0x214c43386c10bae 0x2142273c84d10b2 0x16ce42c85d719ea 0x1354340c48f05e5))))) (q (q (q (q (w 0x21942d988530d83 0xd5c120827a8b67 0xcdc21885590456 0x1c1439283c90c3e) (w 0x2eac53d84b90b6e 0x1b9c4a8872d0ef2 0x1d7401e803b0072 0x2fac3b187570eb6)) (q (w 0xeac231855f0b76 0x12ec2e088670346 0x3072115c017109a 0x212c34e835f0382) (w 0xae402580b709ce 0x34941178b310fd2 0xeac11588090216 0x214423186c110a6))) (q (q (w 0x216400b85b30bae 0x194424b87748457 0x8ac3e384e305e6 0xd0441a85d90b9a) (w 0x85c4f5422b90ba 0x284210bc16b0ef6 0x2a8a120c55f12ea 0x5b2115c5d90456)) (q (w 0x8ac42b416d841a 0x350204dc5d90136 0x174404d420d8342 0x2dc189867c8137) (w 0x123c26a84b08457 0x12c0688c2884f7 0xcde36688368573 0x35221a0c27908e9)))) (q (q (q (w 0x34cc3bd43c98cc2 0x26e1e4809a88eb 0x33aa1e4c97d18e5 0x180415844e7861e) (w 0x156607e877a8563 0x10b22d9c50902e5 0x10b60e980cb0c06 0x902163c2c70095)) (q (w 0x152c4a742418352 0x161427d852a8b9b 0x175e0d98a828ba3 0x1dea2ecc3171611) (w 0x1fca003c00b000e 0x54c003467d83b2 0x54e0ec867d1642 0xf7a360c4790e15))) (q (q (w 0x1ddc39584590862 0x116630f89708863 0x1eea382cc110e72 0x152c003415182a2) (w 0xc1c51c45378a6e 0x14cc2a280068a97 0x15429d85a28a8b 0x1a02ac1e30612)) (q (w 0x1b7c688430988e6 0x26c09d453b816e 0x1c562f6886e8e17 0x24543a5c65d1259) (w 0x1dde32e88048eeb 0x34743ed47958ff6 0x1e7632e88a68f37 0x19843d6c09b1945)))))) (q (q (q (q (q (w 0x1fa604d8ada8f8f 0x338a3f9c27916bd 0x197448248098136 0x20d633088869067) (w 0x63a41bc09b19b9 0x26c6b348498136 0x21361a58a389097 0x19f2428c09b1065)) (q (w 0x1434259467d8a82 0x317a286c6710a66 0xcb402548538136 0x21561da84b0865b) (w 0x34c242bc48f0221 0x14ce299885987fa 0x161a1aac61906a9 0x3e43434861926e))) (q (q (w 0x21964298c5a8d0f 0x10fa1e5c3cb16cd 0x1745598081004e 0x344025443f8896) (w 0x219e23b897281a3 0x29da065c0cb0095 0xa7c025489f88c6 0x1836350860c853f)) (q (w 0x22ae0d580af0475 0x582456c5e510c5 0x22c6293896d0dde 0x12a0ffc1ff0095) (w 0xb2402542c5858a 0xcae195804a8593 0x12a067c0cf0095 0xaa406942cb8596)))) (q (q (q (w 0x35e15480d681a7 0x12a06cc2a901b1 0x30402540c5818a 0x326064804a8183) (w 0x12a14dc29b0095 0x80c025429d853a 0x82615482088407 0x12a161c2c30095)) (q (w 0xce4025433b8676 0x23b6531804a8673 0x12a434c2a910d1 0x28740254325864a) (w 0xc9e193804a920f 0x12a486cb110095 0x2cfc025426584ca 0x24de5d0804a9243))) (q (q (w 0x12a49ccb970095 0x1234025494f978e 0x1dbe3b7804a891b 0x12a24fc49f0095) (w 0x26cc025423d847a 0x256e56a804a92a7 0x12a4b6cb7b0095 0xa40254973936a)) (q (w 0x180e301804a8053 0x12a119c2a90465 0x2ebc0254975961a 0x210e421804a92f3) (w 0x1f223a1c7430095 0x32a402547c98552 0x21c6154887092fb 0x12a4bfcb490095))))) (q (q (q (q (w 0x267c025406580ca 0xfae1f5804a930f 0xcfa4c4ca2f0095 0x142c025433f8552) (w 0xa3e147804a8a17 0x12a4c6c2a91ab9 0xaa41d9498f935a 0x264e514804a8767)) (q (w 0x12a154c2a90925 0xfb402544939276 0x5560aa804a87db 0x238a025c42d0095) (w 0x2d8c278442d8d7e 0x14d42a3800689e3 0xa5c4ea81e68a6b 0x1a3434785ff0a1e))) (q (q (w 0xbc10f82188d7f 0xc2249dc12f05aa 0x337c2d1430988d6 0x36c26c8ccb1642) (w 0x1344247885481b7 0x1fc034837e88d7 0x1fe19788a280d3 0x280220fc41f0f9d)) (q (w 0x20aa42ac523128a 0x1954402482b891e 0x123c5f7877a928b 0x20ac33a499d89b2) (w 0x832004c99d0012 0x24c440f87df1a86 0x136424789948ceb 0x1bec32d89169057)))) (q (q (q (w 0x101c44385651072 0x2443944078012 0x215c20380069073 0x13a441c8916880f) (w 0x13a62478407075e 0x2441f880230ef5 0xeec2748bdb079a 0x13642038473075e)) (q (w 0x88420584ca8777 0x136408887d5021e 0x43e4158009091e 0x2442d382210015) (w 0x1af2005c82b09b2 0x43c4cb83bb0012 0x1f543bd40098016 0x30c415848f09b2))) (q (q (w 0x123c26c84b30012 0x2e24c88a08013 0x14b42478111000d 0x9ba004c0090a72) (w 0x2600482671462 0x208447a841b1119 0xed2048c8e51202 0x134413788270442)) (q (w 0x1d9c451410f891e 0x195445141118136 0xeee3528c4484cf 0x142a1f8c6251001) (w 0x1d0c14d89a9121a 0x268c1c74407907e 0x23cc20388628817 0x319a239c88b16fa))))))))) (q (q (q (q (q (q (q (q (w 0x18469a44e9833e 0x16043e7805708f2 0x884097882700f2 0x125c41f81e109ba) (w 0xa8c58a8231045e 0x2522030c0ff1176 0x2843f88801033e 0x18447f855f0256)) (q (w 0x142e07f893102ee 0x8bc03c841f1565 0x11042278ab280f3 0x5d403c83d1099e) (w 0x49c02b814700ba 0x1e645d849701fe 0xcc403c87f10251 0x23fc49884ff1002))) (q (q (w 0x864285817700c2 0xa8c58a822f0c66 0x340a03cc0ff1176 0xa3402b81290fe2) (w 0x23fc2af8b1500f2 0x24c41ee817700c2 0x15e07f88bb0546 0x24c402b8bfb1769)) (q (w 0x15e07f88bb0546 0x6640e98a9f1001 0x18447f855f00ae 0x15e0bb83dd1262) (w 0x2b34128868d125d 0x24c41c38383044a 0x26dc32580ef04c6 0x26a4160820f199e)))) (q (q (q (w 0x74c47f880110c6 0x3fc0bb883f03c2 0x31dc43140618006 0xc24d815901b2) (w 0x2a04308890a80f3 0x146c4bd892f0d22 0x316453487590a1e 0x2eea06cc55f034e)) (q (w 0x51e11887bd1732 0x190c22185f10bdd 0x1ef40a3808b005a 0x89406c8201049e) (w 0x2c1c13189310142 0x32ac325864f01de 0xb041078ccf18ee 0x1e440088631352))) (q (q (w 0x18441884dd11fe 0x20fc1ee80570006 0x5d202bc0ff02ee 0x186118833102da) (w 0x2df4445805711e5 0x1e616d884c80af 0x36658f8cff0b45 0x23dc077c09b06c1)) (q (w 0x23ca0b6c8f3028f 0x6ec2dc421981de 0x32c098422f84f2 0x5b433482048463) (w 0x73e0e7828e840b 0x1fea131c31d0d8d 0x3414445428d8cae 0xb0600e85c6851f))))) (q (q (q (q (w 0x30d21c1c4651ad5 0x424532441f8a8e 0x2e605c85f68883 0x25c2221c98b1a01) (w 0x142e0dc84ff88c6 0xcee18289410675 0xf6a296c0b71a21 0x2c2a1adcaff06b6)) (q (w 0xc4403c45399726 0x125c08284ce8a8f 0x168e1a58b648b03 0x39a19dc6cd0675) (w 0xe0c01f40e788c6 0x16dc39c86d10872 0x324201fc0ab0b26 0x7401f4383817a))) (q (q (w 0x2e8c591851907be 0x1a94579401d88c6 0x10e629f89ca807f 0x5b22c9c71510a5) (w 0x9f443245a796ae 0x1f3c04d8be684fb 0x171e2b287ce8b6f 0x13d627a87c90fa5)) (q (w 0x53632d814d0909 0x5360a68d191529 0xa7c163c32f058d 0x190e2f188648c4b) (w 0x9e443288c50f79 0x13c1d581328d1b 0x1a9621581728267 0x5cc040806b02ad)))) (q (q (q (w 0xa6c5fd8ca082af 0x1f34171801705d2 0x26a4082877e8d7b 0xa6c00b8659169e) (w 0x1af43e682e305d2 0x1af632a87de85c7 0x2192100c20110c9 0x177c43246d18bd2)) (q (w 0x11fe26c847e8bbf 0x144e28984570ccd 0xb02108c21110c9 0x461f283df0022) (w 0xb0632489631005 0x32c21f2c04d10c9 0x384376464989ba 0x47c08d8d290076))) (q (q (w 0x1532333c6e50ebe 0x21922a6c3f90806 0x17ac43245d58baa 0x1e2439081688bd7) (w 0x1e1c3af8781128e 0x180c57e864082d3 0x180c3aa84dd03c2 0xb2a320c1e109ba)) (q (w 0x190409146ed865a 0x7fc43247158b4e 0x5541c586028eff 0x1c5447f84e3188a) (w 0xe2e2d386410f16 0x4bc320c04710c9 0x1f2632e89028e2b 0x20ae04d87d591f6)))))) (q (q (q (q (q (w 0x23fa41cc21310c9 0x1222426c82b0caa 0xf3c2f283bd0796 0x213448140498092) (w 0xf2e32683d4877b 0xa1635582850731 0xef40f084dd0e29 0xe2e2d3838b01fa)) (q (w 0xb221dec0cb0dd9 0x5421eac0c1053e 0x71c46441518f62 0x189606086248913) (w 0xcb40e9823d12d9 0x15dc35682c10196 0x32c032423d8a1e 0x1dec07e8c7480cb))) (q (q (w 0x84c2f746ed8c4a 0x1455c81ff044a 0x156437e4213808e 0x1242fa84cc8bdf) (w 0x774090877b1362 0xfb402987730bde 0x1894002802909c2 0x10e14880428093)) (q (w 0x184449083b704ad 0x1455c821303fe 0x3fc4be4121865e 0x169c4328caf088e) (w 0x1ef42af8c9c83ff 0x242c477823d1002 0x12c49881dd103e 0x1dcc2f280490016)))) (q (q (q (w 0x13842f683ed00a6 0x15dc014836d07ba 0x84e43788d08093 0x180467a895711b9) (w 0x15dc014883308c6 0x33d448743b78136 0x15dc01483b711ce 0x238c364890a876f)) (q (w 0x15dc0148213076e 0x169c1c581ff0092 0x11e023877a876f 0x20740e385b10c06) (w 0x309c3ff875909d2 0x24b427183ab0096 0x24a40c688e11212 0xa40ff85a7076e))) (q (q (w 0x17820c6c38b0aee 0x6342f18931080e 0xd520c6c5a703fe 0x2004090881f033e) (w 0x245c4cd83bd0ef6 0x142e784230406 0x118c2bb80290c4a 0x9c2090c92911a2)) (q (w 0x32c3bd88010086 0x6642af86ed103e 0x1dc3ac85870afa 0x118c44581211216) (w 0x24c449488d1080e 0x23bc3be862511c6 0x1242bb8029031a 0x10e2d3838b03fe))))) (q (q (q (q (w 0x147440081d300c9 0x15dc014877d11c6 0x138c02540498a1e 0x10c024823d0582) (w 0x15dc01481ff0b4e 0x198423940298716 0x7fc01485e91262 0x10e07f82648053)) (q (w 0x23444e989b10995 0x12645d80fd107e 0x12e07980fd1175 0x2192014c02910c9) (w 0x7744c24065844a 0x144428c8a2a8243 0x636117898319fa 0xa20e3c9bf0051))) (q (q (w 0x197421641dd8cb2 0x80e3a1886483ff 0xa2117c40511c5 0x7740e3423d8cc6) (w 0x26c3f38028838f 0x1dea014c23d038e 0x71e07f88310692 0x71a0eec65d0ff5)) (q (w 0x243a0e3c4e30136 0x8f62c98cf50c86 0x5b427186db1259 0x1b6a132c6691976) (w 0x19a465d816d09c6 0x8f611e826484e3 0x26c1a481210ef5 0x1aa4481426589c6)))) (q (q (q (w 0x5b411e8c4506ab 0x198411ec6691976 0x16c41a480468717 0x11e271809b01f2) (w 0x138c04d80f30691 0xabe07e82ae876f 0xef604d865d1035 0x138c0f082af0ef5)) (q (w 0x32ec0b683dd076e 0xabe2c988650cd2 0x220c2528717038d 0x5b40148cf5055e) (w 0x164c1ee86691976 0x54468742af8716 0xfb61ee851b0abe 0x9941f68afd11f9))) (q (q (w 0xabc444881d01fe 0x5b443280470716 0x164c1ee86691976 0x2062132c271047a) (w 0x5b443285e3008e 0x9941ee86691976 0x74c0e340478b26 0x198432e87fb110e)) (q (w 0x26c0148047159a 0xf743348cbb02da 0x23ea023c23d0b26 0x11c32e809b15fa) (w 0x8f43348cbb02da 0x1df404d82e4808f 0x11c3348d1902da 0x34640b6877d1266))))))) (q (q (q (q (q (q (w 0x16c2023c669008e 0x138c04d80f907ce 0x123c3a883e6838f 0x3ac42d82a6847b) (w 0x1adc132c48f01fe 0x239411e89331382 0x26c271877d008e 0x9c62f68864847b)) (q (w 0x354c45e823d847a 0xabc331842c855f 0x11c334823d02da 0xabe332887e847b) (w 0x5b2172c0470809 0xf9c132438b8cbe 0x13b404d80ff09be 0x996172848f188a))) (q (q (w 0x232c2318ad30479 0x19741728af911f6 0x3ec3bd43ed8136 0x2594211c0f1080f) (w 0x1b4c30083ed0ff6 0x1974276823d0136 0x9941c543ed85ca 0x5b2132c66907da)) (q (w 0xe2e2a885570c0e 0x23ec1c5827104c9 0xb94334809b15f2 0x26c32e88350cba) (w 0x71e24781c684cb 0x2192191c3230b6d 0x99632e826519ee 0x331a0e3c1c705c9)))) (q (q (q (w 0xf9a1c5c09b04ca 0x98a1f3c48f17b2 0x160c1128759002e 0xe3405081510a46) (w 0x26c440287fd0aa2 0x4bc090812d10b6 0x1d54236896505fa 0x44c04e802917b2)) (q (w 0x123c02380e5047a 0x31141aa86a7038e 0x13b413283e70c3a 0x19a41c5816d0136) (w 0x2dcc497401785ca 0xa9c16b885506ba 0x222c3de88ff08ca 0x141c0a188010092))) (q (q (w 0x209c2a8857317ca 0x5c01489d710b6 0x7844b281210976 0xe8407e812f0332) (w 0x16c430e8113013a 0x11c00b8d1e808f 0x11e023865b02de 0x2dba024c41f0771)) (q (w 0xf3c2478a590a1a 0x24c427f89288243 0x3c406089928287 0x205432c881e838f) (w 0x6ac0ce87c2844b 0x8f43b587c0847b 0x98e1e88006847b 0x9963c581b30019))))) (q (q (q (q (w 0xa9e0d981a90fc9 0x36006819d100d 0x67411242e58182 0x89627984dd07e2) (w 0x4ac1b980f10019 0x3324640400d8332 0x89400680cf05ca 0x1ef2006c1990536)) (q (w 0x2d2a112c7b30cb2 0xb9600680f70536 0xd5603589bd10c9 0x1a0c1f881af044a) (w 0x2cac16f83d905ca 0x66414d87c5169a 0x3407b8113013a 0xb7e060877a813b))) (q (q (w 0x894172c93510c9 0x13cc26e83f1035e 0x3dc04e82df196a 0xdb44c9400d801a) (w 0x27600680f70196 0x8940d28cbd1029 0x137465f809d009a 0x66400680cb0256)) (q (w 0x196415f404d90ca 0x136211804c813b 0x664026809d0251 0x24c204ec00d0196) (w 0x4c4279809d0c92 0x66400680cb009a 0x1e2c0d48806801b 0x27661787ea809b)))) (q (q (q (w 0x3dc07d80f10099 0x32c4c9404d801a 0x6bc17287b481e3 0xdb402680f10fee) (w 0x26a443240fb801a 0x3041328269044b 0xa6c40b80f101f6 0x3c6026800d06da)) (q (w 0x32c14d8b4d0519 0x20042718ace81f7 0x2014132870701f6 0x32c06082a70f52) (w 0x210c0d9804d001a 0x4a2078c04d01e2 0x2743fb80cb07ca 0x3c40bb819d0352))) (q (q (w 0x360cc800d009a 0x892026c1a10296 0x13455a409d8536 0x12bc4278864809b) (w 0x15ac49c81f101ea 0xa6c0268b570216 0x52c0dc8122809b 0x1dea026c00d009a)) (q (w 0x1f7a078c101020e 0x208a07dc81f0342 0x3c407d81a1077a 0x1f8a080c00d009a) (w 0x3ec08081078fd2 0x136026800d01e2 0x1dec078c20f10c9 0xa6c42182d5018a)))))) (q (q (q (q (q (w 0x6ac3ef404d809a 0x1dfc47641019002 0x1340d5894483e3 0x402107c00d0296) (w 0x34026820f020e 0x201404d81dc820f 0x40408381ab044b 0x36006804d041e)) (q (w 0x24cc4968491121d 0x41e32e8822809b 0x30fa107c69f0871 0xc3c47486bb171a) (w 0x195444742658352 0xa361fe85cc84d3 0x522153c3ab108d 0x26c1a44149854a))) (q (q (w 0xafe04d874c854b 0x12aa16fc5410d81 0x125c2d042e583ae 0xd7626a84748693) (w 0x2521b9c09b0be1 0x7040814095812e 0x1560c08054812f 0x85a081c1a50fe5)) (q (w 0xb6c46f41a58ada 0xd062348340842f 0x832136c07504d9 0x2d4009420d85ce) (w 0x2d614388648027 0x2192143c28910c9 0xa4443242898516 0xa4614988648517)))) (q (q (q (w 0x2192149c5db10c9 0xa044324295852a 0x9fe13f88648503 0x219210ec21d10c9) (w 0x114432405380a6 0x87e10f8864808b 0x2192105c20b10c9 0xc0ab42238446)) (q (w 0xe2e1b6867482af 0x22ea1d0c0df0971 0x84416b43d98c12 0x2c1a1f6c35f07cf) (w 0x203c16b838f0416 0xfc6166810b06be 0x1e044a383a302d1 0x1e1c3af85870866))) (q (q (w 0x206404c87b682d3 0x18cc3bd40998ff2 0x107e03680348747 0x108e4008cb70f05) (w 0x5842098417164d 0xe02209c3050a32 0x96445185fd047e 0x3b40fe8327065e)) (q (w 0x20fc48f84230272 0x17e436687211a32 0x57c0478161001e 0x200428e83050dde) (w 0x32dc08d811f0036 0x4e637381130676 0xbd4197837b1145 0x3464076813d03fa))))) (q (q (q (q (w 0x437486cd0e42 0x57c0478161001e 0x200428e83050dde 0x32dc08d811f0036) (w 0x4e437381130676 0x2d641bb88a28003 0x17f402d825900fa 0x3c41f891f060a)) (q (w 0xddc15e807e80b7 0x104c02d823f0486 0x1b540008179026a 0x3c04785af0bf2) (w 0x6c28e816102be 0x200465b811f0236 0x1b9c36686ef0676 0x618281130e42))) (q (q (w 0x26c3ed80171139 0xa241408236801f 0xf3c0788c4680b7 0x138407f812d0fe2) (w 0x2ec43bd407d80a6 0xe2a03fc641043e 0x171a09ac92f0626 0x2fbc55341398ad2)) (q (w 0x4f624784d31386 0x2a742c2825d086d 0x314a0bfc17f1722 0x1bc42c2817f08b6) (w 0x1b9c3b18b910dba 0xf8a0bfc1a30236 0x7f646887bd1a9e 0x21a10fc27f186d)))) (q (q (q (w 0x4ba010c08b0042 0x1dea043c701080e 0x966043823f8c82 0x1dea12ec05d1345) (w 0x190402342bd817e 0x3c408682d6808f 0x11b44138d608677 0xc3c5094377891e)) (q (w 0xf8e1f2812e879f 0x4bc09580250579 0x30c3bd402581fe 0x101e088889c857b) (w 0xdda04fc145013d 0xbc4236414581fe 0x11e247804685e3 0x3fc641821113d5))) (q (q (w 0xf5c1e5830286ef 0xe941ec430382de 0x34cc1ec40f581ea 0xbc624782f0874b) (w 0xe8a1e5c0230c69 0x344c1ec43a38422 0x6440ca813f0282 0x88c1ea877a8323)) (q (w 0x11461c42238c82 0x104e3bf89a287ab 0x201220bc29113e9 0x108e18283350cda) (w 0x10ce29f852f000d 0x191221bc56910f5 0x2894122405b80b6 0x57c0b08137002a)))))))) (q (q (q (q (q (q (q (w 0x91605a8236826f 0xe5615180d30729 0x2c7c38182b3000d 0x104c47642b389a2) (w 0x104e14882030722 0x80402e828704ad 0x1fe03f812e8873 0x11ce078804500c9)) (q (w 0x149423ac5f919dd 0x12962f988cc8923 0xb8a0f8c33903e1 0x188c1fb433985da) (w 0x7624e801c87ef 0x46055849d0021 0xc4c28d81691431 0xf9404341698cd6))) (q (q (w 0x17c0368006810f 0x1a036c0210112 0x1b4044c47908e2 0x9dc01d852480db) (w 0x1b9c17586b088e3 0x11e63c3875f0f12 0x17e224ec4a50d61 0x30fa1c1cb290706)) (q (w 0xfdc1c044ab88b6 0x33bc1a6834504ca 0x1c8423084ab0e6e 0x1d7c5c889a50f12) (w 0x28428242658f0e 0xd3618489f0868b 0x91a21cc6110871 0x7541184247875a)))) (q (q (q (w 0xb3c12480648463 0x20840d187e08493 0x6dc0d187aa859f 0x12ac5c88500875b) (w 0x1e2437381a31aca 0x3352255c7870ebe 0x108424144df8516 0x17404588d704ae)) (q (w 0x120e11f812e8843 0x1f443ee8cf50fb1 0x174143808a89d3 0x42421d408b837e) (w 0x10ee1eb8839008a 0x144a276cd470d21 0x3fc29844ff8a3e 0x1416022877a8a03))) (q (q (w 0x12420a2c4d70289 0x1c8411d867701be 0xec33587890d9a 0x1b9c33b811f01c6) (w 0xf52248c66b0f12 0x141e003877b00be 0xc6225803107b5 0x2f4a104c20900c9)) (q (w 0x29b43bd83a7018e 0x15b426783bf07ae 0x174428140c7891e 0x140e33587870ebe) (w 0x12ba286c42f000d 0xf9c0a24513887e 0x26ec3bd43e781fe 0x2032292c56d0a3f))))) (q (q (q (q (w 0x229c452855f1446 0x157c13288e68a5f 0x14fe230867a84cb 0x24ca2a0c8231026) (w 0x150451188e50a7e 0x1e24390882d04ca 0x99617487870ebe 0x22943b2873f10b1)) (q (w 0x14ba29fc40305d2 0x17cc1b3882d04ca 0x14fc33587850ef2 0x9962bb86690d66) (w 0x1d9c1748169063d 0x1920b4c44704ca 0x18cc05a823f1862 0x223c07f82110f1a))) (q (q (w 0x19c429b83350cb6 0x195400284031266 0x243a0b4c44702d2 0x161c13582658eca) (w 0x118c32a88e70a36 0x5a6223816906ce 0x239a297c2e90cf5 0x1d9441d4537994e)) (q (w 0x239c29b8d0b13ca 0x8441af89228a7f 0x118c32a853e8a83 0x52c0b48367088e) (w 0x12fc2674169934a 0x1d521e9c3d301e2 0x11342e540bf817e 0x1bfc4f5864f099e)))) (q (q (q (w 0x32bc1e880ff0422 0x5a4003814b088e 0x288c0034169846a 0x208c2b18933085e) (w 0x12742308bbf0a22 0x239c2318a3d105a 0x1b9c25d892d117e 0x12943c3875f0f12)) (q (w 0x195433587850ef2 0x9a2226c16905d6 0x304444980e10bce 0x44c27b85510a5e) (w 0x235445485770cd2 0x1612070c0dd119e 0x20440708a490082 0x2f44009801b0956))) (q (q (w 0x2dc6b28461174e 0x230c45488d5119e 0x25ec3c486e70e42 0x12943c3875f0f02) (w 0xbac33587850ef2 0x24b429b8a3c8027 0x4c22680418caa 0xbac33587870ebe)) (q (w 0x1ec529401382d2 0xefc536872b0e62 0x27ac487883b099e 0x111c07f82110eca) (w 0x3862a8807b995e 0xba42b98541114d 0x20b4657844700f6 0x15dc47387e301c2)))))) (q (q (q (q (q (w 0x38600983fd07f2 0x3820b4c35f0675 0x112a070c3670caa 0x20ec0df8ac30eca) (w 0x10f461d87bf04e6 0x158c01b803d099a 0x11e45e880dd1046 0x12ec47380b71aca)) (q (w 0x13dc009840d07f2 0x1b9c2bb86690226 0x1de425287310f12 0x13ec2a887110f0a) (w 0x19ac3c3875f147a 0x195407082eb105a 0x102009c23506ce 0xbac33587870ebe))) (q (q (w 0x4e11a80e10026 0x4c01bc5d5088d 0x10635084168027 0x24b2070c0ff0251) (w 0xdc2a887e300f6 0x315c143843e80f7 0x1ac19d80f1006a 0x3e407080bf0876)) (q (w 0x1efc656800507ca 0x6640d481bb1046 0x34840ab40e18fc6 0xd64239805d04a2) (w 0x137c14583e51346 0x2fc6568005066a 0x1efc1f28bd90252 0x24cc2878199034e)))) (q (q (q (w 0x2ce20abc8a70a36 0x5a405a827d017e 0x95a0d3c00507e2 0xcd455c80630c26) (w 0x69c6574257800a 0x146c49981571046 0x55e45381990a1e 0x25ec2238a4b04c9)) (q (w 0x118c0ab857d0eb2 0x1ec0708037125a 0xcec28f40378fc6 0x4c32a803680f7) (w 0x5c409f823e806f 0x1ca431340e18912 0x5c608587c282af 0xfc201bc0370469))) (q (q (w 0x1efc44781a78516 0x1954134c823114e 0xdc0d181b9036e 0xc7c32d80130332) (w 0xba61058b58806f 0x2ea41458923071e 0x24cc3f188a70f7e 0x6b40cf81b30362)) (q (w 0x664402888f15d6 0xc3c15b419f800a 0xdc32a819e8363 0x4e18f865b0026) (w 0x288c00385710ae9 0xde002860f0c22 0x8220cfc0050429 0xcec078829915f6))))) (q (q (q (q (w 0x4b40e881bd017e 0xedc07f823f00fe 0x24c43f184e30c86 0xb9c1b6888f017f) (w 0x308c1d0817e8413 0x9d41fb86b50aba 0x6e423185190a22 0x1b843af86b082ff)) (q (w 0x5fa10ac71b0e3e 0x152c10a837f079e 0x35a0bfc0b70372 0xca461981730126) (w 0x17c0df8365042b 0xca4276431f800a 0xb5c32582a10416 0x10bc003831f05a6))) (q (q (w 0x6c218fc00507ee 0x244c30d87191392 0x288c3df831f0b72 0x5fc411818d0216) (w 0x143c24d84bb0a96 0x24b445f85190a22 0x5fe0dc80b70226 0x5fc1a1833b0a49)) (q (w 0x24c404d891b017e 0x82442e888f06da 0x142a05fc51b1266 0x1aea0bfc55b0c3e) (w 0x1c6431089c90362 0x1cdc1fb82270b72 0x6e42a5817f031b 0x187c53941b197ee)))) (q (q (q (w 0x28dc35d8c0f0413 0x8dc34882390bfe 0x192c150820b0652 0xd1c1a182d305ae) (w 0x161218fc005069e 0x1b9c38f87630cf6 0xc7c06e8d650dca 0x118c04d8bf70362)) (q (w 0x345a1bfc1b9016e 0xfdc69285b90472 0x6e42a5817f0362 0x22e440f810b063e) (w 0x217405b81b906fe 0x156c22c41b188c6 0x442a5818c86ff 0x1cdc113871b0e5a))) (q (q (w 0x1464288837f1912 0x138c043401188c6 0x21e04d87db0f72 0x1d7c15b80bd0039) (w 0xdd4366897b0e5a 0x1e943cf87a10f46 0x21c30c8a1f0452 0x21740cc81bb0af6)) (q (w 0x3fc0b8401d934a 0x217400e801082e3 0x19740434011934a 0x4418f81990376) (w 0x217428c85110a1e 0x460b889a508c6 0x1f3c3f883d313b9 0x334c4148c8f1766))))))) (q (q (q (q (q (w 0x1ec1b283630652 0x1acc00eca23037a 0x5c400887df103e 0x15dc1b6850f0362) (w 0xb3405f85190a22 0xe6a008c00507ba 0xc1c3ad83f70e5a 0x9040d4858506fe)) (q (w 0x442af835100ce 0x217428c851108c6 0x461ee82cd017e 0x1a4435d86130a19) (w 0x82c11b83290472 0xb4c16b864b0542 0x141a18347069e 0x6f411f8d2680f7))) (q (q (w 0x24a2043c4e3076e 0x2fc008818d9092 0x2b6a008c3dd059a 0x26c17383dd010e) (w 0xdfc68b41b1877a 0x25c418783070377 0x6c42af80670352 0x269442e85190a22)) (q (w 0x5c418f41b188c6 0x143c0d8836f06a2 0x269442e85190a22 0x720b8c46305ce) (w 0x25c200ec00501fe 0xc3c18383510376 0x207c2af80670352 0x5c43ef86b3003a)))) (q (q (q (w 0x15dc1b6850f08c6 0x2fc42e85190a22 0xb9c4d283dd059a 0x13ac4b8401d8022) (w 0x744187830702a2 0x157c1a880670352 0x21c48a881d00fe 0x1f7404d84e301fe)) (q (w 0xb9c4d2801d1252 0x14441ee80bf0022 0x24c2008c2cd0a32 0x4400ec8d504e2) (w 0x266422d83f680ff 0x31ec38e408792e2 0x156c2bc867b07ee 0x26c4658619010e))) (q (q (w 0x146428888d11152 0xb9c05b81b90a96 0x28e4273808682e3 0x67c48b40878a96) (w 0x18fc31e85ff0c32 0x19ec1fb871d0ef2 0x42c043855b0af2 0x9c445c86b3103e)) (q (w 0xdb4287854b02e2 0x217428c85110aee 0x6e405b807f0022 0x288c03d419f85ce) (w 0x217445488110216 0x1cdc2ff820880f7 0x1c8400082270d26 0xb9c0dc85850ec6))))) (q (w 0xec448540019172 0x15d44e48bb303f2 0x1ef411382390e32 0x116c23487370d76) (w 0x6c600288b910ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,105324998042869821025182176568847556093452767945176098832667549721),(2,163),(3,14631420108),(4,9335137992516717682876),(5,131948912115776),(6,100609676443681),(7,136896043286552),(8,2821370974413082384755719230375626312717443125),(9,7933054824775393484853),(11,16711688345),(14,8456699976),(15,86441664369572614550798343),(16,7674638256168252833927),(18,7969961814378463600793),(20,12953264180),(21,139103321989303),(23,972869339471618183),(24,569519521055222926080761659551),(25,1035941177416278183),(27,626469297182791746172403032209),(31,136905372737751),(32,1139543209829179545),(33,968374536943902772),(34,9731907719),(35,7969961830873352577159),(36,4624916812542876273318282031956113),(37,1117010915356762232),(38,13135216819543995301956),(39,12544240884268099248148),(40,1117003217701371920),(41,13490135177),(42,633901772974213054942915207252),(43,5030515472806618623608389731000351),(44,12101573059248096747537),(45,77380144857966262831497378),(48,477897147109524877472645136524),(50,96768164659336),(51,4685909879624235917343),(52,29233065950162388139804532558261400851117229875208),(54,557138910629564697202163515527),(59,1878056576125411401),(60,38385793119740276307656724),(61,23112448014942810726612745848967800135470549557278),(62,74961333821382844891734136),(63,2821370974413082384757533467673294444480176181),(65,62870046294216368882516103),(67,95043005503189821555879122235817306332295289561677844),(68,123709689569425),(69,7674624744820420255880),(72,76166901860644766840438814),(74,8338914728396796895379),(75,549703714644382320567417708686),(76,8412377381734373883920),(77,2040039),(78,118209782014004),(79,7748474770410060284051),(81,67297846542059583611342566561849425926),(83,122416283436329225825755142),(84,19948161548430509430849540),(86,5132068672287477158941551637012628),(90,12953460909),(92,65969186523068212185286502110910947351),(95,21924922162324368007091782314585545734575230468149),(96,84122639949876),(98,86321663205428),(99,446488851361889244125355925323360353656905),(100,117107988783156),(101,86321931657268),(103,117108257234996),(104,117108525670452),(105,702645114753925173),(107,954846693886672949),(108,42540427928838137373727211241558245496),(109,633900261816934025358023565432),(112,4462662485357867699627536468353172),(114,11073994836),(115,2515298597341651348065471051612188),(116,100615448412281),(117,69521167687169556727668870),(118,212945636025492529259076435972),(119,136903559995478),(120,12282290311),(122,534855084593225797074047615096),(125,9150296712871999447073),(128,9150287705672744706081),(129,96718751551107552250159121),(131,10604044318),(135,9335083949321189236886),(136,15503720512),(138,77378373745327714468077713),(139,8437722583899867582316842056097817),(144,626464763231352861892042875042),(145,15033376864),(146,824256600089026713),(153,3726656680789190934548),(154,623996739030503505968629194772),(155,212523987742980980700956184073507477238047535863595024),(156,9150598493086072537208),(157,126457260007496),(158,626472621212277855036726550648),(161,5030631829196304556706807041998880),(162,69521167687169557197676697),(163,16711860310),(164,1139516821147476115),(165,10201538584),(166,139103321989175),(167,1481743657811484745),(168,1080973871396167761),(169,77379554481080116186423441),(170,103364361871412),(171,1002830567501889566851019120708),(173,25692072022796618007052313),(174,51181038190616429812474762027075846164),(177,16644882552),(180,968380035038961799),(181,8523368657784919220370),(182,14362280022),(183,8523368657784918974599),(184,18270186727310706789782078791548434297939449782297),(190,139104932864215),(191,314470925711914877905315282969),(192,9445872500154771898583),(194,139104932790465),(197,37782510914157413711216669),(198,131949919142000),(199,131956831412336),(200,4503165401215386987793049950797944),(201,117108525670534),(207,1551065096318443729546176714086425012541097267492676681753),(210,1040450275608289426),(211,64986884071745473437999249),(216,468782469962059586296489589884594879795557619446969554999808385522773135953494036),(227,864791744037937204),(229,9445602263832338882705),(231,8892344059557907259444),(238,126454307217436),(243,102762421323924269040902169),(244,1135030266232430748),(246,1315106069726666756),(247,896314743211597958),(248,139100503253044),(249,16644751446),(250,2031798),(254,812163626551371781151100813337),(255,116556756353108),(256,15369347237),(257,869298644213579828),(258,14362337366),(259,1139534415212847257),(261,12282355879),(262,38385793119739175319576596),(263,1139543211977056444),(264,15503646887),(265,13422755912),(266,2821343751325085681964357781768769993740222517),(267,210469454010727376716709494813),(268,117656267980886),(269,15436791934),(270,1450151),(271,7674633752569565028492),(272,1013430327178879126),(273,10268778548),(274,16711385116),(275,8194885799887981708993058002346016),(277,309519165702374330993159348249),(278,1806001728584532012),(279,14228062292),(280,8302007697010741805108),(281,864795044049289269),(282,13422764104),(283,102266259734690),(285,792374714829082662683344633876),(286,711654513232584737),(287,10268852361),(290,869296994543583394),(291,1603343596529557581),(292,57733181580107307937882248),(293,77380587498732848208527522),(294,15975443353523779444756),(297,37782326334112942036033556),(299,626459624447893605001089753241),(300,972878135564640402),(302,58337718276889817516220557),(304,29319587378422851043532808),(305,1040451375120089287),(306,15503179876),(307,136352327786560),(308,532362579718343231259455766544),(309,1589839395522650204),(310,4868347824397788202099940894433415),(311,1139534415213011140),(312,2040009),(317,1121517267924459716),(318,12953460911),(319,11879702673),(320,16174686383),(321,38386973855492673059938324),(322,8892344059559652221088),(323,11879686289),(324,16174686381),(325,12953460881),(326,626459623230327427493937692812),(327,5192910935131920742052522055630902),(328,16174817457),(329,1892553),(330,16174686353),(331,1603340847750488137),(332,8855301951524279926928),(333,12282388532),(334,12550823988),(335,12013690932),(338,9187451444437791719571),(339,15385039467770274029593),(340,702645114753835061),(342,227806659411186194648897077268),(343,116560447201364),(344,126035128889805807785943093),(345,9445818456958974992544),(346,959350843269693468),(348,959372834509135924),(350,117108257235078),(351,9187478466036428816584),(352,1135023664799686749),(353,103914923008052),(354,103366039732276),(355,1139516820543406132),(356,97867541938228),(357,103365100077108),(359,9297870665461944557601),(367,8302034751047588880529),(369,864774699459485720),(370,9445602261083559796881),(372,9334921799941246738594),(375,1031445275377049801),(376,69521204589672051367919750),(377,1040450275608510647),(380,16644489343),(382,1121518367436087446),(383,1896074823529570377),(384,124258908332187),(385,38386002172895746663391643459847782535),(388,123709689569481),(389,14905446626656480772125),(390,1711436585125765173),(394,77379554359460933263442077),(396,125358352957637),(397,990910679573217349),(400,1139547609352544449),(401,4645228938148338070026940874424422),(402,851275997957562420),(403,1139514621251829812),(404,1139514621251829917),(405,106115557072948),(406,106115556941876),(407,139101174472756),(411,15975443348575775596569),(412,864774699459551289),(413,118210252169351),(415,7084410015748688412725),(416,34155733495837676966182929),(418,11363865454473401270325),(420,69521425950597087592112275),(422,68010194902618253036880031),(426,59848580295409935699738759),(429,69521536649081426923864264),(430,9335174015816043831430),(432,126458199531606),(435,16107118704),(437,314474552304843221312897015837),(440,84626873647068122326442006),(441,594283158466672309414565298359),(443,1040449724912951449),(444,38387564029689350561570836),(446,69823399142073764716929186),(449,3434459057080518056733614853211940116658012166),(453,614066017663774060303509528596),(458,534854479835168085129460645941),(459,15436775508),(462,9335137992517186986129),(463,314474552046588804280963293213),(465,127008022913158),(466,9335025395925070692472),(468,107607384908446781919535136),(470,711647912471568409),(473,4624924244112600568734388862509109),(474,1031444175731146949),(475,1121514518138265747),(476,125358017413317),(477,1121528813467656345),(480,96718751551107551914565649),(482,9335174015816043831444),(484,30528956027997586176090129),(485,972895731307323527),(489,67103389843927640761876615),(490,6493974577307047788679),(492,9798991992),(493,1035941177416278150),(496,812155769087243820006614687752),(497,972865490711134353),(498,10268844169),(499,7933059328379652071577),(500,1535760462040702996),(501,139102516387892),(502,1040437629076889750),(503,115153910974974218081640473),(504,64986884071754269598146717),(505,12839492374438441771036),(507,2292174755704676234238833057022001),(509,4685909879623765975069),(511,96718751334929821528743961),(512,7859245309593845407878),(514,16711843924),(515,12885737536),(516,557140118928181498678174949518),(517,58337607596433072847077536),(520,9445872497405053116589),(521,9445818439364641046580),(525,1013428127954034847),(526,29319919442341872734969864),(527,62569216823390260020969607),(528,326708294684930341953505692676495208751240),(529,762647535879179336689557897269),(530,1153060608667254963),(531,8301967182756440096913),(533,131957302001805),(534,116556286443604),(536,15348200035463169908804),(537,139103322218702),(538,8855337958878606925848),(539,77380144799410672119767247),(540,9335083928977405091985),(541,1040449722094067847),(543,569512871704852527901645709457),(544,8191322758109539328135),(545,21103786600415720133422095515993243679),(547,1884281),(548,1585320401457225760),(549,126457260597391),(552,623994323171112632275012427829),(553,68010194893611054184792209),(555,12986944720490987782175),(559,8523368657785120546951),(565,69219305198682468769243342),(566,972895731307823254),(568,153825243599987664419887988331581316194313),(570,3568273057008357710966122218747228185696452612),(573,72845344589573134576918664),(575,68010268698601747129802897),(576,132505513427030),(577,972865490711134354),(578,16643981367),(579,14227923028),(581,1080987069898621072),(582,8412688192242478899252),(584,1349348909754702687727330585247155369162252308),(585,7342628389138921070644),(588,131954348261448),(591,104465886666804),(592,9298280541413258756288),(596,12987079847173117173777),(599,8191322758108935544991),(603,75868839964450594655633556),(604,14647043593583743614985),(606,4612122919271846379549),(623,869299194304897169),(626,4612231007312170688537),(628,594280135008082811167705833496),(631,1873594759349370960),(632,633883637795498102418650144918),(634,954848893110493205),(639,479138343962291096286975437379767795712031),(640,968378385771470900),(641,1382810916588726914871328328591325945833717788),(642,9799082121),(643,539804123302110530566368673937),(644,1004404982089474194),(649,2564887904300109642599874577517408548455424145),(651,119688268305299409180672066),(658,118210252169350),(661,2515281262251981731506388558430236),(662,693272114366997164340728242193),(664,104465886789684),(665,9445872508401713111253),(666,121510330744989),(667,954848891366023261),(668,10367579136660699881489),(669,1029991805052620599113290031121),(674,139103053717710),(675,38385793097221177249865748),(677,19647332230746031970844692),(678,1008927826794635420),(679,9187478466036428456085),(684,118207768879250),(691,118209782145158),(694,14429905047),(698,549710363957796167558068674705),(704,999917328065290387),(709,106390084321065883868069917),(710,68010268680581851062206621),(716,250089580302831025926841802772),(721,792320012116377257676275900445),(723,1753174),(729,4523522092057984503206996150993036),(730,14315015698960621871108),(732,2292184661340426184624100681842720),(733,12987079838375883300889),(734,911193692718942752470580691024),(738,68010194893611054185111712),(740,8302025743298712903840),(746,1974503),(747,29319587432472646057697300),(748,562996687027806233),(750,7969961801733609947271),(751,1974501),(752,136351656697976),(757,1974473),(762,123160269267102),(763,14647012049144898576388),(764,1823994134176776196),(765,15436906723),(769,7969961801733610037300),(770,37783101241484723672686624),(771,999917329071923353),(774,1139543211641413805),(778,1080994217999302828),(787,812187196989031197201966637124),(788,77380144848943670346776751),(789,139103657795686),(790,131957436039342),(791,131407076245678),(793,118209782268051),(796,7464233777429254097189286195888156),(800,10268778631),(801,2040037),(809,37783101282021519171002385),(819,4783682726141453019239735569762428659135881236),(829,3568292113984791155454160513537519604778573856),(830,9445746394416463192209),(832,1040450275608535223),(834,9445872506201683009693),(835,7969961819875954598036),(837,15385039451826012979205),(838,5030594720010932315737876614094897),(842,794795892785387954768441638944),(843,76171514195257415664574656),(844,1157564208629350464),(845,12987079838376688607257),(850,594282856124500891624589729946),(858,1783483730447679532),(860,1769972931565568044),(861,262470492037476332793191841836),(862,136349643431960),(863,5192923331759506187545930004406297),(865,96718751334932021088870425),(866,977398225181523992),(867,1878034033720860692),(868,4612194980716792684617),(869,3514653),(870,3547445),(871,11363577191111296720925),(872,2040049),(875,3318029),(876,3481873),(877,136905372664001),(880,3449113),(882,3514649),(883,3547417),(885,8523395679382683246727),(887,3547421),(889,3547423),(890,3252517),(892,14352044320389790793794),(893,9187478468785342161058),(896,972865490711109768),(898,539028372989374369486206884551102074175520),(899,972864940955279495),(900,4612100382582011887636),(901,136902620471368),(902,66498779337617298539855896),(903,105565331120192),(905,131957436178623),(906,972865490711134343),(912,3547457),(913,3252551),(915,2515281263158786803703400460992540),(916,3318087),(918,3449161),(919,3481929),(920,3514697),(922,3318109),(923,14942340130748496445506),(924,14610298737421724516418),(925,15975560442164677910548),(926,8523395679932774629526),(928,229254349103124),(931,3514709),(933,16107044967),(937,96718234826097957221376017),(943,3514721),(944,1265558229099126809),(946,1892581),(948,3481957),(951,1139542110049198132),(952,279796514173050885457527865361),(954,16108011632),(955,10469826588),(956,3481969),(957,1196166),(959,11611185204),(966,8523265057398753345686),(967,1491011),(968,1040449723704950919),(970,15436316700),(973,15436283928),(974,12885745728),(979,66498779238544706425299091),(982,16711139383),(984,900799097895395409),(995,2039863),(996,15033229408),(999,1117012568181407864),(1002,15436873824),(1012,136899399245848),(1016,9150292209824074612856),(1018,25692182676224067458203656),(1022,711654511488016417),(1028,136902083600448),(1042,7969961814378463568008),(1043,972895731106570390),(1045,16711942240),(1046,36574175444404036694376480),(1047,9335137989766461898914),(1048,7969961814378463568007),(1049,126459139055716),(1050,126456052047974),(1051,16711598207),(1052,15503515783),(1053,1026930674659663941),(1054,53174799359225511359639995601284964372),(1056,1134976381840236629),(1057,100615381483572),(1058,1387144422915022873),(1060,136905304825968),(1061,136903425777748),(1064,136904499519588),(1068,9445872508401713119451),(1069,972895731106242695),(1070,107),(1071,8191327264456335212694),(1072,240188175866946180767973294100),(1075,9335137992517187469517),(1076,864791187838902297),(1077,11363577186163292930073),(1078,66497856833787026402918545),(1079,16711745608),(1080,8855121764102300934165),(1082,2150116177182228783602249391816713),(1084,140754200223945),(1088,16912449639),(1096,1878069771674361916),(1099,1013398437113085968),(1103,13023910276128049774660),(1109,792374714829082662683344609305),(1110,136354811420792),(1111,14362329191),(1112,37782068079683264107937804),(1114,106389641527147772022104089),(1120,16913473660),(1143,2064508),(1155,100616321007668),(1171,15384967396431199903769),(1179,74961333785319406343454750),(1180,968361341596360756),(1181,569517706817844183808649404566),(1182,3416421),(1183,4169459615997775970372),(1185,12214845543),(1187,3416445),(1189,10367453011131249369113),(1190,4612172460519766851616),(1191,1139516820878950452),(1192,3383679),(1193,9445872513898734166068),(1194,16912449656),(1196,968384431541919879),(1197,968358592548855860),(1198,981885336094474395),(1199,1157564209166024768),(1200,869299742987010207),(1203,8523409190178344132761),(1204,1445686270268571668),(1205,1157562001888608320),(1207,34155881083312061513474077),(1208,38387453493361538668937248),(1209,990910129816936500),(1210,76473819180403598176731188),(1211,1157494381789249600),(1212,100616455241780),(1213,3416405),(1215,72846082535909921343668276),(1216,15347983837391013412896),(1219,9445872497404247441460),(1220,139098758209588),(1222,702645114888167477),(1223,117110606028852),(1224,3449173),(1225,864791743836618804),(1228,314470018906806646048475709472),(1232,67101249760377172994998414),(1233,869299743725289634),(1234,67),(1235,12544240880419003080729),(1240,968384434159239314),(1248,140754200223957),(1249,9335025395928627650708),(1252,3416373),(1255,2793781),(1256,3136252768095167610900),(1257,977365239832690760),(1259,999917878962176135),(1261,959367336615452819),(1266,29319845709414273399390228),(1267,9335178524913900683425),(1269,116010759012502),(1272,68010194889103605864071327),(1273,1121518367436087431),(1279,37782326334113491791937556),(1280,1711436584387518493),(1281,1445688469493293076),(1283,37782326356634788933599264),(1284,19647258430257288647540756),(1291,4612172460519766851664),(1293,4612122918174146920480),(1295,14093884491596093440062),(1296,250093207781356229803358027796),(1297,1139531116677685405),(1305,8892344059559316570269),(1306,4612172460519766794272),(1307,14905541226988472623148),(1308,19647332235249631598215188),(1309,1531274456545533977),(1310,12987016787981905764384),(1311,37782916652445147639250976),(1313,131953610186864),(1315,9445602257235269116061),(1319,37783101282031965672382484),(1320,37782326446708430479990809),(1322,4612122914324849532953),(1324,1139528917520589001),(1326,4612100396326712680473),(1328,309519165702428384634584989728),(1331,29319845686892426971840520),(1333,3579082728199984250900),(1334,12101573072442572193860),(1335,34155733486841473699938324),(1336,125356540420196),(1340,279804977834523939713378205728),(1343,10330793705214771929108),(1344,1531279404348022804),(1346,2695449),(1347,16783227649693345052061800111030845460),(1348,1711436583582310429),(1350,240188175866946180767973277704),(1351,1265562078530797588),(1353,154487558414356),(1355,9335025395928627650713),(1357,2629913),(1358,160950945523554989120541605908),(1362,15385147562959034818633),(1365,1139528917520195737),(1366,314474552304843223513531080736),(1367,37783101264017566357487648),(1368,76473450434700800018342033),(1371,45639163551971814829924372),(1372,58337607564905675761115289),(1374,1927573629621936148),(1375,1153060607593439420),(1384,1711436585461260333),(1388,309519165702374326594508857369),(1389,126454038781976),(1390,14020088505352482988085),(1391,8302007728900203028615),(1392,96718677547953526690521113),(1393,37783101282028116576018457),(1394,1711436585461653564),(1400,954848893111296149),(1402,139104932995288),(1403,140754200305877),(1405,105565935476894),(1406,136904298913985),(1407,1013430327178879174),(1408,972895730300788883),(1409,972895730301067411),(1410,1117010917370028152),(1411,869298643609600157),(1415,109413689344135),(1417,34156213124709237045723168),(1418,869295345343234198),(1419,77378373722804218773110941),(1428,14905446628856040955950),(1432,3579051200253008257049),(1441,386605299501656585157741767432309592686596),(1442,227806659411186194648897060872),(1443,9187469458837173674137),(1448,67128589932964404224782481017440477216),(1449,62870636594538024132477063),(1450,864796144500588702),(1451,1753209),(1452,1139516821281816738),(1453,62871706577752443885592712),(1454,77681785940487368946647176),(1456,8191178623676855869590),(1458,96717644530288698296041501),(1462,954848893111279751),(1463,8043748802220925706402),(1466,74962182484208473156288614),(1467,1531292598487392285),(1471,9298194926832661831741),(1472,9298185943824139460677),(1475,76473265944715673285705885),(1476,46527199029472871310506186181634629652),(1479,1130522268155822230),(1486,968380035039117471),(1487,8486204919017993150497),(1493,84627943571735746252578835),(1494,2031683),(1497,9150589481488032718968),(1498,136354877923448),(1499,9150553444994096554104),(1504,990910129817329812),(1505,1117010915759415416),(1506,299484210213206001819989677217936419528712),(1513,990910129817288852),(1514,12101501001654058819601),(1520,7932955736241568268447),(1521,140754200207513),(1524,9445602263833748308143),(1525,29319919473868721810046984),(1526,74961592143371466979074168),(1529,9150553435095270621214),(1530,74961370777932934717628536),(1532,8781690634858913194150),(1534,1117012568180719693),(1535,8412688192243150422164),(1536,1139532216055480348),(1545,436900846605934617),(1546,1121517267924459668),(1547,13577366650332836921392),(1549,10330793692020162609172),(1551,9445602263833278390417),(1553,240188780329855988082560630792),(1558,1711436584052072501),(1566,130307430351045),(1571,7969961822626344386713),(1573,4612172460519766360093),(1575,139104932864216),(1579,860288145685758111),(1582,8302034750497363517593),(1585,9335178533710866424028),(1589,139104932864153),(1602,1139534415213011092),(1606,37783101282031964531466293),(1609,1126026365982359730),(1612,309519165702428384634585186336),(1623,1491065),(1625,16644751480),(1627,9150287705672744869909),(1629,2039895),(1632,702645113209921557),(1638,9150598490336890331256),(1640,871584748436961944105837625376),(1641,77380587539282836839481501),(1645,126456052047926),(1646,15436529791),(1648,12581062299976127127581),(1649,126456723136576),(1650,15436611648),(1651,126458870620256),(1652,1657421977235603536),(1654,41208988833455082176971848249331884052),(1655,8194885795656482901275589967519776),(1658,4612194980717128228937),(1660,945861151900920934069114224702),(1669,702630816807034901),(1670,77380587498735597725696160),(1674,9150287688079015387221),(1676,87),(1681,549700692145365843807275499662),(1687,1153060608063275196),(1689,1139529467276009619),(1694,512564606734553706001419346056),(1697,1116998264529788953),(1701,299615645240548861401681559577),(1702,1315106069726666765),(1703,9150485859658302169097),(1704,105015575683230),(1707,9445872513898264404125),(1708,819738703521325109),(1709,648587620473053193),(1711,314474552895139031673011953689),(1715,126458065313876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722853 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c33d83f70d29 0x1acc40f81b10002 0xd3c03d82711172 0xdb4287819f068e) (w 0x217428c85110aee 0x6e405b807f0022 0x9c445c400185ce 0x157c1a8808702e2)) (q (w 0x2dc0dc82e70002 0x4442e85190a22 0x1f43ef400180fe 0x1c2c468407b84e2) (w 0x4403f800100f6 0x233c13889288003 0x4ba000c0110002 0xedc241401181f2))) (q (q (w 0x1ee0de80f909c6 0xf7405f87ad1261 0xfdc30c85b880fb 0x1fe3c7885d110e) (w 0xfdc35d86210b71 0x222c04d807e810f 0x5fc2a5808706f2 0x6e41b688690f1e)) (q (w 0x222c04d888680ff 0x2dc03f834b0cba 0x460de801080ff 0x202c2af81a912e1) (w 0xedc30c823f0022 0x26c3e5888709c6 0x118c1ee86611116 0x21e288851900fe)))) (q (q (q (w 0x222c3e5807b1015 0x1fc043834b06a2 0x1464288807d10ba 0x245203dc3dd0002) (w 0x2224494809b0cca 0x7403dc00100f6 0x1984138887c803b 0x1ec000801d0bc2)) (q (w 0x1c84366823a8003 0x19742ea8916803b 0x1b4403ec93100f7 0x192c34840018002) (w 0x21e046877a80ff 0x2f120b8c2e71471 0x23443de8d4f08ca 0x5ec06f85f8833f))) (q (q (w 0x7e1738cef003e 0x19c39681571651 0x50c40f875b0c42 0x12ec2a88bb30892) (w 0x10344948463123e 0x1ca439686268287 0x19c2dd8b510eb6 0x118c17381b90abe)) (q (w 0x5ee13184ae82af 0x50c0ab881f1446 0x5fc295840d082a 0x22e448f81590976) (w 0x170446881b9091e 0x2aac3ef8929176a 0x67a0a1c67911c6 0x14ac3bd855b0876))))) (q (q (q (q (w 0x56433c850f081a 0x2aac3ef88b9123e 0x2ecc0bd415791c6 0x207c51189db02ae) (w 0x1214445814306a2 0xb9c0dc848f176a 0x44718aab0fbe 0x15ca0a1c93100fa)) (q (w 0x1140638035089e 0x64c08683d70876 0x189c10883a717a6 0x89c33087291116) (w 0x1d6c48b87210e5a 0x16140cf865d0ec6 0x50c1fa84f90aa6 0x143c25d88d108c6))) (q (q (w 0xb9c0dc891f0aee 0x44718aab0fbe 0x50e498807d1252 0x50c0abc13d0bc1) (w 0x50e00088e31262 0x4117417b8da2 0x5fe424892c8003 0x1d6c1df872d14d9)) (q (w 0x118c08485850996 0x15442bb88d50bea 0x190c1dc41b1874e 0x1bec13d81b10377) (w 0x6c600284d5091e 0x6c20dec1b90fc5 0x16120d8c1bd04e2 0x4ec0dec463113e)))) (q (q (q (w 0x17d408484cb077e 0x1354247809b0aee 0x11b20e8c3a70aa2 0x16141df87630e76) (w 0x6ea0dec463037a 0x2aac3f481b903a2 0x5fc0d882710377 0x1bec13d84d5074a)) (q (w 0x50c0bd80011556 0x1c7a000c0050a1e 0x50e0d985a30cce 0xa8c51c834305a5) (w 0x116022835482f7 0x1dec400831102f5 0x1304261819f008a 0xfec40f81b30aa2))) (q (q (w 0x2bc17381431116 0x24c446884bb0d8a 0x200448f88b90622 0x8dc10582d8808b) (w 0x65c11c895d0602 0x17ec0b88343146e 0x42c05781b30622 0x20041fd881f1116)) (q (w 0x22e421787370806 0x348a0bdc005123e 0x1414a828903d6 0xf6c2ef817a82ff) (w 0x207c44584af0896 0xc20bdc80107f6 0x5c4042834303d6 0xdb418c83b90852)))))) (q (q (q (q (q (w 0x207c0d983110aee 0x112c40080af07f6 0x11040138bd30bbe 0x112c0bf817b0552) (w 0x222c257810b0aee 0x234405782e70286 0x247c45c831106da 0x24c41fd881f091e)) (q (w 0xa8c5f040319002 0xb9c51c83430ef6 0x2f8415183d8810b 0x8443758a390686) (w 0x50c44580450062 0x1b1426b80af05ce 0xc4445c891f0976 0xfec40f848f0366))) (q (q (w 0xc646888011262 0x222c1f381871049 0x1e4445404580f2 0x30c11f804517da) (w 0x207c24781b30622 0x212022c0a107f6 0x50c44582f10422 0x1143ef82a905ce)) (q (w 0xc42598bc30142 0xc4445c891f11a2 0xfec40f848f0366 0x2fd2018c8011262) (w 0x134c52c8bb30242 0x24c41fd881f0062 0x2d0a018c0051002 0x46c05186d7011e)))) (q (q (q (w 0x1b9c377801d044e 0x1d8c01c803b0e42 0x1dc40d985851846 0x118c1738311015e) (w 0x74501867a803b 0x134c05782e711a2 0x22e448f84bb0d8a 0x11647181b30622)) (q (w 0x30c1ec816f1769 0x2fb44454085891e 0x234400e81430aa2 0xb9c18888b9123e) (w 0x4865b78bf4803b 0x744568a590a66 0x12cc05080850fbe 0xfec359881f008a))) (q (q (w 0xdb401889291262 0x238c24788010aee 0x5bc1ec401d800a 0x72018c48f0186) (w 0x200428e85210a2a 0x77200ec0010a1e 0x7fc29b809b0a3a 0x11600e80010a6e)) (q (w 0x21600385fb0129 0xbc44138a5905de 0x123c4c682a901a6 0x9e416d8a08812b) (w 0x50e49687bf111e 0xc440a1854719b5 0x6640c38145044a 0x3f42fa812f0e0e))))) (q (q (q (q (w 0x9c411f877b0772 0x2bd404a86430186 0x9ec26a8c150142 0x7404d80450df6) (w 0x142bb850f0002 0x1f7c066870c8003 0xf6200ec48f0976 0x19c498404593b6)) (q (w 0x10ec1ec40678626 0x3f62a883410f7a 0x123c07e86eb0ef5 0x19844458bb513b6) (w 0xb9c033881f1262 0x24a44718313003a 0x146c291880100fa 0x76000850f125e))) (q (q (w 0x19e1b685770d2d 0x74033851b11cd 0x146c216865d0002 0x3f6000801d00ce) (w 0x234c332865d017d 0x239404d89190582 0x400e806701fa 0x74368801d04e2)) (q (w 0x12e41e187388003 0x1cac5d5811f07be 0xa84169401d8dbe 0x19e0028c57046e) (w 0x23ea05fc2b50fc5 0x5f43e440fd8c56 0x3f6000809b01fa 0x19743ed820d1035)))) (q (q (q (w 0x9343b641438626 0x50c05f804d05ce 0x15a42b2856b076a 0x30541d380a11056) (w 0x56404d86fb04f6 0x1b4411780051182 0x2fc5a3822e817f 0x2fe000850f01fa)) (q (w 0x50e17385390a59 0x1dea0b7c33d0871 0x6fc0b983d5027e 0x5c602e8287067a) (w 0x12542b785130ae9 0x20aa0bdc005037e 0x2dc106417f8002 0x202a0cbc7db1036))) (q (q (w 0x65a0d8c34b06a2 0x171401941978cba 0x217c11084cd0612 0x15ac2cd809b0216) (w 0x26c0e18cdd09b6 0x56e1a8815a8067 0xc4c04d8033032d 0x190c56c890e8067)) (q (w 0xcc49687e305ce 0x1c043bd4033807e 0x4ba0cbc05312b2 0x65c1db823f0ab2) (w 0x5fc26d803303aa 0x143c05f80fd1182 0xbbc1d780848067 0x263406982f1104e))))))) (q (q (q (q (q (q (w 0x9ec26a8c150552 0x8bc042c09b091e 0x3f60be88c0817f 0x149c3ca417f9056) (w 0x143c05f817f82fe 0x2fe019809b0002 0x1dec2c8823f0bb9 0x1bec60a8be30186)) (q (w 0x8bc061c00509c6 0xcc05f817f1056 0xce000850f0136 0x2434f81670565) (w 0x5ac2f04009990a 0x238c268848f1a66 0x2ed4000803311fe 0x12ca05fc0331262))) (q (q (w 0x3ec1a88a390142 0xb9c287841b103e 0x123c26883130fbe 0x401988ff11c6) (w 0xcc05f892f0bc2 0x59e0c984b2817f 0x2fe01980bf1261 0x242c46882a70a75)) (q (w 0x19f43de85df0bd6 0xb9c0c084370f9e 0x3ec53f417f8d3e 0xa542b5813908f6) (w 0x14b43de839d03b2 0x65e3ef80b705ce 0x177c48583ab0ec2 0x1f7c0bf84d911a2)))) (q (q (q (w 0x1a4085888a82ff 0x1b9436c871f0782 0x9e429680698dc6 0x23443de8d4f036a) (w 0x166c22a8309199a 0xb9c2b581c31446 0x9cc3738b8883a3 0x154450f89990f4a)) (q (w 0x33343e7859b00be 0x1ef40ec845306b6 0xb9c2e086190286 0x7a0f5c8d1016e) (w 0x1d240fd87210de6 0x242c1d58a8113a2 0x1cd429484fd0eca 0x4e451c840d16a2))) (q (q (w 0x247c00088ff0aa2 0x19e405b82e71172 0xcc46883511252 0xefc06e8a86803f) (w 0x1c22a8aff0442 0x7e60ec82df0b36 0xb9c2968a8500b1 0x76422981f883f7)) (q (w 0x242c1d581fb0f7a 0x7ac48b801f0eca 0x2dc173815911a2 0x74440f835101f6) (w 0x1f7c05f817f1252 0xcc287800111fe 0x1ef40ec8b5a83d7 0xc24139827900a2))))) (q (q (q (q (w 0x15442b281391332 0x103c20c863a80a3 0x13ec2b087790e4e 0x9e41ff89990e3a) (w 0x143c028847f0f7a 0x56445c891f11fe 0xa4c48b405186a2 0x3ec0f580510c32)) (q (w 0x1f7c17381d1103e 0x2fc0bf89290cf2 0xcc287800111fe 0x2f0c204877a80a3) (w 0x764038826d03a3 0x17c10f821483d7 0x288c66681eb000e 0xf620f5c00503b2))) (q (q (w 0x18e2036c1d900da 0xffc4cc871d0ef2 0x141403641f986a2 0x7ee0198bb480db) (w 0x8da0e8c56b03a1 0x4fc0a085050116 0xca4003805f02e6 0x33340e8806f00e2)) (q (w 0x1451181c30876 0x14b4233806880df 0x1ef46a781b504f2 0xb9c2b581c300de) (w 0x2e1a034c8d11252 0x1d9413f82870c2a 0x1f3c1e8858100da 0x35c146406f800a)))) (q (q (q (w 0x844037863300be 0x17dc08d405f83b2 0x1ccc395868b0dce 0x1d3c39283f30c4e) (w 0x9d411686b90d6a 0x1be07382e704ee 0x37c4e48383124d 0x2a7438c862101c6)) (q (w 0xeac03783ff03f2 0x12ec27c87651216 0x234433c88b9123e 0xd442a581590b82) (w 0x207c49480b705ce 0x13640fd806901f6 0x23fc3ef817f00a2 0xcc05f850f0002))) (q (q (w 0x14b454d83fe80df 0x1bc02f87bd04f2 0x3ec330801f1116 0x23440fd8069103e) (w 0x5fc494805109b2 0x56400088ff0a1e 0x1f7c05f849b05ce 0x11f44f8401f8066)) (q (w 0x1ef44a5852c80a3 0x17e468831305ce 0x17c0fd843b0745 0x447f81c300a2) (w 0x2fc00f892f0a1e 0xcc2f080330fbe 0xc4c3ef80b70716 0xcc00f892f017e)))))) (q (q (q (q (q (w 0xa1c3b2817a80a3 0x1ef44458ccd0aea 0x8ac3b8890b0cc2 0x70c06d859f11a2) (w 0x447f850f0ad6 0x1f7c05f80b705ce 0x1abc494892f0626 0xdb4019801f00a2)) (q (w 0x3ec0ad4051800a 0x24bc1898051103e 0xcc3ef80bf003e 0x46c238811e803f) (w 0x1c6436f837b0702 0xcc00f893080a3 0x17e30385e0803f 0x3642ce84770271))) (q (q (w 0x942f0406f8d3e 0x447f84dd03aa 0xcc4988033003e 0x9657d833e803f) (w 0x24c4038c20d103d 0x1f7c05783110ad6 0x106c44540bf9002 0x23fc293866111c6)) (q (w 0xcc00f88010002 0x60421b800681b3 0x4d206dc69f10ce 0x36c497893101b2) (w 0x2fc40087df015e 0xcc00088ff003e 0x1c6436140d98a1e 0x24c41738311124e)))) (q (q (q (w 0x14b43de8ab1103e 0x149c49789270dbe 0x134426c88e311a2 0x1f7c173831101b2) (w 0x23fc00f80bf1002 0x36628780330002 0x222a073c98d0965 0x2bc080841b0a8e)) (q (w 0x234209ac8010fbe 0x166c1a68ccd19da 0x14b45db88d0827f 0x1ef43a9871b0dc2) (w 0x1334110813f039a 0x238c03c888b0216 0xb9c0808311026a 0x2fc40087df015e))) (q (q (w 0x1f7c057831100e2 0x447f801f1002 0xcc06c89290a1e 0x4fe1a483d8826b) (w 0xd0c0ca842700d6 0x42c47f81cd1472 0x242c3b280791116 0x200418888ff09b2)) (q (w 0x2bc173859880d7 0x56c035807082b7 0x238c46887710f7a 0xc4409a84d109b2) (w 0x1f7c05782e70202 0x23fc00f80bf1002 0xcc06c89290002 0x16a035c0331262))))) (q (q (q (q (w 0x318c01886730c5e 0x15a434f88e3190a 0x4e4305806f0b1e 0x16e00284dd01b6) (w 0x222c3228273042d 0x10942ea82d30c5e 0x3fc2f040718c16 0x9402d807101b3)) (q (w 0x207c10783510466 0x15ac09c81990b1e 0x36c037869f0ad2 0x16e26e880106da) (w 0x192038c1df07c5 0x18cc0fb823f0532 0x272410882bb05ae 0x40c32e8719122e))) (q (q (w 0x1e444580710f7a 0x1374188836d01b2 0x15ac40f819d1252 0x2ec64288e28207) (w 0x8445da40bb8142 0x1e4445885f026b 0x33320adc4dd0622 0x6bc2cd87bd0442)) (q (w 0x40c06c815b0332 0x2004287805b0176 0x23fc03584dd003e 0x1ea02dc0010066) (w 0x1a344c0407b8066 0xc8c018890b1122 0x6741a8865d122e 0x15a42b2856b103e)))) (q (q (q (w 0x24a424784dd0622 0x149c471807b00be 0x7c400805b125e 0x401988ff00d6) (w 0x462000c0331262 0x7e36f872b07c2 0x426a81851011 0x161415387588063)) (q (w 0xba4347403388c6 0xd7c085864b05ae 0x16e002869d173a 0x1eec2ff814f17a9) (w 0xeac19a82e50d26 0x1400587ff1212 0x1ae01e8bea80bf 0x1ee42af88cb0756))) (q (q (w 0x66432e89051036 0xcd41728d0d0f62 0x774002869d0136 0x26c287805b00be) (w 0x337428e869d10f2 0x202404d864303fe 0x16e00086d10062 0x10d43e883ab127d)) (q (w 0x190c3ec8879022a 0x1a3c34986730bfe 0x186428e87c1066a 0x16c3ed87d30fba) (w 0x202434e809b0a1e 0x1400086d10062 0x338a018c09b19ce 0x1aa02dc09b0002)))))))) (q (q (q (q (q (q (q (w 0x2e00587bb036e 0x1ee416e81b70379 0x2c32e88871196 0x2b6c0a884d50136) (w 0x7040418ce70136 0xee42fa842902d2 0xf2c13886430632 0x15441d380a10326)) (q (w 0x9ec26a8c15010a 0x26c000850f0df6 0x2e00286d100b6 0xd7c08581c109e1) (w 0x146c46e405b800a 0x26c32e805f9232 0x5cc049817480d7 0x804210805d0a0a))) (q (q (w 0x75c14584df1346 0x1ac673407b800a 0x2e04d80310016 0x1efc2ff814f00b1) (w 0x243c19a82e50d26 0x239c29b88d51076 0x190c43c89c10a1e 0x356c3fa4031800a)) (q (w 0x235441d819903ae 0x14dc00283351a1a 0x239c05b888f05ba 0x270443c86430062) (w 0x143c36888a7125a 0x1f8c000867912ee 0x1ae42088e68063 0x180449e846309dd)))) (q (q (q (w 0x23541e5885b00ca 0x394499890f009a 0x1b6c3218193125a 0x30540428271074e) (w 0x126c247827b09aa 0x229c287806b009b 0x240c00580010062 0xdf404a400b8016)) (q (w 0x123c2698bc10962 0x9f45f44031800a 0x20e2af819e80d7 0x3434172881f0332) (w 0x192c19a813d173a 0x143c2f080051aae 0x64a042c0011146 0x197425b89170f22))) (q (q (w 0x222c09e806b19a6 0x355c325808505ba 0x228c19a850f0d0a 0x1492042c0050002) (w 0x207a049c35f02d2 0x1ef40db80930106 0x22b419a88ff00f6 0x11045fe852a8107)) (q (w 0x247c2a885530ab6 0x256247849b1172 0x2ee4b08d3d0a0d 0x228c28780830bc1) (w 0x23fc00080850d32 0x1d941a18cf88107 0x2faa06cc9290676 0x3640c98bd3074e))))) (q (q (q (q (w 0x157c2dd875712a2 0x1ef46a7881f036e 0xb74445807b0126 0x22b446884630106) (w 0x24a445183350a1e 0x447f80850d32 0x64c32580ac80f7 0x70419a8169173a)) (q (w 0x14140b880ba8107 0xcd43d38a230516 0x67a056c0050382 0x2b43de8095036e) (w 0x19e447f850f0212 0x1e9c3bd8a2302b2 0x25628783350382 0x2542698a590241))) (q (q (w 0x142204ac0051446 0x84406381730c66 0x268c1ac891700ba 0x198444584df0cba) (w 0x67c3ad81d70e5a 0xcd446884630b76 0x207c0d1855f1252 0x143c04a8157000a)) (q (w 0x23fc04286991146 0x16cc063405d8002 0xe1c03f891704aa 0xb5432e89a306b2) (w 0xc078810d0676 0x4f44688929066a 0x75c0244003800a 0x2f4c1d38beb1a9e)))) (q (q (q (w 0x1d6c39680030326 0x118c2dd855f0346 0x4f404188d1103e 0x1ec02e82dd1116) (w 0xcd404286991252 0x445188ff0a1e 0xc2c0ae86b48093 0x1c141ab835302f2)) (q (w 0xe406f85f70146 0x6b461183710076 0x1b34373855f015e 0x118c2dd87630dde) (w 0x1ee3b28bb480bb 0x20e33080931115 0x222c018805d11a1 0x143c041881f0cc2))) (q (q (w 0x22e448f80011146 0x12440085150a42 0x2c47f89290fbe 0x1f3c1088bf880bb) (w 0x18dc20889170c2e 0x19cc2ff82370cba 0x1a3c3498d2f00d6 0x1d743bc892910b2)) (q (w 0x16f2041c0050b76 0x193c03f84c50bfe 0x1fa042c2d105ae 0x34c16a8bd3187a) (w 0x25631980310ada 0x7dc06e8c1b00c9 0xccc15d827d0f1a 0x245c04a830516b2)))))) (q (q (q (q (q (w 0x1b9c36681350cba 0x24c40f85bb0ec6 0x222c01888d108c6 0x143c494805d05ba) (w 0x23fc0d680011146 0x1ec0248801015e 0xc6002800b0fbe 0x82c1828ab705ad)) (q (w 0x198444589a300d6 0x200405788ff035a 0x183434c87df0092 0x228c2878031105e) (w 0x12600280010016 0x82c19d863307b1 0x12416e888b1346 0x143c018860d105e))) (q (q (w 0x2c3ef80011146 0xc60058931000a 0x1a42024c00b00f5 0x17633981410d4a) (w 0xfc402e8b610489 0x157c40f81c10216 0x17600283350aa2 0x2344035c2931769)) (q (w 0x24a44718033012b 0x69c3de40339216 0x6640d181b7103e 0x1984445805d0066) (w 0x238c28e88010a1e 0x12400088a311fe 0xce00580310fbe 0xcd41488661051d)))) (q (q (q (w 0xcc34c80050c1a 0x238c28e88010a1e 0x2c45188ff0062 0xc600589310002) (w 0x207c330805b1115 0x200400088a30abe 0xa4c0cf40338a46 0x207c0d1865d122e)) (q (w 0x1984445805b05ca 0x4451850f0066 0x148c400851b11c6 0xaac2d64033800a) (w 0x1d94485860115ca 0x1d6448b893d128e 0x207c3de84a90cba 0xb74445805b05ca))) (q (q (w 0x200400088a30066 0x24bc00289290a46 0x23fc01887df0d5a 0xfc42f040338016) (w 0x228c2af881f0382 0x12629188010002 0x107202dc1c107e1 0x17646887bd1a9e)) (q (w 0x93c02e81d70101 0xb401380651346 0x133c078833b077e 0x68c2478b050ef6) (w 0x1984445805b103e 0x131a013c0050522 0x123c01384d31362 0x75c4364027800a))))) (q (q (q (q (w 0x19745ba402d8662 0x1ef423289710c2e 0x142425884c1005a 0xd0c4d183590c9e) (w 0xee4078833b05aa 0x123c4688b050ef6 0x222c02d881f0346 0x1401382910cc2)) (q (w 0x16c01385f50bd6 0xa4447f86611116 0x9c09a8632804f 0x238c330888b0bbe) (w 0x228c28782910092 0x146c29188010002 0x1f7c01988ff125e 0x2c498800b0062))) (q (q (w 0x534015888a8017 0x123c5f685e0804f 0x200429388e309a2 0x44518027125e) (w 0x15a4235402d8016 0xcdc3cc40318aca 0x143c018890b15ca 0x24bc29388e3063a)) (q (w 0xb400088a3004e 0x24a400588010fbe 0xce4eb8192805b 0x2fb2024c41b0bc1) (w 0x245a02ec4d1091e 0x1984445865d05e6 0x24c2040c48f09a2 0x10fc4d140a380f6)))) (q (q (q (w 0xf4c03685250b02 0x1414581db0806 0xcec12e802080db 0x1dec010c0050516) (w 0x84422a8633015b 0x1c8c32e89170c4e 0x10c402c85170f7a 0x12ec1d582b10e56)) (q (w 0x1984445890b0c02 0x247c45c892911c6 0x28c04a80011146 0x24c4016808103b6) (w 0x228c013892f0fbe 0x1dea016c00b0002 0x4d448b863308be 0x149c47184d10cba))) (q (q (w 0x24bc4988801012b 0x2c00088a3004e 0x1f7c01682dd1116 0x84036813e8177) (w 0x24fa010c1db0b36 0x245c010861908aa 0x24a4013892f0c02 0x165c0564021960a)) (q (w 0x84108873d0c66 0x1643de82e5160a 0xf741d582b10e56 0x143c02e88e303b6) (w 0x228c013892f1216 0x8600289290002 0x16343e78bb715fd 0x8446884d90b92))))))) (q (q (q (q (q (q (w 0x222c498850f0146 0x8600088a303b6 0x134403180d700c1 0x18cc58281a50f1a) (w 0x222c32e89170422 0x140ed87df05ba 0x2ec010856b0272 0x1f7c498802d05ba)) (q (w 0x8600580011146 0x2c3a016c0051465 0x186178846d072a 0x2bf4010c07d0041) (w 0x26c0008ce50016 0x11c15e400b8042 0x123c362870d0043 0x11e08984bb11c6))) (q (q (w 0x95c05a83850321 0x3e40e9826d000e 0x2e1a031c0051446 0x183c12b80b504fa) (w 0x5941ea406d800a 0x111424589a1012e 0x1b45d987cf00c6 0x3e40e983351a1a)) (q (w 0x18e00287f11446 0x6445c3860f1765 0x80455c896104fa 0xcd407c80e100c6) (w 0x11c28e880103a6 0x445188ff0a1e 0x15a031c0050016 0x18c02bc81f0cc2)))) (q (q (q (w 0x24bc02389310eca 0x138400088a30a1e 0x18e00584bb13a6 0x1bac215818902e5) (w 0x172c323864d0d22 0xd403a80730c5a 0x1fc4093883907ae 0xcd428780f901c2)) (q (w 0x2c00088a303a6 0x11c28e880100ae 0x274c00088a30a1e 0x58c498800b0976) (w 0xd647f892f00c6 0x4434386410fe1 0x190441c830280af 0x4aa031c7f10096))) (q (q (w 0x2ed4031806d8096 0x74c01a80571262 0x143c023851d1002 0x23fc00088a30016) (w 0x10468a8046806b 0x2c49780350a1e 0xd647f80011146 0x10609580f3047d)) (q (w 0x74c023c00b0262 0x238c40086c5019a 0x23fc01a851b0a46 0x228c00581130976) (w 0x137401040358002 0x1fc402587148043 0x8447185271002 0x24bc0f084dd008e))))) (q (q (q (q (w 0x228c0058035040e 0x1e7400740218002 0x8400b80010226 0x197400740018016) (w 0xb5c04280e68017 0xaec1828083070e 0xa2c282806503ee 0x118c31980af03ca)) (q (w 0x1d743bc87630d9a 0x238c049881f091e 0x242c3ac897b03ce 0x234451e82111262) (w 0x6b400087650526 0x222c49487df1002 0xdca010c8ff090a 0xb5416b864f0e26))) (q (q (w 0x4641df80dd099e 0xd64948d4f03fa 0x944582807f05a9 0x7dc15d83050816) (w 0xd4145850500ca 0x79c471848f0042 0x1b9c366897b0e5a 0x28f43b187590eb6)) (q (w 0x1d94485829311a2 0x23fc0d689290002 0x18cc3ef8801015e 0x14242888b0422) (w 0xa4c3af8cd08043 0x6b40008a010f2e 0x8449780479252 0x58c3ef880111fe)))) (q (q (q (w 0x2c1420f877a8043 0x1b9c39680350a0a 0x234451e87630eb6 0x8443b286330526) (w 0x24c41e886611116 0x24a4000848f0a8a 0x288201ac0af035a 0x242c14988d108c6)) (q (w 0x58c01a88e30eca 0x23fc0d689290002 0x843ef8801015e 0x24bc02381628043) (w 0x23fc3ef88010042 0x20c001877a8043 0x2ed410887650c66 0x207c34d875b0e5a))) (q (q (w 0x4f4468809308c6 0x152449884851116 0xcd449488ff0002 0x2d413e80668007) (w 0xa0a01ac05b0216 0x207c0d180b70002 0x1214498888b006a 0x23fc3ef800311c6)) (q (w 0x18044a640038042 0x24c43b2855f1216 0x58c0d180011252 0x12144458035103e) (w 0x1f7c0108003125e 0xba41c8400391fe 0x14085835f05ae 0x1be42da81608043)))))) (q (q (q (q (q (w 0x156c377845d08ca 0x12f43cc8a1b0aa6 0x2a32023c31d1402 0x23443de8d4f08ca) (w 0xe03e800280af 0x21d202dc313155d 0x47c12d82f5011e 0x22ac0af838110c2)) (q (w 0x6e418880af16ca 0x9fc194824a80c7 0x5c42ba85710a0e 0x140df85491446) (w 0x19c616892e80cf 0x17e404680df103e 0x22e448f82270d66 0x1d8c39081b91a86))) (q (q (w 0x234445a8759128e 0x445188ff1252 0x47c00d803b1262 0x20040dc805710c2) (w 0x1b9c36686ef00c6 0x118c45a87630e42 0x228c6a188d11252 0x448f88b911fe)) (q (w 0x38c022881e8037 0x6600c8039023a 0x642fc82271261 0x6e400d80b3014a) (w 0x1bbc03188011116 0x1d8c39086e70d9a 0x23444948463116a 0x22e447f88a31a86)))) (q (q (q (w 0x238a00cc001123e 0x1d644bd80191476 0x24a400088d1116a 0x58a00cc8ff1146) (w 0xc24280190526 0x204001c07d0fbe 0x1ec48540199262 0x24bc00089310d92)) (q (w 0x23444948003004e 0x1ac451801911c6 0x94c44540199262 0x11600282368037) (w 0x291a02bc00512c1 0x141924067800a 0x1d60028b0680e7 0x72a03dc005162d))) (q (q (w 0x14193407d800a 0x20e002824a8103 0x25d2042c0050629 0x144b3408d800a) (w 0x25e002897e811f 0x15d2051c0051a19 0x1417240a5800a 0x2ce0028400815b)) (q (w 0x124a05dc0050df5 0x140e740cd800a 0x366002854e81af 0x922070c00501e9) (w 0x1420940e7800a 0x16002820281e7 0x2fb409c85d500c1 0xb424784d1160a))))) (q (q (q (q (w 0x228c00c84851116 0x2ddc47140618006 0x19fc3c9899100c2 0xb4400831d0002) (w 0x24bc00c84851116 0x17ac00188a3004e 0x263408740198032 0x273c0534027990a)) (q (w 0x1d0438c8227056e 0x47c01c893105ce 0x9c47187410dbe 0xc45c891f0002) (w 0x40449488d105ce 0x200418887df015e 0x35344ff40278032 0x9d417a86b50dea))) (q (q (w 0x57c0b08ae106f6 0x1b1c30286cb0e32 0x16a4013892f157a 0x24a4173891f0002) (w 0xc443ef80af0202 0x1322013c0191002 0x123c26883b3017e 0xb600c800311c6)) (q (w 0x401683e903cd 0x1f7c05788d105ce 0x242c00c88010622 0xc40194027804e) (w 0x238c24784d1190a 0x292019c0030a86 0x1ef440f816f0ad6 0x43a0877100a2)))) (q (q (q (w 0xb9c00188b9123e 0x1463ef80b70032 0x7ac30c81430f79 0x1f7c2b58069122e) (w 0xc013854311a2 0x18649480190936 0x1bdc11381ed12d1 0x2eac01c803b0bf2)) (q (w 0xc3c05b82e7023e 0x144030881f1526 0x247c00086611116 0x16a449480191172) (w 0x9c01987df016e 0x24c403080fb11a2 0xce01380190066 0x1984445816b02c5))) (q (q (w 0xc24784d11a66 0x37c01d847480a3 0xab45a2872101c6 0x207c07d874906a2) (w 0x2dc1d58061094e 0x247c000805111c6 0x1f7c00c82e71172 0x242c013892911a2)) (q (w 0x238a019c9310066 0x6a028c2e714a2 0xc4259805d0142 0x6418987df0002) (w 0xc29e84d1091e 0x1ef435781528037 0x2b743cc87210ea6 0x14f400d890b0c02))))))))) (q (q (q (q (q (q (q (q (w 0x24bc189805109a2 0x449480270066 0x64173836d0006 0x9e2ef801b8fbe) (w 0x23441738ce103cd 0x9c485802d0fbe 0xb600c80011002 0x2dc1d58a8f032d)) (q (w 0x1f7c000800911c6 0x207a004c0190006 0x1e6439086c30092 0xc00089310cfe) (w 0x6418987df05ce 0x242c004892f00a2 0x400d802d004e 0x1ac46887df0032))) (q (q (w 0xf5c3bd40039262 0x133c38985ca8013 0xb544f5864f0012 0x3fc108863305ae) (w 0x58c00184851116 0x4b40f780648007 0x311c11f829907ae 0x1c431982d705aa)) (q (w 0x2607f8211011e 0x1c241218015008d 0x175400140159162 0x15c1c9400382c6) (w 0x6a42af84428033 0x9e26e8ade8037 0xf4211807d0f7d 0xeac3a482610d9a)))) (q (q (q (w 0x2354473880503ce 0x1f8c48789031ab2 0xb634e82cd0cc2 0xeac4f2865d173d) (w 0x87416b403188c6 0x86085835f0042 0x220c4428031111d 0x84444887d10fe)) (q (w 0x13d426d809b005a 0x8634e864309aa 0x20cc0c780310275 0x26c67384f51ace) (w 0xb632184db09aa 0x4dc2aa82ab0039 0x16ac123857f0786 0x1da43ac8a6d17aa))) (q (q (w 0x1d144bd86ef0e5e 0x4cc23183ab0e92 0x201441187fd03ce 0x22fc49688d511ce) (w 0x1f8c48d890f1206 0x190c010885d005a 0x135427a84db0136 0x6200ec09b19ca)) (q (w 0x6603381c1016a 0x6643bc8ce90731 0x13c4f286190e8a 0xeac23180b7106a) (w 0x279405683ac8043 0x118c1d580b70042 0x8609d801915b6 0x25ec08b803d0fe9))))) (q (q (q (q (w 0x157c0d181510f76 0x20741d580ad009e 0x1f7424c888910e2 0x359c41986610042) (w 0xcd434e86430032 0x26c67184d50136 0x2b43da4021803a 0x1cbc33080591106)) (q (w 0x23e41d584a70e8a 0x23f44af80b70c86 0x1f5c44c88c711b2 0x7426d84d50042) (w 0x1efc1458c1e8043 0x1d143978bd5005b 0x190c487883b009e 0x235447380b7066a))) (q (q (w 0x1f8c453890312d6 0x136c26a801d0042 0x1354425401d8cf2 0x6e453740218006) (w 0x2ac0544031816e 0x299c13c83c7017a 0x118c5898a7913ca 0xc456d40338756)) (q (w 0x26c09d80478136 0x26c0008021031e 0x136c04d8ce70006 0xc447340218006) (w 0x1f8c481892d11aa 0x1354000801d0042 0x246200ec00309b6 0x19745cf87fb0316)))) (q (q (q (w 0x4ec001809b08c6 0x52010c0030136 0x1ffc49581ad063a 0x228445b891d0932) (w 0x359c27a80210fba 0x4001809b09aa 0x12605b8a6e802b 0x68c40d80351069)) (q (w 0x14604d889d0092 0x13546b38adb0cba 0x63c04d813b0136 0xc04d8001002a) (w 0x23940dc805a802b 0x234a02dc7d31186 0x16c02387d114ba 0x1354000801508a2))) (q (q (w 0x26c673801d0006 0x62a00ac00309b6 0x19941344047835a 0x1240cc81a3036e) (w 0x118c52a8047100a 0x24b446a88e71266 0x543f1891b1206 0x135404d8001003a)) (q (w 0x298200ac00309b6 0x2ffa00ecc990556 0x285c2a8804781b2 0x2414231848f0c02) (w 0x26c48a88dd1232 0x13429a80d280b7 0x209c152865d17fe 0x190c0c2886101ba)))))) (q (q (q (q (q (w 0x11a02ec463091e 0x132023c48f0c86 0x11c2b8865d0a6a 0x6b408381850eee) (w 0x197448740478346 0x11c02e8881003a 0x763a58643030a 0x123c00e80a117fd)) (q (w 0x61404d805b072e 0x144010401d8c86 0xdb404d89151236 0xc00a801d030a) (w 0xd453840218002 0x220467a8777121e 0x33d440c4047835a 0x1240d18047059e))) (q (q (w 0x280401a87fe808f 0x222434d8797103a 0x13c33087590e8e 0x24b44958909154a) (w 0x7405b8021008e 0x5432181850002 0xc04d879b0006 0x3640dd84b0803b)) (q (w 0x123c4e1854906ba 0x22cc39080630ff6 0x1bbc23182e70dce 0x245445a87630d9a) (w 0x16a010c09b1222 0xc446e80210c86 0x26c44e89151236 0x151418d8a6c8043)))) (q (q (q (w 0x1cb42368827077e 0x28f4430875b01ba 0x1fb2018c48f08c6 0xf1415740358cca) (w 0x6e40184035806a 0x270432e896b05ce 0xc00084870cf2 0x6c08587e48063)) (q (w 0x30043f78805104e 0xe5c2478c15078a 0xc405080af006a 0x5401084630136) (w 0x6e00e80010006 0x20ec45381b913c9 0x6c05b86430cba 0x5400e802108c6))) (q (q (w 0x843a580010006 0x40018015003a 0x15dc00a80030942 0xc04d879b003a) (w 0x6c43780028037 0x7603c88868037 0x8604d8c4f11f5 0x6c0108c4f0f91)) (q (w 0x1f52010c003002a 0x206a018c09b15fa 0x221c300841b1abe 0xb9c47d891b120a) (w 0x12d43668344806b 0x323456e83a70f32 0xd432e890f0c02 0x1f1c0188ce505ce))))) (q (q (q (q (w 0x123c460809b0c86 0x2072018c09b0f36 0x1e6420d87210d86 0xc4c330867f1112) (w 0x24b457e88a105ce 0x230401887dd11fa 0x6c00a80030002 0x1b2446e40158042)) (q (w 0x2dc527401b920a 0x6c32e88e7121e 0x1e6c460809b0c86 0xc010809b0002) (w 0xc04d8775002a 0x7200ac00310de 0xbf40c380a1028a 0x206c07c812f025a))) (q (q (w 0x1fec0d983fb0622 0x44c04d800f1236 0x3e1db823f09c6 0x17d4012861500fd) (w 0x61c587854515f6 0x181c412846d104e 0x2a5c07f814501d6 0x250c007401d891e)) (q (w 0x5424784e3152e 0x3c00e865d0006 0x190c04d848f152e 0x138c00b83b7047e) (w 0x29aa007c003002a 0x209409681990142 0x138c41b80ff080a 0x7623183b7047e)))) (q (q (q (w 0x8668585d71009 0x6a401985c314f1 0xeac01080111046 0x246c453890f11ce) (w 0x26c0008463003a 0x8fc3218113134a 0x542718017076e 0x26c00787750006)) (q (w 0x5c27184a10006 0x26c3ea8003002a 0x2cc098400f8006 0x16242ca89f3057e) (w 0x8fc2718af70186 0xeac6464011876e 0x323200ec8dd120a 0x197448788e71076))) (q (q (w 0x26c3ba8ce5003a 0x313c4608643002e 0x4007801109c6 0xc43780150006) (w 0x413880028003 0x241433288848003 0xc3688000801f 0x221c20d881a8003)) (q (w 0x4659400391f6 0x9f41c480828023 0x9f403a4015871a 0x11200cc0670032) (w 0x32ec0a3401d816a 0x600880010043 0x4645380170fc5 0x5e3e980171129))))))) (q (q (q (q (q (q (w 0x9638c86df1079 0x72407b81251275 0x196c00040318136 0xd608583ec8067) (w 0xdc2023c6550001 0x155428187390172 0x68c22b882d0752 0x4c01a849b1046)) (q (w 0x24941ee8d1911ee 0x1b343738463117e 0x1d7c3c0893d0f12 0x4175866b0f0e) (w 0x208c0cc84fe806b 0x9cc00c825f00f6 0x1ab4402830d0c6e 0x13945688601182e))) (q (q (w 0x1d9448780350cf2 0x22fc492891b0cd2 0x24b42318033111e 0x1e1c3af8781128e) (w 0x11c33587850ef2 0x4a01ac00105d6 0x1cc468c88f7018e 0x143c1ee866b0f0e)) (q (w 0x44168551100a 0x6e46a58845125a 0x1e243668035114e 0x24b448d888f0cd6) (w 0x41758033008e 0x409180010cae 0x1eba01ac0010296 0x126c351802b00aa)))) (q (q (q (w 0xac499404989a2 0x1360008655195e 0xc07683d7010d 0x46c24880390076) (w 0x15dc64280a1023e 0xbac33587890dce 0x2c043bd40038002 0x24cc22f8c850006)) (q (w 0x195432d8caf088e 0x1344000804d080e 0x1241d380588007 0x14f40b3403984de) (w 0x22340cd845f1006 0x15dc01c89190122 0xe624784d10936 0x44464281930479))) (q (q (w 0x24cc01c841b08be 0x195432d8caf088e 0x1cc401a84d10006 0x4175866b0f0e) (w 0x169401b85be8007 0x7dc1d3883b1046 0x128c24888050f7e 0x2dc367852d10d6)) (q (w 0x24cc473802b0222 0xf7432a8caf088e 0x1e2436686e7006a 0xbac335878112f6) (w 0x229a01bc0030002 0x195465789330056 0x22a015c0350002 0x1d943db80a50112))))) (q (q (q (q (w 0x141201cc56b1446 0xe43b287b70132 0x239c4028823134e 0x195465784471266) (w 0xac0d581a1036a 0x25ec01a8003006e 0x4175866b0f02 0x2d5c0008669175a)) (q (w 0x1e22001c85d0002 0x4175866b066e 0x223c22f81668057 0x246c402853d0066) (w 0x123c268802b008e 0x992015c00116ae 0x11c48d88e70562 0x1e0401a80030056))) (q (q (w 0x195c00082eb0cd6 0xe00086590002 0xd9a00ec27d0039 0x1f8a001c0010006) (w 0x246a001c003008e 0xc023802b8baa 0x2c52001c0010cae 0x24b2019c1050546)) (q (w 0x23da015c0470056 0x111c0004035808e 0xc11a8000806f 0xd2001c0370526) (w 0x20c41d140379a32 0xc26e80088073 0x240f080388013 0x246c657800309ba)))) (q (q (q (w 0xd40158631008e 0x196400081230002 0x135c34040098002 0xc023888f11ee) (w 0x432d80010cb2 0x4c1bb8cae8057 0x1704004802b006e 0x422380030002)) (q (w 0xb4c10583688003 0xa8c24b8633013e 0x26170888a8007 0x4e14f80c90591) (w 0x4a015c0010571 0x416240138002 0xde0008530806b 0xb2a01cc0010655))) (q (q (w 0x4068403b8002 0x12600080c0808f 0xa6a026c0010191 0x414e404f8002) (w 0x15600082c280a3 0x1ca02dc001065d 0x4483405d8002 0x18e000808080c3)) (q (w 0x24e2033c001126d 0x44a740698002 0x1c6000848c80d7 0x127a039c0010edd) (w 0x44a940758002 0x1ee000895a80f3 0x180a03ec00112e5 0x4046407f8002)))))) (q (q (q (q (q (w 0x20e00089788103 0x25a043c0011085 0x44c340898002 0x23600089888117) (w 0x264a047c001131d 0x406640918002 0x26600083ea812f 0x32a04fc0010189)) (q (w 0x406740a58002 0x2a6000832c814f 0xa2055c00101ad 0x40aa40298002) (w 0x2be00082c6815b 0x1dfa006c0010019 0x402140b38002 0x2d600082228087))) (q (q (w 0x71a05bc0010461 0x40f840b98002 0x2fe00080f2817b 0x1204ec0010139) (w 0x428040058002 0xc5c0ce8aac8003 0x2bf447140c18a4e 0x2bf43e640c3912a)) (q (w 0x75403640c58fbe 0x111a036c4dd014a 0x27c3bd40c78eca 0xd445f982d2813f) (w 0x31c0b140c98686 0x1dea063c7650c86 0x1343bd408f811e 0x1dec02680908197)))) (q (q (q (w 0x1954471809d160a 0x242066c1f305f2 0x2743bd804d020a 0x24628e83c8809b) (w 0x175c3bd845516a5 0x71409480a10092 0x1dea067c29507ca 0x1384029812d0092)) (q (w 0x112029c09d01fe 0x1ec01d82fb0166 0x1dea022c77b0092 0x1dea024c09d00d2) (w 0x33c4944069811a 0xda40488cf50f7a 0xbdc1d5880111de 0x114468805d00c6))) (q (q (w 0x242c451809d00a6 0x1f7c021800101fe 0x17544944053818e 0x28d432e8601122e) (w 0x207c497855f00bb 0x242c006804900d2 0x32203dc0c7013a 0x4d4041408d809e)) (q (w 0x157c40f80918216 0x14c03d88011826 0xbe432a88a311fe 0x23a029c1f3019a) (w 0x2bc203dc09d000a 0x1ac05e8b1500d2 0x1a6014804f013a 0x27405980330ef5))))) (q (q (q (q (w 0x52406a80ae8067 0x238a028c02900a2 0x1ec0d1855f00ba 0x1f7c330888b00ce) (w 0x23fc497890b0052 0x14c32a88f3018e 0x26403482f880bb 0x174029865511e6)) (q (w 0x1ae60988e280bb 0x157c035807b05f1 0xa43ef88ff103e 0x24c17c406b9002) (w 0x14c479806b11e6 0x20ca029c65500ba 0x159c043405d818e 0x1fe2035c09d013e))) (q (q (w 0x23e06388db0bb2 0x32a049c3ef0cfd 0x6a04cc2d501e2 0x149c049401b8cba) (w 0x20dc0294093862e 0x2be0298147009a 0x20da064c0c710a1 0x336029814700d6)) (q (w 0x24543fd896f11b9 0x9c404d865d1196 0x14c05780c90da2 0x14c04d8ce3019a) (w 0x2be029809b19ce 0x2ee05d81e9057d 0x32604d86d1031d 0x123c26a804717fd)))) (q (q (q (w 0x1b2448c4047818e 0x7fc32e805f120a 0x19a404d870b008e 0x31c02980c904e2) (w 0x2e7c3008c4a808f 0x197448289190ff6 0xa404d80bb0aa2 0x14c05780c904e2)) (q (w 0x5a02fc0c7008e 0xa41b688ef09d2 0x2cc44014017818e 0x6c06388e51702) (w 0xb0409d8463002e 0x9c404d804700be 0x14c05780c90da2 0x14c04d8ce7018e))) (q (q (w 0x192c0fb8034802f 0xf6a00dc6bf0266 0x2db403c84cf0a9a 0xd401d864b0ca2) (w 0x15c0c181870166 0x14400e83910732 0x9c4014809b0032 0x66190869d00b6)) (q (w 0x5c1908069106d 0x14c07780af00a6 0x7607f8086802f 0x32a00bc65f002d) (w 0x264043404780ea 0x10405b4051809e 0x242a020c1d5014a 0x5c4758655007e)))))))) (q (q (q (q (w 0x14e32f80c71212 0x2b400380270ef5 0x137434f8181041e 0x3e403f8482800f) (w 0x18a2013c4dd0392 0x1a7c219868908de 0x12c096405780c6 0x2d4039806500aa)) (q (w 0x4e42c7860b0c8a 0xa0402b806f01b6 0x24a434f800700c6 0x5c47784dd02fa) (w 0x2ab4287807c800f 0xc5c0ce88e30097 0x1b440f88010182 0x238202ac017004e))) (q (q (w 0x30418b819d0096 0x207405a80b70ffe 0x9c26e8055007e 0xe7c117404b802e) (w 0x222c400804d001a 0x9c1b6806d103e 0x2743bd4055802e 0xfc1388889076e)) (q (w 0x1c00b804b00aa 0x1f7401f87de800f 0x5c32a816d000e 0xe46a88390800f) (w 0x22841dd88a28073 0x1954062804b8052 0x1e00b80070b4e 0x18cc04082111925)))) (q (q (w 0x2f43bd8497020a 0x15e063804f013a 0x17e44a804d10ed 0x76c05482850109) (w 0x222a032c2910d56 0x5c4aa817d00ae 0x245a037c6550cc2 0x5b2039c09d0746)) (q (w 0x2d12037c65500de 0xc3bd40758756 0xe04e809f160a 0x1984445801700ca) (w 0x7f8caa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,118210252169369),(1,74961333780850448312541304),(2,12953559223),(3,572018731099029528),(4,9150404781667179241497),(5,136897721008152),(6,12281454625),(7,126459139506276),(8,136897653899288),(9,14295531667),(10,1139531664957251745),(11,1835135),(12,9335174020763980669087),(13,42540427780243015348371092997283192852),(14,118209782161556),(15,69124359008125324253606266792778563592),(16,2040022),(18,8437935534973070665370016246079508),(19,123709487833241),(20,1581209),(21,117110941712541),(22,9445602263832003067920),(23,972869339471618183),(24,75263934278721972196335769),(25,118210453495973),(26,12617924772),(27,12752183446),(28,9445602260534743638174),(29,12617810068),(31,136905372737751),(32,1013428677843853465),(33,118209782341785),(34,7932960242589706166406),(35,117110740541589),(36,118209782210717),(37,8302003191209876389952),(38,118211795746999),(39,1499315),(40,14295687318),(41,8523743332),(42,5030569942168605614927341582483510),(43,16980304055),(44,12101573059248096747537),(45,16980123837),(46,15436079204),(47,968379478638592054),(48,12282265748),(49,16980091054),(50,132506252222621),(51,9150553440590747844638),(52,1139528917453381815),(53,14429905053),(54,9150598488684133294200),(55,8523841622),(56,1026939476592099475),(57,1117010917369774182),(58,2048751176628414366454058372464648),(59,1878056576125411401),(60,1153060609606779073),(61,118211795755191),(62,120960709206169),(63,9150670546278238363775),(65,12282282134),(68,1085491218207924384),(69,1153060607593291924),(70,74961333740287262789738559),(71,7822122117520907837465),(72,9150553435095807549560),(73,37782658488106155902214169),(74,5030594719709807570905798967795741),(75,109413689139349),(77,2040039),(78,14429905031),(79,10537312390),(81,9445872497404247769248),(83,14295441557),(85,132506252222623),(90,1253513),(91,1013428673951506568),(92,105565398442131),(95,140753663172791),(97,8302003223645469179968),(99,229),(112,65289927318509008431759480),(114,11073994836),(115,7047507517102942773384),(116,100615448412281),(126,136904298913916),(182,14362280022),(190,139104932864215),(194,139104932790465),(198,131949919142000),(210,1040450275608289426),(216,819742002123382847),(243,102762421323924269040902169),(249,16644751446),(250,2031798),(258,14362337366),(264,15503646887),(265,13422755912),(268,117656267980886),(269,15436791934),(300,972878135564640402),(307,136352327786560),(309,1589839395522650204),(312,2040009),(331,1603340847750488137),(369,864774699459485720),(380,16644489343),(383,1896074823529570377),(412,864774699459551289),(432,126458199531606),(437,314474552304843221312897015837),(525,1013428127954034847),(576,132505513427030),(667,954848891366023261),(709,106390084321065883868069917),(723,1753174),(752,136351656697976),(757,1974473),(762,123160269267102),(778,1080994217999302828),(809,37783101282021519171002385),(862,136349643431960),(872,2040049),(903,105565331120192),(957,1196166),(982,16711139383),(1051,16711598207),(1053,1026930674659663941),(1099,1013398437113085968),(1111,14362329191),(1120,16913473660),(1143,2064508),(1182,3416421),(1187,3416445),(1194,16912449656),(1205,1157562001888608320),(1207,34155881083312061513474077),(1224,3449173),(1267,9335178524913900683425),(1283,37782326356634788933599264),(1311,37782916652445147639250976),(1313,131953610186864),(1348,1711436583582310429),(1375,1153060607593439420),(1389,126454038781976),(1393,37783101282028116576018457),(1394,1711436585461653564),(1406,136904298913985),(1409,972895730301067411),(1450,864796144500588702),(1454,77681785940487368946647176),(1471,9298194926832661831741),(1479,1130522268155822230),(1498,136354877923448),(1582,8302034750497363517593),(1589,139104932864153),(1627,9150287705672744869909),(1632,702645113209921557),(1645,126456052047926),(1658,4612194980717128228937),(1703,9150485859658302169097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722853 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x20600b809506d5 0x238c65b852700e9 0x38203ac8010226 0x353c03a84d100e2) (w 0x204451808903c6 0x20040cd85eb11a2 0x222c40f804f00fe 0x19540038053002e)) (q (w 0xfc063866100de 0x1244454007802e 0x149c0468a0680e3 0x340388801062e) (w 0x19c20d88a311c6 0xfc00b81771116 0x195400b8661000e 0x1954240400780de))) (q (q (w 0x19540c64007800e 0x1b43ef4007800e 0x10626e804080cf 0x19e02082e300cd) (w 0xce417080031115 0x5c03280670082 0x19600b806504ce 0x40218b550089)) (q (w 0xb8c3ef4001813a 0x1161b682f90002 0x2025c04b0fbd 0x195402540018052) (w 0x2552022c017008a 0x174c5da404b80ae 0x1e4c4c881e711a2 0x238c18b85270cfe)))) (q (q (q (w 0x12c40088a3009a 0x12c35580be8097 0x19402286550bc2 0x11600b800700a6) (w 0x228c17080911115 0x9c05586550fbe 0x7cc00b8007008a 0x26c01f8360808b)) (q (w 0x1f201fc017008a 0x290a022c0a716ba 0x5c47880270002 0x24c470404b807e) (w 0x2224035804d0ffe 0x228402587dd05c2 0x9c457e88c1119e 0x23c432a892902fa))) (q (q (w 0x14c00b8007007e 0xbb400440078cbe 0x228c01487de8013 0x2e3c4f3802e807f) (w 0x18c04b877b18ba 0x10c00e80b90106 0x81400b84dd01fe 0x7635e82f906da)) (q (w 0x1af4166865500a9 0xbe400e88ef040a 0x3e063800e803b 0x1fea017c65d16fd) (w 0x197451f881b033a 0x6c40038601005e 0x9c05a80b7001e 0x136c04d817d11de))))) (q (q (q (q (w 0x5c00e866902da 0x3e00e809b15b6 0x136c02780310001 0x5b40078adb002e) (w 0x3e00e809b0cd2 0x761b683390fbd 0x7417c80270001 0x600785a7002e)) (q (w 0x19743c982ff11b9 0x1c300802f15ca 0x10405a804500ba 0x5f4460866f0136) (w 0x84c56d801709b6 0x4138809b0cd2 0x15c17c40018b4e 0xa007c65512aa))) (q (q (w 0x28fc18b88010092 0x1804006836d011a 0x195406380071216 0x5a001c2f9001e) (w 0x20dc001400f81fa 0x2c44a38024803b 0x236c3fc83171512 0x96063800d009e)) (q (w 0x180433c802f147d 0x2b8c4094027800e 0xdc08587e51022 0x94013834306a2) (w 0xdb4026806b04e2 0x34007809b000e 0x8140008003003a 0x5f402b80088007)))) (q (q (q (w 0x5b4176801712aa 0x36000800305da 0xbb4004865d00e5 0x237457187fa8013) (w 0x1ac047865d1196 0x26c1388cdb009a 0xb84003836d0012 0xc176800d0432)) (q (w 0x2c0c0d240018002 0xe00b84d9079a 0x26000800b007d 0x31c4858afd1135) (w 0x36000870e8017 0x5c0068afd05f1 0x224c57187ee801b 0x228c02f827100d6))) (q (q (w 0x5c00582cd000e 0x23440018bb4801f 0xec04f880115c6 0x1ec01980050186) (w 0x2404e800f15fa 0x1c00b80010016 0x814037800d0caa 0x195c49840018cbe)) (q (w 0x448d40038002 0xb5400080e8800b 0xc002804f0422 0x8c073400383ea) (w 0x13c00980350ef6 0x40018930800b 0x223c00087ad0007 0x9c446a40078002)))))) (q (q (q (q (w 0x11a004c0010006 0x3940288061000a 0x16000800711ce 0x400186d11259) (w 0x201403580208017 0xc487800b12de 0x40028009000e 0x9c40014009818e)) (q (w 0x3636880028017 0x13cc329889704b1 0xdb463580b911de 0x23544878003000e) (w 0x24b4002800b1076 0x40048903001a 0x3f4010400f818e 0x1ac45740138006))) (q (q (w 0x1f8c0098ae3100a 0x2354006892d001e 0x246c48789030016 0x2400380030136) (w 0x160638001000a 0x1e2003c001114e 0xd40c284ad0c96 0x25ac499805b0076)) (q (w 0x239c0038003000a 0x162a004c00101ca 0x24b4004852304d6 0x20140d6890f001a) (w 0x1c47380e50056 0x400180050022 0x17d400f4009818e 0xa5c30a803d127a)))) (q (q (q (w 0x17fc05080390f7e 0x22c55f801503ae 0x25ac41d80a30d26 0x6441181a300b6) (w 0x33d401080071266 0x24487800d125a 0x14008800b11aa 0x406389030006)) (q (w 0x1cac02c802c801f 0x44007850f00ee 0x16c002896b1076 0x344968cf51266) (w 0x235448180030012 0x4003890f0016 0x14dc00d400f818e 0x4401488051982))) (q (q (w 0x126c001890f000a 0x4003805b0012 0x1a40074011818e 0x25ac01089330022) (w 0x126c006892d19ea 0x243c48188d50012 0x2c0038003000a 0x86a002c0c70002)) (q (w 0x26c003800515fa 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722853 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,(R u101 Z1894 101),Z2764⟩,⟨⟨Z400,Z4055,Z400,Z400⟩,Z1215,Z2057,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,(R u85 Z1493 85),(R u101 Z2310 101),Z3525⟩,⟨Z751,(R Z1632 u64 64),(R (R Z2458 u44 44) u64 64),Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u116 Z1028 116),(R u101 Z1934 101),Z2815⟩,⟨⟨Z459,Z4075,Z459,Z459⟩,(R u121 Z1274 121),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3305⟩,⟨⟨Z592,Z4157,Z592,Z592⟩,Z1529,Z2344,Z3619⟩,⟨Z783,(R u101 (R u65 Z1698 65) 101),Z2486,Z3883⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4014,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u116 Z2897 116)⟩,⟨⟨Z488,(R Z4102 u127 127),Z488,Z488⟩,Z1322,Z2201,Z3325⟩,⟨Z647,Z1550,Z2370,Z3708⟩,⟨Z806,Z1770,Z2594,Z3918⟩⟩,⟨⟨⟨Z289,(R Z4030 u20 20),Z289,Z289⟩,(R u85 Z1156 85),Z2025,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,Z1400,Z2258,Z3434⟩,⟨Z697,Z1587,Z2402,Z3763⟩,⟨Z822,(R (R Z1842 u44 44) u52 52),(R u116 Z2687 116),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3963 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z934 u66 66),(R u101 Z1901 101),Z2790⟩,⟨⟨Z404,Z4061,Z404,Z404⟩,Z1220,Z2061,Z3204⟩,⟨⟨Z556,Z4144,Z556,Z556⟩,Z1504,(R u101 Z2317 101),Z3566⟩,⟨Z765,Z1646,Z2464,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1046 21),(R u101 Z1938 101),Z2842⟩,⟨⟨Z465,Z4079,Z465,Z465⟩,Z1288,Z2150,Z3309⟩,⟨⟨(R Z612 u92 92),Z4162,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1536,Z2353,Z3649⟩,⟨Z787,Z1724,Z2541,Z3896⟩⟩,⟨⟨⟨Z176,(R Z4018 u20 20),Z176,Z176⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨Z495,Z4106,Z495,Z495⟩,(R (R Z1338 u92 92) u122 122),(R Z2219 u123 123),Z3333⟩,⟨Z656,Z1559,Z2374,Z3715⟩,⟨Z810,Z1791,(R u116 Z2630 116),Z3923⟩⟩,⟨⟨⟨Z300,Z4034,Z300,Z300⟩,(R u85 Z1168 85),Z2031,Z3052⟩,⟨⟨Z520,Z4124,Z520,Z520⟩,Z1407,Z2263,Z3446⟩,⟨Z713,(R Z1603 u127 127),Z2413,Z3780⟩,⟨Z827,(R u116 Z1856 116),(R u116 Z2691 116),(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,(R u37 Z1908 37),Z2797⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,(R u121 Z2096 121),(R Z3209 u122 122)⟩,⟨⟨Z560,Z4148,Z560,Z560⟩,Z1512,Z2330,Z3582⟩,⟨Z773,(R Z1654 u92 92),Z2471,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u37 Z1959 37),Z2859⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,Z1305,(R Z2164 u122 122),(R Z3314 u127 127)⟩,⟨⟨(R Z617 u92 92),(R Z4166 u127 127),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1540,Z2359,Z3658⟩,⟨Z792,Z1750,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3906⟩⟩,⟨⟨⟨Z186,(R Z4022 u20 20),Z186,Z186⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨Z504,Z4111,Z504,Z504⟩,(R (R Z1389 u92 92) u123 123),Z2250,Z3352⟩,⟨(R Z666 u69 69),Z1563,Z2382,Z3747⟩,⟨Z814,Z1808,(R u116 Z2678 116),Z3928⟩⟩,⟨⟨⟨Z335,Z4046,Z335,Z335⟩,Z1180,Z2046,(R u121 Z3137 121)⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,(R Z1419 u20 20),Z2267,Z3460⟩,⟨Z720,Z1617,Z2426,Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),Z1866,(R u116 Z2699 116),Z3948⟩⟩⟩,⟨⟨⟨⟨Z88,Z3973,Z88,Z88⟩,Z985,(R u37 Z1913 37),Z2811⟩,⟨⟨(R u65 Z443 65),Z4070,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1232,(R u121 Z2109 121),Z3301⟩,⟨⟨(R Z587 u44 44),Z4152,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1517,Z2340,Z3615⟩,⟨Z777,(R Z1658 u92 92),Z2482,Z3879⟩⟩,⟨⟨⟨Z150,Z4004,Z150,Z150⟩,Z1076,(R u37 Z1969 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z476,Z4097,Z476,Z476⟩,(R (R Z1312 u25 25) u58 58),(R Z2169 u122 122),Z3319⟩,⟨Z628,Z1544,Z2366,Z3665⟩,⟨Z796,(R Z1761 u66 66),(R u116 Z2580 116),Z3911⟩⟩,⟨⟨⟨Z247,(R Z4026 u20 20),Z247,Z247⟩,Z1129,Z2017,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z510 u66 66),Z4115,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1393 u123 123),Z2254,Z3395⟩,⟨Z671,Z1580,Z2389,Z3759⟩,⟨Z818,Z1812,(R u116 Z2682 116),Z3932⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4051,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1202,Z2052,Z3158⟩,⟨⟨Z545,Z4133,Z545,Z545⟩,(R u85 Z1481 85),Z2276,Z3519⟩,⟨Z736,(R Z1628 u64 64),Z2437,Z3829⟩,⟨Z901,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u101 Z1895 101),Z2765⟩,⟨⟨Z401,Z4056,Z401,Z401⟩,Z1216,Z2058,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z551,(R Z4140 u127 127),Z551,Z551⟩,Z1496,(R u101 Z2311 101),Z3546⟩,⟨Z756,Z1635,(R Z2459 u64 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u116 Z1031 116),(R u101 Z1935 101),Z2823⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,(R u121 Z1277 121),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3306⟩,⟨⟨Z600,Z4159,Z600,Z600⟩,Z1530,Z2345,Z3620⟩,⟨Z784,(R u101 (R u65 Z1703 65) 101),Z2487,Z3885⟩⟩,⟨⟨⟨Z172,(R Z4015 u127 127),Z172,Z172⟩,(R u21 Z1082 21),(R u101 Z1987 101),(R u116 Z2902 116)⟩,⟨⟨Z489,Z4103,Z489,Z489⟩,Z1331,Z2203,Z3327⟩,⟨Z648,Z1553,Z2371,Z3710⟩,⟨Z807,Z1771,(R u59 Z2611 59),Z3919⟩⟩,⟨⟨⟨Z293,(R Z4031 u20 20),Z293,Z293⟩,(R u85 Z1157 85),Z2028,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z517,Z4121,Z517,Z517⟩,Z1401,Z2259,Z3436⟩,⟨Z700,Z1591,Z2408,Z3764⟩,⟨Z823,(R (R Z1843 u44 44) u52 52),(R u116 Z2688 116),(R Z3939 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3965,(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨Z405,Z4062,Z405,Z405⟩,Z1221,Z2062,(R Z3205 u122 122)⟩,⟨⟨Z557,Z4145,Z557,Z557⟩,Z1506,(R u101 Z2320 101),Z3568⟩,⟨Z770,Z1648,Z2465,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3988,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1050 21),(R u101 Z1941 101),(R Z2854 u127 127)⟩,⟨⟨Z469,Z4082,Z469,Z469⟩,Z1299,Z2154,Z3310⟩,⟨⟨(R Z614 u92 92),Z4163,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1537,Z2354,Z3653⟩,⟨Z789,Z1726,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3897⟩⟩,⟨⟨⟨Z177,(R Z4019 u20 20),Z177,Z177⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨Z497,Z4107,Z497,Z497⟩,(R (R Z1340 u92 92) u122 122),(R Z2220 u123 123),Z3337⟩,⟨Z660,Z1560,Z2375,Z3716⟩,⟨Z811,Z1796,(R Z2646 u123 123),Z3924⟩⟩,⟨⟨⟨Z331,Z4035,Z331,Z331⟩,(R u85 Z1169 85),Z2042,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,Z1410,Z2264,Z3449⟩,⟨Z717,(R Z1605 u127 127),Z2415,Z3782⟩,⟨Z829,(R u116 Z1858 116),(R u116 Z2692 116),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3970,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R u37 Z1909 37),Z2799⟩,⟨⟨(R u65 Z437 65),Z4067,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1226,(R u121 Z2100 121),(R Z3210 u122 122)⟩,⟨⟨Z565,Z4149,Z565,Z565⟩,Z1513,Z2332,Z3587⟩,⟨Z774,(R Z1655 u92 92),Z2474,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u37 Z1960 37),Z2862⟩,⟨⟨Z473,Z4089,Z473,Z473⟩,(R Z1309 u25 25),(R Z2166 u122 122),(R Z3315 u127 127)⟩,⟨⟨Z619,(R Z4167 u127 127),Z619,Z619⟩,Z1541,Z2361,Z3660⟩,⟨Z793,Z1752,(R (R Z2567 u52 52) u58 58),Z3908⟩⟩,⟨⟨⟨Z187,(R Z4023 u20 20),Z187,Z187⟩,(R u85 Z1111 85),Z2009,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z506 u66 66),Z4112,(R Z506 u66 66),(R Z506 u66 66)⟩,(R (R Z1390 u92 92) u123 123),Z2251,Z3359⟩,⟨(R Z668 u69 69),Z1569,Z2385,Z3752⟩,⟨Z815,Z1809,(R u116 Z2679 116),Z3929⟩⟩,⟨⟨⟨Z343,Z4047,Z343,Z343⟩,Z1182,Z2048,(R u121 Z3138 121)⟩,⟨⟨Z542,Z4130,Z542,Z542⟩,(R Z1420 u20 20),Z2268,Z3467⟩,⟨Z721,Z1618,(R Z2432 u127 127),Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3974,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u116 Z1019 116),(R u37 Z1915 37),Z2812⟩,⟨⟨(R u65 Z446 65),Z4071,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1265 121),Z2117,Z3302⟩,⟨⟨(R Z588 u44 44),(R Z4153 u127 127),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1518,Z2341,Z3616⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),Z2483,Z3880⟩⟩,⟨⟨⟨Z156,Z4008,Z156,Z156⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R Z2883 u64 64)⟩,⟨⟨Z478,Z4098,Z478,Z478⟩,(R (R Z1313 u25 25) u58 58),Z2170,Z3321⟩,⟨(R Z643 u5 5),Z1545,Z2367,Z3666⟩,⟨Z797,(R Z1762 u66 66),(R u116 Z2583 116),Z3914⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4027 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),Z2019,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R Z511 u66 66),Z4116,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1395,Z2255,Z3427⟩,⟨Z678,Z1582,Z2390,Z3760⟩,⟨Z819,Z1814,(R u116 Z2683 116),Z3933⟩⟩,⟨⟨⟨Z353,Z4052,Z353,Z353⟩,(R Z1203 u20 20),Z2053,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,(R u85 Z1487 85),(R u37 Z2278 37),Z3521⟩,⟨Z747,(R Z1629 u64 64),Z2439,Z3830⟩,⟨Z903,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3960 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,Z927,(R u101 Z1896 101),Z2768⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,Z1217,Z2059,Z3187⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,Z1500,(R u101 Z2313 101),Z3547⟩,⟨Z758,Z1641,(R (R Z2460 u44 44) u64 64),Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3981 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2824⟩,⟨⟨Z462,Z4077,Z462,Z462⟩,(R u121 Z1280 121),(R (R Z2142 u41 41) u58 58),Z3307⟩,⟨⟨Z602,(R Z4160 u127 127),Z602,Z602⟩,Z1532,Z2346,Z3644⟩,⟨Z785,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3886⟩⟩,⟨⟨⟨Z173,(R Z4016 u127 127),Z173,Z173⟩,(R u21 Z1086 21),(R u101 Z1988 101),Z2909⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,(R (R Z1336 u92 92) u122 122),Z2205,Z3328⟩,⟨Z650,Z1556,Z2372,Z3712⟩,⟨Z808,Z1773,(R u116 Z2624 116),Z3921⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4032 u20 20),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u85 Z1166 85),Z2029,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z518,Z4122,Z518,Z518⟩,Z1404,Z2260,Z3437⟩,⟨Z702,Z1596,Z2409,Z3776⟩,⟨Z825,(R (R Z1844 u44 44) u52 52),(R u116 Z2689 116),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3966,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z968,Z1905,Z2794⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,Z1222,Z2063,(R Z3206 u122 122)⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,Z1507,Z2325,Z3569⟩,⟨Z771,Z1652,Z2468,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R Z2856 u127 127)⟩,⟨⟨Z470,Z4084,Z470,Z470⟩,Z1300,Z2156,(R Z3311 u127 127)⟩,⟨⟨(R Z615 u92 92),(R Z4164 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1538,Z2356,Z3654⟩,⟨Z790,Z1729,(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z184,(R Z4020 u20 20),Z184,Z184⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨Z498,Z4108,Z498,Z498⟩,Z1341,(R Z2221 u123 123),Z3339⟩,⟨Z663,Z1561,Z2377,Z3742⟩,⟨Z812,Z1799,(R u116 Z2675 116),Z3925⟩⟩,⟨⟨⟨Z333,Z4040,Z333,Z333⟩,(R u85 Z1170 85),Z2044,(R u116 Z3095 116)⟩,⟨⟨Z538,Z4126,Z538,Z538⟩,Z1413,Z2265,Z3456⟩,⟨Z718,Z1606,Z2417,Z3783⟩,⟨(R u21 (R u1 Z836 1) 21),Z1859,(R u116 Z2693 116),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3971,(R u1 Z41 1),(R u1 Z41 1)⟩,Z980,(R u37 Z1910 37),Z2802⟩,⟨⟨(R u65 Z440 65),Z4068,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1227,(R u121 Z2102 121),Z3231⟩,⟨⟨Z579,Z4150,Z579,Z579⟩,Z1515,Z2333,Z3613⟩,⟨Z775,Z1656,Z2477,Z3877⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,(R u85 Z1069 85),(R u37 Z1961 37),Z2875⟩,⟨⟨Z474,Z4090,Z474,Z474⟩,(R (R Z1310 u25 25) u58 58),(R Z2167 u122 122),Z3317⟩,⟨Z621,Z1542,Z2362,Z3661⟩,⟨Z794,Z1755,(R u116 Z2571 116),Z3909⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4024 u20 20),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u85 Z1112 85),Z2011,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R Z507 u66 66),(R Z4113 u127 127),(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1391 u92 92) u123 123),Z2252,Z3372⟩,⟨(R Z669 u69 69),Z1572,Z2386,Z3756⟩,⟨Z816,Z1810,(R u116 Z2680 116),Z3930⟩⟩,⟨⟨⟨Z344,(R Z4049 u127 127),Z344,Z344⟩,Z1191,Z2050,(R u121 Z3150 121)⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,(R u21 Z1461 21),Z2269,Z3491⟩,⟨Z723,Z1620,(R Z2434 u127 127),Z3826⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3977,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u116 Z1022 116),(R u101 Z1932 101),Z2813⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),Z2135,Z3303⟩,⟨⟨(R Z590 u44 44),Z4154,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1519,Z2342,Z3617⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),Z2484,Z3881⟩⟩,⟨⟨⟨Z159,Z4011,Z159,Z159⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,(R Z1314 u58 58),(R (R Z2192 u41 41) u44 44),Z3322⟩,⟨(R Z644 u5 5),Z1546,Z2368,Z3668⟩,⟨Z804,(R Z1763 u66 66),Z2586,Z3915⟩⟩,⟨⟨⟨Z287,(R Z4028 u20 20),Z287,Z287⟩,(R u21 Z1132 21),Z2022,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,Z1397,Z2256,Z3432⟩,⟨Z692,Z1584,Z2391,Z3761⟩,⟨Z820,Z1818,(R u116 Z2684 116),Z3936⟩⟩,⟨⟨⟨Z365,Z4053,Z365,Z365⟩,Z1213,Z2054,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,(R u85 Z1488 85),(R u37 Z2285 37),Z3522⟩,⟨Z748,(R Z1630 u64 64),(R (R Z2456 u44 44) u64 64),Z3832⟩,⟨(R Z906 u20 20),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3962,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z932 u66 66),(R u101 Z1898 101),Z2777⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,Z1219,Z2060,Z3200⟩,⟨⟨Z555,Z4143,Z555,Z555⟩,Z1501,(R u101 Z2316 101),Z3564⟩,⟨Z760,Z1642,(R (R Z2461 u44 44) u64 64),Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),(R u101 Z1937 101),Z2829⟩,⟨⟨Z463,(R Z4078 u127 127),Z463,Z463⟩,Z1282,(R (R Z2143 u44 44) u58 58),Z3308⟩,⟨⟨Z606,(R Z4161 u127 127),Z606,Z606⟩,Z1533,Z2348,Z3645⟩,⟨Z786,Z1712,Z2537,Z3895⟩⟩,⟨⟨⟨Z175,(R Z4017 u20 20),Z175,Z175⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨Z492,Z4105,Z492,Z492⟩,(R (R Z1337 u92 92) u122 122),(R Z2217 u123 123),Z3331⟩,⟨Z651,Z1557,Z2373,Z3713⟩,⟨Z809,Z1775,(R u116 Z2626 116),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4033 u20 20) u127 127),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u85 Z1167 85),Z2030,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z519,(R Z4123 u127 127),Z519,Z519⟩,Z1406,Z2261,Z3439⟩,⟨Z709,(R Z1601 u127 127),Z2412,Z3778⟩,⟨Z826,(R u116 Z1854 116),(R u116 Z2690 116),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3968,(R u1 Z36 1),(R u1 Z36 1)⟩,Z970,(R u37 Z1907 37),Z2796⟩,⟨⟨(R u1 Z417 1),(R Z4064 u127 127),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,(R u121 Z2093 121),(R Z3207 u122 122)⟩,⟨⟨Z559,(R Z4147 u127 127),Z559,Z559⟩,Z1511,Z2329,Z3570⟩,⟨Z772,(R Z1653 u92 92),Z2470,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),Z1958,(R Z2858 u127 127)⟩,⟨⟨Z471,Z4086,Z471,Z471⟩,Z1302,Z2158,(R Z3312 u127 127)⟩,⟨⟨(R Z616 u92 92),Z4165,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1539,Z2358,Z3656⟩,⟨Z791,Z1749,(R (R Z2564 u49 49) u52 52),Z3902⟩⟩,⟨⟨⟨Z185,(R Z4021 u20 20),Z185,Z185⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨⟨Z501,Z4110,Z501,Z501⟩,Z1384,(R Z2222 u123 123),Z3351⟩,⟨(R Z665 u69 69),Z1562,Z2379,Z3746⟩,⟨Z813,Z1800,(R u116 Z2677 116),Z3927⟩⟩,⟨⟨⟨Z334,Z4043,Z334,Z334⟩,(R u85 Z1171 85),Z2045,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,(R Z1416 u20 20),Z2266,Z3458⟩,⟨Z719,Z1612,Z2421,Z3810⟩,⟨(R u85 (R u65 Z862 65) 85),(R u116 Z1860 116),(R u116 Z2694 116),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3972,(R u1 Z42 1),(R u1 Z42 1)⟩,Z982,(R u37 Z1912 37),Z2806⟩,⟨⟨(R u65 Z441 65),Z4069,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1231,(R u121 Z2106 121),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z582,Z4151,Z582,Z582⟩,Z1516,Z2335,Z3614⟩,⟨Z776,(R Z1657 u92 92),Z2478,Z3878⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1962 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z475,Z4095,Z475,Z475⟩,(R (R Z1311 u25 25) u58 58),(R Z2168 u122 122),Z3318⟩,⟨Z622,Z1543,Z2365,Z3663⟩,⟨Z795,(R Z1760 u66 66),Z2577,Z3910⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4025 u20 20),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1128,Z2016,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z509 u66 66),Z4114,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1392 u92 92) u123 123),Z2253,Z3378⟩,⟨(R Z670 u69 69),Z1573,Z2388,Z3758⟩,⟨Z817,Z1811,(R u116 Z2681 116),Z3931⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4050,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1197,Z2051,(R Z3155 u127 127)⟩,⟨⟨Z544,(R Z4132 u127 127),Z544,Z544⟩,(R u85 Z1475 85),Z2275,Z3495⟩,⟨Z724,Z1627,Z2435,Z3827⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3978,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u116 Z1025 116),(R u101 Z1933 101),Z2814⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,(R u121 Z1271 121),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3304⟩,⟨⟨(R Z591 u44 44),Z4156,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1527,Z2343,Z3618⟩,⟨Z781,(R u101 (R u65 Z1692 65) 101),Z2485,Z3882⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4012,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1079 21),(R u101 Z1985 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z486,(R Z4101 u127 127),Z486,Z486⟩,Z1319,Z2200,Z3323⟩,⟨Z645,Z1547,Z2369,Z3670⟩,⟨Z805,Z1765,(R Z2592 u122 122),(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z288,(R Z4029 u20 20),Z288,Z288⟩,(R u21 Z1133 21),Z2023,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,Z1398,Z2257,Z3433⟩,⟨Z694,Z1585,Z2392,Z3762⟩,⟨Z821,(R (R Z1839 u44 44) u52 52),(R u116 Z2686 116),Z3937⟩⟩,⟨⟨⟨Z378,Z4054,Z378,Z378⟩,Z1214,Z2055,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,(R u85 Z1490 85),(R u101 Z2304 101),Z3524⟩,⟨Z749,(R Z1631 u64 64),(R Z2457 u44 44),Z3854⟩,⟨Z920,(R u101 Z1892 101),Z2753,Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
