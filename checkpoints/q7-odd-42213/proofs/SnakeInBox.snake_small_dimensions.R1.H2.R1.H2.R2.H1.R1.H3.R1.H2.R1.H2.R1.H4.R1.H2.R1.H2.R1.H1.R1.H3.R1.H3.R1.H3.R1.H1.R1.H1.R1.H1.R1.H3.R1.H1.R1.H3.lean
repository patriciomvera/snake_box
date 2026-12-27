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
private def s2722853 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3473749) (lf 286727) (lf 286727)) (node (lf 1044931881915941000) (lf 138553901154406) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8560262142083443769480) (lf 1071983720075411622)) (node (node (lf 114910844559503) (lf 105562780467216) (lf 114910844559503) (lf 114910844559503)) (lf 132504104607917) (lf 62128917192721) (lf 69826572574799)) (node (node (lf 17044376608787) (lf 10604232734) (lf 17044376608787) (lf 17044376608787)) (lf 33539064504349) (lf 136903762026697) (lf 1135045110511911098)) (node (node (lf 53328528777233) (lf 123158187999296) (lf 53328528777233) (lf 53328528777233)) (lf 106115691323553) (lf 69825498701855) (lf 3277079))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 6241787981) (lf 128108608659625)) (node (node (lf 46731190542357) (lf 11275534360) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674337476644) (lf 132505178546321) (lf 62129722695729)) (node (node (lf 85835946946058649289785356) (lf 16912449571) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557138605) (lf 16846119067) (lf 1153060609606910140)) (node (node (lf 88521223381137) (lf 116561655005256) (lf 88521223381137) (lf 88521223381137)) (lf 46734412161093) (lf 53332555735073) (lf 3522847))) (node (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (lf 3288719375) (lf 15906480269) (lf 136904835670185)) (node (node (lf 17044108140551) (lf 86871887822876) (lf 17044108140551) (lf 17044108140551)) (lf 104465887019174) (lf 990910679573217476) (lf 8892402629997261095088)) (node (node (lf 52231030431771) (lf 16912810108) (lf 52231030431771) (lf 52231030431771)) (lf 69823350956091) (lf 105181121531399715726917660) (lf 1157563659344281824)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 47834058006599) (lf 141302345441441) (lf 3506485))) (node (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 13893165199) (lf 110016824868412175078228012)) (node (node (lf 31338296188949) (lf 138548935098396) (lf 31338296188949) (lf 31338296188949)) (lf 11511308769138242404376) (lf 972895731106496662) (lf 1040471)) (node (node (lf 8191210140077751713934) (lf 12214362166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 105015911309471) (lf 139103053717661) (lf 3449251)) (node (node (lf 127005875314855) (lf 15772418144) (lf 127005875314855) (lf 127005875314855)) (lf 57729259970569) (lf 13134568226422339960868) (lf 3293511)))) (node (node (node (node (lf 1220745) (lf 3178845) (lf 1220745) (lf 1220745)) (node (lf 876591) (lf 16643981419) (lf 876591) (lf 876591)) (lf 745551) (lf 57731273498697)) (node (node (lf 7674638256168252850316) (lf 123154966773776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 114912858284177) (lf 69826438094895)) (node (node (lf 10404369013426366930962) (lf 12885426211) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311925) (lf 123709622395033) (lf 208915598639164)) (node (node (lf 53330676293657) (lf 15772155968) (lf 53330676293657) (lf 53330676293657)) (lf 141300197728433) (lf 123710025195679) (lf 3424537))) (node (node (node (lf 40133852209159) (lf 3506533) (lf 40133852209159) (lf 40133852209159)) (lf 11879686309) (lf 7315497029) (lf 136904835915977)) (node (node (lf 99516339658901) (lf 10201096216) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 14430150867) (lf 13577312605488510795824)) (node (node (lf 103914654638235) (lf 12886278208) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472877) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 123705863938193) (lf 126457259802696) (lf 123705863938193) (lf 123705863938193)) (lf 11953940561512800755778) (lf 12986944728738600452128) (lf 3162411))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 6376005711) (lf 909419)) (node (node (lf 47830433718279) (lf 100066027552796) (lf 47830433718279) (lf 47830433718279)) (lf 855784546461073558) (lf 990910679573102740) (lf 2056419)) (node (node (lf 88521357615255) (lf 109963242962996) (lf 88521357615255) (lf 88521357615255)) (lf 35738356146207) (lf 123709890977949) (lf 1157561459784024256)) (node (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (lf 56629748359175) (lf 9445746397716005126304) (lf 3277119))) (node (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (lf 11215908654132681342992) (lf 1712209) (lf 139104396091597)) (node (node (lf 10330320810210796666888) (lf 100066161770526) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685107379) (lf 119311441764553) (lf 712759)) (node (node (lf 35736342749213) (lf 123157516910646) (lf 35736342749213) (lf 35736342749213)) (lf 860289795624386718) (lf 9298167940976811344028) (lf 3383707)) (node (node (lf 126456052433063) (lf 15033417824) (lf 126456052433063) (lf 126456052433063)) (lf 12101532526851584983048) (lf 1044961022799544484) (lf 3457353)))) (node (node (node (node (lf 1351821) (lf 3211615) (lf 1351821) (lf 1351821)) (node (lf 1532079) (lf 1032299) (lf 1532079) (lf 1532079)) (lf 1695949) (lf 66528037642341)) (node (node (lf 1234000593027235859) (lf 15771762704) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550840499) (lf 123709085556937) (lf 132507191861423)) (node (node (lf 120409073901723) (lf 14362001443) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 9150593986187708924056) (lf 141304224768221)) (node (node (lf 106113677910173) (lf 12885934144) (lf 106113677910173) (lf 106113677910173)) (lf 1153027620231151792) (lf 122610245099679) (lf 3244315))) (node (node (node (lf 10268844169) (lf 3309933) (lf 10268844169) (lf 10268844169)) (lf 11611185293) (lf 14027432133) (lf 132506789388489)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (lf 99517749035156) (lf 1744981) (lf 141303419363537)) (node (node (lf 8117288054694580748428) (lf 14362673238) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905971869) (lf 53332555767885) (lf 141304224751809)) (node (node (lf 123708011454617) (lf 138551887888456) (lf 123708011454617) (lf 123708011454617)) (lf 125908377215173) (lf 123710025179345) (lf 3309867))) (node (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (lf 11745419407) (lf 7449731143) (lf 2056427)) (node (node (lf 118208171548823) (lf 117658213859356) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558553) (lf 119311441748167) (lf 1859763)) (node (node (lf 87421577519247) (lf 125356405981236) (lf 87421577519247) (lf 87421577519247)) (lf 69823216672799) (lf 123709890928845) (lf 3227907)) (node (node (lf 125906229469349) (lf 15772336214) (lf 125906229469349) (lf 125906229469349)) (lf 127007486189767) (lf 128658297356515) (lf 3440961))) (node (node (node (lf 44533509398543) (lf 3506559) (lf 44533509398543) (lf 44533509398543)) (lf 132503030849705) (lf 53331750412305) (lf 139104127393965)) (node (node (lf 119307817394327) (lf 117658348077086) (lf 119307817394327) (lf 119307817394327)) (lf 12819325083) (lf 136904298930391) (lf 140754200363224)) (node (node (lf 53328528793625) (lf 15772074038) (lf 53328528793625) (lf 53328528793625)) (lf 96716463925156082222497824) (lf 53332690034775) (lf 3326217)) (node (node (lf 128104984289447) (lf 131956697071716) (lf 128104984289447) (lf 128104984289447)) (lf 128107668906183) (lf 7449927751) (lf 3195211)))) (node (node (node (node (lf 1613989) (lf 3440993) (lf 1613989) (lf 1613989)) (node (lf 3288703013) (lf 16107159664) (lf 3288703013) (lf 3288703013)) (lf 1925339) (lf 13282196226605860044872)) (node (node (lf 46730922074131) (lf 9664708624) (lf 46730922074131) (lf 46730922074131)) (lf 33538930286629) (lf 123709085556881) (lf 1076488969238724782)) (node (node (lf 119859250970779) (lf 876579) (lf 119859250970779) (lf 119859250970779)) (lf 139101174472891) (lf 6376087579) (lf 141304224653501)) (node (node (lf 123705863954585) (lf 876611) (lf 123705863954585) (lf 123705863954585)) (lf 1153027620096835744) (lf 1004422578034032798) (lf 3440925))) (node (node (node (lf 13490135177) (lf 3309935) (lf 13490135177) (lf 13490135177)) (lf 15906218125) (lf 14832738501) (lf 128108474212521)) (node (node (lf 14295670933) (lf 131951596797976) (lf 14295670933) (lf 14295670933)) (lf 105015642841255) (lf 186922681532436) (lf 141303419347121)) (node (node (lf 8117414157133615890572) (lf 1376363) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401632412) (lf 53332555702301) (lf 141303956250849)) (node (node (lf 8265006124671624773784) (lf 125358553464916) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14295867589) (lf 141302345474265) (lf 3244337))) (node (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (lf 16040452239) (lf 16040730831) (lf 68727060930605)) (node (node (lf 117659959279767) (lf 10469859356) (lf 117659959279767) (lf 117659959279767)) (lf 66524816023605) (lf 119311441649815) (lf 991335)) (node (node (lf 8191075032088930599054) (lf 136351522422836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691405471) (lf 123709890863261) (lf 3318163)) (node (node (lf 15369412773) (lf 14362329174) (lf 15369412773) (lf 15369412773)) (lf 126457663258823) (lf 59930162274341) (lf 3547567))) (node (node (node (lf 82209907356971112272592904) (lf 86871082516496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751766697) (lf 53331750395921) (lf 1957999)) (node (node (lf 972865490711134356) (lf 10604077086) (lf 972865490711134356) (lf 972865490711134356)) (lf 9224227824150620029082) (lf 136903762043033) (lf 140754200363224)) (node (node (lf 18143888220177) (lf 12214845494) (lf 18143888220177) (lf 18143888220177)) (lf 11806208975238511067168) (lf 69825498701911) (lf 3457297)) (node (node (lf 1044931881915957412) (lf 15435915366) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 8560262142083443769540) (lf 1071984270166999238) (lf 3342667))))) (node (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 385069) (lf 15436071014) (lf 385069) (lf 385069)) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 6493974569610265067656) (lf 109960827043856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 32437673631771) (lf 1376291) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 119311307448473) (lf 2072701)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744817) (lf 69825364353055) (lf 3293463))) (node (node (node (lf 4764917767) (lf 3391845) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 7315529805) (lf 136905372803303)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674337476628) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 85837127663781805736280084) (lf 1032227) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557138589) (lf 9224371956933029675162) (lf 1153060609606779068)) (node (node (lf 106113677893785) (lf 117661166649416) (lf 106113677893785) (lf 106113677893785)) (lf 55530505183301) (lf 1585320401457348688) (lf 3178789))) (node (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 8707854109071898083468) (lf 9150666052579048063176)) (node (node (lf 30238650343447) (lf 10469269532) (lf 30238650343447) (lf 30238650343447)) (lf 104465887019158) (lf 990910679573217428) (lf 9445818464107209818288)) (node (node (lf 86441664369572614550798358) (lf 1376382) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211759) (lf 105181121517887267174711324) (lf 1157563659344281792)) (node (node (lf 55528894341157) (lf 136353669906516) (lf 55528894341157) (lf 55528894341157)) (lf 56630151028807) (lf 9445746397716005191888) (lf 3522869))) (node (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605713) (lf 16040845519) (lf 139104396091621)) (node (node (lf 31337759285257) (lf 10470015004) (lf 31337759285257) (lf 31337759285257)) (lf 11511308769138242387992) (lf 999917878962077846) (lf 1040439)) (node (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (lf 105015642808479) (lf 139103053652125) (lf 3482023)) (node (node (lf 127005875364007) (lf 131956428636256) (lf 127005875364007) (lf 127005875364007)) (lf 57729796874249) (lf 130307497435301) (lf 3375433)))) (node (node (node (node (lf 1351817) (lf 3277149) (lf 1351817) (lf 1351817)) (node (lf 10994736881380318609442) (lf 16644923512) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 876623) (lf 66528037642343)) (node (node (lf 7674638256168252850312) (lf 125353990062096) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320616) (lf 132506252353743) (lf 110620845065368920025317422)) (node (node (lf 10404369013426501148690) (lf 548899) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311917) (lf 136904298930329) (lf 1711436585126035516)) (node (node (lf 53330676293649) (lf 131954281152576) (lf 53330676293649) (lf 53330676293649)) (lf 141300197728417) (lf 123710025162959) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3539301) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 5167947789) (lf 136904835915945)) (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (lf 103915996881045) (lf 14698586323) (lf 13577312605488242360368)) (node (node (lf 121506840682637) (lf 1376323) (lf 121506840682637) (lf 121506840682637)) (lf 139101174472861) (lf 53332555816989) (lf 1720444884026638398)) (node (node (lf 123708011454621) (lf 13422649416) (lf 123708011454621) (lf 123708011454621)) (lf 117111747322053) (lf 1585320401457250336) (lf 3195179))) (node (node (node (lf 1207006484530069517) (lf 3252619) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 11879702671) (lf 7449747535) (lf 1941739)) (node (node (lf 47832447000599) (lf 105563585773596) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558581) (lf 1761367) (lf 2056403)) (node (node (lf 88521357615247) (lf 116560312827956) (lf 88521357615247) (lf 88521357615247)) (lf 69823350956079) (lf 139103053766869) (lf 3162371)) (node (node (lf 11611218085) (lf 125358687682646) (lf 11611218085) (lf 11611218085)) (lf 98531217785703672605851654) (lf 9445746397715736690848) (lf 3350935))) (node (node (node (lf 113260302041231) (lf 3383707) (lf 113260302041231) (lf 113260302041231)) (lf 11216124826914795126800) (lf 53331750412361) (lf 139104396091565)) (node (node (lf 10330428900450345598996) (lf 105563719991326) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12685107355) (lf 136903762043093) (lf 2039929)) (node (node (lf 53328528793629) (lf 125356540198966) (lf 53328528793629) (lf 53328528793629)) (lf 1581121) (lf 9298167940976811278492) (lf 3178761)) (node (node (lf 97318121824421) (lf 126459138850916) (lf 97318121824421) (lf 97318121824421)) (lf 12101532530700077023240) (lf 1062975421309026468) (lf 3490121)))) (node (node (node (node (lf 1613965) (lf 3318163) (lf 1613965) (lf 1613965)) (node (lf 1925307) (lf 1925246) (lf 1925307) (lf 1925307)) (lf 1794253) (lf 62129454227529)) (node (node (lf 1220629) (lf 131951059927056) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 132505178579145) (lf 131407143362735)) (node (node (lf 102265185861787) (lf 15033172003) (lf 102265185861787) (lf 102265185861787)) (lf 68723570810909) (lf 1794139) (lf 141304224768189)) (node (node (lf 123705863954589) (lf 13422362691) (lf 123705863954589) (lf 123705863954589)) (lf 1153027620231151776) (lf 122609976598687) (lf 3277083))) (node (node (node (lf 11342585993) (lf 3342701) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 14832771277) (lf 132506789388457)) (node (node (lf 12147990677) (lf 125354526933016) (lf 12147990677) (lf 12147990677)) (lf 846776247694688404) (lf 51132995510293) (lf 141303419363505)) (node (node (lf 8117414157133615939732) (lf 15033761888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905906333) (lf 68725987057749) (lf 141304224686305)) (node (node (lf 123708011454609) (lf 13422805064) (lf 123708011454609) (lf 123708011454609)) (lf 14295834821) (lf 123710025179297) (lf 3326251))) (node (node (node (lf 13758505101) (lf 3473785) (lf 13758505101) (lf 13758505101)) (lf 16040452263) (lf 7449862223) (lf 1941613)) (node (node (lf 118209782161559) (lf 123155772080156) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 119311441748119) (lf 1728691)) (node (node (lf 105014032031895) (lf 126455917625396) (lf 105014032031895) (lf 105014032031895)) (lf 69823216607263) (lf 139103322218709) (lf 3252619)) (node (node (lf 15369314469) (lf 131955757547606) (lf 15369314469) (lf 15369314469)) (lf 127008023060679) (lf 1876069) (lf 3473729))) (node (node (node (lf 26939175837705) (lf 3539327) (lf 26939175837705) (lf 26939175837705)) (lf 106114751783057) (lf 53331750395977) (lf 8855504637150434525356)) (node (node (lf 119307280507017) (lf 123155906297886) (lf 119307280507017) (lf 119307280507017)) (lf 16845889723) (lf 123709622509721) (lf 17181909224)) (node (node (lf 35736342749201) (lf 131953610063926) (lf 35736342749201) (lf 35736342749201)) (lf 11806208975238779568176) (lf 69825498701915) (lf 3178765)) (node (node (lf 128104447402121) (lf 136354743648356) (lf 128104447402121) (lf 128104447402121)) (lf 119310502125705) (lf 128108608413863) (lf 3244363)))) (node (node (node (node (lf 882795696851353736) (lf 3473761) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 4094042157) (lf 138555109113976) (lf 4094042157) (lf 4094042157)) (lf 128657491869900) (lf 132506789404901)) (node (node (lf 29139004465171) (lf 85772107743256) (lf 29139004465171) (lf 29139004465171)) (lf 33538930286613) (lf 132505178579089) (lf 1974385)) (node (node (lf 1286173) (lf 1925155) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 14967087323) (lf 141304224522429)) (node (node (lf 106113677910161) (lf 16107044931) (lf 106113677910161) (lf 106113677910161)) (lf 565315) (lf 1843297) (lf 3490077))) (node (node (node (lf 13490266249) (lf 3342703) (lf 13490266249) (lf 13490266249)) (lf 8707709976289488437388) (lf 15906480325) (lf 136905372803273)) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (lf 105015642841239) (lf 1531274456545656852) (lf 141303419314385)) (node (node (lf 1302559) (lf 1925288) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 68725987057693) (lf 141303956250817)) (node (node (lf 8265006124671624773776) (lf 126458065109076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 15369609413) (lf 123709890961569) (lf 3391797))) (node (node (node (lf 11611119757) (lf 3219847) (lf 11611119757) (lf 11611119757)) (lf 8781505959783715618958) (lf 14027448463) (lf 68726792429645)) (node (node (lf 1253401) (lf 15771861020) (lf 1253401) (lf 1253401)) (lf 66524279119897) (lf 122609976533143) (lf 991319)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 139103322218653) (lf 3326211)) (node (node (lf 1026919682631073957) (lf 125359358771296) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 126458200178887) (lf 1603340847951945796) (lf 3227973))) (node (node (node (lf 82209907429036952849072136) (lf 11275468816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318390276241) (lf 62128917192777) (lf 69826572574823)) (node (node (lf 972861642219094152) (lf 131951999451166) (lf 972861642219094152) (lf 972861642219094152)) (lf 1548349) (lf 123709622493385) (lf 16980599003)) (node (node (lf 35736342732825) (lf 109964048269376) (lf 35736342732825) (lf 35736342732825)) (lf 11806208974138999439392) (lf 53332690001951) (lf 3522833)) (node (node (lf 8560081976655523119240) (lf 15772467302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7969930299079227113608) (lf 1071984270166999206) (lf 3178833))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3539285) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 483373) (lf 16107044971) (lf 483373) (lf 483373)) (lf 647245) (lf 62129454243941)) (node (node (lf 7674566190327676371080) (lf 116557896908816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 123709085573321) (lf 69826438291535)) (node (node (lf 50029859676187) (lf 12080021539) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977645) (lf 136903762026649) (lf 208915598770268)) (node (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (lf 141300197744801) (lf 105785658223678075989245982) (lf 3375385))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 5436448781) (lf 132506789404873)) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (lf 1387139475112755220) (lf 8855446076609906966728) (lf 13577312605488510992464)) (node (node (lf 85837127663781805736230924) (lf 12080971828) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139101174472885) (lf 1810525) (lf 1139548160517701820)) (node (node (lf 123705863938201) (lf 123158724870216) (lf 123705863938201) (lf 123705863938201)) (lf 55531042054213) (lf 12986944728738600452128) (lf 3227941))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 1695823) (lf 9150666052578913616040)) (node (node (lf 47830836387863) (lf 11275567132) (lf 47830836387863) (lf 47830836387863)) (lf 100617260679318) (lf 972894631594852500) (lf 9445818464106941382832)) (node (node (lf 86441664369572614550798350) (lf 100067638165556) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356211743) (lf 123709890978005) (lf 1157563659344150720)) (node (node (lf 1315079681447600162) (lf 138552693194836) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 56630687899719) (lf 8302034753247350751392) (lf 3211577))) (node (node (node (lf 96217938927759) (lf 3506557) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446957) (lf 16040714383) (lf 132507057823949)) (node (node (lf 31338296188937) (lf 11275583518) (lf 31338296188937) (lf 31338296188937)) (lf 4228341787) (lf 999917328870719638) (lf 843863)) (node (node (lf 18144022470681) (lf 116560447045686) (lf 18144022470681) (lf 18144022470681)) (lf 864796144299327662) (lf 9298167940976811344076) (lf 3514795)) (node (node (lf 100067236446375) (lf 136354475212896) (lf 100067236446375) (lf 100067236446375)) (lf 12101532530700077023300) (lf 1062977070778040516) (lf 3408201)))) (node (node (node (node (lf 1613961) (lf 3293533) (lf 1613961) (lf 1613961)) (node (lf 1433773) (lf 16912449643) (lf 1433773) (lf 1433773)) (lf 876635) (lf 62129454243913)) (node (node (lf 7674638256168252833928) (lf 126453501706256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 123709085573265) (lf 132507192058063)) (node (node (lf 102815008792731) (lf 13422362659) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 136903761928345) (lf 1711436585126035516)) (node (node (lf 88521357631641) (lf 136352327729216) (lf 88521357631641) (lf 88521357631641)) (lf 141300197630113) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 1188963496839159814) (lf 3342697) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 15906250925) (lf 7315628109) (lf 128108608430249)) (node (node (lf 12147957909) (lf 116558433779736) (lf 12147957909) (lf 12147957909)) (lf 103366241173668) (lf 14698602707) (lf 13577312604388730732592)) (node (node (lf 121508719763613) (lf 13423149128) (lf 121508719763613) (lf 121508719763613)) (lf 103915996946589) (lf 68725718605909) (lf 141304224751857)) (node (node (lf 106113677861009) (lf 131954818023496) (lf 106113677861009) (lf 106113677861009)) (lf 125907840344261) (lf 1585320401323032608) (lf 3244331))) (node (node (node (lf 1207006484530167821) (lf 3408249) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 16040468655) (lf 5436465167) (lf 1958123)) (node (node (lf 84023517546408279781031942) (lf 109961632350236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772813337) (lf 6376054807) (lf 2056371)) (node (node (lf 105014166282391) (lf 117659824472116) (lf 105014166282391) (lf 105014166282391)) (lf 69823350956063) (lf 121510733455517) (lf 3187075)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 98531217821735768159698950) (lf 9445746396616225063072) (lf 3375425))) (node (node (node (lf 113261375783055) (lf 3408255) (lf 113261375783055) (lf 113261375783055)) (lf 106114751783081) (lf 62127843434569) (lf 139104127590605)) (node (node (lf 10330428900450345598984) (lf 109961766567966) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16845873339) (lf 119311441764505) (lf 206716307046456)) (node (node (lf 18144022437905) (lf 126456051843126) (lf 18144022437905) (lf 18144022437905)) (lf 35738356228129) (lf 9298167940976408625308) (lf 3211529)) (node (node (lf 128104447402149) (lf 15301697636) (lf 128104447402149) (lf 128104447402149)) (lf 12101532530700077006856) (lf 1062977070777794724) (lf 3539273)))) (node (node (node (node (lf 1351829) (lf 3375457) (lf 1351829) (lf 1351829)) (node (lf 128655344124076) (lf 136355548954736) (lf 128655344124076) (lf 128655344124076)) (lf 1794255) (lf 66527500738633)) (node (node (lf 15944596496403) (lf 136349106503696) (lf 15944596496403) (lf 15944596496403)) (lf 102266796671155) (lf 114912724066449) (lf 1080995317913796814)) (node (node (lf 119857371906203) (lf 15301640227) (lf 119857371906203) (lf 119857371906203)) (lf 106115557187765) (lf 6376104027) (lf 139105067180253)) (node (node (lf 88521357598865) (lf 14362001475) (lf 88521357598865) (lf 88521357598865)) (lf 9445602264933595480224) (lf 1008928926708973774) (lf 3326235))) (node (node (node (lf 13490069641) (lf 3211631) (lf 13490069641) (lf 13490069641)) (lf 12684992653) (lf 15906513101) (lf 136904835899593)) (node (node (lf 14295474325) (lf 126454038577176) (lf 14295474325) (lf 14295474325)) (lf 103366241058964) (lf 186923151433796) (lf 132507057856721)) (node (node (lf 8117414157133615939724) (lf 15302197348) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7084401006900703232156) (lf 53332555767837) (lf 141304224686273)) (node (node (lf 7084274890716363292816) (lf 117661971955796) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 15369576645) (lf 123710025113761) (lf 3178801))) (node (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 14027448519) (lf 68727060930661)) (node (node (lf 118209782210711) (lf 125354795368476) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136281) (lf 122610110881991) (lf 137454121795762)) (node (node (lf 105014031999119) (lf 12080472116) (lf 105014031999119) (lf 105014031999119)) (lf 96114251522628260181950494) (lf 123709890928797) (lf 3260675)) (node (node (lf 12148121765) (lf 136353804124246) (lf 12148121765) (lf 12148121765)) (lf 127008023109831) (lf 59930430971941) (lf 3506497))) (node (node (node (lf 44533509398541) (lf 83572547584016) (lf 44533509398541) (lf 44533509398541)) (lf 132504104607919) (lf 62127843418185) (lf 9298240007368015970476)) (node (node (lf 720660063086346376) (lf 125354929586206) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824091) (lf 136903762043081) (lf 17181909208)) (node (node (lf 53328528793617) (lf 136351656640566) (lf 53328528793617) (lf 53328528793617)) (lf 11806208975238779568160) (lf 53332690034719) (lf 3244301)) (node (node (lf 128104984289445) (lf 138553766936676) (lf 128104984289445) (lf 128104984289445)) (lf 128106595147913) (lf 127008828350631) (lf 3260747)))) (node (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 3288702989) (lf 16644030584) (lf 3288702989) (lf 3288702989)) (lf 1679437) (lf 136904835916005)) (node (node (lf 46732801122323) (lf 86871619387416) (lf 46732801122323) (lf 46732801122323)) (lf 31339638464533) (lf 132506252353737) (lf 62129856946257)) (node (node (lf 51129237069845) (lf 16107044899) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021045) (lf 14832853147) (lf 139104127525053)) (node (node (lf 123705863954577) (lf 16643981379) (lf 123705863954577) (lf 123705863954577)) (lf 581699) (lf 53332690051153) (lf 3522845))) (node (node (node (lf 92919001391241) (lf 3375473) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 15906611405) (lf 136905372803241)) (node (node (lf 17044108140563) (lf 138548666662936) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 1531274456545656852) (lf 9445818464107210014928)) (node (node (lf 34636696870935) (lf 16107503728) (lf 34636696870935) (lf 34636696870935)) (lf 35738356244535) (lf 68725718556749) (lf 141303956119745)) (node (node (lf 8265006124671490523280) (lf 14227955796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 15369674949) (lf 141302345474209) (lf 3424565))) (node (node (node (lf 13758603405) (lf 3391869) (lf 13758603405) (lf 13758603405)) (lf 1450033) (lf 14966972615) (lf 110016382146554406048989228)) (node (node (lf 31338296188951) (lf 131951865233436) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023577) (lf 999917878962176198) (lf 991287)) (node (node (lf 8191210140627843104910) (lf 12080627764) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691372703) (lf 139103053717709) (lf 3350935)) (node (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 1646665) (lf 1603340847951945764) (lf 3211591))) (node (node (node (lf 88520417992841) (lf 98965710602256) (lf 88520417992841) (lf 88520417992841)) (lf 132503030833321) (lf 53331750363153) (lf 62129856897103)) (node (node (lf 972865490711134344) (lf 136350046027806) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738222026805) (lf 136904298930389) (lf 16980598971)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 106115691421857) (lf 69825498701903) (lf 3358995)) (node (node (lf 1044928033423917192) (lf 131956831289446) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8560226109437932765320) (lf 1044962122311188646) (lf 3391829))))) (node (node (node (node (node (lf 1155209) (lf 3359063) (lf 1155209) (lf 1155209)) (node (lf 483375) (lf 16108052592) (lf 483375) (lf 483375)) (lf 876621) (lf 66527500755045)) (node (node (lf 7674638247921714299016) (lf 117657408552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 50031738724379) (lf 12214255651) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977629) (lf 136904298930377) (lf 208915598770236)) (node (node (lf 53328528744465) (lf 12885778496) (lf 53328528744465) (lf 53328528744465)) (lf 106115557105825) (lf 123710025195735) (lf 3408153))) (node (node (node (lf 13745036271623) (lf 3457381) (lf 13745036271623) (lf 13745036271623)) (lf 7315234829) (lf 6241755205) (lf 132506789404841)) (node (node (lf 10537345173) (lf 105563317338136) (lf 10537345173) (lf 10537345173)) (lf 1387141674136010772) (lf 8855378520966094717072) (lf 13577312605488510992432)) (node (node (lf 88521223397525) (lf 12215189558) (lf 88521223397525) (lf 88521223397525)) (lf 106115557073053) (lf 53332555817045) (lf 1153060608667254972)) (node (node (lf 106113677893777) (lf 125357748158536) (lf 106113677893777) (lf 106113677893777)) (lf 55531042086981) (lf 1585320401457348640) (lf 3309861))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 5436465223) (lf 893035)) (node (node (lf 30238247673863) (lf 98966515908636) (lf 30238247673863) (lf 30238247673863)) (lf 104465886920854) (lf 990909030104334484) (lf 9445818463007429755056)) (node (node (lf 86441664369572614550765582) (lf 105565196386356) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823350956087) (lf 139103322218715) (lf 1157563658807279808)) (node (node (lf 1315106069726666786) (lf 14228111444) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 47833655336967) (lf 9445746397716005191840) (lf 3326265))) (node (node (node (lf 113810124972175) (lf 3539325) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 8781650092566125265038) (lf 132507057823917)) (node (node (lf 84626873552489231146975240) (lf 98966650126366) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12819341499) (lf 123709622509781) (lf 843831)) (node (node (lf 18144022470673) (lf 117659958689846) (lf 18144022470673) (lf 18144022470673)) (lf 864796144299262110) (lf 8265136760400524181660) (lf 3547567)) (node (node (lf 126455515512999) (lf 138553498501216) (lf 126455515512999) (lf 126455515512999)) (lf 12101424440460528091144) (lf 1062977070778040484) (lf 3424585)))) (node (node (node (node (lf 1220749) (lf 3342685) (lf 1220749) (lf 1220749)) (node (lf 1532077) (lf 16913358972) (lf 1532077) (lf 1532077)) (lf 12175328519692063703106) (lf 66527500755017)) (node (node (lf 1812127763) (lf 9664552976) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 132505178595473) (lf 132507192058031)) (node (node (lf 120407194837147) (lf 14227767331) (lf 120407194837147) (lf 120407194837147)) (lf 33538661785629) (lf 8265118743802991411352) (lf 141304224768237)) (node (node (lf 88521357631633) (lf 138551351017536) (lf 88521357631633) (lf 88521357631633)) (lf 869299194305052832) (lf 123710025097375) (lf 3522841))) (node (node (node (lf 1188989885118226438) (lf 3178861) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 12684992677) (lf 7315496973) (lf 136905372803301)) (node (node (lf 14295441557) (lf 117657945423896) (lf 14295441557) (lf 14295441557)) (lf 103366241173652) (lf 119861130461395) (lf 141303419363565)) (node (node (lf 6936696433977169445004) (lf 14228455508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971885) (lf 51133398294557) (lf 141304224751841)) (node (node (lf 123705863905425) (lf 136352864600136) (lf 123705863905425) (lf 123705863905425)) (lf 13758963909) (lf 123710025212065) (lf 3260715))) (node (node (node (lf 10537279629) (lf 3424633) (lf 10537279629) (lf 10537279629)) (lf 12819226791) (lf 6375989319) (lf 1925347)) (node (node (lf 100615985504407) (lf 116558702215196) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136309) (lf 1540282755446259734) (lf 1859795)) (node (node (lf 122608365609119) (lf 123157382692916) (lf 122608365609119) (lf 122608365609119)) (lf 69823216705567) (lf 139103053766813) (lf 3195139)) (node (node (lf 12148088997) (lf 14362173526) (lf 12148088997) (lf 12148088997)) (lf 118211393167559) (lf 15504023779) (lf 3408193))) (node (node (node (lf 113261375897743) (lf 3441023) (lf 113261375897743) (lf 113261375897743)) (lf 97318524493969) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 10330428900450345582600) (lf 116558836432926) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819325107) (lf 123709622509769) (lf 141303956185305)) (node (node (lf 35736342749209) (lf 12214689846) (lf 35736342749209) (lf 35736342749209)) (lf 35738221944865) (lf 1826911) (lf 3293449)) (node (node (lf 97318121824393) (lf 15772450916) (lf 97318121824393) (lf 97318121824393)) (lf 114912455614601) (lf 1892455) (lf 3162443)))) (node (node (node (node (lf 1613973) (lf 3408225) (lf 1613973) (lf 1613973)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (lf 1925327) (lf 66528037642313)) (node (node (lf 29138736029715) (lf 138548129792016) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 132506252353741) (lf 1080995317913600174)) (node (node (lf 119859250954395) (lf 15435874339) (lf 119859250954395) (lf 119859250954395)) (lf 106115557187741) (lf 6241869851) (lf 141304224653533)) (node (node (lf 106113677910169) (lf 15435874371) (lf 106113677910169) (lf 106113677910169)) (lf 1153027620231053472) (lf 1008928926708908190) (lf 3391773))) (node (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (lf 15906349229) (lf 14027432077) (lf 136904835899561)) (node (node (lf 117110136348821) (lf 10201423896) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 186923151433748) (lf 141303419347153)) (node (node (lf 8117414155484147122316) (lf 15436415078) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808194401697964) (lf 68725987057741) (lf 141304224555201)) (node (node (lf 8264866511433774596240) (lf 123159530176596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377247941) (lf 141302345490593) (lf 3211569))) (node (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 14966989007) (lf 62129722662989)) (node (node (lf 117658348617879) (lf 126454307012636) (lf 117658348617879) (lf 117658348617879)) (lf 35737953542169) (lf 122610110881943) (lf 1040505)) (node (node (lf 7010483411371519295630) (lf 131953475846196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115691405495) (lf 139103322218701) (lf 3293443)) (node (node (lf 15369347237) (lf 138552827412566) (lf 15369347237) (lf 15369347237)) (lf 117661570236615) (lf 57731139018789) (lf 3522881))) (node (node (node (lf 44533509398537) (lf 85771570872336) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849681) (lf 62128917192781) (lf 9298226494919463764140)) (node (node (lf 7969714099905612644488) (lf 126454441230366) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16845856923) (lf 119311441666201) (lf 16712007896)) (node (node (lf 53330676293663) (lf 138550679928886) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779502624) (lf 53332690001999) (lf 3293453)) (node (node (lf 792726454291169416) (lf 15301853284) (lf 792726454291169416) (lf 792726454291169416)) (lf 119310502109321) (lf 131407143297191) (lf 3293515)))) (node (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 7315267629) (lf 16912466044) (lf 7315267629) (lf 7315267629)) (lf 5436448837) (lf 128108608659657)) (node (node (lf 29139004497941) (lf 10200834072) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 123709085524113) (lf 62129856913489)) (node (node (lf 33537050976269) (lf 16643981347) (lf 33537050976269) (lf 33537050976269)) (lf 139100906021021) (lf 14967070875) (lf 1153060609606910172)) (node (node (lf 123708011454623) (lf 1032259) (lf 123708011454623) (lf 123708011454623)) (lf 1613893) (lf 53332690051105) (lf 3359007))) (node (node (node (lf 110511187435657) (lf 3408241) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 14832738445) (lf 132506789159081)) (node (node (lf 30238247673875) (lf 10201579544) (lf 30238247673875) (lf 30238247673875)) (lf 105015642742935) (lf 121510599237781) (lf 9445818464107210014896)) (node (node (lf 52228882915351) (lf 16644374648) (lf 52228882915351) (lf 52228882915351)) (lf 35738356244511) (lf 68725718556701) (lf 141303419248833)) (node (node (lf 303139) (lf 15772319828) (lf 303139) (lf 303139)) (lf 1630279) (lf 141302345441489) (lf 3473717))) (node (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 16040714439) (lf 110016824881924623630434348)) (node (node (lf 31337759301641) (lf 136349911810076) (lf 31337759301641) (lf 31337759301641)) (lf 11511308769138242404404) (lf 999917878962176150) (lf 1040487)) (node (node (lf 8191210140627843072142) (lf 105565330604086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691307167) (lf 121510330736797) (lf 3416479)) (node (node (lf 127005338443943) (lf 15033262176) (lf 127005338443943) (lf 127005338443943)) (lf 44535120437257) (lf 1603338648727093284) (lf 3227975))) (node (node (node (lf 97317584773263) (lf 100065222246416) (lf 97317584773263) (lf 97317584773263)) (lf 106114751766673) (lf 62127843385361) (lf 62129856897071)) (node (node (lf 972865490711117960) (lf 138549069316126) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723839311931) (lf 123709622493337) (lf 16846119099)) (node (node (lf 35736342732817) (lf 117660629778496) (lf 35736342732817) (lf 35736342732817)) (lf 141300197744829) (lf 53332689936415) (lf 3227927)) (node (node (lf 1044931881915957384) (lf 136354877866086) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8560262138234951729288) (lf 1071984270166769830) (lf 3424597))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28860b4834506e9 0x237a511c2d3124d 0xbec18387250ac2 0x1e244288818944b) (w 0x75419682b4944f 0xa3c1614a298166 0x28b60e782b49457 0x21843824a2f8166)) (q (w 0x17844128a318ec2 0x28ce32a83a50c26 0x20fc51ac85f1045 0x1da440384ce946f) (w 0xa8a3b4c0ed0f0a 0xc8c1574a398146 0x28f643588069477 0x205c51fc85f10b9))) (q (q (w 0x169c521c7051483 0x291e12c806c948b 0x130a524c6d10bf5 0x12ac525c4c1002e) (w 0x49e0938112949b 0x4c409c82eb0231 0x29464358868949f 0x294e2c583cf09c5)) (q (w 0x39e0bd80a101cd 0x295605c83b30989 0x1c1452bca3f107d 0x27c1514a598d4a) (w 0x45a52ec30714b7 0x1cbc4c04a5f8526 0xd7c10a4a618e62 0x65c07e435986b2)))) (q (q (q (w 0x2524280894a86bf 0x14044be4a6392b2 0x1e5a532c98d12f6 0x2c4261479790be) (w 0x23f40cf898c94cf 0x21443cc4a6993ca 0x217c3e747998f7a 0x287c398899094d7)) (q (w 0x29be42d87f094db 0x21a4538c86b1029 0x21443de4a738b56 0x1d9440e85aa8f7b) (w 0x287253bc7d514eb 0x190437c4a7994da 0x29f642f87fc94f7 0x18e42f24a7f902e))) (q (q (w 0x29c653888069503 0x1ff43af88170b59 0x2a160f085fc9507 0x22bc45588a107a6) (w 0x2072543c8a5116a 0x2a2e3ea8a89903e 0xdc4546ca6b0f75 0x21c454485a8951f)) (q (w 0x2a4e3dd82a49523 0x18b45434a958ebe 0x2a1e45a88ab1142 0x1ffa54bc3d309c1) (w 0x163426f4a9990a2 0x2a7642f88169537 0x1f3254fc3ab0981 0x18ec37c4aa190d6))))) (q (q (q (q (w 0x2a9613c82149547 0x2a9e49780b11249 0x1bda41ec86b1079 0x1d643c14aa98c82) (w 0x1e0e36687208eb3 0x1fda3cdc7650f35 0x82c20787b11026 0x2ab619287229557)) (q (w 0x1ece105875d0f65 0x2abe2d58a7f0971 0x2ac63dd885f1099 0x2872559c4a90985) (w 0x1bf410a4ab58dc2 0x1dfe425877e956f 0x106a55cc5610985 0x239255dc54d0abe))) (q (q (w 0xa3c1574abd831a 0xffc2188400957f 0x2b0e11482149583 0x1c9a562c85f0f75) (w 0x2b262b18ac78cd2 0x200c565c81f0f81 0x2b3e25c82a5159b 0x14344ea4ad18596)) (q (w 0x13e44d14ad389ee 0x200256acad3135e 0x12e456bc827108a 0x7842ff4ad98bbe) (w 0x2b7619882ae95b7 0x12e256fc1dd058d 0x21a2570c75f0ffa 0x2a0c25e4aa19542)))) (q (q (q (w 0x200e40f880295c7 0x1c9a2dbc5b70e45 0x21444274ae58ca6 0x1634271484f8fa2) (w 0x2ba636982c495cf 0x170a575c6fb0a45 0x153c20d4aed8aae 0x1ec63d8820a95df)) (q (w 0x1b1241ec83d10d1 0x2a407f48698e7e 0xa3c56e4af18346 0x2abe2c08aae95bb) (w 0x2182579c6e31365 0x2bd615187bd8f7a 0x14ec1898af78e12 0x2aec5254af9813e))) (q (q (w 0x2bee42888609577 0xaa457ec7bd0e11 0x2c0629d870895ff 0x157c1d580b50991) (w 0x2c0e55d84ab0836 0x24c2582ca8d0545 0x20fc3564b0783c2 0x2c2e535885c9613)) (q (w 0x29c07f4b0d86ea 0x2c460f0892e961f 0x1652589c43b0ce9 0x57c0ab845d0a3e) (w 0x1b5438884c282af 0x16561d885e88a3f 0x1bda58ac6ff0da9 0x1b8445f4b178a02)))))) (q (q (q (q (q (w 0x2c6e2f98b169633 0x227258ec5f30ded 0x12a455d4b1f82ee 0x14942604abb87ae) (w 0x2c8e1a683789643 0x21443f34b2582ee 0xfac594c819164f 0x19d2596c5ab1657)) (q (w 0x2cbe2f285e90466 0x19d411682330401 0xc7419782149663 0x2cce37088ae863b) (w 0x1c2259aca430b45 0x2ce62d68b379482 0x1fca59dc3bd165d 0x208c2ed4b3d9096))) (q (q (w 0xf943f28b3f8ebe 0x2d0e14782b09683 0x2d163fe885f0fc9 0x143c37b4b4787ca) (w 0x2d2e53f84b49693 0x153c2914b4d8b5a 0x1b8c4524b4f821e 0x22fc45081e116a3)) (q (w 0x2d56148821496a7 0x17925abc66d0bc9 0x8525acc66d0776 0x2bba5adc31f0666) (w 0x5c2214aef8ac6 0x43420d82150ce2 0x2d6c09c8135021e 0x8ea5aec04f15de)))) (q (q (q (w 0x1bf410a8b5f802a 0x10dc04087250272 0x2d6c5ae84a5086a 0x2bbc128806d00de) (w 0x56417883648103 0x1d743ad415982be 0x1dcc42c87ee86cb 0x1ae4589475b881e)) (q (w 0x179c10085e9045a 0x74c2f4475d83a2 0xab2589cb310876 0x85414886d505da) (w 0x12d25aec20104fa 0x8525b0c75f0ffa 0xac41578361045e 0x8525b1c28f1456))) (q (q (w 0x2cc56e4b658526 0x2da637d86d496cf 0x2dae29a80a5096d 0x1bf420d86710429) (w 0x2d6c39387230df6 0x2a743dd4b6d95de 0x2dbe23d85aa953b 0x1c145b8ca410b59)) (q (w 0x2dd61ab839296e7 0x25325bbc5f30de5 0x25ea5bcc9450dd2 0x169a5bdc983074a) (w 0x2a741514b7d94fe 0x25ac32a8972953b 0x2c36586870896ff 0xa8c5c0ca8d06e9))))) (q (q (q (q (w 0x2e1605184b69707 0x169a5c3c47b0b59 0x13ac3784b37966e 0x2e2e58587069713) (w 0x25ca5c6c6e11285 0x1b8c4934b8f8dc6 0x1fae40f87ea9723 0x1b845c9c6e912f1)) (q (w 0x1e3e3b3878e972b 0xc9c1ac4b9781de 0x2e660c88399072e 0x25725cdc4810b55) (w 0xe9425a4b9d8dc6 0x2e863718944973f 0x21825d1c0a1118d 0x1c1425e8ba59532))) (q (q (w 0x17a4329839f174f 0x21843844ba98bce 0x2bf451c4bab8ec2 0x200c25b4bad8612) (w 0x2ec63848baf90ca 0x2ece05185330612 0x1d463a987510009 0x1d4e25e8b4507cd)) (q (w 0x2d1612782470721 0x2ed62f386530e09 0x1c225dbc10d02b5 0x1b844a64bb985f6) (w 0x2ef637489d89777 0x179a5dfc6e312c5 0x12b458a4bc18032 0x199c33282150836)))) (q (q (q (w 0xe944a84b158c96 0xc2457b4bc39292 0x11a432986c0978b 0x21845e3c5ad0e0a) (w 0x1ffc3af8761102e 0x258a5e4c5330ffa 0x24b25e5c96b074a 0x174c1d28bcb03c2)) (q (w 0x1fbc3a6882f0cba 0x10a42b9857d081e 0x1c142d3830b0c8e 0x1d9442e881d0e12) (w 0xde43e787d50ebe 0x2f1a5e6c39b0a66 0x1d7c3b2885d103a 0x1d9629987cf0faa))) (q (q (w 0xabc40ec0150559 0x2f2c5e7c28f178f 0x7844924bd19786 0x17a40ec8bd3928a) (w 0x1d941ba82fb17a2 0x6243718bcd04ba 0x1c0c1b587470d36 0x14cc5d6839f0b36)) (q (w 0x78c5b282c28ecb 0x25140e88926979b 0x192c26c8bcd17a3 0x179433386f70bd2) (w 0x2f561cf85f50be6 0x2f2c51584d90ded 0xcec1a38bd51786 0x17dc2f98bad0eca))))))) (q (q (q (q (q (q (w 0x1d1c29983d30bea 0x1d962cd870306d6 0x2f5649683a51269 0x2c525ebcbcb03c2) (w 0x199c0f18bcd0572 0x13645e88bd98c96 0x2f5c2f286f70bd2 0xe7c3b282d705a2)) (q (w 0xf541e985f50be6 0x166c381836b0e8e 0xa4405189448ecb 0x2c545e48215097a) (w 0x25c429986b90cce 0x2f065e085e4962b 0x17cc49381df162a 0x1b8c1ea85f50bee))) (q (q (w 0x1c0c1b587470312 0x2f645e04b158b36 0x17cc37b84d9162a 0xdac3a383d50bea) (w 0x2c563b2859b0e06 0x1c2417d8abf1249 0x16b440b875f10ba 0x1b0425e84690146)) (q (w 0x8525e8c5331792 0x1b54515865105e6 0x12f20edc1db051e 0x14cc5e48bd10126) (w 0x76e11481da97a3 0x21f25ecc28f0559 0x1c24184894908fa 0x12f43ff876110c2)))) (q (q (q (w 0x24925edc53315c6 0x2f645ed8bdd8146 0x2f6e0c482830456 0x2f3414982f30da9) (w 0x24ec179c1e3042a 0x13445e881db17b6 0x17d42fb85f309b2 0x78c0f0818907a6)) (q (w 0x28c16b8bc483b7 0x14cc5edc92517a3 0x2f7c0f08ba097bf 0x2f4a5efc53317a2) (w 0x7bc5ae4bd385a2 0xbec51741ef83d6 0x205c3af885d0e12 0x11a405085ad1192))) (q (q (w 0x7bc5e486c1097a 0x77c371853312e2 0x2f2425a41ef8312 0x7bc0f2824716bb) (w 0x2f7c37b84d103b6 0x14cc2fa85f70be6 0x1c0c1b587470312 0x76e58a87650b36)) (q (w 0x2d720f7c1df0429 0x1d1c3b281db0d72 0x17cc2cd836b0312 0x2ddc3818b530bee) (w 0x2f7425e41db8a66 0x1c1443087610ffe 0x195439d89568ecb 0x24a258ac951128e))))) (q (q (q (q (w 0x195449e8b5d8e76 0x2f043b28bdd926a 0x1d8443087050ca6 0x17d42f984b50ffe) (w 0x1344179476583c2 0x1bdc325823309b2 0xe7c5eb85e50bd2 0x17d42f982b70eca)) (q (w 0x25123b2c53307a6 0xb341524bdf970a 0x1b8c5ef4be18146 0x1c1443087610ffe) (w 0x2f7e29985e50ca6 0x2ea23b3c7670f85 0x1b8c4a280a30032 0x28c23e1c53317be))) (q (q (w 0x12dc39d87ff16fe 0x28c5bfc6e312be 0x1f941f24bdf8a66 0x2174309847b0ebe) (w 0x2f0c39d870512ae 0x25244a88947162a 0xefc3b287c317be 0x14cc1e985f50be6)) (q (w 0x1d960ed8b7716a6 0x1d743e1c00d0bd1 0x1b8c4af485d83a2 0x2f7e0ec85e8962b) (w 0x7941068b5d0ce9 0x10ec25e80931686 0x1ffc5ef839f0bc6 0x217438288610ec2)))) (q (q (q (w 0x17d42f9864b0ca6 0x76c5bb85330e06 0x17d42f98bc10eca 0x2f9659485ac97c7) (w 0x2f04325885d1285 0x2f6c4944be78e06 0x1d4c0128b1297b7 0xefc2f385e9073e)) (q (w 0x14cc5e889908ea7 0x1d7c3fe84b69627 0x16b45f5c81717d3 0x2c4e589895c97db) (w 0x28c23d81d30ea5 0x284c4d9895d1432 0x2f9c4a18b130e76 0x2d4c2fa85f317c6))) (q (q (w 0x2ddc299870307a6 0xe945a384bc8ea7 0x28644fb861308f6 0x11ec1f24b139366) (w 0x2c4c39d8990968f 0x28c5e887651627 0xf4c5a983bf052e 0x2f8e3a98b770a66)) (q (w 0x2fb23d6c7ad0415 0x6242998be788f6 0x24f40f0897297df 0x7142ef4bf185a2) (w 0x1e8c3828709044a 0x2fc002874b0e9a 0xf8c49e81e112e6 0x2fc407780eb0052)))))) (q (q (q (q (q (w 0x1d8c3c38861104e 0x1ffc400875f0ec2 0xe9425e8ae30ffa 0x2fbc4f8899b123a) (w 0x1ffa0e2c1890a66 0x2ebc38247a39462 0x19545d7c5331463 0x7844b14bef934e)) (q (w 0x2fbc4d64bf1925a 0x2f220e2c3d3038a 0x11f444c89430512 0x27dc1d284bd15c6) (w 0x2c4c0c481c51366 0xf4c2fb85f3077e 0x2f7438241c58a66 0x14cc3ff876110c2))) (q (q (w 0x2f260b180ee9627 0x12f23f9c7f3081d 0x2c4e2998b1317aa 0x8525eac323145d) (w 0x7845bf4bef862a 0x2d4c0e281db1626 0x1d4c5bb853307a6 0x28fc3f241c597c6)) (q (w 0x19541d283e50e0a 0x2374466861308f6 0x25aa589c53311aa 0x24b45198b7f8dc6) (w 0xabc0e0828f127a 0x2c4c1918bd5056a 0x1c0c2cd83bf0e8e 0xc6c10a4b138a66)))) (q (q (q (w 0x2fd65178bf3865a 0x232c5ae8bf783be 0x1d94589873b1312 0x1d4c5bb83d303b6) (w 0x2d4c0e280a10126 0x1d4e585870c83b7 0x28b45098bf311c5 0x2114421476583be)) (q (w 0x1ab4589c81b1087 0x2ca41f24b5d8b5a 0xe943098bf98b5a 0x2ff649a8bfb88f6) (w 0x28404987651285 0x2f8c0e281db12ba 0x184c1f241c596a6 0x1cb450c41db874a))) (q (q (w 0x2fec4d94765943e 0x29b40c489f70eca 0x1f925f1c3bf0de6 0x43c2914bff95c2) (w 0x2ffe0518bfe9803 0x12e2601c02501dd 0x28b44ae4c05874a 0x12e4603c0930146)) (q (w 0x238c4a181df16b6 0x1d7c3fe8a1f1426 0xe9423d81db0fca 0x27dc4d98765077e) (w 0x17cc5f1853516ee 0x14d45714be387a6 0xbd409b88e31813 0x12b400b80130daa))))) (q (q (q (q (w 0xe7c60382150836 0x1c5c387866f0cda 0x74c2f385e90e32 0x26cc23d894303be) (w 0x29b43b281891426 0xf541e985f50be6 0x2b8a5f1cbe3143e 0x217c3c34c0788f6)) (q (w 0x2f8c379485f8f76 0x28d43f24be38be6 0x24d40ed893c9817 0x20643b087e7125a) (w 0x24b2606c1890b56 0x2844664bfd97fa 0x30461cf85e4981f 0x1f92535ca6b1525))) (q (q (w 0x24940ed80a3152a 0x11ec0eb81d5126a 0x24ec5c882f30382 0x1364268892d077e) (w 0xf4c0e28be30dee 0x2a4e2f985f516a6 0xbca609c22f055d 0xb44492892703aa)) (q (w 0x2a4c49d892905ae 0x2ddc3988b530bea 0x17cc37b84d109b2 0x7565bb872d127a) (w 0x208e3af88230bbd 0x2dfc30981db0fca 0x2a4c3718bd69527 0xb444a24a9388f6)))) (q (q (q (w 0xb344a34c1585ae 0x2efa60bcc1512be 0x7840e98b8f1526 0x7045bb872d03aa) (w 0x7145f183d3077e 0x28c15241d596a6 0x306639686f29527 0x2f8c0f086e312e6)) (q (w 0x306e2f98b53038a 0x1b5260ec7310de5 0x85260fc2ad0e26 0x308619786e312e2) (w 0x23244b5853517f5 0x17a4611c6e312c6 0x30845168a2f002e 0x28a410a4c21877e))) (q (q (w 0x6240be89891196 0x307e60f82911842 0x23ac040c08102b1 0x5f40b889891196) (w 0x5662cd81630312 0x1e2c610c8450fd1 0x2060c78080984b 0x1f603f807d0401)) (q (w 0x14d41cf85e911a9 0x11ec0ed85ad07ce 0x1fa43c487611032 0x1fe5df878b0ec6) (w 0x3ba3b1c0a31745 0x56a03fc76300fe 0x1bf436a82f505de 0x94100827b042a)))))))) (q (q (q (q (q (q (q (w 0x1b4040807d00fe 0x1a6c0ac8c170b36 0xbbc0b0407d877e 0x20637e86d505ea) (w 0x11ec1d28bff03b5 0x56e441888b10fa 0x56c13d80590475 0x1c4c37d85e70836)) (q (w 0x85414a86d50e1e 0xefc60f807d0102 0x1f602a823a80b3 0x804012807f16b6) (w 0x2bbc611407f84f6 0x1bf436a82e90e4a 0x1fe1df807f042a 0x2f5c474847b155d))) (q (q (w 0x6c04986e312c6 0x19cc220843b0066 0xa5434d81e1041e 0x17cc03f870f0daa) (w 0x1fe0ef81e10bea 0x148c36a82f50429 0x106c38b870f0cde 0x56a040cb590bce)) (q (w 0x305c02c808100fe 0x77c60f869b02b2 0xefc2f985f503c2 0x1fe371897080b3) (w 0x3ba02cc1e100b2 0xac05181db184a 0x1b8c4b1894512d6 0x164240807f0102)))) (q (q (q (w 0x134460f8c1702b2 0xefc37b84d509b2 0x7841ea83d30bea 0x1a6c2f98c1d03be) (w 0x76c61280ea80b3 0x76c59485aa8103 0x11ec240888282b3 0x306c0ea805882b7)) (q (w 0x1bcc5a981c517c6 0x13c09c40598be6 0x1d7c3fe84bc85d3 0x16b42f48817073e) (w 0x231429a80a117fa 0x2392177c47b0312 0x106c2c08523021e 0x1c943378671181a))) (q (q (w 0x24ec577869b077e 0x1fa63e883788e27 0x8ec3f3825d0ec2 0xcec49a805f03b6) (w 0x1bec16185e70836 0xbcc38986cd0e1e 0x1bdc26a84d909a2 0xf545b6818908f6)) (q (w 0x2d6c5ec892505ae 0x17d41e982ef03c6 0x2e441df893b0be6 0x2d4c0e28be31252) (w 0x21ea0eac05903aa 0x30740ea42ef8056 0x289c2d641d58be6 0x179a268c0ef05e7))))) (q (q (q (q (w 0xe7c25c47138cde 0xf4c0ea892c8ec3 0x1cb449e41d580b2 0x232a3fec5f30de6) (w 0x1ff2557c18902fa 0x1e1a02cc05903aa 0x1ff625c81d594fa 0x1d2e3a6874b0009)) (q (w 0x2f8c3a6c6e312ed 0x2bbc0f0894095df 0x1665a981c500b2 0x3aa0e2c6e112f1) (w 0x12da577c4b703aa 0x2ee41574b6d83aa 0x2efe0df8a929747 0x1b845ebc1e11285))) (q (q (w 0x1b8c4ec4be3972a 0x259c02c8be317fb 0x2f8c583805917c6 0x2fd40f2405980b2) (w 0x2fd60cd838e97c7 0x24a25ffcbfd12cd 0x1ffa606c92705a2 0x78449447ff9756)) (q (w 0x306e37089309757 0x25fa60fc6e112cd 0x21443c44c238dc2 0x3ac613c7d10f13) (w 0x2daa615c3791853 0x2862616c53516fa 0x30c64e98c2f8dc2 0x2322619cb8d1261)))) (q (q (q (w 0x14041eb4c358a6a 0x8dc19a4c37936a 0x30ee37089c69873 0x30f61e985011369) (w 0x30fe4b286e3138d 0x30fa620c4eb1865 0x2c4602c8b1100b2 0x84e14a82130835)) (q (w 0x147c26184390a96 0x84c36a451f898a 0x1304388855d0a96 0x13ac254851f002e) (w 0x137a109c5f507aa 0x13ac60d451f8952 0x17cc37b81e11622 0x268c23d89d2987f))) (q (q (w 0x31163718c1e9887 0x2c4461f8b1d09d6 0x1d7c3dd82a2987f 0x11ec54e85aa8ebf) (w 0x1eee04f83070312 0x2c444bc82131779 0x30fc5eb8b77187e 0x77c18e8a2c8427)) (q (w 0x2e45098943153b 0x10e42a5841a97af 0x13ac25484c50986 0xf5460d4c3f87ae) (w 0x2e449d8b1b187e 0x78403f8a9c9637 0x84c05c8bd71636 0x34263407f9622)))))) (q (q (q (q (q (w 0x8ac15882010da6 0x84e05c8a2d0392 0x2e4516c1cf0561 0x15ac1098b55153b) (w 0x104420a841717c6 0x1bdc275850107ae 0x84e2f981e103be 0x2c6e2f98c410ded)) (q (w 0x84e03f859b0426 0x17a25aac6e31285 0x309c0764bd7877a 0x30fe1a38b0c97c7) (w 0x271a620c47b1671 0x7844b282d1187e 0x271429d830d125e 0x62403f80590426))) (q (q (w 0x2fdc4974c4796a6 0x84c4df8c47119e 0x84c61d4c4780b2 0x14ec5b94c4980b2) (w 0x26e4467865502fa 0x27144df885d17ee 0x30f449789a108f6 0x17cc37b8b530bea)) (q (w 0x311c4be873b1382 0x164109807f16ee 0xc2438342139892 0x2dce27586f690bb) (w 0xf5a5bbcb110be6 0x2fde4e88c371606 0x249c43f82850115 0x16ac012802b02c6)))) (q (q (q (w 0x258c1cf847b07ce 0x118422a83d1165e 0x1a6c4b883bf0822 0x2c0a61bc8150fc6) (w 0x3112581c3d70a02 0x9ec0464b7796ee 0x22261ec18f00aa 0x13ac55d4c4780aa)) (q (w 0x25e255dcb0307a6 0x2dcc1eb4b0396ee 0xf4c3748bf69893 0x2ef25fbc5f31892) (w 0x1645fb8c4b87aa 0x1665818b771622 0x17cc3748b7311a1 0x2be402c8b031622))) (q (q (w 0x2b2c151405996a6 0x2ec565c0eb0f1a 0x1eec2b784df17ef 0x2aec4708307013e) (w 0xf5427584a91362 0x2d4c0c48b1107a6 0x275a3ddc07f141e 0x1643b287bb0dd2)) (q (w 0x26445818b7700fe 0x312c55d405996ee 0x2c445a98af911c6 0x1641b58a6d1426) (w 0x4e202ccb771606 0x2d410a832700b6 0x2394462815d021a 0xd740ab47bb857e))))) (q (q (q (q (w 0x133c53885aa82af 0x2c4255dc57914e3 0x2c0e02c81e11636 0x132258dc2830111) (w 0x15e44a14b77877a 0x2c0c4924c4b9262 0x1645bc4b038426 0xf541098b0303c2)) (q (w 0x184c597895080b3 0x1f8c1f383eb073e 0x2aec40380e510d6 0x15e42088417099e) (w 0x297a55dc95708f6 0xb0c581c1610322 0x25140abc35d02ae 0x2ec06280cb11ce))) (q (q (w 0x251c39d895d1576 0xefc4a6894917a6 0x2d4c2cd85f50be6 0x117420a821300fe) (w 0x1641e883d508c2 0x7840ab88e48427 0xf54230845d082a 0x184c597896a82af)) (q (w 0x1f9c1f383eb073e 0x11ec2d5881910a2 0x31406e815712e6 0x17cc1df80bb01be) (w 0x104420b859b0bea 0x184c07283ea81bb 0x30dc23d896b0b56 0x20543f183bf12e6)))) (q (q (q (w 0x14943dd815681bf 0x168c0b1817102fa 0x78c49e847b0b56 0x21ac40a80df03c2) (w 0x1d1c06e84cf100e 0x166c2fa85f3077e 0x376230845d082e 0x24c206fcbab12bd)) (q (w 0x2fc41ea8c4b01ba 0x15e44bc415787a2 0x55c0f0896701ba 0x1cec1e88bf107aa) (w 0x84c16682d701be 0x2c4403f8b5300b2 0x2c4462485f30de6 0x1f0415140598be6))) (q (q (w 0x2c4458b805880ff 0x2a2c2d640598be6 0x55e371876481bb 0x287a109c6e112b9) (w 0x13e437b44178dc2 0x16602c85f30beb 0x30ca2f9c0310109 0x26ca3ddc1e100b2)) (q (w 0x141437b47e38dc2 0x20c21b84a4900f 0x1eec62244378116 0x1eec5c94a8b80b2) (w 0x16602c8a8b13b2 0x2daa3ddc50d0ded 0x2aee29a8a8b9506 0x2c4618980a515ed))))))) (q (q (q (q (q (q (w 0x26d25a9c6e113ed 0x5dc59b4b798dd2 0x2f4e04984b69757 0xa8261bc4df1261) (w 0x2bf41534b819702 0xc4c0b58b36988b 0x313632a87049893 0x313e17b82f50da9)) (q (w 0x314632c83110e0d 0x16142078a6f1021 0x204612880828b0b 0xcda537c04f0be5) (w 0x944036433785d6 0x314e133837680db 0x2fba62ac2131299 0x8bc19c4bef8642))) (q (q (w 0x316661d89b498af 0x1c1a62dc4f91835 0x1954051830915ea 0x317e2788bbc98bb) (w 0x2c72630c58d0b89 0x250c0f0897918be 0x1bda58ec05913d2 0x11542e24c5f8a16)) (q (w 0xc340bd837a98c7 0x2c4629f8b1098cb 0x319e1d287a30969 0xe945d34c698caa) (w 0x28429f8ba78caa 0x31b632a870698d7 0x218442888250bb5 0x31c606782c298df)))) (q (q (q (w 0x294639c53f1761 0x9440374c758626 0xf541e8850e98ef 0x31ee29f84b698f3) (w 0x13c437a4c7d8142 0x320623f83ea98ff 0x320e08181051555 0x1bd241ec83d0d55)) (q (w 0x321e39e8c8589fa 0x188c644c7390de5 0x83410783669917 0x323e2e785fc991b) (w 0x1cf463f4c918c3a 0x2bee57d88249927 0xce264ac5e10e0e 0x540598bd905ce))) (q (q (w 0x12b42c384dc992f 0x13942d984e09933 0xc945078bee8b67 0xc5c1938214941f) (w 0x326e5b680e8864f 0x141c64ec6350ded 0x32860508c72993f 0x3a2651c1ab0731)) (q (w 0x1a5a652c3eb184a 0x302c1f44ca788be 0x1a143438aaa9817 0x32ae2e785fa9953) (w 0x141c656c6290ded 0x32c64288840995f 0x2ba4161824f03cd 0x2c1584cb38da6))))) (q (q (q (q (w 0x2b465bc0ff196b 0xe641ad83269973 0xc9c5ba4cbb872e 0x32ec1408275042a) (w 0x155c24885cc96eb 0x20964288824997b 0x48a428cad70bb5 0xa041ac4cbf820a)) (q (w 0x12e2660c3930732 0x162c2e54cc39786 0x15242e34cc58916 0xe45874cc78b0e) (w 0xe9432a8c949993 0x209e4228826992b 0x332e07e800901f1 0x1be2666c61d0ded))) (q (q (w 0x334639c8ccf8c46 0xac415782e718ad 0x1f9e65887e698af 0xe4c1cc827f06b1) (w 0xcec05d82c29963 0x335636682ae99a7 0xd5c1ad82810429 0xb0266bc3930732)) (q (w 0xd5c10a4cd983c6 0x337608682f899b7 0x147a66fc5bb09bd 0x2c15a4ce189ce) (w 0x4340994ce38012 0x2b0e1248ac299cb 0x1ab2673c0b10989 0xab252bc70514ae)))) (q (q (q (w 0x11fc1f64ce98da2 0x33b636882b099d7 0x12677c4350b99 0x11c641436586ca) (w 0x11e0b38123024a 0x2fba678c27517dd 0x33ce1cc839706b6 0xd9a67ac06502bd)) (q (w 0x14fc3844cf785ce 0x33ee108833899f3 0xb0267ec1d90561 0x93c1624cff84a6) (w 0x33dc680c28f1456 0x304c1584d039456 0x34162de80fe9827 0xdda3ebc7d90fad))) (q (q (w 0x9440af4d07869a 0xb1a684c363058e 0x11fc3564d0b848e 0x343e251808c9a1b) (w 0x340a688c2290515 0xa3c1578d0116c6 0x344e39e86f496c7 0x34560cf8359072d)) (q (w 0x130a68bc47f10e9 0xc6410a4d198aa6 0x29463d4d1b8652 0xd6c68583969a3b) (w 0x347e00684c49a17 0x3e23d0c7d90f41 0x1b6c55a4d21819e 0x25dc18688c89a47)))))) (q (q (q (q (q (w 0x280418688d69a4b 0x26c418688cc9a4f 0x103c59e87da9a53 0x33c466b43a98752) (w 0xa041cc47db99e6 0x1b242f54b3d8642 0x26c41d289f499e3 0x291e2328a4699e7)) (q (w 0x1a62328c6510e01 0x193434a46998c9a 0x1c062778a528d2b 0x19ca34bc64d0d2d) (w 0x192c33a46738c96 0x19de32586768ceb 0x329a17ac2f50529 0x2a451d4a538c9a))) (q (q (w 0x198632386609477 0x197232fc6470cbd 0xe741e6465d8c8e 0xf2e1ce83ca879b) (w 0x71a345c6490d15 0xb3451c41c7837e 0x29be0d08a6e994f 0x2cc2695c4f50ded)) (q (w 0x66c658464b8c96 0x2cc63098c948337 0x32a2624c53b1891 0x1d5c0024c958c92) (w 0x1d3e3a780048eaf 0x242002c7550009 0x1ea410540918efa 0x1df63d5820a8eab)))) (q (q (q (w 0x103a105c7af0415 0x1fc420747a98fde 0x1ebe3fa840e8f57 0x103a3f7c7f7081d) (w 0x21ac3cf440f8ff2 0x24643580908f3f 0x1e323bcc8450ef1 0x1f643ce478d903e)) (q (w 0x1dee3ec877a8f3b 0x1ea23aac8590ea9 0x216c3a747a990b2 0x1df642d877c8e9f) (w 0x1e923d5c85b0f55 0x212c3ef47a59096 0x1641b80048fb3 0x1eba105c8370415))) (q (q (w 0x204c3b747af906e 0x1dde40987768edf 0x20323efc8130fc1 0x204c3ab47e19026) (w 0x1fbe40987ee8eaf 0x1dc23cac7cb0f29 0x1f2c3e347718f96 0x1f2e5e682c68f8f)) (q (w 0x100a3aec6370eb9 0x1fc624e86310762 0x1c8a3faca0b0835 0xa323fbc673046e) (w 0x213c1ba428d8492 0x99c32a8d0c8ff3 0x255c33d8952901b 0x27dc1d289b29027))))) (q (q (q (q (w 0xd341a28978903f 0x21161478a2c906f 0x212e4fb86111431 0x18564d9861513ed) (w 0x2166303861113f9 0x216e184830d118d 0x170a3fbc7f70e3d 0x404048486b8916)) (q (w 0x26b413388828123 0x2f360f085fa945b 0xe4c139827f19b5 0xd6c1cb4ca98732) (w 0x32a468d82731963 0x34360c48b8699b7 0x20a696c4690119 0x2072697c24904aa))) (q (q (w 0x28d42ee481d8522 0x34ce05084bc9a63 0x2b8a69ac47b07d9 0x34e629a8d378142) (w 0x3bc69dc1d50979 0x34fe29a80a11a7b 0x2ada5f2cbe507d9 0x2ade3938723045a)) (q (w 0xaba6a0c4eb0de9 0x85240ec291103a 0x2326a1c27f04e6 0x2fc3a84d45804a) (w 0x11bc23b840e9a8f 0x352e36584e09a93 0x16aa6a6c5750b4d 0x1a9a394c6ab0e52)))) (q (q (q (w 0x2d3a6a7c6470c92 0x2d3e37d8591095a 0x350a6a8c78f1091 0x2124394481d903a) (w 0x143c047299042 0x20c43304781819a 0x15f420746618fde 0x35242d685ab0a62)) (q (w 0x35561ae82c29aa7 0x35661478d5781aa 0x12d26adc97511fa 0x15cc2d34d5d8a4e) (w 0x24026b0c5271abf 0x35326b1c97906ba 0x2f40754d4d8a4e 0x2fac2d34d658132))) (q (q (w 0x35a637e87229acf 0x357a6a9cd611aa5 0x2dc2614d5f8a56 0x2a7e2ae8a9e9ad7) (w 0x130a3f3c7e707d9 0x16443fa4d6d8172 0x35426f8d6f8b26 0x35c625484e9153e)) (q (w 0xf4c6b9c6df13fd 0x35de509841a9aeb 0x35e602780350119 0x3ba6bdc4770b59) (w 0x177448a4d459a8a 0x31c6a34d7d837e 0x35fe06a88ea9a8f 0x28326c0c5330b59))))))))) (q (q (q (q (q (q (q (q (w 0x130a6c1c6470e0e 0x24c0774d8589d2 0x1ea4417865e9b0f 0x1fea32fc21f0c8e) (w 0x1372241c4830f52 0x13a426f47fb87a6 0x94c18e482f8952 0x191c3824d898c9a)) (q (w 0x86e10d870c9b17 0x1c126c6c2ff0e11 0xc9455f4d8f8cb6 0x364e3c788569b23) (w 0x1fca6cac1090289 0xc945ec4d9788d6 0x26404a85429b33 0x1fcc3d787511016))) (q (q (w 0x36162548d84812b 0x366e11f8241028d 0x1bb26cec42d0bb5 0xf4c2fc4d9f9b26) (w 0x368e25484c69b43 0x18941e984a107f9 0x28644d98a031132 0x35ae2548d6a9b4b)) (q (w 0xfb26cac2411b29 0x26425b4da788fa 0x86e10f821a9b53 0x21526d5c39f1b45) (w 0xe7c6d24dad8fd6 0x36be0c881189b4b 0x213e1bd884f0dd9 0x106a6d8c0d50591)))) (q (q (q (w 0x1b4c26f49899312 0x36d61a483789b67 0x176a3bfc77f0199 0x10e42b54db78c8e) (w 0xf542334db9898a 0x164c033848f0d1a 0x1fbc418865c88cf 0x20ee41d868a9063)) (q (w 0x36ee1e687d90fe5 0x36f634781e30bf5 0xfb26dfc35b0721 0x37062d58b299652) (w 0x1a2a6e1c18f19e9 0x35e26e2c72b0dbe 0x1f241aa4d79831e 0x1f2659585ac86ab))) (q (q (w 0xe7c3c78d871b45 0x2cae2d58dc11042 0x2aac41a83411b89 0x1f441ba48358f56) (w 0x309c0774d878f12 0x371e528872a9b8b 0x2a861bc8aa10e55 0x37262b1854f0fe9)) (q (w 0x23f26e5c6fd0e49 0x30841f64dcd81aa 0x8642ee4dcf8f16 0x374e1ea86009ba3) (w 0x1fee27484a90ff5 0x1fd26eac3d30801 0x287a6ebc4870926 0x17fa6ecc8ff0b02))))) (q (q (q (q (w 0x2ec5f14ddb8d1e 0x70417d8bd897c7 0x377e2c08b369bbb 0x4d2681cd03179d) (w 0x2e2c1ba4de18a4a 0x15f42b987ee9717 0x15f42b987f29bc7 0x14d40508d669bcb)) (q (w 0x371e6e388149bcf 0x37a625484eb0985 0x2d0c6f5c0190989 0x37be32a86ac9bdb) (w 0x359a6f8c5330b4d 0x9d410a4df38a66 0x69c1cc42818502 0x2ec1df84e49beb))) (q (q (w 0x3bc51385aa9bef 0x139436785fc9bf3 0x37f629989769bf7 0x2d82594cb290b45) (w 0xc8c15a4dff8a66 0x380e13b80889c03 0xc2c32c875306f5 0x17e412981e48cb3)) (q (w 0x1e243f441e58bfa 0x174632785d08ea7 0x1006200800d07f1 0xfea3f4c2330e49) (w 0x381601a83af092a 0x9dc703c0650111 0x382e1b18cd89c13 0x383605b8bf3055d)))) (q (q (q (w 0x383e2c0834d1541 0x28ca708c4590d2d 0xac6d34e138a66 0xf9422785aa9b4f) (w 0x24bc6b588c49c2b 0x38562358e149ad7 0x363a70bc25f1b69 0x1c0444d8f947e)) (q (w 0x98c1bd40898116 0x386e2bf85aa9c33 0x17ea70ec1dd0581 0x151420d4e1f963a) (w 0xf5a710c4c10aa2 0x1bd2711c45d09b6 0x104c2b44e2589f2 0x2a2442a45698ada))) (q (q (w 0x389e29d8a448adb 0x16aa551c5011545 0x172a714c18708fa 0x19ec52c4e2b890a) (w 0x38b639786f494b3 0x250a717c6df126d 0x3c0424e318dbe 0x38d636b89429c67)) (q (w 0x38de01c80ad01fd 0x24fa71cc6db1261 0x34c71c4e3b9c6a 0x38fe71889369c7b) (w 0x16da720c7d71a0d 0x1b5c49f45b78b5e 0x39164a186f51c87 0x1c7a723c50b1c59)))))) (q (q (q (q (q (w 0x2bc07c4e498cc6 0xa046584e4b81a6 0x335e66b83191a36 0x1a92726ce471c75) (w 0x31fc6194e4f9086 0x394e1478cfc9ca3 0x24d272ace511c75 0x31b449b8e57999a)) (q (w 0xddc3e78a3f0dbe 0x250c49e834d04ce 0x39542e08e3b0e72 0x231443d8929061a) (w 0x6940d781b111ca 0x39344a081630332 0x24945538cb69c9b 0x32de1868c72954f))) (q (q (w 0x24d272ac28f1971 0x396632986550bd6 0x24944a18e551721 0x210c3554e558a16) (w 0x11fc3f3880c9cb7 0x397637289368fcf 0x332c72fc0d31865 0x142c72a82cb124e)) (q (w 0x39367268e35127e 0x12ea72ac8510971 0x12ee2ed88291006 0x2a6a730ce39127d) (w 0x24a254dc4f301a2 0x1b844988e4d1926 0x398e0698cca9c9b 0x17b2721ce4d1c85)))) (q (q (q (w 0x19943634e4d8ca6 0x390e72189429ccb 0xb3c4938e4b1c71 0x392e7258c329ccf) (w 0x24f46258e591669 0x1b3c25485251282 0x1324398873b08fa 0x24b437a887b098a)) (q (w 0xe4018800b001a 0x249c165892901fe 0x2bc733893f1c96 0x16a272cce431266) (w 0x12043848a419482 0x21ec4a0893d0626 0x6b4398873b118a 0x250a733c1630346))) (q (q (w 0x39ae4728e698b02 0x24cc25484df01a2 0x24cc625856f1c86 0xc246364e6d9c86) (w 0x31be637870c9cdf 0x3972738c3090caa 0x34c4934e5d999a 0x3449480fb0596)) (q (w 0x12a429284c51cce 0x2e344988d411bd2 0x396472189331cda 0x39b638489409cb3) (w 0x3962739c7310de9 0x34c26f4e59815e 0x39d62b7857b1262 0x2cda73bc4a91c71))))) (q (q (q (q (w 0x16aa73cc53b0626 0x16046244e7b8ada 0x396672c8e3a9cfb 0x34760d18d1d1189) (w 0x348271cce631c71 0x15ec25b88e50126 0x14cc68e8e631262 0x34867318c4a9a3b)) (q (w 0x348669081971cd5 0x39fe12985f703cd 0x34840d18c2d1189 0x1cd466b4c2d9266) (w 0x390c6168e3899af 0x3fa616ce59125e 0x21ec0538d218062 0x23940b58175118a))) (q (q (w 0x58c6658163019e 0x390c4998c2d1c73 0x399c53e8d1c985b 0x24ac6a98ccb102e) (w 0x1bd439d893d1272 0x38e42998e5f1286 0x347473989409a3b 0x30b449f82e10f8e)) (q (w 0x24bc721893301b6 0xb861b582b71cb2 0x1bda616c29b1acd 0x1cb437a4d1d8c46) (w 0x11ec4a0893d1c73 0x397e2d385ab0a66 0x14cc733c3090e11 0x24dc1d28e569d03)))) (q (q (q (w 0xd34395867b0972 0x250471c893d1286 0x205c51f8a7d1d02 0x5dc72f881514a2) (w 0x99c68389429caf 0x1c22740ce39127a 0x21ec74089410a66 0xa6c07c88c50342)) (q (w 0x28fc72b8093014a 0x397c41088170fae 0x24bc5c6893101a6 0x5dc16c893f1cb2) (w 0xb844948e431266 0x396602c82c49caf 0x3a0e0698ae909c1 0x1bdc742c6291c7d))) (q (q (w 0xb6449f8e57125a 0x32ca72bc2e11252 0x34c2718ae9163a 0x15ec73a85811262) (w 0x390c4998e570ade 0xb8449482d9127e 0x395e02c8e3e9967 0x31c473ac14f1995)) (q (w 0x395c27184e10da6 0x39d426f4e57819e 0x33c72b8ae9058e 0x24fc65988e51866) (w 0x24cc170892905b2 0x1b9c49b42e19c86 0x2d565aa89269967 0xc8c67142e185c2))))))) (q (q (q (q (q (q (w 0xbec6714af195e2 0x30da72bc533166e 0x338a61bc56f0af6 0x30dc72b89410662) (w 0x63465a88e50da6 0x24cc07c80fb02c6 0xb8449280a91c86 0x2b745aa4c37925e)) (q (w 0x2d5649280a91282 0x1954133848116b9 0xe9423e8b4c96bb 0x2d7449e863b125a) (w 0x34825a6c6030a66 0x1bda5aec0a90342 0x2bc4494818b169a 0x2d56492892f16aa))) (q (q (w 0x2d5449f8e3d1445 0x24d461b8b5d10f6 0x2bc44948e431266 0x29c25aac2e1124a) (w 0x2d7623d857b078a 0x394c4938ccd1965 0x288c49f80a9186f 0x2bc449480a91ca6)) (q (w 0x2d565aa82e1124a 0x137c659c45d07b1 0x394e0ca8d209c7b 0x18bc4968be71279) (w 0x30dc04986f70c6a 0x30de0c1892f0a6a 0xe945a58e691cbd 0x1caa5a5c92f125a)))) (q (q (q (w 0xd342c08e578cf6 0x205452889431cbf 0x14d473485a69ceb 0x39d472189330306) (w 0x18a431d8937127a 0x60c29a86f71696 0x2d544628c37126a 0x390c49982e1124a)) (q (w 0x2b47294c37925e 0x21ec61b88e51cd3 0x16b261bc2e1124a 0x19ec743c6ab1626) (w 0x2502744c2670902 0x18bc71c8935169a 0xe945714b4d925e 0x18a449a892d1d17))) (q (q (w 0x250a746c92f199a 0x120474689371d12 0x1bdc3018b4d127a 0x24c0c1892f0a6a) (w 0x60c5a686f69d13 0xfd45fd892c9d1b 0x32d436984e1077e 0x19ec4a143f5926a)) (q (w 0xfd46668e8f926e 0x3a3a1fac0d101f6 0x24d41d2892d0c52 0xfd449884b51cba) (w 0x180c355881714fa 0x99c2d6881b1086 0x3a3449e86f70902 0x60c49785351d12))))) (q (q (q (q (w 0x2d544628e431266 0xfd661b82e1124a 0x33343148b4b1269 0x397618687089697) (w 0x24dc0c18e750b59 0x2d3449e84811696 0x30dc1fa88e50dee 0x24cc0c1892f0a6a)) (q (w 0xfd65aa88c51c86 0x38ea5a5c30d166d 0x39a443d43f587ea 0x2d360b5818111ca) (w 0x30de17d83251cd9 0x249c61b8093157d 0x1b8c53e8a3f096e 0x24e44958d53102e))) (q (q (w 0x1cec37a4abf8a6a 0x2d3455f893d186f 0x1f1c494892f1286 0xfd471a893f05c6) (w 0x24cc06d8b55118a 0xb8e17089251c86 0xad4369801919cd 0xb8c05883f5855e)) (q (w 0xac23e3c2e1124a 0x2afe26486d30032 0x1f1c38d8b4d94ce 0x249417180b11c8a) (w 0x312c59b4b5585c2 0x24cc5538d5382c6 0x12a417d89410962 0xac400c84c90a4a)))) (q (q (q (w 0x2a9e49280b10da6 0x1bc04386bb0949 0x15ac106822b082a 0x4b414881bb0672) (w 0x3ec07f82b101a2 0x10e400680190026 0x299c67380b114aa 0x39a657d870c9c8b)) (q (w 0x39140068d5301fd 0x2a9c6738a670a4a 0x2c4721893305f6 0x2d544a082e1124a) (w 0x24a4511893f100e 0xb8c05883f505c6 0x34421fac2e1124a 0x31dc0f380870c46))) (q (q (w 0x32d463882c10376 0x1044219843f0422 0x4b42b5833918ae 0x6467384c90956) (w 0xac415788071c96 0x1d14058828f1826 0x24941718e4307ea 0x32e2096cb5505c2)) (q (w 0x2c436982af0716 0x3fc1c582b48377 0x6ec673800d0032 0x249417180b1025a) (w 0x2bc4462412d85c2 0x2cdc0bb816b1252 0x34407c41bb8b02 0x16b462581630717)))))) (q (q (q (q (q (w 0x394c43d847d0b46 0x219454481bb11ca 0x2c417d89430e12 0x24941718b551282) (w 0x6ee721893305c2 0xb8c05885251699 0x1f1a1fac2e1124a 0xb8a0ddc3f50376)) (q (w 0x24b4170892514aa 0x1bd449f8e770376 0x1c32096c2e3025a 0x19bc39241bb96e2) (w 0x1b5c62d893e85c3 0x2d82096c12d1286 0x188c37942e3874a 0x1f1e0c18aba87eb))) (q (q (w 0x288e25c829d0bbd 0x299e2fc80590bf5 0x288e53e8a351445 0x2a9e0bb857b0b55) (w 0x179a55dc36318e1 0x209c2ef4b4d8b9e 0x18bc3794b559002 0x29c01880f496e3)) (q (w 0x18742e785e498b7 0x20a673c65318e3 0x35aa6a9c065048e 0x30ca6b5c5250a76) (w 0x231405b8e439bd2 0x169c722c5250a76 0x62440b8df1125e 0xb7449f82d7124a)))) (q (q (q (w 0x33fa725c12d1142 0x39144924cff84ae 0x228416e893f05ae 0xa3c5d14e45825a) (w 0xb5c492836b181a 0x394e09688a11747 0x394c05b8e5d1189 0x4b445082d7124a)) (q (w 0x39167228e4b147e 0x394e039808310f5 0x2e8a72ec4a909c1 0x24bc2998e4b147e) (w 0x2f4c09688a11c8a 0x24bc2998e4b14fa 0x6e47294ba39c8a 0xd8c12a824906ee))) (q (q (w 0x114012836b0676 0x3a0427a892c84ab 0x6e4041887b0056 0x1b9449880d511ca) (w 0x78c1288247126e 0x1140dcc2550582 0x1e740748125004a 0x169c41087d70f1e)) (q (w 0x23140c4859b0142 0x340405d82fb15ba 0x24ec14782af063a 0xdac6068ba31282) (w 0xb5c49282dd127e 0x37a212ac12d1142 0xabc6198d410e36 0x9544978bd3851e))))) (q (q (q (q (w 0xdac6068ba31282 0xb7449f82d7124a 0x303212ac12d1142 0xb5c492836b17a6) (w 0x4b445082dd127e 0x39161d984c897a7 0x2f4c4974e4b8a02 0x2b7446282550a6a)) (q (w 0xb5c492836b181a 0x2e8c4a0812d1142 0x3a40dc812484ab 0x20843eb878f0f3a) (w 0x14d468085a70176 0x3c46282fb063a 0x24ec5b38bcf0012 0xb7449f81890b36))) (q (q (w 0x25041b58c0d051e 0x2e449780931746 0x228416b892504aa 0x1cb45b841b9825a) (w 0x2b761d28d3284ab 0x2e62521c6551485 0x299a18bc3171a86 0x249a5d1c61d0b9e)) (q (w 0x2cdc17d86e3179e 0x2f725e9c9251286 0x24bc6a084eb199a 0x1b7c25b8931126e) (w 0x29145e9829b0dc2 0x29f471d81b9166e 0x2f4e4a185a7102e 0x34ce33d82551279)))) (q (q (q (w 0x24dc729c61d0de5 0x2ca2736c7310dbe 0x2ca61d284bd01c6 0x24bc73acd411835) (w 0x24b449e847b1652 0x38c449b86290c46 0x39b449a86f30c06 0x29f45e989410e62)) (q (w 0x4b445085a7102e 0x38ec4a181b91252 0x2f4e3988d409653 0x35ac2f082991249) (w 0x1cc44a0865518da 0x24a42588d4109d6 0x24ba6b5ce3b0372 0x1b844988d6b0972))) (q (q (w 0x38c53e8a35147e 0x11ec2d58dc1102e 0x2ca44a1812d1142 0x24f43118e3e81c7) (w 0x38e71d860301c6 0x24bc71d8e751285 0x306a718c0e3074a 0x38c437784c10952)) (q (w 0x38c1cf83a5125e 0x2ca42928e3b1286 0x14cc60e894081c7 0x2e344988b73125e) (w 0x38ec0dc892901c6 0x194c72740e39652 0xcac2d587271036 0x25044628d3308f6)))))))) (q (q (q (q (q (q (q (w 0x14cc29a8937127a 0x24bc301861d0c5e 0x34ce2928d410de6 0x24bc5b9861d1c5d) (w 0x34cc39889410a66 0x24a407189351836 0x2ca471d89430372 0x69c6a1839881c7)) (q (w 0x38ec74286f29a67 0x38ba718c0e3125a 0x14cc4978b170c52 0x38c439889411c9f) (w 0x24a459480e3125a 0x38e71d89430372 0x2ca627a83d307f1 0x18a458b8a31125d))) (q (q (w 0x16862d086df126e 0x16862d08e4f1669 0x210c3568dd104d1 0x20741c74dd1904e) (w 0x85c1888359124a 0xb7a40ec2fb1276 0x207455583030dc6 0x1f146e8886318da)) (q (w 0x1a0434187ab0f6e 0x24d443d89291206 0x130216fc92b1272 0x12a46b587ab873e) (w 0x24c451a8a3f09d6 0xb7c35286e1107e 0x14a429b8533125e 0x11ec3098b350a4a)))) (q (q (q (w 0x24d45ee85a1125a 0x3840c381630dd6 0x2284071817111ca 0x250439d893d025a) (w 0x38ec0dc89290e62 0x2dcc60d42df9286 0x168636f89370c3a 0xb7a3e2c4a90981)) (q (w 0x16864a18e3b0b42 0x24b440ec6351a55 0x24c45f585a308f6 0x24ba5eec5330dc2) (w 0x24f416f8bdd0b42 0x24a4398873b1282 0x38471d89430372 0x38609688a101c6))) (q (q (w 0x231407083170335 0x23940c3887b02fa 0x4b445080e302e2 0x3860dc89291276) (w 0x31ea071c4f51959 0x23144a0853b0ffe 0x2f3c51482fb063a 0xd8410a80b9125e)) (q (w 0x2d8c6808a2b0126 0x312c2c088e501aa 0x303416b89251286 0x4b4450893b1252) (w 0x35645c841b981c2 0x3842c088e51896 0x147a16fc1b91286 0xd74735431789d6))))) (q (q (q (q (w 0x57c0c881168b43 0xf64128841502c2 0x137c02c84f503ce 0xb1c369829309ca) (w 0x160447280d50586 0x249c2d089431896 0x228416f8925059a 0x6e4070856f025a)) (q (w 0x16046ac88e485bf 0x6e407089431896 0xb6c49282d5124e 0x4b445082df127e) (w 0x13ec1d884c081c3 0xb560158cea8373 0x24cc39e8c7f1835 0xb7e71d894301c2))) (q (q (w 0x24ca2d0c1b319b5 0xb7449f80e11ca2 0x4b445082df1252 0xb5c5e789249723) (w 0x228416f8c0d1252 0x12a46f64bdd825a 0xb5c4928c0d0172 0x24a416e893f09e2)) (q (w 0x24cc09688a105be 0x14fc56e4beb81c2 0x2e344988beb125e 0x24f463688611532) (w 0x2e4439789410e72 0x24ec5f988c505f6 0x79c657892d17ba 0x2494606828f0582)))) (q (q (q (w 0x24a416e893f05ae 0x24cc09688a105be 0x32844974beb81c2 0x24d466684fd1897) (w 0x79c5f988c517d6 0x2e4439789411276 0xa3c16080e11266 0xb7449f82d7124a)) (q (w 0x228416f8c0d1252 0x2f765ee82fb025a 0x38ba5f5c0b319f9 0xa3c1608bdd03c6) (w 0x250c60682d7124a 0x4b445082df1252 0x30341478bea97bb 0xb7c49482d7124a))) (q (q (w 0x312a63dc12d1142 0x231462b830d0172 0x2494606828f18f6 0x2e44397894105ae) (w 0xb7c49482dd127e 0x384499812d1142 0x8ac0414c4b97ba 0x304c0288bcf0012)) (q (w 0x382c0aa814d042a 0x3034147893b06c2 0x218c421880d10f6 0x24dc657892d0c26) (w 0x24944a18bdd0dbe 0x2504625893505ae 0x2e4439c893d0e5e 0xb7449f80e11266)))))) (q (q (q (q (q (w 0x4b445082df1252 0x13c65a8d2e82ab 0xd9c19c81a90166 0x5546468bcf05ce) (w 0x24b4309880d10f6 0x210c36f8937195e 0x2494606828f10c6 0x250c39c893d05ae)) (q (w 0x24fc5c8872f1282 0x228416f892905ba 0x2f740708933025a 0x2f3a0aacc4b126a) (w 0xb5c4928c0d05f6 0x4b445082df1252 0x24bc602892c926f 0x79c04980b9195e))) (q (q (w 0x2a6468082c516c6 0x24dc383886102aa 0x250462589350caa 0x2e4439c872f127a) (w 0xb74492893f051e 0xb7c4948c0d05ae 0x4b445080e11266 0xe9425e40e19276)) (q (w 0x55630285dc825b 0x86e185821b06f5 0xe641c982f11585 0x24de2e786d485bf) (w 0x34fa5c8c73d0b8d 0x34ec0754bdd82fa 0x312e01b8b0e981b 0xf6263dc17d0b59)))) (q (q (q (w 0x3aa656c6410c56 0x6240754cdb813e 0xb441bc4d2f85a2 0x28429a84bc9a7f) (w 0x35ae370899e9ab3 0x2e6a6e8cacd0545 0x13bc2e14ded82ea 0x2d47224e2f893a)) (q (w 0xe7430b8b469c63 0x128c2e44e458736 0x1dcc0254e4f8e66 0x318e2c58c629ca3) (w 0x1c9a735c0a50545 0x10c07d4e6d8656 0x39de19587229ceb 0x1bb216fc2df0569))) (q (q (w 0xec42624e819b5a 0x3a261e983fe9d0b 0x1002746c5610e49 0x267a747c49d09de) (w 0x12342e54e918dc6 0x3a4e3b3882a8b97 0x3a5626f845d09c1 0x48a74bca7f1ab1)) (q (w 0x165a3ccc2a30f32 0x3d274cc4e108ba 0x356274dc195007a 0x131274ec7cf14fa) (w 0x130a74fc4c30872 0x219c3844db99b72 0x3a8e0bb85a69d43 0x24aa752c1710b4d))))) (q (q (q (q (w 0x18743784ea78c56 0xe6c1ce8b469d53 0xd140bb8378873b 0x3ab623186969d57) (w 0x3abe27887390de1 0x1a92758c6630bcd 0x12e251bc5db146e 0x3b2759c39b0146)) (q (w 0x14345544eb58056 0x3ae604982a29d6f 0x57a75dc3070545 0x1bb2030c33b00c2) (w 0x185c7404ebd90aa 0x13a454f4e459c8a 0x2ac55c4a9f8952 0x3afe25484ed1d03))) (q (q (w 0x1c9a760c6cb0e45 0x5bc1ba4cef99de 0xe6c3fe80ea9d87 0x3b1e11c86749d8b) (w 0x2baa764c5cf0bd1 0xf4c2ff4ecb8b0e 0x99c23f86aa9d9b 0x258674889609d9f)) (q (w 0x3a4639c863d0df1 0x1bd2768c62b0ded 0xc241504ed389ea 0x1c6400b82b49dab) (w 0x3b5e0e885e90bce 0x232539ca730e55 0x3b6e24d8ed980ae 0x121c31883b107f1)))) (q (q (q (w 0x60c1ba4edd879e 0x3b861ec84dc9dbf 0x3a7c2b584150a36 0x68c05481329dc7) (w 0x2c42768ab29dcb 0x1f161d887c49567 0x267a773c4ad09bd 0x3bae4ce8ee98dae)) (q (w 0x100a776c28f0589 0x7840fe4eef893a 0x3bce30186f69de3 0x165a77ac5050de9) (w 0x1b7c4cb4ef78a36 0x1bdc4cf8ea71df3 0x2654774899d09f2 0x78416249959ad6))) (q (q (w 0x3400b80fa9ad7 0x3bee20985969d4f 0x306277ec63d100d 0x143464e4eff8c46) (w 0x3c060e88b42993b 0x3c0e316803b03f9 0xfea782c4d90589 0x1b944f54f07806a)) (q (w 0x26fe4df841a9e13 0xab2785c24d0d2d 0x2a92786c1d10522 0x5ac5be4aa584da) (w 0x1bc2787c53516d6 0x14cc5224f1189fa 0x3c5601280e89e27 0xac278bc5cf1509))))))) (q (q (q (q (q (q (w 0x21e278cc28f016e 0x229278dc18b02ee 0x2c7a78ec2d70596 0x2d6c6e54b1f8312) (w 0x2741b24dcb842a 0x3c8616c86ec9e3f 0x3b2e2a384ad1d95 0x7da66dc16519b5)) (q (w 0x7da791c011000e 0x2c02792c0150012 0x5d42d54b018626 0x9ec0fd4f2788fa) (w 0x3c5a794c0330396 0x6fc76a4f178c42 0x13e437089109dab 0x136217804c9e57))) (q (q (w 0x2444796c6e11245 0x2d2e29d8b4a9e5f 0x2f3a798c1e10581 0xb040ee8f33863a) (w 0x211279ac28f1236 0x2b467e4f379e4a 0x92479b89029e73 0x93e48d8f33049e)) (q (w 0x93e1278f351205 0x3cce0bd80b31185 0x3c926c3cd8701d5 0xafc64b8f358456) (w 0x2474519890c992f 0x18dc31e8641122a 0x11ec48e4a33837e 0x17b432986b90376)))) (q (q (q (w 0x13c436a89130ba2 0x245c372891109a6 0x243427a8f2e9e6f 0x8ac19c82ed1e6e) (w 0x28cc37b86f30402 0xa3c64b82c103c2 0x2f3c1868f3306d6 0x14fc0048015002e)) (q (w 0x93c49080b9121e 0x245a176c0b31186 0xbb448143398dbe 0x245e315890285db) (w 0xbb45a181cf1205 0x1f2623d87c885db 0x2fbc64bc35b1c39 0xbb44848903179e))) (q (q (w 0x28ca176c28f1236 0x2448782010a7e 0x315c46189210172 0x93c5f7828f17e6) (w 0xb9c10a822f0456 0x246c1768d011456 0x16042d3422f9206 0x8be1178bce85db)) (q (w 0xce248dc6550bb9 0x8bc44f8c5f122e 0xce449149179246 0x227c79586f69467) (w 0x1c1262bc923045e 0x28ec43188c30a76 0x1bd46be8747104e 0x247448a8f2b0caa))))) (q (q (q (q (w 0x315c30186230c3a 0x248c48b89131466 0x93c490822f113e 0x1b5c48f422f851e) (w 0x177a117c22f049f 0xdd2461c1bf074a 0x248a48bc0eb19a6 0x240fe422f845e)) (q (w 0x94100491f839e 0x315e2818a549477 0xac262fc1e31955 0x13a47424cab8da6) (w 0x173c6d04cd38952 0x2ed651f8bb49afb 0x8bc48386e31245 0x2ea60498ba8845f))) (q (q (w 0x12da795c53b0b59 0x11f42d64f2f8a66 0x376e0ef8dda9e67 0xf5a79bc3151e19) (w 0x3cf62fd8f3b88be 0x3b5279fc6790d49 0x3b56117890505ae 0xb027a0c623100d)) (q (w 0x141c3784f438526 0x3d1e3b382a09e8b 0x3d2622082390ce5 0x24526bdc5311af5) (w 0x3522461c90d1186 0x1c8a3b8c02f0ee2 0x115c2e64f4b8ab6 0x3d3e21085429e9b)))) (q (q (q (w 0x227a66ec29319b9 0x1d9c76a8f518bea 0xc24299870910ce 0x8bc482872d1242) (w 0x244431e8eaf1226 0x240c31e86f31e5a 0x3d4e31e8b729dab 0x244476a890f1206)) (q (w 0x18f43794ed59e5a 0x24247abc73b1eab 0x244276ac9031daa 0x28ca7accf2d16e6) (w 0x240c7ac8a338c56 0x28ce51989029eb3 0x180c31b86411185 0x3792461cf59121e))) (q (q (w 0x248c37185810efe 0x343407585ab0a62 0x24340c480a308f6 0x13e427a8913113e) (w 0xc00086f709e2 0x8bc48289191216 0x3b5448e8f2d1222 0x2a243c68f59121e)) (q (w 0x209c48188c30f82 0xb5c7a840018f7e 0x241448188c30002 0x209c7968911045e) (w 0x2e1444f40018f7e 0x244c29986f709f2 0x1bcc398873d1242 0x243c79689111186)))))) (q (q (q (q (q (w 0x209c11789051eb2 0x24243e088030f7e 0x2efa000c9030002 0x243c117890505ae) (w 0xb1a001c0011eb2 0x299c26c8a5306b6 0xce42e781e1150a 0x248c4908e13122a)) (q (w 0x13d43988913121a 0x6fc37b86f309e2 0x3b5448e8f2d1222 0xb3448389031466) (w 0x47ac890f177e 0x24447a8822f120a 0x1bda000ca331e5a 0xc44f84f91466))) (q (q (w 0x3cb448880011212 0xdc07f4001849e 0x6fe30b86ec8007 0x8be33484970d8d) (w 0x2a5a127c0251791 0x155c677433989ee 0x12a42738d188eff 0x230e55886ec913f)) (q (w 0x1b52481c02507d9 0x313c17a810f0ca2 0x6000892285eb 0x3b1a454c9951151) (w 0x3acc45444418882 0x1f1627487c4920b 0x3b923f8c4fb0fe1 0x18a43dd49078646)))) (q (q (q (w 0x24262748edc8f77 0x2932485c6271bb5 0x26c048490d8a96 0x2036309880c8123) (w 0x385a487c53d1b1d 0x1cbc378491182e6 0x198632386609227 0x22a248ac1771c1d)) (q (w 0x1cdc2d049199d8a 0x24760be8d388b43 0x1f9a32cc2650cb1 0x18dc76b47e78c26) (w 0x248e0be8de69243 0x22524cac4fd1225 0x103a519c93f0082 0x257a558c5270a62))) (q (q (w 0x3d2409c4bbf9afe 0x19ac14186c69793 0x34e631e8c1899df 0x177a6bfc49f0b99) (w 0x6ea6c7c2a51d26 0x27fa6edc47b0caa 0x1c9a6f3c6db0dca 0x205a707c66b065e)) (q (w 0x34c632a8b871a62 0x45a32bc6570bb5 0x45e0af8161031a 0x7dc0ef86e713b9) (w 0x27844b48bef154a 0xad4148828f006e 0x278654e80b1039e 0x385e27f81b101fd))))) (q (q (q (q (w 0x7dc5f781df1dc5 0x65c1c3841901b2 0x3fc52580fb1b72 0xc8c192828f006e) (w 0x315c05881cf056a 0x377a62bca9d0da6 0x23c44ec8db98a76 0x23da749c8d113ae)) (q (w 0x235c5008a031b72 0x36e60ef8e930dca 0x2fbc50586dd12e1 0x65c1c381f71b72) (w 0xbec147803702c6 0x73c15a8323064a 0x14142768a9d0162 0x6045218b9a9b73))) (q (q (w 0x281c2bc853b1d27 0x27bc46d89d11122 0x2a941438a13141e 0xc8c1cb826d050a) (w 0x2cdc2bc89d49123 0x1b9446b48db8dae 0x14ec46d49d191a2 0x27be3728a0091b7)) (q (w 0x236c4e84a0793ae 0x60436b889491b7 0x236e50389d111b6 0x25e44e8c6e71405) (w 0x1aec0f48e0911b6 0x7dc10087410c4e 0xbec0e788910712 0x1aee06c8323064a)))) (q (q (w 0xd6450586d71425 0x236c14886ba91b7 0xc8454e828f01b2 0x57235dc1cf056a) (w 0x146c28e8bef04a2 0x131c21f856b0832 0xe240fb86bb0026 0x236c14886d31122)) (w 0xc8c54e828f01b2 0x73c15a8321064a 0x1b3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35),(1,972870438983245972),(2,1805979736741134342),(35,25942836127355921462632720756362311845709443399697),(38,1207024626472026125),(44,1121523314164293729),(48,8191075032088661450767),(54,113260906021007),(62,71333560125763489279221905),(63,1927573629621936148),(64,153824413075913878830497384359270262423572),(68,936845490254913678),(72,15237249312708716838931),(74,168797668150216573936684183447023500042246),(108,22655817968510189653874504884868308620328463040609),(110,1445708812874547232),(111,1040437078246555702),(112,1376313),(113,136904701567177),(115,693272114071808711919443034120),(139,549711270910478344306996461710),(147,837758051981418645),(150,12544240884268099248148),(170,13134590746619634556964),(171,1157562001754292279),(172,2292162378420493901112137591865376),(173,900799097895395409),(205,9445786914167584972945),(220,8449622216635707965641),(221,37782916796576829731733536),(223,1693419987928686648),(226,12214526006),(227,160535408902181),(234,2793753),(237,99136086627470547662479430),(242,8560329705973257519272),(247,8634116660276118233255),(261,14794766160564486242338),(265,12080308276),(269,940931148534558564588303261728),(279,77380587593332632860598448),(295,10330901836137660358676),(298,139104932995301),(320,1085496166010273969),(326,8855301951524280041616),(362,99136086640974748669124625),(367,633896029395852145253445492884),(368,9335178527112722612397),(369,1878056576125411401),(372,8117414157133615890577),(374,12987079838376688615455),(375,756683907134595081),(377,1265564827779727392),(378,623990091857092150154440712347),(395,1121518367436087446),(398,1139539361270243502),(403,1053948428361777309),(411,9298023808193998979227),(412,8523364151435908554902),(426,120897230824728158263427102),(428,1053948428495978655),(431,7969862721992052097160),(434,1842008533760098310),(453,7969961801734012739732),(462,12101573076292473528387),(468,262473514794756239832910438466),(485,12027736546106405347334),(486,12027736550504854511622),(506,140754200436967),(512,1044953874766045382),(519,15053020595190753755202),(523,16912449623),(539,4868332964281059952614886513688712),(544,138554573168781),(563,8892371093253319286929),(577,2271892346101135253292025345753104),(605,32644834507276464907911188),(616,240188175866946180767973277704),(655,999917878962200726),(692,1135030266232471708),(694,3088737),(706,2555846082063747991168796903096350),(714,8560320698775009566884),(720,9335106467317849448593),(729,8302003222551192674454),(731,9335178524913900683425),(741,77379554490087314904318097),(744,15436906723),(761,7674566194725924225164),(762,136904768675993),(778,1026930674659958889),(805,76171182140357687318487176),(808,138555311210682),(811,13134590744420476887108),(812,37783101241484723672686624),(814,13429734148748914294828),(815,307042983687519092713074475057),(816,307042076661112988414421516332),(825,1080994217999302828),(826,1135039063399170220),(827,1135037413527748780),(837,13503521126143398363182),(842,131957436235982),(843,131957436039342),(844,131407076245678),(896,1013428127551529110),(905,9335097462319832473764),(916,8762315419703491873508791253598240),(933,1751936541212688390),(934,138550679953532),(935,1769950939722170374),(936,1787965338231652358),(937,10367362937489166041120),(938,14352044302795457003554),(939,1823994135250616326),(940,3318039),(941,9924825742699498405954),(942,5213203265182545509298726564601992),(943,1878034033720860692),(944,186930197864468),(945,810733700538114069),(946,1157562001888608368),(947,3547445),(948,232759024105024499357919133704),(951,3318025),(952,18777495616067495222833151021032742918),(955,3318029),(956,3481873),(957,3547409),(958,14499618255385133416482),(959,77380587521266241387331744),(960,212945636025510547506212257798),(961,1153060608666992819),(964,3449113),(966,3514649),(967,3547417),(970,3350811),(971,3416349),(972,227799103182078234648912281620),(973,3514653),(974,3547421),(975,3383583),(976,3547423),(977,187475122028636),(978,3252517),(980,14352044320389790793794),(981,990910679573217349),(982,14610298719827390726178),(983,14794766178158820032578),(984,14905446625006743552034),(985,15089914065743839068194),(989,136904701452441),(990,3121461),(993,1044961022799282313),(994,1031445275377049801),(995,3579051200252807127069),(996,279805884528888644087987830792),(997,8634116662475879710870),(1003,3547457),(1004,3252551),(1005,77380144839928223144255648),(1007,3318087),(1008,3318109),(1009,13422485576),(1011,309519165702320285048851537928),(1012,9335178522162772680869),(1013,3514697),(1015,14942340130748496445506),(1016,8892362091552025682056),(1017,14610298737421724516418),(1018,1117012568181407864),(1019,77380587633869427754893516),(1020,13909137799641668452384),(1021,1040453574143418569),(1022,154487088513044),(1023,187475121897532),(1025,3514709),(1027,136904768659609),(1030,111225787599526599590420497),(1032,53199193175658590463164552),(1033,8855473082259450224692),(1038,136904567349449),(1039,1026930674659663941),(1041,1878058225996693540),(1042,3449189),(1043,3481957),(1047,999917329072070806),(1048,2271899778577775274351287710793772),(1050,34894767841059528424976400193305442996530736103458),(1051,100059920719903),(1053,15053047628335000698926),(1054,14130714927699528908848),(1057,3481969),(1058,100617462030484),(1061,1080989263351193705),(1063,36573843258876829008003104),(1064,1535786853541388356),(1068,1080990362527146085),(1069,810733703222796349),(1070,1711436585125814325),(1071,2531609),(1076,72846562326919316090921136),(1077,77380144799411771899838671),(1103,1139534415213011092),(1108,548888),(1121,169882667515960),(1153,12101681162682389569604),(1154,186922681524277),(1155,8117436686676624883865),(1156,8892362086054467592393),(1157,1085494517078286505),(1158,139102919524565),(1159,1878069770868924493),(1160,11806208971939372064785),(1161,1139547610493493464),(1162,38387453493345594139607071),(1163,53174799359225511359639995601284964372),(1164,3136248264494130839572),(1165,13134644792564009181220),(1166,3579051200253008257049),(1167,1044934630695026837),(1168,77682819084263437972709545),(1169,436900846605934617),(1179,1126026915805282482),(1200,1491011),(1220,981897982156210240),(1226,1139547610493493461),(1247,981901280825409620),(1256,15436070967),(1264,67707705080688879280005216),(1271,138553901154391),(1296,96716463916146683877253149),(1297,126034354072502719222325301),(1298,5132068674705623946038599567777845),(1299,2892057),(1300,12148121757),(1301,104465887043734),(1302,8855337954475728445489),(1303,103366241099933),(1304,563009333223923732),(1305,1117003217701371920),(1306,3416421),(1307,34156213174255431426113604),(1308,11363577188362517651481),(1309,1044931881915940873),(1310,3383639),(1311,3416445),(1312,14056855885013754445856),(1313,1589839395522650204),(1314,4612172460519766851616),(1315,16040198287),(1316,1071984270166614182),(1317,120960776315090),(1318,120960977666261),(1319,66498963579883554308522124),(1320,3383679),(1321,131957435981998),(1322,972894631594893493),(1323,37783101313563760603562032),(1324,314474553079800153585719410768),(1325,11363464596172608610329),(1326,11363487114170745462809),(1327,981885336094474395),(1328,1157564209166024768),(1329,8006697641899207491636),(1330,8006751685094735937600),(1331,9187550532977523703905),(1332,9150310206077084893214),(1333,1445686270268571668),(1334,1157562001888608320),(1335,936835044424687758),(1336,29319919505397767626555414),(1337,38387453493361538668937248),(1338,1932097572764778528),(1339,1445708813008764960),(1340,1157494381789249600),(1341,1153058408301666473),(1342,3416405),(1343,2892117),(1344,8707894651363880632489),(1345,1535780805421957152),(1346,8560329705973257527465),(1347,68309917077839401898655768),(1348,3514721),(1349,29319845709414272392757277),(1350,2629941),(1351,93391917921215851992055840),(1352,14130642861308592652320),(1353,11363577186163292930073),(1354,1878031834496139284),(1355,8523368657784919367830),(1356,3449173),(1357,1013428127752511641),(1358,117110136520873),(1359,1139528917520589001),(1360,314470018906806646048475709472),(1361,1153058409979486409),(1362,1053948428160475305),(1363,12986944724889504325663),(1364,136903694819497),(1365,2150158270771006118241827568320546),(1366,9445872513898734166197),(1367,864776896871931929),(1368,123314344747336099095494722),(1369,990910129817165977),(1370,16643981399),(1371,77380587561800835915980974),(1372,9335025395928627650708),(1373,824256600089026713),(1374,756693258621624350),(1375,8117540287063864549524),(1376,8560262140434176327816),(1377,1053947328648847525),(1378,3416373),(1379,9445872508950931939516),(1380,9445872508949925167261),(1381,18135953568264067204956180),(1382,2793781),(1383,3136252768095167610900),(1384,25692182716769110367436820),(1385,977391630326628438),(1386,977365239832690760),(1387,2924885),(1388,3837377677627759034388),(1389,8781695141206178586793),(1390,102762421323924269040902169),(1391,855784546259771542),(1392,229253879201812),(1393,29319845709414273399390228),(1394,1153060607593250925),(1395,8302007728899599098006),(1396,116010759012502),(1397,9335052421375286984858),(1398,77380587521269540660576461),(1399,27808430049848174638710804),(1400,972883634532098201),(1401,13422362679),(1402,1715904447135522836),(1403,4612100382582213353492),(1404,4612122898381125427225),(1405,3121509),(1406,169882935853116),(1407,37782326334113491791937556),(1408,1711436584387518493),(1409,36890498926227297430136111252773191822),(1410,1445688469493293076),(1411,1040449173949046870),(1412,15348200035464847687728),(1413,3121473),(1414,37782326356634788933599264),(1415,972865490979594376),(1416,562996686424023069),(1417,3023201),(1418,105565331120192),(1419,136904768659657),(1420,10201260056),(1421,72845455256526777146785932),(1422,1121523314164293758),(1423,711652310518341665),(1424,972894631594852445),(1425,96718751334929821528752159),(1426,96718751479049957943935007),(1427,3449161),(1428,75264192600710592740270276),(1429,2453374650066725551208452731874227051252883464),(1430,257520848090832965900962103304),(1431,623994323983129723818510745796),(1432,37783101282028116576272420),(1433,117657945759768),(1434,4612172460519766851664),(1435,4612122919274463854624),(1436,4612122918174146920480),(1437,623994323983129723818510819532),(1438,9445818439364506919072),(1439,1878060425221546052),(1440,32644834507269867032854596),(1441,100617461989524),(1442,1153027620096827559),(1443,99136086640987943144570948),(1444,75264192569184845861290136),(1445,4612122919272651685917),(1446,1062977070912282788),(1447,1139531116677685405),(1448,100065759715352),(1449,15301640279),(1450,1535784654316535844),(1451,9335097462319832735940),(1452,1139538264443338957),(1453,1139539361270186141),(1454,279805582297411222430007156758),(1455,8707709976289488314508),(1456,229254349103172),(1457,8633941018241987166356),(1458,1053942930132549804),(1459,139100503318685),(1460,1139534965237235890),(1461,1531277205324603421),(1462,154487558414356),(1463,12987016787982039982112),(1464,140754200436965),(1465,136904768676053),(1466,77380144839928223144083613),(1467,1031445275444158612),(1468,117661971939383),(1469,8412616123095850721344),(1470,1535780805556273184),(1471,125356540420196),(1472,19647332235249631598247968),(1473,19647332235249631598215188),(1474,1531274456545533977),(1475,12987016787981905764384),(1476,1153058409375523029),(1477,37782916652445147639250976),(1478,1376343),(1479,131953610186864),(1480,75263934305763913476087968),(1481,12214845527),(1482,1491031),(1483,15975132587005468377096),(1484,9445786914166779666589),(1485,12987016787982039646225),(1486,12080046132),(1487,1531279404817883209),(1488,100067638763572),(1489,1121527164602982497),(1490,3121493),(1491,37783101282031965672382484),(1492,574473397570256378651057291349),(1493,37782510954696408232853535),(1494,37782326446708430479990809),(1495,563009333559468052),(1496,563000536660934676),(1497,4612122914324849532953),(1498,126039077015523863183728732),(1499,67102393593621030745907350),(1500,208919893876828),(1501,117659824807988),(1502,14362329143),(1503,7932964725840985636894),(1504,129757943210210),(1505,8412616116498780954676),(1506,4612100385330992422932),(1507,12617949362),(1508,594282856124500891624589729940),(1509,8412616117598292582454),(1510,8781695141208057634985),(1511,12617965749),(1512,4612100396326712680473),(1513,1139547609352544449),(1514,106115020169373),(1515,1044961022799683748),(1516,103366375415972),(1517,58035080926042198874169369),(1518,29319587378422851043532808),(1519,1044961022799544501),(1520,11363577185613537116185),(1521,11843489769653738348552),(1522,257520848017045989605989679112),(1523,34155733486841473699938324),(1524,229254349103124),(1525,125906229543069),(1526,3579082728199984250900),(1527,1053948428361834670),(1528,1040441476293132342),(1529,1053946228801650845),(1530,7121298999746992791697),(1531,45639163551971814829924372),(1532,257520848017045989606124191776),(1533,279804977834523939713378205728),(1534,14362001463),(1535,14362787926),(1536,75566055071195379098968221),(1537,10330793705214771929108),(1538,1531279404348022804),(1539,279803768724205352552310767636),(1540,29319587432472643843104788),(1541,13171443683126738976776),(1542,227806659411186194648897077268),(1543,7379400237759766667285),(1544,1062977070778040389),(1545,99517749108884),(1546,819754092590473241),(1547,864791196093325337),(1548,139104932995304),(1549,14362673279),(1550,139104932921537),(1551,117659959025718),(1552,3481929),(1553,117660630114368),(1554,2695449),(1555,2629913),(1556,11843061914494528831508),(1557,160950945523554989120541605908),(1558,240188780772708466185849970720),(1559,16107044951),(1560,16107880560),(1561,1753256),(1562,6715317457704702353462),(1563,136905372664001),(1564,8744621485983115149468),(1565,14227791956),(1566,62870525954605979326881928),(1567,314474552304843223513531080736),(1568,37783101264017566357487648),(1569,8855401035658515103825),(1570,4612100382582011887636),(1571,62870636653085369849487502),(1572,4612122919271846371357),(1573,972870438983278745),(1574,1711436585461653596),(1575,124258908332187),(1576,1711436585461260333),(1577,96718234826099057001496593),(1578,14362771508),(1579,67707815851231911959928985),(1580,14363033684),(1581,720662262310944913),(1582,309519165702374326594508857369),(1583,8781695141208258961583),(1584,68010194893611054251901087),(1585,68010194893611054185111712),(1586,96718677547953526690521113),(1587,4612172462718655832137),(1588,4612194980716792684617),(1589,37783101282028116576018457),(1590,1711436585461653564),(1591,37782916828106975731023932),(1592,1121526065091354820),(1593,562996686692261908),(1594,68725181423645),(1595,113260906135695),(1596,69823731201487537983512728),(1597,12986944727638283100185),(1598,1531292598487195673),(1599,140754200305879),(1600,99136086640974748803276808),(1601,17613853160286055090968586459025743899),(1602,140754200305877),(1603,136904298897601),(1604,136905372795105),(1605,136905372786913),(1606,105565935476894),(1607,1044962122512515238),(1608,1121523316177813670),(1609,136904298913985),(1610,2576140873485644109582156943425570),(1611,869295345343258793),(1612,1013430327178879174),(1613,27808429941757935089778696),(1614,136904567234713),(1615,136904567431369),(1616,562996686692261913),(1617,9445746381770938777757),(1618,2109568691251538281200733216997384),(1619,11363577188362450542617),(1620,77379886400860857709101201),(1621,116010624778388),(1622,1121524414145945769),(1623,136904701649097),(1624,9445602261084499468448),(1625,126458804109511),(1626,99517748904073),(1627,562996687027806228),(1628,972877037261029529),(1629,77379886400858108460269725),(1630,77380587521266241387438240),(1631,703177750965524787600768081940),(1632,77380144839928223479627935),(1633,102767107283359978630840340),(1634,77380144799408473029337248),(1635,77379554476576516559077533),(1636,972888031169323161),(1637,118757994471574),(1638,136904701681880),(1639,1153058409979633880),(1640,1121528813870391512),(1641,1031442526463664276),(1642,138001327235220),(1643,9335137997463043367072),(1644,1040435979809603759),(1645,84626873647068122326442006),(1646,75564874335441879613825181),(1647,68010268703105347361185942),(1648,1013431976379195542),(1649,12617949321),(1650,66497856896837421320347796),(1651,1121523316177797229),(1652,124807187701924),(1653,99136086640974748669059080),(1654,124806717800596),(1655,77380587593332631719485585),(1656,1130533264211607716),(1657,9298185943824139460677),(1658,67102393539577835217404049),(1659,864796144500588702),(1660,1711436583582269469),(1661,9298023808193663434908),(1662,125906229543060),(1663,131403921899695),(1664,100617462079638),(1665,864791745917075606),(1666,77681785940487368946647176),(1667,96718751334932020552007711),(1668,8191178623676855869590),(1669,9445602261084432236694),(1670,106389641527147772022104089),(1671,72846082459336082153635976),(1672,8855301943827497287845),(1673,136904298922177),(1674,77379886544978794094362783),(1675,5608458778881888428056),(1676,9335065929974743187604),(1677,1139539361538744494),(1678,136905372786904),(1679,972894631594459273),(1680,972865490711117969),(1681,2031703),(1682,9297978754048064987190),(1683,9298194926832661831741),(1684,9298059818841827450941),(1685,136904768676041),(1686,6493974569610130817105),(1687,84628386334138555909193748),(1688,2535581006341135288118527773671456),(1689,77379886400860857910403217),(1690,99136086640987943144554504),(1691,240188176051521727687804821529),(1692,139104932995241),(1693,1265562078530797588),(1694,227806659411186194648897060872),(1695,96716463925153332906426393),(1696,140754200223957),(1697,1053948428160475281),(1698,46527199029472871310506186181634629652),(1699,14647012062339642105879),(1700,123314603042287727034376258),(1701,1130522268155822230),(1702,12986944727088862855199),(1703,1657386792460812336),(1704,3023129),(1705,52896666541324006669254792),(1706,869295345343127702),(1707,968380035039117471),(1708,12544222866020157857817),(1709,74961333785352945877303326),(1710,1531277205727518788),(1711,12987079838376621506589),(1712,12987079838376621940768),(1713,869299739899117598),(1714,84627943571735746252578835),(1715,3579091739247865233428),(1716,1153060607593251003),(1717,1040432131183288470),(1718,990910679573217461),(1719,9150589481488032718968),(1720,626472621212277855036726567032),(1721,136354877923448),(1722,9150553444994096554104),(1723,119860593524862),(1724,7674750854955969781905),(1725,12987016787981436035104),(1726,8781695141208259223753),(1727,77379554481080115246923921),(1728,12987070831176964505632),(1729,208924121587772),(1730,990910129817329812),(1731,160950945671164970507236982804),(1732,1139542110049312935),(1733,208915598762076),(1734,1711436584052072507),(1735,31435797858558812415623188),(1736,1139516820879220884),(1737,3088665),(1738,3189390417520020448685580660267959151621275666),(1739,980480551227314684194674253890),(1740,1139516820879220900),(1741,86441664311034065799340054),(1742,13134550210374026240068),(1743,154489504727096),(1744,8781695141208057897161),(1745,990910129817288852),(1746,532355325019664381411561349136),(1747,99135754568056224505602065),(1748,1531274456545304595),(1749,990910129816895557),(1750,3088713),(1751,8043649713130834206875),(1752,7932955736241568268447),(1753,999917878961922198),(1754,96716463898127886784397343),(1755,1603340298196131908),(1756,537330359471007975213752328289),(1757,2150187984959095415146879673450502),(1758,8892375605650314944687),(1759,9445602263833748308143),(1760,257520848090832965900827885576),(1761,67102393539577285327372433),(1762,11843061914494528815112),(1763,1589840494832894014),(1764,9335169515514481582200),(1765,76473266007791356970631325),(1766,9150553435095270621214),(1767,10367538587771379154952),(1768,1535760462040702996),(1769,8781690634858913194150),(1770,70126220906306276918108296),(1771,9150670547930928717944),(1772,1134993975838253151),(1773,309519165702428384634585186336),(1774,100617461145637),(1775,38388006895682649101434911),(1776,6936696433977169379421),(1777,122408425186410819356295234),(1778,119688342092277903713206338),(1779,16644882519),(1780,1121517267924459668),(1781,972894631594598548),(1782,12987016787982039638033),(1783,111225787599528250737033264),(1784,12987070831177568526368),(1785,4612122919273993863188),(1786,9445602263833278390417),(1787,999917328869679127),(1788,240188780329855988082560630792),(1789,70126220933327874010955926),(1790,9297978721614351212598),(1791,1878069770600489028),(1792,869294244891959444),(1793,72845455265533976401526924),(1794,972890232944378001),(1795,62870636662092569238446220),(1796,72845455265533977341075596),(1797,1040432131183337631),(1798,8634035592734449189021),(1799,9445872508950931742893),(1800,131957436063918),(1801,37783101282034714451451940),(1802,871608923411475773052359835680),(1803,8301994206003069091976),(1804,96716463916146683206172689),(1805,12986944721041146249247),(1806,855784546461147305),(1807,75264413966151874183225470),(1808,70730462455183607613472964),(1809,122608969900183),(1810,140754200223897),(1811,4612172460519766360093),(1812,12986944728737324933137),(1813,77379554490087314904653984),(1814,139104932864216),(1815,77380144799411771899830473),(1816,990910679573143709),(1817,7674566192526900969608),(1818,1376377),(1819,972888032578633881),(1820,139104932995288),(1821,2031784),(1822,69521204589670402100879510),(1823,1884328),(1824,130870905739045294737457183),(1825,1121517267789873300),(1826,4464621025926817800248),(1827,139104932864153),(1828,9445872513900143747292),(1829,1121517267790143636),(1830,1044961020786016365),(1831,76473450434700800018350225),(1832,1747438439814529037),(1833,140754200355045),(1834,3984965149813551693844),(1835,14093884491596093440062),(1836,75264155563089663045582945),(1837,15680241429891131244592),(1838,972895731307823254),(1839,115457101755155197662339103),(1840,16644751528),(1841,972895729294246041),(1842,77380144830940816776732848),(1843,1711436584052072501),(1844,1607853793696514108),(1845,11363577188362517651485),(1846,9445872506202152771741),(1847,14020088508101866037301),(1848,309519165813126863475016474677),(1849,139104932790465),(1850,7969898756286629200020),(1851,9445872513898734166173),(1852,4612122919271846379549),(1853,1697910392141512736),(1854,4686035998005518393373),(1855,131404995559591),(1856,9335025395928627650713),(1857,7969961822626344386713),(1858,8449581680390569533588),(1859,279807698175895011507852148768),(1860,70126220906306276448305288),(1861,250093207781356229803358027796),(1862,9335178530960543547549),(1863,8892375602351042011334),(1864,1121528813467664553),(1865,309519165702428385735371628561),(1866,972895731106570390),(1867,13023838211936606199833),(1868,554664543258047190599768195222),(1869,6235715653377287422097),(1870,11843246591219194896409),(1871,972894631594926228),(1872,237502900961340),(1873,12986944728738600329247),(1874,12986944728738600050713),(1875,118760477499542),(1876,1153058409308528856),(1877,96717644530285399425548319),(1878,131957436178606),(1879,1121528813937500375),(1880,9335137996365948010660),(1882,84627500849877976820662289),(1883,136902687924377),(1884,1387190602873372725),(1885,11363487114170745462804),(1886,235303609368632),(1887,1139528917520195737),(1888,1153060607593439420),(1889,96716463925156082222358553),(1892,1044962122512498852),(1893,1139534415481462938),(1894,8781695141207319584934),(1895,111225344864159680946511889),(1896,136904701575337),(1897,140754200223945),(1900,62871706577752443885592712),(1901,72845344589573134576918664),(1903,96717644530288698296041501),(1904,69521425955105635693084872),(1907,999919528296767638),(1908,991299),(1909,2031683),(1910,100617462005910),(1911,72846340934460285912645768),(1912,8560329682331811217544),(1913,16711876713),(1914,140754200207513),(1915,1008928926910234782),(1916,15436079171),(1917,1008928925903593630),(1918,1121528812661973145),(1919,139104932995303),(1920,1031424932129874068),(1921,1040442026183934116),(1922,8006855311323519402150),(1923,7969930299079227113617),(1924,126459138834519),(1925,131957436039345),(1926,1031427681311695017),(1927,3579091735397427044381),(1928,1153058409375604949),(1929,4612172460519766794272),(1930,10330793692020162609172),(1931,1040457421293019305),(1932,959367338091905181),(1933,711647912471830561),(1934,819738699427684405),(1935,123615801299355078483943430),(1936,1693419987324641333),(1937,96768366002317),(1938,96768366002325),(1939,12986944728737324982289),(1940,1044930232648515729),(1941,12987070831176628568093),(1943,1531292599292960788),(1944,1040435979809603753),(1945,12986944727637813362705),(1946,851275448671584405),(1947,1031430430090764457),(1948,125906229543065),(1949,131406002454727),(1950,70126220951341722899112102),(1951,13577880060690827116624),(1952,1121528813870293145),(1953,104466155495590),(1954,1153058409375604937),(1955,1950091627758788644),(1956,131957302001805),(1957,9445872513899069669533),(1958,77379554494593114159308960),(1959,105181121517887267174752284),(1961,1121528812796551337),(1962,140754200436905),(1963,136905372475561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722853,get4 s2722853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ac00d86330881 0x3d2128c3bd17ae 0x9444f08db901b2 0xc9462b84ed0a0a) (w 0xdc0e782b519da 0x15ec4ec40d98162 0x15e448042518b02 0x25e21c4c25111e2)) (q (w 0x10fe36b84198dba 0x287428ec6e113a9 0x25da448c43f0d77 0x1b5c48048db8dba) (w 0x281e3718a1c93c3 0x1b5c4f44a0f92ea 0x36e636d89c898af 0x2724759c6e113d1))) (q (q (w 0x39a673481549d8b 0x3b1e43c81811181 0x3b1c0b5817510ed 0x120423e89ac9d8f) (w 0x3b5e7a685c69dab 0x1a94355821f0cc1 0x38660c28e188cc3 0x26d44e485331bbd)) (q (w 0x16a276ec5050a16 0x2a241bb814700e2 0x219c43287d70f42 0x1c60b9834d0e12) (w 0x26d477e87471de9 0x272412880710a66 0x5cc76e80ff034a 0x2ec381836b13b2)))) (q (q (q (w 0xdc05380cf11e2 0x3b740bb89c880e3 0x221c0d080ff0a16 0x23c4053803700e2) (w 0x1caa038c9d9019e 0xf4c64c4251907a 0x3b761d98f06907b 0x3b8e24c848d0835)) (q (w 0x3b963fb866f0e3d 0x169a77ac6cf098d 0x1bc2783c5ab0842 0x46414f2d8e5a) (w 0x11e00080469907 0x1d2a64ac0011929 0x4002474b8002 0x1d3e000874e800b))) (q (q (w 0x1d421b2c00106c9 0x43ab47518002 0x1ec600087b08eaf 0x1eb23d9c0010f65) (w 0x43aa47ad8002 0x1df6000877c8eab 0x1e02105c0010415 0x441a47818002)) (q (w 0x2aae0008aaa906b 0x351a04ac0010129 0x478f4d478002 0x3c7e23486c68003) (w 0x3b0a7a6c46b1555 0x18dc37b4ec3869a 0x22ec27689d49ea3 0x13ac28288ae9eb3))))) (q (q (q (q (w 0x18dc4f54f599eb2 0x397c5004f5b8c56 0x13e44564e5f942e 0x14144e04f5d936a) (w 0x1ebc4054f5f9172 0x3b0c54682a09ec3 0x841b24a8d85ae 0x47404d8143028a)) (q (w 0x50c01081448137 0x27400081090043 0x1e54404809b1e9e 0x3c1c225840f0f52) (w 0x1e7c32485a70b56 0x26e3ea8a890f9a 0x137c261845d1ded 0x187c6be411d8952))) (q (q (w 0x12a474c83169013 0x35f66f480d30a96 0x1bdc27c86e113a5 0x98c5554e999172) (w 0x306445e42638906 0x1bac7ac8f5c9def 0x17fc5248f049e9f 0x24bc0f0862b0dee)) (q (w 0x3c166f489651376 0x18ac60c8b171885 0x275c4e689b51262 0x169c2d585251e0a) (w 0xa741ba87d51512 0x35f44e64c438126 0x397c4b688b51376 0x38437b863d0c56)))) (q (q (q (w 0x310c5468b811e9e 0x19e40bb859b0276 0x1b842c0834d0e56 0x310e04986e30dbe) (w 0x2e047a78ed101c1 0xd340bb8d7d951a 0x397e36f89bb0dc2 0xf4c01283e91341)) (q (w 0x2c9c2ff81fd077e 0x17642ea81e10c56 0xdd45c5892f0fa2 0x26e472f81c1053a) (w 0x37a44b289bb1746 0x1b7c1a6872b0cf2 0x2cdc29280930dc6 0x397e0bb85811886))) (q (q (w 0xefc01283e91345 0x2c9c2ff81fd162e 0x17642ea81e10c56 0xdd45c589310fa2) (w 0x272c6be81c1053a 0x259c4e689b51746 0x19e40bb8c431cbe 0x1b842c0834d0e56)) (q (w 0x13822eac6e30dbe 0x22ec7ac80d3023a 0x25d42cd813b151a 0x1b844ea84a90dc6) (w 0x340fd45d98dae 0x28541448627151b 0x26bc714847b112a 0x368c2618f5909d2)))))) (q (q (q (q (q (w 0x24fc4ea84a903c2 0x2a242d385ab0a4a 0x70414e83750faa 0x27fc4ba89c30bb2) (w 0xd340bb80930baa 0x1b5c36f86e10b02 0x2bc08e429d8dc6 0x7847ac80d31d06)) (q (w 0x27fc4ba89c31176 0x1174656411d93aa 0x34c254831709c2 0x25b445a89cd0bab) (w 0xb122ecc6f70c56 0x18ac0698c439492 0x25944dd88ad03c2 0x4747a785d9136a))) (q (q (w 0xa745c182d701c2 0x19e40bb859b0276 0x1b842c0834d0e56 0x47637186d70dbe) (w 0x11542308a6f0519 0x275c1eb81ff1832 0xdac038850d01e6 0x28c6c3407189b2)) (q (w 0x234403888af05ae 0x1bdc05d8c8d09b2 0x17fc52482c50582 0x1c61b581e10c56) (w 0xa7616b80a31705 0xdc2ecc0a701f5 0x235c45a84f901a6 0x19e409d8071139a)))) (q (q (q (w 0x3c3c36f86e10e56 0x5dc2c0811d053a 0x13e47684071869a 0x22944b3896d14df) (w 0x1b8c36f86e100e2 0xd340bb811d053a 0x269c3dd88b280e3 0x32744f549a79746)) (q (w 0x176c4d388b51352 0x20d434f847b0d3a 0x112c04d8205040e 0x16ac78385330966) (w 0x28d45448d4d0b4e 0xdd45c187cf0faa 0x192433c807101c2 0xa7445486df0e56))) (q (q (w 0xd340bb8581023a 0x18040f0893e80e3 0x2b4c1e98a970d9e 0x56204dc9d501a6) (w 0x189c1df8a1508f6 0xb143688a490c02 0x5664ba893f03c2 0x173c0f086210bf5)) (q (w 0x5644f9893f040b 0x22ec069809b135e 0x1c44ea89ff12ea 0x19e40bb811d053a) (w 0x1b842c0834d0e56 0x1c637186d70dbe 0x25da04dcefd12e5 0x2594299811d9832))))) (q (q (q (q (w 0x11ec4b9863d0136 0x26c75b89628137 0x3c742c085a70b56 0x38416588711512) (w 0x1c443987d706ea 0x270204dc177069a 0x56631e89d30baa 0x14cc1d2865f0bb5)) (q (w 0x1b940ac45d59a9a 0x3d7c31e862b13fa 0x11ac23d89f10baa 0x16042d385ab1e0e) (w 0x21c4544886d146a 0x26c16b88a906ee 0x38431b863d0c06 0x1c443987d706ea))) (q (q (w 0x26a20acc177069a 0x18ac0ac865f8dbe 0x1f5c1ba80e10c82 0x5dc1a6807110e6) (w 0x22ac5b788b882b3 0x160431e864102b2 0x38416b88711512 0x1c443987d706ea)) (q (w 0x22ba0acc177069a 0x14cc4568b730dca 0x16ac23d88b91dee 0x13d4599469d8b02) (w 0x2a2434e88ab0dee 0xdd416b815910e2 0xd3403888730fae 0x2c0fc469d82ee)))) (q (q (q (w 0x269e0f0869f83fe 0x5642d3869d116a 0xdd416b80e10136 0x21cc3eb837704ba) (w 0x1c44388a89069a 0x197a34ec58102ee 0x18242ea4ad388f6 0x26c450089f508d6)) (q (w 0x2b4c74c8c19138a 0x8040ff81e103a6 0xb5c2d388a9146a 0x3adc783880710da) (w 0x16044388a890b56 0x38404d81590d3a 0x1f5c1bb825d06ea 0x5dc1a6807110e6))) (q (q (w 0x26c423e88968137 0x28b423d88928bab 0xf42ea8c191daa 0x2a242d58eb70136) (w 0x56434e858110e2 0x1f5c1bb837501c2 0x5dc1a6807110e6 0x22c2328c768137)) (q (w 0x1b0401e81a103fe 0x1a8c23e89c1110a 0x1c1c46789a10ca6 0x3adc04d8c490a66) (w 0x3842d385ab08d2 0x21c4544837704ba 0x4ec2c0886d147e 0xdd40ac869d100e))))))) (q (q (q (q (q (q (w 0xd3403888730fae 0x7846b9409b82ee 0x22ec021815983fe 0x225401e81588bab) (w 0x16042ea89af1e4e 0xddc12e88711512 0x22ec165897501c2 0xdd416b82d90136)) (q (w 0xd3403888730fae 0x189c6b9415982ee 0x35ca2eac47b142a 0x17544d7469d8c5a) (w 0x26c0ac85ab0d3a 0x2a241ba82d901c2 0x1c443988710fae 0x1c60bb8581069a))) (q (q (w 0x540088119026d 0x8cc11486c08137 0x17563a5876a82b3 0x1e446ca469d805e) (w 0x1dae3ab87510f62 0x1e460d0803d01f9 0x38b244bc6411a55 0x11ec12849f589e2)) (q (w 0x28b623d86aa84a3 0x359a569c5791acd 0x103a5b7c5710a4e 0xc9c6514c4986ca) (w 0x1c9c37d85669947 0x1b3438f4cad8e42 0x22e468b88aa9afb 0x365636c8a029a2f)))) (q (q (q (w 0x27c4674e5f8dae 0x4e274cc0a31d07 0x17fa11cc239046e 0x302c2ed4ef783de) (w 0x147e069851e9817 0x3bf610682110669 0x2d92345c2430d15 0x2d9616382c303ba)) (q (w 0x3122782c3071cd5 0x14cc75143a18742 0x132400483fa9893 0x195452b4f0f8766) (w 0x1fcc3ec83ca9e3b 0x3c9e06982c48797 0x12ee29f86550975 0x27ee4fd86df1425))) (q (q (w 0x3b827aec39f0979 0x18d47a24f5f8952 0x3d960f382c09ec7 0x3d270bc0af1c2d) (w 0x34c07e4f67814e 0x68405380f69ed3 0x18ac36b8a0a81ef 0x3dae1df81da9417)) (q (w 0x1936327864d1799 0x292a327c6e31425 0x3db62a98bcd8952 0x193649d8a0b0c99) (w 0x284a49dcae909bd 0x193632789710c9a 0x1eca327c0d101e9 0x2ac44b8c2fd060a))))) (q (q (q (q (w 0x284e0c483789417 0x13927b7c0d3058d 0x27ea7b8c0d515d2 0x19fc555464d8c9a) (w 0x27ee6ff88168cff 0x27ea7b9c3a50b46 0x28c3af49fb874a 0xdea7bbc2d71eeb)) (q (w 0x3446654dc59b8a 0x1ca27bdc1991ef3 0x28c60247298fae 0x3dfe17d82a29efb) (w 0x16b27c0c0bf01d5 0xe8e23983a31b3a 0x9ac014874f0f6d 0x31862778c609b3b))) (q (q (w 0x17127c1cda90f01 0xc0c3834f85893e 0x3e2613283729f0f 0x16127c5c5310b59) (w 0x10843564f8d88a6 0x112422783e49f1f 0xd2c1a087b0889f 0x3e4e1ae83969f23)) (q (w 0x2dda7cac00d01fd 0x4c09c4b77816a 0x3e6610c82a09f2f 0x1bb27cdc0371ecd) (w 0x2bc07d47f98ff2 0x39d627b8e749f3b 0x1aaa7cfc7671e09 0x33e2229c4530892)))) (q (q (q (w 0x202c2a04cf9861a 0x10242a047af8f5e 0x364400a8d989f43 0x3e8e3528a049b23) (w 0x3e9618281c30551 0xb0c1ab835b0429 0x11443524fa78c9a 0x14b43f94447888e)) (q (w 0x156c46a44518a7a 0x156c466453d93b6 0xd243d64fa9934a 0x10147d04fab867e) (w 0x1ebc2168f8e9f43 0x4827c7c4530a2a 0x1b242f24fad8096 0x173c30d85e49f5f))) (q (q (w 0x85632682149f63 0x2cea1acc64d06b1 0x19343e54b3b8c9a 0x2e663268b988f97) (w 0x2d6a3aec64d0eb9 0x19345f94b5b8c9a 0x2cbe3268b2e97e7 0xc9a5f7c64d17dd)) (q (w 0x193465d43278c9a 0x33063268cc09977 0x2b0a3edc64d0fb5 0x19340cd4ac38c9a) (w 0x34563268d148337 0xc7268dc64d1a35 0x19345b1431d8c9a 0x106e326841a96c7)))))) (q (q (q (q (q (w 0x2ada654c64d1951 0x19346a14ab78c9a 0x38363268e0c9a87 0x3882140c64d0501) (w 0x193466b4e218c9a 0x2dd63268b7499af 0x168216fc64d05bd 0x193469945a18c9a)) (q (w 0x2a963268aa49a67 0x3b8a6e5c64d1b95 0x19345b24ee38c9a 0x328e3268ca296cb) (w 0x7ba77bc64d1ded 0x6c446941ef8c9a 0x1cfc3ed464d8346 0x3ece1a187b08fb7))) (q (q (w 0x179a64dc0251935 0x3ed631981cd0cce 0x2a927dbc3191549 0x3ee61cc839306ae) (w 0xc6468d8aa51961 0x28c4524cb19f72 0xc243864fbb928a 0x3b263108ec89f7b)) (q (w 0x3efe17e83050f61 0x3f0645880a3129d 0x17b27e1c18510ed 0x255a7e2c6330cc6) (w 0x228a7e3c8b90146 0x3f263b1889b014a 0x23127e5c03d01fd 0xb4c4524abd957a)))) (q (q (q (w 0x7447644fcd85ba 0x9c413e82149f9f 0x3f4e0628cda9fa3 0x4cc02a810d0429) (w 0x2aaa7eacb5b0272 0x7445ec4fd78692 0xd8c1b082149fb3 0x3f6e78b8a0286c3)) (q (w 0x26227c9cfb71f25 0x2cc44d49898a9e 0x3f7668d83909f6f 0x8527efc6d10591) (w 0x14d44714fe186ae 0xf147ed881e9fc7 0x35aa7edc3bf07ba 0x339410a4fe5851e))) (q (q (w 0x1b445424ce596b6 0x3fa63168fe79ad6 0x2ab27c9cf931f71 0x7fa66ac32519aa) (w 0x67c7c94fd19fa2 0x2a941004f938e6e 0x3cde0e88f370c72 0xd927f0c35b1fc1)) (q (w 0xd8c56f4feb8132 0xc7412481f69fdb 0x3c5c52982049fdf 0xfcc1498fd09fe3) (w 0x18fc0f08fe91ad6 0x1ccc24585c89fa3 0x2dd639f8b749fd3 0x2ede1b08bb70429))))) (q (q (q (q (w 0x3f9a7f9cd1b0725 0x1b6445a4fe78c4e 0x88611081c69feb 0x3ee465d826d064d) (w 0x33c0cc80f89f73 0x3fe637289529fef 0x3cf63158f3d0bf9 0x19047fdc5070ded)) (q (w 0x3ffe52985fa9ffb 0x400646f80a11175 0x3e2801c6df12a5 0x22fa802c1a50a16) (w 0x2112803c8e30142 0x4026370895d0126 0x2d8a805c62b1509 0x40361478c131f4e))) (q (q (w 0x403e0d5873d1f71 0x3fba5f7cc9717dd 0xac3f342ab8556 0x14cc5694c97874a) (w 0x3fbe059884495a7 0x3cd615f8f3506c1 0x1bca808c7391ea9 0x3cd406b50138c82)) (q (w 0xa3c1608bcf015a 0x40563728a029e6b 0xbec3728c7311ad 0x77480bc31d13de) (w 0x40244228f3503c2 0x3cd65e784cb1fde 0x2f3c6808fe5202d 0x3cd68048fef1e6a)))) (q (q (q (w 0x1a7a5f7c28f17dd 0x84a7f7c63d04e2 0x1cbc7a54f359e6a 0x117c7e883d69e97) (w 0x2a1437b825714a6 0x1b44163862b1492 0x18ac3794fd1858a 0x405e0e68712a013)) (q (w 0x1fd280cc68f0bf5 0x12643fa501b8a92 0x62c799501d891a 0x407e2c787f49e67) (w 0x1b0a7f4c58f1fd1 0x11ec54150218d22 0xe7c5b04a83973e 0x408e5c389ae96c3))) (q (q (w 0x852812c66f0429 0x132c44850278e26 0x3c346749026a053 0x7f41008247063a) (w 0x409e0d3838e9e1b 0x3cd63748f350389 0x40ae0548bf30569 0x2a0e29a81831505)) (q (w 0x2e7a816c7d71091 0x7447864a7f94fe 0x77c13781f89e1b 0x40c636f896ca05f) (w 0x5c2f450338dc6 0x1b94374896ca06b 0xa440e48214a06f 0x2fcc81cc2af056a)))))))) (q (q (q (q (q (q (q (w 0x195442884b4a077 0x40fe8168378a07b 0xac133875301d9 0x410613083788ea7) (w 0x1d4a6e7cdcf01d9 0x142c7484753830a 0x3ee60d58fb8a087 0x406a822c6370de5)) (q (w 0xeb42f6501b8ab2 0x190428750478cca 0x3f9c79d8a48a093 0x207a79dc1e11ad6) (w 0x218441285db1ffa 0x1b8450c865518da 0x3f9e79a83090e72 0xffc201845507b5))) (q (q (w 0x41360f08fd0a097 0x2d4c6918fe7082d 0x21741cf8e4c9fcf 0x413e24887f49c9b) (w 0x173c79ec1e11e79 0x132c37290519406 0x18dc7fd86e11726 0x414e1b08b649ff7)) (q (w 0x132c370904d2029 0x3f9a82bcb9520ab 0x1d127f3cd231ff6 0x24023a2cfe706d6) (w 0x14cc1c48bab0dc2 0x2e525d5c4cb1d66 0x3cd41848bab019e 0x18ac32089a8972b)))) (q (q (q (w 0x2e567f38b949757 0x1d165ca90570e89 0x3aca5cac57b1d45 0x2ecc58c4ea39fce) (w 0x1d1679a87451d46 0x3c12596c18b1659 0x1d1420b4ea3959a 0x7a612381e88e8b)) (q (w 0x26427f3c1c11525 0x1b7c4c24ffb8dc2 0x277282cc99120af 0x974355505b8dbe) (w 0x417e3408aaaa0bb 0x328272ac6551ca9 0xe9481e50618626 0x339e1cf8ce6a07b))) (q (q (w 0x418e0c384810b59 0x2dac29a817d16f9 0x2a941c18f4296d7 0x25e40f0869f0707) (w 0x1ba4501862b1322 0x1d1469186e10dca 0x2df63a88faa8e8b 0x61401582671b89)) (q (w 0xb22832c8951b8b 0x3dd43c3506786c6 0x41ae24986c6a0d3 0x41b63a28f551a45) (w 0x2bba7bbcf770f0d 0x33c45f40cb8196 0x1be2577c6e120aa 0x280c285906f8c56))))) (q (q (q (q (w 0x348c37086e5117e 0xe9472a50718e8a 0x18ac5d58f5b13fa 0x28c83686e50de6) (w 0x1d146918f3520e2 0x3d6e08781309cab 0x39544f7d00913dd 0x405272acd230e8a)) (q (w 0x14cc81e50718dc2 0x1f8c37289dd13fa 0x41b469187452012 0x404e69187452026) (w 0x411480990091e11 0x395672a87451a46 0x348a784c1cb06c1 0x1d1672a874513de))) (q (q (w 0x3c7a4f7c0a50975 0xfcc0ff4e558ca6 0x28c21f9c1e1150a 0x99c1bc4f1f8caa) (w 0x29dc836c18b2027 0x2872839c4810316 0x1b8453c50758af2 0x151c2ab87f4a0ef)) (q (w 0x60008ab0a0f3 0x395a19ec33d1f65 0xbec09c4fb3869a 0xa4c80c8214a0f7) (w 0x41f61b082c90da2 0x19b41d68faf0e3d 0x41fe7f083909f5f 0x3aca840c2870cd6)))) (q (q (q (w 0x3ace3a28d230e5e 0x25e42658aef0711 0x2b147f350838af2 0x3b443c3850f1e06) (w 0x133450180eb03c2 0x28c16b81890dca 0x12c44bc908301b6 0x29b4265872f1e6a)) (q (w 0x1c0c6918eb30af2 0x12d2266c6e90e8a 0xf1c1e08a7d0002 0x2a9c53888171fb6) (w 0xf14596400182ee 0x3d45018899004a 0x33c0c6904d1d36 0x132c04980011202))) (q (q (w 0x11ec3e388e3099a 0x29b43b28eb71366 0x1d1479a8eb30e06 0x3f6c57040019a46) (w 0x5dc5538a71102e 0xf0457789008783 0x11ec45484cd0002 0x22fc4bc8eb71366)) (q (w 0x3acc3818a6d0eca 0x669187450dc2 0x41e0c0bb20a9 0x1ba469186e112f2) (w 0x143c76890148003 0xf1626584b107ba 0x240444c8c3d20a5 0x31401284690902)))))) (q (q (q (q (q (w 0x3ac07785ab0176 0x201453e878f102e 0x16ac23783ca8f8f 0x1e3c51e8821099e) (w 0xf0407586e50f0a 0x10444c43c1933e 0x16ac0e084811de2 0x280c56288211526)) (q (w 0x3ac37287870f1e 0x12dc29883c10192 0xf144d986410f8e 0x1b843b2897911c6) (w 0xb5c374818916de 0x348c3a2872f0e06 0x45b580a301b6 0x41dc79a8eb3099a))) (q (q (w 0x63a287030db6 0x280a064c4750f5d 0x437086e52012 0x2eaa1e2cd230783) (w 0x238a1e5c6f30dca 0x2c4c2d54475814a 0x158c4c444cd8d4a 0x1bcc82486f4899f)) (q (w 0x1f1e1248ab68e8b 0x250a4c4ca7f0b45 0x3d121e0c6e10782 0xe6c1d04a3d8c52) (w 0xb045a28f648743 0xf043708a10954f 0x2bbe32089388783 0x3072596c6930429)))) (q (q (q (w 0x1bca5a2c3c10c06 0x2dbe1e08b6b8c06 0x173c3748f3d12bd 0x3adc4bd86131306) (w 0x262c1e084cb1252 0x3adc4bd4bab8e5a 0x2eac4c2860d1252 0xf045b7872d1316)) (q (w 0x24a25b7cb45114e 0x132c2588745168a 0x1b8453680db0b36 0x258a3a2c70316de) (w 0x2daa5a2c9690a0e 0xf061e0874514c2 0x348a3a2c6831555 0x184c50a43c18782))) (q (q (w 0xed45ef4b6b93e6 0xe5668d839496df 0x3b225d5caa503fd 0x342a5efc3b503a6) (w 0x11a61ec197019e 0x317a023c1250092 0x3ffc2fe4049849a 0x3b2633987249d67)) (q (w 0xaa27a2c1dd0d3d 0x182c4f5485f90be 0xeb45ab460b93e2 0x3d9633486c696af) (w 0x8527edc66b0429 0xefc5a04cdd99ba 0x412623486531fff 0x2d32829c36102bd))))) (q (q (q (q (w 0xd843e5461b8c36 0x415606780fc969b 0x409282fc68320bd 0xd8466e50258dfa) (w 0x1aa266ec7250cde 0x158c38f50838ca6 0x245447450858cda 0x422621a87f6a10f)) (q (w 0x2d6c39190250e4d 0x422e1738334a04b 0x419a844d0890e3d 0x9847df506783c6) (w 0x19fe33e867ea11b 0x158c24a80570885 0xba224ac66d075a 0x2c141b9508f814e))) (q (q (w 0x13bc41e5091868e 0x2a761478a9c907b 0x3ce228fc4ed0a3d 0x139c7b64f39851e) (w 0x411e31890469edb 0x3d7a117c733045d 0x6ac5ba4f5f89d6 0x37b62c08dec96eb)) (q (w 0xfca1cdc39b0751 0x1cd484043a98c5a 0x19fe324867e87e7 0x3cea840c331145d) (w 0xb2c8484f3b8c4e 0x34c63098d30a123 0x32126a7cd4f1f1d 0x13cc7bd4f8f8e5e)))) (q (q (q (w 0x33765ad8cdc9ef7 0x3fa849c5071c59 0x175c54950958342 0x1e1c53e84b9158a) (w 0xb5c0c480eb0baf 0x3fc412683a8a12f 0x425c4fb82050b9e 0x143400080bb117e)) (q (w 0x26cc4bc89e9209a 0x1bcc7688a1112ba 0xf04265862b1dfe 0x1cbc1e543c1a02a) (w 0xf063748b8d0782 0x1c8c39386fd1fb5 0x8527edcb5b0797 0x337436486fd202e))) (q (q (w 0xf0637083c0a12f 0xf0484cc2971e69 0x184c1e243c1971a 0x414284dca111432) (w 0x28644fb83c50c1a 0xf742658a1112f2 0x1ba469c909b20a3 0x3ba1e0cb8d0782)) (q (w 0xf0284ec1850056 0x34e484d43c18dc2 0xf061e08d22a137 0x407a84fc6cd0591) (w 0x33d45db501f8b12 0x121420d4bb786c2 0x5ec07544918922 0x60c0c4889a99eb))))))) (q (q (q (q (q (q (w 0x428e3708a02a143 0x62c24080dd20d9 0x303e60788aa81bb 0x235a852c1930b91) (w 0x1a0c55050a7814a 0x2c640518212a153 0xf065c68eb70782 0x34e44d9909b20a1)) (q (w 0x1b841e08b8d0dd2 0x2d021e0cb8d2132 0xf0455a4b41874a 0x4146338841a8783) (w 0x426e13282610f65 0xf02855c31d2071 0x1b4416143c18db6 0x42be0888522a15b))) (q (q (w 0x181e4fb86071405 0x8526c9cd9301d5 0x3bda6b4c31d1ad2 0x42c6108868f07ae) (w 0x1c8a305c8590c15 0x95c7f848598d92 0x42d628086f0a167 0x26bc4d08f111349)) (q (w 0x42de1e0892e9e23 0xc147c890a90f61 0x278a854d08d05fa 0x265650a89c1132a) (w 0x3c464d2872f1e21 0x392a3fbc6fb0fed 0x42d42f28717002a 0x1712725c3b10b2a)))) (q (q (q (w 0x157420d50b5891a 0x3e3c4a750b98a96 0x289c07550bb9296 0x31485ec5ab144f) (w 0x158473650bf8af6 0x430600a84c89cdb 0x171a861c3bd17ae 0x29a447e8cbd203e)) (q (w 0x407e4c689e50e6e 0x17340b6849f1129 0x1cdc2a984fb203e 0x5b60b1898d13ca) (w 0xde26cfcd9f01dd 0x3e4480fc375211a 0x35fe27d8d7ea11b 0x431602780b50271))) (q (q (w 0x43c0a88ee30109 0x173c30f859482a3 0xe4c3e38398a18f 0x43261e08c3a8f8f) (w 0x40244c68ebb11bd 0x263451282a29d77 0x3aec3888717209a 0x1c462b084cb0176)) (q (w 0x26ca512d00920e9 0x18ac3b28b171a1a 0x289453c8a1d0e06 0x1e3c41085a70af2) (w 0x1584557871101d6 0x2ad2388c7030a4a 0x11ec85f4a25a012 0x284c4c58a6511d6))))) (q (q (q (q (w 0x2996075878d0faa 0x299458f817111d5 0x1a7c12e822d06c2 0x1b4439282c10676) (w 0x2c5c05d8f3d0d92 0x18ac69c86f7209a 0x29960f083c10996 0x348a1aac20b06a9)) (q (w 0x2e34864871114ca 0x152c2ae87f48e23 0x92612482148abb 0x41da388cf7f0e21) (w 0x413405d80eb0312 0x1e345128d230996 0x2e3438187110f82 0x35c79483608e23))) (q (q (w 0xb0419d87531112 0x3c4479e80bb0da2 0x34e44ca8b171fa2 0x1c444f289810c56) (w 0x7841e084cb2192 0x15e485e4711971a 0x298c4ae80bb08f6 0x1bdc0c489571fa2)) (q (w 0x251c4a7862b1a72 0xf04265871112b2 0x4022388cb8d03c2 0x1d4e381898d20ee) (w 0x1c443a982d70425 0x4022388c1c5171a 0x2e0a3a9cd230e5e 0x1d4c3884995869a)))) (q (q (q (w 0x1cc48044711971a 0x2e343888ab50ea7 0x28961328f908e23 0x29962a9855b119d) (w 0x2abe1b081cb1de1 0x54275dd0b30409 0xdea0a8c04f0326 0x1ec2512c375144a)) (q (w 0x3efa180c301061e 0xc3e8468a250406 0x1ba458c86db0e21 0x289624689be8e23) (w 0xc14154821906f5 0x3c463148b168433 0x3dfe18282652121 0x393a7e8c19d1c9d))) (q (q (w 0x1ad45244e4f8352 0xb5c4c650759afa 0xf1c3b4507785b6 0x3e4450943c78052) (w 0x6fc23d8e7a8ed3 0x42360c28eb49cf7 0x3bc2859c6710429 0x3cf477a8019001a)) (q (w 0x132c4a1862b162e 0x348c04f88e30ac2 0x2e4c37087110126 0x3432388d0c90dc2) (w 0x84a85ec1bf0ada 0x63c7ea42138e22 0x16ac6af8d969fab 0x84c58c4d5f9e0e)))))) (q (q (q (q (q (w 0x2c66133887a8427 0x1c8c38f82931871 0xa3261cd09f0592 0x1ecc41d428d991a) (w 0x365e7f087ca9077 0x14147c78ed11265 0xf0461d82131a46 0x152c25584c0a17f)) (q (w 0x31404f8acaa193 0x225401589aea197 0x8341078368a19b 0x433e2828e7286d3) (w 0x39da42fc85f01dd 0xb3445f50d18ac2 0xac44c50d392f2 0x435e2808a7aa1ab))) (q (q (w 0x408286cc4630d85 0xc6618c8d1b0502 0x4da1e5cd1b0795 0x6c466b4daf9b5e) (w 0x35a67078d68a1b7 0x383e46b817d1169 0x437623985390b59 0xcf286fc22b0515)) (q (w 0x43861bd837504ca 0x3a327b0cf610a85 0x17aa5e4c5611792 0x5ac4804e8d8d9e) (w 0x14ac6a450e391c6 0x1caa872c5ab0b4e 0x18e420150e786a6 0x43a61d885030086)))) (q (q (q (w 0x3e8e32386491f45 0x4382875c56d0dd9 0x22d2876c7ef1f7e 0x18e478650ef8dbe) (w 0x43c631c85949e1b 0x1792879c6171365 0xdea218c4350862 0x43cc50c4f999f32)) (q (w 0x280c30789b2a1e7 0x2eac1ab8f428c1f 0x346c1be8e1c86af 0x1b7c45f4bab8da6) (w 0x121c249841a9c3b 0x3e160d48f849e87 0x1c925fac28517e9 0x8446b450f58876))) (q (q (w 0x1cb439a898ca1ef 0x9ac3aa87b4a1f3 0x20d62358834a1f7 0x43f60c1818b10ed) (w 0x2af443d834d20e5 0x37fa87fc8c50342 0x20440fb5101874a 0x13c0e7902b04de)) (q (w 0xce2408c03d0342 0x18b42fe433981a6 0x11ec7d1510387a6 0xc245c54fa3940a) (w 0x441e44b8938a20b 0x3012884c0b919f9 0x139c26e485190a2 0x1b7c4fc510b8952))))) (q (q (q (q (w 0x24e4887c62b221b 0x444e27c86f72223 0x444c88ac6d71411 0x445e69c8938a227) (w 0x282288cc4f12229 0x445288dc6d718fe 0x284488dd11b0e5e 0x100288fc9cf223b)) (q (w 0x448e2779121879e 0x448a6dbc3a51b6d 0x360a577c48515de 0x26f417d8db715f6) (w 0x18dc54e8bc713da 0x27b2891c28f0dee 0x2a645a18b9f03b2 0x2f44430809312aa))) (q (q (w 0x449632387051462 0x223c64b8ccd13d9 0x1ce450285c50352 0x18744f651278dea) (w 0x223c50285f9192e 0x449c246848b08b2 0x4494292853f11b2 0x442c26e89bd0d9e)) (q (w 0x13c436f89f907aa 0x261c5068aef1356 0x447c36b8a091926 0x273c5089113116e) (w 0x151420d4aef92de 0x388452583b92217 0x36da710c4f10952 0x26aa779c8251de6)))) (q (q (q (w 0x3bce4308ef3220e 0x1c1288fc3d32219 0x3bce27886471de6 0x24e43098e911409) (w 0x2e426dbc8251b6e 0xc244aa4b918356 0x26aa892c2fb179e 0x360c4308db7223e)) (q (w 0x23645c88987224a 0x13c477985250a7e 0x3b448864b91941a 0xd340b78b8b01c2) (w 0x360e5068647224a 0x360e6c18d13130d 0x2e4427180d511f2 0x33341ec4b9189e2))) (q (q (w 0x35427884e3193e 0x2e444f68d8311f2 0x44542788e21137a 0x273c5089113116e) (w 0x2842577caef12de 0x44745774b918dae 0x444437c4aef939e 0x5bc1a69104993f)) (q (w 0x1f5c8928ec29b07 0x261c1a6872b10e6 0x283464f86490e7a 0x27ba64fc8b72236) (w 0x26ac4f689ef874a 0x411446c89bd0c06 0x403c6a086f914f6 0x281416b89870e7a))))))))) (q (q (q (q (q (q (q (q (w 0x26aa53dc0e11d22 0x1bdc44b86032246 0x327c0708a7b12aa 0x445445b911b141a) (w 0x15bc2c688f92232 0x273c508911315de 0x247c6764a7b92de 0x78426c85fd039e)) (q (w 0xa3c6b58ed10c56 0x282436f89f91272 0x4432577c9cf0dae 0x402c4fc4c9f9ad6) (w 0x327e64f86d10dbe 0xb5c5134db781aa 0x1cc423d89870b56 0x283469c86f3140a))) (q (q (w 0x2dcc4de80a31e26 0x160464f80bb221e 0x24e46db88f902e2 0x327e50489550c8e) (w 0x2ebe0518647175d 0x18347f68ff113f1 0x27b442186611272 0x102c5c38bfb1036)) (q (w 0x2664324840d080e 0x425a203ca0508f6 0x184c5a0440b8c6e 0x3fb4205440d8c8e) (w 0x236420689ed1272 0x11ec20385250a6a 0x2ebc5069117140a 0x23e406a8317137a)))) (q (q (q (w 0x26ac4aa856f0b02 0x13641634407877e 0x1b7c4fc81e11d76 0x24e469c86370dee) (w 0x12a42758a4a8817 0x3c4c29289bd081b 0x102c5068661948a 0x191c330440b8c8e)) (q (w 0x16ac5898fa28cc3 0x445c502847b0c26 0x102c4f68661141a 0x222203c9ab080e) (w 0xf646a1846108aa 0x3554163829300b2 0x223c4c380d506ba 0x5c40c3818911f2))) (q (q (w 0x26ac64f840702c6 0x28c07544079412 0x282488384068817 0x29ec4ef8aef1722) (w 0x273c5089113116e 0x18a42fc440792de 0x223e37089b48cc3 0x1044249869902b1)) (q (w 0x2bc2644159841a 0x163e2c790b48927 0x1972217c42f0095 0x1b944da44298852) (w 0x22de36f89ba8cbb 0x62c2d548d99da2 0x236646c89c691f3 0x26ea32ec65d1375))))) (q (q (q (q (w 0x13641eb49398dca 0x17ec2fe82c50d1a 0x7fc37783969333 0x345418a8280872f) (w 0x44a18acb3d1982 0x4a60a482eb0252 0x26f67658ee70e46 0x3b9a4e7c90d1385)) (q (w 0xf044ea8ecb0292 0x273e2a385c7139e 0x277e25386b51e59 0x42224f6d02d0d51) (w 0x277c506c49d1ec6 0x151c38f8413082a 0x170c4e789df8df6 0x273e2a385c7033a))) (q (q (w 0x3b9c577c6d713b1 0x171c0a489cf0db6 0x3b2c57741498a8e 0x5264e786db0292) (w 0x151c2e386fb1379 0x273c1e08aee939f 0x2cf636c89cc9627 0x3824efc4a313bd)) (q (w 0x21243eb8ec3208a 0x2764306867b0d4a 0x6cc754897f139a 0x277c253867313a6) (w 0x1c7c17d8653046e 0x23c445789a30e46 0x104c20a89cf13aa 0x170c23485c70df6)))) (q (q (q (w 0x2c4c1e081490a8e 0x28344de89d493bf 0x170c2e386fb13be 0x26f658983c10a8e) (w 0x1bec50689cf13a9 0x151c58983c10b86 0x2754821893093bf 0x2d063718974941b)) (q (w 0x3b9c0698cd1141d 0x129c50684ad1dc2 0x2c4c4de81af13be 0x171c20984150782) (w 0x26d24dec5470b86 0x273c4de890d0db6 0x273e36b89c6921b 0x346429182eb024d))) (q (q (w 0x49e2a386fb0956 0x1ad48448637125d 0x270c38f85c30de2 0x1bec4868723024e) (w 0x26f40a485470b8e 0x3b46fb83ea824f 0x215c42a878f0fd6 0x2f406083648293)) (q (w 0x139c577490d881e 0x26f609389cf0db6 0x4824efc6db15dd 0x382090c2a90446) (w 0x5bc43c4a0d8d3e 0x4a456f4b13830a 0x4a6391837d1a36 0x1bec08982eb0e45)))))) (q (q (q (q (q (w 0x151c0cf81ab05d7 0x1c9a5c8c7371d96 0x327e3358baf8652 0x1cdc2a382eb1d95) (w 0x1946a1839485d7 0x291c83a82c8872b 0xf641ca84a700da 0xd7406a815f09ca)) (q (w 0x12b420984150222 0x1b473b82ea80db 0x49c2778ecb0df6 0x161c2a387370b92) (w 0x1cdc094406d9722 0x44607085470df6 0x2532094cbab0e45 0x148a175c94b0782))) (q (q (w 0x1cdc07081290b6e 0x44608885470df6 0xdf468d80d715bd 0x67c0368111072b) (w 0x1c8a088c0e10362 0x67c0d88931072a 0x1bec2a3873700da 0x270c27d8a4c948f)) (q (w 0x151c52383c10db6 0x41a40774a47a126 0x3e3c39189b505f6 0xac4ec86d713aa) (w 0x221c45789a3013e 0x151c556894d11a2 0x58c39b86fb00da 0x293608881b10366)))) (q (q (q (w 0x2e4646f8f8f119d 0x330647e8f8f11dd 0x334645d8f8f1159 0x334486590bb12b1) (w 0x1c8c17d8b911982 0x1bec2a38aad0b36 0x6c40cf81630e6e 0x1b6c52683c10222)) (q (w 0x24c2088ca47149a 0x1b439b8a479962 0x32c449f4a4d8222 0x3306658892e9723) (w 0x1cdc5c88e2d09fa 0x1b6c52683c10222 0xf045234111949a 0x1b408881ab148f))) (q (q (w 0x6ac8688cc10e6e 0x1b639b86fb0222 0xe42088cf8f1a45 0x84c49c4a4d954a) (w 0x1372088c1111b22 0x3db44ea4b91879e 0x33047b68aee9983 0x2752660cf8f0222)) (q (w 0x273c4e14cd195de 0x33044da89f51a2b 0x414439341118222 0x13bc38084df0b5e) (w 0x1b5c40f84b89983 0x3bc3c38a7d1a33 0x36de6b98a1c9aab 0xe946054d559aaa))))) (q (q (q (q (w 0x27cc4ff89af0c12 0x254460589489c43 0x388430582db1786 0x8cc51d460b9aaa) (w 0x19bc1f986430c16 0x137c2dd87270ca6 0x16cc1df83d90b16 0x58c4fa806d1982)) (q (w 0x1cdc7dc87631962 0x804012860a89bf 0x138c38083bf0c86 0x194c33783f30836) (w 0x16dc0e585570b76 0x137c36581290e42 0xb0c7d3837d0702 0x32c40b189f51ad6))) (q (q (w 0x1b439b8fb90ec6 0xdf456f8d1a8253 0x16dc66f872289bf 0x4a436686d309be) (w 0x2932094c7371962 0x2a9215dc2930576 0x7da17cc39105f2 0xe0415f82331936)) (q (w 0x1c8c29282f91fc2 0x45465881630e42 0x2ec0368f931f72 0x8ea08ac7370576) (w 0xaee38a81cb1e46 0x28544d783a519d5 0x308468c89f3112a 0x3a43c3878b14fa)))) (q (q (q (w 0x180c012803b05f3 0x19bc119869f03ee 0xafc15d87270796 0x2a941c8835b1fc2) (w 0x16844fa81150dfa 0x3ee43b18cb102c6 0x45609480bb0e6e 0x106c230845f04b5)) (q (w 0x155c2d785bb09ba 0x115421a841a8577 0x137e26e85c30703 0x26ca2d7c6d71131) (w 0x16bc01585b38dae 0x440c17c85afa19a 0x96c334866d0d2a 0x137c2c5806b0836))) (q (q (w 0x58c4fa869f0c06 0x1a7a035c2bb0ec6 0x1b5c4ae425b8c06 0x137c16d82a289bf) (w 0x242c78b82f889bf 0x16de1d285da85f3 0xf2429780910741 0x33ac2228ca5008e)) (q (w 0x19b450a841b08fe 0x27fc2db89f30c66 0x237c44a89af05f2 0x137c4ce895914d2) (w 0x2b1451a8c210d3e 0x1e1c3c2878b0f2e 0x136412d85af01d2 0x35f4329806b09de))))))) (q (q (q (q (q (q (w 0x77416086d10576 0xe1c68d8bab047a 0x2ec08a82fb06fa 0x58c6c887630252) (w 0x3ee47c98cb10b42 0x1b439b836b0b36 0xadc08883c114f6 0x1b5c45f406b93ea)) (q (w 0x45622f86c28123 0x27d4094c0911175 0x28d42db406b80d6 0x1c9c67586530fca) (w 0x272c2dd802b074a 0x1bd44d1860313a6 0x424c3798f55208a 0x168444387371962))) (q (q (w 0x1b5c4ea425b8782 0x22bc4ec825b0577 0xe5403581110782 0x1cdc0358f931962) (w 0x96e1e0893080d7 0x2e42088c06b0222 0x31fa17cc58b09de 0x121489043958e6e)) (q (w 0x1ac49f43a189de 0x38d2088c111072a 0x38aa035c11100d6 0x398a088c4ef0b16) (w 0x137e28484858362 0x137c12dc25b125d 0x1cdc658806b0aa6 0x106a26fc06b0362)))) (q (q (q (w 0x142465e84df1dae 0x1ac0d8806d0e6e 0x342c069859889bf 0x129c3bf8d1b187a) (w 0x1cdc2e38ed70b9a 0x436c26f81b100da 0x3342036c06b0b42 0x1b4279892f0782)) (q (w 0x6c472387371962 0x13fc03644df80d6 0x291a036c06b09be 0x26d403581b10e6e) (w 0x154c39b8cb1216e 0x1b603581b100da 0x6c403684f31cc5 0x1b3c26e406b80d6))) (q (q (w 0x137e36b895880db 0x162c2e5450992ba 0x166636e8a068a5f 0x16642d0c43f12e9) (w 0x1cdc712806b0b5f 0x49e2c381268b77 0x1c7a2e1c6d71681 0x1a0439545cb9a96)) (q (w 0x36343d6460b8afa 0x1b644ee46cb8436 0x74c54685e88e2b 0x173c30e85f88e3f) (w 0x97c13084828e6f 0x259c1e089648eff 0x26f62c489bc8f2f 0x24ba51dc8b7138d))))) (q (q (q (q (w 0xc1c0384a478c56 0x29a630e85e8949b 0x78c3e582571885 0x17d44da4a7b841a) (w 0x24ba523ca471876 0xc2403848d991b2 0xa061498280951b 0x236249cca471271)) (q (w 0x236606d89391e9e 0xe4a49cc6df138d 0x18f437b4a47864e 0x2eae3158ef09723) (w 0x302e34f827d06c1 0x192a61ec4f11d21 0xc241514c9b801a 0x78401b81fc9963))) (q (q (w 0x330633b86c0997b 0xdca66fc62b1249 0x198c30d43738612 0x147c65984e08c37) (w 0x32ce27684a901a6 0x12da68cc09d0ea1 0x1ef45804d4b813a 0x364623d8f2a9aab)) (q (w 0x28b2710c45507b1 0x378c7c84e2ba07e 0x39de79f86009c6b 0x3a4623d85331ee5) (w 0xdea6c9cd930dd9 0x2eda754c267030a 0x13c426e4bb781aa 0x13cc0688ae69d97)))) (q (q (q (w 0x1c9c8338b5a95cf 0x14b43844ed79afa 0x4384185833c8a5b 0x3b8604c8756867b) (w 0x17f42fc82530d2d 0x3bce27584c49de3 0x1c1a791c1710815 0x28fc60285e1053e)) (q (w 0x3cae1d28a7d146a 0x3cb6109862b100d 0x18042fc81e10c89 0x19160518aca8bf3) (w 0x179421a800b07f9 0x10344e34f3f965e 0x43d27aac5250a66 0x131221cc6c90872))) (q (q (w 0x7c6dd4f63815e 0x11ec0ed8d35088e 0x36ee1d285310a4e 0xf4631483d10801) (w 0xf047b9c533143d 0x276438890149f27 0x257428284eb117e 0x276427c88be9f73)) (q (w 0x3ee44e383c10146 0x6bc44c4fb992ba 0x3fc637289d89fdb 0x73c4ae500b8952) (w 0x11cc29b85aca01f 0x40b680789428a6f 0x20a81fc0192181 0x2dc222dc08d08b6)))))) (q (q (q (q (q (w 0x9cc1934b718e76 0x410e2c88ee684e7 0x40fa5c0c3091701 0x4146057800b1a0a) (w 0x37aa833c6e712f1 0x3b4450180af2016 0x402e4a18a1d0a0a 0x41a63b388670e09)) (q (w 0x280a784cf090581 0x40246a090759fe2 0x27641c18b92a113 0x26440fa81eb16e6) (w 0x34c44d941eba112 0xbd46f08d3083eb 0x3b4432085d11366 0x276427584a916e6))) (q (q (w 0x73411889f70dd2 0xe3c1ae83591ac6 0x1cc409d82970382 0x1cec50c873d13d2) (w 0x2ef217ac1912112 0x1f045448b871eaa 0x2c5a5dec2cd0542 0x3d564d98de18c82)) (q (w 0x1b4c2624bbd977a 0x6400a8f09072e 0x2ef44bc81dd0016 0xbd417d837f064e) (w 0x22fc0e0819103d6 0x1cec50c873d13d2 0x7d20f5d0891322 0x74c0f689f7162e)))) (q (q (q (w 0x2ef20f6c1c10582 0xa4c0f641f58626 0x3d1437784c485eb 0x85400c80150da6) (w 0x286417a8aa503da 0x72c39e89e90e76 0x14ec0fa89791ac6 0x22fc0e081eb11c6)) (q (w 0x286439e89e90276 0x7ae84489910e76 0xd64032832717e9 0x2c00881cb0106) (w 0x61c4718899050a 0x27a40f5816302fa 0x22fc4c88a790e7a 0x28744a1900b2112))) (q (q (w 0x7b62aa903e83d7 0x5ec4f488e309fa 0x3d1c41541f58312 0x27da17ac65502aa) (w 0x3b4450182f51ea2 0xc244f484fd05ae 0x1cbc50c8a1f05eb 0x42240e089e90e72)) (q (w 0x12a4779437f917e 0x1bbe1099014872f 0xa5c377482b93b2 0xe7c59085ac8ddf) (w 0x18140aa85df0d46 0x1f0454487bf104e 0x5547688a0282ab 0x1bbc4ec84a909d6))))) (q (q (q (q (w 0x7d416b81c106f6 0x1d1c56287cf117e 0xdfc2cd836b0d36 0x250c805908903d6) (w 0x5564e38a1d205a 0x20ac2b084eb207d 0x1d1c0aa830711c6 0x42241b582970d36)) (q (w 0x402c0f5837f0b36 0x27dc4e38a1d1286 0x269c4bc4155a05a 0x27643728a030dd2) (w 0x3bca1bfca190c7a 0x177e2548019002a 0x97450c8f5306fd 0x5543b2830906f6))) (q (q (w 0x7d416b8ac50f9e 0x402c0f588bf2112 0x271c50e902d1286 0x3ee42b084c882ab) (w 0xc241838a1f11c6 0x5414b82a1054a 0xb5c0e081550032 0x40b480581eb117e)) (q (w 0x250c0e989c7143a 0x280c5ae8f5482ab 0x5bc14b80c50426 0x27a43818765117e) (w 0x177c4ec41eb8e5e 0x27a20f5c1eb03eb 0x28644d98f8f16ba 0x280c379863d0c82)))) (q (q (q (w 0x35044ec80c50426 0x22fc14b816f03d6 0x1bf437d809a83d7 0x264453c90d10656) (w 0x2874381856103d6 0x26e480900b1286 0x27a450c817116b9 0x26cc3798c850c7a)) (q (w 0x276450180c521ae 0x240445f8d412012 0x27dc309891a83d7 0xefc51a8b931e2e) (w 0x280c2d58a71102e 0x5c4062857b16ba 0x20a21bfc47b117e 0xdfc0fa457b94ea))) (q (q (w 0x27a450c8de11366 0x7040f5873d0e76 0x435c4d941eb9202 0x1d1c6a089d906fe) (w 0x166c48081c10d36 0x2e020faca1f03d6 0xb5c5c046a3906e 0x85c06b8b648ddf)) (q (w 0x1d44377833b1f56 0x31456583c7012e 0x37844ec83891366 0x286431e86a316e6) (w 0x7044cf8a1103ea 0x240445f816f05ae 0x287c0f589910612 0x404417a8a18818b)))))))) (q (q (q (q (q (q (q (w 0x264406281f593d2 0x70404d8a1f03d6 0x402c45f8943143a 0x7d47168a1e8137) (w 0x27a427e8c871322 0x2862062c8bf0382 0x13ac2b78b9121ca 0x3044ec831706ca)) (q (w 0x336c7e980bb017a 0xaa43e0878d1512 0x267c50882d7060e 0x24040b2809f0382) (w 0x276431b8b7283d7 0x2864698837f13ee 0x594536873b0a76 0x26cc8448991117e))) (q (q (w 0x238c06281eb1bc2 0x22fc0aa89010136 0x287481689432016 0x85204dc1c1138e) (w 0x250a062cfa70526 0x12a46f5415583a6 0x106a0f5c015138e 0x442a0fac55f0a9a)) (q (w 0xffa17ad03f0aa2 0x181c27483d30016 0x13121bfc6030c2a 0x131a1e3c4a9002a) (w 0xc244718a1f0ac2 0xa941508a5d0126 0x264479088570ece 0x157c0e58d968abf)))) (q (q (q (w 0x12a40e08fe512ba 0x2e1a303c43f1cbe 0x189c50c81bf0ada 0x1b446d18a850a4a) (w 0x5c42af8fe10582 0x540e5890112ba 0x181c26c80d5039e 0x70421f8e5f03c2)) (q (w 0x26cc27688bf0952 0x7ac27389e909d2 0x5544a1801906fe 0xf1a0aac9c70136) (w 0xb6c80741eb89da 0x640aa81eb117e 0x55604d89c71286 0x7ae04f83130551))) (q (q (w 0x26c0aa86db13b1 0x4c419b81388137 0x32623680c882ab 0x29a219bc5871dcd) (w 0xecc7b1437f8b9e 0x157e7cf8820878f 0x15b62e78e1f0e6d 0x292c26285bd1f29)) (q (w 0x1a8e36f8a008c0f 0x181e8288cab0c0d 0x1bbe20884150ad5 0x257239bc579166d) (w 0xf3c20d47bf8dbe 0x3bc422c83d09057 0x2aa449243d18cc2 0x3d44492466189ea))))) (q (q (q (q (w 0x142c7688924906f 0x269e3df89529237 0x3c046491b9236 0x209641285b694d3) (w 0xc34538c34d1619 0x2542565c53f14eb 0x320c0a14b2198d2 0x11ec2bd85b696bb)) (q (w 0x1984175457b8c0a 0x19864ad89490962 0x20bc2c8882b09c1 0x2d9606a84a9153e) (w 0x24943758a631551 0x3fe2330c6611292 0x256c26582eb1e5a 0x3443c842eb924a))) (q (q (w 0x228c473887d09f2 0x6240bb818b118e 0x126c7b247918306 0x11f4179909c94c7) (w 0x2e0605d8dce85e7 0x136453d8a531885 0x239c2c08a7294f7 0x35ac79880d50676)) (q (w 0x2a142ff86d10cf2 0x2e844ae81e114f6 0x251c3c8895d0c56 0x1efc4a9895b0ea6) (w 0x255c23d82eb129a 0x1efc4a98ed10cc2 0xbae492895b1a72 0x19862788cdf0de1)))) (q (q (q (w 0x1efc4a98213129a 0xbac4a7891b0e5e 0x2e9456e42eb92b6 0x1efe65789488f23) (w 0x33824a9c16f1645 0x1cec804495b81aa 0x2e4e2998c689647 0x179c2f4843b1935)) (q (w 0x2d846384ba583a6 0x168c4a88653102e 0xbac2998e91166a 0x3942d24b6188f6) (w 0x3963f2881707da 0x176a5b0cb612005 0xe425dec6550c0a 0x1cec66742818502))) (q (q (w 0x2d865b0894a97eb 0x320e4928ed12005 0x32ae4ac8c9b92ba 0x2562667c73b0de5) (w 0x13d45dd4cdf9eae 0x337c4924ce19292 0x3386670895899bf 0x10542308b0302bd)) (q (w 0xb1c272805907b2 0x355c1ae80d50da6 0x2d842b7858111ce 0x255c655895d09d6) (w 0x25645ce894519be 0x25746708c5507ba 0x9cc65440599956 0x1cf433042739976)))))) (q (q (q (q (q (w 0x257402c894f2006 0x168a02ccc5512b2 0x19947d8466188e2 0x2c0e06a84e492b3) (w 0x16b25cec0290ea1 0x184c78e4caba1d6 0x13ac25484dc99bf 0x10cc20a84550aca)) (q (w 0x17562ea802c99c3 0x37ae39286af0e45 0x387e2c0834d0e55 0x16aa1afc0d106bd) (w 0x1392748c58102e2 0x17f2773c6d3057a 0xf4c2e7861f04a6 0x3bea129c6950d2e))) (q (q (w 0x17422146958822 0x7c1e6405d875e 0x2eda779c3e507da 0xd445394bb7831e) (w 0x347e0578d1e86a3 0x203432a8b3f107d 0x15d45554b3f8c12 0x3c263a38d409df7)) (q (w 0x137a752c5811d49 0x15346004f1d9906 0x161c2c5841a9803 0x3cb62a68f5a9e43) (w 0x7843138f2920f9 0x3c7427584de9e53 0x3ad60c38eb489bf 0xe3a6afcde51abd)))) (q (q (q (w 0xef46d14f1d864e 0x3d1e26f895c9e8b 0xfa2226c44d1555 0x6a42e243e99bee) (w 0x3d4e2358e1a9bef 0x1a5a7aacf590985 0xd1c69f4f5b84ae 0x173c31090169a7f)) (q (w 0x330e53e8cc29ec7 0x9227b2ca7d1809 0x7dc124c2e70456 0x18ac48f8b429f2b) (w 0x345448fc1cf03c2 0x22bc04f88d09f3f 0x60c5a54fb9929a 0x104422a8cc09697))) (q (q (w 0x3834138890b2162 0x18f45b98a670da2 0x3546b5490b9e22 0xee402984429983) (w 0x2f40608b7c80a7 0x2f4060875096fb 0xd2419f87548ea3 0x6a42aa8d7e8eab)) (q (w 0x383636d89d69aff 0x78c62f82570591 0x76481a8cfc98bf 0x2f5a67ec28f0b9e) (w 0x12b45b44fd383b2 0x188430e8e3a96d3 0x264267eccfd0c43 0x118c7ad4ff98dae))))) (q (q (q (q (w 0x194420a8696a013 0x1f8e3f189a28ca3 0x21a805c0d511c9 0x23ca807c067091a) (w 0x10a2808c88902e6 0xef42f244299066 0x250458888c49067 0xf044ea5017925e)) (q (w 0x230c151502d9386 0x40fe10989309187 0x2b0a828c629100d 0x108c5554ac38526) (w 0xdec1ba870d047e 0x2eba10dc21b1b1a 0x6430d4baf8ce2 0x15b230dc6631f62))) (q (q (w 0x76415a456d8c3a 0x16ac2948f4ca113 0x1fd27a6cf070b4e 0x572849c5450aa2) (w 0x1cc47125097821a 0x10be113842ea163 0x2b7a4adc58d12b5 0x68484750b586b6)) (q (w 0x393e2ad8e4ea11f 0xf2a600c4ab1801 0x115c67043cb8e6a 0x1926324883a88af) (w 0xc5218cc7350631 0x63c17443158e7e 0x826104877e85d3 0x405a179c18705e5)))) (q (q (q (w 0x59c023477f81c2 0x59e1048262808f 0x1b2a104c0e121fd 0xb2c87642639b16) (w 0x20ee16b8a5c8d97 0x86a52ec0a315c1 0x92c037421b9b16 0x552037c08d010a)) (q (w 0x256211cc4410472 0x1624852424b875a 0x43c20d49598a92 0x33861068cfa95c3) (w 0x1c221a8c58106a1 0x31c7f54cfb8a2a 0x3e2a063c0ef01da 0x2546974d8b88e6))) (q (q (w 0x103c06380291a8e 0x149c29981890fe6 0x3fac7c040958a62 0x31e063802906ca) (w 0x296a7c0c2cd0545 0xed42f44f8b8626 0x3b4432f50178c3e 0x429649689b30a16)) (q (w 0x380a85bc6df12f1 0x1b5c5014e038946 0x430672f89fea177 0x1712865cb9d0f59) (w 0x27fa86bc48d0b16 0xf044dd86db1f1e 0x430686089f5139a 0x17a286dca5d0f0d))))))) (q (q (q (q (q (q (w 0x43860e983bd1dea 0x1b441498fb50429 0x439616c8b109f6b 0x43ae39d863b0de5) (w 0x287a31dc63b1d5d 0x184c00050ed8dbe 0x43d60e08be08003 0x280287fc41713ad)) (q (w 0x43fc2788ed121da 0x6bc7e551039282 0x6141338d3e9f97 0x44161eb8ef09a7f) (w 0x23fc0b78c2912a5 0x38c2883c0bb01aa 0x1524291510b8aaa 0x15140dc4523821e))) (q (q (w 0xea44cc41b98956 0x29ec1eb499983c2 0x2a14552845f0752 0x1b441498a490dee) (w 0x7340aa510d83c2 0x8e463885e70026 0xec479f41558b9e 0x287a11cc5cf218e)) (q (w 0x1b645004f3f8dae 0x39d406988daa21f 0x286c056841713ae 0x236e20b89d7112e) (w 0x58c0cb835111fd 0x21143a389770006 0x285c23d8a1f0cf6 0x13e44f3863d1402)))) (q (q (q (w 0x440c2fa8a6f1c4a 0x105c4eb8f3f1436 0xd4605688db1362 0x2502270c6cf09c1) (w 0x704734435186a2 0x195415782b105f6 0x33ae3f28cea91b7 0xd5a734ccfd1399)) (q (w 0xf6464c435783c2 0x2ca63148b289ceb 0x252a79fc1891b01 0x13227a3c5331e8e) (w 0x13f464151118772 0x3cd44924c8392ba 0x12da641cc831296 0x3f246394ee19dc2))) (q (q (w 0x251c17588c710b6 0x253242dc6eb00b2 0x444e4928c83187a 0x320c4a684f1106d) (w 0x1f940498cc2906f 0xefc02781db0262 0x11a47718c99021e 0x25442c6819d0b8a)) (q (w 0x3ffc64c51159292 0x19545e184691dc6 0x254464b887d0c26 0x246c4518949106e) (w 0x444c4ab84df1296 0xbac641894d09e2 0x25743758059128e 0x31b4049907a9787))))) (q (q (q (q (w 0x330e4a88a3f1986 0x21b43958ed11025 0x15bc79080571986 0x239c1a68bc30b8a) (w 0x14fc46391150352 0x249443e8b210a4a 0x252441b8951192e 0x228c3758059128e)) (q (w 0x444c4ab84f11236 0x257426f894b05d6 0x269a26fcc83129a 0x137e26f83dd0f7e) (w 0x1d5c131833d2081 0x3b404c8029173a 0x1f5c3c78a3f1a5e 0xb445c38821102e))) (q (q (w 0x253c7a382ea8133 0x1d1c37a426389be 0x1efe53f8c48867b 0x165201fc03f01ed) (w 0x2eea07bc6cf0016 0x16564ae8c9b09f2 0x2e7c25a87b30851 0x299c33c872b0696)) (q (w 0xc2c3118a7d14a2 0x255c40b881505fe 0x2d846f88f13166e 0x137c4a7818912aa) (w 0x252c3758059128e 0x205c6c542ff85d6 0x1c1467389508617 0x29f451f8b9f096a)))) (q (q (q (w 0x326c275894b04c6 0x2c2f3442985d6 0x2c11d44b58cce 0x194c432870905f6) (w 0x25445cf8c671006 0xa0c02a808d096a 0x188c43e8bb7031e 0x3cfc4ab846908fa)) (q (w 0x251421488171a1a 0x1644a386e310b6 0x15bc175894b0dd6 0x98c17f858111ce) (w 0x228c64d8c5509d6 0x98e26f894f1292 0x2572141c0c7081d 0xd0c509426384c6))) (q (q (w 0x2646a387ad04c2 0x363441087d70cb2 0x6245c38817147e 0x37c421488168133) (w 0x251c26f894f0312 0x13ac4a586eb00b2 0x2c0a02cc2eb1936 0x239c5d080d51cb2)) (q (w 0x253c02c856f0b02 0x257436786d109be 0x228c4a4826318aa 0x243c18540598b2a) (w 0x16602c900284c7 0xbae23583c317f1 0x3c0a02cc05912b9 0x13d462a42ff8396)))))) (q (q (q (q (q (w 0x2c6a02ccc9b00b2 0x164284430b80aa 0x10a629d8c7a80b3 0x12d62f2843d165d) (w 0x3bc07680c11fd5 0x359420787f3173a 0x137e6a68d8b1ea6 0xc3410dc21b0b59)) (q (w 0x187c11c45098a76 0x165627b835e8473 0x137a382ce150129 0x1b46d044df82e2) (w 0x204e23083d880db 0x275444886d91cd1 0xc1c54782a2906f 0xc9402c485b814a))) (q (q (w 0x21f629a89c4864b 0x1b61e984ef00d9 0x272a448c73315d9 0x70411d48a396a6) (w 0x126c3348442918f 0x9fc1ac90968887 0x47c026427f9a86 0x13c043404d844a)) (q (w 0x78475d82c0823f 0x239e1d983fe844b 0x2a2a487c5512221 0x190449e491b8a66) (w 0x249661b86f7135a 0x28624a2cf571259 0x28f24a3c9730dc6 0xb3457b49498e7a)))) (q (q (q (w 0x25362c08d669297 0x27324a2d0eb1289 0x13d4618494f8dbe 0x24964a289ad124a) (w 0x27f20f5cd5503d5 0x162429149458dbe 0x162636b8a188a47 0x28524a8c4f71c6d)) (q (w 0x332a4aac9250b12 0x2d924abc0d309ee 0x28ac02c495d89d2 0x28f66d98d56934f) (w 0x3a0a140c281154d 0x2cf23b1c0590ec6 0x1b6c4684a8b8db6 0x2a9e36d89cc951f))) (q (q (w 0x4dc29082f71b5d 0x148616d8af885ef 0x22f2576c0d72019 0x14ec4674af986a2) (w 0x20ac2724b1b8a66 0x2cf60e289669643 0x21725a9c73b0d2d 0x2cf21b9c3731616)) (q (w 0x2d866668b0b89d6 0x106c108829516d1 0x173c0f28c7914a6 0x7962e78b590f2e) (w 0x2b8a14ac61d1839 0x2d6629287171822 0x1cb40f281d306fd 0x166c53384f91ca6))))) (q (q (w 0x1e5c30e85cf199a 0x4348434b6596c2 0x7f410081ef04ba 0x178c00b8137001a) (w 0x178e0098f630e32 0x372c0ef824d0d3d 0xe7c48e88c90bc6 0x11ec7b18b5916ca)) (q (w 0x1cb44b9897903ca 0x166c7dd8c151ca6 0x18742e78a670cf2 0xa544af818912ca) (w 0x2d843cb84f9114a 0xf2cccd12c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,636352261478005777130817495113),(1,972870438983245972),(2,220456510701574),(16,86441664369572614550798343),(31,7969898749689559433361),(35,386578382959305066761281567924922548912145),(36,8560329707621518287023),(38,1207024627612819469),(41,8707854111820878553233),(44,1474612),(46,8707854109071898124445),(48,8191075032088661450767),(53,139103321989303),(54,71939646596775861007605961),(55,62871743399181896949792904),(56,4685909879624235917343),(62,71333560125763489279221905),(63,1927573629621936148),(64,153824413075913878830497384359270262423572),(68,936845490254913678),(72,10201538584),(74,3122248623636637641182137018831449457473019929),(76,1393950400152250776219816961068337711733465113),(77,11073994836),(98,869295345074798742),(99,8296198800007900205062366265868313),(100,20605326109423714648438051064108302364),(101,227807264501285313114462691348),(108,8265100717857529208985),(110,34155733486830477845659665),(111,1040437078246555702),(112,1376313),(113,136904701567177),(114,69121965391603185937408012434232778777),(115,693272114071808711919443034120),(123,8560320691628049768585),(136,9445746393866841956512),(138,77380144848943670346965168),(139,549711270910478344306996461710),(142,9187564043773116645430),(143,7674638254518985408648),(144,51181038190616429812474762027075846164),(147,9445872500154771898583),(148,16644243480),(150,12544240884268099248148),(164,513182699754896265354874107342859243036680),(168,68007944125088694497583240),(170,23021427557448562566071506276893247187314365669524),(171,1157562001754292279),(172,72846340956972236735357093),(173,900799097895395409),(179,152464114477142015958780081212701322723377),(182,5132063712366074191956375471661081),(205,1153027620096696465),(220,1031448024424554697),(221,37782916796576829731733536),(223,1693419987928686648),(226,12214526006),(227,160535408902181),(234,2793753),(237,99136086627470547662479430),(242,5132066193687352328986141265764406),(244,126456052457639),(245,37782510783538179969622041),(246,1013428677709701277),(247,1040433780048076967),(250,121510330744989),(258,1071983720276615337),(260,3407843476352229105886034408251420),(261,1806001728584532012),(265,1139537711398584407),(266,12483674284),(268,792374714829082662683344633876),(269,34714589253346086510867337332210799097867137384480),(272,160535409041445),(274,8855477612800871121065),(279,9335137996365679403184),(284,76171182113334440891064518),(292,12819341489),(293,1085494519158907081),(295,10330901836137660358676),(296,2576145827361938038853907807453232),(297,8855513641600037798089),(298,139104932995301),(301,139102583947432),(305,37782658542155949306093600),(313,9445602261083425579153),(319,549703714644373313368162967694),(320,633898146381118055256826503336),(321,3122248622473400868261741403772090590672715801),(326,8855301951524279926928),(334,25692072022796618007052313),(341,626455393059973521956687487112),(349,136353804181590),(362,99136086640974748669124625),(367,77378373745324965554774164),(368,9335178527112722612397),(369,1878056576125411401),(372,8117414156583860076689),(373,257522661590296898781246423072),(374,12987079838376688615455),(375,756683907134595081),(377,240188175608732309326825422865),(378,1013428677710037157),(379,621512397762629680307025117324),(380,1013428127752904905),(383,1040442026452394150),(384,14905446626656480772125),(389,72845455256526777952116878),(391,8194885799887981708993058002346016),(394,8892344059559182336159),(395,1121518367436087446),(396,76473450484232698465886397),(398,139100905971886),(402,139101174472756),(403,106115557081245),(411,1013430327178879126),(412,8523364151435908800665),(414,9298280541413258756288),(424,138550613057660),(426,311992928758686608703401328670),(427,8560329687830308921480),(428,106115691282591),(431,7969961819875954598024),(432,105015642783903),(434,224854557212678),(436,105015575683230),(441,37782916652445147370790960),(447,1121523316177797284),(448,130306759336135),(449,9482495749231985631398),(452,117658348167263),(453,7969961801734012739732),(458,1139547610023649473),(459,1121514519011033236),(461,32040223973969267557728325),(462,12101573076292473528387),(464,1044958823038181577),(465,881519697280694527320983674912),(468,69823804988457783896965289),(480,16979255381),(482,761166618121920597),(483,972894631594893465),(485,1139543211641413806),(486,12027736550504854511622),(488,616566683673625960624711868614),(500,6653180060362701513108527769640968),(505,76473450488728050480898217),(506,140754200436967),(512,1044953874766045382),(515,7181353014),(517,84627943571747291191779350),(518,136903963369685),(519,15053020595190753755202),(523,16912449623),(524,12214845561),(525,14631420108),(532,12987070831176628543513),(535,147341873119245),(536,1044961022799651021),(539,4868332964281059952614886513688712),(540,1139535514053419196),(543,1491065),(544,138554573168781),(545,76473450412173454421926028),(547,13577312604388730724423),(550,2150158271677700482952799449350159),(551,12101532538946816909380),(552,119688268305299409180672066),(553,13577312602189103489072),(555,76171514123198172359172303),(557,7637744768020833730696),(563,8892371093253319286929),(570,702630816807034901),(577,2271892346101135253292025345753104),(578,8302007728899263750297),(584,123709689569481),(585,990910679573102745),(586,9335083938325132976273),(602,76171182117838041391014084),(605,309519165813126859626725482516),(614,279807698323500492044639010848),(615,9335047910077265846336),(616,240188175866946180767973277704),(623,58491711151697928791387780509860093977),(624,1022435877098930326),(644,4237620758465098451033005608500179732246298653),(654,136353804181624),(655,999917329071923353),(656,4612231007312170688537),(657,9224385467181551575197),(662,1711436583985127484),(663,77379554463065167384281233),(667,12987070831176427577376),(670,9335079443514820132892),(686,9335169515514951745656),(687,13023784157745156366365),(692,1135030266232471708),(694,1121527164602982526),(701,2292179711394690934325854790557728),(706,2555846082063747991168796903096350),(708,16107118704),(711,68010194893606652984156305),(714,7933005281333752307848),(716,2031671),(720,16644489270),(727,2031798),(729,13422764104),(731,13134568226422340100169),(733,1139534415212847257),(737,16644489343),(741,633901773380059439514267467926),(744,15436906723),(746,2435078314017396170758),(747,695754040107773738156682321940),(748,972863841443692680),(751,136903627808933),(761,7674566194725924225164),(762,136904768675993),(764,5030631864864080937448332884230327),(771,77681785917967723421442196),(773,14093884491595690663998),(775,1035937873914699881),(778,1026930674659958889),(781,139104396042469),(784,15638257893),(797,1121528813467656393),(802,25691887528330433447272470),(804,33854018585804027250196524),(805,76171182140357687318487176),(806,869283249036984348),(807,7932820615056929751176),(808,9298289548613519884462),(811,13134590744420476887108),(812,37783101241484723672686624),(814,126458200227924),(815,126457260007496),(816,12986944728738600443921),(825,1080994217999302828),(826,1135039063399170220),(827,1135037413527748780),(831,279808000370424893023302664236),(837,13503521126143398363185),(842,123160269267102),(843,131957436039342),(844,131407076245678),(846,2656628394086260350982),(847,127555161366694),(849,138553901179004),(861,16644751480),(869,3568273057008844520987282489614878585668354080),(887,1135030266232430748),(896,1013428127551529110),(898,17678329330529067413020104088523130923054683670360979182714905),(904,76473081297118850762317849),(905,9335097462319832473764),(906,126458870571104),(911,8560320698772526276774),(916,6510967953698156456450646360850464),(923,38388006895682650913603616),(930,21103786620225480697445307646606786604),(933,213859440934918),(934,138550679953532),(935,216058464190470),(936,1787965338030383127),(937,1139547610426122409),(938,14352044306644888551455),(939,222655533957126),(940,3318039),(941,9924825742699498405954),(942,636377351706831180215142916232),(943,1878034033720860692),(944,186930197864468),(945,954862087518232597),(946,1157562001888608368),(947,3547445),(948,67132504472680230207845412227055452185),(949,214020291254243630300654520572190951057105953430323206),(951,3318025),(952,18777495616067495222833151021032742918),(955,3318029),(956,3481873),(957,3547409),(958,1769972931565568044),(959,1135023665605476405),(960,25994340335143131013070854),(961,1153060608666992819),(964,3449113),(966,3514649),(967,3547417),(968,115153910974974218081640473),(970,3350811),(971,1139528367697477686),(972,227799103182078234648912281620),(973,3514653),(974,3547421),(975,3383583),(976,3547423),(977,187475122028636),(978,3252517),(980,14352044320389790793794),(981,990910679573217349),(982,1783483730447679532),(983,2515281263158786803703400460992540),(984,1819512527466643500),(985,1842030525603495980),(989,136904701452441),(990,3121461),(991,2535551293664313977727450777919519),(993,1044961022799282313),(994,1031445275377049801),(995,9445872497404247769248),(996,279805884528888644087987830792),(997,1040435979809554582),(1003,3547457),(1004,3252551),(1005,8892344059559316725920),(1007,3318087),(1008,3318109),(1009,14362935368),(1011,309519165702320285048851537928),(1012,9335178522162772680869),(1013,3514697),(1015,14942340130748496445506),(1016,8892362091552025682056),(1017,14610298737421724516418),(1018,1117012568181407864),(1019,77380587588826833874542796),(1020,36573843258877928788131872),(1021,1040453574143418569),(1022,154487088513044),(1023,187475121897532),(1025,3514709),(1027,136904768659609),(1028,1071983720276877513),(1030,111225787599526599590420497),(1032,815244451823952017),(1033,126457260597391),(1038,136904567349449),(1039,1026930674659663941),(1041,1878058225996693540),(1042,15532644956004581810249),(1043,3481957),(1045,981902929958609095),(1047,999917329072070806),(1048,2271899778577775274351287710793772),(1049,1062977070778040533),(1050,285857938153959657355948328153388717142769378552823852),(1051,1117018616032043094),(1053,1387144422915022873),(1054,1040455223679312073),(1057,3481969),(1058,100617462030484),(1061,1080989263351193705),(1063,36573843258876829008003104),(1064,32644834507272615811907604),(1068,1153060608063275196),(1069,210469454010731880316336865309),(1070,1711436585125814325),(1071,148569731631237256790002532360),(1076,72846562326919316090921136),(1077,77380144799411771899838671),(1086,9298113844446847803421),(1095,117661972291668),(1096,76473450434700799750308045),(1099,136903627710633),(1103,1139534415213011092),(1105,15302574180),(1108,548888),(1115,126458065313876),(1121,4464580473188065386516),(1123,8707709976289488240677),(1132,136903425990740),(1133,448188096881079768412525994076),(1139,8560262144832222838920),(1148,12986944728737795022865),(1153,12101681162682389569604),(1154,186922681524277),(1155,8117436686676624883865),(1156,8892362086054467592393),(1157,2810232856300132929046584572942725096162959457),(1158,262470492037476332791379730455),(1159,1013428677710028948),(1160,11806208971939372064785),(1161,1139547610493493464),(1162,38387453493345594139607071),(1163,53174799359225511359639995601284964372),(1164,3136248264494130839572),(1165,37782510914157413711216669),(1166,3579051200253008257049),(1167,1121523313090666665),(1168,77682819084263437972709545),(1169,436900846605934617),(1170,136902150586440),(1179,1126026915805282482),(1180,14227923028),(1181,8191327264456335212694),(1186,131956831412336),(1187,16107618416),(1188,1121523315909402817),(1189,37782326334112942036033556),(1190,38386973855492673059938324),(1191,126458199531606),(1192,968384432951263385),(1193,96718751334929821528743961),(1194,131954348261448),(1195,968384433085481113),(1196,9445746396065931976861),(1197,1013428127954034847),(1198,9335020892328396513439),(1200,1491011),(1208,15089914069593136472110),(1220,30528956037008634526957641),(1226,314456417236916847111951343636),(1228,4888635188482085977066728710340777),(1235,104465886789684),(1246,77380587521267887567216724),(1247,981901280825409620),(1255,14228070484),(1256,15436070967),(1263,1753209),(1264,10604191774),(1270,11843318662559812943920),(1271,309519165813126859627061223453),(1274,139104932864215),(1277,13023964321524212211785),(1283,16643981367),(1285,17614238568164229386743457245607403566),(1286,127555161342009),(1287,16644489336),(1289,96717644530288698027540505),(1296,96716463916146683877253149),(1297,126034354072502719222325301),(1298,68010121088617062100770900),(1299,13023653535211940134932),(1300,12148121757),(1301,104465887043734),(1302,111225344864159682557190192),(1303,103366241099933),(1304,563009333223923732),(1305,1117003217701371920),(1306,3416421),(1307,34156213174255431426113604),(1308,11363577188362517651481),(1309,15436775508),(1310,67103352950431796761452694),(1311,3416445),(1312,14056855885013754445856),(1313,1589839395522650204),(1314,4612172460519766851616),(1315,9445602264932655825053),(1316,1071984270166614182),(1317,120960776315090),(1318,4685909879623765975069),(1319,66498963579883554308522124),(1320,3383679),(1321,131957435981998),(1322,972894631594893493),(1323,37783101313563760603562032),(1324,314474553079800153585719410768),(1325,11363464596172608610329),(1326,1878047778421514265),(1327,981885336094474395),(1328,1157564209166024768),(1329,77380587593332631518183569),(1330,1139534415614607388),(1331,9187550532977523703905),(1332,7674638256168521310344),(1333,1445686270268571668),(1334,1157562001888608320),(1335,1121523315238051993),(1336,314474552304843223513530892319),(1337,38387453493361538668937248),(1338,314474552304843221312897015837),(1339,1445708813008764960),(1340,1157494381789249600),(1341,594281345077893341827520979110),(1342,3416405),(1343,1589826199973699657),(1344,8707894651363880632489),(1345,34155881083312061513474077),(1346,8560329705973257527465),(1347,68309917077839401898655768),(1348,3514721),(1349,15436791929),(1350,4686035998006323879967),(1351,117658214146076),(1352,14130642861308592652320),(1353,11363577186163292930073),(1354,1878031834496139284),(1355,8523368657784919367830),(1356,3449173),(1357,1013428127752511641),(1358,117110270763177),(1359,1139528917520589001),(1360,314470018906806646048475709472),(1361,1153058409979486409),(1362,106115355779241),(1363,126458199482470),(1364,136903694819497),(1365,262470492037476332793191841836),(1366,9445872513898734166197),(1367,70126220793698691430211720),(1368,123314344747336099095494722),(1369,990910129817165977),(1370,16643981399),(1371,9445872497403912134830),(1372,9335025395928627650708),(1373,824256600089026713),(1374,756693258352181276),(1375,8117540287063864549524),(1376,8560262140434176327816),(1377,860288146155643045),(1378,3416373),(1379,9445872508950931939516),(1380,9445872508949925167261),(1381,314474552046588804280963293213),(1382,2793781),(1383,3136252768095167610900),(1384,25692182716769110367436820),(1385,38388006895679902000087060),(1386,977365239832690760),(1387,2924885),(1388,3837377677627759034388),(1389,8781695141206178586793),(1390,102762421323924269040902169),(1391,855784546259771542),(1392,927853684095951003),(1393,29319845709414273399390228),(1394,1153060607593250925),(1395,1013428126947205273),(1396,116010759012502),(1397,9335052421375286984858),(1398,7896030721795903651988),(1399,14362288214),(1400,972883634532098201),(1401,13422362679),(1402,1715904447135522836),(1403,4612100382582213353492),(1404,138550612819992),(1405,3121509),(1406,169882935853116),(1407,37782326334113491791937556),(1408,1711436584387518493),(1409,8191322758108935544991),(1410,1445688469493293076),(1411,1040449173949046870),(1412,15348200035464847687728),(1413,1121515618522546230),(1414,37782326356634788933599264),(1415,972865490979594376),(1416,562996686424023069),(1417,711647910324084761),(1418,105565331120192),(1419,136904768659657),(1420,756683909819277361),(1421,954848891298914397),(1422,1121523314164293758),(1423,711652310518341665),(1424,67103426737417438858125462),(1425,1121528813870129321),(1426,96718751479049957943935007),(1427,3449161),(1428,9187518998432739565764),(1429,2453374650066725551208452731874227051252883464),(1430,1076487318427615404),(1431,76171182117838041390874820),(1432,37783101282028116576272420),(1433,117657945759768),(1434,4612172460519766851664),(1435,4612122919274463854624),(1436,4612122918174146920480),(1437,76171182117838041390948556),(1438,14362787894),(1439,309519165776233364882236907537),(1440,136351656697976),(1441,100617461989524),(1442,9187455929888497270838),(1443,99136086640987943144570948),(1444,75264192569184845861290136),(1445,563003286044024861),(1446,1040432130780553366),(1447,1139531116677685405),(1448,100065759715352),(1449,9482747981599390310574),(1450,1535784654316535844),(1451,9335097462319832735945),(1453,139100905914525),(1454,26125523834744543262775689672621798926481331822614),(1455,8707709976289488314508),(1457,864791745917010068),(1459,139100503318685),(1461,9150666049822886010953),(1462,154487558414356),(1463,1044961022799585461),(1464,136905372770497),(1465,136904768676053),(1466,1085491218207924381),(1467,1031445275444158621),(1468,117661971939383),(1469,8412616123095850721344),(1470,262463238002884740210099429399),(1471,125356540420196),(1472,3062901365860783516316122185146376),(1473,19647332235249631598215188),(1474,1531274456545533977),(1475,12987016787981905764384),(1476,1153058409375523029),(1477,37782916652445147639250976),(1478,1376343),(1479,131953610186864),(1480,136905372663977),(1481,4612194980717128228937),(1482,12986944727638753157151),(1483,15975132587005468377096),(1484,1153027619291390109),(1485,12987016787982039646225),(1486,14647043593583743614985),(1487,1531279404817883209),(1489,1121527164602982497),(1490,9298240004618901536937),(1491,37783101282031965672382484),(1492,574473397570256378651057291349),(1493,9187518980837935972488),(1494,37782326446708430479990809),(1495,9445872497405053116589),(1496,563000536660934676),(1497,4612122914324849532953),(1498,126039077015523863183728732),(1499,67103315912816914783772817),(1500,208919893876828),(1502,13134644792563942072388),(1503,7932964725840985636894),(1504,129757943210210),(1506,4612100385330992422932),(1507,12617949362),(1508,5132068672287477158941551637012628),(1509,8412616117598292582454),(1510,120960776331477),(1511,12617965749),(1512,4612100396326712680473),(1513,1139547609352544449),(1514,106115020169373),(1515,1044961022799683748),(1516,103366375415972),(1517,58035080926042198874169369),(1518,29319587378422851043532808),(1519,127008962584745),(1520,11363577185613537116185),(1521,11843489769653738348552),(1522,257520848017045989605989679112),(1523,34155733486841473699938324),(1524,229254349103124),(1525,125906229543069),(1526,3579082728199984250900),(1527,869298644213735593),(1528,1040441476293132342),(1529,103915996954781),(1530,1121528813870317761),(1531,45639163551971814829924372),(1533,279804977834523939713378205728),(1534,14362001463),(1535,14362787926),(1536,9224371956382870790301),(1537,10330793705214771929108),(1538,1531279404348022804),(1539,279803768724205352552310767636),(1540,29319587432472643843104788),(1541,72846340781319754492461215),(1542,227806659411186194648897077268),(1543,7379400274594278998037),(1545,99517749108884),(1547,864791196093325337),(1548,139104932995304),(1549,14362673279),(1550,139104932921537),(1551,117659959025718),(1552,3481929),(1553,117660630114368),(1554,2695449),(1555,2629913),(1556,11843061914494528831508),(1557,160950945523554989120541605908),(1558,240188780772708466185849970720),(1559,16107044951),(1561,1753256),(1562,6715317457704702353462),(1563,136905372664001),(1564,42540427859498684541034913448173207702),(1565,14227791956),(1566,1121528813467656361),(1567,314474552304843223513531080736),(1568,37783101264017566357487648),(1569,8781695141205171814550),(1570,4612100382582011887636),(1571,62870636653085369849487502),(1572,106390084249006641368277023),(1573,972870438983278745),(1574,1711436585461653596),(1575,124258908332187),(1576,1711436585461260333),(1577,96718234826099057001496593),(1579,15033376864),(1580,14363033684),(1581,720662262310944913),(1582,309519165702374326594508857369),(1583,70126220964835477874401430),(1584,68010194889103605864071327),(1585,68010194893611054185111712),(1586,96718677547953526690521113),(1588,4612194980716792684617),(1589,37783101282028116576018457),(1590,1711436585461653564),(1591,37782916828106975731023932),(1592,1121526065091354820),(1593,562996686692261908),(1594,68725181423645),(1595,113260906135695),(1598,1531292598487195673),(1599,140754200305879),(1600,99136086640974748803276808),(1602,140754200305877),(1603,136904298897601),(1604,136905372795105),(1605,136905372786913),(1606,105565935476894),(1607,1044962122512515238),(1608,1121523316177813670),(1609,136904298913985),(1610,314470321470415540720478142508),(1612,1013430327178879174),(1614,136904567234713),(1615,9445872508950931841197),(1616,562996686692261913),(1617,9445746381770133455005),(1618,2109568691251538281200733216997384),(1619,11363577188362450542617),(1620,9445602263833748177041),(1621,36573843403009610880581664),(1622,633901773380077451713015414940),(1623,136904701649097),(1624,11363757335096391540756),(1625,8486470664937690030233),(1626,99517748904073),(1627,562996687027806228),(1628,972877037261029529),(1629,9445602261084499345565),(1630,8560329682331811217561),(1631,703177750965524787600768081940),(1632,8523364136590958207135),(1634,77380144799408473029337248),(1635,77379554476576516559077533),(1636,972888031169323161),(1637,118757994471574),(1638,136904701681880),(1639,136905372795073),(1640,16644751446),(1641,1031442526463664276),(1642,9445872497404247711892),(1643,1139543209829392544),(1644,1040435979809603759),(1645,84626873647068122326442006),(1646,626473226191728011716364329117),(1647,37783101282031965336838192),(1648,1135012671898640540),(1649,12617949321),(1650,626464157218722868461999202452),(1652,124807187701924),(1653,125732454672496590512594952),(1654,124806717800596),(1655,77380587593332631719485585),(1656,1130533264211607716),(1657,9298185943824139460677),(1658,84627205701971148200394772),(1659,864796144500588702),(1660,1711436583582310429),(1661,1711436584253612092),(1662,127008962437301),(1663,131403921899695),(1664,100617462079638),(1665,864791745917075606),(1666,77681785940487368946647176),(1667,96718751334932020552007711),(1668,8191178623676855869590),(1669,9445602261084432236694),(1670,106389641527147772022104089),(1671,72846082459336082153635976),(1672,8855301943827497287845),(1673,136904298922177),(1674,16644735060),(1675,8855337958878606925848),(1676,14647097636781151133702),(1677,139101174472878),(1678,136905372786904),(1679,972894631594500233),(1680,972865490711117969),(1681,2031703),(1682,9297978754048064987190),(1683,9298194926832661831741),(1684,9298059818841827450941),(1685,136904768676041),(1686,6493974569610130817105),(1687,84628386334138555909193748),(1688,309519165702428384634584989728),(1689,9445602263833949479057),(1690,99136086640987943144554504),(1691,240188176051521727687804821529),(1692,139104932995241),(1693,1265562078530797588),(1694,227806659411186194648897060872),(1695,96718751551107551914565649),(1696,140754200223957),(1698,46527199029472871310506186181634629652),(1699,1787965339640995863),(1700,123314603042287727034376258),(1701,1531274456545533971),(1702,12986944727088862855199),(1703,61147003104702867452716371966354128924),(1704,3023129),(1705,52896666541324006669254792),(1707,968380035039117471),(1708,12544222866020157857817),(1709,74961333785352945877303326),(1710,1531277205727518788),(1711,65803925514002631188444720421774032925),(1712,12987079838376621940768),(1713,869299739899117598),(1714,84627943571735746252578835),(1715,3579091739247865233428),(1716,9445872508950931742894),(1717,1040432131183288470),(1718,990910679573217461),(1719,9150589481488032718968),(1720,626472621212277855036726567032),(1721,136354877923448),(1722,9150553444994096554104),(1723,119860593524862),(1724,7674750854955969781905),(1725,12987016787981436035104),(1726,1153060608667254963),(1727,9445746392766927315089),(1728,12987070831176964505632),(1729,314474552895139031673011953689),(1730,990910129817329812),(1731,160950945671164970507236982804),(1732,1139542110049312935),(1733,12986944723789791436832),(1735,31435797858558812415623188),(1736,106390084321065883868069917),(1737,36573843218329037118291988),(1738,15436071033),(1739,1040437629076996246),(1740,1139516820879220900),(1741,86441664311034065799340054),(1742,18610672720312785016853349397329739785),(1743,36573843218329037118275592),(1744,8781695141208057897161),(1745,990910129817288852),(1746,532355325019664381411561349136),(1747,99135754568056224505602065),(1748,1531274456545304595),(1749,990910129816895557),(1750,3088713),(1752,7932955736241568268447),(1754,96716463898127886784397343),(1755,16644882552),(1756,123159664599136),(1757,275400254543043811059959277212338185418049960224038978),(1758,8892375605650314944687),(1759,9445602263833748308143),(1760,257520848090832965900827885576),(1761,67102393539577285327372433),(1762,279796514173050885457527865361),(1763,1589840494832894014),(1764,9335169515514481582200),(1765,9335115471767049961629),(1766,9150553435095270621214),(1767,2109568691251464602314677927723016),(1768,1535760462040702996),(1769,8781690634858913194150),(1770,70126220906306276918108296),(1771,9150670547930928717944),(1772,1134993975838253151),(1773,309519165702428384634585186336),(1774,100617461145637),(1775,38388006895682649101434911),(1776,136903493492905),(1777,122408425186410819356295234),(1778,119688342092277903713206338),(1779,16644882519),(1780,1121517267924459668),(1781,9335178533711067709628),(1782,12987079847173117173777),(1783,111225787599528250737033264),(1784,12987070831177568526368),(1785,4612122919273993863188),(1786,9445602263833278390417),(1787,68010268698602297355378833),(1788,240188780329855988082560630792),(1789,70126220933327874010955926),(1790,9297978721614351212598),(1791,1878069770600489028),(1792,869294244891959444),(1793,72846082454832482526281868),(1794,972890232944378001),(1795,62870636662092569238446220),(1796,72845455265533977341075596),(1797,1040432131183337631),(1798,138552827412601),(1799,8486204919017993150497),(1800,131957436063918),(1801,37783101282034714451451940),(1802,871608923411475773052359835680),(1803,1013427027099984008),(1804,96716463916146683206115345),(1805,12986944721041146249247),(1806,10201391128),(1807,14093884489946423107615),(1808,126457864585415),(1809,122608969900183),(1810,140754200223897),(1811,4612172460519766360093),(1812,12986944728737324933137),(1813,18777576763039185704515063686598361120),(1814,139104932864216),(1815,77380144799411771899830473),(1816,990910679573143709),(1817,7674566192526900969608),(1818,2576128492272046993798201755557932),(1820,139104932995288),(1821,2031784),(1822,69521204589670402100879510),(1823,1884328),(1824,130870905739045294737457183),(1825,1121517267789873300),(1826,4464621025926817800248),(1827,139104932864153),(1828,9445872513900143747292),(1829,76473745614135025456554185),(1830,940904556003774102237438550069),(1831,9335137992517186986129),(1832,1747438439814529037),(1833,140754200355045),(1834,9445818460804647592017),(1835,14093884491596093440062),(1837,15680241429891131244592),(1838,972895731307823254),(1839,1884281),(1840,16644751528),(1841,972895729294246041),(1842,77380144830940816776732848),(1843,1711436584052072501),(1845,11363577188362517651485),(1846,9445872506201683009693),(1847,14020088508101866037301),(1848,309519165813126863475016474677),(1849,139104932790465),(1850,69521536649081426923864264),(1851,7464498730753579028238997021065296),(1852,4612122919271846379549),(1853,36574175444404036694376480),(1854,4686035998005518393373),(1855,131404995559591),(1856,9335025395928627650713),(1858,8449581680390569533588),(1859,279807698175895011507852148768),(1860,70126220906306276448305288),(1861,250093207781356229803358027796),(1862,1062975420302393508),(1863,8892375602351042011334),(1864,12987079838375883300889),(1865,309519165702428385735371628561),(1866,972895731106570390),(1867,13023838211936606199833),(1868,954848886466486293),(1869,6235715653377287422097),(1870,11843246591219194896409),(1871,972894631594926228),(1872,237502900961340),(1873,12581062299976127127581),(1874,12987079838376688607257),(1875,118760477499542),(1876,96718234826097957221376017),(1877,96717644530285399425548319),(1878,131957436178606),(1879,1121528813937500375),(1880,9335137996365948010660),(1881,8855482117502895767718),(1882,84628386370167902683971601),(1883,136902687924377),(1884,1387190602873372725),(1886,235303609368632),(1887,1139528917520195737),(1888,1153060607593439420),(1889,96718751334932021088870425),(1890,15034138720),(1891,711654512695975969),(1892,626473226597592430477972045996),(1893,9187491980683735875782),(1894,8781695141207319584934),(1895,111225344864159680946511889),(1896,136904701575337),(1897,140754200223945),(1898,1080973868241920017),(1899,5192923327529852774867304413634710),(1900,62871706577752443885592712),(1901,72845344589573134576918664),(1902,7969952820925856006289),(1903,96717644530288698296041501),(1904,122416283436329225825755142),(1905,123709689569425),(1906,77380587633869427217891501),(1907,8191322751510859112615),(1908,991299),(1909,2031683),(1910,100617462005910),(1911,72846340934460285912645768),(1912,8855482117502896029894),(1913,6653437518339196800118881595760708),(1914,1022438075987951764),(1915,71939646596761015184359593),(1916,15436079171),(1917,17614238573113873849913672600012554271),(1918,864795044384989340),(1919,139104932995303),(1920,1031424932129874068),(1922,11363577191111296720925),(1923,1585320401457225760),(1924,76171514195257415664574656),(1925,131957436039345),(1926,9335083936124767641736),(1927,8117540287063663386822),(1928,136904701550793),(1929,4612172460519766794272),(1930,10330793692020162609172),(1931,1040457421293019305),(1932,959367338091905181),(1933,711647912471830561),(1934,7121298993149788815517),(1935,4612194980716792684564),(1937,693275741587137331949891428374),(1938,96768366002325),(1939,968374537145335961),(1940,72846303851795112801779857),(1941,1032479775680835256241130905653),(1942,66196547657539709675143308),(1943,1531292599292960788),(1944,1040435979809603753),(1945,12986944727637813633041),(1946,92914571714612),(1947,8449514115399096279176),(1948,125906363785369),(1949,72846303991423745291264150),(1950,75264155684703896891482281),(1951,106390084249001693230407705),(1952,1121528813870293145),(1953,132505782591689),(1954,1031445275377049748),(1956,131957302001805),(1957,9335178538108174434461),(1958,479138343962291102634094280808997119688736),(1959,1121515609998917656),(1960,136904567357609),(1961,12986944720490987782175),(1962,66498779337617298539855896),(1963,136905372475561),(1964,977398225181523992),(1965,131957436039359),(1966,1531332181376016404),(1967,75264118773201901591314632),(1968,2515281262251981731506388558430236),(1970,1878056575655550996),(1971,720662262310944904),(1972,7969961814378463568008),(1973,99139259521503217662427209),(1974,139103322169557),(1975,968378385771577497),(1976,8191322751510859006111),(1977,1134976381840236629),(1978,15384967396431199903769),(1979,10367453011131249369113),(1980,972895727750733977),(1981,123709487833241),(1982,12544240880419003080729),(1983,38387564029689350561570836),(1984,11363464595622852763668),(1985,56494056015493839418056449965535977478),(1986,68010268698602296885616785),(1987,1711436585125765173),(1988,96718234826099057001693229),(1989,11363757330148387692569),(1990,2555858464788871334371309776289822),(1991,139104932864213),(1992,14905541226988472623148),(1993,567506885604466773),(1994,7047507509406495703176),(1995,8117454704923626414228),(1996,792374714829100678731658534944),(1997,761196308493181078),(1998,972894627769270408),(1999,8523350625792277422164),(2000,12839492374438441771036),(2001,13577884560991651110985),(2002,93091014645394101443600404),(2003,869295345343234198),(2004,9335047906772287815708),(2005,14610298723676822274079),(2006,47193029724323313617888399344764354576),(2007,77380587552798586611278025),(2008,1085497268072390852),(2009,115457101755155197461012511),(2010,8892362068459999576233),(2011,815235105437220888),(2012,7896017197252722999317),(2013,6715425574331791884309),(2014,14020088505352482988085),(2015,14905446628856040955950),(2016,8264952076524132671509),(2017,5756032705080064180249),(2018,9335137994714465509540),(2019,8855247886883912065045),(2020,810733705034899477),(2021,8302007703607811670161),(2022,819738703185846329),(2023,1040457421158785193),(2024,76473450434700800018342033),(2025,1044961022799683765),(2026,76472675441731484377055377),(2027,17614096554156082120668585983861948447),(2028,1031427681043259561),(2029,9445872508950931685533),(2030,9445872482560639369390),(2031,1022421581300023446),(2032,106115691372716),(2033,702630817612669013),(2034,1040432131384615062),(2035,11363937490076602638361),(2036,76473450434699699634307231),(2038,1013398437113085968),(2039,1121528810111836326),(2040,14362329191),(2041,9445872482560639352992),(2042,126454038732824),(2043,8302007711304795758740),(2044,12885893184),(2045,12885614656),(2046,136904298799273),(2048,9150287705672744869909),(2050,9187491944945446731924),(2051,702645113209921557),(2052,131957436178623),(2053,968374536474124318),(2054,100617461874836),(2055,68009715098090362155139208),(2056,8264852992934283845665),(2057,96718234826099056733061137),(2058,15436070999),(2059,1040457423172214948),(2060,8892375605650314879142),(2061,9150598491985956544632),(2062,9150598490336890331256),(2063,8194885795656482901275589967519776),(2064,77380144848943670346776751),(2065,871584748436961944105837625376),(2066,9445872502353861918877),(2067,7121298999746992775313),(2068,16644489303),(2069,815247201072816281),(2070,1139547059529613432),(2071,8560329677933764706449),(2072,126456052047926),(2073,15436529791),(2074,1044961022799282325),(2075,15436529751),(2076,846776247426293908),(2077,815247201408360596),(2078,37783101295547712826679369),(2079,9335092950470780846232),(2081,986407080079646870),(2082,140754200338601),(2083,1085493418036633764),(2084,71636566447463096423882820),(2085,70126184012817579273388168),(2086,9187518997881305768086),(2087,74961702832839809687953528),(2088,1121523315104096409),(2089,67102135271650004401569934),(2090,7969817686545936883848),(2091,126456723136576),(2092,15436611648),(2093,126458870620256),(2094,13577600837514064363600),(2095,2576145827664243249198766473297964),(2096,562996686222499865),(2097,12987016787981905371153),(2098,41208988833455082176971848249331884052),(2099,12214845543),(2100,169882935984220),(2101,77380144848956864352297136),(2102,96718234970215894479208465),(2103,1153058409308422313),(2104,1884247),(2105,34155733495837677100400657),(2106,15436791934),(2107,1116998264529788953),(2108,9335169517714511872120),(2110,596757225156310956348273844374),(2111,9445602263833748308140),(2112,139100369002653),(2113,13577871053491706396720),(2114,9445872513899338244253),(2116,125906699329684),(2117,7084410015749225414812),(2118,84627500890423567606530065),(2119,990895282651865233),(2120,38385793119740276307787796),(2121,9150598491986426708088),(2122,7969700589106596290696),(2124,99517144424533),(2125,15089945617330784911409),(2126,84627500890423567606513681),(2127,1130507972356915350),(2128,702645111263600673),(2129,15435874391),(2130,1121520015696404552),(2131,8486204891529061244949),(2132,67128589932964404224782481017440477216),(2133,1139510223205376148),(2134,124807321936022),(2135,75566055071195379099197599),(2136,1139547609352380569),(2137,1139541011611467950),(2138,869295345141883030),(2139,12214657078),(2140,139103053717710),(2141,15436030054),(2142,299615645240548861401681559577),(2143,1139537711398125655),(2144,139103657795686),(2145,8560320698775479451861),(2146,8117526762517664342161),(2147,1040457422299799716),(2148,1139531116745236676),(2149,2150116177182228783602249391816713),(2150,9150485859658302169097),(2151,1139547609218162841),(2152,9445872513898264404125),(2153,819738703521325109),(2154,648587620473053193),(2155,68010194893611054184792209),(2156,77380144848951916751347888),(2157,1265558229099126809),(2158,12986944719391476154397),(2159,8855301950424768430248),(2160,8560320695476474421396),(2161,711654511488016417),(2162,4612231000715906424861),(2163,14093884489946221633567),(2164,8449568166842304110745),(2166,16912449639),(2167,126454038781976),(2168,8449626716386238996644),(2169,1080973870188404841),(2170,11363937490076535529497),(2171,9445872508950931792053),(2172,1157564208629350464),(2173,33853833920188962826453008),(2174,702640713217089569),(2175,16913186940),(2176,15385147562959034818633),(2177,138555177050236),(2178,72544109506583724813828296),(2179,343040352570747544533255624590855504076820),(2180,125908377051314),(2181,1013428677709996189),(2182,616566683673625942480555237545),(2183,138553901154425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722853 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7942e78921124d 0x1e5a0f2c61d0de6 0x1e5a14ac50109ea 0x7944b484fd09e2) (w 0x2cf20f2cccd052a 0x178e666896909e2 0x2ecc4528a6f183d 0x257c2f381d100b2)) (q (w 0x25dc4bc873b0d5e 0x173c2f18a6703ca 0x25945d28e530c3a 0x2c2c30e85cf03ca) (w 0x27b41bd41e5999a 0x7960f289268bc7 0x43fa4f6c2fd1471 0x2662585c6f709f2))) (q (q (w 0x36f482286b31f6a 0x2f024ccc5cf0c3a 0x18742e78a670d5e 0x236445646af9ca6) (w 0x166c3a38e5296b3 0x22f2357c6af06d6 0x19d45e04b0b9616 0x285c5d989c096c3)) (q (w 0x299c232869696cb 0x12925b4c61d0b9e 0x2da4043445988b2 0x18742e78a6708b2) (w 0x2d9445c44598b36 0x2da65d988a096cb 0x2c12d84f51d11 0x1abc30e83b5202e)))) (q (q (q (w 0x3cf25d0cbdf0b9e 0x7847a88f1714f6 0x29ea5ddc61d0b9e 0x56c3544bc39cfe) (w 0xcec1bc87d31086 0x2c645a687cb163e 0x134e49b845909a6 0x1c4c329870f0516)) (q (w 0x6400680130bce 0x3841b58a670cf2 0x166c666850f1ca6 0x173c30e86af1776) (w 0x2c68884d28517 0x194c337870f0022 0x3b9c1458c7106fe 0x3bc40f1841108c6))) (q (q (w 0x394c2878bc30bfa 0x299c33c859b199a 0x1abc1b5861d0b9e 0xa2e5d08bbb01c2) (w 0x274c40e8bbb1279 0x1abc67e82130516 0x2eec12d428b83ca 0xa2c37b8c9d09f2)) (q (w 0x96e0f286af0c3a 0x430a145cbbb1261 0x13ac5c48bc10e2e 0xa2a269c5cf0c3a) (w 0x134c67e86af0426 0x173c12d88071c96 0x9540f286af0c3a 0x26647a8425b8d5e))))) (q (q (q (q (w 0x173c53389290517 0x7945b8825b0c3a 0x13d45dd892889a7 0x24a2357cffb12fe) (w 0x79426986af1ea2 0x104459d425b84b6 0x1cc430e85cf16a6 0xf5c64846af9ca6)) (q (w 0x3c4435781e30d26 0x2a4a357cccd09d6 0x704497853320d2 0x10ec53d837f21fe) (w 0x2f045b08c910ca6 0x1cc4666820d03c6 0x33f402c80e11ca6 0x18742e78a670d5e))) (q (q (w 0x166c1da850e8e27 0x2fc238bc0db199a 0x20143c780ef05de 0x3b1c3b1892f0972) (w 0x8dc1168459026e 0x355c2f3800d0232 0x3b9c00c8013002e 0x83c1cf8717103a)) (q (w 0x17f45b08b2f0aca 0x294c208841508c6 0x384357871316a6 0x173c533859b19fa) (w 0x394c39884d30c3a 0x89208cc25b03ca 0x2cd209bc61d221a 0x14cc23d86530b02)))) (q (q (q (w 0x22fc45585e7113a 0x646ab8f4f1172 0x333426585f5103a 0x2d4c2088b2f1616) (w 0x18742e78a6719fe 0x22fa112ce530e62 0x12ba22ccc9d1666 0x83c32886d5044a)) (q (w 0x2d4c208841516c2 0x173c53386af19fe 0x89630e8e530e62 0x173c59784112209) (w 0xe2478945658c3a 0xae407a811702c6 0x118c23285fd057a 0x194c5a98a53082a))) (q (q (w 0x345b085e7041a 0x299c1dd8019002e 0x394c398861d0b9e 0x116428785650526) (w 0x299c3578ccd0b36 0x394c3988b0b0b9e 0x3b9a08bc2250c3a 0x2f0c2fe8ef108c6)) (q (w 0x4641128b59022e 0x96c66681370d5e 0x18742e78a6709a6 0x13c43a3411783ca) (w 0x24ca08ccccd1ca6 0x4de08b8ccd09e2 0x8964e482130e8d 0x279a12dc6e10ad9)))))) (q (q (q (q (q (w 0x293c3bf43bba206 0x394c2e085b902be 0x12bc49b82bd0572 0x2d8400b820f0ca2) (w 0x104420a846308ca 0x173c2fe8ef103c6 0x159400980590c3a 0x4e28384fd19fa)) (q (w 0x8345e0843b16c1 0x141c2b2801314a6 0x96c499861d0b9e 0x79408b8137199a) (w 0x2722009c1371262 0x142c40388d90782 0x4dc6668013207e 0x79408b8cfd0c3a))) (q (q (w 0x4c64589328027 0x2f7c5dd4013822e 0x79400982050516 0xea422f8f0a8027) (w 0x7843158a850bf6 0x4de0f082fe822f 0x4dc0f1c36101ad 0x41343dd86d11e62)) (q (w 0x18ac37b8117112e 0x2a1426c8f3c822f 0x78416082c70da2 0x303209bc62b0dee) (w 0x26947e082d7074a 0x14f445889b71302 0x284a0f2c52500b2 0x2efa102c2d71852)))) (q (q (q (w 0x28c1028991129a 0x1604128420f8176 0x22ac45f889d0c26 0x245212dc8b31172) (w 0x25f44e388ef05ae 0x58c0f2825b041e 0x4400a811b025e 0x1c945d585250ace)) (q (w 0x1d1c01982f10ce6 0x9241468367191a 0x1a7c02c825d0706 0x13ac7658f71123e) (w 0x1bcc37b81e10bea 0x105420886790676 0x1b3c3648f5b08c6 0x2a143688d6b0176))) (q (q (w 0x45c09b825714a6 0x38aa0f2c62b0026 0x268c16b81890c26 0x272c4bf89d3115e) (w 0x1d1c02c82250426 0x12fc1148ec8841f 0x1d1c10790ab055a 0x30ba107c25d0a1e)) (q (w 0x8a61d28ad90c26 0x8a44e9861315b1 0x8a645187e3074a 0x25ec4bf80011305) (w 0x8a2000c9871316 0x40e415680930382 0x92410784fd1f3e 0x1b440f281e10706))))) (q (q (q (q (w 0x10445298a850d92 0xcec33c82571eb6 0x45c37986f7026e 0x226a114c62b0026) (w 0x3f0c6c3425b98e6 0x3f2412d82d71622 0x2abc00480330266 0x2ec19d80d702a6)) (q (w 0x4dc12486d11ad6 0xc2437b85b90b82 0x1bcc397910300b2 0x13f461d862b022e) (w 0xdca099c62b0dee 0x274c457865505ae 0x97409b833b0266 0x45c379872f2206))) (q (q (w 0x4ce45180590c56 0x8a4099800112f9 0xe0c124820f09fa 0xcec37b86f303c2) (w 0x1b247ad84110cf2 0x95c5298a850da2 0x18ac0098117026e 0x18ac0f0869f03ca)) (q (w 0xa3400885f28003 0x3c4079835703fe 0x4078ccbd019e 0x119454286d11ad6) (w 0x95c7ad8a531c22 0x4dc31586f703c2 0x7840784001822e 0x22bc7dc820481e3)))) (q (q (q (w 0x11fc0bc8ca483cb 0x232c4408613013e 0x229c4c5897b1306 0x84c87e81e4841f) (w 0x83c0998747044a 0x1c609812f00b2 0xd8401280090066 0x35c0a9814d155e)) (q (w 0x78412e83830492 0x2ec1df833b0de6 0xf5c22a846101e2 0x45c37b813709b2) (w 0x18ac0f0869f0c56 0x35e30987c8800f 0x17ec6218a49000d 0x4c0f0800115b6))) (q (q (w 0x240c10040018c56 0x295c0e087e504ba 0x384c1d285332202 0x258c4b2861308f6) (w 0x307c32a889709d6 0x4c4b5862b12f2 0x44b9896912ee 0x3c600081c4800f)) (q (w 0x13e44b283c512cd 0xc3a08bc96f100e 0x3d943e741339bc6 0x11ec57185310266) (w 0x205a0a9c189074a 0x54c0f2c5ab1eca 0x25e40a9c18908f6 0x258402c8fbb182e))))))) (q (q (q (q (q (q (w 0x22943a9895f12de 0x2324840801312d6 0x13ac4b283a5123a 0x45c45280f112ce) (w 0xa544b1861308f6 0x25ac3158969000e 0x1e00089730026 0x105c7dd865510a1)) (q (w 0x1e5c30983a52132 0x13c45a2896512ce 0x1c2cd84fd0a16 0x44b9801312d6) (w 0x12642e640019da2 0x3c63fe80ee800f 0x141475380af072d 0x83e0008926822f))) (q (q (w 0x1bd445080b10c0d 0x1cf449442258002 0x3ae46904229990a 0x210c406887b035e) (w 0x31b443388630ece 0xc244509051125a 0x38411280590452 0x2bd463642258002)) (q (w 0x2194383422981c2 0x24b412bcc051006 0xa2e184822884b7 0xae618480010451) (w 0x24b443d83a50fcd 0x3fc0128cc90062 0x24c05288c5034a 0x2d6400088a10572)))) (q (q (q (w 0x2cc485242b9844a 0xaf459888aa857b 0x2d0c15781c105f6 0xaf602c828f16b2) (w 0x32bc15e80ad1141 0x89400082b900b2 0x44944225841e 0x4c49a8d13044a)) (q (w 0x142c45042258002 0x96a112c001044a 0x95a12dc6550a0e 0x2bd473742578caa) (w 0xae618480e10146 0x155414580931c85 0xa2e49a82b9125e 0x184c23f8f651611))) (q (q (w 0x32a412e892d10f6 0x1cf40d58cbb1292 0x195414582fb1252 0x4c000820f126a) (w 0x33aa15cc2250146 0x21ec7ba83a505de 0x1be4139892d0c06 0x96c39e81ab1292)) (q (w 0xa2c07082b91252 0x4c000820f126a 0x24ba12dc2250146 0xa2c12d8929190e) (w 0x96e11280010026 0x7b627e81ed1e31 0xabc0e082fb1661 0x24d4059828f1686))))) (q (q (q (q (w 0x7b44978caf125a 0x83c009825b00b2 0x377438541ed8002 0x200c41388650bc2) (w 0xe9429f8add1002 0x319212dc92d125e 0x2bb43eb900f1632 0x177c17a8ce121be)) (q (w 0xabc65a88670022 0x2e418687071686 0x96c27e8d131252 0x231449686550c26) (w 0x4c1478caf126a 0x1c0c00080e1041e 0x96e0f6822501b6 0xc4c04f82291269))) (q (q (w 0x8940008013118a 0x7b612d805903da 0x440c5c689f51261 0x2f3a0f6c00103da) (w 0x8961478e0b17e6 0x7b600081ed1279 0x45a114c35b19b1 0x96e107811781a6)) (q (w 0x24f2145c5611495 0x15846f442b98002 0x13d41e983d0857b 0x208474842ef8c52) (w 0x1004472878f08d2 0x2a5c05d80d50816 0x24b431484f507a6 0xbc6495818902a6)))) (q (q (q (w 0x54c36782ef1259 0x24d4497894305e2 0x13ac14541539256 0x2e4c496428b8952) (w 0xc5a177c93501c6 0x2cd42b785812016 0x250c23d8a4b0a4a 0x3c4427584a9125a)) (q (w 0x250432a82ef125e 0x293447242ef926a 0x3a545ec80d500b2 0x177c52590b90e36) (w 0x350449488c51286 0x2f4c27584a90516 0xd4c10f826885e3 0x182c2238e1f145a))) (q (q (w 0x1ee43ee83cd0d02 0x35940ed8b9d0e9e 0x1e3c5288b271086 0x206440d802b0052) (w 0x3a446e08821102a 0xe9423d86130b02 0x132c2f7894302e2 0x3fca0edc0e11256)) (q (w 0x24a4398835d0322 0x89402c80a302a6 0x2d34106891d118a 0xe940ed88e501aa) (w 0x24b423d82f1125e 0x24d407082ef01c6 0x2a0c55e8cca82a7 0x2e4c4a090b11252)))))) (q (q (q (q (q (w 0x34c071892d09f2 0x9410480fc83b7 0x16ac6e080590abe 0x4ec0bb85811a06) (w 0x42c4494894303b6 0x184c23d8b931282 0x38c5ac892d074a 0x228427c80d304b6)) (q (w 0x4c070893502a6 0x101c15c820f0002 0x29dc59241538996 0x2e4c50f41db8b02) (w 0x11a420042099366 0x40a98c32841f 0x600081ed1266 0x23cc44480d51e51))) (q (q (w 0x1f3c3c38ec3213a 0x22c47e082d71eea 0x38c4d24153852e 0x2dcc4db8a6f02a6) (w 0xeec4f483090c46 0x25a40008ec51a72 0x3d5c4c041539266 0x54e000893302a6)) (q (w 0x54c02c891f1265 0x322c000415392d2 0x5bc4ca415382a6 0x25e42fa8c1e83db) (w 0x8960008623114a 0x96e4938b230001 0x2ecc4b28b73183d 0x25942998b9e84d3)))) (q (q (q (w 0x2a64370896716e6 0x349215cc97910c2 0x14cc38482fb145e 0x1643818b7312ca) (w 0x257c15c897904d2 0x25ac493822504b6 0x431181530026 0x834347890a8573)) (q (w 0x2d2c46480b72076 0xae44b3850f0af2 0x25e413480591da2 0x1c0c2cd80010c46) (w 0x36c49383dd0026 0x96c4af8153044a 0x292c28d8f42844b 0x188c58b425b8802))) (q (q (w 0x188c695896684d3 0x71411289630002 0x4760008623023a 0x292a0e2c3f50001) (w 0xf542ff422583ea 0x2dcc61142b98d1a 0x40e2873b0c46 0x166c3118b4885df)) (q (w 0x1a7a178c00102a6 0x188c53382f58d66 0xbfe0e281530002 0x35ac26c82f515b5) (w 0xbc417f86d10dee 0xf7449480df05de 0x71439d811d0c46 0x2ca206fc0db0002))))) (q (q (q (q (w 0x188c69542ef875e 0x37c4bd8c230002 0x37e00081c50e76 0x229c37085f512fd) (w 0x71439d862301be 0x188c2fa40df8002 0x1efc47842f58002 0x14cc16280cf0712)) (q (w 0x1b4479e8c1a862f 0x2c1c08e4357823a 0x47406f831705ea 0x268c17a835702a6) (w 0xc5e00982f51396 0x28aa178c4b105e1 0x2c34472833b01aa 0x23121abc0e11bbe))) (q (q (w 0xbec18682af0166 0x2f6c0c4828f06ae 0x71439d811d1142 0x54c29980df0002) (w 0xdce48f811c86af 0xe0e66086d105fd 0x1645468bb3113a 0x4740a981e106e6)) (q (w 0xc5c178835701be 0x188c5b9892e85e3 0xc5e49882f10002 0x4741abc91f00b1) (w 0x23c46058136872f 0x4740f080010c46 0x2dcc1c188ee8753 0x7841cb8a8d0752)))) (q (q (q (w 0x4740a980010c46 0xbc618b82f101be 0x28c883825d0d3d 0x1644e28d6b05ae) (w 0xbfc1b98b730da2 0xbd445e894103c2 0x47431182f113ae 0x37c00081c50e5a)) (q (w 0x247c49842f18dc2 0x37c0a98b4b0af2 0x714396811d21fe 0x2cc46842ff8002) (w 0x2c7c6f843178dc2 0x21945448e0b0712 0x428439b88d086e7 0xbec384837317e6))) (q (q (w 0xc5c299828f055e 0x1eec87f82ff111e 0x4740a980e31e22 0x37c00081c50e5a) (w 0x2b5437b42ff85e2 0x2ecc37086eb115e 0x54a18bd0ff111e 0x250406f82f516d2)) (q (w 0x225c00081c50e5a 0xdce17f805905e2 0x299c4df86b105dd 0x410c27186cf0b26) (w 0x2a3447780d5152e 0x13d41e98373138a 0x4740a98623062e 0x37c00081c50e5a)))))))) (q (q (q (q (q (q (q (w 0xbfc02c82f107ba 0x37c134800081bf 0x347400040df85e2 0x33c826894284d3) (w 0x29f440b8b951202 0x27644d98f93173e 0x3d0417a850d11b2 0x4c4fb8153023a)) (q (w 0x439d80df1322 0x78a009c1c504d2 0x7e479d813704fa 0x271c04d850109d6) (w 0x78400982690c46 0x47400080df1286 0x4dc5d98356826f 0x264400988bf1286))) (q (q (w 0x71439d80df0eca 0x434d8153023a 0x4e4ec86e90003 0x105a06fc73d20dd) (w 0x4a08ec3c11e5e 0x95a09bc94314de 0x40d20a9c0a30612 0x173c0d4815503a6)) (q (w 0x27dc29288e31132 0x54c5e88b111b8a 0x28c48991030612 0x26441658137117e) (w 0x26cc00984f101be 0x250c3158001052e 0x33344fb41558d36 0x2e920e2c9e90412)))) (q (q (q (w 0x27da0f1c62b0b9e 0x287c29981e319be 0x27a423d869b1286 0x1c12104c9b302aa) (w 0x211c3c78b271512 0xadc4b088491082 0x371444c42578312 0x70417d8b5b205e)) (q (w 0x299c3648d8f0e4a 0x28b435686790ca6 0x247429288e304ae 0x28441d2861315c6) (w 0xadc869847b0c56 0x22fc0c480a30002 0x1d4c4c8801314de 0xe7c0e08ad084d3))) (q (q (w 0x26443158c710bce 0x22fc05180010ea6 0x250c2e7801314de 0xd0c05f90ca85df) (w 0x1e3c1bc8d2f01de 0x212417e83050fae 0xadc4b086a90bc6 0xbba05fc18908f6)) (q (w 0x15b433c80bf0ca6 0x26cc508826913ee 0x28c00082b721a6 0x27a40098a6f117e) (w 0x8243a9899102aa 0x1fac6dd40bf9286 0x2b8c2ed82571052 0x2e8c4fb881f0c26))))) (q (q (q (q (w 0x284415b89610bde 0x416580130996 0x62405189b308f6 0x2b8c12b86a482ab) (w 0x62423d83a50c26 0x3d6c6e186968413 0x2ec22289010ade 0x34bc04a84df0b56)) (q (w 0xadc4b0878d1512 0x14d447181891422 0x3bc458e871e812b 0x2543ea86cb088a) (w 0xadc4b085310a4e 0x97434d89430c56 0x2fc133889904c2 0x27dc2e7818908f6))) (q (q (w 0x28c0aa86790412 0x450889b30596 0x1d9c87a837e84af 0x34345718821073e) (w 0x19e410489f704ae 0x41658a1102aa 0x62405189b308f6 0xe7c638881e82ab)) (q (w 0x7ec0128dce8413 0x1a5c3d681df1a8e 0xa8c22281c105fa 0x1f543e086cb17c2) (w 0x284415b8961012a 0x149c29882cb0d36 0x11ec0c480a315c6 0x3bdc3f28f6a812b)))) (q (q (q (w 0xbec18f83331eea 0x299c4fb86c90e4a 0x149447180951746 0x1a841048ae3123a) (w 0x62450f81550ca6 0x250c31580a31766 0x98400082cb04ba 0x2fc133889904ca)) (q (w 0x22fa04ac9b308f6 0x250c009809514de 0x3f2c00a8200812b 0x556278862b007a) (w 0x22fc0a9811913ed 0x13c4489910302aa 0x99c44c809513d2 0x18ac4d9801306d6))) (q (q (w 0x2fc12e869b1286 0x2fe27880de812b 0x28c0f18ba713ed 0x71429984f9117e) (w 0x1d4c50f80bf13d2 0x4c34d80951322 0xe6204ac9431366 0x70417d8201049e)) (q (w 0x1e3c3b38be10546 0x434c051812d100a 0x14cc4fb84f9117e 0xa1c50f8b7117ea) (w 0x4c15b87530e76 0x35da05fc62b0002 0x22644808b4f08ce 0x34f4606802b0186)))))) (q (q (q (q (q (w 0x21640ef901881bf 0x2b2406f85251fb6 0xb2c17d830711c6 0x2d3c6bb40df8146) (w 0xa245318901088a 0x22640618ab111c6 0x34bc063812d1ab2 0x1f043c38803213a)) (q (w 0x207c06f8ca71eea 0x287c3b2861b13ee 0x25840518bb30312 0x18ac0098a11056e) (w 0x286405f89910596 0x44d98943012a 0x226401e9094818f 0x238c04988171e66))) (q (q (w 0x14cc5888af71bfe 0x333450f881f0612 0x31c45f84f91dfe 0x4c05f89910596) (w 0x28644a180011366 0x30f44f440bf812a 0x250c04a8a19017e 0x3b444a140958026)) (q (w 0x31e00984f1017f 0x25402c8bd51321 0x42043a340df9286 0x18ac04a80590de6) (w 0x31c06f836b1286 0xc6c0f78fee81bf 0x37c517832d17e6 0x37e4a1809500b2)))) (q (q (q (w 0x3f3c490800d0eb9 0x250c30e85cf0de6 0x142204ac09500b2 0x2644168830d19f6) (w 0x28643b2846b1eae 0x1bcc5c385ad0b4e 0x205c43289430c56 0x201453e88030fae)) (q (w 0x14d404a89f715ba 0x22fc06f88e302fa 0x26cc06389e9026e 0x38c00082b712c2) (w 0x8dc33b40958026 0x16405b8e00818f 0x37e3b38f8a816f 0x2544e384eb017d))) (q (q (w 0x600086e30026 0x417a009ca7f1e65 0x19547954095860a 0x2bec62640bf8c26) (w 0x466157805881c7 0x293a09bc17703b5 0x14547b041558ac6 0x60c60441c58b56)) (q (w 0x78e248840083b7 0x2afa0f7c30d1941 0x106a104cd6d0172 0x1a11bc5590a92) (w 0x14bc20d40078352 0x93e0d48007198e 0xf9212bc4991bed 0x20fc3f2846d088e))))) (q (q (q (q (w 0x266299809884d3 0x2b84098804f094d 0xbbe3408a72855f 0x224a178cde50fe6) (w 0x258404c42f59daa 0x24c5184099856e 0xc5e3eb8a1285ff 0x106a196cdc70b4d)) (q (w 0x29ca1a1c54f0ac6 0xdce23583578d12 0x25ea1bfc2fd1705 0x1e1c84e4383924a) (w 0x1ef47c043898146 0xe5e04f83130e0e 0x26cc1d4c0010cbd 0xf1685b896c875f))) (q (q (w 0x28621e6cffd075d 0xfd64fe83d18dbe 0x235c21dc6df11c5 0x116670e88b4888f) (w 0x2742230c6df1321 0x11b637184658002 0x43ba253c6e31321 0x99c68344af8002)) (q (w 0x13f6000905689a7 0x27aa283c6051ce1 0x1b8c4b645098dbe 0x14be00090328a1b) (w 0x3e2a29ec0011289 0x152629f831315fa 0x2e0a2a7c001116d 0x4284455f868e)))) (q (q (q (w 0x1e2ac80068ac7 0x15960c780cf18b5 0x42ba2b6c0011c7d 0x1622dcc4ad0b22) (w 0x123c18c43238646 0xef61de84c08633 0x3cba2e0c4130fed 0x146c7af45df94fa)) (q (w 0x152c2e045e18dde 0x178e51385ac8a97 0x17ce05a83b91b45 0x38ea303cbc700b1) (w 0x1894766461d8ada 0x78e41e81e28c47 0x18a64098e21188d 0x368c1dc8f2d0835))) (q (q (w 0x18ae0c781f5009e 0x124e28183b10925 0x162328c4971121 0x2a402c467791b6) (w 0x14a62948b368153 0x5760ae82490105 0x1a3627f80af121d 0x86234bc735193d)) (q (w 0x2d6a34fc17b013e 0x26fc56480571c12 0x128c3998fe912b2 0x1a8608d8a65033a) (w 0x1abe2e4872f1a29 0xba2359c4991449 0x1940ae42e98166 0x13c1578b5b0012))))))) (q (q (q (q (q (q (w 0x1bec4de89c31e96 0x127c2d886b315c2 0x67424c85bf091a 0x576350811b14ca) (w 0x46c532819d0d5d 0x163462c415d82ba 0xba20aec15d0b63 0x46c53280590662)) (q (w 0x42fc36c89ba85d3 0x270c4da82e9052e 0x171c359872f169e 0x29940ae85b10b8a) (w 0x57608d819d0b36 0x492174c639127d 0x16c629f8ea10f3a 0x1620e4c1c900b1))) (q (q (w 0xac402c42ad855a 0x1a8651480588563 0x162190c32100b1 0xacc02c40b18162) (w 0xad615a80588567 0x162059c0b300b1 0x2e402c40ad815a 0x73e0e780588173)) (q (w 0xcd2147c28f00b1 0xa4402c4335852e 0xc6e18d80588523 0x1620e8c1d100b1) (w 0xcc402c41d983b2 0xcbe19780588663 0x305a357cbd900b1 0x2d9c02c46b3852e)))) (q (q (q (w 0x1b565f980588d97 0x16237ccb4300b1 0x304c02c470599c6 0xc7618e80588e17) (w 0x162389cbcf00b1 0x32e402c47179a02 0x1c7e67480588e37 0x162397cced00b1)) (q (w 0x211402c47359ab6 0x1d766cc80588ea7 0x1623b1ca5500b1 0xb7c02c47659b12) (w 0x1dfe556805885bf 0x1623cbcbeb00b1 0x3c0402c47b9920e 0x1ef655980588f77))) (q (q (w 0x16206cc0d900b1 0x3ce402c47bf953a 0x1f8e14b8efc8f97 0x1623f3ceed00b1) (w 0x2fbc02c47f7a01a 0x201e79b80588ffb 0x162406c2971f91 0x3f9402c48159f6e)) (q (w 0xaae15580589053 0x162420c2971f8d 0x1f6c02c48459fb2 0x211e84080588fb7) (w 0x162424ccd500b1 0x2dbc02c4851a056 0x1c4614b871090f7 0x422a447c2971871))))) (q (q (q (q (w 0x3c3402c4891852e 0x228e87b80589143 0x162462cd6900b1 0xc5402c48119022) (w 0x84e14b8212862b 0x16214bcb6300b1 0x422402c48db9fa6 0x241e88480589207)) (q (w 0x162485ccfd00b1 0x254402c435186a2 0x20de41b80589227 0x16248fcaf900b1) (w 0x82402c492195e2 0x270c00089ba80b3 0x249e6858a468413 0x14942db8ad715b9))) (q (q (w 0x24a639087230ca6 0x79a495c6df13b1 0x79e07e82c503e6 0x37520f9cde713a9) (w 0x413c2e6492d89de 0x444277901b198e 0x139c25483bc8223 0x11062208e8c877b)) (q (w 0xde22f4c72f0bd1 0x2632030c07b00c2 0x2904580407b864a 0x1b5c471492f8a76) (w 0x22ec83b81ec9263 0x292a49aca1d11fa 0x287249bc4a909de 0x38c5de493d8dbe)))) (q (q (q (w 0x38e4b5897312ee 0x106a4a0c9551315 0x15442a284a905f2 0x155c41542f9926e) (w 0x1b9c10445518a8e 0x275c4ad8976926f 0x250e4e289e711fe 0x263220bc3c1082d)) (q (w 0x26324a4c0011ff2 0x1ce471249518dae 0x25be54788de92b3 0xe3a4c3c7fd0e25) (w 0x261c49f49959fc2 0x5ac176499992ea 0x26f67cd893e85db 0x26fe06290b5127d))) (q (q (w 0x28724e8ce7d1439 0x2940b58535129a 0x13cc4f289bd11be 0x42b24dec0d31996) (w 0x33c439085eb070a 0xe7c4f981d70cde 0x205c53e84bd025a 0x160473e85a51436)) (q (w 0x75e29a80a502c6 0x2872390c91b1435 0x11f40d188df03ae 0x6c44f281ad112a) (w 0x75c194872083af 0x6b444a847d02c6 0x6c44f281a311be 0x275406989bd137e)))))) (q (q (q (q (q (w 0x157a0ebcd2312ea 0x41e42e6455f8596 0x18c42f245cd998a 0x3ef21d6c3ad0cca) (w 0x7442f6472195ea 0x3d0c20149bd8c72 0x18344f749bf8c62 0x2896000894e93df)) (q (w 0x28a64ea8a2793b2 0x40f2515ca2513a9 0x62c7154a2d8c1a 0x14cc5164a2f84ce) (w 0x28a43758836945b 0x28c605480fe906f 0xaee51486eb0575 0x39820cfc19f0629))) (q (q (w 0x43a41d884030c6a 0xc5628184a90072 0x7346eb84350ce9 0xec48788eb71502) (w 0x19d618a84ab0d9e 0x19d633a8c9d127d 0x2a2a520c4550835 0x106c24384550472)) (q (w 0x12a418a84ab0866 0xffa11cc4930cea 0xec431c8a810702 0xe425586cf0a06) (w 0x2d5c5204381862a 0x3982249c6cf07fe 0x8e424986350952 0xc5401c85030762)))) (q (q (q (w 0x140c1e383810956 0x275c29088ae8073 0x24742423991a2 0x10cc243841b0956) (w 0x18c41d883ff07f2 0x12ac00a8e84862b 0xf6c863824b0ad6 0x1b6446b424b8dde)) (q (w 0xe42908ff48703 0x2a7c864841a8867 0x443c243c9090762 0xe061e983810866) (w 0x8e43318fb11515 0xe41d886db0702 0x154c6dc4239862a 0xe0412583148703))) (q (q (w 0x3dc742424b8472 0x92c3f880f78012 0xf4c38a424b8c62 0x8e412582f9062a) (w 0x16046e689748473 0x28740be892f072e 0x22ec50d89e511be 0x20bc32986b71712)) (q (w 0x5420185ed08d2 0x18c401c83b10012 0x25d2125c2f919a6 0xb3440e898d1f4e) (w 0x18c40f5815905ae 0xeb436890470382 0xbe4243851b0ad6 0x7ae31886f682b3))))) (q (q (q (q (w 0x286c46f815913c9 0x92c26d81eb1176 0xe417c83d3090e 0x1aea0acc239062a) (w 0x2a8a0f5c1590472 0x1cb435e42398e72 0x117c11c86ef0cc6 0x482583db07de)) (q (w 0xec418a815903d6 0x1b3c86141598c62 0x18c41d881590982 0x26fa0f5cb7702b3) (w 0x5640f5854d01ee 0x1d8a07bc6310762 0x18c407b887b0d9e 0x3dc27489de81ef))) (q (q (w 0x3a404986f882b3 0x8e627486ba83d7 0x3de07b850102b2 0x163c20d84950e85) (w 0x13ec0dc85551afe 0x279446f889511fa 0x6240bd818502de 0xe445d80f7131a)) (q (w 0x13ec885415982c6 0xf6a18ac9e50497 0x1b3c8618f0f0c3e 0x58c1d884c10b1e) (w 0x6e424882f909f6 0x22540b288fd13ca 0x22ec18a88df02f2 0x4422043818072)))) (q (q (q (w 0xd471980851d0a 0xdac0b681630762 0x6e424884fb02b2 0xe04849806701ee) (w 0x23f40bc889513ca 0x22ec18a88df02ca 0x117476e416d8072 0x12240338d7904fe)) (q (w 0x9fe0fa8e3082f3 0x22540ac816302f2 0x237c0b888fd030e 0xe445d816d02fa) (w 0xec49f41598472 0xee01d861c82db 0x12d20bcd07f12e9 0x8e64ff85cf0c3e))) (q (q (w 0x132477a83f111b5 0x192a18ac3b10172 0xec44de88a1086a 0xba41fe893f01ee) (w 0xc5618a816d0762 0x192a1c0c2e907fd 0x18e44de88a1087a 0x3dc1d88315127e)) (q (w 0xba4201431582da 0x279427d81b90922 0x8e20dcc16d0762 0x3dc1d88a1d0dbe) (w 0x28742bc8a4481ef 0x438449f42399436 0x8e429d88df016a 0x173c30f85e50ca6))))))))) (q (q (q (q (q (q (q (q (w 0x275450d81590762 0x379c0dc80f70f8a 0x3de07b87c513aa 0x22ec18a87111bcd) (w 0xe0201cc0f70072 0x1f14274855d079e 0x3de07b816d0762 0xe607b803913a9)) (q (w 0x23e207bc01f06c9 0x87c42e415988fa 0x369a0b6c30906f6 0x43120dcc6ed1b5a) (w 0x87e2b0832b034e 0x29ca11cca911f65 0xc560c482e988f6 0xcc21b2c2fd0545))) (q (q (w 0x42721c0c2fb1472 0x1d842f243978146 0x1ccc71743ad8146 0xf6e6a88ece8763) (w 0x32221f7c1ef082d 0xc1c2af43f18c5e 0x10f61a38ede8867 0x1d9c1c044419d3a)) (q (w 0x32623d80c88703 0x1db422781590059 0x27468c874f0fe6 0x34d429883e5003e) (w 0x2b8a00fc47b1aba 0x1ce463f402d8126 0x2840bd80ca82b3 0x301a065c4170a7e)))) (q (q (q (w 0x2b1a227c5350306 0xf342b6445d8aae 0x121e4ef8a28879b 0x1fd2136c26d0c39) (w 0x203445644898b0e 0x3e3c50344939d32 0xe5450344ab8dba 0xf045fe43958dba)) (q (w 0xe542558b79072a 0x12ae0e782b4872b 0x40a225ad0450c39 0x18245aa44c1819e) (w 0x4d2264c12d074a 0x2d431544fb9e92 0x34426089d48a03 0xa3c6b58ff48983))) (q (q (w 0x229c7e680e105b2 0x153665b88bc8a37 0x229c7e682d90e25 0x1cbc36c8a868adb) (w 0x2ec43ff8093173e 0xb640e782fb05a6 0x14fc40a82b085a7 0x73c7e6828f05a6)) (q (w 0x229c070856d05b2 0x7741388f2485a7 0xb4c45e831d0ea6 0x3f3416c80e10db6) (w 0xb4e459856d114e 0x3f3407082d90f7d 0xb4e16988ad114e 0x3544338e411139))))) (q (q (q (q (w 0x5fc57788bd0e0e 0x21d436d8fc5117e 0x804329825d0512 0x205400b80090bda) (w 0xb4c3dd81d10c66 0x3f3428d856d05f6 0x74645382d901c2 0xc740ee82ab0581)) (q (w 0x153414786070012 0x3f3416c80e1102a 0xaae04988ad114e 0x1d4a169cf950581) (w 0x3f3416c80e10556 0x38416c87bf114e 0x16aa070c8a71f9a 0x1b5c45d42ab906a))) (q (q (w 0x7360e6861c8a37 0x18722a6cd390c39 0x13bc7c2456d8c66 0x163e422861c8af3) (w 0x187e7a68f531df5 0x16da0f0c1e10c39 0x3dc1f245b78c12 0x37f44b240f787da)) (q (w 0x2c6c43e88e08c57 0x18ce61a89648c63 0x192e4e383c113b1 0x19d624081810b59) (w 0x200c4338e4d0971 0x28c15187c10ece 0xa35bc30905b2 0x1872001c4f30362)))) (q (q (q (w 0x13cc28e4707807a 0x1c4601187808a3b 0x3ac86e8d471abd 0x159a389c78d1512) (w 0x259a2b3c411082a 0x187238ac39500d6 0x18fc30e46278c4e 0x215c3eb821a8c7f)) (q (w 0x2154544884d147e 0x19862be86608437 0x3ec06986e312d1 0x73c30e472d815a) (w 0x1d867a183fa8e9f 0x1872396c72d13d1 0xdc30e42018402 0x1872396c72d006f))) (q (q (w 0x315c4f247638956 0x1cb6243872d09f2 0x2b439680030c39 0x72430e4003890e) (w 0x18de31b861c8393 0x2774396c6df13d1 0x4623ddc0010edb 0x9d41cc47bf8da2)) (q (w 0x56c17a42758e7e 0x193e0cb864e85eb 0xc8c0d182df0f71 0x166c3a086310152) (w 0x2b425542df8a4a 0x34c41444ab864a 0x121c30e843f1cbe 0x22542c08e928f73)))))) (q (q (q (q (q (w 0x27cc1a882df11be 0x248450e81ad11fa 0x165440384ab1282 0x13dc44b89130086) (w 0x166c06c836b07ba 0x1f161d789ae8b2b 0x19545c98a591375 0x166c06c850908f6)) (q (w 0x1fc62fa86030002 0x1fc44e38b9313ed 0x27ca3f8c59b01b2 0x1f143f889c318d2) (w 0x1ee42ca859b01b2 0x3de22cac4870006 0xbb447d87f1832e 0x24846ff88dd102e))) (q (q (w 0x27c450c84f9074a 0x165450a89251382 0x166c06c87b9090e 0x13e47a842ed8006) (w 0x28744c38b408b2b 0x121c3dc82ed0b2a 0xbb4255835085db 0x14d442388de85db)) (q (w 0x166c06c90b11386 0x18c427c89208957 0x121c17684ab05be 0xc2cd80d90f72) (w 0x287437189988007 0xe3dc80031eae 0x187206cc0d30e2d 0x7dc30e40038006)))) (q (q (q (w 0x77e0ef861c83ef 0x3e3216fc0ad0ec5 0x37483985270a62 0x2ad400142ed945e) (w 0x1d8e36d80028957 0x18723dcc6df0411 0x3d5c30e47ff9ea2 0x2036552861c900f)) (q (w 0x1872414c03913e5 0x2d644e147fd8ffa 0x21163728002906b 0x12aa423c8170ce9) (w 0x428c00144ab8ec6 0xe42284ab0002 0x1f12255c00120e1 0x28a427c86eb1552))) (q (q (w 0x1d8e30e84ab0dd6 0x235a3e2c581125d 0x13e473148458dbe 0x21ee2ca861c90bb) (w 0x1bac5148b9313ee 0x286243ec7630956 0x12ac51484f9186e 0x13e461b48978dd6)) (q (w 0x228637584ab1452 0x332a43ec87d112d 0x22be0d6889789f2 0x21f4712873d13d1) (w 0x1cf637584ab1452 0x13e43f8487d8dc6 0x436f88f691b7 0x111c85384ba91f3))))) (q (q (q (q (w 0xc0d886df1896 0x28a439e84f90002 0x18741d286eb0956 0x217225dc7630c26) (w 0x27744b489ef0c9a 0x40018b930976 0x1d8c37584ab1452 0xbd44c444bb90fa)) (q (w 0x19361ee85330b02 0x22bc3268c9313c5 0x12ec4b988fb01a6 0x12ac51488db10fa) (w 0x228439e87630dd6 0x165446d88f48977 0x1bac2558a290c3a 0x68c42e44bb8976))) (q (q (w 0x1b8c36f88d712da 0x400184bb1cfa 0x1cf437584ab1452 0x464989dc8977) (w 0x12ac51484bb0dbe 0x1a8a25dc73d0dd6 0x28a485885958002 0x287c25d86eb082e)) (q (w 0x12ec20b8a292162 0x12a468f44bb8dd6 0x287c659874c8c9b 0x485884bb138a) (w 0x1cf66f0861c8d47 0x12ec85889c50d46 0x1d362ca8a1e8d47 0x18723b1c6a321fd)))) (q (q (q (w 0x433c3b1485d9552 0x1d8c37282088ec7 0x12ec37586a31452 0x1d8e37389648d47) (w 0x28a225dc4bb11b1 0x45c25d487d8dc2 0x187208bc6eb10fa 0x45c28646418c82)) (q (w 0x1c3208bc0010dbe 0x405243ec3130a76 0x15aa08bc001022e 0x3fc74f81a30bc2) (w 0x1c0c05783c71496 0x19342548c930d46 0x141437581171452 0x187208bc0010976))) (q (q (w 0x1a3c31141fd83fa 0xc2416583748977 0x3f8411482808a0b 0x8a634b83cb07e6) (w 0xa0650e82e91429 0xba629d817d1671 0x27fa1f9c0011399 0xb4a2b5c60d0c2e)) (q (w 0x181c004831d03ba 0x73e0e7828f0ea6 0x23f2169c8111181 0x106a2f0c8f10db6) (w 0x5bc458464d87aa 0x1782351cb1f11e6 0x142c279896f02d2 0x5fc01888788bc3))))))) (q (q (q (q (q (q (w 0xc443b48119182 0x3fc408816902e6 0x17862f080ad02c6 0x204644386db1129) (w 0x5fc4088e9b0c39 0x3fdc28584f312de 0x17862f080cf015a 0x33c054836b052d)) (q (w 0x3cd447842978bc2 0xf4408817311de 0x13cc27f9005052e 0x58c2f080a901f2) (w 0xa3c38d403d8c3a 0x58c01e80f3052f 0x3d406989de807b 0x17840548163007a))) (q (q (w 0x3cc28e8a1c81e7 0x2a401e80ff0a16 0x404201ec1630bc2 0x1d4c49940a99e36) (w 0x3ce01e80ad02ee 0x23cc0c182d311c9 0xf406780a901e6 0x22240bf88d28153)) (q (w 0x2c38b885121fa 0x58c05680f50062 0x244018c0a9007a 0x187201ec9e102de) (w 0x54409740a995be 0xd82079c04f0e0a 0x277c06a89a70d42 0x624444403d807a)))) (q (q (q (w 0x62c458412f90ea 0x2cc3fb4151830a 0x2c6a982c085a7 0xac402783610daa) (w 0x4bc059870b0232 0x58c14786a302a2 0x8dc15741198062 0x380c2468499093e)) (q (w 0x194059804f0112 0xa3c1b182c1048e 0x1b5405980f2846f 0x5bc45d40f3846e) (w 0x23e4480423791fa 0x464079823702de 0xabe018803d02c6 0xabc246c4af117d))) (q (q (w 0xc40b180f3046e 0x1872079c119007a 0x46c01888150ea6 0x221c372888c8233) (w 0x2c4c44a80d50002 0xf40798119030a 0x5ec45d403d85a6 0x72435740f391be)) (q (w 0xf40bd89308233 0x3ca157c0310122 0xc401e82af091a 0x238c000884485a7) (w 0xabc07982d302f6 0x280a018c031007a 0x287c50c89f7177a 0x73e0e7861c807b))))) (q (q (q (q (w 0x23fa157c6df1201 0x1ccc22e41cf839e 0x2aac6a48e1a85a7 0x11760bb830512e2) (w 0x55224fc6d712f1 0x2e4430e41558826 0x7ee0fd861c89ff 0x18721e6c3dd0799)) (q (w 0x42e4263451d8c7a 0xf7c2d544c78126 0x17861d28a5c87bf 0x16e231ec0011405) (w 0x31f420b45b98dfe 0x4be0a8812e8d47 0x105a0a8c0011ebd 0x156412b46ff95a6))) (q (q (w 0x15661658f0484af 0x9ca1e3c503078d 0x37cc20b4273834e 0x32e16880ca8a07) (w 0x20c22fcc0010bf1 0x13dc01f46478c8e 0x5ce0b984d2807f 0x7b2269c2cb10b5)) (q (w 0x62410241ed85ae 0x11061688440840b 0x187209cc2f70271 0x9ec30e427984f2) (w 0x9f613e861c84f7 0x18720e5c1cb0c39 0xa1c30e4285850a 0xbde31c861c850f)))) (q (q (q (w 0x1872316c62d0c39 0x9c430e42898512 0x9be137861c84e3 0x18720f8c1f10c39) (w 0x10c30e40418082 0xce019861c8087 0x18720eec1dd0c39 0x7e430e41d383a6)) (q (w 0x7fe0ff861c83f3 0x24d230ec6091251 0x12441fc463986d6 0xa1c0ff43f989de) (w 0x1c6e05e8b9c8e17 0xffa3a9c1e10bf9 0x3c72408c4f70086 0x39541f648319fc2))) (q (q (w 0x80441380250b6e 0x21461848c3e87db 0xb1a42dc51d16e5 0xc9a43ac35d03c2) (w 0xd74163838f03ba 0x33ec10d487781aa 0x16b4224884d147e 0x343a10dc8551512)) (q (w 0x62442748a18352 0xa24450484f85ba 0x189c0fd48a1809e 0x236e14488af83c2) (w 0x7f416081cb1fc1 0x9ec019808c91cb 0x15b436048f180a2 0x237c8008cbe91e7)))))) (q (q (q (q (q (w 0x10942158d369213 0x10ae17d8531024a 0x26343d8821d06f5 0x329c18e8325047a) (w 0x282448481070f02 0x1d5c3b387d70782 0x1e74091808f024a 0x7446f853505f6)) (q (w 0xe0480080eb01de 0x2632083c78f01b6 0x329c172832506ea 0x1f5c1e087810216) (w 0x23c00287930ece 0x14d417d879d0246 0x3ac077801d11be 0x1e3c06d83812002))) (q (q (w 0xdc44c64005820e 0x12c11e80731a36 0x12e50482fb0f62 0x88c1b882a900f5) (w 0x40c215804b043a 0x1d5c3b98005027a 0x494091808f0e96 0x3bc075801d0a6a)) (q (w 0x1e741c088df2002 0x36c3eb878f0ece 0x44fc400585f6 0x15f4558404b9412) (w 0x138a039c5ad0b56 0x261203dc0d115aa 0x41e00088b5022e 0x42e13e82710429)))) (q (q (q (w 0x10c27b80d30bb1 0x14fc1d28c6e843b 0x286c18486388553 0xe062c5848886e3) (w 0xf062b084e91c61 0x102c06080bd0ed5 0x2c941e089c31ac2 0x1f5c3c787a11512)) (q (w 0x2674504887310e2 0x2a3450d834d05ae 0x237c038830505fa 0x366c226442b949a) (w 0x51c6a68c2b0b56 0x11342378fd6889b 0x35343c2879f0b56 0x5c4075878f1042))) (q (q (w 0x37242f989c2889b 0xedc2f644898822 0xf5c3a943b78cca 0x22548668c8087af) (w 0x9bc7034665935e 0x1dae31085e68e97 0x20c23b9c0371c2d 0x7dc04681dd00aa)) (q (w 0x74c0fc4785850a 0x1e7e0e581f68f27 0x20c62548e3d1cb9 0x3f2484c3051f11) (w 0x25c15249138e0e 0x248631b8b72854b 0x802494c0371f39 0x74c5eb492f8512))))) (q (q (q (q (w 0x239a498c6210b9e 0x1bc2473c62d07a6 0xa4c47246f18c6e 0x7fc13c826d042a) (w 0x2ba2472c62d03c2 0xce6069833903c2 0x3c9c0ff82930215 0x8040f481fc9267)) (q (w 0xb1456181fe83d3 0x77410a4935858e 0x25be0ec86f8927f 0x261e0f0862703fd) (w 0x323a4c4c1e11885 0x234a4ccc1e10c42 0x24d40fe48d3996e 0xb0412481f8926b))) (q (q (w 0x24be019892e937b 0x139208ac4550229 0x115608a848f21b2 0x7da0e4c1c91fc1) (w 0x39ac47149bf8382 0x40624e6c2fb0656 0x41aa4f0c62703be 0x151c20d49ef8c7e)) (q (w 0x6475845478aae 0x198c72486c90bca 0x162c43545578ada 0x1afc82486c48bcb) (w 0x77c34782710bfe 0x28d42db468f8c4e 0x45426e46c58fca 0x4143ad842e822b)))) (q (q (q (w 0x17b2082c123024a 0x852217c56d03b2 0x724357475b84f2 0x72614387fd0722) (w 0x73402a827b0475 0x19bc0e685e690d7 0x8b41198200945f 0x8ce3ab901e845b)) (q (w 0x3e8c4d54a3996fa 0x46619781189357 0x103a070c2dd01c1 0x12cc00f432fa136) (w 0x27425980f6803f 0x13c019808481ef 0x14cc10d8b36810b 0x229210dc6ed0612))) (q (q (w 0x2df2207c1890062 0x19c20d44b384ca 0x34c01b8f669483 0x1e3c16d84de948f) (w 0x293e42a8a8910ae 0x2c3a529c9ab09bd 0x1d5c7df4a558346 0x29762378e1a94b3)) (q (w 0xcfc22e832f06f5 0x29743f7901f0692 0x241442b87d71af6 0x2a246a6884d14fa) (w 0x24443d6445d90aa 0x359406087510d3a 0x28c10c89ed120a 0x24460498cb08d3b)))))))) (q (q (q (q (q (q (q (w 0x21aa531c49118c1 0xe9c32b486b8cde 0x28c60d28a308caf 0x7da533c0250401) (w 0x22f2537c2bf0492 0x21e245ec8ff02e2 0x243243cc18702e2 0x5c42058a5d1a9a)) (q (w 0x215454488570f1e 0x2436142902691ff 0x297614280410401 0x1292061c0c31e45) (w 0x23422d823b086a 0x44044c7443580aa 0x24d253bc97b1306 0x18840f080d3006e))) (q (q (w 0x22e45c988b2926b 0xa441564a7b9156 0x15413d808c94ff 0x77c0ff4a81831e) (w 0x71a542c62704e2 0x3eac3d282a118da 0xc240b7816d0ff2 0x215c3b387d70c2e)) (q (w 0xb6c0df884d147e 0x1a9412e8d2c8543 0x136c7024a878d4e 0x2a2e859872489b7) (w 0x240a547c71f2069 0x187a481c3230166 0x3d4c3f745378a6e 0x269a30fcd4d1b16)))) (q (q (q (w 0x187c3d84a9181a6 0xbec03e433f867e 0xb64167895e80fb 0x187e0158d9c859f) (w 0x8646c980bd1471 0x1bb442b87670fae 0x2a5e6c980c11473 0xec17b81d30401)) (q (w 0x2a240e28caa953b 0x21a0e2c6ed10aa 0x106a0a5c8f10296 0x2d47a24a9f888a) (w 0x18a63148b029547 0x1c1c552c0af01fd 0x2aa627681631d8e 0x12a416384d71495))) (q (q (w 0x9ac3a8908c89af 0x5b47d587550f6a 0x1f5c3c78a3f06f6 0x1fe442b884d0692) (w 0x5bc18482d90dda 0x1d562b78e7882db 0x13a41e9803b07fd 0x15b473243ab8756)) (q (w 0x16045a788ea87ff 0x271a3dac991131e 0x4ca22ec58108ba 0x24044778aad9af6) (w 0x27145568a1e955f 0x39ec22e8aaf169e 0x215454488570fae 0x133c2e0445d85b2))))) (q (q (q (q (w 0xb64167898f126a 0x11743da42cf882a 0x210c7d185891cf6 0x1d2416786ed10a6) (w 0x273a167c59b0dd6 0xb3c7fc82d90436 0x8c47f0421b9cbe 0xa143c2890d011a)) (q (w 0xdc3f481f68463 0x34c0f08d9704f2 0xd0c19586dd12f2 0x1b5c20a8a1f0df6) (w 0x5140478108859f 0xb3c10d4109828e 0x24d44fb41459cbe 0x16b421f8a43028f))) (q (q (w 0x11ec36b89c70a66 0x51672f81450b12 0x271a10dc2d90265 0x24d440f42cf9fc6) (w 0xb3c23a8ae3087e 0xd747b7445d938e 0x1b5c22e44cf83c2 0x5142c48e5f08f6)) (q (w 0x18020a2c8a90122 0x2ba436884e508c6 0xf5406981e11e4e 0x106c0488e5f087e) (w 0x106a0a2c5b3028a 0x161450f8445169e 0x35ec6c085271202 0x11ec5c38e7b14a6)))) (q (q (q (w 0x132c50c899f138e 0x215454488570f1e 0x1bb442988431356 0x2e7411082a488bb) (w 0x8866f28f7d0f4a 0x51416d86d708b9 0x351c51e849e854b 0x15bc10d8de512f6)) (q (w 0x166c37580db0a22 0x2ec4d689b31326 0x2e6c3b885aa8437 0x7447f88ed0436) (w 0x102c6bd8d611b3e 0x264c4d989ad0146 0x215c3c787d71342 0x210c4d588551512))) (q (q (w 0x86e16d86ed10a6 0x1b5c50c82cf170d 0x2a2410d82a508bb 0x51416d86ed10aa) (w 0x1fac5118ebc828b 0x13941df8b470fca 0x24d457489f7103e 0x10fc72f80d303c2)) (q (w 0x2642152c56f0437 0x86c16c8597099e 0xa9473d843f1cbe 0x10442cd89c7117e) (w 0x162436b81450826 0x18842e78a2e854b 0x19b403288131b96 0x97440f818f086e)))))) (q (q (q (q (q (w 0x138c2298e151132 0x161450f80250056 0x36046cf80bb1202 0x271c051840b149e) (w 0x51420e84110996 0x166c37580db0a22 0x26ac3f588570f1e 0x391423d88531086)) (q (w 0x2e1c28a85250ade 0x39ec37688551512 0x162436b82a505b6 0x2a2422e41458b66) (w 0x51416d86ed10aa 0x24ca0a2c5b3054a 0xa9631381e1006e 0x22fc209c43f1cbe))) (q (q (w 0x34c07a4453828a 0x22e520808a88bb 0x287a229c6d708a5 0x11ac20d8d81169e) (w 0x16141ef4463888a 0x118c25b85270972 0xa24480818f1db6 0x132c5088899149e)) (q (w 0x28c4268a7d120a 0x9442a8a891b16 0x28c6cf86d70056 0x22a1efc2db0dda) (w 0x273a045c18f1db6 0x5160a2845307be 0x16ca1efc2890115 0xb3c25b4145828a)))) (q (q (q (w 0x1bb44268a7d0dae 0x51422982db1d32 0x86c50c4145939e 0x22fc209856f117e) (w 0x1c1c053845c8437 0x22c247841a88a7 0x1062231c2891db6 0x58c0c5889908a6)) (q (w 0x423c44c4453917e 0x287c195852502ea 0x33920bac9910a66 0x21dc13c826d014e) (w 0x287c0ba8901087e 0x26440b185250a66 0x397c5cf814682eb 0x205c53e86dd12f2))) (q (q (w 0x286423d81750b46 0x22fc10d84530826 0x5d63718406828f 0x51e0a286d7028d) (w 0x3bca10dc0370c9d 0x35444e44138fbe 0x51e0a385b288a7 0x25e4267c28510ed)) (q (w 0x165e48089911132 0x5c40c481870dae 0x1b740a28163028e 0x77468d4147939e) (w 0xe3e7b7838f0b47 0x264444c8d63050a 0x60c0c08a1f117e 0x25e463a817d02d6))))) (q (q (q (q (w 0xa8a0c0c16311c6 0x1b5c0c0464f860a 0x51636e8145028e 0x273a0a3c35d071d) (w 0x24d430a4145828a 0x6063078979117e 0x6020fcc00b03f1 0x372a0c0c1450dae)) (q (w 0x186c50f438f945e 0x183c879861b8c2a 0x6040a28bb30dae 0xa1c0fc870a8303) (w 0x2644879877183c2 0x10fc36b86030c1e 0x273c36e81450302 0x106c2c98bb6828b))) (q (q (w 0x606336866f169e 0x19c185859320a5 0xc2e0c780d5091e 0x123e64a90e71555) (w 0x13e406980370bb1 0x25e42ecca1d117e 0x1c6c226460f85ae 0xcbc3d6857f1bf2)) (q (w 0x11ec298852704c2 0x2a2426f444d8312 0x1f443ea878909bf 0xde4484844c8aff) (w 0x86419f444d8afe 0xd240c480a30afe 0x1e3c4108787158a 0x624051840b1232)))) (q (q (q (w 0x6241bf844c867f 0x19c45af43498146 0xd8c1b08b5b1faa 0x2d6c545436380ae) (w 0xb1c366829303ba 0x111420d83630586 0x193a1b1c25d065e 0x284c33f87cf158a)) (q (w 0x2d3c44c83631c56 0xd2448082ed01aa 0x149c29284cb06fe 0x28c50c899f0a62) (w 0x19f42c242ed8312 0x1c943298a370af6 0x33745ad89f7103e 0xb0c16386cd03ba))) (q (q (w 0x1494265890101aa 0x11ec4cf85310a4e 0x85c149893e8693 0x2ec5be82c3058e) (w 0xbb419d8349067e 0x450185d90312 0x25e450e899f1432 0x287c30784cb080e)) (q (w 0x1a0418a42ed8a66 0x193c55543158afa 0x38ac3e78683158a 0xcfe3f7832f061e) (w 0x3be40c4837f062a 0xd8e34084cc8693 0x194c7c88aab1bc6 0x2d6c10a8725042e))))))) (q (q (w 0xb1c366829303ba 0xd2c1a0833b0586 0x208409985aa889b 0x102c3c6878f0faa) (w 0x3be41a4844d0176 0x624051847b0002 0x38ac10b8744899b 0xc541a4832f169a)) (q (w 0x354226818906fe 0x624266899d11fa 0x132c15b84070146 0x15f4177434988f6) (w 0x3dc1bf833e85df 0x1fbc18787d1164e 0x14c429382ef1562 0xf788f6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,12953264180),(2,589411101372937675994863181484364958793753),(3,9445746394416463192209),(9,30528956027997586176090129),(15,2158008169706241777832785821113476928554336539955924500501),(16,86441664369572614550798343),(22,45036065863373136742350880),(24,100609676443681),(25,1187977),(27,1253513),(28,1117018615965098104),(29,1646729),(30,107603696185705515870830660),(31,7933005261542140330129),(32,13490069641),(33,13490135177),(35,386578382959305066761281567924922548912145),(36,8560329707621518287023),(37,8053940326),(38,1207024627612819469),(41,8707854111820878553233),(44,120960776314932),(46,8707854109071898124445),(48,29233065950162388139804532558261400851117229875208),(53,139103321989303),(54,71939646596775861007605961),(55,62871743399181896949792904),(56,4685909879624235917343),(57,8276094666464844360088008698380320),(61,549710364511139938023779254344),(62,71333117390389973095686205),(63,1927573629621936148),(64,153824413075913878830497384359270262423572),(66,936836693960564878),(68,936845490254913678),(69,596752993067360545410701729928),(72,10201538584),(74,172882219992887137873398128228162129575989),(76,20771479608897131068781455433684934681),(77,11073994836),(84,104465886994582),(86,10268876852),(88,117108257234996),(89,10537312308),(91,959372834509135924),(92,14295408692),(95,126035128889805807785943093),(97,693275741587137333050879500313),(98,869295345074798742),(99,1135037413527748797),(100,2515298597341651348065471051612188),(101,3210116310531607601177),(107,279804977834523933116106801160),(108,968374536943902772),(110,34155733486830477845659665),(111,15975443348575775596569),(112,864774699459551289),(113,623994323761543545674401349686),(114,69121965391603185937408012434232778777),(115,693272114071808711919443034120),(120,25692182676224067458203656),(121,9150287705672744706081),(123,95043005503199349960674276445985052399675662708154400),(130,25942869597531857995722190438660558198987072634896),(131,136896043286552),(132,47525620721578902731620967879989755918),(133,16174760113),(136,633900261816934025358023565432),(138,5192893616968577866350577162248368),(139,16711688345),(140,139100503253044),(142,1531277205459083284),(143,7674638254518985408648),(144,51181038190616429812474762027075846164),(147,9445872500154771898583),(148,16644243480),(150,12544240884268099248148),(151,1008889889078911009),(153,3568292113984791155454160513537519604778573856),(155,38386973801438484025966623),(156,75868212617508505628344460),(162,7933054824775393484853),(163,626462646762474173368555004057),(164,513182699754896265354874107342859243036680),(165,515036255462070845107862601864),(168,9187478466036428816584),(169,309519165702374330993159348249),(170,76472121976358328551506060),(171,1157562001754292279),(172,136905372737751),(173,900799097895395409),(174,76472860080309007312625748),(179,152464114477142015958780081212701322723377),(182,170161290305797828916345393786474832584729),(185,96718751551107552250159121),(186,8523702358),(188,633900260636220793707582914614),(192,626469297182791746172403032209),(205,1153027620096696465),(207,1085491218207727668),(220,299612925157369157343735128081),(221,37782916796576829731733536),(223,1693419987928686648),(226,11327987028696014224803462441531673358065889181724),(227,160535408902181),(228,1153054008711503924),(229,1417381),(230,15369347237),(231,824245601549320222),(232,8892195418227463364632),(233,1876133),(234,2793753),(235,5030515472806618623608389731000351),(236,15369281588),(237,29319587432472646057697300),(238,12282355879),(239,15503581351),(240,15503646887),(241,70126220946839223790018758),(242,250093207855143206098196234260),(243,4726370955357657052963518199046294),(244,1044961569602306184),(245,693301736406826584179472515080),(246,38385793119739175319576596),(247,562996687027806233),(248,15637815463),(249,136354878636152),(250,121510330744989),(251,96768164659336),(252,127555161342089),(253,1044931881714614408),(254,127554490237064),(255,127555161342088),(256,127555161325704),(258,240180014953567493364711079956),(260,116556286443604),(261,1806001728584532012),(263,1044953874296258641),(265,1139537709519003701),(266,12483674284),(268,792374714829082662683344633876),(269,968380033428299924),(270,968384433085456537),(271,1139527816666390673),(272,2084424420141660699288849713443125230917396864533950308361),(274,972894631594934429),(276,5192923329041231410319974901145778),(278,130307698565256),(279,9335137996365679403184),(280,515041393950314618633782960264),(281,435580207154340540889419216155667503136774),(283,9150296712871999447073),(284,21103786600415720133422095515993243679),(292,12819341489),(293,123709353959581),(295,77379554481080116186423441),(296,2576145827361938038853907807453232),(297,8855513641600037798089),(298,139104932995301),(299,8302034751047588880529),(301,596757224861311692499565748422),(305,37782658542155949306093600),(308,125732454690528032190963780),(310,12953460911),(311,11879702673),(312,16174686383),(313,1153027619761135761),(314,8892344059559652221088),(316,12953460909),(317,11879686289),(318,16174686381),(319,972894631326458013),(320,5030631829196304556706807041998880),(321,3122248622473400868261741403772090590672715801),(322,12953460881),(323,16174817457),(324,16174686353),(325,1139547609352544413),(326,8855301951524279926928),(327,12282388532),(328,12550823988),(330,9335174016914750357558),(331,972878135564640308),(334,25692072022796618007052313),(336,2535600816102031307675343092178969),(338,1085494518219202713),(340,309517654655852341340592898077),(341,2341916595716082732560086597214793787911407724474088652832),(342,103366039732276),(343,10604044318),(344,97867541938228),(345,846774597487591476),(346,103365100077108),(348,8892375605649576943782),(349,14362337366),(350,9335174015816043831444),(359,954848891366023261),(361,1139543211977056444),(362,99136086640974748669124625),(367,12617719860),(368,9335178527112722612397),(369,1878056576125411401),(372,4612122911575734722585),(373,257522661590296898781246423072),(374,179608962353761222714095898053454561674531539423510581),(375,38387564173818284277743648),(376,539028372989374369486206884551102074175520),(377,240188175608732309326825422865),(378,1080973871396167761),(379,15638241481),(380,123709488275657),(383,671105071203450965),(384,14905446626656480772125),(389,72845713664078841734471825),(391,8194885799887981708993058002346016),(394,314470925711914877905315282969),(395,130869798934401972212989977),(396,76473450484232147770515601),(397,103916399468596),(398,139100905914420),(400,106115557072948),(401,106115556941876),(402,139101174472756),(403,106115557081245),(406,38387453493361539474243616),(407,2292174755704676234238833057022001),(408,139100905775156),(410,7084401006900166230069),(411,1013430327178879126),(412,1040449724912951449),(414,9298280541413258756288),(417,139103053660317),(420,6985308789940457790936000450773513295364643342483015375647105487357591577),(424,138548733771828),(426,311992928758686608703401328670),(427,314466089897960461844319952928),(428,106115691282591),(431,7969961819875954598024),(432,105015642783903),(433,2576145826757475129046593690001440),(434,11363487115820214427668),(436,105015575683230),(440,623996739030503505968629194772),(441,314466089897955954946157699104),(447,19647332230746031970844692),(448,9150598493086072537208),(449,1121506265894813760),(452,1029991805052620599113290031121),(453,7969961801734012739732),(455,626468995062080380995743629469),(458,139103321989175),(459,693272114366997164340728242193),(461,32040223973969267557728325),(462,12101573076292473528387),(464,1044958823038181577),(465,881519697280694527320983674912),(468,136902620471368),(469,8560329699926950387913),(470,841870561897736548819130556441),(471,16711745608),(472,76473450434700800018800841),(475,8892375604549931081892),(477,138555176222816),(478,1031448024491679957),(480,1139528917520556189),(482,15436529718),(483,117112082866329),(485,1139543211641413806),(486,16711950537),(488,16107044967),(491,70126220951341723301773495),(493,84931208287541496396652561),(495,72845824349033689345302664),(500,6653180060362701513108527769640968),(502,38824794912303859213349429914801790344666483859524),(503,391859901187727385),(504,136905372770529),(505,136903559790678),(506,16108011632),(508,70125999554384591188443332),(511,9445818459157528420528),(512,1044953874766045382),(515,7181353014),(517,84627943571747291191779350),(518,136903963369685),(519,5608247083309310836769),(521,8215188009580532564283919541280836),(523,8322211925),(524,12214845561),(525,14631420108),(532,12987070831176628543513),(533,34987461028689341383334585295130745134557402751001),(535,1085497267937902644),(536,1044961022799651021),(537,38385793097221177249865748),(538,326708294684930341953505692676495208751240),(539,4868332964281059952614886513688712),(540,1139535514053419196),(541,10469826588),(542,792320012116377257676275900445),(543,1491065),(544,2576106205723566224386490624090137),(545,76473450412173454421926028),(547,15436316700),(550,104089212071524793688886104527189955356824568514690280569866543136),(551,279803768465896889575868178452),(552,119688268305299409180672066),(553,7932924193999933390872),(554,5192893616968319584907547135623313),(555,76171514123198172359172303),(556,15436283928),(557,7637744768020833730696),(558,7932924198398115086472),(560,12885745728),(561,72845824132860907231518856),(562,16711139383),(563,8892371093253319286929),(566,2039863),(570,702630816807034901),(577,2271892346101135253292025345753104),(578,8302007728899263750297),(579,1753174),(580,76473708644072485601345620),(582,16711352344),(583,4259615213976105121872004117032728697103548447),(584,123709689569481),(585,954848893110493205),(586,9335083938325132976273),(591,12214804534),(595,12885426231),(597,2039895),(599,136899399245848),(601,2292174748450641642648998273818647),(602,17181909221),(605,8892371093252916764838),(608,1116980129031184504),(611,9335011883480209981461),(612,31133566511757490439618580),(615,64986884071745473437999249),(616,240188175866946180767973277704),(617,210469454010727376716709494813),(619,67405731979299039317778598),(621,67405584405342052332789905),(623,71285530611127744068086923465058410521),(624,1022435877098930326),(637,594282856124500891624589729946),(638,136902083600448),(639,16712081624),(640,7933059331676106367121),(641,3579091736499086163988),(642,96718677547956825695363104),(643,309519165776233375327597371445),(644,126459139055716),(646,126456052047974),(653,136349643431960),(654,16712081641),(655,999917329071923353),(656,4612231007312170688537),(657,9224385467181551575197),(660,4612122919274396745760),(662,1711436583985127484),(663,16711598207),(667,479138343962291096286975437379767795712031),(670,136905304825968),(675,139103322218702),(676,4612068855185596981273),(677,9445872508401713111253),(678,16980582641),(679,136903425777748),(680,9335065932723656401095),(683,1153060609002873052),(684,11363577191111229612061),(686,9335169515514951745656),(687,38385793119740276307656724),(689,136904499519588),(690,824246153520554129),(691,1008927826794635420),(692,1135030266232471708),(693,1117019159009239113),(694,16175145189),(700,68010268698601747129802897),(703,6510915955380102107651694827659289),(706,2555846082063747991168796903096350),(708,16107118704),(711,125906699345972),(714,138555176247420),(715,532362579718343231259455766544),(716,2031671),(720,16644489270),(721,1139516821281890471),(727,2031798),(728,37782068079683264107937804),(729,13422764104),(731,13134568225872584286281),(732,990912328974688415),(733,1139534415212847257),(736,9445872508401713119451),(737,16644489343),(741,633901773380059439514267467926),(742,42540427928838137373727211241558245496),(744,15436906723),(746,2435078314017396170758),(747,695754040107773738156682321940),(751,1878069770600488980),(752,15385039467770274029593),(753,240188175866946180767973294100),(754,77380144799410672119767247),(756,8560320682279046381620),(761,990910129817362589),(762,136904768675993),(764,594283158466672309414565298359),(771,12617924660),(773,14093884491595690663998),(778,1026930674659958889),(781,72846303928332664618033257),(782,42540427933773874762235299084995108889),(783,2271810634803806764752606127603721),(784,15638257893),(785,8892402627247341117606),(787,16175145191),(788,2564887904300109642599874577517408548455424145),(789,9298113876332685008950),(790,15638257865),(792,1135023664799686749),(793,7822239228153448603702),(795,16712016101),(796,614066017663774060303509528596),(797,1121528813467656393),(798,16711139430),(799,16175145161),(800,16712016073),(802,25691887528330433447272470),(803,277331515718263861816842534956),(804,33854018585804027250196524),(805,139102583947390),(806,1040451375120089287),(808,9335137992517187469517),(811,13134590744420476952653),(812,37783101241484723672686624),(814,126458200227924),(815,126457260007496),(816,12987079838376689000465),(818,6653244428708837631189820144926745),(825,1080994217999302828),(826,12987016787981905403921),(827,440751388853116100960460701748),(837,13503521126143398363185),(838,123709353992345),(839,633898146417930431326113570884),(842,123160269267102),(843,1139543211641413805),(844,131407076245678),(846,2084433416142897909742993993735724590442824603023100272649),(847,792374714829082662683344609305),(848,11611119668),(849,1531271707766267929),(855,103366375276596),(857,864791187838902297),(859,4706086054155751077722178166628377),(861,16644751480),(866,12138444045892268499017),(869,139100503121972),(874,103915527053364),(887,1135030266232430748),(888,140754200338648),(892,100616321007668),(895,4685909891720541372436),(896,1013428127551529110),(898,12617588788),(899,10268844169),(901,1085495066498482312),(904,25994524856640258246369298),(905,4783682726141453019239735569762428659135881236),(906,1139534415145738326),(907,100617059221556),(911,124807187562548),(912,309517654212968340239942066196),(916,6510967953698156456450646360850464),(918,15033229408),(919,124805576818740),(922,74961333785319406343454750),(923,38388006895682650913603616),(926,16711852233),(930,21103786620225480697445307646606786604),(933,7674633752569565028492),(934,16913473660),(935,1351732),(936,1787965338030383127),(937,1044962122311188663),(938,8227810860157752311837),(939,222655533957126),(940,3318039),(941,106115355779246),(942,1139516820879081524),(943,1878034033720860692),(944,72845824385085578860331144),(945,116560447201364),(946,1139542110049198132),(947,3547445),(948,67132504472680230207845412227055452185),(949,1062976521022226596),(950,15436873824),(951,3318025),(952,1085495069048840375),(953,123709353894041),(955,3318029),(956,3481873),(957,3547409),(958,1769972931565568044),(959,9445872513898734166068),(960,25994340335143131013070854),(961,1153060608666992819),(964,3449113),(966,3514649),(967,3547417),(968,115153910974974218081640473),(969,127558718193830),(970,3350811),(971,125906028044340),(972,227799103182078234648912281620),(973,3514653),(974,3547421),(975,96768634437768),(976,3547423),(977,187475122028636),(978,3252517),(980,14352044320389790793794),(981,990910679573217349),(982,1783483730447679532),(983,2515281263158786803703400460992540),(984,1819512527466643500),(985,1842030525603495980),(988,116556756353108),(989,16711942240),(990,990910129816936500),(991,124807187431476),(993,1044961022799282313),(994,314474552489378214395135647773),(995,9445872497404247769248),(996,279805884528888644087987830792),(997,125906363555892),(1003,3547457),(1004,3252551),(1005,8892344059559316553780),(1007,3318087),(1008,3318109),(1009,864795044049289269),(1011,100616455241780),(1015,14942340130748496445506),(1016,972895729965326489),(1017,14610298737421724516418),(1018,1117012568181407864),(1019,100615381483572),(1020,36573843258877928788131872),(1021,1040453574143418569),(1022,106115557154868),(1023,16711983320),(1025,3514709),(1027,16712081601),(1028,1071983720276877513),(1030,12953534641),(1032,8560257634635324358809),(1033,126457260597391),(1034,684629060466475032),(1038,136904567349449),(1039,1026930674659663941),(1041,1878058225996693540),(1042,15532644956004581810249),(1043,3481957),(1044,1117009819066105956),(1045,981902929958609095),(1047,999917329072070806),(1048,8486475169637701582998),(1049,1062977070778040533),(1050,116556286296088),(1051,125908443381812),(1053,1387144422915022873),(1054,1040455223679312073),(1056,8855121764102300934165),(1057,3481969),(1058,126454307217436),(1059,15348200029416728010769),(1060,9445872497404247441460),(1061,1080989263351193705),(1063,36573843402994766131363865),(1064,314474552304843221314440699936),(1068,1153060608063275196),(1069,136905372655829),(1070,16711876809),(1071,148569731631237256790002532360),(1076,72846562326919316090921136),(1077,9335083928977405091985),(1082,1040437629076889750),(1083,64986884071754269598146717),(1084,711647912471568409),(1085,136904567349401),(1086,14020088505352818434077),(1095,42540427859498684541034905750920675381),(1096,7084410015748688412725),(1099,1121514515453911190),(1103,1139534415213011092),(1104,1085491215791693960),(1105,9445872508950931791924),(1108,548888),(1111,8892371075659052908680),(1115,126458065313876),(1118,9297870665461944557601),(1121,4464580473188065386516),(1122,9445872508950931685428),(1123,8707709976289488240677),(1129,67705601845572966847881236),(1132,136903425990740),(1133,8892371075658247446664),(1138,1040442027794686088),(1139,8523368657785120694408),(1144,114360820433041),(1145,8892402629997059768496),(1148,136899801899038),(1153,125907034677300),(1155,125908377026612),(1157,127008962437172),(1158,869299194304897169),(1159,1013428677710028948),(1160,11363865454473401270325),(1161,972865490711134353),(1162,38387453493345594139607071),(1163,53174799359225511359639995601284964372),(1165,37782510914157413711216669),(1166,3579051200253008257049),(1167,138546787024920),(1168,136904567349461),(1169,436900846605934617),(1170,136902150586440),(1171,77378373754333264321159318),(1172,118761551241366),(1173,14362140758),(1174,70126220946838673564442760),(1175,132506721747089),(1176,15504023765),(1178,1040457422433869977),(1179,116556286296119),(1180,14227923028),(1181,8191327264456335212694),(1182,16643981415),(1184,131948912115776),(1185,76166901860644766840438814),(1186,131956831412336),(1187,16107618416),(1188,15503720512),(1189,37782326334112942036033556),(1190,38386973855492673059938324),(1191,126458199531606),(1192,136352327786560),(1193,96718751334929821528743961),(1194,131954348261448),(1195,968384433085481113),(1196,1121528813467656345),(1197,1013428127954034847),(1198,9335020892328396513439),(1200,1491011),(1207,125906363514932),(1208,15089914069593136472110),(1219,1085494516071661704),(1220,1071984270166646934),(1226,7121289989798959087776),(1228,127008962560183),(1235,104465886789684),(1246,8560140531148065652900),(1247,96768164429861),(1254,762647535879179336689557897269),(1255,14228070484),(1256,74958013042610721375117341),(1263,1753209),(1264,132506655146159),(1270,93090424349585392206782489),(1271,9445818463005617758384),(1274,139104932864215),(1277,13023964321524212211785),(1283,16643981367),(1285,17614238568164229386743457245607403566),(1286,127555161342009),(1287,16644489336),(1289,96717644530288698027540505),(1296,96716463916146683877253149),(1298,136903559995478),(1299,16711860310),(1300,14362280022),(1301,117656267980886),(1302,37783101291044113534853193),(1303,1139538264443338925),(1304,8302007697010741805108),(1305,1117003217701371920),(1306,3416421),(1307,34156213174255431426113604),(1308,11053866268715675176345958703352199036535757242374),(1309,15436775508),(1311,3416445),(1313,1589839395522650204),(1314,4612172460519766851616),(1315,968374535937302681),(1316,1071984270166614182),(1317,120960776315090),(1318,4685909879623765975069),(1320,3383679),(1322,972883632921452680),(1323,37783101313563760603562032),(1324,262463238002875737959653588998),(1325,11363464596172608610329),(1326,1044945627421900945),(1327,981885336094474395),(1328,1157564209166024768),(1329,68010194902618253036880031),(1330,1139534415614607388),(1331,127555161325577),(1332,7674638256168521310344),(1333,1445686270268571668),(1334,1157562001888608320),(1335,7047507517102942773384),(1336,314474552304843223513530892319),(1337,38387453493361538668937248),(1338,314474552304843221312897015837),(1339,1032518163503258994000532250688),(1340,1157494381789249600),(1341,594280135008082811167705833496),(1342,3416405),(1343,103366643712052),(1344,7674624744820420255880),(1345,34155881083312061513474077),(1346,132506654728328),(1347,7464322918785112699623181562773608),(1348,3514721),(1350,4686035998006323879967),(1351,8560320677880999878708),(1352,968378385771470900),(1353,11363577186163292930073),(1354,1878031834496139284),(1355,1349348909755331442425043787030297733952118804),(1356,3449173),(1357,1013428127752511641),(1358,15369576624),(1359,14631403599),(1360,314470018906806646048475709472),(1361,1031445275377049757),(1362,972894628239057032),(1363,126458199482470),(1364,64987621828916231709401121),(1365,262470492037476332793191841836),(1368,123314344747336099095494722),(1371,9445872497403912134830),(1372,9335025395928627650708),(1373,824256600089026713),(1376,8560262140434176327816),(1378,3416373),(1380,9445872508949925167261),(1381,314474552046588804280963293213),(1382,2793781),(1383,3136252768095167610900),(1386,977365239832690760),(1387,2924885),(1390,102762421323924269040902169),(1393,29319845709414273399390228),(1394,1153060607593250925),(1395,1013428126947205273),(1396,116010759012502),(1397,9335052421375286984858),(1401,13422362679),(1407,37782326334113491791937556),(1408,1711436584387518493),(1409,8191322758108935544991),(1410,1445688469493293076),(1414,37782326356634788933599264),(1415,972865490979594376),(1418,105565331120192),(1424,67103426737417438858125462),(1427,3449161),(1429,2453374650066725551208452731874227051252883464),(1430,1076487318427615404),(1434,4612172460519766851664),(1435,4612122919274463854624),(1436,4612122918174146920480),(1438,14362787894),(1439,309519165776233364882236907537),(1440,136351656697976),(1443,99136086640987943144570948),(1445,563003286044024861),(1447,1139531116677685405),(1448,100065759715352),(1453,139100905914525),(1454,26125523834744543262775689672621798926481331822614),(1458,623994323171112632275012427829),(1461,9150666049822886010953),(1462,154487558414356),(1464,136905372770497),(1465,136904768676053),(1466,1085491218207924381),(1469,8412616123095850721344),(1471,125356540420196),(1472,3062901365860783516316122185146376),(1473,19647332235249631598215188),(1474,1531274456545533977),(1475,12987016787981905764384),(1477,37782916652445147639250976),(1479,131953610186864),(1481,4612194980717128228937),(1483,15975132587005468377096),(1484,1153027619291390109),(1486,14647043593583743614985),(1487,1531279404817883209),(1492,574473397570256378651057291349),(1494,37782326446708430479990809),(1495,9445872497405053116589),(1497,4612122914324849532953),(1498,126039077015523863183728732),(1499,67103315912816914783772817),(1500,208919893876828),(1502,13134644792563942072388),(1503,7932964725840985636894),(1506,4612100385330992422932),(1508,5132068672287477158941551637012628),(1509,8412616117598292582454),(1510,120960776331477),(1512,4612100396326712680473),(1513,1139547609352544449),(1515,1044961022799683748),(1518,29319587378422851043532808),(1521,11843489769653738348552),(1522,257520848017045989605989679112),(1523,34155733486841473699938324),(1524,229254349103124),(1526,3579082728199984250900),(1531,45639163551971814829924372),(1533,279804977834523939713378205728),(1535,14362787926),(1536,9224371956382870790301),(1537,10330793705214771929108),(1538,1531279404348022804),(1542,227806659411186194648897077268),(1543,7379400274594278998037),(1548,139104932995304),(1550,139104932921537),(1552,3481929),(1554,2695449),(1555,2629913),(1557,160950945523554989120541605908),(1558,240188780772708466185849970720),(1563,136905372664001),(1567,314474552304843223513531080736),(1568,37783101264017566357487648),(1570,4612100382582011887636),(1572,106390084249006641368277023),(1574,1711436585461653596),(1575,124258908332187),(1576,1711436585461260333),(1577,96718234826099057001496593),(1579,15033376864),(1580,14363033684),(1582,309519165702374326594508857369),(1583,70126220964835477874401430),(1584,68010194889103605864071327),(1585,68010194893611054185111712),(1586,96718677547953526690521113),(1588,4612194980716792684617),(1589,37783101282028116576018457),(1590,1711436585461653564),(1594,68725181423645),(1595,113260906135695),(1602,140754200305877),(1606,105565935476894),(1609,136904298913985),(1610,314470321470415540720478142508),(1612,1013430327178879174),(1616,562996686692261913),(1617,9445746381770133455005),(1622,633901773380077451713015414940),(1625,8486470664937690030233),(1627,562996687027806228),(1629,9445602261084499345565),(1637,118757994471574),(1639,136905372795073),(1640,16644751446),(1643,1139543209829392544),(1645,84626873647068122326442006),(1646,626473226191728011716364329117),(1655,77380587593332631719485585),(1657,9298185943824139460677),(1658,84627205701971148200394772),(1659,864796144500588702),(1660,1711436583582310429),(1666,77681785940487368946647176),(1668,8191178623676855869590),(1670,106389641527147772022104089),(1675,8855337958878606925848),(1677,139101174472878),(1683,9298194926832661831741),(1684,9298059818841827450941),(1685,136904768676041),(1688,309519165702428384634584989728),(1689,9445602263833949479057),(1693,1265562078530797588),(1694,227806659411186194648897060872),(1695,96718751551107551914565649),(1696,140754200223957),(1698,46527199029472871310506186181634629652),(1699,1787965339640995863),(1701,1531274456545533971),(1703,61147003104702867452716371966354128924),(1707,968380035039117471),(1708,12544222866020157857817),(1712,12987079838376621940768),(1714,84627943571735746252578835),(1715,3579091739247865233428),(1719,9150589481488032718968),(1720,626472621212277855036726567032),(1721,136354877923448),(1722,9150553444994096554104),(1725,12987016787981436035104),(1726,1153060608667254963),(1729,314474552895139031673011953689),(1730,990910129817329812),(1733,12986944723789791436832),(1736,106390084321065883868069917),(1737,36573843218329037118291988),(1738,15436071033),(1739,1040437629076996246),(1743,36573843218329037118275592),(1744,8781695141208057897161),(1745,990910129817288852),(1746,532355325019664381411561349136),(1747,99135754568056224505602065),(1748,1531274456545304595),(1749,990910129816895557),(1752,7932955736241568268447),(1754,96716463898127886784397343),(1755,16644882552),(1759,9445602263833748308143),(1760,257520848090832965900827885576),(1762,279796514173050885457527865361),(1764,9335169515514481582200),(1765,9335115471767049961629),(1766,9150553435095270621214),(1768,1535760462040702996),(1769,8781690634858913194150),(1771,9150670547930928717944),(1772,1134993975838253151),(1773,309519165702428384634585186336),(1775,38388006895682649101434911),(1777,122408425186410819356295234),(1780,1121517267924459668),(1781,9335178533711067709628),(1782,12987079847173117173777),(1783,111225787599528250737033264),(1784,12987070831177568526368),(1786,9445602263833278390417),(1788,240188780329855988082560630792),(1789,70126220933327874010955926),(1791,1878069770600489028),(1798,138552827412601),(1799,8486204919017993150497),(1804,96716463916146683206115345),(1807,14093884489946423107615),(1808,126457864585415),(1809,122608969900183),(1810,140754200223897),(1811,4612172460519766360093),(1812,12986944728737324933137),(1813,18777576763039185704515063686598361120),(1814,139104932864216),(1815,77380144799411771899830473),(1818,2576128492272046993798201755557932),(1820,139104932995288),(1827,139104932864153),(1828,9445872513900143747292),(1831,9335137992517186986129),(1832,1747438439814529037),(1835,14093884491596093440062),(1837,15680241429891131244592),(1838,972895731307823254),(1839,1884281),(1841,972895729294246041),(1843,1711436584052072501),(1846,9445872506201683009693),(1848,309519165813126863475016474677),(1849,139104932790465),(1850,69521536649081426923864264),(1851,7464498730753579028238997021065296),(1852,4612122919271846379549),(1853,36574175444404036694376480),(1856,9335025395928627650713),(1859,279807698175895011507852148768),(1861,250093207781356229803358027796),(1863,8892375602351042011334),(1864,12987079838375883300889),(1866,972895731106570390),(1867,13023838211936606199833),(1872,237502900961340),(1873,12581062299976127127581),(1874,12987079838376688607257),(1876,96718234826097957221376017),(1877,96717644530285399425548319),(1878,131957436178606),(1879,1121528813937500375),(1881,8855482117502895767718),(1882,84628386370167902683971601),(1887,1139528917520195737),(1888,1153060607593439420),(1889,96718751334932021088870425),(1897,140754200223945),(1899,5192923327529852774867304413634710),(1900,62871706577752443885592712),(1901,72845344589573134576918664),(1903,96717644530288698296041501),(1904,122416283436329225825755142),(1905,123709689569425),(1906,77380587633869427217891501),(1908,991299),(1909,2031683),(1911,72846340934460285912645768),(1912,8855482117502896029894),(1913,6653437518339196800118881595760708),(1922,11363577191111296720925),(1923,1585320401457225760),(1924,76171514195257415664574656),(1925,131957436039345),(1929,4612172460519766794272),(1930,10330793692020162609172),(1935,4612194980716792684564),(1939,968374537145335961),(1945,12986944727637813633041),(1951,106390084249001693230407705),(1956,131957302001805),(1961,12986944720490987782175),(1962,66498779337617298539855896),(1964,977398225181523992),(1965,131957436039359),(1966,1531332181376016404),(1968,2515281262251981731506388558430236),(1972,7969961814378463568008),(1974,139103322169557),(1977,1134976381840236629),(1978,15384967396431199903769),(1979,10367453011131249369113),(1981,123709487833241),(1982,12544240880419003080729),(1983,38387564029689350561570836),(1984,11363464595622852763668),(1985,56494056015493839418056449965535977478),(1986,68010268698602296885616785),(1987,1711436585125765173),(1992,14905541226988472623148),(1993,567506885604466773),(1995,8117454704923626414228),(1996,792374714829100678731658534944),(2000,12839492374438441771036),(2002,93091014645394101443600404),(2004,9335047906772287815708),(2006,47193029724323313617888399344764354576),(2007,77380587552798586611278025),(2014,14020088505352482988085),(2015,14905446628856040955950),(2024,76473450434700800018342033),(2026,76472675441731484377055377),(2030,9445872482560639369390),(2031,1022421581300023446),(2032,106115691372716),(2035,11363937490076602638361),(2038,1013398437113085968),(2040,14362329191),(2044,12885893184),(2048,9150287705672744869909),(2051,702645113209921557),(2052,131957436178623),(2057,96718234826099056733061137),(2061,9150598491985956544632),(2062,9150598490336890331256),(2063,8194885795656482901275589967519776),(2064,77380144848943670346776751),(2065,871584748436961944105837625376),(2066,9445872502353861918877),(2070,1139547059529613432),(2072,126456052047926),(2073,15436529791),(2074,1044961022799282325),(2075,15436529751),(2081,986407080079646870),(2089,67102135271650004401569934),(2090,7969817686545936883848),(2091,126456723136576),(2092,15436611648),(2093,126458870620256),(2094,13577600837514064363600),(2096,562996686222499865),(2097,12987016787981905371153),(2098,41208988833455082176971848249331884052),(2099,12214845543),(2102,96718234970215894479208465),(2105,34155733495837677100400657),(2106,15436791934),(2107,1116998264529788953),(2108,9335169517714511872120),(2110,596757225156310956348273844374),(2113,13577871053491706396720),(2114,9445872513899338244253),(2120,38385793119740276307787796),(2126,84627500890423567606513681),(2127,1130507972356915350),(2128,702645111263600673),(2130,1121520015696404552),(2132,67128589932964404224782481017440477216),(2140,139103053717710),(2141,15436030054),(2142,299615645240548861401681559577),(2144,139103657795686),(2149,2150116177182228783602249391816713),(2150,9150485859658302169097),(2152,9445872513898264404125),(2153,819738703521325109),(2154,648587620473053193),(2155,68010194893611054184792209),(2157,1265558229099126809),(2158,12986944719391476154397),(2161,711654511488016417),(2162,4612231000715906424861),(2166,16912449639),(2167,126454038781976),(2169,1080973870188404841),(2172,1157564208629350464),(2173,33853833920188962826453008),(2175,16913186940),(2176,15385147562959034818633),(2177,138555177050236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722853 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d447b85651119 0x7c151433f8002 0x1d9c53e8b271512 0x21b4437887106de) (w 0x19ec72b825110e6 0x101c0c5859f067e 0x7e45484cb056e 0x3da128c0d308a5)) (q (w 0x132c15b8407003e 0x1b7c19f401f9152 0x149400f844d0316 0xadc20385310a4e) (w 0x944454847b0996 0x3de0c68a46803f 0x7c45d836f91fa 0x14c429385250692))) (q (q (w 0x7e1ee82b705da 0x20641978b270739 0x5dc2d582ef05fa 0x16041a68071026e) (w 0x14c4293847b003e 0xadc17684cb080e 0x19c454f401f87ba 0x2d6c10b87251556)) (q (w 0x1b3414981dd042a 0xd041a582c3058e 0xdc82a43498676 0x28521cec4f9031a) (w 0xbb400f84538a7a 0x43ba00fc3dd056e 0x23e400082d7073a 0x14f61778744899b)))) (q (q (q (w 0x5dc539830505fa 0x149c266858100e2 0x132c15b84070a62 0x133623d82d71152) (w 0xdb41a682510899 0x14c42938525099a 0x22a426582b7080e 0x29ca128c47b05ae)) (q (w 0xc1417e834d0a7a 0x23f42c0807102ee 0x11ec12888bb01ee 0x132c20385310a4e) (w 0x22a41ee82b705da 0x29ca128c01f05ae 0xc1417e82f5192a 0xd3403881770342))) (q (q (w 0x27f447d8ccb0b02 0x427c80d3073a 0x22a41288a151172 0xf74176801f05ae) (w 0x7e15b85310a4e 0x2874128c6411a55 0x1a74205436d9366 0x1f5c3c7876714fa)) (q (w 0x16ac6fc8821102e 0xdb21cec1890146 0x11bc197444d803e 0x1f4a266ca731542) (w 0x1674099832f1cb6 0x26a433d84cd0afa 0x149c4d789930002 0x28c0c4837f0a62))))) (q (q (q (q (w 0x254266453d85ae 0x27fa04ac37f1706 0x1aac329867b1dae 0xcbc3e988430d5a) (w 0x2542be859d0266 0x26743a488fd01aa 0x14941bf853d04a2 0x14c4293859b06d6)) (q (w 0x7c26582b7080e 0xb5c0c480a3089a 0x3545a78348899b 0x101c4c988ed0693) (w 0xd8a2b2c4cb056e 0xc3c39387ef0ca6 0x16ac41087d7000a 0x164ce82d70312))) (q (q (w 0x35bc7d2849513e5 0x85c3e78bb7158a 0x1fbc5558895061e 0xadc203846f0902) (w 0x1ca21b1c99d0996 0x142be8133065e 0x26743a488fd06c6 0xd041a5856504a2)) (q (w 0x166c1b58525099a 0xadc20385310a4e 0x28c226801f0996 0x2672002c2d70312) (w 0xd3404a853d04a2 0x62416b80050b02 0x101c29885270146 0x113400f84cb056e)))) (q (q (q (w 0x94410e88ba800b 0x8741d489ae843b 0x1600f844d000a 0x144d682511429) (w 0x34407e4005803e 0x63438384f9003f 0x240444c88bf01fb 0x634068889686c7)) (q (w 0xbb42328a1c8753 0x19ec715444d87ba 0x2584203896d065e 0x2aac3418e2a88df) (w 0x42374495865e 0xdfc24a8f7f12ea 0xdac3598961062a 0x44b6446f8312))) (q (q (w 0x11bc1a386df12ea 0x63400f446f8146 0x16040bb8a72803f 0x19ec01b801f11d2) (w 0x4452896d09f2 0x11bc23d86e312ea 0x125626585270a62 0x25d445283a911d1)) (q (w 0x11bc24a8347069a 0x149c265844d02ea 0x27f21d4c0050a62 0x2854226c0010dce) (w 0xea600283a912e6 0x1fcc1978d470409 0x28c1bf85310a4e 0xea41b642058312)))))) (q (q (q (q (q (w 0x8142be809486db 0x62405185310a4e 0xa5442e4205868e 0x3f4476429592c6) (w 0xa52237c8ab1106 0x141b68b410dc6 0x1d9c10c40058752 0x63c23142958fae)) (q (w 0x15f41b9436d804a 0x1c1c5a7846286e7 0x62c0bb889511fa 0x153450743a982c6) (w 0xdb444a4495800a 0x1ca1b6d09d01de 0x86455587b308d6 0x1e3c56287d51042))) (q (q (w 0x2d3c1b687870f1a 0x28241a0834d11fa 0x1ce16b80a3133a 0xac410826b062d) (w 0x11ac3db8df90b56 0x3efc555877d1bc6 0x1cc1bf829d060a 0x28c4ce8a090d36)) (q (w 0x8841f5407385ae 0xefc5628a7d1842 0xdb427187870f16 0x16042ce88fd01aa) (w 0x267450485310ade 0x8ea18bc2d70146 0x9f402f8ac51fce 0x3541b6907d0f0e)))) (q (q (q (w 0xae43fa82d70146 0x137a1f5c62703c2 0x1cac43988710f1e 0x15fc266c3790d16) (w 0x1fd433483eb11fa 0x27fc31381e10572 0xb5c34d83170dbe 0xd2c14e823d16b6)) (q (w 0x20e424a8a1d00e6 0x1534504899d0fde 0xc5e2938531000a 0x16042bf86df0999) (w 0x20e418b8b4f11fa 0x2674504869b0fde 0x2874039834b05ae 0x149c29880050a9a))) (q (q (w 0x1444039834b06e6 0x2874258859b01b6 0x14c4002854d135e 0xd341b743178a4e) (w 0x9043d0810886df 0x1a1c2478aa110e6 0x80e2c081098406 0x15f4235868514e5)) (q (w 0x28741528d728483 0xdce002854d092a 0x22ea1f5c6cd0e49 0x142a6831706e6) (w 0x6241d488ba862f 0x28cc045889486e7 0xdec70c825d0117 0x2aac4b8875f0f9e))))) (q (q (q (q (w 0x282429885271562 0x375c16b80a3133a 0x2254540907c8753 0x27fc23881e11466) (w 0x18fc41086df0b56 0x19a402e448f8afa 0xea422287f500bb 0xea647e8b4f1bae)) (q (w 0x28741a0834d0696 0x15341b98317043a 0x133624a80050a4a 0x137e55889711705) (w 0x1b04238867914e5 0x1f5c1bc825d04d6 0x375c3fa848f0cd2 0xdcc34d80d5169e))) (q (q (w 0x28742be84450c7e 0x11c41358914891f 0x123c47e839d0896 0x2e0c182877d0f6e) (w 0x282434d84df0afa 0xdfc1ee8a1d133a 0x87416b80a3099a 0x142a68373062e)) (q (w 0xb5c5c1426b892a 0x97412f808a8897 0x174415408b9bae 0x9425c839f07fa) (w 0x1f4453e878901de 0x375c0458a130f9e 0x28c31f8373169e 0x19e4311405d85ae)))) (q (q (q (w 0x59c4ff891503c2 0x23f42c0839d0212 0x1494558879500ba 0x1a6c29885270236) (w 0xf7450e899d1412 0xb5c051837306fe 0x2d3c045405d843a 0x1cac550842b11fa)) (q (w 0x17602e857d0d12 0x87416b84cd04d6 0x125450e8373062e 0x1c2002c0050a9a) (w 0x27fc47e82411416 0x22ec15280f706de 0x2824298852700e6 0x283c50e8373133a))) (q (q (w 0x4243ca8ab080e7 0x27fc47e82410b02 0x46c45d82a501ee 0x267450485310a4e) (w 0x1cc1a5820706e6 0x28ba045ca0f143a 0x198c3928dcb0d92 0x2a5207bcb5b13e6)) (q (w 0x19ac3c3805f118e 0x41f41b687f504fa 0x78415c80d5169e 0xf8c5cb405f8146) (w 0x90c70f8a7310e6 0x23f42c0857f12a6 0x282404580a300be 0x28741a58373133a))))))) (q (q (q (q (q (q (w 0x18244ff8b5b141e 0x180c039823d01ee 0x22ea02fc0050a4a 0x27fc02f82d7054a) (w 0x1cc11e80f70c12 0x143018525141e 0x11c418290fa80bf 0x1a145398b831542)) (q (w 0x1ce1bf84df0afa 0x375c51983df1129 0xd041a683a88117 0x87450e852506e6) (w 0x3de02f89af141e 0x18645c189711059 0x267450480f700e6 0x287400283730d36))) (q (q (w 0x283c10e82d70146 0x172039c05f135e 0x287416b80730696 0x17c4d78a0f043a) (w 0x427c842405d86e6 0x2d3c4ba87f501aa 0xa042c088fd0dc6 0x17e2cd836b0e92)) (q (w 0x2d3c84f90850fe9 0xd344ba88fd01aa 0x19e47ad805f068e 0x77c2fe85fb07aa) (w 0x149450e8749204a 0x173c301859b06d6 0x144d7856b16d6 0x409202fc05d142a)))) (q (q (q (w 0x1c1c21b40738e92 0x93412c88951176 0x58c0c5818907aa 0x77c02f85fd0bf6) (w 0x2dac2b585cf00e6 0x166c1b58525135e 0x17450a80050c06 0x2d6c57286a880bf)) (q (w 0x1f4c11e86831086 0x167409984df065e 0x149404a837f0afa 0xb22039c5310a4e) (w 0x7746b78b210da6 0x3545a790251f5e 0x7847ef875281ef 0x27cc30289ff07a6))) (q (q (w 0xd3447e80d501ee 0x28c16b80730676 0x1d243718975043a 0x166c1b58525143a) (w 0x267450480050c06 0x17602f805d142a 0x22ec47e84c1007d 0x62c0c48177112a)) (q (w 0x106a01fc05f00ba 0x1afc36486910862 0x180c60c405d8d8e 0x26cc3068a0280bf) (w 0x3de000844d00e7 0x27ac102887b1169 0x4306861313f2 0x1b8c07b41098596))))) (q (q (q (q (w 0x258c306896c81ef 0x3de00080f712e6 0x3374364870f071d 0x25c411e820311f6) (w 0xdfc2258ab10f2a 0x149c08d85250482 0x266c15b84070a62 0xd2447d420385ae)) (q (w 0x18244f88203069a 0x26b450c88411172 0x149c292899b13fa 0xadc20386030a62) (w 0x88407742038996 0x1f445628a7d0f12 0x254099844b0f9e 0x28c20385310a4e))) (q (q (w 0xd2447b409585ae 0x265c45a8095069a 0x14c429385250c1a 0x197c26582b7080e) (w 0x17d4379820300e6 0x17c000860301ee 0xfc1288005007e 0x224c07e88fa80e7)) (q (w 0xcfc4b640959172 0x22a4000860d0212 0x3dc695846e81ef 0x6240bb8363012a) (w 0xfc02f80730316 0x1392002c0050c06 0x119c1ea90cd1702 0x26bc5a78d6f0fea)))) (q (q (q (w 0x35410b907c807f 0x1c41ba88fd1f22 0x3e441ab405f9412 0x78402f830512e2) (w 0x1b7c4ff862700bf 0x1f842d588210fae 0x150c2be846b101e 0x1ce4ce8a091ec2)) (q (w 0x2caa04ac30b0a01 0x26bc44a90cd08fa 0xae424487f481ef 0x27fc31380fd83c2) (w 0x42650e85130dbe 0xc1417e82430c91 0xd34038813714e6 0xfc09bc8fd0b02))) (q (q (w 0x109c239893d13fe 0x4240398405083a 0x1c0c4d78a0712ea 0xb5c0c484a90236) (w 0x287434d8ebf1176 0x3e6201fc0051386 0x9041a58f9112e2 0x16ac41087670fae)) (q (w 0x27fa039c46b0afa 0x20843eb807300be 0x11ac40787e10b56 0x3d842a189750afa) (w 0x17e4ce8a090dc6 0xae43fa8b4f026d 0x25d449e89ff03c2 0x101420e8473140e)))))) (q (q (q (q (q (w 0x26bc50e869b05ae 0x6241e0803f0c06 0x144e18ebf1176 0x24f407e89fe80e7) (w 0x17c28986e312ea 0x26bc01f860300e6 0x46c3818a1d0782 0x3afc45d82d70312)) (q (w 0x1d5a01fc0051386 0x407c0108143017a 0x104c7df402185ae 0x20643418071164e) (w 0x35bc783828111fa 0x11ec50484cb0ade 0x3bca02fc41d142a 0x42a440c87df164e))) (q (q (w 0x6242c080711d22 0x2c0a039c47b05ae 0x23f45a780fd8c9a 0x1074213805f00e6) (w 0x46c26583151ec2 0x624254899d1412 0x28546b985ef135e 0x1c0c4e18ebf1176)) (q (w 0x12246b780fc80bf 0x17c1a688fd169e 0x12a46b98a0712ea 0x287401f80051386) (w 0xe7c05a8da280bf 0x2c9c18787df1de6 0x1b7c41088190fae 0x17c20485730b56)))) (q (q (q (w 0x149426589af08f6 0x22ec16b81891412 0x285400289c31d7e 0x15aa02fca1d007e) (w 0x17c039cb6b1262 0xfc50a83c1135e 0x271a01fc0051386 0x1034002805f8f72)) (q (w 0x1f52002c525007e 0xfe0c1843d0e26 0x19a4029c49b00a5 0x60c2b78d6f01ee) (w 0x3d6416b8a4d11fa 0x3f646f8a1d0996 0x313c10a81dd0591 0x3e440b0821714be))) (q (q (w 0xc1c2e8844b0676 0x25d406a809f0306 0x105446f8a4d11fa 0x28244ce84450fde) (w 0x9f40de90528213 0x198c47941378512 0xf64710845f0212 0x23f44ba8b031026)) (q (w 0x204c09b88df149a 0x25d458180d50b36 0x26bc04f82d7007e 0x28244ce830706d6) (w 0x287452688fd0952 0x14c07b410991be 0x3e44225405385ae 0xcc0a541379bc6))))) (q (q (q (q (w 0x29241f586b1046a 0x1fd44478db115d6 0x3dc5c180530676 0x85c13e866b026e) (w 0x189c0f083d520fa 0x3f406a8b030212 0x27c16b803f12ea 0x28242658f5909da)) (q (w 0x12a40c18307133a 0x287452688fd06d6 0x12a452589af11be 0x3f62748a4a80a7) (w 0x20ea029c4a900a6 0x23c7d641438ece 0xc3c07587570eee 0x1f5c3c7879d052a))) (q (q (w 0x16ac6fc88210052 0xc1c04f8dc50306 0x4ca0a5c47b05ae 0xb5c4d7814b160a) (w 0x132c7ac84e9013e 0x60c183899d1412 0x285450e8a4b1386 0x270c25488df00a6)) (q (w 0x1d4c3688db080a7 0x2e0c4ff833b03c2 0xb0a0a5c6030c12 0x20cc0e686d106c2) (w 0x19a40a589f3076e 0xb5c3018d6f09aa 0x13a44d784cb1eb2 0xd2c155414b81aa)))) (q (q (q (w 0x50c5c1882110e6 0x78483e8217026e 0x25d406a814b0212 0x27c16b89af007e) (w 0x132c7ac84e909da 0x60c183899d1412 0x293447e869b0c06 0x12a452588df143a)) (q (w 0x13a403989ae8213 0x20a44d74073942a 0x4de4ff856b0c0a 0x14c08480731495) (w 0x14e429589c30952 0x1429288df0a6a 0x429a884480a7 0x1416787b9059e))) (q (q (w 0x1494029840d00a6 0x22ec0558f54800b 0x368a029c4a90996 0x72c4578073801a) (w 0x35483e827d016a 0x189c371897503c2 0x287454688fd1ae6 0x270c29d88df0a4a)) (q (w 0x4260028a1b0a66 0x28720a5c5f30fe9 0x35ba0b0c30900e2 0xf540a5418b8be6) (w 0x427c0c58b031802 0x52e0f080d50952 0x27cc2e781cd0ed5 0xd845c586530caa)))))))) (q (q (q (q (q (q (q (w 0x25d46b9814b0676 0x58447e8a1d0dc6 0xc24029818905ae 0x237c0848a151386) (w 0x149450d85330a76 0x166c7844053800a 0x14cc4e3410986d6 0x1b7c00280530212)) (q (w 0x14c08485330412 0x1b7c176414b800a 0x18c44d8860d0dce 0x271450b80011402) (w 0x1402981090296 0x271a084c05304a2 0x14c084853310b6 0x52c42d87b88297))) (q (q (w 0x426299810900a6 0xf945ce83c30fe5 0x1e1c3f28d6501de 0x85414982c28297) (w 0x4243a6416186c2 0x2772002c00500a6 0x3abc4db4053a182 0x14c4fa872c8213)) (q (w 0x17a029c0050002 0x6f6292818b881a 0x80e16b83db072d 0x10d2102c33310d5) (w 0x63c7ea8033002a 0x81e13d8333041a 0x2eda104c66d0835 0x63c25685910c52)))) (q (q (q (w 0x87600287ba841b 0x23dc110c0a303d9 0xd344744235916a 0x1b7c11a4241868e) (w 0x124463183d8846b 0x406a833709c6 0x40cc278858d0b8a 0xa72126c0010326)) (q (w 0x93411a4259869a 0x27da11ac3090002 0x22fc16b87ff18ba 0x13c40ac82351432) (w 0x93601b8b0e846b 0x13c411a825f834a 0x6f402983bb043a 0xeea029c0050a4a))) (q (q (w 0x8763dd81bd93ea 0x62c10e853f088d 0x14c00080050a4a 0x62e7b689c280a7) (w 0x876002805313ca 0xd345c180930985 0x14944ad88fd046e 0x139c18488bb05ae)) (q (w 0x14c4f289c30952 0x87450d8b41000a 0x2d4261421d80a6 0x14c10e8a1c846b) (w 0x26bc2f08388843b 0x42c1ff89ef13e6 0x125c003831f112a 0x17943fa8ac90cd2))))) (q (q (q (q (w 0x1e39982d7024e 0xe0476d82371805 0x393c0d482890b1a 0x28c16b8397112a) (w 0xe9486d826b9176 0x13bc4d7855713e6 0xa0645d8733000e 0x34fc03080d512e9)) (q (w 0x1e2c3c687790faa 0x614133839700c3 0x40744d78895219a 0x2d3c2e284690922) (w 0xa7616b858d0326 0x21cc12e878f1a89 0x15c2b78e571542 0x39d480e87f50b8a))) (q (q (w 0x80c44a81a921ae 0xb5c2f7867b0c1a 0x317a101c9af0146 0xfac7598ef11c46) (w 0x78433686210b9e 0x1f5c3d080208557 0xaac4f98c05100a 0x42a43f085410a2e)) (q (w 0xe045c1841d05f6 0x2794292856f0b16 0xb5c4ce8a09000a 0xd3450a87030146) (w 0x14c3718975135e 0x74c3e181fa8043 0x18842e78eb30092 0x2ec040404983c2)))) (q (q (q (w 0x11a464c8337077e 0x6a412b85c50836 0xe5c61282d48103 0x435c04041fb85ae) (w 0xe940fd88950352 0x8402489f316d6 0x1b8c4ba820313fe 0x28c16b811b135e)) (q (w 0xa7447e834d046e 0x22ec10e8281142a 0x14c292800513ca 0x22540d48ed88043) (w 0x124412e82671466 0x15bc2c383811542 0x108421686a88103 0x14542c188430f5e))) (q (q (w 0x99c4a98aa10fa6 0x14940408579112a 0x46c4ce8a0913ca 0x2d6c21c41fb869a) (w 0xfe46d0838103be 0x20f4316806d0bfe 0x19e433d89ff07a6 0x23f411b802103f6)) (q (w 0x1c0c45d82d7053a 0x279410e8281142a 0x860298525000a 0x19e0d480670109) (w 0x4d408688f10429 0x106c02b874b16b6 0x6a45a7901d00ce 0x6a4027845a80cf)))))) (q (q (q (q (q (w 0x1f4c4218d4e80db 0x2161a689531542 0x35ca036c03300d9 0x11fc030413580a6) (w 0x43340c28267072e 0x16340c98067112a 0x1864d78a1505ae 0x9bc13d86731b95)) (q (w 0x19e3fa806d0092 0x15c208803300dd 0x19e0d4901d00ce 0x1fb43c7875101d5) (w 0x202c3ee8fa11de6 0x984105877d0f5a 0x1b606482d704ca 0x30405e8a591ee9))) (q (q (w 0x21461587cf0d06 0x2dac1d2806d12a6 0x132c289804913e6 0x26bc381899d1412) (w 0xd341bf811b0bde 0x25d450a80a305ae 0x18411b88fd0dc6 0xa0401084ef026a)) (q (w 0x149400289e51176 0x254a036c053043a 0x22541338397184e 0x1b8c4ba806d00ce) (w 0x26bc09a806111fa 0xa0450a802109de 0xb5c00289e50a4a 0x8602988bb043a)))) (q (q (q (w 0xe5a033c49d18c1 0xc2416b88951eee 0x23c45db406d935e 0x19c03684a30b1a) (w 0x149400289e50326 0x22ec10e80211436 0x18e40298b4100a6 0x87418488bb0146)) (q (w 0x1b602980211436 0x4c410686212069 0x9ec02a81cd0d92 0x2edc2568523021e) (w 0x1b8c44a8975203a 0x26bc0a98dc513e6 0x16340c981110b92 0xb5c00289e50a4a))) (q (q (w 0xc2445d821d0146 0x1b43a18a151436 0x1b61b580530042 0x1b447e823704b1) (w 0x8740108a1b0612 0x3aa010c0531176 0x1e1c1ba837b0966 0x8450e406d8f9e)) (q (w 0x147c5a0402180a6 0x171c24b838080df 0x2d02042c7330b9a 0x32627981a51cc6) (w 0x14c010800513ca 0x2242010c053143a 0x7b447e410f991a 0xc1c2c68a1d0237))))) (q (q (q (q (w 0x4c646f88bb013e 0x1b8c4e1895b12e9 0x237c00289e50a7e 0x106a09ac0530042) (w 0x1ccc32881270bca 0x287409a837082a7 0x22ec04f81531436 0x2794010813111be)) (q (w 0x4d62928053000a 0xc1c7ba87cf1d85 0x3f4447e8a1d05ae 0x3dd43c38397112a) (w 0x270c4d7853f1436 0xc1c09a84e709de 0x4c446f88bb05ae 0x14c00289e50042))) (q (q (w 0x10cc4ba41358a4a 0x22ec04f80f312b6 0x41944d741a591be 0x7b62e28a63203a) (w 0x1e241cb8d75135d 0x67444a8ea90fa2 0x354271833703da 0x6944e1855f12ea)) (q (w 0x27c16b80f3060e 0x69609888df1176 0x22ec04f83070236 0x144f2802111be) (w 0x14c09a8a150a4a 0x1c8c772833483db 0x126480e86fb0b72 0x5820fdc19d0b92)))) (q (q (q (w 0xcec0af806511e2 0x3544f2819d1706 0x7ec2df855f12ea 0x237c18389e506d6) (w 0x371450d88950236 0x13bc4e189af0a7e 0x3cc18381ed09ce 0x237c45d809f05ae)) (q (w 0x144f280210262 0x14c09a8a150a4a 0x134a032c053143a 0x1a644ba86c304ba) (w 0x3c9c4ba411b8586 0x1af412e85f709a6 0x172c08d86270d8e 0x2d0208dc6691afa))) (q (q (w 0x62c08d813181a6 0xb4c1a687e3021e 0xe040b185b511fa 0x214399858b0b1a) (w 0x13cc46f836b02a6 0x46e0d78912821f 0x70401b828d03ed 0x2b140f082a7058e)) (q (w 0x5cc36f87cf13fe 0x157c4ba811b112a 0x13cc183836b0262 0x163447e8169142a) (w 0x29444f89c2826b 0x7846b9415f8126 0x157c4ba893b02e7 0x40720cec4f3060e))))))) (q (q (q (q (q (q (w 0x5fc2e28895066e 0x4d4098819d02c6 0x237c292810f02be 0x279403284f30042) (w 0xe02087c00500a6 0x14fc4e1806f0d1a 0x8446f810f1436 0x1402989e500ca)) (q (w 0x25f2002c053143a 0x86002885b186e 0x14e4c08533131d 0x1471c8021186e) (w 0x14e029897c8043 0x14a032c51d0de5 0x84275854d100e 0x198c02e4021800a))) (q (q (w 0xfa407440539c92 0x13f202ec7870fca 0x1be00284eb1ce6 0x11ec2d585e1102d) (w 0xd840548160821f 0x2a647582b7177e 0x13f409ac7310969 0x168c391415f800a)) (q (w 0xd7406a86cd058e 0x6be398819d9aae 0x224c32986c51b4d 0xe9419582730e4e) (w 0x25044fe88dd13e2 0xe940158dc083db 0x23dc44685811352 0x56c0b186df13d6)))) (q (q (q (w 0x419582730f8e 0x211439886f30c06 0x429281af03da 0x1cc437986031da6) (w 0x57c3dc90330a6a 0x8403784fd0002 0xe9451b415b800a 0x3b4c6998d171156)) (q (w 0x194c09a88b30c0a 0xcac39187270dfa 0x22e433d85351136 0x14940ad88b5115a) (w 0x1bc27e87310002 0x482d80050042 0x1be292840c8043 0x4d650b85331381))) (q (q (w 0xd7406a8191124d 0x280429989ba82b7 0x1bc82d80010dbe 0xb52010c0010042) (w 0x1c9c44c86530d8a 0x207c4fb832b04e6 0x280c4e382cf1366 0x3b4c6a080010a4a)) (q (w 0x1be37986370c06 0x58c0d390d501e1 0xcac3e389b3103e 0x28c4bc82cd059e) (w 0x3b4c31b806f138e 0x264450c8d410de6 0x1c0c53c85250a9a 0x271a037c8bf000a))))) (q (q (q (q (w 0x1494206815f9ee6 0x844f4802100de 0x1be25480fc8043 0x2d0407ec26d1b7d) (w 0x6be4c6832b204a 0x58c5b5858101ed 0x1f1c13989af11fa 0xcac1e08d570452)) (q (w 0x2d0486886cd1cda 0x144c68525035e 0x3d2405a8138835f 0x25d407e8229204a) (w 0x434436681af059a 0x263419585251cda 0x14945514139800a 0x2d43668bc8835f))) (q (q (w 0x7b60c8832b1aae 0x7ee05a8f971b45 0x80e19585250322 0x26bc5b5821f01ed) (w 0xf0447e81710b02 0x43e44c685250406 0x6bc00289e50272 0x370410f90cc8407)) (q (w 0x5c405a8da3073e 0x23f423d8b6b0b02 0x25d41e081ed135e 0x28540d78203059a) (w 0x2794292813921f2 0x14a09cc005131a 0xa1c724856d0df6 0xb82029d0f90796)))) (q (q (q (w 0xa4c0ee82151a36 0x3546ab82c70d9a 0x4843d641af86ba 0xd4c1a7813d0602) (w 0x2f43a8875705e2 0x5f46fc8cdb0052 0x1d9c3c78581013e 0x11ec74888210f3a)) (q (w 0x25d40248d728243 0x14c0f6c6e3027b 0x14e002898d0a4a 0xfac116800900e5) (w 0x7743218d1b02c2 0x3546ab82c703c2 0x1b8c4ba807386ba 0x4844d7420380de))) (q (q (w 0x149410188fd00de 0x26745048005131a 0x4e446f852b0a72 0x279450a88bb00a6) (w 0x7846e941218042 0x2ebc4ff86790fea 0x194c10a86df0d4a 0x1c9c42c80fd0dfa)) (q (w 0x210c50a85c10e46 0x39da101ce911036 0x1b441f584d90ca6 0x2d72105c2c1058e) (w 0xbc410b86830ea2 0xcec7f082ef14e6 0x5f42548a4b0416 0x210c41087a10b02)))))) (q (q (q (q (q (w 0x7da106ce911036 0x365c0e080bb1e2a 0x346c19482a704da 0x1b7c4ff820d05f6) (w 0x20843c7876702e6 0x11ec03988fd1d22 0x25d403789af16d6 0x149450a8121059a)) (q (w 0x26745048005131a 0x27940be852b0a72 0x14c09c88df013e 0xb1a029c0211176) (w 0x3f40ee82fb17ee 0x5f437189751fc2 0x4e446f809f13ca 0xf2c34b90f91176))) (q (q (w 0x844c6852500a6 0x1a4043406f800a 0x7dc3fa86b50022 0x2bac01986690e16) (w 0xb0426b81131afa 0x6747f081dd036e 0x1bc166897519ae 0x1a5c1e582870422)) (q (w 0x149409c805321f2 0x8445d8005131a 0x460108a1d0952 0x7b2029c8432105) (w 0x13ec39240698042 0x1d6a037c6fd021a 0x35443b806f1a12 0x15bc2c088fd0322)))) (q (q (q (w 0x11ec0f240878656 0x944728d72821b 0x44e4e180a31bf2 0x225451981a70461) (w 0x26bc08984690902 0x27cc50a89c3021e 0x23f42678894821f 0x43c0b18171030e)) (q (w 0x14943718975010e 0x270c29a88df0656 0x43e002898d13ca 0x4364f9810d1429) (w 0x64443b806f1019 0xec472406f8656 0x26bc090cd730227 0x25d4051810d0273))) (q (q (w 0x21c03788fd02e2 0x1a408782cd12ea 0x14d446f88bb0a4a 0x26344f280111386) (w 0x5e2034c0050042 0x1a5c19582870dc6 0x237c292806921f2 0x279400889c30a6a)) (q (w 0x28740028021131a 0x56c4ba40118042 0x26342c088fd0dc6 0x1a629d88df000a) (w 0x44c4d78b6b01ed 0x5c436f89ff1546 0x25d40ad827311fa 0x263429280690dc6))))) (q (q (q (q (w 0x237c29989c3000a 0x2dac2ee40698a76 0x195463689af0532 0x28fc55189f30226) (w 0x1b7c40b89ff146a 0x9cc47e88951bda 0x1a4166897502b6 0x270c002898d0a4a)) (q (w 0x285429d88df0a66 0x4445d87411436 0x21da008c02113ca 0x7e44c340698322) (w 0x1b7c4ff862703c2 0x26343718975050e 0x28740108011000a 0x1ac4ba40118042))) (q (q (w 0x14945254021872a 0x270c037c4e70952 0x286c46f80878a7e 0x44002898d0042) (w 0x4364ad8b4081ef 0x2872087c4e71799 0x3c2c3c9415b83da 0x7843a985fb07aa)) (q (w 0x19ec77941798b9e 0xcc0468a8708d2 0x22543ec8285009e 0x20fc13482d508a2) (w 0x2dac1d280bf0fca 0x270c4f986550996 0x2634504899d142a 0x1b8c4ba8139000a)))) (q (q (q (w 0x3dc03781ab02b6 0x8450d88bb143a 0x1be0088005131a 0x2d0209cc62102f1) (w 0x263400880f716ea 0x1be50e806f000a 0x1482c80111926 0x292a008c06f0002)) (q (w 0x132c4e184a91eb2 0x29c10d406f81b6 0x1bc29a88df01ef 0x144c689e50a4a) (w 0x1b8c0eb415b8022 0x28740ad817991fa 0x144c6852500de 0x56e00884cb15aa))) (q (q (w 0x9320cec03701fd 0x14d446f81a302b6 0x2634008852500de 0x42037c9e5000a) (w 0x29c46f415b833a 0x56c3b989c30a7e 0x16ec50d81b109e6 0x144c6801100de)) (q (w 0x56e19b8a6280df 0x1406d8461020d 0x16008806f022e 0x292a008c6df020d) (w 0xbec10183850416 0xcc0fb81c1054e 0x11ec04f81b7050a 0x210c410876716d6))))))))) (q (q (q (q (q (q (q (w 0x1cc47e84a91036 0x205c53e8add1386 0x2e1c0f08a1d13e6 0x140248113135e) (w 0x285445d88df02fa 0x1be4f28a0712ea 0xb1c36890090bf1 0xefc05d84e5058a)) (q (w 0x2854866866501d2 0x26520cec9af16d6 0x70415382fb0396 0x674142803303ee) (w 0x2b744e184a900de 0x1e3c3b38a7d164e 0x2e1c41088171032 0x1244f98113135e))) (q (q (w 0x27940be8a15000a 0x78445d88df013e 0x408a037ca0712ea 0x2c0443281131512) (w 0x68e50a817d000a 0x281c4ba806f1436 0x1be45d88df13ca 0x802039c1af00e5)) (q (w 0x1bc6db41af8076 0x79662089ae80df 0x1b441498b2d0c01 0x7dc0e58fe10582) (w 0x2c9c0ce82850066 0x2e1c41088190f1e 0x7840248113135e 0x28741ea86e312ea)))) (q (q (q (w 0x285400284a92172 0x3a2a0cec09f02fa 0x27cc08989af08f6 0x270c50389750092) (w 0x28540028db7033a 0x237c04f89e502fa 0x20a20cec06f1176 0x2e1c43e89af0caa)) (q (w 0x1d7c3b3881710ce 0x27c0be82cd1f02 0x68c4ba41f98626 0x15a450d8db703f2) (w 0x1446f806f033a 0x1be50a89e51176 0x7ec55c83850415 0x1245b58203016a))) (q (q (w 0x206c4218d7303c2 0x1cc23d88fd1d4a 0x281c4ba83c1135e 0x142548561143a) (w 0x1261958a1513ca 0x35413c826d02c1 0x144a6406980d2 0x1a447e81710146)) (q (w 0x270c5038a1d12ea 0x1bc4f288bb0092 0x18b41d58d6e8093 0x195452240738ff6) (w 0x287409c858113e6 0x36dc0b88005142a 0x281c4ba806911fa 0x22ec03780491436))))) (q (q (q (q (w 0x168c1c8404993ca 0x3541ae806f858e 0x19ac22a855c82c3 0xa1c0378fe10d2e) (w 0x1be254836b21f2 0x368c2ae871d0631 0x7740fb80150032 0x67601982871a36)) (q (w 0xe447f082bf0f3d 0xa1c0378033033a 0x32b2037c36b21f2 0x159c34c86c30936) (w 0xd6c1be86970cd6 0x13244f9419d9fc2 0x7fc0fb856d0382 0xe4468d81dd0066))) (q (q (w 0x270c4ff89af033a 0x43e40b081b700de 0x1be66b828706d6 0x33bc0ee8fe11fb9) (w 0x18fc25080410e16 0x5840db806f050e 0xa1c1b590f919ae 0x1ea472881248083)) (q (w 0x15f43ce847308fa 0x39e44338b390ae6 0x2874037c3131602 0x26745048005135e) (w 0x67431f81ae833b 0x77410a81cb042e 0xd746ab82c70526 0x23f20cec28701aa)))) (q (q (q (w 0x286c0be819d13a2 0x27fc37389750082 0x22ec46f809f13ca 0x1dc2020c0050092) (w 0x28745a0819d8c4e 0x8ea020c0490082 0x19ac09581a38396 0x335c1c88fe10d2e)) (q (w 0xcac87c8a0712ea 0x104024828706d6 0x433423e84d08257 0x1eb20d7c9af112a) (w 0x68a0dbc3030622 0xb1c0ee80c500b6 0x27fc313898880b7 0xcec53986df0cf2))) (q (q (w 0x1e3c07480bb00b6 0x16ac17d86531042 0xa1c2c08ddf166a 0x11f403488fd02e2) (w 0x26bc50e8895219a 0x3f8402a81a280b7 0x16a02ac287121a 0x291432980550242)) (q (w 0x28746ef82fb0b02 0x1403488fd02e2 0x134031807880b7 0x3ad43a88775036e) (w 0x28244d790cd08fa 0xa6c44a8171133a 0x1dec02a805b0242 0xbec41086530f1e)))))) (q (q (q (q (q (w 0x146ef8ea5148a 0x1a447e858102e2 0xf3c3b0404d943a 0x9fc01d83b3082a) (w 0x281c026897480ab 0x124020812b1436 0x2872020c9e51176 0x3102024c09f0866)) (q (w 0x23c865404d8612 0x178c077823f05ca 0x3b7c34f812306f6 0x16e0c48307013e) (w 0x81c5db85930a01 0x399c50d40638ac2 0x1d5c05e88fd00c6 0x41dc4ce8a09061e))) (q (q (w 0x28fc41087d70312 0x28544d78d0d102e 0x2874002898d13ca 0x6bc2f180ef003a) (w 0x1e7402d88df0312 0x20843eb878f0ece 0x26bc50a847b1a1a 0x26744f2898d20ee)) (q (w 0x4da031c0051412 0x35c3e489f31262 0x8e01480ed0046 0x8c3ab830f1439) (w 0x25d40c48063012e 0x343441087d70f1e 0x263483b89af142a 0x14504899d13ca)))) (q (q (q (w 0x8c5c289c28047 0x26bc686881714fa 0x27944c68a15000a 0x18e0398db68047) (w 0x18c47e8a4d1439 0x270c6e88b8480c7 0x14183809f00c6 0x4cc50e40639176)) (q (w 0x11dc3eb8a890b4e 0x3ef40dd886710ca 0x286c4f983090caa 0x282400283c10072) (w 0x28540c49077133a 0x169a01cc9e5131a 0x20841878d7b1bc6 0x1ce3c6878f0faa))) (q (q (w 0xbc53e881720c5 0x1dbc3ac80cd1b52 0x29f47c14079803a 0x1e418787cf019b) (w 0x1cc077840b003a 0x6244a680a30312 0x33440b40738146 0x270c0398a1c80f3)) (q (w 0xf7403188df0072 0x132c50a8a070046 0x41dc4ce8a09000a 0x279445d8041131a) (w 0x282401f8a1c8047 0x26341839077133a 0xe645d88df013e 0x3b7c2d390dd1c69))))) (q (q (q (q (w 0x2b143ea88210d3e 0x6243c3878d0f1e 0x23c3cc403f860e 0x33d4077801d0f02) (w 0xc1c0c48a4d007e 0x142658a1d013e 0x237c01c899d1412 0x22ec020898d20ee)) (q (w 0x187a01cc9af13ca 0x3ac0778243017a 0x20843eb878f06f2 0x16047528305065a) (w 0xfe0c48071069a 0x6bc01f809511f9 0x1a6c0c4899d000a 0x1c441f34063935e))) (q (q (w 0x20643c78b271d6a 0x4334799847d1042 0x132c09d8095112a 0x1ce4ba89af133a) (w 0x187c3d6875101d9 0x1f5c3c789530486 0xc1417e832d1042 0x1c41a685811d4a)) (q (w 0x36ac039408f8312 0x25444a40738ac2 0x286c1848b3908fa 0x25c04788fd00e6) (w 0x282400280630126 0x26340c49077133a 0x25d44d7869b13ca 0x110a031ca1d140e)))) (q (q (q (w 0x9402b8d3d073e 0xc2c2318dc90fea 0x23f406a9043031e 0x6bc50d8a1d007e) (w 0x270c28880a31766 0x41dc4ce800500c6 0x1a6c4f2898d0312 0xe45038975135e)) (q (w 0xe645d80410046 0xfe4c681890091 0x35c441787551435 0x287452688fd01aa) (w 0xfc4ba898d0312 0x270c6e884b6807f 0xc1c83b8005007e 0x15201fc09f131a))) (q (q (w 0x12601f88df09d2 0x107c6f181670ed1 0x169c2d68d610cc2 0x208410c89ed097a) (w 0x1e3c5628a7d0faa 0x28c0c487870f1a 0xa546f1876880ab 0x201423c80770fae)) (q (w 0x1e46d485a70b5a 0x102c07780270f02 0x4ec5a7808b00aa 0x267450480050996) (w 0x28c1ee869b0312 0x9e3718bb31436 0x2874013894d11f9 0x1402489c30146))))))) (q (q (q (q (q (q (w 0x237c4c6818920ee 0x22ec0118039007e 0x822011c04113ca 0x252c09e402787aa) (w 0x22ec04f8005143a 0x8c0108a1b0626 0x1a04023403991be 0xfe23f86a50d06)) (q (w 0x116c1538c77137d 0x6cc14280330106 0x2674504803f112a 0x1144318843135e) (w 0x256c47e8165024a 0x27c3b38f8112ea 0x1c34433879d1176 0x286c1898a150caa))) (q (q (w 0x287400280230042 0x26bc01c89f316d6 0x418446f403991be 0x270c01180211436) (w 0x43a01cc8bb0072 0xe601c80230aaa 0x287463481ed13e5 0x8c0108a1b000a)) (q (w 0xe44e189af142a 0x4844ba4039931a 0x263450e80390dc6 0x1c0419b841a8073) (w 0x296c45d403f89de 0x1438488670ece 0x26340108a1b0626 0x78450640418046)))) (q (q (q (w 0x1041438d730c4e 0x281c4ba8b7511be 0x2874011898d0072 0x80400c8eee8073) (w 0x3b82020c63f0076 0x1f3c18782a3159a 0xa450e82d717d2 0x270c5f4878701de)) (q (w 0x267450480051eda 0x28544d782d70046 0xc1c45d809f01e6 0x2bfa022c03911be) (w 0xb943d687a5038e 0x48c632837504c2 0x1d7c32c879b0f9e 0x174c0228a1b00fe))) (q (q (w 0x285416b8a09000a 0xc1c45d809f01e6 0x8a022c03911be 0x374456e40478316) (w 0x26bc16b8005008e 0x237c18388bb013e 0x1c82024c9f30072 0x27cc0248a1b0caa)) (q (w 0x237c04f8307008a 0x22ec01c82d7000a 0x2d444f4045942a 0x2eda024c0231386) (w 0x225447e82050b1a 0x145f48dc500da 0xb5c011899d1412 0x15645d80a30072))))) (q (q (q (q (w 0x1142ad80611175 0x29aa02bc0390046 0x1d5c3d3830f038e 0xb5c0778d650052) (w 0x23f45b683050146 0x1b8c4ba805500ae 0xe44ce8a09000a 0x22ec05185d3142a)) (q (w 0x8dc4d780450092 0xe40248a1d00ae 0x3db40114029808a 0x30405e82328093) (w 0x20141a68c0d0fae 0x15c25e88fd046e 0x1244e180a3074a 0xb5c4ce8a09000a))) (q (q (w 0x28544d788bb0072 0xa650e802913e6 0x12616b8bad1385 0x15601185551545) (w 0x3aa444a8743049d 0x19547de88670fae 0x139c2aa805513e6 0xa450d83090092)) (q (w 0x8c0028a15008a 0x22ec01c82d706d6 0x1162a983bc8053 0xe5c36382891129) (w 0x3dd483c87870916 0x198c02289c30aae 0xe416b80230e66 0xa42b689af1176)))) (q (q (q (w 0x25d44ad88fc808b 0x8c00286e314e2 0xc1c07988bb05ae 0x15e50e803911be) (w 0x140228a1b0092 0xe446f83071176 0xb5c7518adc808b 0x286a030c8bb135e)) (q (w 0x1844e1804700ae 0x1446f804513e6 0x1ccc2ab40458072 0x15402440478ab6) (w 0x8c00280471436 0x11401488bb0072 0xe9469d826a808f 0x147b689c30146))) (q (q (w 0x15601c80231176 0x1f5c761810d11f9 0x1450e870910ce 0xc2445d82d70046) (w 0x15450d80490072 0xa4022804713e6 0x26bc45d8039000a 0x35438090788053)) (q (w 0x22ec11088fd034a 0xa417c89c309de 0xe446f83070046 0x11650e8a0f142a) (w 0x49c117882b1d1d 0x1002023c4ef0e66 0x16341d880498aa2 0x17340238289036a)))))) (q (q (q (q (q (w 0x114399849d0c7e 0xa4277803906d6 0x152450d40458046 0xbe44e188df008a) (w 0xe445d82d70046 0x11a402940458052 0xde420185ed0fa6 0x99c01d83b503a6)) (q (w 0x19ec0408f85112a 0xe84129880913fe 0xd3411b82d705ee 0x270c50a829d11fa) (w 0x287427788bb05f2 0xa401180450ab6 0x18b46b940538072 0x35d410740558052))) (q (q (w 0x15e33d86050d56 0x27fc030c3d303c5 0xde43e9884300ae 0x13bc7c2889504ce) (w 0xf4c0f085fe80af 0x20433c867b13fe 0x27cc5a0805500ae 0x23f411b834d00a6)) (q (w 0xb5c2ad8a1d053a 0x270c27788bb0072 0x114011802905f2 0x1d0c0884053942a) (w 0x1f3c75488950352 0x14c50d83090ebe 0xe416b836b142a 0xa417c89c30146)))) (q (q (q (w 0x14e02288bb0046 0xe445d855b000d 0xa417c89c309de 0x1e02980450046) (w 0x406c47e819300cd 0x219c3eb83a11d86 0x1c50d83090e12 0x114029863f143a)) (q (w 0xa401c82d7000a 0x283a003c8bb0046 0x270c7ac892901a6 0x8e00380db0996) (w 0x51c13c826d0189 0x34c0eb88fd032e 0x8c5078007056e 0x2872011c98d135e))) (q (q (w 0x1fc447e8aa90f8a 0x1c06d84cb1eb2 0x286c4d7847b11be 0x286a014ca1513ca) (w 0x263401489c318ea 0xf1a011c02311be 0x2042014c9c30952 0x27fc1e9862d1eba)) (q (w 0x16a440b8a7d0dbe 0x23f42c08029000a 0x1c27b804306be 0x23400780fe8073) (w 0x120444a81ad050a 0x3e02184f708d2 0x29400780391439 0xd7c47e816b0052))))) (q (q (q (q (w 0x279450a88df0086 0x1c01184f7131a 0x270c7ac8928801f 0x36c26583bf17f6) (w 0x139480486008047 0xb1457486d10046 0x24d40f089f3058e 0x14503897501a6)) (q (w 0x237c0c18a15000e 0x36dc4d789e5001e 0x23f46b7807a8047 0x18b45608a1d149a) (w 0x13dc1ee84cb0086 0x8c6db83d3000e 0x3e46f89e5001e 0x281c0eb87731385))) (q (q (w 0x26344d78f7b11fa 0x5a44284023800e 0x2a6c7b688fd1436 0xb2c00380050952) (w 0x3e480e8a688053 0x5fc12e88950e0e 0x157c848833702c6 0xa44e180a50262)) (q (w 0x25d4183800709e6 0x7da014c023143a 0xdc14680fb002a 0x7847bd811b058e) (w 0x36dc014801581a6 0x8c1b5800709e6 0x283a011c8df001e 0x1c4c681b112ae)))) (q (q (q (w 0x2b9c51088fc8053 0x1f3c49e89ff07a6 0x1c1658559158a 0xa418382f91386) (w 0x3e46f800f0046 0x3c4ba83391b6d 0x1ba007c0070046 0x8e2d88c450446)) (q (w 0x1c50382a512e9 0x3e6db800f0053 0xe4a014c0291b6d 0x160411c403986b2) (w 0xdc52a404582ee 0xe2a029c007001e 0x286c54688fd031a 0x3c0038ebf0156))) (q (w 0x14e029898c80ab 0x1c4c680f7001d 0x13b44e1898d02f2 0x26bc50e800700a6) (w 0xd34616907280a7 0x23f444a858100e2 0x15e0b1818d0342 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,12953264180),(2,118205553811509),(3,1117010915289399349),(7,1117010915557834805),(8,136897721008152),(9,30528956027997586176090129),(10,594281042625073005685615550617),(15,7969961801184122708104),(16,1139547060267655288),(17,11602063187184792407307050363470971282497625890836),(19,76473302887773656263090375),(20,1117025213168418869),(22,45036065863373136742350880),(24,100609676443681),(25,1187977),(27,1253513),(28,9445602263833009979551),(29,1646729),(30,107603696185705515870830660),(31,1013428127350202518),(32,1085491219751575728),(33,13490135177),(34,314470925933356882029489692703),(35,76473450466227646342176944),(36,626467785877970315039722832073),(37,8053940326),(38,309519165554831903600874528800),(41,9150553444439038623797),(42,5030572436790207238702523033854005),(43,2765511572551297294342274112843749477990277173),(44,120960776314932),(45,1961824791215314584012436658497573184271851116121307717657),(46,566266748994562665654902269153990404112392),(47,14228062292),(48,8560329705424709935305),(50,17181909233),(52,968380035038961821),(53,139103321989303),(62,71333117390389973095686205),(66,5132063720829440823400261322276984),(67,74961702819282825545228317),(68,936845490254913678),(72,10201538584),(76,20771479608897131068781455433684934681),(77,11073994836),(84,7932964743440419520542),(86,10268876852),(88,117108257234996),(89,10537312308),(91,959372834509135924),(92,14295408692),(95,126035128889805807785943093),(97,693275741587137333050879500313),(99,1135037413527748797),(100,74961702819300419946143864),(101,3210116310531607601177),(108,968374536943902772),(110,34155733486830477845659665),(111,15975443348575775596569),(112,864774699459551289),(113,623994323761543545674401349686),(114,69121965391603185937408012434232778777),(115,693272114071808711919443034120),(120,25692182676224067458203656),(126,1153027620096893103),(130,25942869597531857995722190438660558198987072634896),(131,136896043286552),(132,75264524646607519407145044),(133,16174760113),(137,127007083471031),(138,5192893616968577866350577162248368),(139,16711688345),(140,139100503253044),(142,1531277205459083284),(143,7674638254518985408648),(147,9445872500154771898583),(148,16644243480),(150,12544240884268099248148),(151,1008889889078911009),(154,9298239993615932465245),(156,1080990919531618487),(161,1950094376336334873),(162,7933054824775393484853),(164,513182699754896265354874107342859243036680),(165,20890844431307649323956930648073133942990778014541640984895508),(168,9187478466036428816584),(169,76473450434700800018809047),(170,76472121976358328551506060),(171,1157562001754292279),(172,136905372737751),(173,557139516568461752583283007638),(174,76472860080309007312625748),(175,1135023662786420829),(176,77380587476217599253414047),(179,152464114477142015958780081212701322723377),(182,170161290305797828916345393786474832584729),(185,1116993324110045304),(186,8523702358),(192,626469297182791746172403032209),(205,1153027620096696465),(206,132506654875831),(207,1085491218207727668),(220,299612925157369157343735128081),(222,1121520016702799968),(223,1693419987928686648),(226,11327987028696014224803462441531673358065889181724),(228,1153054008711503924),(229,1417381),(230,15369347237),(231,824245601549320222),(232,8892195418227463364632),(233,1876133),(234,2793753),(236,15369281588),(237,29319587432472646057697300),(238,12282355879),(239,15503581351),(240,15503646887),(242,5030532795504688007743820351897632),(243,4726370955357657052963518199046294),(244,1044961569602306184),(245,693301736406826584179472515080),(247,562996687027806233),(248,15637815463),(249,136354878636152),(250,121510330744989),(251,96768164659336),(254,127554490237064),(256,127555161325704),(265,1139537709519003701),(266,12483674284),(274,972894631594934429),(278,130307698565256),(282,990910679573217437),(283,9150296712871999447073),(288,819742002123382847),(292,12819341489),(293,123709353959581),(296,16711868617),(298,139104932995301),(301,596757224861311692499565748422),(303,123709554925721),(305,37782658542155949306093600),(310,12953460911),(311,11879702673),(312,16174686383),(313,1153027619761135761),(314,8892344059559652221088),(316,12953460909),(317,11879686289),(318,16174686381),(321,3122248622473400868261741403772090590672715801),(322,12953460881),(323,16174817457),(324,16174686353),(325,1139547609352544413),(327,12282388532),(328,12550823988),(330,130868618302243909614698516),(331,972878135564640308),(336,2535600816102031307675343092178969),(338,1085494518219202713),(340,309517654655852341340592898077),(342,103366039732276),(343,10604044318),(344,97867541938228),(345,846774597487591476),(346,103365100077108),(348,8892375605649576943782),(349,14362337366),(350,9335174015816043831444),(359,954848891366023261),(361,1139543211977056444),(362,99136086640974748669124625),(367,12617719860),(369,1878056576125411401),(372,4612122911575734722585),(373,257522661590296898781246423072),(377,240188175608732309326825422865),(378,1080973871396167761),(379,15638241481),(380,123709488275657),(383,671105071203450965),(397,103916399468596),(398,139100905914420),(400,106115557072948),(401,106115556941876),(402,139101174472756),(403,106115557081245),(406,38387453493361539474243616),(408,139100905775156),(412,1040449724912951449),(414,9298280541413258756288),(417,139103053660317),(424,138548733771828),(426,311992928758686608703401328670),(428,106115691282591),(432,105015642783903),(434,11363487115820214427668),(436,105015575683230),(448,9150598493086072537208),(449,1121506265894813760),(458,139103321989175),(459,693272114366997164340728242193),(461,32040223973969267557728325),(464,1044958823038181577),(465,881519697280694527320983674912),(470,841870561897736548819130556441),(471,16711745608),(472,76473450434700800018800841),(477,138555176222816),(482,15436529718),(486,16711950537),(488,16107044967),(491,70126220951341723301773495),(502,38824794912303859213349429914801790344666483859524),(503,391859901187727385),(504,136905372770529),(505,136903559790678),(506,16108011632),(515,7181353014),(517,84627943571747291191779350),(518,136903963369685),(519,5608247083309310836769),(523,8322211925),(524,12214845561),(525,14631420108),(532,12987070831176628543513),(535,1085497267937902644),(541,10469826588),(543,1491065),(544,2576106205723566224386490624090137),(550,136905304703031),(551,279803768465896889575868178452),(553,131949919142000),(555,76171514123198172359172303),(556,15436283928),(557,7637744768020833730696),(558,7932924198398115086472),(562,16711139383),(566,2039863),(570,702630816807034901),(577,2271892346101135253292025345753104),(578,8302007728899263750297),(579,1753174),(582,16711352344),(584,123709689569481),(585,954848893110493205),(591,12214804534),(595,12885426231),(597,2039895),(599,136899399245848),(602,17181909221),(605,8892371093252916764838),(611,9335011883480209981461),(612,31133566511757490439618580),(621,67405584405342052332789905),(624,1022435877098930326),(639,16712081624),(641,3579091736499086163988),(642,96718677547956825695363104),(643,309519165776233375327597371445),(644,126459139055716),(646,126456052047974),(653,136349643431960),(654,16712081641),(656,4612231007312170688537),(660,4612122919274396745760),(662,1711436583985127484),(663,16711598207),(667,479138343962291096286975437379767795712031),(675,139103322218702),(677,9445872508401713111253),(678,16980582641),(679,136903425777748),(683,1153060609002873052),(687,38385793119740276307656724),(689,136904499519588),(691,1008927826794635420),(694,16175145189),(706,2555846082063747991168796903096350),(708,16107118704),(711,125906699345972),(714,138555176247420),(715,532362579718343231259455766544),(716,2031671),(720,16644489270),(727,2031798),(728,37782068079683264107937804),(729,13422764104),(731,13134568225872584286281),(737,16644489343),(742,42540427928838137373727211241558245496),(746,2435078314017396170758),(747,695754040107773738156682321940),(751,1878069770600488980),(752,15385039467770274029593),(753,240188175866946180767973294100),(756,8560320682279046381620),(761,990910129817362589),(762,136904768675993),(771,12617924660),(773,14093884491595690663998),(778,1026930674659958889),(781,72846303928332664618033257),(782,42540427933773874762235299084995108889),(784,15638257893),(785,8892402627247341117606),(787,16175145191),(789,9298113876332685008950),(790,15638257865),(792,1135023664799686749),(793,7822239228153448603702),(795,16712016101),(797,1121528813467656393),(798,16711139430),(799,16175145161),(800,16712016073),(802,25691887528330433447272470),(803,277331515718263861816842534956),(805,139102583947390),(808,9335137992517187469517),(811,13134590744420476952653),(814,126458200227924),(815,126457260007496),(825,1080994217999302828),(826,12987016787981905403921),(827,440751388853116100960460701748),(839,633898146417930431326113570884),(842,123160269267102),(844,131407076245678),(848,11611119668),(849,1531271707766267929),(855,103366375276596),(859,4706086054155751077722178166628377),(861,16644751480),(869,139100503121972),(874,103915527053364),(887,1135030266232430748),(888,140754200338648),(892,100616321007668),(895,4685909891720541372436),(896,1013428127551529110),(898,12617588788),(899,10268844169),(906,1139534415145738326),(907,100617059221556),(911,124807187562548),(918,15033229408),(919,124805576818740),(922,74961333785319406343454750),(923,38388006895682650913603616),(926,16711852233),(935,1351732),(936,1787965338030383127),(937,1044962122311188663),(942,1139516820879081524),(945,116560447201364),(946,1139542110049198132),(947,3547445),(950,15436873824),(951,3318025),(959,9445872513898734166068),(960,25994340335143131013070854),(961,1153060608666992819),(964,3449113),(967,3547417),(968,115153910974974218081640473),(971,125906028044340),(974,3547421),(977,187475122028636),(981,990910679573217349),(984,1819512527466643500),(990,990910129816936500),(991,124807187431476),(995,9445872497404247769248),(997,125906363555892),(1003,3547457),(1005,8892344059559316553780),(1011,100616455241780),(1017,14610298737421724516418),(1019,100615381483572),(1020,36573843258877928788131872),(1021,1040453574143418569),(1022,106115557154868),(1023,16711983320),(1025,3514709),(1027,16712081601),(1030,12953534641),(1033,126457260597391),(1034,684629060466475032),(1038,136904567349449),(1039,1026930674659663941),(1041,1878058225996693540),(1042,15532644956004581810249),(1043,3481957),(1045,981902929958609095),(1048,8486475169637701582998),(1050,116556286296088),(1051,125908443381812),(1053,1387144422915022873),(1054,1040455223679312073),(1056,8855121764102300934165),(1057,3481969),(1059,15348200029416728010769),(1060,9445872497404247441460),(1061,1080989263351193705),(1063,36573843402994766131363865),(1069,136905372655829),(1071,148569731631237256790002532360),(1076,72846562326919316090921136),(1082,1040437629076889750),(1084,711647912471568409),(1085,136904567349401),(1104,1085491215791693960),(1105,9445872508950931791924),(1108,548888),(1111,8892371075659052908680),(1115,126458065313876),(1118,9297870665461944557601),(1121,4464580473188065386516),(1122,9445872508950931685428),(1129,67705601845572966847881236),(1132,136903425990740),(1133,8892371075658247446664),(1139,8523368657785120694408),(1144,114360820433041),(1153,125907034677300),(1155,125908377026612),(1157,127008962437172),(1159,1013428677710028948),(1160,11363865454473401270325),(1163,53174799359225511359639995601284964372),(1165,37782510914157413711216669),(1166,3579051200253008257049),(1167,138546787024920),(1168,136904567349461),(1169,436900846605934617),(1170,136902150586440),(1173,14362140758),(1174,70126220946838673564442760),(1175,132506721747089),(1176,15504023765),(1179,116556286296119),(1180,14227923028),(1184,131948912115776),(1185,76166901860644766840438814),(1186,131956831412336),(1187,16107618416),(1188,15503720512),(1191,126458199531606),(1192,136352327786560),(1194,131954348261448),(1196,1121528813467656345),(1197,1013428127954034847),(1198,9335020892328396513439),(1200,1491011),(1207,125906363514932),(1228,127008962560183),(1235,104465886789684),(1246,8560140531148065652900),(1254,762647535879179336689557897269),(1255,14228070484),(1263,1753209),(1264,132506655146159),(1274,139104932864215),(1277,13023964321524212211785),(1283,16643981367),(1287,16644489336),(1289,96717644530288698027540505),(1298,136903559995478),(1299,16711860310),(1300,14362280022),(1301,117656267980886),(1302,37783101291044113534853193),(1304,8302007697010741805108),(1305,1117003217701371920),(1306,3416421),(1308,11053866268715675176345958703352199036535757242374),(1309,15436775508),(1311,3416445),(1313,1589839395522650204),(1318,4685909879623765975069),(1320,3383679),(1323,37783101313563760603562032),(1326,1044945627421900945),(1328,1157564209166024768),(1329,68010194902618253036880031),(1330,1139534415614607388),(1331,127555161325577),(1334,1157562001888608320),(1335,7047507517102942773384),(1338,314474552304843221312897015837),(1339,1032518163503258994000532250688),(1341,594280135008082811167705833496),(1342,3416405),(1343,103366643712052),(1344,7674624744820420255880),(1345,34155881083312061513474077),(1346,132506654728328),(1348,3514721),(1351,8560320677880999878708),(1352,968378385771470900),(1353,11363577186163292930073),(1355,1349348909755331442425043787030297733952118804),(1356,3449173),(1358,15369576624),(1361,1031445275377049757),(1362,972894628239057032),(1363,126458199482470),(1371,9445872497403912134830),(1373,824256600089026713),(1378,3416373),(1380,9445872508949925167261),(1381,314474552046588804280963293213),(1383,3136252768095167610900),(1387,2924885),(1390,102762421323924269040902169),(1393,29319845709414273399390228),(1401,13422362679),(1408,1711436584387518493),(1414,37782326356634788933599264),(1418,105565331120192),(1427,3449161),(1434,4612172460519766851664),(1435,4612122919274463854624),(1436,4612122918174146920480),(1438,14362787894),(1439,309519165776233364882236907537),(1440,136351656697976),(1443,99136086640987943144570948),(1445,563003286044024861),(1447,1139531116677685405),(1448,100065759715352),(1453,139100905914525),(1458,623994323171112632275012427829),(1464,136905372770497),(1465,136904768676053),(1466,1085491218207924381),(1469,8412616123095850721344),(1471,125356540420196),(1475,12987016787981905764384),(1477,37782916652445147639250976),(1479,131953610186864),(1481,4612194980717128228937),(1484,1153027619291390109),(1486,14647043593583743614985),(1487,1531279404817883209),(1492,574473397570256378651057291349),(1497,4612122914324849532953),(1498,126039077015523863183728732),(1499,67103315912816914783772817),(1500,208919893876828),(1502,13134644792563942072388),(1506,4612100385330992422932),(1509,8412616117598292582454),(1512,4612100396326712680473),(1513,1139547609352544449),(1515,1044961022799683748),(1518,29319587378422851043532808),(1521,11843489769653738348552),(1522,257520848017045989605989679112),(1523,34155733486841473699938324),(1526,3579082728199984250900),(1533,279804977834523939713378205728),(1535,14362787926),(1543,7379400274594278998037),(1550,139104932921537),(1552,3481929),(1563,136905372664001),(1567,314474552304843223513531080736),(1572,106390084249006641368277023),(1574,1711436585461653596),(1576,1711436585461260333),(1577,96718234826099057001496593),(1579,15033376864),(1580,14363033684),(1588,4612194980716792684617),(1589,37783101282028116576018457),(1590,1711436585461653564),(1602,140754200305877),(1609,136904298913985),(1616,562996686692261913),(1617,9445746381770133455005),(1625,8486470664937690030233),(1627,562996687027806228),(1629,9445602261084499345565),(1637,118757994471574),(1639,136905372795073),(1640,16644751446),(1645,84626873647068122326442006),(1657,9298185943824139460677),(1659,864796144500588702),(1660,1711436583582310429),(1666,77681785940487368946647176),(1670,106389641527147772022104089),(1683,9298194926832661831741),(1684,9298059818841827450941),(1688,309519165702428384634584989728),(1694,227806659411186194648897060872),(1696,140754200223957),(1701,1531274456545533971),(1708,12544222866020157857817),(1712,12987079838376621940768),(1715,3579091739247865233428),(1721,136354877923448),(1729,314474552895139031673011953689),(1730,990910129817329812),(1733,12986944723789791436832),(1736,106390084321065883868069917),(1737,36573843218329037118291988),(1738,15436071033),(1743,36573843218329037118275592),(1744,8781695141208057897161),(1746,532355325019664381411561349136),(1747,99135754568056224505602065),(1752,7932955736241568268447),(1754,96716463898127886784397343),(1755,16644882552),(1766,9150553435095270621214),(1772,1134993975838253151),(1773,309519165702428384634585186336),(1775,38388006895682649101434911),(1780,1121517267924459668),(1781,9335178533711067709628),(1783,111225787599528250737033264),(1784,12987070831177568526368),(1786,9445602263833278390417),(1789,70126220933327874010955926),(1791,1878069770600489028),(1798,138552827412601),(1799,8486204919017993150497),(1804,96716463916146683206115345),(1810,140754200223897),(1811,4612172460519766360093),(1812,12986944728737324933137),(1814,139104932864216),(1815,77380144799411771899830473),(1820,139104932995288),(1827,139104932864153),(1838,972895731307823254),(1839,1884281),(1848,309519165813126863475016474677),(1849,139104932790465),(1853,36574175444404036694376480),(1856,9335025395928627650713),(1859,279807698175895011507852148768),(1866,972895731106570390),(1867,13023838211936606199833),(1872,237502900961340),(1874,12987079838376688607257),(1876,96718234826097957221376017),(1877,96717644530285399425548319),(1878,131957436178606),(1879,1121528813937500375),(1881,8855482117502895767718),(1888,1153060607593439420),(1889,96718751334932021088870425),(1897,140754200223945),(1905,123709689569425),(1908,991299),(1909,2031683),(1922,11363577191111296720925),(1929,4612172460519766794272),(1935,4612194980716792684564),(1939,968374537145335961),(1945,12986944727637813633041),(1951,106390084249001693230407705),(1961,12986944720490987782175),(1972,7969961814378463568008),(1974,139103322169557),(1981,123709487833241),(1982,12544240880419003080729),(1987,1711436585125765173),(1993,567506885604466773),(2002,93091014645394101443600404),(2004,9335047906772287815708),(2014,14020088505352482988085),(2026,76472675441731484377055377),(2038,1013398437113085968),(2040,14362329191),(2044,12885893184),(2048,9150287705672744869909),(2051,702645113209921557),(2057,96718234826099056733061137),(2064,77380144848943670346776751),(2070,1139547059529613432),(2072,126456052047926),(2075,15436529751),(2091,126456723136576),(2092,15436611648),(2093,126458870620256),(2094,13577600837514064363600),(2097,12987016787981905371153),(2099,12214845543),(2102,96718234970215894479208465),(2106,15436791934),(2110,596757225156310956348273844374),(2127,1130507972356915350),(2128,702645111263600673),(2130,1121520015696404552),(2140,139103053717710),(2141,15436030054),(2142,299615645240548861401681559577),(2150,9150485859658302169097),(2153,819738703521325109),(2161,711654511488016417),(2162,4612231000715906424861),(2166,16912449639),(2167,126454038781976),(2169,1080973870188404841),(2175,16913186940),(2176,15385147562959034818633),(2177,138555177050236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722853 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d02031c037000d 0x270c02b80a708ba 0x14003800f09da 0x28540298a1d00c6) (w 0x15c665406393ca 0x287403180551386 0x28540078007000a 0x129202ac9e500a6)) (q (w 0x286c046845b02aa 0x13c755850504ba 0x208444a87d70342 0xb2c1a285ad01ba) (w 0xdc4ba80a702ee 0x15406880d311fa 0x1450a847b00a6 0x27944d7800f000e))) (q (q (w 0x32400340298052 0x3e50e8029001e 0x3c0038339141d 0x66c44c40079b6e) (w 0x2f743b3802b139a 0x238c56e83a5100a 0x27a486989b3138e 0xadc37188bf13ee)) (q (w 0x1b7c707400f8e62 0xa623d83a515c6 0xd740b081f1058d 0xa44bc404f81aa) (w 0x258c4b2896912d6 0x4007804f12e6 0x12d4275849309e2 0x30a007c7310de6)))) (q (q (q (w 0x238c4808add03aa 0x27a486989b3138e 0xadc37188bf13ee 0x2514014865e809f) (w 0x416c24988b70a12 0x12d427884eb0002 0xa640a540298e62 0x16941e181050aea)) (q (w 0x2d1c6d385db0cae 0x1e746108827102e 0xe94402880114fa 0x438c56e84c908f6) (w 0x26cc4e388e31202 0x27dc4f4899f1432 0x101c01488bf1406 0x1bcc301800f009e))) (q (q (w 0x42658731096a 0x4164275849309e2 0x9e401c400f8002 0xe62014cb990322) (w 0x20040b1884320ba 0x14340968ae30cf6 0xe61d2847b0146 0xe4571827310f1)) (q (w 0x43bc23d83a50146 0x3c201cc65f0052 0x224c53e80e50056 0x4b42c0817105ea) (w 0x210447d83a504e6 0xe445c895512e6 0xa445b85090dc6 0x1cc425a86f30c06))))) (q (q (q (q (w 0x415c27580010656 0x222201cc00f0002 0x1b8c16a896904e6 0xe9425e88011842) (w 0x28c30684b513b6 0x26dc4ee89e314c2 0xe44588981134a 0x3c27884eb0002)) (q (w 0x22641428df48073 0x20046108da7009f 0x12d44fb881f025a 0x271c051832b0c1a) (w 0x27a45368a191366 0xe445f8a031322 0x13c42758001001e 0x13ac2a7400f8e06))) (q (q (w 0x6245f34039800e 0x2742ea40538146 0x2b8c5f282670792 0xe9423d8e8717f6) (w 0x402990ee80ab 0x2514000865f00af 0x1c00080050072 0x1c278800120b6)) (q (w 0x26cc02989c68073 0xe445f89e91432 0x13c42758005001e 0x246c500400f800e) (w 0x11ec36f8e0f11ae 0x432f80070002 0xc4c0114039800e 0x255446e8a1702fa)))) (q (q (q (w 0x22e44c5899b140a 0x13ac45b84930072 0x8e00280070002 0x1432031c0a317cd) (w 0x18c0b888f700d2 0x1b7c033c001130a 0x427588b721de 0x8c4a280010cbe)) (q (w 0x8e0038001000a 0x26844e281890099 0x2f444d8404d915a 0x2d9402680571156) (w 0x1c27580050046 0x13c4000905b001e 0x5f448d4023800e 0x61c3738596809b))) (q (q (w 0x238c031816302e2 0x287c23d8bb3009a 0x27a450c89b3138e 0x3c01188bf1406) (w 0x13c42758001000a 0xa64698400f800e 0x2b5c5de40239bb6 0x222026c3a5097a)) (q (w 0x58c44684571026 0x418c20684dd02a2 0x2a2412e856f170e 0x19544328a57166a) (w 0x11ec2548613189a 0x27f44dd8a0113d6 0x20c202bc59b0002 0x11ec00085e30176)))))) (q (q (q (q (q (w 0x204c019811e80db 0x103426e815108ae 0xa142548e730002 0x1c636f889880df) (w 0x1bc2c981f50819 0xabc2cd843b00e2 0x1c60b8817d030e 0x27da039c0d51061)) (q (w 0x43b401180778dbe 0x1ffc739807100da 0x1b7c01e402387a2 0x1c42d68817146a) (w 0x24c262839f08f6 0x12a43ff80570046 0xf60008e731476 0x377c40b829f1045))) (q (q (w 0x25cc03988fb1d4a 0x164c037406d8dce 0x5c40c388fb1126 0x27c446e822500da) (w 0xe7c01e8a19142e 0x180c049809f098a 0x28ec2548b730046 0x39cc2cd800100ae)) (q (w 0x19c01c40238ffe 0xdac00089fd1406 0x1c00780231ce6 0x1a45bf4039800a) (w 0x43b45c9843b13ee 0x2e4c47a403d82fa 0x18c0b8803d117a 0x2c0403488dc807b)))) (q (q (q (w 0x25cc752886511f6 0x4b437188171006 0x286450b89f12202 0x8c0518039007a) (w 0x3c3ff8e73000a 0x1c0008459000e 0x16c14588d68047 0xb5c3c789970fae)) (q (w 0x20843b3879d08f6 0x44fc89fd1a1a 0x1d1c37880568073 0x27f402989bb0072) (w 0xe62cd8001130a 0xefc85c87ab168d 0x2ec5938e5d1d2a 0x11ec5c385e31032))) (q (q (w 0x1b9c464403d8952 0x14c15e876280a7 0xb5c0c4803c80a7 0x1c0c6a086df14da) (w 0x1c00289390c1a 0x11406a88c0807b 0x42e446588e31d2a 0x28ec2548de9057a)) (q (w 0xf4049809f00a6 0x3c01c847b0002 0xf60118005000e 0x207c4c8818915c5) (w 0xf405187ff0dbe 0x3c011803908f6 0xe41e88005000e 0x14003800f0046))))) (q (q (q (q (w 0x166c0078007067a 0x1c00084590046 0x183430989ea8047 0x8c1d780068073) (w 0xf62af896c8047 0x1160008e2d13b9 0x8c0228e2d0e59 0x1db2022c007001e)) (q (w 0x23da029c0011926 0x25b432a895b1b06 0xb5c4ee8a0313d6 0x13143b3891080af) (w 0x141c7de839f10ce 0x15c36f89f70caa 0x11b4029905905ae 0x12a41dd80010ffe))) (q (q (w 0x23ea029c00108b2 0x219c4ad87d71d86 0xc24371870912e6 0x2864649898b05ae) (w 0xeec02988b913c6 0x8c0078007000a 0x31a44dd4053808a 0x28c026405793d6)) (q (w 0x15c36f89c713ee 0x11641dd80010ffe 0x1140078001000a 0xfd402980070046) (w 0x1c1d780070002 0x24c659803c801f 0xc1c47b80d101f6 0x280c46b8183149a)))) (q (q (q (w 0x13e406d8001020e 0x3a048338023806e 0x1c00784a909f2 0x3a040118cb30dbe) (w 0x3c27c80010952 0x24c5f64023800e 0x23647b480fb02c6 0xdc27c852f01a6)) (q (w 0x76c471403d88f6 0x17c45fd404588ea 0x7c480817700aa 0x27dc4e383a5008a) (w 0x11ec01e8a031322 0x36c4548001000a 0x180c08b803710f6 0x1c00784f90dee))) (q (q (w 0x1c000802307ea 0x3c08b84f9067a 0x1c000876d000e 0x10342de8aa4803f) (w 0x8e01b84f9190a 0x26ec4f583a51ce1 0x207c28340398072 0xe436f89f7138e)) (q (w 0x45c00083f520b2 0x38b42cd83bb10f6 0x1400f802309f2 0x1c1d7800f000e) (w 0x43718a02801f 0x271a00fc6e7000e 0x1a011ca1f1766 0x2612007c00f04a2))))))) (q (q (q (q (q (q (w 0x25aa01cc0010dce 0x17b201ec9eb0dce 0x199c0e68201001a 0x2dc482c404584fa) (w 0x1534500404d8002 0x201c2a6898e80a7 0x4667898480ab 0x30841f6405b8a3a)) (q (w 0x4b426488010382 0x22fc4e380a3074a 0x2dcc03b86090dbe 0x1a6c14389250e76) (w 0x1f446540638a3a 0x2c0438482890ca6 0x219444080a90b6e 0x7046d38ea5104e))) (q (q (w 0x1f9440b88011006 0x2dec53b812d0992 0x18245b9897d0146 0x229c4c8898312be) (w 0x1c0c02d806312f6 0x13428e801f00aa 0x7e0028007001e 0x30dc026c4f10ed9)) (q (w 0x7c00090590002 0x14a00fc007001e 0x1b7c00089bb1766 0x8e42d854d0046) (w 0x8c000804d1c71 0x2f4428e8108809b 0x8c42d804d0776 0x3c0038005091a)))) (q (q (q (w 0x160038251003e 0x3c00284f909fd 0x1a4c1eb4005800e 0x18840f08eb30bf6) (w 0x1435d40078b9e 0x14ec0be81e4801f 0x8e0f0907c803f 0xe341368387156d)) (q (w 0xa41368326809b 0x15847ea40299732 0x6c1dc84a480a7 0x23c402881cb08b6) (w 0x844c6401b84f6 0x12ac51340519436 0x22fa002c00f000a 0x271a007c991022e))) (q (q (w 0x45c4be40558e7a 0x41e2405b915a 0x19e1f789ba80c7 0x1a63e78787122d) (w 0x28a2036c5710a51 0x2aec0f3406f8dd2 0x1c60008199019e 0x21d2039c6dd0009)) (q (w 0x4e4003407781aa 0x38a42b78148800f 0x1ee36b800480f3 0x7143f9875119b5) (w 0x3d4c73d83a30aea 0x1dc258890102e2 0x287c10989d9028a 0x11ec4cf8a1107ba))))) (q (q (q (q (w 0x213451a88570f1e 0xb6c37688551512 0x58c29b4077800a 0xa41218cbb1202) (w 0x238c7c386a504ba 0x314432a8def0e82 0x27dc03b87030a42 0x284450186eb000e)) (q (w 0x11ec0398979133e 0x2a244268a3f1432 0x1bb4429884310aa 0xb6c1ee807b21e6) (w 0x11140e24077800a 0x27dc2a583a30836 0x5142588aa30be6 0x284450f821313b2))) (q (q (w 0x213451a847b133e 0x43cc37688551512 0x14471852507ba 0x2d400d407d9432) (w 0x22640c78bb70066 0x57c75489d91202 0x1c0c18486db0542 0x39ec471856f00fa)) (q (w 0x26440c490bd1076 0x1f5c3b380770e92 0x28444bc86ed10ae 0x1ec8798a191406) (w 0xb6c03983dd0dd6 0x315c00286d9000a 0x6e0028091000a 0x287a03bc6db0009)))) (q (q (q (w 0x1f600286d71eda 0x6a03fc5550469 0x6042f5407d80fa 0xe7c40f89010b9e) (w 0x2a5c47188990382 0x3c141cb8a930972 0x271c03589490146 0x1b5c21f8e5f143e)) (q (w 0x1e3c30b801b07ba 0x213453e88570ece 0x1f400282db037e 0x287c03589908103) (w 0x6c00286d7087e 0x23bc0ae88848107 0x9c1d64089919e 0x29f42e786211332))) (q (q (w 0x3b8c5404027909a 0x2d3c013888b176e 0xcc445408b8b1a 0x3df45a7808b004e) (w 0x287c4e388e31202 0x61436b843f1cbe 0x204041817b02de 0x213453e801b00fa)) (q (w 0x3bac00282db037e 0x144ef80050dd6 0x101c3718a10804f 0x20638a897e80fb) (w 0x215a013c07d004d 0x1416d81bf01be 0x1ec03f88e280fb 0x277c25484e700fa)))))) (q (q (q (q (q (w 0x1c4bc407d800a 0x271c05f89f70dba 0x1f41ee807b1406 0x6fc426801b004e) (w 0x275a003c00505b6 0x1ac4bc401b8102 0x1b640034027872a 0x162400286db000a)) (q (w 0x1ec45f4007800a 0x1e2003c00700d7 0x26d203cc18708fa 0x1f600289b7028a) (w 0x1fe015818701dd 0x144f4814513b1 0x1ec03989788103 0x226401288da8107))) (q (q (w 0x236a03fc07f01de 0xe7c0dc8899001a 0x26440c4807f098e 0xae450f89e90136) (w 0x215c3c7819d0952 0x189c00282db0dda 0x2044ec84b103c2 0x27da03fc3dd1406)) (q (w 0x151c2ab89c70bc2 0x287c15c87331eda 0x280c31381e113b2 0x1c041807b00fe) (w 0x1416d86ed109a 0x20636e840680ff 0xf74002861b1405 0x14003807f0dae)))) (q (q (q (w 0x1e203fc0050db6 0x1e642a8a890056 0x20e4c8819d0831 0x1ec5018007000a) (w 0x22bc01988988117 0x8c376827d00f2 0x12a406a809b0c2a 0x24c44ec862707ba)) (q (w 0x2ecc03e807312f2 0x1450182db07ba 0x73435b407993d2 0x1854461407d800a) (w 0x271c01180a300fa 0x1cc4bc895b01aa 0xb6c1ee807913b2 0x1450186270612))) (q (q (w 0x271c04d8bd68047 0x2b3a03cc5cf0c4e 0x1adc0e0885f07c2 0x5b430a80790146) (w 0x24040b7899f1422 0x1a6c1ee86270046 0xc240028a0305b6 0x1ec03f80070116)) (q (w 0x250a003c0050db6 0x1b6400340238112 0xb641b24007800a 0x1c0484079800a) (w 0x162c08a4007800a 0x367a03ec41b018e 0x215c3c780eb003a 0x44c4d9401d8dda))))) (q (q (q (q (w 0x271c2b08d8480ff 0x2264ec88e31366 0x14501807f0831 0x287c01389e88117) (w 0x1c03d808a804f 0x22c7fc80048117 0x367c00e802e8117 0x21fc0298964805f)) (q (w 0x77c4bb88c911d2 0x3db44d2405383c2 0x2d44b2408d9342 0x17fc0f080531192) (w 0x14e046862d07a6 0x268c468824b1391 0x250c02989b5011f 0x8e01189b680a7))) (q (q (w 0x8c04787fb0119 0x41b401740959286 0x1bb442b87d706aa 0x28e40c487b10ede) (w 0x1d9c03c8189003a 0x1416d86ed10ae 0xd54809802e812f 0x1dbc37688570fae)) (q (w 0x1e400e8a390f62 0xb6c37688570ece 0x232017c00500e6 0x287c011808f12ba) (w 0x1bb442b89790286 0x5bc480818505b6 0x156c5314023800a 0x26cc47189e9169e)))) (q (q (q (w 0x8c03cc4b10c96 0xbc0b1816f1202 0x287c0398143012e 0xb6c376885700f6) (w 0x28c0444023800a 0x287c0a180230126 0xb6c376885700f6 0x1d243c14023800a)) (q (w 0x1a9c0f082c90ca6 0x91417d89790176 0x213c36e80eb0676 0x1bac2cd81891426) (w 0x215c3c787d70d36 0xb6c37688531086 0xbe130836b000a 0x17f453283d31391))) (q (q (w 0x3ea43c0862d1a96 0x1b4432987250a4a 0x91484f82c90d4e 0xde405d82fb0676) (w 0x1f5c075801d06f6 0x210c4268a7d0f1e 0x7840a1826110a6 0x1416d86ed10ae)) (q (w 0x14c7568094803b 0x740b1818500f2 0xbc11e869b1202 0x1cc4bc8143143e) (w 0x1416d86ed10ae 0xbe0b78db4803b 0x24c051809f0111 0x280c50f802f003a)))))))) (q (q (q (q (q (q (q (w 0x22c011826100f6 0x1c37688570fae 0x280a00ec00505b6 0x144a0807b0106) (w 0x37aa011c01d000e 0x1b244718b5b0686 0x20ec15c84bb0c46 0x1cc4bc81e10ea6)) (q (w 0x215c3b389b307a6 0x280c31382db0dda 0x287c50c89d9000a 0x74003802300f6) (w 0x1200ec0050102 0x1fc4bc40239dd2 0xbe003899100e6 0xf4c3fd84e904b5))) (q (q (w 0x1416d85d680a7 0x14946f540798146 0xa8c6b3808185f6 0x28c0c4800505b6) (w 0x12dc04083748107 0x1f0456288030f9e 0xb242b7833b0106 0x1e420580bb1bf6)) (q (w 0x1b3c02989c70146 0x212c4fb86c90da2 0x7844cc87530bfe 0x22c0c4807312f2) (w 0x8c00e860305b6 0x1c4d983d3143e 0x14e002807b1406 0x20f4248803b1259)))) (q (q (q (w 0x280c4d9805313d2 0x8c00e860300f6 0x1ec4ec401d800e 0x1436d801d0047) (w 0x14e72f8004803b 0x1e600385b30009 0x239a040c3611b61 0x2b3a041c4e90076)) (q (w 0x1f3c3088e191b4a 0x215c56280250dda 0x28c14a8fa510be 0x24040b78083138e) (w 0x70c4c88081060a 0x1d4c4fb807f0da2 0x1ec4bc81e11332 0x1e431683d300e6))) (q (q (w 0x14c002821705b6 0x8a00ec007003a 0x1400e8aa70426 0x76002801d1c1a) (w 0x56a013c0271321 0x14e27780d50326 0x26cc4f482f9138d 0x1436c801c80e7)) (q (w 0x276404189c6803b 0x280c4d9808b1766 0x1b6c03d801d000e 0x1e600286d9000a) (w 0x365203fc28710d1 0xbe002807b005e 0x1c03d807313b1 0x1ce051807700f2))))) (q (q (q (q (w 0x26cc041c2f913b1 0x1dc03d89e9000e 0x43944e3408980f2 0xbc00e80050112) (w 0x13843a9408980f6 0x191431683d30176 0x14c480816f1cbe 0x1b74277852512f2)) (q (w 0x20c4e389d9178a 0x26cc4f4808911c6 0xc2403b807300f6 0xb6c0038079005e) (w 0xfa003c01d000a 0x1c035401d81aa 0x1c152843e800f 0x8c0028589000a))) (q (q (w 0x52017c0052176 0x13cc242800709e6 0x1ec501843f000e 0x14011802f0d36) (w 0x1436d800518ae 0x34c01b80fa802b 0x25e44ec84ed015e 0x1436d800700f6)) (q (w 0x12011c0050dba 0xce421f402f93be 0x54011802f028a 0x397c00380050bde) (w 0xa3c4834005800a 0x242c5a04007800a 0x289a00acd73000a 0xb444ba40238dc2)))) (q (q (q (w 0xfe0028836805f 0x2da029c71f0bcd 0x166424f406b800a 0x1c4ba4073800e) (w 0x2484039c59900e6 0x1cc000903717fe 0x8b40294007800e 0x140ec82010456)) (q (w 0x1ce6b0828280a7 0x2ea203bc0051205 0x1e600282b50e3e 0x80203dc2d10131) (w 0x40dc51440838d72 0x17d481b88368113 0x16bc317808b8002 0x22fc5a8808d800a))) (q (q (w 0x29fa046c947011a 0x17a2047c0050636 0x42c10080b3001a 0x3600281d9011e) (w 0x12d204aca8f0569 0x9544bb409782ae 0x316204bc5af012e 0x2a7204cc007103a)) (q (w 0x32c471808f0216 0x76440e86e313b2 0x249401c80050132 0xbec03c403987ba) (w 0x25e44b38737013b 0x16bc31781d9103a 0x1c4b287030c56 0xe44af8189000a)))))) (q (q (q (q (q (w 0x16bc04683dd124a 0x1bac02f4039812e 0x27461f405f800e 0xa2453380ee813b) (w 0xbcc75088990f1e 0x344719007061a 0x36c0ec8af3013a 0x14cc16881890c5e)) (q (w 0x129a006c00500be 0x342d7862f199e 0x16bc0468039012e 0x3403185ae801b) (w 0x2a246c58072801b 0x6243e887d50f12 0x11344b9403985a2 0x1e2006c5af001a))) (q (q (w 0x17e00281d90c6e 0x1c2d786eb126d 0x1e6002809480e7 0x1cbc1cf85350059) (w 0xcc42f385ed1136 0x22ac23d80790e32 0x76431b887b096a 0x1bac20b8a29123e)) (q (w 0x28a4006881d000a 0x16bc3758073082e 0xfdc05985e8805b 0x1ba046c00503b2) (w 0x1be2d786eb103a 0x142d786370115 0x177c049872e8117 0x11ec2d68817176a)))) (q (q (q (w 0x18dc04588ab012b 0x14cc00685af03b2 0x1cc016806f000a 0x1be43d85ae805b) (w 0x140ec863700f1 0x9bc019820080e7 0x76431b80730daa 0x22c850812f000a)) (q (w 0xb62d7859b005a 0x16bc01686e7020d 0xb403788a4805b 0x16bc37580010112) (w 0x1be3a384b4805b 0xdac2cd80070c96 0x7f4123821480f3 0x23c046820100a6))) (q (q (w 0x1e2029c00503b2 0x3440e869b0046 0x105c51340238b5e 0x18d402987fe80f3) (w 0x110401c88cc8113 0x29441cf81750c16 0x1c6419887cd0bda 0x166c1a3874706ea)) (q (w 0xb440c4836b0d36 0x12d4501800505f6 0x105c0ec863700e6 0x1bac02589a900f6) (w 0x1400080071376 0x16bc4b080230dce 0x3a5a01cc00d005a 0x18cc2f68b87073e))))) (q (q (q (q (w 0x3419887191192 0x258c4b2802d0312 0x76437980730072 0x16bc31b80070046) (w 0x18ac04a404b800a 0x76431b804b12ee 0x259400681890b5e 0x8c4b1802d000e)) (q (w 0x233a011c0050072 0x11ec17d832305d2 0x271404c89a100e6 0x140038637183a) (w 0xba201cc00712fa 0xbec46888870902 0x25fc02f807714ba 0x14cc31b81d90dc2))) (q (q (w 0x12e002881d00f2 0x1a8c44c8a7d108d 0x26444ec88e314ba 0x14cc31b81d90112) (w 0x8c01c881d00f2 0x142d7800d005a 0x3401180390096 0x235a01cc5af005a)) (q (w 0xc8c23d8a0105d2 0x1b9c4c289a9183a 0x18dc01c807305f6 0x16bc00680230002) (w 0x16bc0318005005a 0x8e00282ac801b 0x1a82016c0050561 0x144d34039800a)))) (q (q (q (w 0x17e00283208097 0xad2031c0050565 0x140564073800a 0x1ee00280b880ef) (w 0xa42044c005051d 0x1418d408b800a 0x23e0028324811b 0x1aba04ac0050661)) (q (w 0x143654097800a 0x27600286d48133 0x1c1204fc0050df1 0x1418e40a3800a) (w 0x29e0028716814b 0x1cd2054c0050e5d 0x143ae40ab800a 0x2be0028764815b))) (q (q (w 0x1dfa05ac0050c0d 0x143cb40b7800a 0x2f600287bc8173 0x1f9a05fc0050f95) (w 0x143fb40c1800a 0x31600288148187 0x2122063c0050fb5 0x1445140c9800a)) (q (w 0x33600288c48197 0x19da067c0051215 0x141a840d1800a 0x376002891e81af) (w 0x162058c0050161 0x141914059800a 0x2ce00280b281bf 0x7aa072c005033d))))))) (q (q (q (q (q (q (w 0x1400140e9800a 0x3ae00281ce8007 0x1d3a076c0050f7d 0x1401840ef800a) (w 0x36600280d88063 0x25ba078c0050b1d 0x1416f40f3800a 0x3e60028a3081ef)) (q (w 0x46207fc005052d 0x142174107800a 0x43600281c88213 0x103a087c0050ff9) (w 0x145484111800a 0x421f89e4800b 0x44e373800d13ba 0x14fc1868169187d))) (q (q (w 0x45e27887fe822b 0x1ffa08cc0331141 0x26ba08dc0070a1e 0x286a08fc8ab214a) (w 0x324c45341218776 0x1e481641259176 0xfcc4ea412ba1fe 0x4be21f8a06825b)) (q (w 0x41d2098c4f304bd 0x4bc0008113022e 0x45c2d041138dc6 0x2cf4006811312d2) (w 0x1dc456400d8226 0x44e00680f3000e 0x3c9c4de856d1171 0x7740898417007e)))) (q (q (q (w 0x74c04480dd014a 0x26f201fc00d01e2 0x4be2b680a503ba 0x22400389c1138a) (w 0x4ce00680f103a6 0x22450a812f1435 0x4be00680f103a6 0x4de00680cf1cbd)) (q (w 0x12c06a8dd91245 0x2384022821505ce 0x29404e8a1713ce 0x45c31b89bd03ba) (w 0x74c0448137025e 0x4cc01f800d01e2 0xfc09b812a807f 0x3201fc0070266))) (q (q (w 0x2fe0948045817e 0x114062ccb70189 0x3407980930226 0x1c51d4113807e) (w 0x59a094c00d019e 0x4041bb80e9173a 0x16140a0813f0206 0x109428c87f3002a)) (q (w 0x10a46f881230892 0x1f3c3c388170f3a 0x14cc2ef85b11d42 0xbec4ce89e511be) (w 0x44c01880f30126 0x101c09b803f0252 0x77404e82b70996 0x2240e9856d137a))))) (q (q (q (q (w 0x422074c00d01e2 0x1bcc00b80090106 0x3cc0e9856d01d2 0x1bc50a4083801a) (w 0xfc381836b0106 0x5450e406f826e 0x5609b806f022e 0x1be00680cf03e5)) (q (w 0x109454c839b1ab1 0x11242b985b110c2 0x2cdc20388d10e12 0x174c37f85331672) (w 0x24c07882fb056e 0x44c006803101e6 0x234c01f80150252 0x46c1ee80f30126))) (q (q (w 0x26f40ee809d01b6 0x4a409b801500de 0x2240e9803f0226 0x20e00680f10ada) (w 0x1c34074c2270c8d 0x15dc79f8865084a 0x140c2d888171006 0x238c2ef811d00da)) (q (w 0x267c4f489d9059e 0x26f40ee809d0106 0x22400385d30ada 0x24c07882fb03a6) (w 0xfc006803101e6 0x20e0898129002a 0x1c342d8842301d1 0x15dc79f886511ba)))) (q (q (q (w 0x140c40b880300a6 0x1b43ff86370236 0x274c09a85df023a 0x20c4f1899b142a) (w 0x3c417d80070ba6 0x3401880f30126 0x4a408980db0e06 0x14e00a8137007e)) (q (w 0x1b600680890171 0x5609b801500dd 0xfc40598cb711b9 0xfc0948053002a) (w 0x5600680f30126 0x1b44538ca11195 0x3c417d810f008a 0xfc0948015001a))) (q (q (w 0xfe00389ce802b 0x26f40ee80a50e8d 0x270c029c6370de6 0x74c0448007007e) (w 0xdac00a869b01e2 0x24537403f801a 0x1be0ee80a70582 0x22409b8a1b014a)) (q (w 0x3407980f103a6 0x28741a68dcc8107 0x97412483770586 0xbdc33a8a330402) (w 0x177c00f87cf102e 0x4dc4f288df0a6a 0x74c0448083017e 0x3cc04980f105f6)))))) (q (q (q (q (q (w 0x340368031002a 0x74c0448053007e 0xdac00a869b01e2 0x37341614015801a) (w 0x36da00fc33b069a 0x33c00a8117026e 0x1c32e4015801a 0xfe00a800d019e)) (q (w 0x33c0038e5f0255 0x14e01f8015001a 0x34067813703e5 0x24c0624083802a) (w 0x114029803f01e6 0x1b94495403f801a 0x4b403388d680a7 0x1bac036803f00a6))) (q (q (w 0x33c00380150106 0x2240374015801a 0x294650898e807f 0x229c4be88cb007e) (w 0x1c087804500da 0x3c417d80f303a6 0xb2003c015001a 0x270c006c07b01de)) (q (w 0x562e180890dae 0x4a022c0890019 0x1dc07a40138a6a 0x3ea029c707032a) (w 0x34c27b804300ee 0xb0c01c83608087 0x225201cc08901aa 0x237c1b3801300a6)))) (q (q (q (w 0x3dc4d7809d05ce 0x34c4f9898d0086 0x1c45d80d9000a 0x189c6d089ae8027) (w 0x27fc0768a15173e 0x24c17d865514fa 0x3c4c40b86df0cf2 0x14cc1968d67166e)) (q (w 0x286c1a685811892 0xc401c809911fa 0x7a021c00713e6 0x5cc060401f8112) (w 0x160447e805381aa 0x4c02188df1246 0x170c36b898d13ca 0x1ca009ccd1002a))) (q (q (w 0x43c05a401581de 0x22405a40438112 0x52036c08f00cf 0x22c05a40158166) (w 0x1e8c6ac406f811e 0x20e29d83a70cb6 0x1b5c371804312e9 0x3bc49740138026)) (q (w 0x14742fa84ae8117 0x2fe00385088173 0x27e05980ef013d 0x1f946d3808b10fd) (w 0x258c5e586091bfe 0x2fc4bb896512da 0x13d405c809f0dc6 0x14740008b730dee))))) (q (q (q (q (w 0x1bac51580070026 0x7bc46a408b8026 0x233205cc0071372 0x2d2c2d388cf13f6) (w 0xcec03a83768183 0x20c02584830fae 0x35417485b11d42 0x258c6948c0f119a)) (q (w 0x1d6088899311da 0x235c041c7910e11 0x153c03a86df1a4e 0x3042c085730afa) (w 0x408884af0172 0x1d620384f50c62 0x7044328bb9012d 0x28456e84c91006))) (q (q (w 0x229c1c1895f1196 0x1d44c1898512fa 0x18c427a86e30b2a 0x45b985f50dee) (w 0x22c009851d0d36 0x22e0098a27000e 0x25944b68bcb01c5 0x350476986e30c56)) (q (w 0x28ac0038001013e 0x28422740978dd6 0x33cc4d888e1142e 0x30600380dd138a) (w 0x197c02bc6df00ad 0x18c400080c100ea 0x1bd482b80070dc6 0x46a08e251da6)))) (q (q (q (w 0x22c3a38a2b012e 0x20a03ac0130dd6 0x416a041c30d0a7e 0x1d6009800100ea) (w 0x22e022852f0025 0x14ba04bc0070ac5 0x26ea060c013013e 0x26a44fe88d71506)) (q (w 0x153412880010dbe 0x1d4513808b012e 0x482b80c10026 0x4c000905b0026) (w 0x1034377815080eb 0x440389448117 0x383c32a8e26812f 0x1b7c4f58a0111ae))) (q (q (w 0xc000808b0ade 0x4c03a809704a2 0x16a045c0070182 0xc1b580dd14f6) (w 0x2474470405b800e 0x15c00389c519e6 0x18c432f847b00b6 0x94400080c10116)) (q (w 0x4c03a8097100e 0x4c000905b000e 0x1b340e0802280af 0xf6202dc61d0992) (w 0x1b4c05b84e50ace 0x53c0e580230d9a 0xe441cc8359029a 0x4014806f101a))))))))) (q (q (q (q (q (q (q (w 0x2f4c398808f04a2 0x15c036852e8053 0x4c51280750026 0x15e06980c28027) (w 0x38ba009c6e10025 0x13bc24e863f0092 0x151c06540498e66 0x11c024810b0b16)) (q (w 0x1b5c0ac89f2808f 0x1c4f880131396 0x122c81040498dc2 0x29439985470e3a) (w 0x2bc07781f680df 0x16d433486c3006e 0x1bc04281530702 0x1ccc07b80a504e2))) (q (q (w 0x37427989f5142a 0x149405e40758026 0x5a44e18085987e 0x23f446f8115061a) (w 0x22e0098f7b0262 0xc340b480851381 0xdc07c88dd022a 0x13cc045815911f6)) (q (w 0x20d2042c0131ef6 0x237c02280311596 0x3dec09888fd12ea 0x1dc02b408b8026) (w 0x22c0ac897300af 0x1d603a8013010a 0x1be052827700dd 0x1d445c81591175)))) (q (q (q (w 0x1d600986d71452 0x1de24e863f00fd 0x17e02f83690721 0xc4c589591319) (w 0x121c36b812500ff 0x7203ac01300ea 0x774052401d8ca2 0x41c07580670102)) (q (w 0x1ccc02340818112 0x3bc0468072808f 0x10605980410216 0x186277862500c1) (w 0x2164be804512bd 0x10600984ef0081 0x6ac06f82751945 0x11a045c2870e7e))) (q (q (w 0xe041d840478c7e 0x1ccc2ad80951592 0xe943478d72811b 0x19c02280a51386) (w 0x27d402389af12ea 0x166c09087330092 0x29c06640478026 0x25639987010a8e)) (q (w 0xfec00c801700c5 0x49c24e82d31056 0xe0200bc73309de 0x5c03783b109b6) (w 0x2340da8095006a 0x18ec277849d0b9a 0x2242cd81210e66 0x5c2c6801c802f))))) (q (q (q (q (w 0x48431d84ef12ea 0x48431d80210b36 0x1b8c02340178b36 0x2c4de40198dae) (w 0x27fc0528a8503c2 0x26bc044860900ce 0x3abc371801712ea 0x48451480190c06)) (q (w 0x36c02480130b36 0x34f2005c6d700ea 0x2f8c0534017874a 0x433417d809d06ea) (w 0x2cc077811900e6 0x22c4c68041003e 0x2dd44c682370026 0x25d403a80db0026))) (q (q (w 0x1a6200cc6d70dc6 0xe84087807701fa 0x4c39f80610c7e 0x270c29f8a75131a) (w 0x237c0b2801305f2 0x4c0438a74803b 0x400429f80168043 0x5e46f80db1386)) (q (w 0x243c1c3854500f9 0x139c05a807b00b2 0x6cc86680170952 0x844c6873f018e) (w 0x237c0b2801d135e 0x25d447e80890032 0x1b5c03a80490026 0x1c371800b0e06)))) (q (q (q (w 0x25d200bc01302b2 0x7c58640198072 0x6446f830d0a7e 0x256c4c689c30062) (w 0x4c09d89750156 0x4c371801702b2 0x192005c00b0dae 0x1b5c4ea80178e72)) (q (w 0x114a005c0130016 0x35ca005c00b0dae 0x2a4039809d13c2 0x4c407080ef0166) (w 0x22c4a880130116 0x33dc07b40198026 0x22ea002c00501b2 0xdac2e1800503a2))) (q (q (w 0x8603f88ba803b 0x82002c0030009 0x76009801d0dae 0x3bc016800903ed) (w 0x19c052827103ba 0x35ca004c0890242 0x2a6456e89af00c2 0xc3429f870910c2)) (q (w 0x237c4c680451386 0x26009859b0012 0x2d04004873f0219 0x12400c801d0dae) (w 0x25d2004c0130016 0x22ec4c682d100a6 0x247bd80e50dae 0x2666880130016)))))) (q (q (q (q (q (w 0x240008159129d 0x341405e40098026 0x145c740198162 0x2400989d31ef6) (w 0x237404189c0803b 0xb444b9809f008a 0x26b44c5801d1172 0x27d41288c932206)) (q (w 0x244e986d7142a 0x1b8402480130016 0x2e16e802e8013 0x764c680031175) (w 0x146c2e180570575 0xbe003803c8043 0x235a01ac6df1a4d 0x1b7c5c588f702d2))) (q (q (w 0x9040048655006a 0x3dec01b80f9005e 0x13c400089f501ae 0x4c01086eb1452) (w 0xbe010800121de 0x1bdc04480710009 0xbc877801309e2 0x8400086eb1452)) (q (w 0xdac07088ba8043 0x170c7bd8004805f 0x842438013005e 0x218441289ba800b) (w 0x195401a8c6d0dbe 0xdc00c80bf0012 0x440c37a80010262 0x13c437b860313ea)))) (q (q (q (w 0x1bac08f90ef0026 0x121c00282510002 0xbec76140058026 0x170c00280670102) (w 0x4c2cd86d70242 0x3bc0128a6e8033 0x29c16080bb01ce 0x270c05288df03ba)) (q (w 0x22402280670132 0x48400c87d10f12 0x14009859b0dae 0x5446f40198b86) (w 0x2e2c00ac2fb061a 0x27cc32a8031003e 0x6436b80070012 0x27d488140198b86))) (q (q (w 0x62012c0130043 0x28fc034402f8a5e 0x23541868cf90142 0x1c01880891372) (w 0x1c0c01a8b8a8073 0x23ba01ac0090caa 0x35446088ed18d6 0xd419d834d0096)) (q (w 0x11404f82510072 0xc401280010012 0xaec0028019005e 0x3bc01f802c8033) (w 0x2c0448067014a 0x4c2cd812113ea 0x6416e8a2905ba 0xcc0fb4025800a))))) (q (q (q (q (w 0xddc629825d112a 0x5463688670fae 0x1b7c4ff81e101de 0x2c00f89f30062) (w 0x2e00382dd0012 0x26a44dd8c6b11ad 0x11404f80b90dbe 0x2c00082512062)) (q (w 0x9451582d10012 0x16002801905ba 0x1400986d700a1 0x4c002801b0042) (w 0x14008801c8017 0x27cc64989828023 0x1458a4015800e 0x6464985c28033))) (q (q (w 0x31ac46540198026 0x214128809f12f6 0x5415b8009131a 0x1400880430026) (w 0xaec00580190dae 0x260778a6e800b 0x2872002c6e10009 0x280a005c0050db2)) (q (w 0x2407b4011800a 0xb141608091006e 0x26044801103c2 0x3bc0fe89bd0145) (w 0x4e31381e10112 0x3bc04982fb00e5 0xb740188d930ff2 0xb0419d884b0176)))) (q (q (q (w 0x2240f082c50026 0x16bc00580090022 0x1450e8007000a 0x25e400284650013) (w 0x3bc0f4400b800a 0x9447f840118002 0x240008a031366 0xbfc0684013800a)) (q (w 0x271a00ac6550112 0x2c006c089001a 0x14b42c24019800a 0x200c3ce8865020a) (w 0xc3456e82a91d42 0x17d44719007117e 0x169c37289d9013e 0x37fc17588171e66))) (q (q (w 0x153450f815f04c6 0x2c0188a190a3a 0x207c4cf8a110962 0x280c304801907ba) (w 0x4c4fb80090002 0x238a00dc007000a 0x6c541801d813e 0x64009800b13ee)) (q (w 0x22009c007000a 0x5c004401b879a 0x2cfc7f680fe802f 0x2c72380d70a16) (w 0x27dc00480011406 0x6400d881f1366 0x4c4f480171432 0x1e200fc007000a))))))) (q (q (q (q (q (w 0x640098009037a 0x24635801c8013 0x5c50c801f117e 0x27dc4f4801b1366) (w 0x1400c80130016 0x342d74009800e 0x24c78f400b800a 0x1cc50f815f001b)) (q (w 0x27dc077810f015a 0x264400584b10b5e 0x4e00380050012 0x5e50c819d1cbd) (w 0x244c88a1d0026 0x1ca009c0050b5e 0x14fc08780ef001a 0x1cc05988e3002e))) (q (q (w 0x4c01380ef021e 0x28744fb85af0016 0x1c00280091322 0x1400489908017) (w 0x1402a800a801b 0x190401d80108027 0x1e47c980150016 0x27dc4f489d90026)) (q (w 0xf7412889250c7a 0x1c002800d0016 0x34403800a8023 0x12fc36680b68027) (w 0x23c03980231ce6 0x2c0048a6d143e 0x1404d89c7001a 0x14ec5218d90802b)))) (q (q (q (w 0x27dc0098a19002a 0x26c03588e302fa 0x24007800d138e 0x5600380050016) (w 0xac51a869500b9 0x17c44c85b70ce6 0x1340d386530126 0x1f1c39380c91d82)) (q (w 0x23c536881f0c12 0x287c014890102e2 0x28645168079001a 0x27dc0008a030026) (w 0x3c00889b3002a 0x1c4f4800b0012 0xb540274017800a 0x5c29282e30fca))) (q (q (w 0x29b440f8609001e 0x28b450f808f0012 0x280c00a80131432 0x26cc4f4800b0002) (w 0x1400689f70022 0xb3c02d4017800e 0x3c00188e3200e 0x450189f70012)) (q (w 0x23c00a84b10016 0xe0038005001a 0x287c001806d002d 0x4c50c8a2d14da) (w 0x280c4f489b3002a 0x2c000800913ee 0x1c0028011001a 0xc64990748007))))) (w 0x140058001001a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h20 h44 h58 h59 h64 h66 h92 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have good : Claims4 f s2722853 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3712,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1041 u92 92),Z4152,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1869,(R Z2646 u123 123)⟩,⟨⟨Z389,Z3903,Z389,Z389⟩,Z1223,Z2031,Z2814⟩,⟨⟨Z619,(R Z3980 u127 127),Z619,Z619⟩,Z1506,Z2263,(R Z3155 u127 127)⟩,⟨⟨Z792,Z4070,Z792,Z792⟩,Z1640,Z2392,Z3427⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),(R u37 Z1907 37),Z2677⟩,⟨⟨Z472,(R Z3922 u20 20),Z472,Z472⟩,(R (R Z1310 u25 25) u58 58),Z2056,Z2872⟩,⟨⟨Z692,Z4013,Z692,Z692⟩,Z1537,(R u101 Z2322 101),(R Z3206 u122 122)⟩,⟨⟨Z814,Z4103,Z814,Z814⟩,Z1723,Z2450,Z3467⟩⟩,⟨⟨⟨Z186,Z3828,Z186,Z186⟩,(R u21 Z1132 21),(R u101 Z1941 101),Z2693⟩,⟨⟨Z517,Z3940,Z517,Z517⟩,(R (R Z1389 u92 92) u123 123),(R Z2164 u122 122),Z2908⟩,⟨⟨Z740,(R Z4032 u20 20),Z740,Z740⟩,Z1557,Z2353,(R Z3311 u127 127)⟩,⟨⟨Z883,Z4120,Z883,Z883⟩,Z1770,Z2480,Z3569⟩⟩,⟨⟨⟨Z300,Z3876,Z300,Z300⟩,Z1191,(R u101 Z1997 101),Z2778⟩,⟨⟨Z577,Z3959,Z577,Z577⟩,(R Z1419 u20 20),(R Z2220 u123 123),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z776,Z4051,Z776,Z776⟩,Z1591,Z2374,Z3333⟩,⟨⟨Z971,Z4136,Z971,Z971⟩,Z1834,(R Z2567 u58 58),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3742,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u21 Z1052 21),Z4156,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u37 Z1879 37),Z2650⟩,⟨⟨Z403,Z3909,Z403,Z403⟩,Z1227,Z2044,Z2826⟩,⟨⟨(R Z643 u5 5),Z3987,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1513,Z2267,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z796,Z4074,Z796,Z796⟩,Z1647,Z2412,Z3434⟩⟩,⟨⟨⟨Z150,Z3782,Z150,Z150⟩,(R u85 Z1103 85),(R u37 Z1911 37),Z2681⟩,⟨⟨Z497,Z3926,Z497,Z497⟩,(R Z1314 u58 58),(R u121 Z2093 121),(R Z2883 u64 64)⟩,⟨⟨Z700,(R Z4019 u20 20),Z700,Z700⟩,Z1541,Z2332,Z3231⟩,⟨⟨Z818,Z4107,Z818,Z818⟩,(R Z1735 u2 2),(R Z2459 u64 64),Z3517⟩⟩,⟨⟨⟨Z262,Z3832,Z262,Z262⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z521,Z3945,Z521,Z521⟩,(R Z1393 u123 123),(R Z2169 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z751,Z4038,Z751,Z751⟩,Z1561,Z2359,(R Z3315 u127 127)⟩,⟨⟨Z920,Z4124,Z920,Z920⟩,Z1775,Z2485,Z3610⟩⟩,⟨⟨⟨Z336,Z3880,Z336,Z336⟩,(R Z1203 u20 20),Z2011,Z2793⟩,⟨⟨(R Z587 u44 44),Z3965,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1478 85),Z2251,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z780,Z4056,Z780,Z780⟩,(R Z1605 u127 127),Z2378,Z3341⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z4140 u127 127),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R Z1842 u44 44),(R Z2591 u122 122),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3752,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u85 Z1066 85),(R Z4160 u127 127),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1889 101),Z2658⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3913,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u121 Z1268 121),Z2048,Z2842⟩,⟨⟨Z660,Z3997,Z660,Z660⟩,Z1518,Z2275,Z3187⟩,⟨⟨Z806,(R Z4078 u127 127),Z806,Z806⟩,(R Z1654 u92 92),Z2421,Z3445⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3816,(R u66 Z178 66),(R u66 Z178 66)⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2685⟩,⟨⟨Z501,Z3931,Z501,Z501⟩,(R (R Z1338 u92 92) u122 122),Z2117,Z2893⟩,⟨⟨Z719,(R Z4024 u20 20),Z719,Z719⟩,Z1545,Z2340,Z3303⟩,⟨⟨Z822,Z4112,Z822,Z822⟩,Z1752,Z2466,Z3524⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3861,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z545,Z3951,Z545,Z545⟩,Z1400,Z2198,(R u121 Z2943 121)⟩,⟨⟨Z761,Z4042,Z761,Z761⟩,Z1572,Z2366,Z3321⟩,⟨⟨Z924,Z4128,Z924,Z924⟩,Z1797,(R (R Z2537 u81 81) u97 97),Z3616⟩⟩,⟨⟨⟨Z363,Z3885,Z363,Z363⟩,Z1215,Z2020,Z2799⟩,⟨⟨Z598,Z3971,Z598,Z598⟩,(R u85 Z1487 85),Z2255,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z784,Z4060,Z784,Z784⟩,Z1627,Z2383,Z3359⟩,⟨⟨Z1022,Z4144,Z1022,Z1022⟩,Z1852,(R u59 Z2611 59),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3760,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u21 Z1077 21),(R Z4164 u127 127),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1901 101),(R Z2672 u20 20)⟩,⟨⟨Z463,(R Z3917 u127 127),Z463,Z463⟩,Z1299,Z2052,(R Z2858 u127 127)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4005,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1530,(R u37 Z2291 37),Z3199⟩,⟨⟨Z810,Z4091,Z810,Z810⟩,(R Z1658 u92 92),(R Z2434 u127 127),Z3454⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3824,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u85 Z1112 85),(R u101 Z1936 101),Z2689⟩,⟨⟨(R u66 Z505 66),Z3936,(R u66 Z505 66),(R u66 Z505 66)⟩,Z1378,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2900⟩,⟨⟨Z723,(R Z4028 u20 20),Z723,Z723⟩,Z1550,Z2344,Z3307⟩,⟨⟨Z826,Z4116,Z826,Z826⟩,(R u66 Z1756 66),Z2473,Z3547⟩⟩,⟨⟨⟨Z289,Z3866,Z289,Z289⟩,(R u85 Z1171 85),(R u101 Z1987 101),Z2768⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3955,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1407,Z2205,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z772,Z4047,Z772,Z772⟩,Z1582,Z2370,Z3326⟩,⟨⟨(R u66 Z929 66),(R Z4132 u127 127),(R u66 Z929 66),(R u66 Z929 66)⟩,(R (R Z1814 u67 67) u97 97),Z2560,Z3620⟩⟩,⟨⟨⟨Z375,Z3897,Z375,Z375⟩,Z1219,Z2026,Z2806⟩,⟨⟨(R Z614 u92 92),Z3975,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1496,Z2259,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z788,(R Z4064 u127 127),Z788,Z788⟩,(R Z1631 u64 64),Z2388,Z3395⟩,⟨⟨(R Z1037 u92 92),Z4148,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1865,(R Z2641 u123 123),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1044 21),(R Z4153 u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1870,Z2647⟩,⟨⟨Z400,Z3906,Z400,Z400⟩,Z1224,Z2034,Z2815⟩,⟨⟨Z621,(R Z3981 u20 20),Z621,Z621⟩,Z1507,Z2264,Z3158⟩,⟨⟨Z793,Z4071,Z793,Z793⟩,Z1641,Z2402,Z3428⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3776,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),(R u37 Z1908 37),Z2678⟩,⟨⟨Z475,Z3923,Z475,Z475⟩,(R (R Z1311 u25 25) u58 58),Z2057,Z2875⟩,⟨⟨Z694,(R Z4015 u127 127),Z694,Z694⟩,Z1538,Z2325,(R Z3207 u122 122)⟩,⟨⟨Z815,Z4104,Z815,Z815⟩,Z1724,(R (R Z2456 u44 44) u64 64),Z3488⟩⟩,⟨⟨⟨Z187,Z3829,Z187,Z187⟩,(R u21 Z1133 21),Z1957,Z2694⟩,⟨⟨Z518,Z3941,Z518,Z518⟩,(R (R Z1390 u92 92) u123 123),(R Z2166 u122 122),Z2909⟩,⟨⟨Z747,(R (R Z4033 u20 20) u127 127),Z747,Z747⟩,Z1558,Z2354,(R Z3312 u127 127)⟩,⟨⟨Z901,Z4121,Z901,Z901⟩,Z1771,Z2482,Z3570⟩⟩,⟨⟨⟨Z308,Z3877,Z308,Z308⟩,Z1196,(R u101 Z1998 101),Z2790⟩,⟨⟨Z579,(R Z3960 u127 127),Z579,Z579⟩,(R Z1420 u20 20),(R Z2221 u123 123),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z777,Z4053,Z777,Z777⟩,Z1596,Z2375,Z3335⟩,⟨⟨Z980,Z4137,Z980,Z980⟩,Z1837,Z2586,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3746,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4157,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1880 37),Z2652⟩,⟨⟨Z404,Z3910,Z404,Z404⟩,Z1230,Z2045,Z2829⟩,⟨⟨(R Z644 u5 5),Z3989,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1515,Z2268,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z797,Z4075,Z797,Z797⟩,Z1648,Z2413,Z3436⟩⟩,⟨⟨⟨Z159,Z3783,Z159,Z159⟩,(R u85 Z1104 85),(R u37 Z1912 37),Z2682⟩,⟨⟨Z498,Z3928,Z498,Z498⟩,Z1331,(R u121 Z2096 121),(R Z2884 u64 64)⟩,⟨⟨Z712,(R Z4020 u20 20),Z712,Z712⟩,Z1542,Z2333,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z819,Z4108,Z819,Z819⟩,Z1749,(R (R Z2460 u44 44) u64 64),Z3519⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3854,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u85 Z1158 85),(R u37 Z1961 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z522,Z3946,Z522,Z522⟩,Z1395,Z2170,(R u121 Z2940 121)⟩,⟨⟨Z752,Z4039,Z752,Z752⟩,Z1562,Z2361,Z3317⟩,⟨⟨(R u66 Z921 66),Z4125,(R u66 Z921 66),(R u66 Z921 66)⟩,Z1788,Z2486,Z3613⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3881,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1205 u20 20),Z2016,Z2794⟩,⟨⟨(R Z588 u44 44),Z3966,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u85 Z1481 85),Z2252,Z3052⟩,⟨⟨Z781,Z4057,Z781,Z781⟩,Z1606,Z2379,Z3351⟩,⟨⟨Z1016,Z4141,Z1016,Z1016⟩,(R Z1843 u44 44),(R Z2592 u122 122),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3756,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u85 Z1073 85),(R Z4161 u127 127),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1891 101),Z2659⟩,⟨⟨Z459,Z3914,Z459,Z459⟩,(R u121 Z1274 121),Z2049,Z2851⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3999,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1519,Z2276,Z3188⟩,⟨⟨Z807,Z4079,Z807,Z807⟩,(R Z1655 u92 92),Z2426,Z3446⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3817,(R u66 Z179 66),(R u66 Z179 66)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2686⟩,⟨⟨(R u66 Z502 66),Z3932,(R u66 Z502 66),(R u66 Z502 66)⟩,(R Z1339 u122 122),Z2135,Z2894⟩,⟨⟨Z720,(R Z4025 u20 20),Z720,Z720⟩,Z1546,Z2341,Z3304⟩,⟨⟨Z823,(R Z4113 u127 127),Z823,Z823⟩,(R u66 Z1753 66),Z2468,Z3525⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3862,(R u66 Z286 66),(R u66 Z286 66)⟩,(R u85 Z1168 85),(R u37 Z1972 37),Z2753⟩,⟨⟨Z548,Z3952,Z548,Z548⟩,Z1401,Z2200,(R u121 Z2944 121)⟩,⟨⟨Z762,Z4043,Z762,Z762⟩,Z1573,Z2367,Z3322⟩,⟨⟨(R u66 Z925 66),Z4129,(R u66 Z925 66),(R u66 Z925 66)⟩,Z1799,Z2541,Z3617⟩⟩,⟨⟨⟨Z365,Z3886,Z365,Z365⟩,Z1216,Z2022,Z2802⟩,⟨⟨Z600,Z3972,Z600,Z600⟩,(R u85 Z1488 85),Z2256,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z785,Z4061,Z785,Z785⟩,(R Z1628 u64 64),Z2385,Z3372⟩,⟨⟨Z1025,Z4145,Z1025,Z1025⟩,Z1853,Z2630,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3761,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u21 Z1078 21),Z4165,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2674⟩,⟨⟨Z465,Z3918,Z465,Z465⟩,Z1300,Z2053,Z2859⟩,⟨⟨Z671,Z4006,Z671,Z671⟩,Z1532,(R u101 Z2304 101),Z3200⟩,⟨⟨Z811,Z4095,Z811,Z811⟩,(R u37 (R u1 Z1666 1) 37),Z2435,Z3456⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3825,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1128,(R u101 Z1937 101),Z2690⟩,⟨⟨Z512,Z3937,Z512,Z512⟩,Z1379,(R (R Z2142 u41 41) u58 58),Z2902⟩,⟨⟨Z724,(R Z4029 u20 20),Z724,Z724⟩,Z1553,Z2345,Z3308⟩,⟨⟨Z827,Z4117,Z827,Z827⟩,(R u66 Z1757 66),Z2474,Z3564⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3868,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1180,(R u101 Z1988 101),Z2770⟩,⟨⟨Z565,Z3956,Z565,Z565⟩,Z1410,Z2214,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z773,Z4048,Z773,Z773⟩,Z1584,Z2371,Z3327⟩,⟨⟨(R Z931 u81 81),Z4133,(R Z931 u81 81),(R Z931 u81 81)⟩,(R (R Z1817 u67 67) u97 97),(R (R Z2562 u49 49) u58 58),Z3635⟩⟩,⟨⟨⟨Z378,(R Z3900 u20 20),Z378,Z378⟩,Z1220,Z2028,Z2811⟩,⟨⟨(R Z615 u92 92),Z3977,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1500,Z2260,(R u121 Z3137 121)⟩,⟨⟨Z789,Z4067,Z789,Z789⟩,(R Z1632 u64 64),Z2389,Z3399⟩,⟨⟨Z1038,Z4149,Z1038,Z1038⟩,Z1866,(R Z2642 u123 123),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3715,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u21 Z1046 21),Z4154,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1873 37),Z2648⟩,⟨⟨Z401,Z3907,Z401,Z401⟩,Z1225,Z2042,Z2823⟩,⟨⟨Z622,Z3983,Z622,Z622⟩,Z1511,Z2265,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z794,Z4072,Z794,Z794⟩,Z1642,Z2408,Z3432⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,(R u21 Z1085 21),(R u37 Z1909 37),Z2679⟩,⟨⟨Z478,Z3924,Z478,Z478⟩,(R (R Z1312 u25 25) u58 58),Z2058,(R Z2880 u64 64)⟩,⟨⟨Z697,(R Z4017 u20 20),Z697,Z697⟩,Z1539,Z2329,(R Z3209 u122 122)⟩,⟨⟨Z816,Z4105,Z816,Z816⟩,Z1726,(R Z2457 u44 44),Z3491⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,(R u21 Z1144 21),Z1958,Z2699⟩,⟨⟨Z519,(R Z3943 u20 20),Z519,Z519⟩,(R (R Z1391 u92 92) u123 123),(R Z2167 u122 122),Z2910⟩,⟨⟨Z748,Z4034,Z748,Z748⟩,Z1559,Z2356,(R Z3313 u127 127)⟩,⟨⟨(R (R Z904 u2 2) u20 20),Z4122,(R (R Z904 u2 2) u20 20),(R (R Z904 u2 2) u20 20)⟩,Z1773,Z2483,Z3582⟩⟩,⟨⟨⟨Z334,Z3878,Z334,Z334⟩,Z1197,(R u101 Z2000 101),Z2791⟩,⟨⟨Z582,(R Z3963 u20 20),Z582,Z582⟩,(R u21 Z1461 21),(R Z2222 u123 123),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z778,Z4054,Z778,Z778⟩,(R Z1601 u127 127),Z2376,Z3337⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4138,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R Z1839 u44 44),(R Z2588 u122 122),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3747,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u85 Z1060 85),Z4158,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1885 37),Z2653⟩,⟨⟨Z405,Z3911,Z405,Z405⟩,Z1232,Z2046,Z2838⟩,⟨⟨Z647,Z3993,Z647,Z647⟩,Z1516,Z2269,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z804,Z4076,Z804,Z804⟩,Z1652,Z2415,Z3437⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z3800,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z2683⟩,⟨⟨(R u66 Z499 66),Z3929,(R u66 Z499 66),(R u66 Z499 66)⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2102 121),(R Z2885 u64 64)⟩,⟨⟨Z713,(R Z4022 u20 20),Z713,Z713⟩,Z1543,Z2335,Z3301⟩,⟨⟨Z820,Z4110,Z820,Z820⟩,Z1750,(R (R Z2461 u44 44) u64 64),Z3521⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3859,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u85 Z1159 85),(R u37 Z1962 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z538,Z3949,Z538,Z538⟩,Z1397,(R u59 Z2189 59),(R u121 Z2941 121)⟩,⟨⟨Z756,Z4040,Z756,Z756⟩,Z1563,Z2362,Z3318⟩,⟨⟨Z922,Z4126,Z922,Z922⟩,Z1791,Z2487,Z3614⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3882,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1213,Z2017,Z2796⟩,⟨⟨(R Z590 u44 44),Z3969,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u85 Z1482 85),Z2253,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z782,Z4058,Z782,Z782⟩,Z1612,Z2381,Z3352⟩,⟨⟨Z1019,Z4142,Z1019,Z1019⟩,(R Z1844 u44 44),(R Z2593 u122 122),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3758,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z4162,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R u101 Z1895 101),Z2661⟩,⟨⟨Z460,Z3915,Z460,Z460⟩,(R (R Z1282 u73 73) u81 81),Z2050,(R Z2853 u127 127)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4001,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1527,(R u37 Z2278 37),Z3192⟩,⟨⟨Z808,Z4083,Z808,Z808⟩,Z1656,(R Z2429 u127 127),Z3449⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3820,(R u66 Z180 66),(R u66 Z180 66)⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z2687⟩,⟨⟨(R u66 Z503 66),Z3933,(R u66 Z503 66),(R u66 Z503 66)⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2897⟩,⟨⟨Z721,(R Z4026 u20 20),Z721,Z721⟩,Z1547,Z2342,Z3305⟩,⟨⟨Z824,Z4114,Z824,Z824⟩,(R u66 Z1754 66),Z2470,Z3545⟩⟩,⟨⟨⟨Z287,Z3863,Z287,Z287⟩,(R u85 Z1169 85),(R u101 Z1985 101),Z2764⟩,⟨⟨Z557,Z3953,Z557,Z557⟩,Z1404,Z2201,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z767,Z4044,Z767,Z767⟩,Z1579,Z2368,Z3323⟩,⟨⟨(R u66 Z926 66),Z4130,(R u66 Z926 66),(R u66 Z926 66)⟩,Z1808,Z2554,Z3618⟩⟩,⟨⟨⟨Z369,Z3895,Z369,Z369⟩,Z1217,Z2023,Z2803⟩,⟨⟨(R Z612 u92 92),Z3973,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1490 85),Z2257,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z786,Z4062,Z786,Z786⟩,(R Z1629 u64 64),Z2386,Z3375⟩,⟨⟨Z1028,Z4146,Z1028,Z1028⟩,Z1854,Z2636,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1079 21),(R Z4166 u127 127),(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1905,Z2675⟩,⟨⟨Z469,Z3919,Z469,Z469⟩,Z1302,Z2054,Z2862⟩,⟨⟨Z678,Z4009,Z678,Z678⟩,Z1533,(R u101 Z2311 101),Z3204⟩,⟨⟨Z812,Z4097,Z812,Z812⟩,(R u37 (R u1 Z1672 1) 37),Z2437,Z3458⟩⟩,⟨⟨⟨Z184,Z3826,Z184,Z184⟩,Z1129,(R u101 Z1939 101),Z2691⟩,⟨⟨Z513,Z3938,Z513,Z513⟩,Z1381,(R (R Z2143 u44 44) u58 58),Z2906⟩,⟨⟨Z736,(R Z4030 u20 20),Z736,Z736⟩,Z1554,Z2346,Z3309⟩,⟨⟨Z829,Z4118,Z829,Z829⟩,(R u66 Z1758 66),Z2477,Z3566⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3874,(R u66 Z291 66),(R u66 Z291 66)⟩,Z1182,(R u101 Z1995 101),Z2776⟩,⟨⟨Z571,Z3957,Z571,Z571⟩,Z1413,(R Z2217 u123 123),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z774,(R Z4049 u127 127),Z774,Z774⟩,Z1585,Z2372,Z3328⟩,⟨⟨Z967,Z4134,Z967,Z967⟩,Z1818,(R (R Z2563 u49 49) u58 58),Z3644⟩⟩,⟨⟨⟨Z384,Z3901,Z384,Z384⟩,Z1221,Z2029,Z2812⟩,⟨⟨(R Z616 u92 92),Z3978,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1501,Z2261,(R u121 Z3138 121)⟩,⟨⟨Z790,Z4068,Z790,Z790⟩,Z1635,Z2390,Z3401⟩,⟨⟨(R Z1039 u92 92),Z4150,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1867,(R Z2644 u123 123),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3716,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u21 Z1050 21),Z4155,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1876 37),Z2649⟩,⟨⟨Z402,Z3908,Z402,Z402⟩,Z1226,Z2043,Z2824⟩,⟨⟨Z628,Z3985,Z628,Z628⟩,Z1512,Z2266,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z795,Z4073,Z795,Z795⟩,Z1646,Z2409,Z3433⟩⟩,⟨⟨⟨Z146,Z3780,Z146,Z146⟩,(R u21 Z1086 21),(R u37 Z1910 37),Z2680⟩,⟨⟨(R u66 Z496 66),Z3925,(R u66 Z496 66),(R u66 Z496 66)⟩,(R (R Z1313 u25 25) u58 58),Z2060,(R Z2881 u64 64)⟩,⟨⟨Z698,(R Z4018 u20 20),Z698,Z698⟩,Z1540,Z2330,(R Z3210 u122 122)⟩,⟨⟨Z817,Z4106,Z817,Z817⟩,Z1729,(R (R Z2458 u44 44) u64 64),Z3495⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z520,Z3944,Z520,Z520⟩,(R (R Z1392 u92 92) u123 123),(R Z2168 u122 122),Z2911⟩,⟨⟨Z749,Z4035,Z749,Z749⟩,Z1560,Z2358,(R Z3314 u127 127)⟩,⟨⟨(R (R Z906 u2 2) u20 20),(R Z4123 u127 127),(R (R Z906 u2 2) u20 20),(R (R Z906 u2 2) u20 20)⟩,Z1774,Z2484,Z3587⟩⟩,⟨⟨⟨Z335,Z3879,Z335,Z335⟩,Z1202,Z2009,Z2792⟩,⟨⟨Z586,Z3964,Z586,Z586⟩,(R u85 Z1475 85),Z2250,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z779,Z4055,Z779,Z779⟩,(R Z1603 u127 127),Z2377,Z3339⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4139,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R Z1840 u44 44),(R Z2589 u122 122),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3749,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u85 Z1062 85),Z4159,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2655⟩,⟨⟨(R u1 Z417 1),Z3912,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1265 121),Z2047,Z2839⟩,⟨⟨Z648,Z3995,Z648,Z648⟩,Z1517,Z2271,Z3186⟩,⟨⟨Z805,Z4077,Z805,Z805⟩,(R Z1653 u92 92),Z2417,Z3439⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z3810,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R u85 Z1107 85),(R u37 Z1915 37),Z2684⟩,⟨⟨(R u66 Z500 66),Z3930,(R u66 Z500 66),(R u66 Z500 66)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2112 u73 73) u97 97),Z2887⟩,⟨⟨Z718,(R Z4023 u20 20),Z718,Z718⟩,Z1544,Z2336,Z3302⟩,⟨⟨Z821,Z4111,Z821,Z821⟩,(R u66 Z1751 66),Z2465,Z3522⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3860,(R u66 Z284 66),(R u66 Z284 66)⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z544,Z3950,Z544,Z544⟩,Z1398,(R (R Z2192 u41 41) u44 44),(R u121 Z2942 121)⟩,⟨⟨Z760,Z4041,Z760,Z760⟩,Z1569,Z2365,Z3319⟩,⟨⟨(R u66 Z923 66),Z4127,(R u66 Z923 66),(R u66 Z923 66)⟩,Z1796,(R u121 Z2516 121),Z3615⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3883,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1214,Z2019,Z2797⟩,⟨⟨(R Z591 u44 44),Z3970,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u85 Z1484 85),Z2254,Z3095⟩,⟨⟨Z783,Z4059,Z783,Z783⟩,Z1620,Z2382,Z3357⟩,⟨⟨Z1021,Z4143,Z1021,Z1021⟩,Z1851,Z2594,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3759,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1076,Z4163,Z1076,Z1076⟩,(R u101 Z1896 101),Z2664⟩,⟨⟨Z462,Z3916,Z462,Z462⟩,Z1288,Z2051,(R Z2856 u127 127)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4003,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1529,(R u37 Z2285 37),Z3198⟩,⟨⟨Z809,Z4089,Z809,Z809⟩,(R Z1657 u92 92),(R Z2432 u127 127),Z3452⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3823,(R u66 Z181 66),(R u66 Z181 66)⟩,(R u85 Z1111 85),(R u101 Z1935 101),Z2688⟩,⟨⟨Z504,Z3934,Z504,Z504⟩,Z1341,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2899⟩,⟨⟨Z722,(R Z4027 u20 20),Z722,Z722⟩,Z1548,Z2343,Z3306⟩,⟨⟨Z825,Z4115,Z825,Z825⟩,Z1755,Z2471,Z3546⟩⟩,⟨⟨⟨Z288,Z3864,Z288,Z288⟩,(R u85 Z1170 85),(R u101 Z1986 101),Z2765⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3954,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1406,Z2203,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z771,Z4046,Z771,Z771⟩,Z1580,Z2369,Z3325⟩,⟨⟨(R u66 Z928 66),Z4131,(R u66 Z928 66),(R u66 Z928 66)⟩,(R (R Z1813 u67 67) u97 97),Z2557,Z3619⟩⟩,⟨⟨⟨Z372,Z3896,Z372,Z372⟩,Z1218,Z2025,Z2804⟩,⟨⟨Z613,Z3974,Z613,Z613⟩,(R u85 Z1493 85),Z2258,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z787,Z4063,Z787,Z787⟩,(R Z1630 u64 64),Z2387,Z3378⟩,⟨⟨(R Z1036 u92 92),(R Z4147 u127 127),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1859,Z2639,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1080 21),(R Z4167 u127 127),(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1906 37),Z2676⟩,⟨⟨Z471,Z3920,Z471,Z471⟩,Z1305,Z2055,Z2865⟩,⟨⟨Z688,Z4011,Z688,Z688⟩,Z1536,(R u101 Z2317 101),(R Z3205 u122 122)⟩,⟨⟨Z813,(R Z4101 u127 127),Z813,Z813⟩,Z1712,Z2439,Z3460⟩⟩,⟨⟨⟨Z185,Z3827,Z185,Z185⟩,(R u21 Z1131 21),(R u101 Z1940 101),Z2692⟩,⟨⟨Z515,(R Z3939 u127 127),Z515,Z515⟩,Z1384,Z2156,Z2907⟩,⟨⟨Z737,(R Z4031 u20 20),Z737,Z737⟩,Z1556,Z2348,Z3310⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4119,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1765,Z2478,Z3568⟩⟩,⟨⟨⟨Z293,Z3875,Z293,Z293⟩,Z1190,(R u101 Z1996 101),Z2777⟩,⟨⟨Z573,Z3958,Z573,Z573⟩,(R Z1416 u20 20),(R Z2219 u123 123),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z775,Z4050,Z775,Z775⟩,Z1587,Z2373,Z3331⟩,⟨⟨Z969,Z4135,Z969,Z969⟩,Z1831,(R (R Z2565 u49 49) u58 58),Z3645⟩⟩,⟨⟨⟨Z387,Z3902,Z387,Z387⟩,Z1222,Z2030,Z2813⟩,⟨⟨(R Z617 u92 92),Z3979,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1504,Z2262,(R u121 Z3150 121)⟩,⟨⟨Z791,Z4069,Z791,Z791⟩,Z1636,Z2391,Z3425⟩,⟨⟨(R Z1040 u92 92),Z4151,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1868,(R Z2645 u123 123),Z3710⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
