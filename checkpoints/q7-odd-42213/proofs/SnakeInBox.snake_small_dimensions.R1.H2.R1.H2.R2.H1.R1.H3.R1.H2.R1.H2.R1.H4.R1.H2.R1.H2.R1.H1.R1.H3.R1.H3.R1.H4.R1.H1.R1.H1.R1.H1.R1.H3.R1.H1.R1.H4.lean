import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2496666 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 53332555702301) (lf 98967321215016) (lf 9518817198302440767492)) (node (lf 1261025489527685128) (lf 139104127590573) (lf 16912449622) (lf 1261025489527685128)) (node (lf 16040452263) (lf 3408153) (lf 16040452263) (lf 16040452263)) (node (lf 1441187618913386528) (lf 3391869) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 4765048839) (lf 69825498701903) (lf 109963242962996) (lf 4765048839)) (node (lf 53328528744465) (lf 141303419363565) (lf 16913358972) (lf 53328528744465)) (node (lf 33538661720085) (lf 3326251) (lf 33538661720085) (lf 33538661720085)) (node (lf 127007083520135) (lf 92369177608216) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 95118293082253) (lf 13134568226422339960868) (lf 12214845494) (lf 95118293082253)) (node (lf 1368103) (lf 208915598770236) (lf 1368103) (lf 1368103)) (node (lf 16711590041) (lf 3457353) (lf 16711590041) (lf 16711590041)) (node (lf 7315628109) (lf 109961632350236) (lf 7315628109) (lf 7315628109))) (node (node (lf 10537345173) (lf 62129454227497) (lf 1032259) (lf 10537345173)) (node (lf 1532079) (lf 141303956250817) (lf 1532079) (lf 1532079)) (node (lf 139101174472861) (lf 3539297) (lf 139101174472861) (lf 139101174472861)) (node (lf 62128917192783) (lf 12886237248) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1089541) (lf 15101304989) (lf 109962437656616) (lf 1089541)) (node (lf 51131384569877) (lf 9298226494919463764140) (lf 138553498501216) (lf 51131384569877)) (node (lf 1450033) (lf 3522841) (lf 1450033) (lf 1450033)) (node (lf 1613893) (lf 3539325) (lf 1613893) (lf 1613893))) (node (node (lf 13356032135) (lf 1843297) (lf 15772057652) (lf 13356032135)) (node (lf 123705863954585) (lf 1040487) (lf 138554572243056) (lf 123705863954585)) (node (lf 1387141674136010772) (lf 3506485) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 12101532526851584983048) (lf 109961363914776) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 113810124972175) (lf 127558718357668) (lf 123158187999296) (lf 113810124972175)) (node (lf 127005875298439) (lf 141304224653533) (lf 127005875298439) (lf 127005875298439)) (node (lf 104466222637210) (lf 3260747) (lf 104466222637210) (lf 104466222637210)) (node (lf 15906611405) (lf 138548935098396) (lf 15906611405) (lf 15906611405))) (node (node (lf 1237015) (lf 136904835916005) (lf 13422649416) (lf 1237015)) (node (lf 7315267629) (lf 3227907) (lf 7315267629) (lf 7315267629)) (node (lf 1564735) (lf 3441009) (lf 1564735) (lf 1564735)) (node (lf 62128917192721) (lf 1335382) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 9463472261) (lf 14832738461) (lf 11275165736) (lf 9463472261)) (node (lf 8191210140627843072142) (lf 132507192058063) (lf 131956697071716) (lf 8191210140627843072142)) (node (lf 35737416605737) (lf 3408169) (lf 35737416605737) (lf 35737416605737)) (node (lf 15369576645) (lf 98965710602256) (lf 15369576645) (lf 15369576645))) (node (node (lf 40133852209159) (lf 1585320401323032608) (lf 12080627764) (lf 40133852209159)) (node (lf 1368227) (lf 843831) (lf 1368227) (lf 1368227)) (node (lf 104465886920854) (lf 3408193) (lf 104465886920854) (lf 104465886920854)) (node (lf 110514274869385) (lf 131951596797976) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 7674638256168252850312) (lf 130857454854342) (lf 138551351017536) (lf 7674638256168252850312)) (node (lf 10920940892388331929636) (lf 1153060608667254972) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 68723570860085) (lf 3277149) (lf 68723570860085) (lf 68723570860085)) (node (lf 14966989007) (lf 105563719991326) (lf 14966989007) (lf 14966989007))) (node (node (lf 30238247673863) (lf 136904835915945) (lf 13422805064) (lf 30238247673863)) (node (lf 15906218149) (lf 3326211) (lf 15906218149) (lf 15906218149)) (node (lf 69823350956079) (lf 3252619) (lf 69823350956079) (lf 69823350956079)) (node (lf 132505178546321) (lf 15436374118) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 11074183301) (lf 69825498701915) (lf 138549740404776) (lf 11074183301)) (node (lf 35736342732825) (lf 1974385) (lf 15436071014) (lf 35736342732825)) (node (lf 62126769446953) (lf 3522857) (lf 62126769446953) (lf 62126769446953)) (node (lf 1630279) (lf 138548129792016) (lf 1630279) (lf 1630279))) (node (node (lf 40134926016521) (lf 1153045214430625952) (lf 12214517814) (lf 40134926016521)) (node (lf 55528894275589) (lf 17249018089) (lf 55528894275589) (lf 55528894275589)) (node (lf 16711606441) (lf 3522881) (lf 16711606441) (lf 16711606441)) (node (lf 1695949) (lf 92369446043676) (lf 1695949) (lf 1695949))) (node (node (lf 29138736029715) (lf 130857387475110) (lf 15301640259) (lf 29138736029715)) (node (lf 11342766245) (lf 141304224751841) (lf 11342766245) (lf 11342766245)) (node (lf 68723839311917) (lf 3440993) (lf 68723839311917) (lf 68723839311917)) (node (lf 13893165199) (lf 10604232734) (lf 13893165199) (lf 13893165199))) (node (node (lf 13745439023113) (lf 1941613) (lf 876630) (lf 13745439023113)) (node (lf 4228243495) (lf 3547567) (lf 4228243495) (lf 4228243495)) (node (lf 105015642808479) (lf 3506553) (lf 105015642808479) (lf 105015642808479)) (node (lf 6376104027) (lf 16644333688) (lf 6376104027) (lf 6376104027))))) (node (node (node (node (lf 1335429) (lf 68725987057693) (lf 100066832859176) (lf 1335429)) (node (lf 1261025489527668744) (lf 139104127393965) (lf 1032278) (lf 1261025489527668744)) (node (lf 16040583343) (lf 3424537) (lf 16040583343) (lf 16040583343)) (node (lf 9445602264933595480224) (lf 3416479) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 11208302727) (lf 123710025097375) (lf 12080300084) (lf 11208302727)) (node (lf 53330676293657) (lf 8892402629997261095088) (lf 1032299) (lf 53330676293657)) (node (lf 169328817643556) (lf 3391797) (lf 169328817643556) (lf 169328817643556)) (node (lf 113263121064070) (lf 100065759117336) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 112710479126669) (lf 130307766132933) (lf 12885450816) (lf 112710479126669)) (node (lf 88859811120685952352403462) (lf 208915598639164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16711688361) (lf 3490121) (lf 16711688361) (lf 16711688361)) (node (lf 14832771277) (lf 10469687324) (lf 14832771277) (lf 14832771277))) (node (node (lf 10537312389) (lf 57731139051561) (lf 13422477384) (lf 10537312389)) (node (lf 1925295) (lf 141303956119745) (lf 1925295) (lf 1925295)) (node (lf 139100905971869) (lf 3391845) (lf 139100905971869) (lf 139100905971869)) (node (lf 53331750395977) (lf 1335363) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 1409359877) (lf 139103322218701) (lf 11274993704) (lf 1409359877)) (node (lf 8117414157133615890572) (lf 1957999) (lf 15033417824) (lf 8117414157133615890572)) (node (lf 35737416622121) (lf 3211559) (lf 35737416622121) (lf 35737416622121)) (node (lf 55530505183301) (lf 3359103) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 7305658333200028598407) (lf 53332690051153) (lf 131953475846196) (lf 7305658333200028598407)) (node (lf 123705863938193) (lf 1040471) (lf 16107159664) (lf 123705863938193)) (node (lf 12685058213) (lf 3522869) (lf 12685058213) (lf 12685058213)) (node (lf 12101532530700077023240) (lf 10201251864) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 6493974569610265067656) (lf 1892455) (lf 125357211287616) (lf 6493974569610265067656)) (node (lf 6715398561535624495238) (lf 140754468831452) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548349) (lf 3293515) (lf 1548349) (lf 1548349)) (node (lf 1695823) (lf 10470015004) (lf 1695823) (lf 1695823))) (node (node (lf 30238247673875) (lf 136905372803303) (lf 131954818023496) (lf 30238247673875)) (node (lf 11879686309) (lf 3252619) (lf 11879686309) (lf 11879686309)) (node (lf 69823350956091) (lf 3457393) (lf 69823350956091) (lf 69823350956091)) (node (lf 114912858284177) (lf 15033720928) (lf 114912858284177) (lf 114912858284177)))) (node (node (node (lf 11074084997) (lf 16980353181) (lf 15771959336) (lf 11074084997)) (node (lf 1318945) (lf 132507192058031) (lf 136354743648356) (lf 1318945)) (node (lf 62125695672361) (lf 3424553) (lf 62125695672361) (lf 62125695672361)) (node (lf 13490495621) (lf 105562780467216) (lf 13490495621) (lf 13490495621))) (node (node (lf 22541666164741) (lf 1153045214564942032) (lf 105565330604086) (lf 22541666164741)) (node (lf 1351717) (lf 712759) (lf 1351717) (lf 1351717)) (node (lf 12282405033) (lf 3440961) (lf 12282405033) (lf 12282405033)) (node (lf 1044949476249747592) (lf 138548666662936) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 7674638256168252833928) (lf 130857454854310) (lf 12885934144) (lf 7674638256168252833928)) (node (lf 10920940888539839889416) (lf 69826438225983) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 35738221977645) (lf 3318163) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040730831) (lf 10603905054) (lf 16040730831) (lf 16040730831))) (node (node (lf 47830433718279) (lf 132506789388489) (lf 15033172054) (lf 47830433718279)) (node (lf 15906349229) (lf 3350935) (lf 15906349229) (lf 15906349229)) (node (lf 69823350956063) (lf 3424633) (lf 69823350956063) (lf 69823350956063)) (node (lf 14765555860) (lf 1335403) (lf 14765555860) (lf 14765555860)))) (node (node (node (lf 13221798021) (lf 53332690001999) (lf 11275321384) (lf 13221798021)) (node (lf 53328528777241) (lf 13577312605488510992464) (lf 16107044971) (lf 53328528777241)) (node (lf 62125695639569) (lf 3244331) (lf 62125695639569) (lf 62125695639569)) (node (lf 47834058006599) (lf 9664708624) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 40134926082057) (lf 59930162274341) (lf 123157516910646) (lf 40134926082057)) (node (lf 125906229436549) (lf 17181909224) (lf 125906229436549) (lf 125906229436549)) (node (lf 16711606425) (lf 3547567) (lf 16711606425) (lf 16711606425)) (node (lf 15705161932) (lf 98966515908636) (lf 15705161932) (lf 15705161932))) (node (node (lf 29139004497941) (lf 1908841) (lf 16107044931) (lf 29139004497941)) (node (lf 10994736881380318609442) (lf 141304224751809) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 68723839311901) (lf 3473761) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040845519) (lf 11275624488) (lf 16040845519) (lf 16040845519))) (node (node (lf 10330320810210796666888) (lf 68727060930661) (lf 1925206) (lf 10330320810210796666888)) (node (lf 11879702695) (lf 3383707) (lf 11879702695) (lf 11879702695)) (node (lf 1581121) (lf 3539321) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 16912769148) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 1335431) (lf 12839492372788972978204) (lf 105564391079976) (lf 1335431)) (node (lf 102815008792731) (lf 8855504637150434525356) (lf 125359358771296) (lf 102815008792731)) (node (lf 16040452239) (lf 3473689) (lf 16040452239) (lf 16040452239)) (node (lf 565315) (lf 3441021) (lf 565315) (lf 565315))) (node (node (lf 13355786375) (lf 15034212558) (lf 123157382692916) (lf 13355786375)) (node (lf 88521357631633) (lf 1040505) (lf 1925246) (lf 88521357631633)) (node (lf 169328817643540) (lf 3424565) (lf 169328817643540) (lf 169328817643540)) (node (lf 1646665) (lf 105563317338136) (lf 1646665) (lf 1646665))) (node (node (lf 87420906365063) (lf 129757943210180) (lf 109964048269376) (lf 87420906365063)) (node (lf 127005875314855) (lf 1711436585126035516) (lf 127005875314855) (lf 127005875314855)) (node (lf 16711688345) (lf 3539273) (lf 16711688345) (lf 16711688345)) (node (lf 15906513101) (lf 123155772080156) (lf 15906513101) (lf 15906513101))) (node (node (lf 12147990677) (lf 66528037642313) (lf 123158724870216) (lf 12147990677)) (node (lf 1053944579064430754) (lf 1157563658807279808) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 139100905906333) (lf 3285391) (lf 139100905906333) (lf 139100905906333)) (node (lf 62128917192781) (lf 13423108168) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 2483200005) (lf 139103322218653) (lf 123156577386536) (lf 2483200005)) (node (lf 52231030431767) (lf 69826572574823) (lf 15301697636) (lf 52231030431767)) (node (lf 62125695688745) (lf 3227943) (lf 62125695688745) (lf 62125695688745)) (node (lf 55530236715013) (lf 3383707) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 1122313) (lf 1585320401457348640) (lf 136351522422836) (lf 1122313)) (node (lf 319523) (lf 1040439) (lf 16644030584) (lf 319523)) (node (lf 12685058197) (lf 3277119) (lf 12685058197) (lf 12685058197)) (node (lf 12101532530700077006856) (lf 123155503644696) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 7674566190327676371080) (lf 128108608413863) (lf 12885778496) (lf 7674566190327676371080)) (node (lf 1384489) (lf 140754468700348) (lf 1384489) (lf 1384489)) (node (lf 35738222026805) (lf 3342667) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449862223) (lf 10940039198) (lf 7449862223) (lf 7449862223))) (node (node (lf 47830433718291) (lf 132506789404873) (lf 136352864600136) (lf 47830433718291)) (node (lf 15906250925) (lf 3260675) (lf 15906250925) (lf 15906250925)) (node (lf 35738356211743) (lf 3482023) (lf 35738356211743) (lf 35738356211743)) (node (lf 114912724066449) (lf 15301640227) (lf 114912724066449) (lf 114912724066449)))) (node (node (node (lf 13221568645) (lf 1826911) (lf 131952670539816) (lf 13221568645)) (node (lf 35736342749209) (lf 131407143362735) (lf 138553766936676) (lf 35736342749209)) (node (lf 62126769446957) (lf 3457321) (lf 62126769446957) (lf 62126769446957)) (node (lf 15369609413) (lf 109960827043856) (lf 15369609413) (lf 15369609413))) (node (node (lf 40133852209157) (lf 1153045214564941984) (lf 12214362166) (lf 40133852209157)) (node (lf 55528894308389) (lf 2039929) (lf 55528894308389) (lf 55528894308389)) (node (lf 16711606453) (lf 3473729) (lf 16711606453) (lf 16711606453)) (node (lf 1044949476249731208) (lf 10201579544) (lf 1044949476249731208) (lf 1044949476249731208))) (node (node (lf 1543675923) (lf 127558852591782) (lf 13422362691) (lf 1543675923)) (node (lf 10920940892388331929608) (lf 1720444884026638398) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 35738221977629) (lf 3375457) (lf 35738221977629) (lf 35738221977629)) (node (lf 14966972615) (lf 125354929586206) (lf 14966972615) (lf 14966972615))) (node (node (lf 47832447000599) (lf 1941739) (lf 15301640278) (lf 47832447000599)) (node (lf 3288719399) (lf 3416479) (lf 3288719399) (lf 3288719399)) (node (lf 96114251522628260181950494) (lf 3449251) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232641372183) (lf 1925283) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 1105927) (lf 69825498701911) (lf 100067638165556) (lf 1105927)) (node (lf 53330676293661) (lf 13577312605488242360368) (lf 16108052592) (lf 53330676293661)) (node (lf 132503030849681) (lf 3260715) (lf 132503030849681) (lf 132503030849681)) (node (lf 47833655336967) (lf 85772107743256) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 110510650499207) (lf 1603340847951945764) (lf 125356540198966) (lf 110510650499207)) (node (lf 6641602578041397330052) (lf 2072701) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16711688373) (lf 3408201) (lf 16711688373) (lf 16711688373)) (node (lf 6241787981) (lf 100066027552796) (lf 6241787981) (lf 6241787981))) (node (node (lf 29138736029701) (lf 62129454243913) (lf 16643981379) (lf 29138736029701)) (node (lf 1433773) (lf 141304224686305) (lf 1433773) (lf 1433773)) (node (lf 68723570810909) (lf 3490145) (lf 68723570810909) (lf 68723570810909)) (node (lf 1712209) (lf 12080930868) (lf 1712209) (lf 1712209))) (node (node (lf 1261025489527685140) (lf 68727060930637) (lf 16107044950) (lf 1261025489527685140)) (node (lf 11879702671) (lf 3277077) (lf 11879702671) (lf 11879702671)) (node (lf 1441187619047702560) (lf 3219847) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 68725987057755) (lf 1032227) (lf 68725987057755) (lf 68725987057755))))) (node (node (node (node (lf 10872733828) (lf 16980386013) (lf 11274838056) (lf 10872733828)) (node (lf 1286173) (lf 9298240007368015970476) (lf 131956428636256) (lf 1286173)) (node (lf 8781505959783715618958) (lf 3490073) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 581699) (lf 3506557) (lf 581699) (lf 581699))) (node (node (lf 13355901063) (lf 14966964382) (lf 125356405981236) (lf 13355901063)) (node (lf 123705863954589) (lf 991319) (lf 136355548954736) (lf 123705863954589)) (node (lf 169328347742228) (lf 3473717) (lf 169328347742228) (lf 169328347742228)) (node (lf 12101532530700077023300) (lf 10201096216) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 96217938927759) (lf 129757943210148) (lf 12885606464) (lf 96217938927759)) (node (lf 127005875364007) (lf 1711436585126035516) (lf 127005875364007) (lf 127005875364007)) (node (lf 1116998272785121432) (lf 3244363) (lf 1116998272785121432) (lf 1116998272785121432)) (node (lf 15906480325) (lf 125354795368476) (lf 15906480325) (lf 15906480325))) (node (node (lf 12147925125) (lf 62129453998121) (lf 125357748158536) (lf 12147925125)) (node (lf 4094042157) (lf 3195139) (lf 4094042157) (lf 4094042157)) (node (lf 9298023808194401632412) (lf 3408241) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62128917192777) (lf 704547) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 4630683653) (lf 16980353229) (lf 125355600674856) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 69826572574767) (lf 15772450916) (lf 8191210140627843104918)) (node (lf 62126769446959) (lf 3309863) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758963909) (lf 83572547584016) (lf 13758963909) (lf 13758963909))) (node (node (lf 22541666164743) (lf 1585320401457250336) (lf 138550545711156) (lf 22541666164743)) (node (lf 1351843) (lf 843863) (lf 16912466044) (lf 1351843)) (node (lf 103366241058964) (lf 3375425) (lf 103366241058964) (lf 103366241058964)) (node (lf 114912455614661) (lf 125354526933016) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 7674638256168252850316) (lf 131407143297191) (lf 131954281152576) (lf 7674638256168252850316)) (node (lf 57727649128485) (lf 139104060407996) (lf 57727649128485) (lf 57727649128485)) (node (lf 68723839311931) (lf 3359063) (lf 68723839311931) (lf 68723839311931)) (node (lf 14027448519) (lf 98966650126366) (lf 14027448519) (lf 14027448519))) (node (node (lf 47830836387863) (lf 136904835915977) (lf 138551887888456) (lf 47830836387863)) (node (lf 11611185293) (lf 3293443) (lf 11611185293) (lf 11611185293)) (node (lf 69823350956087) (lf 3539313) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709085524113) (lf 15302156388) (lf 123709085524113) (lf 123709085524113)))) (node (node (node (lf 11074117765) (lf 53332690034775) (lf 136350717116456) (lf 11074117765)) (node (lf 53328528793625) (lf 1080995317913600174) (lf 15301853284) (lf 53328528793625)) (node (lf 35737416572945) (lf 3506473) (lf 35737416572945) (lf 35737416572945)) (node (lf 15369543813) (lf 9664380944) (lf 15369543813) (lf 15369543813))) (node (node (lf 22541666230281) (lf 1153045214564843680) (lf 109963377180726) (lf 22541666230281)) (node (lf 55528894341157) (lf 25233924200) (lf 55528894341157) (lf 55528894341157)) (node (lf 16711688375) (lf 3506497) (lf 16711688375) (lf 16711688375)) (node (lf 12175328519692063703106) (lf 10940022812) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 1220629) (lf 1071984270166769830) (lf 704579) (lf 1220629)) (node (lf 10920940892388331913224) (lf 141304224751857) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 68723839311925) (lf 3408225) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040714439) (lf 138549069316126) (lf 16040714439) (lf 16040714439))) (node (node (lf 100615985488007) (lf 1958123) (lf 15435874390) (lf 100615985488007)) (node (lf 4228259887) (lf 3449251) (lf 4228259887) (lf 4228259887)) (node (lf 105015911309471) (lf 3473785) (lf 105015911309471) (lf 105015911309471)) (node (lf 1540282755446259734) (lf 16107462768) (lf 1540282755446259734) (lf 1540282755446259734)))) (node (node (node (lf 2617434119) (lf 53332690001951) (lf 105565196386356) (lf 2617434119)) (node (lf 35736342700049) (lf 13577312604388730732592) (lf 16643981419) (lf 35736342700049)) (node (lf 8855301943827497320616) (lf 3309867) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 127007486189767) (lf 10939990040) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 86321394720901) (lf 1603338648727093284) (lf 131953610063926) (lf 86321394720901)) (node (lf 8412490009117514285188) (lf 68726792364093) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16711590057) (lf 3424585) (lf 16711590057) (lf 16711590057)) (node (lf 6241755205) (lf 105563585773596) (lf 6241755205) (lf 6241755205))) (node (node (lf 10182836931262867980292) (lf 62129454227529) (lf 16912449603) (lf 10182836931262867980292)) (node (lf 1433763) (lf 141303956250849) (lf 1433763) (lf 1433763)) (node (lf 139100906021021) (lf 3514795) (lf 139100906021021) (lf 139100906021021)) (node (lf 53331750412361) (lf 12215148598) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 1261021641035644936) (lf 132507057823949) (lf 16643981398) (lf 1261021641035644936)) (node (lf 12819226791) (lf 3375385) (lf 12819226791) (lf 12819226791)) (node (lf 1441187619047604256) (lf 3375485) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 68725987057741) (lf 1335422) (lf 68725987057741) (lf 68725987057741))))))
set_option maxRecDepth 65536 in
private def p2496666 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd66181837506b1 0x7da1b1c38306c5 0x20417f82fb069e 0x12c610f81f685ff) (w 0xd5c259c3830701 0x12c603784b0896b 0x12de16d82d90891 0x12dc24482e308a1)) (q (w 0x12de1c1833085c7 0x12e625782db08a5 0xc921aac38d06a9 0xd541a744bb86ea) (w 0x12f61af835c86ab 0x49a25fc4b70645 0xcba260c2f50646 0x63c0f944c3871a))) (q (q (w 0xc7c1a9834a898b 0xc82263c0db036e 0x12b2190c0db05e6 0xe0c19144c98556) (w 0x13361fc80068997 0xe2a194c35f0651 0x12fc0c0438b8986 0xccc1ba83728987)) (q (w 0xc7e18f80da86e7 0xe12267c19f08c5 0x134609284bb8976 0x16c101815d0586) (w 0x1356033800689a7 0x2d408c84c30251 0x5f40b7848289af 0x49419182f50662)))) (q (q (q (w 0x3140a18439088e 0x136610182c28287 0x137616b84db8902 0x135c22382db09b5) (w 0xbdc1c284dd08fa 0x102c05a8129064a 0xb6c22341438286 0xc960ae81550902)) (q (w 0x640f981c90375 0x92406c80f1017a 0x50c23a8191048a 0x2c4211805b064a) (w 0x36604d82bb08f6 0x59c0da8013025d 0x63c0f9820f0386 0x4e26a81bb000e))) (q (q (w 0x4d406580dd01c2 0x21c06c813d027e 0x7ca043c47b0162 0x1c108818f00c6) (w 0x21c1e180d98376 0x6ec10884c4810f 0x59e25f81248287 0xa8a192c2ad0905)) (q (w 0x12dc1c043858512 0x12fe25d8122896f 0x131618983750665 0x89604881d50449) (w 0x50a26dc1910491 0x374070801300ca 0x4f409f81350196 0xaac1da40138162))))) (q (q (q (q (w 0x4a20a1c3ab01c3 0x137617a80b30646 0xe3a19fc375067d 0x3c414340398072) (w 0xc4a1c7c2450492 0x9e416044df86ea 0xbd41c082c289c3 0xe3e0cb838e89c7)) (q (w 0x57e0af816501c9 0xbc20b2c0b5047d 0x2d4068423f85e6 0x8c2178c26101a3) (w 0x79c11842f3896a 0x139e159843289cb 0x10e2274c24d0575 0xacc22044eb855a))) (q (q (w 0x13be15584aa89db 0x20c16384b30601 0xd0e1af834289e3 0x3540d584f3862e) (w 0x13d608c826703ce 0x8ba184c2f90611 0xba400041e983d2 0x60a175c2eb05d3)) (q (w 0x13d207fc0ff01f6 0x98c0d441838076 0x23e042808e89eb 0xc6227ac03b09e9) (w 0x99c0d5431985f2 0x13e601d84f783ce 0x36a17cc2f90655 0x98c248431b8636)))) (q (q (q (w 0x13f61a381b689f7 0xdaa25bc4b7058d 0xb5c255436b86da 0xe0c18044ff895e) (w 0x46417845018646 0xd061b683408a07 0x141e0418505860a 0x13da284c33302fd)) (q (w 0xefa27bc03b0a0e 0xc52283c0a30136 0xdb6182831586da 0xccc181c3750605) (w 0x120c25883d88a17 0x111c09b84388963 0x143e28081268a1b 0x118a288c2ab0835))) (q (q (w 0x102c0c184cf010e 0x664223847b08fa 0x93401480c10162 0x60c2314087818a) (w 0xaac223847d0816 0xb6c15580868a27 0x21e0a184e905ae 0x21c275c2ab09d5)) (q (w 0x14561558446810f 0xd5c17a83230249 0x146615984828a2f 0x1476043851b8882) (w 0x7cc24b801909b5 0x83c0c784d7000e 0xf2c0dd815500b6 0x60c238819f01b2)))))) (q (q (q (q (q (w 0x28c28e80c50836 0x12e427f8431094a 0x3040588199010e 0xaf40a1824d0052) (w 0x67c009408789d2 0x106c0c184710027 0x12e427f84a5027e 0xaf412680c10332)) (q (w 0xa4009420f8052 0x3342894013849a 0xb6c00981990182 0x13a4043820f05ae) (w 0x4d4065451d8286 0x33428e80e30197 0x33604380290162 0x66420980130a25))) (q (q (w 0x83c066813f0182 0x13a416d82d7010e 0xacc20140878286 0x83e0cb8248819b) (w 0xa2415182e50575 0x4f40958007041e 0x21c058824f049a 0x6e407d80dd0452)) (q (w 0x38c00981a3039e 0xaac267412b8052 0x2ec1c2428988e2 0xaec097800705ca) (w 0x2c426a824f049a 0x3ec06e8229010e 0x68c0e781b90256 0x4f401480e30026)))) (q (q (q (w 0x38e28580808027 0x2c409f80130195 0x17404140138052 0x2d413180d28197) (w 0x4ae155848081f7 0xa405880d90345 0x4fe275844081b3 0xe1609f84eb0a31)) (q (w 0x49618383290249 0x7de0fb8355045d 0xe12194c5050101 0xaac2294355826e) (w 0xd54223c4470827 0x60c09584fe86ab 0x3040cc819f08de 0x31420c814306aa))) (q (q (w 0x13fa095c087070a 0x137426d41838556 0x135c0c084950662 0x55402d81830232) (w 0x4ac06c81a30792 0x28c12680290902 0x1064250814306aa 0x4ae0438385018a)) (q (w 0x60e1e182ab0795 0x3ec059824908e9 0xbdc19183130246 0x5f4198833305ea) (w 0x102c1e9803b02e6 0x28c12680c1099e 0xd3c25882ab02ae 0xa8a17ac0c50332))))) (q (q (q (q (w 0xdfc0c0810909c2 0xbd417d82f7865e 0x55c051824f049a 0x55c17b42f5839e) (w 0x125c270824485ef 0xdd41c0831301f6 0x55c19883330706 0x4400342fb8076)) (q (w 0x424052804f00a2 0x460c081170736 0xf2c02d820309e1 0x42415182790022) (w 0x12c401d82fb0302 0x2c4060841b08e2 0xbdc1c6834f02ae 0x1a404840118146))) (q (q (w 0xf0c01d80a50102 0x134c17a8463072e 0x67c0ec81d5022e 0xc041c281430146) (w 0x9e416083810706 0xb9412681090546 0x73c114808702f6 0x102c0958157049e)) (q (w 0x5f40c081690556 0xb9400880a302ae 0x67c114808702f6 0x93c0a181cf03b2) (w 0x4ac0cc8029049a 0x1a6155840a80a3 0x118c23a803b01f5 0x9e412280690556)))) (q (q (q (w 0xdd41c083130582 0x14419883330706 0x66406082e50022 0x8a4127824d0052) (w 0x67c0ec81cf010e 0x4ac0ab814302f6 0x102c10e841a8023 0x133c10e847080a3)) (q (w 0x33c0914069833e 0x144034803b0352 0xb1c1c4833b0656 0x42417282a304f2) (w 0xcf41ab8181045a 0x93c12681990662 0x5ec0e780870452 0x4ac0ab81430146))) (q (q (w 0x55c27180110312 0x13cc07d40518256 0xba2034c03b09ea 0xbfc1b8806d00e6) (w 0x11d40db821d068e 0x125c1f68459091a 0x11c2034c03b00d2 0x67c14440918556)) (q (w 0x5a6288840a819f 0x65c00480cf00d2 0x1440ff81fd000e 0x30409580110312) (w 0x72c01481990162 0x10c2008c1430146 0x1a621180518556 0x461aa80130022))))))) (q (q (q (q (q (q (w 0x4600880c50709 0x13a2062c2ab095d 0xa40d180118022 0x33e10e84308053) (w 0x7c415182790589 0x45c08c83910856 0xcdc1c381810212 0x33c116835d06be)) (q (w 0x28c1dd820302b6 0x10a4200841f01b2 0x4c0a1824f0846 0xe1409b81390022) (w 0x50a014c24d0052 0x3640c1802909a6 0xaac25240118022 0x46008802988f6))) (q (q (w 0xaec008812b085d 0x4612680870026 0x13aa009c51b0276 0x4600980110276) (w 0x602009c18903e5 0x20a043c15b0132 0xec13380d506da 0x426134825481b3)) (q (w 0x4ae01d80370729 0xb020a1c1d7052d 0x66412c418384f6 0x41a0e5c0c10516) (w 0x2140a44047808e 0x960128254810b 0x2083c1c50471 0xcec19c4149847e)))) (q (q (q (w 0x7c610a823483b3 0x2fa10ac2a70991 0x5e057801701de 0xa12077c277052d) (w 0x9d4143423f84ea 0x2fe05780be849b 0x50a05ec0af0179 0x2b4061414384ee)) (q (w 0x30e1778000815b 0x2127c2e70001 0xc7406d400185da 0x9d61a481b681b7) (w 0x6da13bc34b036d 0xd7c18341b7869a 0x93e1be824e850b 0x2143c3710619))) (q (q (w 0xd9406d400186ca 0x9d61b2827481b7 0x9da061c3530185 0xfd40dd427786a6) (w 0xa5e1ed80068513 0x1a151c3ef000d 0xffc00342c587c2 0xba61fb800685cf)) (q (w 0x1a176c3e9000d 0xfc400342ef87be 0xbde1db800685eb 0x90217dc0b5024d) (w 0x2d40914241816a 0x5540ab83c8860f 0xc1e2658306861b 0xb0211ec3630479))))) (q (q (q (q (w 0xc4e05a827b097e 0x3ce11f80f30599 0xc7616581f3038e 0xdcc0be4323840e) (w 0x3ce07982ca8657 0x48a197c4b30305 0x28c27243398986 0xd1e0f381ac8677)) (q (w 0xbaa1a4c0f1047d 0x7940db406b80d6 0x5c09741e183c2 0x4640c040178116) (w 0x13e024804e83cb 0x120a000c00105f9 0xd2e23f82fd854a 0xa6a1a6c4a50375))) (q (q (w 0x1c403541cd839a 0x11e0bc804680d7 0x1c60c3818509e9 0xb0a073c0e7058d) (w 0x402f4187829e 0x17e0ef81aa8003 0x35a073c0e901cd 0xc7a074c08306da)) (q (w 0x94a161c10b0222 0xcb40ba434f818e 0x5fc1c582d482eb 0x6a60c481a885ab) (w 0x866110821904ed 0x13ea196c26b0575 0xdb4040435384ce 0x20c1ac822e86ab)))) (q (q (q (w 0x19403382f686bb 0xbde24e81ba80cf 0x14221afc03d0365 0xaa423b43658606) (w 0xd2c09a843886db 0x74c0774325864a 0xd2e25e837883a7 0x7ca05fc191017d)) (q (w 0xdac14e4371840e 0x8e011802486e7 0x2fa012c34b045d 0xbcc16340bf8326) (w 0x944008825285e7 0xdd613482448023 0x42205fc0bf03e5 0x9a4008437d8192))) (q (q (w 0x139425a82c686ff 0x60213ec1ff04fa 0xc4a073c15901ce 0x64c0f942c782ae) (w 0x67c128438180c6 0xe1610982ce8707 0x5921c3c2ad08c1 0xe1c21a4165830a)) (q (w 0xe1e13782ba830b 0xaea1c5c2690575 0x90e16583710486 0xb421b8c2790709) (w 0x7141654107820e 0x2a6054822685a3 0xcca0e1c1c305a1 0x46414e4227867e)))))) (q (q (q (q (q (w 0xe360cf81b285a3 0x4ec22e82a508c1 0xa1c05642a5830a 0x6e00d80bc8723) (w 0x13621cac265056d 0xaac1fe439782ba 0xf2601b80828777 0x9e613c814b059d)) (q (w 0x75e12981d70345 0xc42009c0570025 0x74411c43d38982 0xeee1dd83e683a3) (w 0xe9a083c20b020d 0xaea038c071054a 0xe41d4420b85b2 0x2e409340398256))) (q (q (w 0x79c13d82f28173 0xa9624781ba8257 0xbce25682ab08fd 0x11cc1d3c2ab0915) (w 0x7460e882348753 0xf9e11781bd0459 0x522127c3bb049d 0xeec17541498776)) (q (w 0x30e1dd80c285d7 0xc8218fc3bb063d 0xeec18d43218776 0x36e1dd80da8637) (w 0xb0a1f6c3bb098d 0xeec00042c38776 0x1ae1dd806a8003 0xd421ddc1df07d9)))) (q (q (q (w 0x2d4205427584ea 0x79c14e435188ea 0xfbe0a481b6853b 0xfd610d821709f9) (w 0x6e123801b0489 0x5fa19cc0b50671 0xec06b43fd8146 0x48609081808853)) (q (w 0x35a187c0c3061d 0x1aa217c181098a 0x6fc118406b806a 0x6b20f1c1e3035a) (w 0x7f40f044358076 0x52223bc22d045e 0xb0223dc06d00e6 0x67417542c182a2))) (q (q (w 0x5c40b5831e88ff 0xcae19582b6891f 0x1276017807300fd 0x34c06b80f50159) (w 0x34e01b80d6815b 0x2de0a980b70251 0x95207ac3910635 0x3406b43918192)) (q (w 0xc2c056400d8016 0xae022802a8943 0x1161de81610865 0x436089810d0635) (w 0x44e232820d0781 0x2f2091c1510245 0xa407241618502 0x836014838e81cb))))) (q (q (q (q (w 0x6ea0afc02902bd 0x46414f40298052 0x3d607c80f48377 0x31c08e8293008d) (w 0x5340a9831e808f 0x53e0a7832a823b 0x5de0bc817701c9 0x392111c2230051)) (q (w 0x69a047c177011e 0x75c12a41bd837a 0x94a18dc27103af 0xa4c129438f8286) (w 0xfd617583f48527 0x71411c80a90465 0x2a607982cb0372 0x6e60bf81d906dd))) (q (q (w 0xfba0e2c3650101 0x140403e42cb833a 0x1bc04a807c86cb 0x414112810887df) (w 0x68c0808108820b 0x2841e4410181de 0x7a605081e906b2 0x8960cc80c10211)) (q (w 0x2b406b82870219 0x3fe07f8292821b 0x412047c1db011d 0x23c0774105818e) (w 0x922047c177020a 0x952082c24502c2 0x14040944161871e 0xa1e148838283b7)))) (q (q (q (w 0x91a042c08501c9 0xd32072c01b01d6 0x104076804b0092 0x47a024c0a5047e) (w 0xa0c029804d01fa 0x29402481ed0086 0x27c0744043859e 0x5dc0424037806e)) (q (w 0x202024c2cf0502 0xec1ae404b805e 0x28c27b404d8146 0x2160af82cc80a7) (w 0x4c414a80770201 0x9a40638179069e 0x94406481a2813f 0x472052c0ef04a6))) (q (q (w 0x13cc1a340eb821e 0xa1a005c00b001a 0x57c024400d84da 0x3b616c83868093) (w 0x3be04e80a30739 0xb5200bc163002d 0xb5c19640fd851e 0x57e0878320823f)) (q (w 0xaac25684ff0575 0x5de14c82bd04da 0xc040bcc4cb05f5 0x10c40f6c03b0106) (w 0x28c238841b092e 0x10041318426847f 0x8fe155823e848f 0x122c25682dd0575)))))))) (q (q (q (q (q (q (q (w 0x9b615d846c84a3 0x212128c2ab04a1 0x942023c213008e 0x9ac0a3423f847e) (w 0x3840bb817b047e 0xf6428783ee82ef 0xe6c1e582130086 0xdc0a58155005a)) (q (w 0x46426b80b501d2 0x5ec255849704c2 0xd9409340438146 0x3f418f423f80da) (w 0x3f60a68153091e 0x3f2021c2ab0085 0x10c28840eb81d6 0x5fc07c82f08087))) (q (q (w 0x4740bc83310622 0x3a401780330186 0x10c02840f9847e 0x2d4074404382ee) (w 0x125c13081190076 0xaac028c4ab08e2 0x94628880a301fb 0x95c182828b06e5)) (q (w 0x3640cc80830182 0x464029803b03ce 0x10ac2008421048e 0x5dc051804304a2) (w 0x91e0bc83308087 0x94626480ed074d 0x95e253820b090d 0x9b623282d904d9)))) (q (q (q (w 0x9b401d83d301ad 0x85408c8261016a 0x124c105848484db 0x95c128826c8507) (w 0x82c20642518506 0x82c2124257882e 0x10c12b8251085a 0x9bc07e404382ee)) (q (w 0x46407c40fd8146 0x124c25384d7016a 0x96c07e849f08ba 0x13207cc5110146) (w 0x9bc21081e7019e 0x3e4216842b0802 0x7440e182f6809b 0xc0404180930472))) (q (q (w 0xec16c820702f2 0x33e248846b090e 0x2ac16c81f101d5 0x115423284690186) (w 0xcc01c83c10226 0x1440aa803b005e 0x46426b823f01d2 0x3ca01cc0b5019e)) (q (w 0xb6410382390386 0xe601c8093074e 0x29c0e881070549 0x52c0aa83d5078e) (w 0xcdc0bf818102e6 0xa92061c083050a 0x24c11c81d10386 0x30c02840eb840e))))) (q (q (q (q (w 0xb64103803b01d6 0x46401c848508ce 0x51c12d826f019e 0xe6288804d02f6) (w 0xcdc0c0814b0599 0xec08c8083050a 0xf3c0e1822280a3 0x24c04a8239046a)) (q (w 0x81c2108051040e 0x1004212826f05b2 0x13401c842d0856 0xe607081770086) (w 0x2fa021c2ab0881 0x41407882c90032 0x64426d82bb048a 0x362028c269009b))) (q (q (w 0x4640518053044a 0x14408f84ef0122 0x2560cc81a880a3 0xe9a04fc09f0109) (w 0xe413480510416 0xe60708511042a 0xaec15e82ab0971 0xf4015405184de)) (q (w 0xae06481a100ee 0x112a01ec03900a1 0x10da028c44503da 0x2fe09b843d03da) (w 0xb5c023405180a2 0x10cc28383d10726 0x28404b844f07c2 0x84c07f8084808f)))) (q (q (q (w 0x10fc1ef83bd008a 0x26c02382db026e 0xc3a023c0510126 0xd1c056806d031a) (w 0xc4419e849d00fe 0x1460bc803b0602 0x112c1a98085816a 0xa641258443088a)) (q (w 0x2d413080508143 0x4dc0c2843d086e 0x11e12580470142 0x14620e8137083d) (w 0x4dc2274047808e 0x21421b40a1887e 0x30e09b8185087a 0x110c22280850895))) (q (q (w 0x96c05080c304b6 0xf4023826b00a2 0xaea01ec0390496 0x10d2023c2bd05c6) (w 0x8e412781dd031a 0x2b4049806d0616 0xcf424e808300fe 0x2d40bc83010622)) (q (w 0x111422582070076 0xaf417184430892 0x7440e1802880ff 0x4dc21d82070472) (w 0xb8c03f80bf0126 0x11c12d8051057a 0xaf401e82e3070e 0x1f201ec0390496)))))) (q (q (q (q (q (w 0x87c037822f06b2 0x1be09b840480a3 0x874229407f8806 0x84c04f408586ba) (w 0x21404b850707a2 0x11140f3843307c2 0x2161348047089e 0x2940e980e5009d)) (q (w 0x10606e82810082 0x1dc02482950201 0xf441098041011e 0xe4c04980970a0e) (w 0x12e410e81e906ba 0x10cc01d81e7010a 0xaf4222844f07c2 0xdfc026820b00fe))) (q (q (w 0x1102020c269008e 0xb32024c35d043a 0x26c1de80450426 0x10dc01d81e70092) (w 0x10416d8137087e 0x9a4023804d023e 0xf601c807f007a 0xe8c020c1370749)) (q (w 0xe610a8039007a 0x65c107801903e5 0xfc031808a8033 0xe61538038807b) (w 0x85201fc0db02e9 0xaea01cc0390272 0xe4021404584e2 0x84c18e40398566)))) (q (q (q (w 0x1260ca8028808f 0x6b40d5818b0595 0xc40ce82fe809f 0x1de12784a080c7) (w 0x961ca81e70049 0x18a025c0730095 0xe2c191406380e6 0x48406b407f85b2)) (q (w 0xa1418a8337010b 0x22e08c8081060a 0xd4c235826108cd 0x63c1448006811f) (w 0x6d40cf81a10326 0x1a04dc26f0366 0x6c412a80230162 0x9bc04d81f3002a))) (q (q (w 0x8e08f807e802b 0x64c0d78391000d 0x5613781f3002a 0x6040be816b0585) (w 0xec133808a80ff 0x76418c80848117 0x13e40fa822e810b 0x22c042834506c2)) (q (w 0xec0f380a30232 0x4dc229408b84ce 0x122c09c841b0116 0x84c00a84710046) (w 0x15c1ff805b0796 0x5408f84aa802b 0x13b41558039042a 0xd2c19d40158556))))) (q (q (q (q (w 0x542184039872a 0x2a04dc0e10556 0x2a2005c267001e 0x82c10382d904d2) (w 0xab421d400f823e 0x28615982ee813f 0x6aa052c1db0105 0x4b416640a98652)) (q (w 0x81c12140ad840e 0x5c4085817e817f 0x33e13a82048187 0x5a019c03308f5) (w 0xe3200bc21300ca 0x70406740d983d6 0xde425e82310536 0x1262067c37706d6))) (q (q (w 0x46c06940db8556 0xc1c13c824081a7 0xb3c1a4812e81cb 0x14e045805281d7) (w 0x85206dc2af01b5 0x35a079c0db023e 0x4641a381bb0476 0x125c25580f983ce)) (q (w 0xdac1a0831506a6 0xd0418a80f881fb 0x4d427640f986d6 0x3fe06d82150136) (w 0x274080c1550671 0xf2c0308046820b 0x106c2558119020a 0x5042458431092e)))) (q (q (q (w 0xaac079821501fe 0x5bc03a81c4808f 0x122c09d809e81ff 0x5c1e2409f842a) (w 0x46407f80930132 0x5e206803b090e 0xeb400b81350875 0x1194245809f0136)) (q (w 0x5e10a80f301b6 0x3f403a83050101 0x3aa03ac2ab0882 0x58c0f98385038e) (w 0x1442032c21300ca 0x33203ac0ef00ea 0x24407080750076 0x36c04d8065026a))) (q (q (w 0x69c0e5829c80eb 0xc4419e836701a2 0xd8c072409983ce 0x125c21881190132) (w 0x7cc0c482ab09fe 0xaf4109806100ca 0x274080843080c3 0x13fc24b83cb0232)) (q (w 0xaf404780610556 0x1d40a080db0a22 0x85402380f3002e 0x4f420940178122) (w 0x36c10a80170136 0x4ec0a284e6808f 0x5e00b8215008e 0x8c056800f0135))))))) (q (q (q (q (q (q (w 0x3e00b80db05b2 0x49403d4017842a 0x11e15383e88047 0x564217406187f2) (w 0x922032c0a30222 0x2c412a407584d2 0x24616f832c80f7 0x96204cc28d05e9)) (q (w 0x4ec177409d8162 0xffa04fc0050006 0xab404f40ad855a 0xbba04fc3f907fe) (w 0x46414b40cd815a 0x386137816081a3 0x396134838f0211 0x75a04fc09f073d))) (q (q (w 0x6f2075c0b1000a 0x11c04f40ef837e 0x2bc13984da813f 0x3f625d839681e7) (w 0xa7207fc2a907fd 0x89c0bf41018372 0x416051811909f2 0x123a083c2d307fd)) (q (w 0xffc1f983e30432 0xa7414d81150382 0x28c01281e7020e 0xadc1bb836b0072) (w 0xc2668265013e 0x7341f64107800a 0xf8c0a781ff057e 0x7e4051832b07e6)))) (q (q (q (w 0x43c08a837706d6 0xadc1bd81d907fa 0x1ac041410b813e 0x4cc02b82ef00fa) (w 0x13f408e83dd025e 0x2bc002800304ee 0x52c04f83f307c6 0x44611083fe80d7)) (q (w 0xa2c04e809907fd 0x80407780cf0332 0xf6c085811100d6 0xd0c1fe8119021e) (w 0xde40fc81d90612 0xadc012803906f6 0x1400182650656 0x28c0f383f307c6))) (q (q (w 0x3440804025813e 0xac417781390073 0x28c002800304ba 0xbd41ff828d013e) (w 0x14001802507f2 0x664082829680d7 0xc129825904e2 0x26604f80b1000a)) (q (w 0xc12d82710071 0xe604f80a3000a 0xa2c01c814300f5 0x37c14c806b0132) (w 0x2012c02507f2 0x22c005805500e6 0x20c04084e50112 0xcd4182835b0302))))) (q (q (q (q (w 0xa8c01d811901f2 0xc6c12d8269052e 0xc1f883e901d6 0x6941f180b1000a) (w 0x94083809f0146 0x2e09a80a08003 0xc17682af0001 0x4dc0304001800a)) (q (w 0xc177800107c2 0x3fc17a4001800a 0xe6033812e804b 0xfc2000c0ad0001) (w 0x37c05880ff01c2 0x11e02384cc80cf 0x2e2035c0b50479 0x46407440738996))) (q (q (w 0x19c03040898146 0x614c800107ca 0x1400181370199 0x52c0ad803880c3) (w 0x1400182c5015e 0xf3405383b68073 0x5fc0c0816d02b6 0xae403d40678126)) (q (w 0x1ee06f82990286 0xa5c163800b07b9 0x37c07282a307d2 0x18416282990162) (w 0x1ec02280050006 0x3b418d800e8017 0xa64072800b07f6 0xfac06f80b1000a)))) (q (q (q (w 0x19a005c3e90002 0x8dc17781fb096e 0xe415c81350466 0x46413d82c707ba) (w 0x3c14b81d507f6 0x9c40d181cf0546 0x94c12c826904de 0xfac05883e90016)) (q (w 0x1400182c50002 0x14001802500c2 0x2e15384cc8003 0xc0028001008d) (w 0xc8a001c0070003 0xd5406b4005817e 0x960ff8230801f 0x7da01cc27f0489))) (q (q (w 0x202022c21b03be 0xa200fc031003e 0x57409440478422 0xc4175406180b6) (w 0x85417e4031806a 0xeac02d83c280cf 0x6841c8407b8846 0xd3c08181308117)) (q (w 0x3cc0754093818e 0xa2000c00107ee 0xe614880490072 0x32405d800b05d9) (w 0x1e10780068017 0x32400381350015 0xba2005c00104a6 0x1c05d80998006)))))) (q (q (q (q (q (w 0x9c0498142800f 0x400380c904aa 0x600580390016 0xbca003c0e303c9) (w 0x6000826900ce 0xeea005c0490489 0xf9c116822f03fa 0xe615a8066804f)) (q (w 0x112002c2d90009 0x45c01b40458336 0x12604b8050806f 0x3e2028c059047d) (w 0x314240406784c6 0x1f401980828127 0x6dc0f080248067 0x9623b821b042e))) (q (q (w 0x17a041c1a106bd 0x25403a405f8336 0x10a406080b30212 0xec19f84df01aa) (w 0xdfc14582d106d2 0x256133811903ce 0xc4031822b0151 0xfa031c47b0292)) (q (w 0x6040be80f7011a 0x11d201fc18701ce 0xaac23e408d8556 0x27607e8060812f) (w 0x1fa04fc2e50715 0x2a03fc0c3023a 0x441c582a10522 0x254205400b84d2)))) (q (q (q (w 0x65c0e483748023 0x661348019041a 0x8a404f40958132 0x6a005c00b02f6) (w 0x442314099849a 0x4e402640118272 0xeac008847c809b 0x134000800b0136)) (q (w 0x2c13480010276 0x2e005811f027e 0x111a008c2e5070d 0x2e09f81370016) (w 0x3740a1837d0129 0x9a416c8099009b 0xb9204cc38b0002 0x26204fc4730136))) (q (q (w 0x13400d4099838e 0xe2c04f82d90132 0x409b82690276 0x3c400c80bc8037) (w 0x6603a800106ea 0x13604d82d908e5 0x6c12980c90129 0x4ec1c5804d0032)) (q (w 0x4fc005800104d2 0x6604883a88003 0x4fc09c800b0002 0x55c051812a8003) (w 0x16423f80628017 0xcf41a3401b80ba 0xd40c6805d00e6 0x4e4021403584be))))) (q (q (q (q (w 0x13e2021c1390872 0xcf407d810d0042 0x2d401d82610622 0x1361c080028043) (w 0x102031c135027d 0x4ec1d040418276 0x18c0348041058e 0x4fa039c043027e)) (q (w 0x403983af0276 0x1d60f7808280e7 0x125a048c2c702d1 0x112a046c091011a) (w 0x1d2048c08d026e 0x43401d844504de 0xe4c01e8003003a 0x544035831101a6))) (q (q (w 0x9ec12583130296 0x113404880b504c2 0x4fc039808d0412 0x902001c0010086) (w 0xc441b181790026 0xc055839301a6 0x98413d808d0412 0x4fc0398091016a)) (q (w 0x4fc09b80010086 0x10c000808d00de 0x4d40344003827e 0x60a001c13f0006) (w 0x57402d840f09a2 0x59c04340138772 0xc4c09b844b0232 0x76034805b02ba)))) (q (q (q (w 0xf1c1638137077d 0x40098069003a 0xc0398043027e 0x10a2001c06300d2) (w 0x118c0bc81190622 0x143423a83ab06a2 0x96c02b80690816 0x82c0028017026a)) (q (w 0xc049813b01da 0xe021813f0002 0xe00180970955 0x13f40db801b0065) (w 0x8bc1f381fd03be 0x78c06583f5045a 0xc0419e83570096 0x144131803b060e))) (q (q (w 0x442354005816a 0x105424d845b000a 0x12a40ab84870146 0xec423e8015089e) (w 0x4d4034813b026e 0x4fc02180010922 0x7d400340138006 0xec02984bd045e)) (q (w 0x119c23a833703ce 0x28c163815703ca 0x7d41ad822e800f 0xec0298067001e) (w 0x120423780b503ce 0x1c0518119092a 0xa7c0a58370800f 0x1ec19a836f03ca))))))))) (q (q (q (q (q (w 0xec0448067010a 0x118c1a8847503ce 0x46405180070136 0x1ac010400780d2) (w 0x1144189827b02a2 0x1134222850d002a 0x10c12580070896 0x1a409b813b0026)) (q (w 0x4047813f026a 0xb1c04d83b2800f 0x3e1d780410756 0x4ec0098001000e) (w 0x1e09f813500d2 0xcf200bc05f009d 0x8a00dc157065e 0x6c00b806d00b2))) (q (q (w 0x55c0f3825f0146 0x5e00581fd006a 0xb0414f815f0049 0xc24259836b06c2) (w 0x6e0518301060a 0x1e4018804509f9 0x145c012401d80b2 0x55c051807d08f6)) (q (w 0x132c05b4021806a 0x7401083010036 0x2c13e81fd002e 0x5420c815704f6) (w 0x102c051825f03ce 0x103c1d084050812 0x40038411080e 0x4dc09d80130086)))) (q (q (q (w 0x1e09f813500d2 0x102c005c0150021 0x4ec00180430742 0x4fc09a8069026e) (w 0x2c0344011800e 0x84c045804c802f 0xb1c00b848100f6 0x1a413781370276)) (q (w 0x5240124017826a 0xcdc18184bd0096 0x12540ab81e50666 0x5c2468475002a) (w 0x16402e80a30276 0x117a00bc13500d2 0x116422b82c7002a 0x1241eb401b80d2))) (q (q (w 0x76041802b03ba 0x13410880d90051 0xc341cc802d003a 0x98426b80370112) (w 0x28c1378495016a 0x4d409d8069002a 0x12f40198024802b 0x79419983370606)) (q (w 0x541638157091a 0x4d400d80a300d2 0x3d428140158276 0x5fc0938327062a) (w 0x53423c8119048e 0xbc05184d702a6 0xd4423a82610112 0x92c00d8017002a))))) (q (q (q (q (w 0x4c00180430002 0x4fc09a80690276 0x143200ac011000e 0x4ec00180150016) (w 0x4fc09a8069026e 0x4008800f000e 0x4d4034813b0026 0xc940344007827e)) (q (w 0x122404d84728017 0x4dc0348449058e 0x1214206813b026a 0x4fc0018013000e) (w 0x64001c0010086 0x9c0f18218800f 0x28c032807f0186 0xc1c180400f8076))) (q (q (w 0x7c03b401182ae 0x4e01d826301f6 0x11a00ac32d0005 0x1452006c381001a) (w 0x5e001801505c2 0xc4419e80710025 0x3a00cc0b50602 0xc541a184bd066a)) (q (w 0x5940088013062e 0x6426583630246 0x2d4052805900ba 0x55c01d80a304c6) (w 0x11d41d5840b0016 0x5c00380010496 0x10c09d846308f2 0xb5c240400b827e)))) (q (q (q (w 0xaac0058003002a 0x3e09d83aa8017 0xf0c006808b05d9 0x12040078351013a) (w 0x5416b80070002 0x9ac09c806300d2 0xaac005813f0006 0x11c404582e68017)) (q (w 0x4d40348157000a 0x4fc13581390836 0x424b829909fe 0x114c05184a308c2) (w 0x2c241800705c2 0x8b2002c003002a 0xd5c1c4807d007e 0xc1c17c83310602))) (q (q (w 0x55c101805b00c2 0x62007c0b50146 0x204052830700aa 0x34238803b0022) (w 0x106c05a800f0796 0x28c00281390012 0x424b80070496 0x4d403481570946)) (q (w 0x114c14c84ff027e 0xc00a82e10016 0x409d83b48003 0xacc000c00b027e) (w 0x600082ad0906 0x36a001c48306da 0xe417980030002 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2496666 : (runProg 5 (evenMask 217) (s2496666,get4 s2496666 0) p2496666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h92 h105 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2496666 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2344,Z4017,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z590 u28 28) u44 44),Z2797,(R Z4131 u107 107),(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1168 85),Z3433,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3874,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z104 1),Z2390,Z4038,(R u1 Z104 1)⟩,⟨Z795,Z2887,Z4159,Z795⟩,⟨Z1305,Z3525,Z1305,Z1305⟩,⟨Z1801,Z3922,Z1801,Z1801⟩⟩,⟨⟨Z287,(R Z2567 u58 58),(R Z4064 u127 127),Z287⟩,⟨Z936,(R (R (R Z3180 u58 58) u61 61) u64 64),Z936,Z936⟩,⟨(R u92 Z1436 92),Z3656,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u37 Z1913 37),Z3949,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u106 Z498 106),Z2660,(R Z4101 u127 127),(R u106 Z498 106)⟩,⟨(R u85 Z1066 85),Z3308,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1542,Z3764,Z1542,Z1542⟩,⟨Z2019,Z3988,Z2019,Z2019⟩⟩⟩,⟨⟨⟨Z35,(R u106 Z2368 106),Z4022,Z35⟩,⟨Z690,Z2804,Z4139,Z690⟩,⟨Z1182,Z3439,Z1182,Z1182⟩,⟨Z1712,Z3879,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z130 65),Z2435,Z4045,(R u65 Z130 65)⟩,⟨Z810,(R u59 (R u57 Z3010 57) 59),Z4163,Z810⟩,⟨(R (R Z1314 u28 28) u58 58),Z3569,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R Z1842 u44 44),Z3928,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨Z335,(R (R Z2591 u113 113) u122 122),Z4070,Z335⟩,⟨Z982,Z3198,Z982,Z982⟩,⟨(R (R Z1496 u89 89) u125 125),Z3666,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 Z1939 101),Z3959,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z512,Z2675,Z4108,Z512⟩,⟨(R u21 Z1080 21),Z3321,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1553,Z3828,Z1553,Z1553⟩,⟨Z2031,(R Z3998 u107 107),Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u106 Z2373 106),Z4028,(R u65 Z62 65)⟩,⟨Z775,Z2838,Z4144,Z775⟩,⟨Z1193,Z3509,Z1193,Z1193⟩,⟨(R u106 Z1752 106),Z3901,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩,⟨⟨Z150,(R (R Z2461 u44 44) u64 64),(R Z4049 u127 127),Z150⟩,⟨(R u85 (R u65 Z868 65) 85),(R u59 (R u57 Z3014 57) 59),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3615,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z1848,Z3936,Z1848,Z1848⟩⟩,⟨⟨Z404,(R (R Z2641 u113 113) u123 123),Z4077,Z404⟩,⟨(R Z1011 u28 28),(R Z3210 u122 122),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1507,Z3746,Z1507,Z1507⟩,⟨(R u101 Z1986 101),Z3966,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z520,Z2682,(R Z4113 u127 127),Z520⟩,⟨(R u85 Z1109 85),Z3327,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1562,Z3854,Z1562,Z1562⟩,⟨Z2056,Z4004,Z2056,Z2056⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2385,Z4032,(R u65 Z69 65)⟩,⟨Z789,Z2859,(R Z4153 u127 127),Z789⟩,⟨Z1200,Z3515,Z1200,Z1200⟩,⟨Z1765,Z3916,Z1765,Z1765⟩⟩,⟨⟨Z160,(R Z2487 u108 108),(R Z4055 u107 107),Z160⟩,⟨Z903,(R u92 Z3096 92),Z903,Z903⟩,⟨(R u92 Z1429 92),Z3619,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u101 Z1889 101),Z3943,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z462,(R (R Z2646 u113 113) u123 123),Z4087,Z462⟩,⟨(R u92 Z1017 92),Z3302,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1515,Z3760,Z1515,Z1515⟩,⟨(R u101 Z1997 101),(R Z3980 u127 127),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨Z567,Z2753,(R Z4127 u107 107),Z567⟩,⟨(R u21 Z1140 21),Z3339,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1596,Z3863,Z1596,Z1596⟩,⟨(R u37 Z2278 37),Z4012,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2345,Z4018,(R u65 Z22 65)⟩,⟨(R (R Z591 u28 28) u44 44),Z2799,(R (R Z4132 u107 107) u127 127),(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1170 85),Z3434,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1656,Z3875,Z1656,Z1656⟩⟩,⟨⟨(R u65 Z117 65),Z2417,(R Z4040 u107 107),(R u65 Z117 65)⟩,⟨Z796,Z2908,(R Z4160 u127 127),Z796⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3564,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨(R (R Z1813 u97 97) u107 107),Z3924,(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩⟩,⟨⟨Z288,Z2579,Z4065,Z288⟩,⟨Z962,(R (R (R Z3181 u58 58) u61 61) u64 64),Z962,Z962⟩,⟨(R u92 Z1438 92),Z3658,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u101 Z1933 101),(R Z3951 u107 107),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u106 Z503 106),Z2663,(R Z4104 u107 107),(R u106 Z503 106)⟩,⟨(R u85 Z1068 85),Z3309,(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1545,Z3776,Z1545,Z1545⟩,⟨Z2022,Z3991,Z2022,Z2022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2369,(R Z4024 u107 107),(R u1 Z37 1)⟩,⟨Z723,Z2806,(R Z4140 u127 127),Z723⟩,⟨Z1187,Z3500,Z1187,Z1187⟩,⟨Z1724,Z3880,Z1724,Z1724⟩⟩,⟨⟨Z139,Z2437,Z4046,Z139⟩,⟨Z818,(R u59 (R u57 Z3011 57) 59),(R Z4164 u127 127),Z818⟩,⟨(R u92 Z1325 92),Z3570,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R Z1843 u44 44),(R Z3930 u107 107),(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨Z400,Z2594,Z4071,Z400⟩,⟨Z983,(R (R Z3205 u122 122) u125 125),Z983,Z983⟩,⟨Z1500,Z3668,Z1500,Z1500⟩,⟨Z1958,(R Z3960 u127 127),Z1958,Z1958⟩⟩,⟨⟨Z515,Z2678,Z4110,Z515⟩,⟨(R u85 Z1103 85),Z3322,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1557,Z3829,Z1557,Z1557⟩,⟨Z2044,Z4000,Z2044,Z2044⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u106 Z2374 106),Z4029,(R u65 Z64 65)⟩,⟨Z777,Z2839,Z4145,Z777⟩,⟨Z1195,Z3510,Z1195,Z1195⟩,⟨(R u106 Z1753 106),Z3903,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩,⟨⟨Z155,(R Z2482 u108 108),Z4050,Z155⟩,⟨Z883,(R u59 (R u57 Z3015 57) 59),Z883,Z883⟩,⟨(R u92 Z1422 92),Z3616,(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨(R Z1869 u108 108),Z3938,(R Z1869 u108 108),(R Z1869 u108 108)⟩⟩,⟨⟨Z405,(R (R Z2642 u113 113) u123 123),(R Z4078 u127 127),Z405⟩,⟨(R Z1013 u28 28),Z3231,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1511,Z3756,Z1511,Z1511⟩,⟨(R u101 Z1987 101),(R Z3971 u107 107),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨Z521,Z2685,(R Z4124 u107 107),Z521⟩,⟨(R u85 Z1111 85),Z3328,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1563,Z3860,Z1563,Z1563⟩,⟨(R (R (R u106 Z2169 106) u108 108) u122 122),Z4007,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2387,(R Z4033 u127 127),(R u65 Z71 65)⟩,⟨Z790,(R Z2880 u64 64),Z4154,Z790⟩,⟨Z1201,Z3521,Z1201,Z1201⟩,⟨Z1770,(R Z3917 u127 127),Z1770,Z1770⟩⟩,⟨⟨Z161,Z2560,Z4056,Z161⟩,⟨Z929,(R (R (R Z3099 u108 108) u122 122) u123 123),Z929,Z929⟩,⟨(R u92 Z1430 92),Z3620,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109)⟩⟩,⟨⟨Z471,Z2647,Z4095,Z471⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3303,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1516,Z3761,Z1516,Z1516⟩,⟨(R u101 Z1998 101),Z3982,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R Z586 u28 28),Z2764,(R Z4128 u107 107),(R Z586 u28 28)⟩,⟨(R u85 Z1156 85),Z3341,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1606,Z3864,Z1606,Z1606⟩,⟨Z2329,Z4014,Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2354 u42 42),Z4019,(R u65 Z26 65)⟩,⟨Z647,Z2802,Z4133,Z647⟩,⟨(R u85 Z1171 85),Z3436,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3876,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z2429 u107 107) u109 109) u127 127),Z4041,(R u65 Z118 65)⟩,⟨Z805,(R u59 (R u57 Z3000 57) 59),(R Z4161 u127 127),Z805⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3566,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1818,Z3925,Z1818,Z1818⟩⟩,⟨⟨Z331,(R (R Z2588 u113 113) u122 122),Z4067,Z331⟩,⟨Z971,(R (R Z3182 u61 61) u64 64),Z971,Z971⟩,⟨(R u92 Z1439 92),Z3660,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u101 Z1934 101),Z3952,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u106 Z504 106),Z2664,Z4105,(R u106 Z504 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z3314 u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1546,Z3823,Z1546,Z1546⟩,⟨Z2025,Z3994,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2371,Z4025,(R u1 Z43 1)⟩,⟨Z743,Z2811,Z4142,Z743⟩,⟨Z1189,Z3501,Z1189,Z1189⟩,⟨Z1728,Z3881,Z1728,Z1728⟩⟩,⟨⟨Z141,(R (R Z2458 u44 44) u64 64),Z4047,Z141⟩,⟨(R u21 (R u1 Z842 1) 21),(R u59 (R u57 Z3012 57) 59),(R Z4166 u127 127),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u92 Z1326 92),Z3610,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z1844 u44 44),Z3931,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z401,Z2630,Z4073,Z401⟩,⟨Z989,(R (R Z3207 u122 122) u125 125),Z989,Z989⟩,⟨Z1501,Z3670,Z1501,Z1501⟩,⟨(R u37 Z1972 37),Z3962,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z516,Z2679,Z4111,Z516⟩,⟨(R u85 Z1106 85),Z3323,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1559,Z3830,Z1559,Z1559⟩,⟨Z2050,Z4001,Z2050,Z2050⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2382,Z4030,(R u65 Z65 65)⟩,⟨Z783,Z2851,Z4146,Z783⟩,⟨Z1197,Z3512,Z1197,Z1197⟩,⟨(R u106 Z1755 106),Z3906,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨Z156,(R Z2484 u108 108),Z4051,Z156⟩,⟨Z898,Z3052,Z898,Z898⟩,⟨(R u92 Z1424 92),Z3617,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R Z1870 u108 108),(R Z3939 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2644 u113 113) u123 123),Z4079,(R u1 Z408 1)⟩,⟨(R Z1014 u28 28),(R (R Z3235 u61 61) u64 64),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1512,Z3758,Z1512,Z1512⟩,⟨(R u101 Z1995 101),Z3973,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z522,(R u101 (R u85 Z2736 85) 101),(R Z4125 u107 107),Z522⟩,⟨(R u21 Z1130 21),Z3331,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1579,Z3861,Z1579,Z1579⟩,⟨Z2188,Z4008,Z2188,Z2188⟩⟩⟩,⟨⟨⟨Z88,Z2388,Z4034,Z88⟩,⟨Z793,(R Z2884 u64 64),Z4155,Z793⟩,⟨Z1218,Z3522,Z1218,Z1218⟩,⟨Z1774,Z3918,Z1774,Z1774⟩⟩,⟨⟨Z174,(R (R Z2563 u49 49) u58 58),Z4057,Z174⟩,⟨Z930,Z3158,Z930,Z930⟩,⟨(R u92 Z1433 92),Z3653,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u37 Z1907 37),Z3945,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z473,Z2653,Z4097,Z473⟩,⟨(R u85 Z1060 85),Z3304,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1519,Z3762,Z1519,Z1519⟩,⟨Z2011,Z3984,Z2011,Z2011⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z2767,(R Z4129 u107 107),(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1158 85),Z3417,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3868,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2332,(R Z4015 u127 127),Z2332,Z2332⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u106 Z2367 106),Z4020,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z671,Z2803,Z4137,Z671⟩,⟨Z1180,Z3437,Z1180,Z1180⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3878,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z2434 u107 107) u109 109) u127 127),Z4042,(R u65 Z129 65)⟩,⟨Z807,(R u59 (R u57 Z3002 57) 59),Z4162,Z807⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3568,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R Z1839 u44 44),Z3926,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z334,(R (R Z2589 u113 113) u122 122),(R Z4069 u107 107),Z334⟩,⟨Z980,(R (R Z3184 u58 58) u64 64),Z980,Z980⟩,⟨(R u92 Z1446 92),Z3665,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u101 Z1937 101),Z3953,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u106 Z505 106),Z2666,Z4106,(R u106 Z505 106)⟩,⟨(R u21 Z1078 21),Z3319,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1550,Z3827,Z1550,Z1550⟩,⟨Z2028,(R Z3997 u107 107),Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u106 Z2372 106),Z4026,(R u1 Z44 1)⟩,⟨Z773,Z2815,Z4143,Z773⟩,⟨Z1191,Z3505,Z1191,Z1191⟩,⟨(R u106 Z1749 106),Z3895,(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩,⟨⟨Z149,(R (R Z2460 u44 44) u64 64),Z4048,Z149⟩,⟨(R u85 (R u65 Z862 65) 85),(R u59 (R u57 Z3013 57) 59),(R Z4167 u127 127),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3614,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z1845,Z3932,Z1845,Z1845⟩⟩,⟨⟨Z403,Z2639,Z4075,Z403⟩,⟨Z1002,(R (R Z3209 u122 122) u125 125),Z1002,Z1002⟩,⟨Z1504,Z3716,Z1504,Z1504⟩,⟨(R u101 Z1985 101),Z3964,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z519,Z2681,Z4112,Z519⟩,⟨(R u85 Z1108 85),Z3325,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1560,Z3832,Z1560,Z1560⟩,⟨Z2055,Z4002,Z2055,Z2055⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2383,Z4031,(R u65 Z67 65)⟩,⟨Z784,(R Z2856 u127 127),(R Z4147 u127 127),Z784⟩,⟨Z1199,Z3514,Z1199,Z1199⟩,⟨(R u106 Z1758 106),(R Z3908 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨Z158,(R Z2486 u108 108),Z4053,Z158⟩,⟨Z901,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z901,Z901⟩,⟨(R u92 Z1427 92),Z3618,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3942,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z459,(R Z2645 u123 123),(R Z4083 u107 107),Z459⟩,⟨(R Z1015 u28 28),Z3301,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1513,Z3759,Z1513,Z1513⟩,⟨(R u101 Z1996 101),Z3979,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z555,(R u101 (R u85 Z2742 85) 101),(R Z4126 u107 107),Z555⟩,⟨(R u21 Z1131 21),Z3333,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1591,Z3862,Z1591,Z1591⟩,⟨(R (R Z2192 u41 41) u44 44),Z4010,(R (R Z2192 u41 41) u44 44),(R (R Z2192 u41 41) u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2389,Z4035,(R u1 Z102 1)⟩,⟨Z794,(R Z2885 u64 64),Z4156,Z794⟩,⟨Z1230,Z3524,Z1230,Z1230⟩,⟨Z1797,Z3921,Z1797,Z1797⟩⟩,⟨⟨Z284,(R (R Z2565 u49 49) u58 58),Z4061,Z284⟩,⟨Z932,Z3178,Z932,Z932⟩,⟨(R u92 Z1435 92),Z3654,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R u37 Z1910 37),Z3946,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R Z484 u42 42),Z2659,Z4099,(R Z484 u42 42)⟩,⟨(R u85 Z1065 85),Z3307,(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1536,Z3763,Z1536,Z1536⟩,⟨Z2016,Z3986,Z2016,Z2016⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z2791,(R Z4130 u107 107),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1166 85),Z3432,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3873,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2343,(R Z4016 u127 127),Z2343,Z2343⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2496666 ok2496666)
