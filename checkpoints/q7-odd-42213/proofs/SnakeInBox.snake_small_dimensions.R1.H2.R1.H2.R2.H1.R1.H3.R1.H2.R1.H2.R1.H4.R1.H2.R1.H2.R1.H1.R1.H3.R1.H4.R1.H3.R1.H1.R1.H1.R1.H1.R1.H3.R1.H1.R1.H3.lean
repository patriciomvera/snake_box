import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2751469 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 14966972559) (lf 141303956185273)) (node (node (lf 7379454317793297612932) (lf 123159530176596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030849705) (lf 14967070875) (lf 3547567)) (node (lf 6641530511650192507012) (lf 12819325083) (lf 140752589652176) (lf 3473785)) (node (lf 121506572181645) (lf 118210990497927) (lf 62129722662989) (lf 126454307012636))) (node (node (node (lf 10000343173) (lf 131953475846196) (lf 10000343173) (lf 10000343173)) (lf 128104447402121) (lf 132505178595473) (lf 141304224522429)) (node (node (lf 113811198713999) (lf 139652339056726) (lf 113811198713999) (lf 113811198713999)) (lf 6863008549520194945170) (lf 139103322218653) (lf 3326251)) (node (lf 87421443301511) (lf 1564735) (lf 1071984270166999206) (lf 98965710602256)) (node (lf 122608365592719) (lf 128106595147973) (lf 140203907735759) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 13422362691) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 14430150867) (lf 141304358756543)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 170427993604118) (lf 69825364418591) (lf 3539273)) (node (lf 7896026202252887867526) (lf 860289795624386718) (lf 62129454227529) (lf 86871619387416)) (node (lf 237585) (lf 1695939) (lf 132507192107241) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 16643981379) (lf 84122371432583) (lf 84122371432583)) (lf 11879702671) (lf 188022797295686) (lf 141303956250849)) (node (lf 86321931657363) (lf 101717107875993) (lf 140202699514015) (lf 3359079)) (node (lf 120407194837147) (lf 117111747322053) (lf 136905372803241) (lf 131951596797976)) (node (lf 99517413531813) (lf 14832738445) (lf 1859795) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 62127843434569) (lf 16712007864)) (node (node (lf 95117487743109) (lf 131955623329876) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833297) (lf 1810525) (lf 3211543)) (node (lf 47830433718291) (lf 4094074909) (lf 1892455) (lf 3359103)) (node (lf 990878240020267148) (lf 127007486173319) (lf 139104396091565) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 132506252353741) (lf 1153060609606779068)) (node (node (lf 927837190414786694) (lf 131956428636256) (lf 927837190414786694) (lf 927837190414786694)) (lf 103916265447589) (lf 139103053652125) (lf 3506487)) (node (lf 118207768879239) (lf 4228309023) (lf 1908841) (lf 109960827043856)) (node (lf 999903581552459918) (lf 114912455598217) (lf 140203773452463) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 14430134419) (lf 1153061709118423230)) (node (node (lf 12013707411) (lf 16108052592) (lf 12013707411) (lf 12013707411)) (lf 105015777091751) (lf 123710025162959) (lf 3359055)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 57731139051561) (lf 98966247473176)) (node (lf 794641) (lf 1925339) (lf 132507057856721) (lf 14228414548))) (node (node (node (lf 110511187370119) (lf 17046683715) (lf 110511187370119) (lf 110511187370119)) (lf 16040452263) (lf 1540282755446259734) (lf 1157563659344281824)) (node (lf 117108525670547) (lf 136901614280873) (lf 9371954918371161129118) (lf 3539303)) (node (lf 102815008776339) (lf 918844288368394372) (lf 1117024664621465768) (lf 86871887822876)) (node (lf 810742502000967812) (lf 6376005711) (lf 1024121) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 62127843385361) (lf 16980598971)) (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 1080961229026295952) (lf 139103053766869) (lf 3309863)) (node (lf 47832447000599) (lf 139100906021045) (lf 1612345848116068390) (lf 3506559)) (node (lf 1302559) (lf 8486430125394151096454) (lf 9298240007368015970476) (lf 92369580261406))) (node (node (node (lf 7231862348606289805445) (lf 117659958689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 123709085524113) (lf 210015244632158)) (node (node (lf 114908697043081) (lf 15435874404) (lf 114908697043081) (lf 114908697043081)) (lf 846777897163571364) (lf 1826911) (lf 3473729)) (node (lf 118209782145171) (lf 69823216672799) (lf 57731273498665) (lf 9664495632)) (node (lf 6509813789) (lf 1044945627757707400) (lf 8855513644349823500462) (lf 11274616867))) (node (node (node (lf 40134925950983) (lf 819267) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 121510330785989) (lf 141304359002353)) (node (node (lf 14161207443) (lf 16913358972) (lf 14161207443) (lf 14161207443)) (lf 855785096552530086) (lf 123710025097375) (lf 3473751)) (node (lf 828746454143238280) (lf 1614019) (lf 66527500509225) (lf 109961363914776)) (node (lf 1351843) (lf 14027432133) (lf 9445818464107210014896) (lf 15033720928))) (node (node (node (lf 110510650499205) (lf 123158724870216) (lf 110510650499205) (lf 110510650499205)) (lf 8781505959783715618958) (lf 118211594469526) (lf 3227907)) (node (lf 117108525703317) (lf 1116994424628740264) (lf 141302345490653) (lf 3441009)) (node (lf 981886983952621714) (lf 47834058006599) (lf 893035) (lf 100066027552796)) (node (lf 56628540153895) (lf 14027448519) (lf 1024101) (lf 100066832859176)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331929608) (lf 132505178595529) (lf 9372081034554964132026)) (node (node (lf 87420906365063) (lf 15772336214) (lf 87420906365063) (lf 87420906365063)) (lf 12148170899) (lf 139103322218709) (lf 3506473)) (node (lf 84023517438318590189256710) (lf 139100905971869) (lf 128108608413863) (lf 86871082516496)) (node (lf 122606218076303) (lf 12101532526851584983048) (lf 69826572574799) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 131953610063926) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 8855378520966094717072) (lf 1720444884026638398)) (node (node (lf 7674638247921714299016) (lf 16912449636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846777897163456660) (lf 69825498701903) (lf 3375433)) (node (lf 118209782145159) (lf 105015642808479) (lf 66527500755017) (lf 136349106503696)) (node (lf 253969) (lf 1695949) (lf 13577312605488510992464) (lf 12214255651))) (node (node (node (lf 22541666230281) (lf 1925187) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 117112082825364) (lf 141304358904033)) (node (node (lf 46731190542357) (lf 139654083887216) (lf 46731190542357) (lf 46731190542357)) (lf 855784546461073558) (lf 140202699612319) (lf 3440993)) (node (lf 101165338640520) (lf 1613893) (lf 136904835915977) (lf 10201366552)) (node (lf 1351717) (lf 14832738501) (lf 9445818463007429755056) (lf 15436374118))) (node (node (node (lf 92919001391241) (lf 136352864600136) (lf 92919001391241) (lf 92919001391241)) (lf 7583703081) (lf 16846135515) (lf 3350935)) (node (lf 99516339626117) (lf 12685107379) (lf 123709958095056) (lf 3252619)) (node (lf 103914386186381) (lf 118211393167559) (lf 1925347) (lf 116558702215196)) (node (lf 100617059377319) (lf 14966972615) (lf 827445) (lf 116559507521576))))) (node (node (node (node (node (lf 1106053) (lf 15771959336) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 16040714383) (lf 17181909224)) (node (node (lf 7379454317793767399558) (lf 14227898452) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 132503030849681) (lf 14698569883) (lf 3383707)) (node (lf 7822122132367603810436) (lf 16845889723) (lf 1053968771877191842) (lf 3506553)) (node (lf 121508719730837) (lf 127007083520135) (lf 62129722662957) (lf 15771861020))) (node (node (node (lf 11074084997) (lf 136351522422836) (lf 11074084997) (lf 11074084997)) (lf 128104447385737) (lf 123709085556937) (lf 139104127525053)) (node (node (lf 96217938911367) (lf 15033204832) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 139103053717709) (lf 3359031)) (node (lf 100615985504407) (lf 4228341815) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 855771350710796430) (lf 110514274869385) (lf 140203907735727) (lf 10604019742))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 14698586323) (lf 140203773386943)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 1396149973036613654) (lf 123710025195735) (lf 3195211)) (node (lf 7896026205551489900678) (lf 1144019321196298414) (lf 62129454227497) (lf 10200834072)) (node (lf 794653) (lf 1794255) (lf 132507192074417) (lf 13422362659))) (node (node (node (lf 92918464454791) (lf 16644595832) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 188022797295638) (lf 1157564759124410608)) (node (lf 99516071190675) (lf 136901614297257) (lf 9371954918371161194702) (lf 3424615)) (node (lf 102814874558611) (lf 112713432342661) (lf 132506789159081) (lf 136349643374616)) (node (lf 99517145063557) (lf 15906480269) (lf 1859763) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 62127843418185) (lf 140754200363192)) (node (node (lf 112709673787525) (lf 136353669906516) (lf 112709673787525) (lf 112709673787525)) (lf 132503030800529) (lf 123709890978005) (lf 3375385)) (node (lf 30238650343447) (lf 8389107765) (lf 61029808136231) (lf 3383707)) (node (lf 990895282651873428) (lf 127008023044231) (lf 132507057627309) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 123709085556881) (lf 1139548160517701820)) (node (node (lf 927837191354310790) (lf 136354475212896) (lf 927837191354310790) (lf 927837191354310790)) (lf 103916265447573) (lf 9298167940976811344076) (lf 3522871)) (node (lf 118209782161559) (lf 8523341879) (lf 62129454243941) (lf 116557896908816)) (node (lf 999903581552427150) (lf 128106595131529) (lf 131407143362735) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 14698569875) (lf 1153061708313116862)) (node (node (lf 14161191059) (lf 16643981419) (lf 14161191059) (lf 14161191059)) (lf 105015777091735) (lf 140202833862871) (lf 3211601)) (node (lf 101715094462613) (lf 1597507) (lf 66528037642313) (lf 100065759117336)) (node (lf 1335331) (lf 1053962173398220994) (lf 141303419314385) (lf 14362001443))) (node (node (node (lf 110512261111943) (lf 17047249022) (lf 110512261111943) (lf 110512261111943)) (lf 12819226767) (lf 122609976631447) (lf 3162371)) (node (lf 117110136283283) (lf 136901614280857) (lf 9371954918370892693662) (lf 3309933)) (node (lf 837756402579759250) (lf 954873085387358340) (lf 1080992019110232232) (lf 10940022812)) (node (lf 1368103) (lf 7449747535) (lf 991333) (lf 17046683683)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 62128917192721) (lf 17114816731)) (node (node (lf 112710479093893) (lf 14362116182) (lf 112710479093893) (lf 112710479093893)) (lf 1080961228892078224) (lf 121510733455517) (lf 3375401)) (node (lf 47832446984211) (lf 139100906021021) (lf 13208364209916567142438) (lf 3539327)) (node (lf 87421577519247) (lf 1646665) (lf 1135037413930401964) (lf 98966650126366))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 132505178546321) (lf 210015244632126)) (node (node (lf 114910844559501) (lf 1925220) (lf 114910844559501) (lf 114910844559501)) (lf 846777897163571348) (lf 69825498701915) (lf 3522881)) (node (lf 100615985488007) (lf 105015911309471) (lf 66528037642343) (lf 126453501706256)) (node (lf 2080579601) (lf 1044949476249747592) (lf 9372026984762365821102) (lf 11275624488))) (node (node (node (lf 22541666164741) (lf 1597540) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 121510330671253) (lf 141304359002337)) (node (node (lf 14161240211) (lf 17047576702) (lf 14161240211) (lf 14161240211)) (lf 855785096552530070) (lf 140202833862815) (lf 3490135)) (node (lf 84122707067016) (lf 1630403) (lf 136905372803303) (lf 116558433779736)) (node (lf 1368227) (lf 14832771277) (lf 8892402629997261095088) (lf 819235))) (node (node (node (lf 92919001325701) (lf 13422592072) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 122060220711062) (lf 3260675)) (node (lf 99516071190661) (lf 1116994424628641944) (lf 141302345490641) (lf 3457393)) (node (lf 1286173) (lf 56630687899719) (lf 909419) (lf 10469531676)) (node (lf 56627600613383) (lf 14966989007) (lf 1024085) (lf 11274838056)))) (node (node (node (node (lf 2483200005) (lf 12080414772) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331913224) (lf 114912858284177) (lf 2072701)) (node (node (lf 113809185431687) (lf 131955757547606) (lf 113809185431687) (lf 113809185431687)) (lf 12550856883) (lf 123709890928797) (lf 3522857)) (node (lf 87421443301523) (lf 139100905906333) (lf 127008828350631) (lf 9663963152)) (node (lf 105014031999119) (lf 12101532530700077023240) (lf 140203907735783) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 8855446076609906966672) (lf 141304358985967)) (node (node (lf 936845489248256140) (lf 17046683748) (lf 936845489248256140) (lf 936845489248256140)) (lf 1499191) (lf 69825498701855) (lf 3424585)) (node (lf 6715326495144419672198) (lf 140200551833775) (lf 66527500754985) (lf 138548129792016)) (node (lf 794655) (lf 1679555) (lf 13577312605488510992432) (lf 12215148598))) (node (node (node (lf 40133852274697) (lf 1925315) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 990909030104334484) (lf 141304224751857)) (node (node (lf 46732801155093) (lf 138555109113976) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 140202699579599) (lf 3514795)) (node (lf 101165338624136) (lf 55531042054213) (lf 136904835915945) (lf 126454038577176)) (node (lf 55528357437477) (lf 15906480325) (lf 2056419) (lf 1925155))) (node (node (node (lf 110511187435657) (lf 138551887888456) (lf 110511187435657) (lf 110511187435657)) (lf 62125695639569) (lf 14832853147) (lf 3449251)) (node (lf 117108525670533) (lf 12685107355) (lf 140752589668572) (lf 3375481)) (node (lf 121506572230797) (lf 127007486189767) (lf 2056427) (lf 117658213859356)) (node (lf 96218610196615) (lf 16040714439) (lf 696373) (lf 117659019165736))))) (node (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 8781650092566125265038) (lf 140754200363192)) (node (node (lf 7379454317793767399556) (lf 126458065109076) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 97318390276241) (lf 16846119067) (lf 3178773)) (node (lf 1237015) (lf 9224227824150620029082) (lf 59930162274341) (lf 3539321)) (node (lf 121508719730829) (lf 127008023109831) (lf 110016824868412175078228012) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 138550545711156) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 132505178579145) (lf 1153060609606910172)) (node (node (lf 113810124955783) (lf 126458870415456) (lf 113810124955783) (lf 113810124955783)) (lf 4094074917) (lf 121510330736797) (lf 3424567)) (node (lf 118208171548823) (lf 8523341883) (lf 1071984270166769830) (lf 9664225296)) (node (lf 999886538786652302) (lf 114912455614601) (lf 132507191861423) (lf 126454441230366))) (node (node (node (lf 11208417415) (lf 14227767363) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 14295916691) (lf 1153061709118554334)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 105015777091763) (lf 140202833862875) (lf 3293515)) (node (lf 7896026205551422750854) (lf 1144019321196232862) (lf 66527500738633) (lf 10939990040)) (node (lf 204817) (lf 1925327) (lf 141303419363505) (lf 13423108168))) (node (node (node (lf 110510650499207) (lf 16912449603) (lf 110510650499207) (lf 110510650499207)) (lf 12819226791) (lf 188022327394326) (lf 1157564759124345056)) (node (lf 117108257235091) (lf 136901614297241) (lf 8265145767599913156766) (lf 3457383)) (node (lf 120407060603027) (lf 117111478853765) (lf 136904835670185) (lf 138548666662936)) (node (lf 99517413499013) (lf 8707854109071898083468) (lf 1728691) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 100067638165556) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 62128917192777) (lf 17114833147)) (node (node (lf 95118293082253) (lf 138552693194836) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 139103322218715) (lf 3424537)) (node (lf 47830836387863) (lf 8389107741) (lf 1612349146718330950) (lf 3441023)) (node (lf 990895282651873420) (lf 8486466157489772093634) (lf 139104127393965) (lf 10603487262))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 132505178579089) (lf 1153060608667254972)) (node (node (lf 5435957257) (lf 138553498501216) (lf 5435957257) (lf 5435957257)) (lf 101716973625493) (lf 9298167940976811278492) (lf 3375425)) (node (lf 100615985488019) (lf 8523341871) (lf 66527500755045) (lf 117657408552976)) (node (lf 2080612377) (lf 1044949476249747652) (lf 140203773255855) (lf 138549069316126))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 8043744303020015894674) (lf 1148555359906676926)) (node (node (lf 10403111059) (lf 16644923512) (lf 10403111059) (lf 10403111059)) (lf 101717107859607) (lf 123710025162911) (lf 3359063)) (node (lf 101715094462601) (lf 565315) (lf 66528037642281) (lf 10201096216)) (node (lf 303139) (lf 5436448837) (lf 141303419314353) (lf 14362632278))) (node (node (node (lf 84122371432581) (lf 116561655005256) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 122060220809414) (lf 3187075)) (node (lf 86321931657349) (lf 136901614182553) (lf 1843297) (lf 3285391)) (node (lf 981886983952629915) (lf 954875284410613892) (lf 1117020816129196200) (lf 92369446043676)) (node (lf 56628003282983) (lf 5302181903) (lf 991317) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 116560312827956) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929636) (lf 101553310987325458780586000) (lf 17114816699)) (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 12282405043) (lf 139103053766813) (lf 3424553)) (node (lf 47832447049751) (lf 103915996946589) (lf 128108608643271) (lf 83572547584016)) (node (lf 122606218076311) (lf 12101532530700077023300) (lf 1957999) (lf 100066161770526))) (node (node (node (lf 2617434119) (lf 12214632502) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 132506252353681) (lf 210015244501054)) (node (node (lf 792713258540826760) (lf 16107044964) (lf 792713258540826760) (lf 792713258540826760)) (lf 828761849185206420) (lf 69825498701911) (lf 3547567)) (node (lf 118208171532423) (lf 140200551866551) (lf 62129454243913) (lf 15771762704)) (node (lf 253977) (lf 1044949476249731208) (lf 9372022478413690945710) (lf 12080021539))) (node (node (node (lf 40133852209157) (lf 15435874371) (lf 40133852209157) (lf 40133852209157)) (lf 12684992653) (lf 120960574963908) (lf 141304358969585)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 140202699612375) (lf 3539287)) (node (lf 101165338640532) (lf 1728707) (lf 132506789404873) (lf 117657945423896)) (node (lf 1466531) (lf 15906513101) (lf 9445818464107209818288) (lf 1335396))) (node (node (node (lf 110511187370117) (lf 126457259802696) (lf 110511187370117) (lf 110511187370117)) (lf 3288703017) (lf 999917328870719638) (lf 3293443)) (node (lf 117108257235077) (lf 1116994424494424216) (lf 141302345474257) (lf 3482023)) (node (lf 86322065875085) (lf 56630687883271) (lf 1941739) (lf 13087506460)) (node (lf 88858040197222780681601030) (lf 16040730831) (lf 1024053) (lf 13087604776)))) (node (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 101716705222823) (lf 132506252353743) (lf 141304224768221)) (node (node (lf 96217938927759) (lf 136353804124246) (lf 96217938927759) (lf 96217938927759)) (lf 12282388627) (lf 139103322218701) (lf 3244331)) (node (lf 100615582834835) (lf 851282596235411612) (lf 131407143297191) (lf 10939924496)) (node (lf 122606218043535) (lf 12101532530700077006856) (lf 132507192058063) (lf 116558836432926))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 8855446076609906933904) (lf 141304358887647)) (node (node (lf 936845489248256136) (lf 15435915366) (lf 936845489248256136) (lf 936845489248256136)) (lf 170428463505446) (lf 69825364451415) (lf 3457353)) (node (lf 7895918115861830975622) (lf 140200551833759) (lf 57731273269289) (lf 139647641436176)) (node (lf 237593) (lf 1794253) (lf 13577312605488242360368) (lf 1597475))) (node (node (node (lf 40134926016521) (lf 16107044931) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 120960574849172) (lf 141304224751841)) (node (node (lf 83417800140907063963435012) (lf 139654620758136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107974297) (lf 122609976598687) (lf 3375461)) (node (lf 87421711769747) (lf 46734143692805) (lf 128108608430249) (lf 10201423896)) (node (lf 55528894308389) (lf 13758931085) (lf 2056403) (lf 1925283))) (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 7583703057) (lf 14967070931) (lf 3482023)) (node (lf 117110136348821) (lf 16845873339) (lf 1153045214564942032) (lf 3424633)) (node (lf 121508719730843) (lf 113812943986823) (lf 1941613) (lf 123155772080156)) (node (lf 127005338443943) (lf 13893165199) (lf 2039929) (lf 123156577386536))))) (node (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 1712209) (lf 17181909176)) (node (node (lf 86321394720901) (lf 15772319828) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833321) (lf 9224371956933029675162) (lf 3277077)) (node (lf 30238247673875) (lf 1548349) (lf 13134568226422339960868) (lf 3219847)) (node (lf 846763051944411276) (lf 118211393151111) (lf 139104396091597) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 114912724066449) (lf 1153060609606910140)) (node (node (lf 113811198828687) (lf 15772418144) (lf 113811198828687) (lf 113811198828687)) (lf 101716973740181) (lf 139103053717661) (lf 3473719)) (node (lf 100615582834823) (lf 4228309039) (lf 1071983720075411622) (lf 13087408144)) (node (lf 999903581552459926) (lf 128107132035269) (lf 140203773452495) (lf 15771877406))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 14698602707) (lf 1153061709118554302)) (node (node (lf 10403094675) (lf 16107044971) (lf 10403094675) (lf 10403094675)) (lf 101717107957927) (lf 123710025195679) (lf 3342667)) (node (lf 1253401) (lf 516145) (lf 66527500738601) (lf 92369177608216)) (node (lf 794649) (lf 1794243) (lf 141303419347177) (lf 14227767331))) (node (node (node (lf 92919001325703) (lf 16913031292) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 1540282755446259734) (lf 1157564758855909600)) (node (lf 99516339626131) (lf 101716973658265) (lf 9371954918371161194654) (lf 3506535)) (node (lf 120409073885339) (lf 117111747289221) (lf 1117024664621465800) (lf 139648178307096)) (node (lf 774711505958748292) (lf 5436465223) (lf 137454121795762) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 8486322024707362447522) (lf 53331750363153) (lf 16980599003)) (node (node (lf 112710479126669) (lf 139652204838996) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328744) (lf 123709890977949) (lf 3522841)) (node (lf 47830433718279) (lf 103916399665309) (lf 1612349146718330918) (lf 3473791)) (node (lf 990895282651824268) (lf 7896134315035445444742) (lf 1080994218401956012) (lf 10940039198))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 132506252353737) (lf 2089087)) (node (node (lf 97316510998665) (lf 139653010145376) (lf 97316510998665) (lf 97316510998665)) (lf 103915996881045) (lf 9298154428528259072156) (lf 3440961)) (node (lf 118208171532435) (lf 8523341855) (lf 57731273498697) (lf 123154966773776)) (node (lf 253981) (lf 936859236700815496) (lf 9372026984762366017710) (lf 139648580960286))) (node (node (node (lf 22541666164743) (lf 15033983072) (lf 22541666164743) (lf 22541666164743)) (lf 12684992677) (lf 1744981) (lf 141304359002361)) (node (node (lf 12013723795) (lf 16912449643) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 140202833862863) (lf 3424599)) (node (lf 101715094446217) (lf 581699) (lf 62129453998121) (lf 13087473688)) (node (lf 319523) (lf 7315529805) (lf 9445818464107210014928) (lf 15033172003))) (node (node (node (lf 92918464454789) (lf 117661166649416) (lf 92918464454789) (lf 92918464454789)) (lf 16040452239) (lf 122060220809366) (lf 3195139)) (node (lf 99516339658901) (lf 833265998702641304) (lf 1585320401457348688) (lf 3375473)) (node (lf 981886983818403986) (lf 1630279) (lf 1117024664621220008) (lf 98966515908636)) (node (lf 30239321546759) (lf 100949364644900102929432590) (lf 991285) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 10920940888539839889416) (lf 123709085573321) (lf 16846119099)) (node (node (lf 918828892453707908) (lf 14362173526) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550840499) (lf 123709890928845) (lf 3457321)) (node (lf 47832446984199) (lf 139100905971885) (lf 131407277777095) (lf 85771570872336)) (node (lf 105014032031887) (lf 99135754491495030974873608) (lf 69826572574823) (lf 10603749406))) (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 8855446076609906966728) (lf 1720444884026638398)) (node (node (lf 936828446616682632) (lf 16643981412) (lf 936828446616682632) (lf 936828446616682632)) (lf 846776247694688404) (lf 53332690001951) (lf 3211591)) (node (lf 118209782210711) (lf 140200551866527) (lf 62129454243881) (lf 131951059927056)) (node (lf 6509813785) (lf 12175328519692063703106) (lf 1974385) (lf 12080930868))) (node (node (node (lf 40134925950981) (lf 15436636262) (lf 40134925950981) (lf 40134925950981)) (lf 15906349229) (lf 120960574963860) (lf 141304358969569)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 855785096552431766) (lf 122610245099679) (lf 3318163)) (node (lf 828746454143238280) (lf 1859779) (lf 132506789404841) (lf 123155503644696)) (node (lf 1859747) (lf 14027432077) (lf 9445818464106941382832) (lf 15435874339))) (node (node (node (lf 110512261111941) (lf 131954818023496) (lf 110512261111941) (lf 110512261111941)) (lf 3288670225) (lf 14967087323) (lf 3326211)) (node (lf 117110136316053) (lf 12819341499) (lf 1153045214564942032) (lf 3539313)) (node (lf 103914386186389) (lf 98531217821735768159698950) (lf 1958123) (lf 109961632350236)) (node (lf 88859811120685952352403462) (lf 14027448463) (lf 827477) (lf 109962437656616)))) (node (node (node (node (lf 9463472261) (lf 15772057652) (lf 9463472261) (lf 9463472261)) (lf 101716168335497) (lf 123709085573265) (lf 141304224768189)) (node (node (lf 113810124972175) (lf 138552827412566) (lf 113810124972175) (lf 113810124972175)) (lf 12550824083) (lf 123709890863261) (lf 3309867)) (node (lf 118207768879251) (lf 1135011022429847708) (lf 1071984270166999238) (lf 92368640737296)) (node (lf 122608365592727) (lf 114912455614661) (lf 132507192058031) (lf 117658348077086))) (node (node (node (lf 10134610055) (lf 139650191573046) (lf 10134610055) (lf 10134610055)) (lf 1532067) (lf 8855446076609772716176) (lf 141304358887615)) (node (node (lf 936845489248239752) (lf 131956831289446) (lf 936845489248239752) (lf 936845489248239752)) (lf 170428463505430) (lf 69825364418639) (lf 3490121)) (node (lf 7896026205551489900690) (lf 140200551768223) (lf 66528037642341) (lf 85772107743256)) (node (lf 6509797401) (lf 1925325) (lf 13577312604388730732592) (lf 1335363))) (node (node (node (lf 40134926082057) (lf 16107724912) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 1761367) (lf 141304224686305)) (node (node (lf 83418980840616371454885892) (lf 139654889193596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297269) (lf 140202699579551) (lf 3506533)) (node (lf 102815008792731) (lf 55530236715013) (lf 136905372803273) (lf 15771828248)) (node (lf 55528088969221) (lf 15906611405) (lf 2056371) (lf 16107044899))) (node (node (node (lf 6198790635083801870468) (lf 117661971955796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318524493969) (lf 16846151899) (lf 3514795)) (node (lf 117110136283269) (lf 12819325107) (lf 140752589668560) (lf 3449251)) (node (lf 103914386137229) (lf 127008023060679) (lf 68727060930661) (lf 10469802012)) (node (lf 100616656707719) (lf 16040845519) (lf 25233924200) (lf 11275108392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x52470c37308c1 0x1392471c06100da 0x179423e82d908d6 0x79418a82b888d7) (w 0xa54169447d81f2 0x3e40f182b891cb 0x23a6198863491cf 0x23ae1278251030d)) (q (w 0x13440d580470809 0x8ec12f826302e2 0x1a403a801491db 0x23c626d846c91df) (w 0x1ae4479c70b0d99 0x19f4372851091eb 0x7c4233867d8da2 0x1a8a47bc3730a7a))) (q (q (w 0xafc34588f98e16 0x23f625d88e891f7 0x191247fc5970c65 0xb41b449018bba) (w 0x240e221845508ae 0x6240c782fb02e1 0x241e479868a920b 0x1b3c33d870d0c69)) (q (w 0xb407480149213 0x115a485c45508ae 0x243e312890d8bba 0x1892488c115057d) (w 0x49423749138c1a 0x245e3858708922b 0x24660ae80e7030d 0x246e08d81210029)))) (q (q (q (w 0x2424231491d810e 0x248608a84c1123f 0x248e264837908e5 0x249607f836508b1) (w 0x209c493c64f1225 0x1822494c823104a 0x1c2c37d492b85d2 0x3dc22b492d8e12)) (q (w 0x24c62b2860a925f 0x201a499c60d0c51 0x18a249ac2e705d6 0x24de329860d062e) (w 0x180a49cc33f0481 0x1bd4368493b8c9e 0xcf4169493d8dca 0x25061008522927f))) (q (q (w 0x11ba4a1c37f08e1 0xd8422a4945899a 0x1fbc1768822928f 0x18343134935926a) (w 0x252e1c084729293 0x1ab24a6c32b0c69 0x194c499494f8e16 0x254e29688a292a3)) (q (w 0x182a4aac8f90d59 0x3dc3bc49578abe 0xd8422e49598ede 0x2576217850092b7) (w 0x257e43680f71025 0x18224b0c70b0ddd 0x3dc44549638aca 0x3dc41249659046))))) (q (q (q (q (w 0x3dc4474967911a 0x3dc4444969904e 0xa64159496b9042 0x25be075801492db) (w 0x521f6c3ed08c1 0x78415c49718702 0x8bc33c86a092e7 0x25d622084568d43)) (q (w 0x18a24bbc1ff0095 0x137c48a49798632 0x3bc0788814922b 0x129c22b495992b2) (w 0x124c25283ca92f7 0x1fbc170880c92fb 0xb9c16e87f092ff 0xf441d9497f92fe))) (q (q (w 0x91c12049818762 0x1f9443180149307 0x12a42c3862c90c7 0x1fdc1768878930b) (w 0x26261c08470930f 0xb5a4c5c3190565 0xcd4120498d83f2 0x253e4a78708931f)) (q (w 0x18124c8c64f0c09 0xd4c4b8499385d2 0x1bf637f86fc92e3 0x11ca4cac49909f5) (w 0x1c2c3704997899a 0x266e2f282d49333 0x13da4cec60f090d 0x1a7c117499f893a)))) (q (q (q (w 0x268624c89508d3f 0x1c224d1c4d309fd 0x2586319870992c2 0x26962ae82030455) (w 0x173a4d3c4a112f1 0xf641e549a987b6 0x59424349ab88ee 0x47c00a41658896)) (q (w 0x1e6400a49ad8252 0x4a408f87998f1e 0x246c3cf49af824a 0x26c64d787cd1096) (w 0x211c3e4891b0f39 0x75416a87ba9237 0xa544c549b383a6 0x26d62f888729317))) (q (q (w 0x17e443949b790f6 0x242a4ddc8131373 0x3fc4b7497d92fa 0x26f62fc889292df) (w 0xc7c1da8023056d 0xd8422e84a307a6 0x110c22283cb002a 0x11e42f349bf8bca)) (q (w 0xd8400a83cb0532 0x26fc22c845706ca 0x12944ad496f92de 0x270622183cb137f) (w 0xd841da83d308b9 0x110c22283cb11de 0x164c2e986649387 0x11dc24884790c9a)))))) (q (q (q (q (q (w 0x115c1b0839f0796 0xe7e1a989c308b2 0x174e07a80e50029 0x54a1cfc353073e) (w 0x1340ad49c380f6 0x2f40a681aa938b 0x7240dd872d0f3e 0xd9c23c84ac938f)) (q (w 0x272622c845712fa 0x174c22c89ab08ad 0x238e0ae88e28ba7 0x1d944d5c5f10eb1) (w 0x11042e9846e9397 0x1d4c1758814939b 0x52c4e489ac939f 0xb7c3a549ad8882))) (q (q (w 0xbac40649c98e92 0x1d924e4c9c905ca 0xb9441749d18bea 0x18742f349d38ea6) (w 0x52c08f84570542 0xaf20a5c441139a 0x38400a461d8656 0x70c39f49d581da)) (q (w 0x2766076815a93af 0xfe44edc48109c5 0x1b524eec1ab0346 0x277e35584690d02) (w 0x1240e9837b073d 0x27021cfc51d0a32 0x8ec4b7897d01fa 0xba416f820d0462)))) (q (q (q (w 0x1d624b7c60903a6 0x27863a489c18bf2 0x1241a9837b12de 0x25be3af851b0a32) (w 0x27424f1c1bb0e81 0xd4c2ee890b094e 0x1cfc3a4804903a6 0x27443a4490b8386)) (q (w 0xe3c220897c93cb 0x25f602481d306a6 0x84c28c82ef0c11 0x1ae41ac839493cf) (w 0x10342a7868308ba 0x543b086cd01f6 0x196c25384b508c2 0x179c4f28767088a))) (q (q (w 0x279c16482c70c9a 0x1240e9836f06a6 0x18243a8851b0a3a 0xfe448585190c06) (w 0x1cfc4be83850eaa 0xb1e3af896f0386 0x1aa433f86d308c1 0xb2619584b5057a)) (q (w 0xd2413e80bd0e29 0xaf435186830d5a 0x1d943b083210616 0x1d9c32786550c9a) (w 0x80410e874b0592 0x1d541638747043e 0xff41f8838507f2 0x70c39f890b12fa))))) (q (q (q (q (w 0x14740f5836f0e92 0x180c304896f0ebe 0x193c4e5421f8a32 0x25f44eb42c78c06) (w 0x1bfc36746838ebe 0x1184485c70d0d9b 0x1d541c2868292fb 0x272416387670592)) (q (w 0xdbc304821f0546 0x87e4b7851903d6 0x1b64163c6ff0d75 0x1b6630686448d07) (w 0x1a9638686ff0d49 0x1c524b7c635057a 0x1be433849e580ba 0x902338c0010d3a))) (q (q (w 0x1bfc34a469d862e 0x1a76188869c8d2b 0x118237cc2950569 0x17dc3ac49e7896a) (w 0x87c4f5c75313d3 0x58424a8486843f 0x27be04780b693db 0xc4e189831b0481)) (q (w 0x6ac0d283010685 0x27c647c86b88637 0x35233bc6790ced 0x93c12046798532) (w 0x239415a82b30666 0x1b6c36949f3852a 0x27de03883b493eb 0x8524b6c0e712d9)))) (q (q (q (w 0x9024fcc54303ba 0x3e44c549fb8536 0x1d244e488e493fb 0xcac4b749ff8e96) (w 0x280e30785e69403 0x281625d833112dd 0x281e41a857f1071 0x17441f8858b0795)) (q (w 0x173a504c3530bae 0x1192505c5d7049a 0xb0c354867f0da6 0x19fc35482c0941b) (w 0xbfc2f346d38da6 0x173c5058592941f 0x97410e820c9417 0x284630a8240843b))) (q (q (w 0x19fc34c82790431 0x153c206839b0d7e 0x284e16488388cff 0x1a6435fc6db0d7d) (w 0x1b6e10c839b0d33 0xe62347c6810d1d 0x57c0d34a158a92 0x285602f8a14942f)) (q (w 0x74c10389fb05a5 0x286e14a82b09433 0x1aaa34dc6810d35 0x7f412046ab8d02) (w 0x8be338822e943b 0xe52338c2df0df1 0xc8432646f9881a 0x288602f8398943f))))))) (q (q (q (q (q (q (w 0x902511c5491169 0x1bca512c315061e 0x17dc45c46f38dea 0xd6c2a08394944f) (w 0x22e432788ba9453 0x193c32a88d69457 0x237c32d88d8945b 0x17dc45d4a2f945a)) (q (w 0x28ce2ef82b69463 0x136451ac161090d 0x17dc4394a378c26 0x27e613c89f89473) (w 0x22d210fc1c7043d 0x1a0437b4a3b8bee 0xaca340c6b30b7e 0x8c04046f78056))) (q (q (w 0x28fe12782b2947b 0x29062fb85fb1035 0x206a521c65b0c05 0x1bd435e4a458bee) (w 0x291e28c86088d7b 0x292620684130e51 0x286a525c2e91481 0x16c38f4a4d85be)) (q (w 0xb7c4724a4f80be 0x19b4335800094a3 0x19b62fd88248cd7 0x1822529c6d308c9) (w 0x1bd434b4a5585be 0x28462bd8a108d2f 0x295e30984d90c99 0x1e2a346c6ff0d19)))) (q (q (q (w 0xb0a52cc7710592 0x18343234a5b8652 0x8760e9821c94bb 0x11ba52fc5f90f45) (w 0x17e441a4a618882 0xf2a532c80d14c7 0x116422b83d90922 0x299e1a9838f0882)) (q (w 0x1b3c33d870d1299 0x1b3e25a84670cf7 0x1932534c5f11105 0x152410b4a6b867a) (w 0x17d441e4a6d83ba 0x29c60ae818a94df 0xb02539c08d0175 0x2ea53ac46f020a))) (q (q (w 0x17e445c4a778512 0x1fec25a880a94f3 0x111414e85e694f7 0x29fe0ae80d494fb) (w 0xcdc3264a8181d2 0x2a162f8881a9507 0x23c21b4a87904a 0x1dba544c0b5017a)) (q (w 0x1c845448a8b8386 0x204c33f804d00ba 0xb2440b837f070a 0x193c1338821104e) (w 0x874412820d0cb6 0x272417582ed126a 0x17f40e981eb05ca 0x51c276804906de))))) (q (q (q (q (w 0x2f439e4a8d843e 0x2a3e33f804d00ba 0x180c28c8a8d0c11 0x17ec4464a8d8a32) (w 0x87c1728a469523 0x2a4e03680b6948f 0x220a54ac05d0cfd 0xb943044a978bf2)) (q (w 0x2a6e38586929533 0x18744fc86a38d46 0x220c4e98889111e 0x196c0a381eb0bf6) (w 0x8f4301814b0c9e 0xbb4024820d0476 0x74c1a982a30c12 0x15044f8839493a7))) (q (q (w 0x1ffc1ad840d0c3a 0x261c3f888051016 0x8f40a589d30ff2 0x196c327820d0476) (w 0xe14304860305da 0xdbc2fe81d303d6 0x146c28c804906a6 0x291c54682a3043e)) (q (w 0x1fc416487fa8297 0x261e509889a8a37 0xc6c03c891d016d 0x1e5452c8723123b) (w 0xb240dd81c30392 0xd4c1b781d303d6 0x247439649d38c5e 0x70c0e4879f0ef6)))) (q (q (q (w 0xfe40e989d30376 0xd4c1c783fd07e2 0x87c0fe862f0092 0x1c8a48ec14b148e) (w 0x19fc026805d017a 0x18224e9c2c9105a 0xdbc4c389d3138e 0x261e1fe83f107f2)) (q (w 0x9944c3865b0bad 0x2474106851b04ba 0x14641b781d303d6 0xfc4523821f0a3a) (w 0x1241a9814b071e 0x247619889208a37 0x1822490c5fb111d 0x87c28c898785da))) (q (q (w 0x202c12e8a8e938f 0x28bc43e89c7041a 0xdbc0e981eb0c9e 0xe3c1fe83f1148e) (w 0x146c301804906a6 0x20ba0a5c5190296 0x21fa28dc2c90bf6 0xdfc54689c78bf6)) (q (w 0x8f410e8231073e 0x291c176820d04ca 0x180c304804903a6 0x274e276821f0a32) (w 0x274a4f8c1610315 0xe7c490836f0a36 0x13b411e821d0462 0x1240e9820d04ca)))))) (q (q (q (q (q (w 0x180c30482ed0c9e 0x2a34523814b0a32 0x54a0a5c1eb043e 0x1cec09281a311c6) (w 0x27540dd81c90f5a 0x227c024835303a6 0x1e240f5836f0592 0x83413382650386)) (q (w 0x1240e9860905da 0x2a2439d451b907a 0x99c33f804d00ba 0xbb410e820d1012) (w 0xdfc1c2887b0c12 0x1241b781d303d6 0x237c32a8a2f09da 0x52c28c821f0a36))) (q (q (w 0x5740d148e3948e 0x4540a987ad11de 0xdbc0f58a53020a 0x74c1a9804913aa) (w 0x13405e873a91df 0xe3c33f8a9507e2 0x99c13288ef10f6 0xbb410e820d1012)) (q (w 0xdbc0e981eb0c12 0x146c517804906a6 0x291c41e8519043e 0x146e0a588e3113e) (w 0x146c471c1c30f11 0x52e28c86030296 0xaf228dc0c70349 0xcbc31a48ef8652)))) (q (q (q (w 0x27562fa814a93a7 0x27361a983851399 0x2a4a509c2670169 0x18545414a47810e) (w 0x174c4d6864c94b3 0x83411e8265139a 0x182422082e505da 0x1464024835303a6)) (q (w 0x52c30d84ed0a3a 0x18222e9c385043e 0x28143c949ad85d6 0x27344e48827024a) (w 0x17cc40a86090ba6 0x74c0f589ad103e 0x87c0a385190092 0x2f22e9c9d50296))) (q (q (w 0x2a5433f8721009a 0xe7c1c7881307e2 0x1241a9836f03d6 0x20521cfc81f09da) (w 0x1954410839f0be6 0x99c13282c9104e 0x87440b820d0462 0x272417582ed126a)) (q (w 0x17f40e981eb05ca 0x87c0a3804906de 0x18242e989d50296 0x93c18f414b8a32) (w 0xe7e38485ba843f 0x12d44a645d38c62 0x14640a586028cff 0x14662fa88ac8297))))) (q (q (q (q (w 0x13e24e6c2df0c09 0x17d446f49d5899a 0x2a0e2f888de940b 0x2202544c3f109f1) (w 0x110422c4a8d8be6 0x274e26089d2951f 0x86254ac2670155 0x2a7e2a78a9d80be)) (q (w 0x4f24b0c9610b75 0xac2550c011001a 0x93431385df048e 0x2a8e05381a8849b) (w 0x18c2552c09d0179 0x1c242de4aa78b2e 0x2aa637f870c8e13 0x154c555c6610c09))) (q (q (w 0x8c411a8344955b 0x14001813c955f 0x2ace046818e9563 0x11b255ac5a90481) (w 0x1bdc5264ab78992 0x130c23646f7852a 0x11242384ab9888e 0x1ca255ec1311577)) (q (w 0x192202cc05f00b2 0x79c1584abf89a6 0xb52560c235052e 0x16ca561c0470092) (w 0x23d41cc4ac587f6 0x2b262ac8608958f 0x16ec565c6ff0de1 0x9941084acd8dc6)))) (q (q (q (w 0x2b36566850e959f 0x2b3a568c03b02b1 0x11c416a82d31586 0x15fc5664acf8256) (w 0x8c15a4acd8b2e 0x18e2569c0f302b6 0x18e637186ff0e1a 0x127456ac4230a01)) (q (w 0x2aa655486e295af 0x13fa372c6f50dc9 0x133427f46f5883a 0x2b3c09589b295b3) (w 0x107426484fe9367 0x2b6e24f8500959f 0x842370ca9b0dc1 0xb4c0e9825d024e))) (q (q (w 0x1d44ec4a9b85a2 0x237c26087ac95bb 0x840aa4adf913e 0xbdc10f4ae182b2) (w 0xae210fc2b50566 0x2b2c35d4ae381de 0x2b2e04e82708d77 0xc12572c20705a1)) (q (w 0x242c2314ae782be 0x8401182b89217 0x154429d887495d3 0x17a42f6888c95d7) (w 0x22242cb888495db 0x260e12f898295df 0x1162578c03d0a45 0x176c3234af381ee)))))))) (q (q (q (q (q (q (q (w 0x178c1584af58a4e 0x2be62208af295ef 0x257dc3d50a01 0x130c23946778cee) (w 0x2bfe265847295fb 0x2c062a685471169 0x2832581c20b05a9 0x4543d44b0586e6)) (q (w 0x2740d54b079072 0x2c2e04c80bc9613 0x263a1a2c2f70689 0x8ec18f498f8676) (w 0x2c3e13482d0961b 0x2c46306833b0c8e 0xa54472826505a9 0xd1647283451627))) (q (q (w 0xad258ac3830765 0x165c2dd4a3f947e 0x9e413b8736962f 0x1ace35a86b29633) (w 0x239235ac4110b7d 0x9c0c74b1b931e 0x2c7e1b98510963b 0x2c86260890b13a5)) (q (w 0xd12591c247051d 0xa541598b1313e6 0xa54588869c964b 0x10bc2aa83b29623) (w 0xec02080b4964f 0x50c005813e9653 0x2c0018102827f 0x2cae02282d08287)))) (q (q (q (w 0x115a371c6ff0dc5 0x9422c46ff8932 0x2cbe0918154965b 0x2842593c383164d) (w 0x2cc632586490b46 0x2cce2a8854d10ed 0x2cd614a8123127d 0x166c52c89391661)) (q (w 0x90419b86489273 0x9440f34b379422 0x10454a4b39804e 0x2ce60e88b38952b) (w 0xa82107c1d3041d 0x15ec30c42a183aa 0x16d62bb85b48c33 0x16ba2d8c5770b61))) (q (q (w 0xd4c1c645af8aee 0xe461a98390871b 0xe3a281c3570a05 0xd54226438f86a6) (w 0xdb61a8836c889b 0xdaa1b4c35106d1 0x74c106436b86a2 0x8460e98210841b)) (q (w 0x163a2d9c5770b65 0x15d42c8458f8aea 0x164e2ba85928b23 0x7a20f3c1d103cd) (w 0xb7459a41e983a2 0x260e0e88982966b 0x255a562c5771589 0x15c42c24b3b8cc2))))) (q (q (q (q (w 0x7d60e781f48b0b 0xdda0fbc1cf03ed 0x1ac4d24377869e 0x1bde16f86f6934b) (w 0x296a58fc52f163d 0xc5c1264a5b822a 0x8de11b8a08849b 0x2b32504c23f1581)) (q (w 0xf1c4814ac18a56 0xfb625f83ec9207 0x27ca476c26111d9 0xaec4d949f39626) (w 0x19d633a80009367 0x2337c66f0001 0x1b0c1db40018ce6 0x1b0e36283b68ce7))) (q (q (w 0xfba1dbc6c7076d 0x19ba1f7c70b0d92 0x1c1c339466f8e0e 0x637680008ce7) (w 0x1b0a33ac6d70ce9 0x216c00a46c38dae 0xf061e080148d8b 0x521aac3550029)) (q (w 0x1ef400a435186a2 0xd2e1a580148d8f 0x521a9c3530029 0xeec00a435786ae) (w 0xf1e1e380148777 0x52364c7f50029 0x210c00a46d790a6 0x1c1e42380148ddb)))) (q (q (q (w 0x52385c8670029 0x217c00a47bd90d6 0x210e42580148feb 0x52415c82b0029) (w 0x1d3c00a484790ae 0x212e42780148e9f 0x52408c8110029 0x1dd400a47278e4e)) (q (w 0x4e00983ca802b 0xf2a3bac7c10795 0x3c1e540098012 0xf2e3ee8774801f) (w 0x140a362c7dd0d89 0x72c363450383ae 0xd2e3df834a8d8f 0x1b221abc1d706ad))) (q (q (w 0x1f5436b46c98f66 0x1bb63e286ec8daf 0x1c2a383c7c90e0d 0x1fb43de470b8fd2) (w 0x1ef63f087f48eeb 0x20aa3e0c7cd1085 0x1f6442347dd8f76 0x1d3e3a2874e8fb3)) (q (w 0x20423fac7d11095 0x1c7439348118f6e 0x563b580148e3b 0x240a393ca1905ad) (w 0x2c476482b877a 0x3c00483549087 0x111448085a1108f 0x212c26788469097)))))) (q (q (q (q (q (w 0x111422185750b0e 0x211e24c8457121e 0x1174222836506a9 0x21ca425c49908ae) (w 0x79a427c5510a8e 0x214e15a8a3f0046 0x24007801310c5 0x4741a84857919a)) (q (w 0x1aac15f485b824e 0x3a433c71310bf 0x18a2435c4c5099e 0x240e2c788ed84ae) (w 0x117450cc3db0bba 0x1264566c90f08ae 0x2cfe1988910967b 0x185451f831f0565))) (q (q (w 0x263c1694b418bbe 0x39407a86c89687 0x9f42bf86b4968b 0x17b42f588828d6b) (w 0x204c1b9881c968f 0x192413683409693 0xad25a5c60d0db2 0x2d3e14a8b4d83c6)) (q (w 0x2d46410853f1035 0x2d4e29f854b10e5 0x2d56296853f117d 0x22e2481c9030c49) (w 0x13da5abc5e90bd6 0x11141a84b59883a 0x2d7622e892f16b7 0x17ac5afc5ef1035)))) (q (q (q (w 0x11541ed890296c3 0x2d8e24c89130c1a 0x2d962cd82010a41 0x4e45b3cb2905a9) (w 0x97c13580b496d3 0x2db601582b096d7 0x63a504ca09052e 0x2dc615c8b6f9672)) (q (w 0x163a5b9c40d0739 0x7cc1174b7584a6 0x183432441ed83da 0xac12981e6845f) (w 0x18a42ef82b10566 0x28241594b778c5a 0x12a40c64a09852e 0x2dee0f8850e96f3))) (q (q (w 0x12cc31a4b7d8b2e 0x2dfe07387068967 0x163c5c0c5df0c55 0x2ce4046808f056e) (w 0xa5c5734b83831e 0x2e1e5a3888a970b 0x2e262b885730b75 0x2e2e0e781cd0429)) (q (w 0x183c26b844713d9 0x112409780d493db 0x39c0ae8299171b 0x1b0c3758584971f) (w 0x41e08382be8b0b 0x1bae2a68543116d 0x18a25c8c4d510ad 0x17dc45b4b938c22))))) (q (q (q (q (w 0x2e5e5c38b47172b 0x79a000c0010d0d 0xbc1b44687848e 0x2e6e07e84569733) (w 0x7c42884b9d894e 0x2e862f58850973f 0x18d25d1c5eb1125 0xf7c3144ba58962)) (q (w 0x2e9e1bc88f087bf 0xe725d4c4a3128d 0x3fc22b46bb8d76 0x137426b88569757) (w 0x2ebe2cb850c975b 0x2ec610d85050b7d 0x234c004800f0ee9 0x21c03880be9767))) (q (q (w 0x2c2e0328b0a976b 0x2d25dbcb290095 0x29d25dcc099011a 0xafa53ac441039e) (w 0x4d44a54bbb8216 0x2ef6534888c9297 0x1f9e3e985f10fcd 0x116c1ee802906d1)) (q (w 0x26225dfc0fd031e 0x13742394989826a 0x2ed458588629783 0x2f0e2f888b69617) (w 0xae415b829505e5 0x2f1e1bf846c978b 0x1b62565c3391595 0xcf41174bc98ca2)))) (q (q (q (w 0xd3c1a68a149797 0x2f3e328822e979b 0x2f460e781cd042d 0x2f12000c00101bd) (w 0x177c31440df83b2 0xc9431a4bd3856e 0xe6e02f839a8c6b 0xd425eac4411735)) (q (w 0x103c1ce4bd7805e 0x2f6e10382d897b3 0x1b5a5eec0eb0dad 0x2f7e0048013001e) (w 0x1924326859b0cd1 0x77c029821a97c3 0x77e07f870a80a7 0x14925f1c6bf0e05))) (q (q (w 0x2dbc5e24be58b36 0x2f5e0e88bd697cf 0x12b25f4c10b0581 0x1b625f5c45907b2) (w 0x16244a44bed8b42 0x108405d4bef862e 0x4d436b4bf1813e 0x2fd6328893297e7)) (q (w 0x2f125fbc01306a5 0x2fba5fcc0fd0632 0x3c3e04bfb8ca2 0x226644c80130012) (w 0x1932341c6830739 0x4e42384bfd8bb6 0x17dc4454bff8702 0x300e48b894c9803))))))) (q (q (q (q (q (q (w 0xe62602c6e10431 0x23e415f4c0786be 0x2f1e2208bc69813 0x21b2605c36f08e5) (w 0x154c3044c0d8bee 0x11641ec8368981f 0x140758c1188ae 0x27c21080b69827)) (q (w 0x1b641368b36982b 0x22325f7cbef045e 0xb7c3034c178be2 0x286c37b81e69833) (w 0x17cc45c4c1b85be 0x11b4023813a983b 0x2abc60d4c1f88de 0xda21a2ca51068a))) (q (q (w 0x17c441e4aaf8012 0x2aba611c8351843 0x309622b845907b2 0x147a613c32b057d) (w 0x1ba2614c6450bb6 0x30b615e8c2b8d56 0x2eca617c33f1661 0x1e6a469c8d30026)) (q (w 0x180a5d9c87d09be 0x30ce32a8c318aa6 0x144261ac6550c05 0x301629881f1180a) (w 0x21ca61bc64f1291 0x153c5114c0d981a 0x30e6327822e9447 0x2da61dc5f71111)))) (q (q (q (w 0x7441584c3d8336 0x177c15a4c3f83aa 0x310e35b83769883 0x13ba622c38b08e1) (w 0x3fc00a44ef8d06 0x4d43b4468381fa 0x2fda623c0fd0d06 0x61a5fbc3790702)) (q (w 0x2ea624c2b71672 0x17c445d4c4b8506 0x20d2627ca2f189b 0x314e4178c518bee) (w 0x2324009800f0f79 0x315e60486ac98ab 0x22c262cc7131299 0x3ac1a94c5b8be2))) (q (q (w 0x317e2fb888c98bb 0x1b5a630c4411249 0x30ec45a4c638be2 0xde426e846c98cb) (w 0x12041b08bf698cf 0x35422c8a6108e2 0x110414c80eb025e 0x1941d94c6998c2)) (q (w 0x26041b683b098d7 0xd841e5835098db 0x135c0978c4708b2 0x31840c8846d08e2) (w 0x1a0a637c44118ce 0x124c1e5468381d6 0x31a2638c01506a6 0x31a60088b8f0f06))))) (q (q (q (q (w 0x11644ba836118e1 0x319c6308c6f0d06 0x1c2a634cc690882 0x280c1e54c6f8be2) (w 0x31c61ab835303aa 0x148c28f82690419 0x31d62f888d098e7 0x31de03284330765)) (q (w 0x31e61d989810875 0x31e663c83f30765 0xeb2281c5790a05 0xeb263dc3b3004a) (w 0x3ac22c4c7d86da 0x32062f9879c98ff 0x2db41594c838f5a 0x3216355861c96db))) (q (q (w 0x321e0f88b7d0dd2 0x1b64644c26d0b61 0xf7c61b4c8b845e 0x323e2f98882991b) (w 0xb0a648c58f186d 0x11241aa4c939856 0x11044c48c68992b 0x325e2d08a0a98d3)) (q (w 0x244a64cc08f031d 0x2ea64dc5870946 0x327e1418c9d813a 0x32862d1833f0c8d) (w 0x328e16f8b111835 0xaca652c33915c9 0x224a653c0fd144a 0x196c3034ca98be2)))) (q (q (q (w 0x32b633286069957 0x2932657c5f710fd 0x2c44651862704a6 0x189e16f864f0c1a) (w 0x328e59c85e5056d 0x2f62658c3f50b65 0xb6c41a405b80b6 0xca415f4bd98ffe)) (q (w 0xf6c1b44cb38216 0xfac1f3850c996b 0xd341ca884087d7 0x7c05d4cb7869e) (w 0x13542364cb9817a 0x2d962ab8b649977 0x145c65ec3fb0721 0x32fe06681708a2f))) (q (q (w 0xaca660c3030c31 0x105c27f4cc381de 0x2a2663c4d1198b 0x2a60d381a504d6) (w 0x181a2e9c5970ba5 0x195c3034cc98cba 0x25862bf89609997 0x333603a80f302b5)) (q (w 0x1172667c65f0c49 0x1c4431b4cd18932 0x104435d86b48e23 0x1aee28b86448d6b) (w 0x2bc2669c1251289 0xec0ab4af18076 0x4ac2374cd585aa 0x1ffc29f880499af)))))) (q (q (q (q (q (w 0x336e036815a99b3 0x11c266ec8f311c1 0xd5266fc12b1336 0xfe41c84ce180d2) (w 0x11c4672c46f19c7 0x4840ac4ce78892 0x18da675c06119d3 0x14e44004ced8b2e)) (q (w 0xbc0f34cef8fee 0x55401c815a99e3 0x33d61b281e699e7 0xad467bca3f03cd) (w 0x33ee04680be99f3 0x201267ec44308b5 0x52c2904cff8a96 0x27d4388414b8a3e))) (q (q (w 0x340647087118b2e 0x340e076806d02a1 0x341604e825d0169 0x9b45874d07841a) (w 0x34262208470961f 0x1b2267accf508b9 0x2942685c0ff01d6 0x143a595c2951656)) (q (w 0x2c443144d0d9552 0x842687c60d0c9e 0xfb41f74d11808a 0xdc6479859906e2) (w 0xfb6233893d0a19 0x11521f7c37f0759 0x2c3c5084d138882 0x34564c7864b0c92)))) (q (q (q (w 0x119267accf50569 0x9741084d1791e6 0x346e24c862c9a33 0x18ca68ec42f0bb1) (w 0x4e46844d1f9552 0x348e09982d49a43 0x4e423984cd0689 0x622692c2951586)) (q (w 0x10bc27f4d27832a 0x34ae0e782bc9a53 0x2142696c11108c9 0xcac4344d2f8bf2) (w 0x34ce2fa88649a63 0x17cc4224d358cba 0x17ec4224d3790ca 0x115401684569a73))) (q (q (w 0x276603989d89a77 0xae4159829917ad 0x34fe2f888509a7b 0x34c627d86571a61) (w 0x1b5233dc4b50cf5 0x168c3254d4190be 0x351621784f69a87 0x351e07d836508b9)) (q (w 0x13f26a4c5ef101d 0x353632f8d4b886a 0x147a6a7c60d0c99 0x166c3224d5186f6) (w 0x355622089149aa7 0x3b46abc06d02a5 0x2a262648a889ab3 0xe626adc0931209))))) (q (q (q (q (w 0x133c3254d5d97c6 0x241a54d5f8b42 0x358e20e8d618026 0xd341a785510731) (w 0x359e2d385269acb 0x358a6b4c34f173d 0x2f8c2ff4d638852 0x2f8e02f85511aca)) (q (w 0x192a6b2c4d30c95 0x18aa6b5c5a109c2 0x23cc6964d6d894e 0x31ec63e4d6f8df6) (w 0x3474217858718fb 0x35c630689a69a3b 0x35ce2cb8d1f0a19 0x203a6bac1c71099))) (q (q (w 0xbb44b14d778bf2 0x35ee2fb88509af3 0x2112650c60d1941 0x107c27f4d7b9af6) (w 0x11bc1fc84709afb 0x360617582b29aff 0x35f26c1c55f1869 0x6f43a64d8589a2)) (q (w 0x362625189749b0f 0x203a6c5c5590c05 0xf6422c4d8d9a5e 0x2fac22b4d8f88ae) (w 0x364669f886497d7 0x11ba6c9c38511e1 0x14f46b44d9589b6 0x36660e3874c9b2f)))) (q (q (q (w 0x366e1bf85591301 0x358a6cec5950a19 0x26b44074d6390b2 0x195c3014d9f8bea) (w 0x4544ef89109b43 0x2aa42864da38652 0x35ce1a78d729b4b 0xd3c2cb8da5154d)) (q (w 0x369e19586329b4b 0x1334424811108d1 0x1c3436681b50f2e 0x2eea234c34f129a) (w 0x198430146cd8662 0x36a619588fe9777 0x21026d5c5f110c9 0x10d427f4dad942a))) (q (q (w 0x30142b582770e4a 0x2144109834f0a12 0x11b4023846e980b 0x36c61ed858e9b5f) (w 0x36ce09a838708e5 0x35ca6dac4411b5d 0xffc2d94db78a6e 0x36e6291851f0412)) (q (w 0x11cc1f98447001d 0x1141d9898108e2 0x4d423a4dbb8076 0x36fe02284709b7b) (w 0x14926e0c5a90681 0x23d46964dc38b2a 0x153c02f8dc58732 0xba417587f30e9a))))))))) (q (q (q (q (q (q (q (q (w 0x36426e3c34d069e 0x1aac6134dc98cba 0x101c25884f69b97 0x373e2e485009b9b) (w 0x32263228c890c91 0x35cc3f985291255 0xcac6db4d739b6e 0x25ba6e8c7f31b6f)) (q (w 0xb226e9c32b03e2 0x7c452942c983e2 0x375e17686069bab 0x376632a867f10d1) (w 0x11742f286210565 0x2e844304ddb95e6 0x377e2208ba89bbb 0x25ea6f0c38708e9))) (q (q (w 0x37962208de381e2 0x17fa6f3c5dd0c51 0x16843254de98df6 0x37b62ee8dae9bd7) (w 0x13e26f7c4cd1295 0x3c6b14df18846 0x21a448e87969ac7 0x37ce26284c71092)) (q (w 0x38c14c844901a9 0x111422b4df5823e 0x35860078d609bef 0x358e20e88591ac5) (w 0x17526b0c8591ac1 0x9642c84df984be 0x130c2648d608b23 0x131430984869bf7)))) (q (q (q (w 0xfcc1fa864a9bfb 0x4544ef8b3e9bff 0x11542ee862493bf 0x34da59fc3d107aa) (w 0x181a69bc497093a 0x380e6e48e0185d6 0x380c4078d350a01 0x34dc2804e039a6e)) (q (w 0x195c23488689c0b 0x380c3a684b11c0a 0x380e24f84f888d3 0x38165d08dc910c1) (w 0x154c4208d9710a9 0x34dc27b4e078abe 0x218441484691c0a 0xbac6c344699742))) (q (q (w 0x1dcc2508daa9a6f 0x21246fd84f71a6e 0x21442ac88411b8e 0x26642948d6910aa) (w 0x218441488511aee 0x363269bc4691742 0x34dc3f98d8785d2 0x34de5d088610c0e)) (q (w 0x180a613c111184d 0x34de5d088611a6e 0x371e40782e91ba1 0x37465d0860310c1) (w 0x1aac5f489a30f2d 0x1fcc0f88d690dd2 0x363417582e90e9a 0x14a441488691996))))) (q (q (q (q (w 0x35a65d088611ba2 0x2e844308d2f1b8d 0x16f2697cd691052 0x181a6b4c27d0822) (w 0x34be5d088611a5e 0x181c1758bcd0e99 0x21443f985f9101e 0x21542ac855b1082)) (q (w 0x34dc35c8dd11a5e 0x1e5a5e6cba110c2 0x131c4efc86913be 0x34be258834f098a) (w 0x358426884cf13bd 0x2124258834f1a5e 0x17c42049df9bf6 0x1d34301855f180a))) (q (q (w 0x301617482eb0fe6 0x203c69c84991a65 0x21544ef84f7180a 0x11a45e6885d1862) (w 0x181c4148ba110c2 0x2172234cba110c2 0x372423449df9ae6 0x36ba234cba110c2)) (q (w 0x3941a54bcd888e 0x34be24c8d7a980b 0x215429385db1205 0x266410c8d9703d6) (w 0xe5c36086b90d36 0x2104392827b00ba 0x107c1fa83f110ba 0xd3c6b08d63082e)))) (q (q (q (w 0x9ee32e8407069a 0x189412b85c90b1d 0x34bc13d860f0c52 0x11a441486030a52) (w 0x218469f88650cba 0x37ec6f9427b9742 0x19842b08602872f 0x1c965d088610b93)) (q (w 0x1fcc5d08d8710c1 0x2e84430860704f6 0x34ce2ad86089a5f 0x203c4ef82e910aa) (w 0x13d469a88691a62 0x1c9469789df8cae 0x2e844308829072e 0xe5e13d87f308d2))) (q (q (w 0xfcc4ef8d870c0d 0x20a41cb8d611ac6 0x1fcc2348ba110c2 0x2cfc6bd427b84f6) (w 0x11a413d8d9107a6 0x9ee5d088611b92 0x9ec42682eb1b31 0x17e44078607072f)) (q (w 0x9e42de446990a2 0x23d647a8cb68e4b 0x14424efc54110a1 0x9ec6ba4ba19332) (w 0x34c622489429a5f 0xdfc6398dbb0a45 0x26b46c64d358ab2 0x34be2ac8d2f0e9a)))))) (q (q (q (q (q (w 0x9ec4268d791b31 0x34bc42a8db70fe6 0x2194234864f10d2 0x552697c8291a7e) (w 0xe5c3a6877301de 0x17e440781c70386 0xe5e13d884d10a2 0x1aac1cb8105057d)) (q (w 0x10341958cb70d82 0x34bc13d884d1082 0x219432788691052 0x299a1cbc4691a7e) (w 0x277c1cb4469870a 0x30121cbcd2f1082 0x1f4429477381ea 0x196c2af860293bf))) (q (q (w 0x17e4700880e94cf 0x4945304c0590a2 0x12c43cb88451092 0x253447e85f31bb2) (w 0x196c32a886510d2 0x381c372870f180a 0x213441485610fe6 0x1e5e1cb885d04f6)) (q (w 0x217432d88651b3e 0xe5e3cb8603072e 0x1e5e216808f017d 0x9ec42683971b31) (w 0xe5e3288ca084f7 0x3772414c65117dd 0x17ac430427b84f6 0x23f60948470908b)))) (q (q (q (w 0x11b25f7c37b0765 0x80c1144c058722 0x32de2f788609943 0x11ba697c0f712e9) (w 0xa7416a4d37888e 0xb9465b880e9a73 0x358e13d8cb785ba 0x49c6b9c06902b1)) (q (w 0x33560938cd49aeb 0x49c690803d02b1 0x365e32786069b0f 0x14a46d24d919b22) (w 0x18246c88869096a 0x103447a84609b33 0x366442a85591082 0x14a46c88869096a))) (q (q (w 0x2144422834f0c12 0x181c32d8daa9083 0x364632d860491eb 0x21742f588f510c1) (w 0x9ec65b88511082 0x11646c387729083 0x21246b1827b0882 0x36aa420cd7b1082)) (q (w 0x214413d82e51992 0x1dca420c841109a 0x126422a485d8092 0x2144420884491eb) (w 0x211610082d49083 0x2c9265bc0f70569 0xbc42d8d639636 0x1efc07b8cb7147e))))) (q (q (q (q (w 0x9ec14a884110b2 0x9401681569b0f 0xec01e8cde9b33 0x367e1de84e899bf) (w 0xd2c3b984451b1d 0x21542ac820b06d2 0x9ec1a781eb0a22 0xd221a5c5291082)) (q (w 0x12c427c485584e6 0x9ec16e8d869b4b 0x28fc6b14d499a92 0x203c14a82dd01ee) (w 0x9ec42c87bf0bde 0xfe42488d608f7f 0x11bc23884571b1e 0x203e69f88650882))) (q (q (w 0x216613d82951b19 0x279c36886e50695 0x9ec1728609069e 0x11c442e880e8697) (w 0x36641a588490882 0x21a4664884d1082 0xb9469f88651b2e 0xd2e13d87bf10c2)) (q (w 0xb941a5885905a9 0xd2e13d87bf10c2 0x352443086711aed 0x4745eb877310a2) (w 0x210413d834b024e 0x1dce2a98d908697 0x5621a5c34b1af5 0x277c0ab47bf80fa)))) (q (q (q (w 0x21062678bec901f 0xaca426c33d05b1 0x2f8c3a6485985b6 0x1c41d7485d8696) (w 0xee420e8c9693bf 0x4c38349e78cb2 0x221e443800f0012 0x28945c2c3371709)) (q (w 0xa2414182411422 0x38c079870697c7 0x11bc1c58c9497db 0x23c0c44c9588e6) (w 0x98c2d94c97893e 0x7f4140822a9a7f 0x144412d81f49a93 0x3f415a41f58a1a))) (q (q (w 0x1c626b0c29505be 0x278a6b1c1c90376 0x152c2ff4d77838e 0x3c009874e9af7) (w 0x19e26c3c75f0012 0x146a33cc44501d6 0xc040b7451b818a 0x17743298abe8603)) (q (w 0x105c211800e957f 0x14e42a588be9b1b 0x36ae4c78a5c8a97 0x23e46dbc111057d) (w 0x371e17b82409b77 0x3726314862504ae 0x3156464800918a9 0x374601580210449))))))) (q (q (q (q (q (q (w 0x54a65dc4471975 0xc040d24dd98242 0x37ce0798a3e9bbb 0x251a6fdc12b08e5) (w 0x100c2d84e05892e 0x12d42314e0784de 0x1f2c26f864a9c13 0x1e3419081110b2a)) (q (w 0x34ac160850f0fd6 0x23e44cc861d17d2 0x1f5c13c8b8b0d26 0x14a42af85590fbe) (w 0x17dc3e34e0b839e 0x1aa44fa84629c1b 0x23fa707c911022a 0x274a708c6ab0e26))) (q (q (w 0x24f42334e13922e 0x2e2a49ec373163e 0x6ec3e74e1584f2 0xb7c19c878d1992) (w 0x71c66487ce9c2f 0x383270cc74305be 0xacc3e98e1901ee 0x72c3ed8e170d3a)) (q (w 0x1b1a0e5c2df052a 0x71c3a1811d15a6 0xb7c595865d0f9e 0x181c0e58a51052a) (w 0x9246e841cb85be 0x72e0e587e69ba3 0x2d32706c12b08e1 0x17ac3e94b4d81fe)))) (q (q (q (w 0x72e0e58e178fc6 0x8a270cc5ed0f8d 0x2c8270dc1e30042 0x12c4231410d821a) (w 0x387e2a387d29c3b 0x18c2710c4350179 0x1a8c30e4e23896a 0x389e66487e29c4b)) (q (w 0x385a714c54d1c29 0x12646974e2b85d6 0x38be2a287d29c5b 0x1fac19084cb045d) (w 0x38c60e7861d1a56 0x143a70cce2d1c31 0x389a719c6a70dca 0xad270cce2b1c32))) (q (q (w 0x332470b4e278bca 0x38d629f87d29c57 0x1f7c3f58e251c51 0x38960e7865f0ca6) (w 0x1e343e384d31329 0x187452d85ed0fd6 0x38de0e7869311f2 0x2400780130d8d)) (q (w 0x140420083e108ee 0x10d471080bf09fe 0x13413982770e36 0x38a45e88b8b0fbe) (w 0x387c71287db1c6e 0xbac17387e30f62 0x1ee470c87cb1c56 0x23e46f4471b8396))))) (q (q (q (q (w 0x38d40e78b8b8c3a 0x194c3f187df0fd6 0x72c3dc865d0cbe 0xb0408887ca97a3) (w 0x2c9a6f4c1cf1c62 0x1f5c3ef86c700d6 0x14b429f80eb0f62 0x31843e986ff0a8e)) (q (w 0x387427b4b278882 0x38d43ef4e198932 0x1f2c0888e19085e 0x37a435489f5164e) (w 0x1ee438d874317a2 0x2c9e2f687c70396 0x17fc5938e2f0f85 0x2f446f488f90df6))) (q (q (w 0x72c3dc871b0e86 0x2f442948602964f 0x180a6f4cb270fc6 0x386659387e317a2) (w 0x2c9c3f18bd11c15 0x1ee438d87431c32 0xc846954e0b8396 0x1e343f584d31872)) (q (w 0x2c9c3f18be90c3a 0x17c10b869311f2 0x73c6f48e0b0f86 0x1ee438d8743039a) (w 0xba430341cd8396 0x2c9c3f181cd0f62 0x1b4c23141cd97a2 0xbac0e387428da7)))) (q (q (q (w 0x1c6e0e687cf0c0e 0x1ee2179c21305e5 0x385a3e1c1cb0656 0x166c52e471b8e36) (w 0x18046dc8c72964f 0x1f7c70a87b097a3 0x17fc3f1865b05d2 0x1a9c47c86970df6)) (q (w 0x165c6864db98e36 0x385a686c1cf11fe 0x3fc2344de98c9e 0x110460986c708da) (w 0x1f4c2fb87c71b6a 0x12c425a87cb1592 0x1ee43ed81cf12de 0x1f5c0e687cf0396))) (q (q (w 0x1fac333832b1a1a 0x1c6c0e681cb0f72 0x11a638d8de90b6e 0x4443e584df14e9) (w 0x38a43d882e70e86 0x1e343e387050d36 0x1f8c19485ed0bfe 0xb043e187eb0c9e)) (q (w 0x73c2348db91a56 0x11a638d81cb0f72 0x19443f18b8b0fd5 0x73c23487df0cb6) (w 0x72e38d81cb0f72 0x385c0e389ad0e85 0x72c29481cd0f9e 0x73631c850e8397)))))) (q (q (q (q (q (w 0x18120e5c1cb0fcd 0x12c455341cf8caa 0x143e25a8a0088d3 0x18e629083fb071d) (w 0xe0c29146c79282 0xb8c304471b8406 0xf8c12c858e8e87 0x1ec61728cc88f1b)) (q (w 0x116a3dcc65d0c05 0x17e43da47c38bba 0x19ec70441cb8396 0x1f4a3dac1110cf7) (w 0xfcc28041cb8396 0x1f2e08f8d308f8f 0x17442ec83f50b69 0x161c21485d88ba3))) (q (q (w 0x1f3e22086fe8bb3 0x1d323e9c4311769 0xf8c2c8434b8696 0x1d3616f8b2a8b23) (w 0x2fb23ebc651164d 0xb6c5a747db81ee 0x1f8e29685108fbf 0x2cfa3f3c4411b29)) (q (w 0x155c6a447eb87a6 0x20ae248882a94eb 0x2eba593c53716f9 0x18345a04b2b8a56) (w 0x2d060058ce6967f 0x311a5a7c60d1919 0xf144f34b7d818a 0x210e1e1884293cf)))) (q (q (q (w 0x2d8a423c659108d 0x3dc5ae4b638ca6 0x15c62b8858496bb 0x1ad22c2c2df1a1d) (w 0x12fc1b846b58a82 0xd1616f834486e3 0x34725c5ca3f19e9 0xc0424baf8cbe)) (q (w 0x8c414940838106 0xee421e40858522 0xf0c2754291887e 0x14c45bd429389ce) (w 0x10fe2228c12887b 0x3402273c64f169d 0x10241b844eb896a 0x2d3e16f8d2486e3))) (q (q (w 0x151e29d85471161 0x63255dc0c51575 0x25e25bdc3d907ba 0x2ed625380fd121a) (w 0x1d425f6caeb19dd 0x163a4f2c05913ca 0x1e340c74c1387c6 0x323632986d8988f)) (q (w 0x1812673c6591a95 0x12544bc4cef85c6 0x15846c849798c1e 0x34061ed862c99eb) (w 0x1402483c9071a59 0x4242324d0d8862 0x15846774d0f86e6 0x34761b9850c99df))))) (q (q (q (q (w 0x1e8a692c1110291 0x22cc5ef4d2b8982 0x162418b862c97bf 0x123424e8bde9a63) (w 0x95c6e48b309a93 0x2f7c26286d90b46 0x35244a886250b0e 0x18343ea88b31082)) (q (w 0x330e1738cc29663 0x3526094811f0ee9 0x3172232c37308c9 0x1a1406e4c5d81fe) (w 0x336a06ec1cb0cd6 0x38c0aa466b81e6 0x33dc65b4685823e 0xda422d4cdb81ee))) (q (q (w 0x12ec25b88a099ef 0x1e7c25a87ae9a97 0x151443b4d4b9a96 0x19326cacb53116a) (w 0x46c3fa4db98b52 0x16541384de98242 0x149c2bb8ab49c17 0x1f1e3e384fa956b)) (q (w 0x18aa70ac64f0db1 0x127c27e4e178942 0xa5442c4e198852 0x2a8e19f8aa290b3) (w 0x315e1958c570691 0x62c13582551b8d 0x9ae0d381a50312 0xafc15e80350231)))) (q (q (q (w 0x13340978c94806b 0x18da08cc011000a 0xdfc55c47098e12 0xcc408a82c29b8f) (w 0x277e1b289de9c3b 0x22318c4bd0c61 0x2f2a70fc42b083e 0x178422d4bcb8ca6)) (q (w 0x7b60e581ec9c4b 0x19da337c1cb0cdd 0x72c33a46778396 0x1a7e0e5869e8ceb) (w 0x2350c1cb0d41 0x11dc27240018396 0x38a607486c88397 0x2222715c55b1161))) (q (q (w 0x33ba717c88d0cb6 0x11dc2744e318cb6 0x38de2ad87429c6b 0x38e62cb852b0399) (w 0x16f271dc40d0e11 0x12d431b4e3d881a 0x2400787f49c7f 0x361a720c8a70026)) (q (w 0x361a721c4a9092a 0xf646804e45899e 0x391e1e983ae9a03 0xd846c78d3b0042) (w 0x392e2ef86249c93 0x95e12c8257031d 0x149412cc1d31439 0x393616e8b12943b)))))))) (q (q (q (q (q (q (q (w 0x34e069848302dd 0x11ca241c12b14c1 0xc72727cc950722 0x286a728c2310476) (w 0x30c06e4e5385b6 0xb4c0fc89fa8187 0x193206ec2e305ae 0x3d422e49fb931e)) (q (w 0xb6c5a64e5586ca 0x396607f845a9caf 0x86a72dc03d071d 0xe2c6de4e5d83ba) (w 0x283608a8a0c9b7b 0x397e0ac80c502b5 0x522730c1f10579 0x11046024e638d1e))) (q (q (w 0x302c2894e659b6a 0xb4468882d28a27 0x34462f58bde9817 0x399e1e483c5077e) (w 0xefc1e485f117bd 0x11410643bf878a 0x2b460228ad08793 0x39a602380430635)) (q (w 0x31e01680c706a5 0x2852735c1c70ebd 0xb7466d4a1586b6 0x126c27e4e6d852a) (w 0x233673388cc9cdf 0x23d2642cc850e09 0x110469d4e678882 0x11ba739c4991ce3)))) (q (q (q (w 0xa54168499b9336 0xefe1df88d09ceb 0xeca468c1c7114d 0x17e44594e7780f6) (w 0x7c430e481f903e 0x39ee3828e798d56 0x1b1273ec2e50c0d 0x27643624e7f81c2)) (q (w 0x23da4ecce5f19d6 0x245c47f48f7822a 0x3a0e02f821a9d03 0x17fa37ec6fd0bfd) (w 0x1246df4e859cf6 0x2e865d086fa9b7f 0x388a743c0490721 0x242e25a81111216))) (q (q (w 0x207a711c0f70565 0x3a26304881f85d6 0x3a243af865d11a1 0x1a42468cc750c06) (w 0x34720fac1f50cea 0x142c4b74e899332 0xcac48584b50d9e 0x234445946cf8222)) (q (w 0x1e0c03c89d891a3 0x70c3af87350f4e 0x229c0e381c90376 0x31d440186070cba) (w 0x196c63a48039166 0x232646488b30c0e 0x33ac56e8e5f0d89 0x1cd43d3878300f6))))) (q (q (q (q (w 0x1d7c0e481bb0386 0x2b4410846c5838e 0x5545708e7e9217 0x149c106812313b3) (w 0x8f42bb8ceb071e 0x200c1098579078a 0x1cd40e3875f0d8a 0x1e0c0dd87a70392)) (q (w 0x33ac4ec423d8386 0x1cd40e3875f024a 0x1e0c0dd87a70392 0x8f42b543c58386) (w 0x16dc401821311a2 0x8f61e288c90d8a 0x31d21e2ccdd0ddd 0x22cc11e88a71992))) (q (q (w 0x15de433894c847b 0x18922bcc32b0222 0x15d62ba857b0942 0x15ee1b9897d154d) (w 0x229c2ba81bd0f05 0x8f4300875f1cd6 0xd221dfc3bf11a2 0xe422bac8ff129e)) (q (w 0x207c1df46c58086 0x126c4ea423d847a 0x76c13a821a877f 0xa740968a8083b7) (w 0xdd43f14735888a 0x8f446641f383e6 0xdd61928632847b 0x16f21f3c3e708c1)))) (q (q (q (w 0x9e42df475f8b32 0x1e9e13c83488f07 0x200e084810f0ced 0x239240fc1f10585) (w 0x19a432548a785b6 0xcb4192869e9167 0x2326012815a864b 0x542466c02508b9)) (q (w 0x245c55348d190a6 0x5224bec6fb129f 0x1b5a027c04f021e 0x2f2a087c0f901ce) (w 0x194c11749d989a6 0x10413382109503 0x2f2e426833d0356 0x1da24d3c65f134d))) (q (q (w 0x31d63b8878b109a 0x228c45c8b311175 0xedc25e863499bb 0x18d62698bca897b) (w 0x192a5e5c4d319cd 0xb0a735c33d0cb2 0x9f42df450b8a16 0x1d943298d709cff)) (q (w 0x1d243ab87670e7e 0x3a2e59a87a09ae3 0x3a3607782dd1315 0xb52745ce8b1065) (w 0x9e45c44e8f85ba 0x6400d821a9713 0x6e14a8e8e8033 0x1e8a748c0990095)))))) (q (q (q (q (q (w 0x20d445188bb13b2 0x228c250877e9d27 0x21c425087769d2b 0x1eb425087689d2f) (w 0x3a6e02082109d33 0xb4274ec60f11a5 0x1d5a74fc1d503a6 0x16a46464e8b9d16)) (q (w 0x3a8e08982be9d43 0x1c9a120c23d0481 0x8f44f94727847a 0xc4e11e831293e7) (w 0x282a512c23d1449 0x8f449c4a0b847a 0x260e11e89829273 0x1a724c7c23d131d))) (q (q (w 0x8f459b469d847a 0x2c9611e8b24966f 0x2c6a588c23d1621 0x8f45a14b1b847a) (w 0x2611e80089687 0x4a007c23d001d 0x8f44354013847a 0x20a611e882890d7)) (q (w 0x2aba612c23d1849 0x8f46534aaf847a 0x189e11e8626994f 0x2fda2c2c23d0b09) (w 0x8f468a4bf7847a 0x372611e8dc89a2b 0x36aa69ac23d1a69 0x8f45f14dab847a)))) (q (q (q (w 0x363611e8d8c97c7 0x9aa70fc23d1c3d 0x8f406e426b847a 0x27ee11e89fa81bb) (w 0x96250ec23d1439 0x46c385423d847a 0x206474588ae84b3 0x3a9600488109d17)) (q (w 0x1e2a753c13305ad 0x3aa63b88769166a 0x163a193c3270d3d 0x2fd431583e304ae) (w 0x4c3ee469f831e 0x165c3924eab8012 0x3abe009870a9d5b 0x108c20b8d8d0012))) (q (q (w 0xc64306869e9d63 0x108c20b88d28d3f 0x4c00787d89d67 0x3bc34f4eb58012) (w 0x2f962ab8be49d6f 0x3a96009800f1d49 0x3ae60ea81d10569 0x1b2275dc10502a9)) (q (w 0x350a75ec0090026 0x3afe34e8d43867e 0x2d2a760c33f0481 0x37740d54ec3852e) (w 0x3aba6eec121014a 0x1b5a757c009001e 0x12746c34ec5825a 0x8bc2d485a71b92))))) (q (q (q (q (w 0x194c3068745191a 0xd1e1a385be9d8f 0x192a764c43109fd 0x36c3ac4ecb867e) (w 0xcfc6dc40db9036 0x194475f8bf49b73 0x263c512897297eb 0x6e438a49738676)) (q (w 0x3a3e0ff8e8e9d7f 0xc4c766c27f0169 0x21c0c4818f0326 0xa0414382409d9f) (w 0x2340af82409da3 0x3b4e189818f0316 0x3b5619c83330481 0x8bc52e83ff09c9))) (q (q (w 0x7ec051804a9daf 0x4c00780148147 0x57413541fb8012 0x39c07c874e84d7) (w 0xa547474ed98e7e 0x10bc2b185d69d1f 0x3af60078ebc9db7 0x2112755c00f1d55)) (q (w 0x7fc7534845852a 0x19c09081509d4f 0x9ae08d826a9dbb 0x3b7e09681330fe9) (w 0x3b8645c898b0efd 0x3b52135c01104d5 0x3b8e34e8e5303c2 0x3b9626384d11d49)))) (q (q (q (w 0x902773c65f16b1 0x118250bced5142e 0x3ba61b98ac7958e 0x7443db86710fc9) (w 0x4cc09688629dd7 0x156c31c85229ddb 0x3bbe56285208c73 0xb441128249131d)) (q (w 0x1e240e188ac9de3 0x242619089089de7 0x33ba6e8cdd11da9 0xd542f34ef58cc2) (w 0xc09381029def 0x381c0d44103818a 0x24ce32789329df3 0x22d40998d2b0af5))) (q (q (w 0x1812695c8b10dae 0x34ac32e8efb8ab6 0x6ec4514d2b9dea 0x1b5c0998d2b0f46) (w 0x3b8407c80e71172 0x7fc0874d2b82e6 0x5cc7708d2b05aa 0x1b9468e410f852a)) (q (w 0x38ac23285970da2 0x22e445a865d139a 0x228a695c1051dea 0x17dc3bf8e2b8386) (w 0x17dc45b8d2b1dc3 0x3bca695c5ed0be6 0x22d42b08d911dea 0x1444372870f11fe))))))) (q (q (q (q (q (q (w 0xc8445881eb06e6 0x34ac4228a5105aa 0x17dc45b8295021e 0x17dc43985ed0be6) (w 0x7362cb81cc821f 0x17dc45b8963021d 0x28ac303410f8bda 0x17cc2f688b7021e)) (q (w 0x43e2fb881b0bee 0x43c17182db1045 0x484431410f8bda 0x167c2904d2b8236) (w 0x3bf624788569de7 0x3bfe20f842b10ad 0x2e161208a111709 0x140233ec67d1a59))) (q (q (w 0x134442b4f01886a 0x3c162688ee69e07 0x240c31283d509f9 0x3c1e306865309a6) (w 0x2b8a5dcc0631771 0x97c0d54ae38632 0x32862ae8ca09e13 0x1f72785c5ed1729)) (q (w 0x19c6744f0d8236 0x2aae2b08aaa9e1f 0x289412082971985 0x1b5c08d87a29e23) (w 0x3b7676e87a29e27 0x3c560778a250571 0x189278bc5f3144d 0x38aa57dc90315f6)))) (q (q (q (w 0x17dc571877f1992 0x98c033822a9c57 0x7f42f185210c72 0x7f618c8f111986) (w 0x7f2648c4e71921 0x7f62ad81e103a2 0x1b5c27583311db9 0x324414c88b11176)) (q (w 0x117c18c8cc303fa 0x228c43981e303c2 0x3bc67a88b51992 0x332445181c30efe) (w 0x43c71585f7106a 0x3c2c6bc8f171e16 0xcc673186d483fb 0x22d2275c6ab184d))) (q (q (w 0x3bec458859719ea 0xc8415f4cc38cba 0x22ec30686471c57 0x1b9468e85951986) (w 0x119436a86d10d56 0x44432e8efb1162 0x398e25a857a9987 0x34cc45d88b51162)) (q (w 0x330c4518d9719ea 0x17dc43988350eb2 0x7f4785810f1e2e 0x1b9438788fe821f) (w 0x1ac65041fd8656 0x330e32789929943 0xae414b81e10481 0xa145dc4edd8566))))) (q (q (q (q (w 0x3c462fb88a29773 0x43e7858963021d 0x4a785c11b1021 0x291278cc48f093e) (w 0xba45ca410f821e 0x1932087c5ed021e 0x43c5224f1b8b5a 0x291625084fa821f)) (q (w 0x1132617cc2f166d 0x127c77e444d8196 0x35066a084649dfb 0x3c76246849d1d49) (w 0x2c8278fc5fb021d 0x48412c4f21820a 0x3c8e1b98b2a84b3 0x3c960d58e070c99))) (q (q (w 0x372793c15d10c5 0x48478640dd9daa 0x48408d87749e1b 0x2b0e56183529e53) (w 0x3cae09681330e15 0xb62796c3291c1d 0x10a42804f2f8672 0x3cce1768aaa9e63)) (q (w 0x347279ac49f1b0d 0xb8c77d4f378b2e 0x3cee2f185269e73 0x370a79ecac51281) (w 0x1a041a44dc386de 0x123424e88568d03 0xc8e19183269e7f 0xc9e2d4833f14b9)))) (q (q (q (w 0x3b3a7a0c32f19d9 0x1e43dd8f0d01da 0x3c3617186069d9f 0x37227a1c3130c51) (w 0x8bc7638ea1091a 0x148a763c7450c1a 0xdbc5294f4586f6 0x294e290851f03d6)) (q (w 0x8ba7a3c5531161 0x3d26306864707fe 0x1b4a198c33108c5 0x28ca369c11103e2) (w 0x16742924a339672 0x3d3602285229e97 0x1fda580cb0119b1 0xdbc6364cd99666))) (q (q (w 0x3bbe77785229e9f 0x1bb2160ce330581 0x38ce0098009001e 0x3d4645a85331161) (w 0x234a7a5c37b1e95 0x9027a9c59b0b3a 0xcdc1204f558b12 0x154c2aa88789eaf)) (q (w 0x2a961418aa49eb3 0x36aa2cec59d1aa1 0x16942e74d518b46 0x3d6e6c188128b9f) (w 0x1df27aec5c11b55 0x12543154f5f837a 0x7ac6e14f618c1e 0x3d762c48f5c9b87)))))) (q (q (q (q (q (w 0xb22760c3371d81 0x12844a84f6386e6 0x2cc632d8b309ecb 0x3d9e3b08e7d1071) (w 0x39e673c871319d9 0x13da7b4c5b114b9 0x3db620b8f6b89a2 0x2fc05b8261051d)) (q (w 0x1c9e76a87269edf 0x3dc6172812302b1 0x33b27b9c2e5165d 0x2b5c7724f758d4a) (w 0x331e6638f1d09f6 0x22ea7bbc3d51205 0x3d247b44f798bf2 0x3dee17b831c9ed3))) (q (q (w 0x3cba7bbcf770c49 0x41433d4f7d840e 0x1a6634c8b729eff 0x140427f849d1dc9) (w 0x12040b84f818cba 0x395e14a8e568903 0x3d2a422c2db1089 0x194c4204f4b8aaa)) (q (w 0x2a8e2708aa29083 0x2e222ecc65f0bb1 0x19846944b898a9a 0x16762aa859c9f07) (w 0x2c5a414c4df1051 0xd2c0614b178a66 0x2e165128b848187 0x3d7261fcc3f1db9)))) (q (q (q (w 0x3ae44f945c78b8e 0x3b0e14a8ec293e7 0x25ca6eec00b1bb9 0x3ae4592497385b6) (w 0xf9e1f483e69dbb 0x115a1f4c31912d9 0x3f425382b30bca 0x14bc68e4f5d8632)) (q (w 0x3e1617489629a3b 0x9aa6eec3c31bb9 0x194c763426b81c2 0x3b3e0918ece9d8f) (w 0x290416f8d971461 0x3e2632e8d8a9f0f 0x27a27c5c2eb1591 0x3e3e7888f8d838e))) (q (q (w 0x1df47c8c1bd0ead 0x30dc1298c909f27 0x37227cac31915c6 0x332a750c22f1d42) (w 0x362c51c4f9785d6 0x38aa7ccca310c9e 0x12c4345822f11f2 0x349602f8d24845f)) (q (w 0x444692822f0661 0x31444f4822f80be 0x1dcc51d43318c9e 0x3c42198c33105d6) (w 0x193c1174a3b838e 0x134c7968740845f 0x31441178ec70962 0x70c3bf422f9f1e))))) (q (q (q (q (w 0x3b827cdc5f71d8f 0x8bc1758ccb1f2a 0x3e6451883310b6e 0xcc62fb87fe845f) (w 0x8be5208f87045e 0xb0425885951c29 0x1b4e0f881110da6 0x22d27cac5f71161)) (q (w 0x1b4c29b85311662 0x27a46288a3b1f2a 0x8bc7c38a310662 0x1b4e1758d96845f) (w 0x8be5208a31045e 0x3e6a506c3291419 0x2cc60e389e91d1a 0x2dde18c84a116ed))) (q (q (w 0xb7c5988cc91e21 0x3e247884b319482 0x3e1e62881110cf6 0x3e66088867b1e21) (w 0xcac52284b1123d 0x3b2438b4a458222 0x118c0e281bd0962 0x7c416186a913ea)) (q (w 0x3e6432e8a451f2a 0x31447c381110656 0xf5420f8e32948b 0x247c39484b109fa) (w 0xc644bc862d038a 0x197419587771d2e 0x6f4088867b10e2 0x27a24bccc51148a)))) (q (q (q (w 0xbac3054a459f16 0x131c24684f69d2f 0x3e1e2fb877e9d93 0x3e5478881f10a1d) (w 0x29144f482eb1992 0x8bc598897918a2 0x3a5a287ca391482 0xcc24bcc65b0abe)) (q (w 0x6f43bf450f8a1e 0xb7c5bb85f7148b 0x28ee6288a3b0cba 0xcac08888fb1a49) (w 0x3a3477048fb9476 0x2cc647d89e91477 0x31425bbce630ec1 0xa8c4e48cc91662))) (q (q (w 0x3d8c4514b3191f6 0x3e7675d867a9f33 0x27a417580ef1e22 0x2cc677088fb1662) (w 0x27a2770cf631f29 0xbac6644f9f935a 0x23ec59889e91f43 0x153c29e88be91f7)) (q (w 0x143c47d83309663 0x3d52117ca41045e 0xc4c314862d0c22 0x18462948f1e8a1f) (w 0x48c47dc1bb0f45 0x20743b988209eab 0x2904308892a9f47 0x13047a0422f845e)))))))))) (q (q (q (q (q (q (q (w 0x244619589110d4a 0x3c0a7d2c5df05b1 0xfdc2d94f03898e 0x12c05183b30a4a) (w 0x2e52051c3830406 0x1a41d9422f845e 0x3b545848a169f4f 0x108c20b80089613)) (q (w 0x144661585109f53 0x2fd27d5c1f1057a 0xf7c4a44fad89a6 0x3ebe29b821487bf) (w 0x28361b981f11419 0x33127d8c161034d 0x71c39f4fb3899e 0x324c5934fb58386))) (q (q (w 0x214c0ad4b2783e2 0x8bc06b8a41052a 0x56a649cf8f05ca 0x7243918fb780f6) (w 0xbac06b8a311f3a 0x5540828b269f73 0x20cc45288a90656 0x3e2c7dc87fd115e)) (q (w 0x35c52082eb12f2 0x25e66498f8f045e 0x28ee7c78a3b1481 0x1dcc6288ee11471) (w 0x2eda593c33105d6 0x2c1c39b80a500c2 0x10342078c550f7a 0x3d8424484a909de)))) (q (q (q (w 0x91c129836f0c56 0x15c2ef81e7158e 0x360459c801706ba 0xc64571896d0186) (w 0xa8c0a380d702e6 0x288c08b810505d6 0x12d4195891f1f36 0x5e5938c511472)) (q (w 0xcc2061c3191705 0x28ec7888a31002e 0x8bc7c789791482 0x2cdc3cc4017972a) (w 0xf2c0048013001e 0x193c36c85a10b46 0xd760e3874a8663 0x5c52086d31f19))) (q (q (w 0x1a6410d4017972a 0x138419f8f1a8913 0x5e00b8f1089df 0x2f4a34cc2df1991) (w 0x1b4e250831916de 0x3647c349798cba 0x35c7d0897913d2 0x5e5208017045e)) (q (w 0x3660f883730cf9 0x39e24bcc1f11609 0x28cc70b4a398656 0xc642508c47031e) (w 0x2e52369c6d30cbe 0x48c4684017802e 0xc6a468c2dd052a 0x144430e4a339e12))))) (q (q (q (q (w 0x17dc06d451183e2 0x196c61840db845e 0xcac3888462845f 0x35e406d4711896a) (w 0x14bc40d4a3b802e 0x2b1e40985b71f46 0x2b1c41085411035 0x28ec2fd810f1026)) (q (w 0x24ac00b80db05da 0x2e5400b8611002e 0x36e34e8c3e802f 0x2002308c84f0fed) (w 0x24ae2a387ff0a5a 0x28ee299853b1009 0x213c30885450ffd 0x2ccc67f8cd88c23))) (q (q (w 0x32146e18636958f 0x2c1e7648bde960b 0x1234593c4c709f5 0x5e2f680169667) (w 0x262a4a9c9531149 0x9024c5c73f1db2 0x21d259bc69d1726 0x22c2296c5450a5a)) (q (w 0x14b629688730a72 0x1e6229cc1bd0f15 0x166c2904b838026 0x2e4e0e981d70fda) (w 0x28725dbc4c51c89 0x8ec2cf8a751cb6 0x4c0048356943b 0x2d547a84a75801e)))) (q (q (q (w 0x2f4e2ed862896ab 0x14fe3bf853f0f09 0x21d261fc1211e15 0x22da299c8770a66) (w 0x324e4118c858bf2 0x17e44134cd98c06 0x20526e1c8bb19ff 0x39e64418e458bf2)) (q (w 0x1eda764c5f91145 0x29fa770c7d50bf2 0x17e43ff4a7f888a 0x3c2e2fc88b49e13) (w 0x1e8c3f58b3317bd 0x12640da85010f8e 0x17e444188a30cba 0x3c6e0e38c85002e))) (q (q (w 0x13ec3c987eb1dc9 0x197424c81b50a02 0x3c6c41188151032 0x3b964f08017038e) (w 0x3af278dc41f09f1 0x25ea7a8c4910946 0x3a427c3c0e9088a 0x82c1c1813300ca)) (q (w 0x175e2cf85d69f1b 0x244a7cdc02b08b9 0x3b92476c60d11da 0x17e436b4ee596c2) (w 0x7540e982d49f43 0x3ee678588209f47 0x3eee32f8651115d 0x2da393cfa30e4d)))))) (q (q (q (q (q (w 0x3ef60b081931c3e 0x27c0d54fbf8312 0x2f27e1c4d11f83 0x3f1604f81ab07e6) (w 0x3f1e24884a310ad 0x3ce27e4c25f0481 0x8043634f398cba 0x3f2e20585b88d8f)) (q (w 0x3f3624c84a10ef1 0x250279ecf3d0a41 0x3cf24a0c35706a6 0x3cf610081d70472) (w 0x3f2a7dec0871f79 0xede31883b70b02 0x333a7e5c3d106d1 0x3f3e2c38ba90bba))) (q (q (w 0x183432984d31d41 0x4cc03580a29d43 0x369460140a38aba 0x3a45384c038862) (w 0x369620f888694e3 0x20627e8c1c71155 0x362c4384fd3838e 0x1f1c3f58ea49fab)) (q (w 0x3f662ad82ee9faf 0xda27a1c4a71e85 0xf441f884391c3e 0x117450c890e9fb7) (w 0x22da4bdc4a712f6 0x116a50cc5f90bde 0x24557801306aa 0x208a7eec3cb001e)))) (q (q (q (w 0x28d250cca1916c2 0x3f7e253860f0886 0x2704c1111c11 0x2cf2000c01903de) (w 0x150c43940198cba 0xd4a511ca2310ee 0xd8422284430796 0x115c1bd838306ca)) (q (w 0x3f862ac83b3076a 0x148c57881d306a9 0x941d185e1088a 0x15647f0845708ba) (w 0x3f860e2872a8747 0x1da27f1c22f0031 0x1dc43c5877d13b2 0x3f9e75087689fcb))) (q (q (w 0x1eba7f4c6531679 0x6d43d54feb836e 0x3fbe0e388ae9fdb 0x169c7f8c4e11c29) (w 0xee41de84e49fe7 0x3fde0da879c9feb 0x3a92750c4991d41 0x1e4a7fcc4910946)) (q (w 0x9405b4ffb836e 0x101c3c14ffd8052 0x3ffe31285010afa 0x13e2800c36911e9) (w 0x387c7ee8a930802 0x110c22e83670052 0x9f438f500388ae 0x26405b427d84f2))))) (q (q (q (q (w 0xf441fa800ea00b 0xd541a888f4a00f 0x3c00480130796 0x14043e3882b0852) (w 0x197c24c895d2013 0x1fac2ee9000a017 0x3e2407a850115f6 0x8bc7f184990cba)) (q (w 0x403e1768d32a01b 0x4034808cec91031 0x39e450ccee51432 0x110c22a4e79802e) (w 0x1ef280ac4912027 0x276c0d5501781ca 0x276e04e8fc50346 0x75c1e584430bcd))) (q (q (w 0xd545074fc583aa 0x4c004800f1696 0x3b5c3068fc509ca 0x283e7078a5e89cb) (w 0x20b4391805d1dd1 0x25e2707c8370fe2 0x1e4c40e87ef022a 0x291c7078a0f1eb6)) (q (w 0x175422e8359196a 0x394412f84a701e2 0x158429482f70682 0x8bc73e86030abe) (w 0x25e670a84b10642 0x1e443fb83731b45 0x1e6c0d88776941f 0x398435489f511c2)))) (q (q (q (w 0x17e47a341b1941e 0x157c2b081b1141f 0x23dc40641b194c6 0x3d6c3c9881d0fde) (w 0x25e431484a70362 0x3854258840107e6 0x3b5c19084e50b42 0x15842af882b0a06)) (q (w 0x117c301822f1cfa 0x6c664d860d09da 0x1752272c2f90bcd 0x1d6a47bc5890492) (w 0x1d024bcc781037e 0xd02523c1150222 0x32421a0c231046a 0xd542724c919ef6))) (q (q (w 0x4c004800f0482 0x35ac26c85030796 0xe5c3068c390fae 0xf0c270833089cb) (w 0x18a42728dc91f8a 0x326c0c8860d11da 0x17e45ef4331872e 0xcc42488c9b1ad6)) (q (w 0x13962d08ff0872f 0xe5c19b833d0541 0xd5c1e583550bce 0x4c3068009001e) (w 0x326c198849109ca 0x116c06482a0866f 0xcfc6e440c98bce 0x32d422a43978c1a))))))) (q (q (q (w 0x29b23ebc6251a76 0x33d2536cb1f0dc2 0x183c62a4cf585da 0x37561b98dd49c1f) (w 0x244c48183db08b9 0x30ac21e4e618c1a 0xc842ca82c31dd3 0x3d1e0f88c391c2a)) (q (w 0x354a7adc5dd08a9 0x7c458f4ff1898a 0x406e2f588a2a033 0x13846a1501d9156) (w 0x407e2f588ba9a87 0x2cda810c02f196d 0x40846684d519aa2 0x3dc14a82dd1cda))) (w 0x40862f587d49cdb 0x34c44208fc51aa1 0x210664d860d0932 0x337630d85eb19b9))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3300651860805404066312666872045524291359514642),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16979255381),(12,9335174029560744943764),(13,824258248752439446),(26,767606847874518221258622173202),(39,10330568516986596392967),(41,89464348029139843910148101),(44,900799093062967305),(45,99135754568056224505602065),(65,900812294652559497),(66,131953274978448),(81,628946084029451143594808434823),(84,67102983763327300746215558),(97,626470203544961933183710036113),(99,7342691439533838475398),(100,5071162016309453935514758474547380),(105,116010960257179),(108,31435871731112846156963865),(109,76471347307691621823561876),(110,75262384554053699334561942),(111,74960337607122625355743269),(129,7822243731756700311687),(131,1396149973036507155),(134,69824827088921),(135,761165517469425716),(140,1040455223410417811),(159,963870386419859607),(161,954848893111279751),(165,9187550532977523703905),(178,9224371956933029240979),(216,348491518001472827489020898987344082509911),(229,8265145769249180598430),(230,38387564205356127059689510),(231,1148554810352271544),(237,10920940921525658525704),(239,76170185763930494244798588),(243,94569275629700),(244,98967590576260),(246,2150190453584585897409895756611588),(249,108203325431501441642864647),(250,59485062437010571816014483202435497988),(251,10847144912193109417990),(253,981897982155915292),(254,1616862092798517303),(262,819750800968704134),(263,1035927981531660455),(264,1035923583082487942),(270,833265998501306502),(271,76169374120719644240347284),(279,139104932995303),(283,633898146676441616215547707565),(286,1040433780048076967),(288,102266259734690),(294,9445872477612233072813),(299,1067474069576982676),(300,9297875169613139968124),(309,8191345248066774179987),(317,1491011),(318,92368641335345),(328,1080987069898621072),(329,1144037465621446814),(336,837769598330101906),(352,4058752127205888016406),(355,3449161),(356,38387195238940657773371433),(377,1116994424628510761),(384,981889732597473426),(393,1139514621251829917),(397,76774980719648479999344782),(401,1819512527802261548),(402,1819524075560099884),(403,9445881522747994398879),(408,633902378470289163468404334751),(411,5192928284428608827129317804990517),(416,105015575683230),(418,76775976848335908837245078),(419,13577312604388730732607),(421,548888),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(430,100065759469622),(436,112163609419908),(437,116561655931012),(438,116561924366468),(440,15237582624165011775561),(442,210015244632123),(443,12027736550504854511622),(454,1035945575865450695),(455,963883583378350214),(456,1035941177416278150),(459,77380661434345523875430559),(461,99135754491495030974652441),(463,14130714927699797540912),(465,75264155657681749908463764),(475,37272551695187691657453164375678201947836954255426),(477,923326993851793540),(479,8302003224201131188381),(480,932334193106534532),(482,1661884893657489481),(483,986377388634980484),(484,819750800968704151),(485,119860593524899),(495,9445881522749269713084),(499,188022327484495),(500,1139511872942481555),(501,1612345848116158543),(502,33249297426092078395867158),(503,8560329699926614810820),(542,13208364209366676987945),(543,117111411613843),(550,981902380739747989),(562,1540287703248609302),(564,1720497661725778023),(565,554664542999747723825853546654),(574,828761848849604741),(576,1004404982089474194),(577,999917329071923353),(580,2292169806059954773563903186337800),(601,1720444883154198590),(606,8276168942867201437864657812996155),(626,9408979025202968649887),(627,1148557009912176828),(629,1950128463478710297),(631,1148555357825917087),(641,1884387),(645,93695846661227923003334678),(647,77380587593326032367927453),(648,4685941425713019543593),(649,886432171444096440866301599782),(651,1076488417469587590),(652,138553498271797),(653,999886538451083406),(662,126457259958377),(665,8855473093254163800136),(668,139648446742553),(671,1080949680596918300),(675,126451958226985),(677,1080990362527146057),(696,307042076661112988414421516332),(698,4685981958109129048112),(699,572008833883758614),(700,572008835561480217),(701,4685981958111276752969),(706,77078356174451172697350306),(711,131957301805228),(712,138554573168781),(713,138554371571884),(718,1085494518957596873),(727,1144046262788341934),(728,1080995317645164718),(729,1144046262788145326),(730,1144045712428351662),(739,77078356138431724882682018),(740,136905372737705),(743,77380144848956864553672879),(744,633902075796053850299794063534),(745,38387564223371075929227312),(747,77380144830941916288123055),(748,9335137996365679403184),(776,109962438058089),(780,1144052860663316666),(782,170432825581606),(787,77078356174430831597912226),(792,1720444884026613847),(794,631418941572030871145016451222),(796,616563963369094323334083297414),(821,828761847507329157),(822,138550545711189),(823,1769950938648330244),(824,1121496924677243028),(825,14499618272979467206722),(826,1823994134176776196),(827,1842008532686258180),(828,959366236768223379),(829,572010484828921878),(830,31435871731111196889497625),(831,1720444883154165815),(832,34156139369251541321482288),(833,959366236432547868),(834,968375087102369939),(835,97318054699140),(838,3449113),(839,3547417),(842,3449129),(843,3481897),(844,1139547610023387317),(845,3547433),(846,1139514621721690274),(847,9408979009256023105684),(848,1842030525603495980),(849,2548009),(850,3137847),(853,3547447),(857,3547457),(858,37783101282021519170609160),(861,633902378359536630985406341254),(862,3481929),(863,3514697),(865,14942340130748496445506),(866,1035941177416278159),(867,574474002033391393988452622470),(868,756685010740740136),(870,1396185707164459033),(871,4685936918815998140441),(873,9335065910730269368468),(875,80273342496868),(876,1153061709319880926),(877,257515709381291302889053274120),(880,2941225),(881,3449191),(882,3481959),(885,136347026006057),(886,900800198816596040),(889,3481969),(890,1153054010859307215),(891,1121499673590669445),(892,99136086640987943144570948),(894,28253823080),(895,1139534415078768788),(899,954843394345042004),(900,314470926191642825358326612016),(901,1134987379439861884),(904,38387564200849228427616278),(909,8560329705973458739335),(910,657604719426961424),(914,13577312605488242360361),(915,8523224525002106986646),(922,959367336615452819),(929,136904768413865),(934,1121500773102297223),(935,684627416702812184),(943,111225861386504544165945392),(953,1139547611097522360),(954,1143994578694602878),(961,13577312604388730732585),(966,16108069005),(971,8892253978219175354504),(972,711649014467035166),(979,1441214007326769193),(984,1139547610023387289),(986,572010484828921881),(988,139104932921569),(990,1080944183911415920),(991,905324691513876630),(992,963850593599782998),(993,1130524467044843668),(995,140752589652175),(997,1040449724912705683),(999,1139534415213011092),(1001,8301940153461960220805),(1003,77380587633858431631900872),(1004,1035908187637710950),(1005,815235655193903188),(1006,819735405523927094),(1007,824258248953725061),(1009,13208413748962578186278),(1011,1148536116775346326),(1013,1153060607123661005),(1018,1008886589873487968),(1025,15089828501747556081668),(1031,60755311652703640501797012),(1032,810728206269186100),(1039,11437445230550092947478),(1044,77078356138419626764943519),(1045,139102919499976),(1056,633902378470253125874822340789),(1057,68009752131199995640766599),(1058,1040432131384615062),(1059,77078356138425126470566036),(1061,76472860084835697019748486),(1062,9408663734191356371094),(1063,109959283810345),(1065,6789217068525479428233),(1066,175933739221052),(1067,1117012568181407864),(1068,846777347407683732),(1069,7268841412844082880644),(1070,66525352976425),(1071,238048428613654),(1073,1116972980930379896),(1075,210560637919254),(1077,1148541615004549255),(1091,981901280825409620),(1100,981902380337037398),(1107,855784546662424726),(1113,631425591512845717163984273598),(1124,887310291930611845),(1126,990909025943101573),(1128,6752323574879898247316),(1129,1144034165945630846),(1136,1540287703718486089),(1137,138548935098465),(1138,855785096552554646),(1139,6936804533563372576901),(1140,1720444882952577055),(1141,779213455781740692),(1142,1153061709319733421),(1143,170427993604127),(1144,1148536116574019782),(1145,3383639),(1146,1139534415078768836),(1147,77380587593335930254500013),(1148,3383607),(1149,10604019809),(1150,968389381894381703),(1151,1720444884228038718),(1152,1153061708313116883),(1153,9445872513900076564684),(1154,66498963570875804693971084),(1155,1265559328744988697),(1156,188579062997086),(1157,8486331031906617188505),(1158,138003474981012),(1159,9445872506202152935572),(1160,4685981958110806728735),(1161,1153061709319864540),(1162,1148536116573626521),(1163,3383679),(1164,6936791010669057171596),(1165,7822108621017824526366),(1166,69824827285535),(1167,572008835561537558),(1168,139652204838965),(1169,1013428127551529110),(1170,959382182841196677),(1171,1148557009912430812),(1172,71334740735372763992096820),(1173,126455112474729),(1174,3137913),(1175,990909030104211609),(1176,1153058407294894249),(1177,1148557009912299708),(1178,833250051756556328),(1179,9408979012007419617453),(1180,633902378027486230457500319903),(1181,140204713124072),(1182,31133566520765789206003734),(1183,9408668240540568117398),(1184,574474000446768720772995268740),(1185,1040449725517078678),(1186,1013428127752511638),(1187,990909030104408265),(1188,1153061709319864508),(1189,999917328266420359),(1190,210015244501047),(1191,1860056472676524126),(1192,1148557008301686972),(1193,1035951067718557792),(1194,2629943),(1195,1153058409979388088),(1196,689132662241525788),(1197,990909029768831124),(1198,1153054010859290825),(1199,7379386762146062336052),(1200,314474553079809160784839688240),(1201,136902688047273),(1202,9150274193224595308596),(1203,9297848145814540156980),(1204,9371635122109512581172),(1205,8855126288044705611828),(1206,846777897163399315),(1207,572008833883758630),(1208,7933005284632488460420),(1209,631407152995754114171500994708),(1210,120960709206164),(1211,59848580340445931772117127),(1212,1035913686403563617),(1213,9445872508400705970324),(1214,1697926886091186270),(1215,833250047327371304),(1216,1044947826982305928),(1217,105015844151461),(1218,9445872508949925167261),(1219,136904768299161),(1220,968389382095757447),(1221,626453277218428258123119820824),(1222,7010591510958125162646),(1223,1148522920622260386),(1224,1148557009912398008),(1225,1153058409375244457),(1226,1153060607929073877),(1227,1013428126947205270),(1228,3383655),(1229,8191322743814277611670),(1230,9335052421375286984858),(1231,9445872500154973159629),(1232,1148557008301629628),(1233,1153061707440586911),(1234,8523301086745796616327),(1235,9335178533710127866013),(1236,77380144857964063808397509),(1237,10201571352),(1238,136904768397465),(1239,968358042658701342),(1240,689133764974657566),(1241,569517405582540486678446145689),(1242,13422796872),(1243,16913072200),(1244,13422362677),(1245,13423247432),(1246,14362001461),(1247,959379434061930644),(1248,10200981528),(1249,905307647808536721),(1250,101165338624009),(1251,117661971955765),(1252,1121498015665127448),(1253,16912678936),(1254,1153058409375260853),(1255,9187433413538822389784),(1256,138548666081304),(1257,210015244443679),(1258,1013430876867526815),(1259,85772108308504),(1260,1148557008301383839),(1261,42207532655818064223487422192606650504),(1262,628941247698974383220349649038),(1263,7859249834636969386117),(1264,12080840728),(1265,86871619936280),(1266,900803498021822473),(1267,9408974517204690936015),(1268,10201243672),(1269,14228324376),(1270,1139531116677685405),(1271,7674768858908179153032),(1272,8117553784115361456276),(1273,6789226077373397647508),(1274,3514711),(1275,8560226109437798129797),(1276,10920981453922841731110),(1277,77078245444448234050519202),(1278,9334881264245931221125),(1279,75262642718388286111776792),(1280,69825297047590),(1281,1139534965237235890),(1282,139654889193525),(1283,1080963974516547638),(1284,846779546632364200),(1285,77380550699847784446165196),(1286,3800421132487614603295),(1287,1121528814003601461),(1288,1148555905367113890),(1289,6494042135699504857224),(1290,99135643833548586854195225),(1291,549700692219197857197899096214),(1292,9335092949921024442455),(1293,846777897297813668),(1294,40047699464041621140919992578110488745),(1295,1148555359906676799),(1296,99135754459968184181399577),(1297,131954817966121),(1298,851279847053607069),(1299,16912449621),(1300,99136086627470547662479430),(1301,1157562001888608356),(1302,1157565308677881968),(1303,1157562001888608368),(1304,17046683733),(1305,76774980719650129266786446),(1306,75566055071195379098968221),(1307,9408830389920510238877),(1308,4685981958111276490793),(1309,1080956277666685031),(1310,7379454324941129851014),(1311,828761849185280148),(1312,1474645),(1313,139104932995304),(1314,10469802009),(1315,711652309847171095),(1316,900799097895395409),(1317,136901614182485),(1318,1121499673590669476),(1319,756683907134595081),(1320,1121500773102297238),(1321,71939646596776401702412310),(1322,136904768413877),(1323,1148548761561579679),(1324,1148548761762881695),(1325,1396163716931960863),(1326,1153061709319880894),(1327,10603634718),(1328,122060220833942),(1329,12214255669),(1330,12215287862),(1331,139104932995273),(1332,14228103252),(1333,9408965508355497320607),(1334,255046176679795866753950859272),(1335,138550679355445),(1336,8117526762517597233299),(1337,7674638263315883761806),(1338,124809201172684),(1339,8892267487367984693388),(1340,16912449589),(1341,9371909852130196578344),(1342,1126024165952250003),(1343,64381867651527906635710611),(1344,1148557008301703358),(1345,139654889193573),(1346,12080619572),(1347,16912908340),(1348,1013430876867518663),(1349,98966516277300),(1350,123159530414176),(1351,118211795779732),(1352,138552693194805),(1353,7674534665130284777605),(1354,113260906135695),(1355,14227767349),(1356,136904768413849),(1357,569509848836932697064733999257),(1358,89464347903039054343880729),(1359,89464679944432381115809817),(1360,963859941059395735),(1361,1148531716178305178),(1362,8892267488468435869832),(1363,1720444884228038750),(1364,3137895),(1365,1121528813467402409),(1366,1121528813870391480),(1367,981897982156275909),(1368,963857191877664901),(1369,8117414164280441471121),(1370,631419243840446821342454792354),(1371,1013428127752904902),(1372,123709756727494),(1373,118210788761747),(1374,118210789040275),(1375,9408979012006815711391),(1376,38388006967746293204910118),(1377,60150848751903525773131908),(1378,1144046262788087982),(1379,1080973873006977129),(1380,136904701452472),(1381,71937838568131166416920721),(1382,9445872508401176191124),(1383,1153054010859249871),(1384,101166278189191),(1385,828761849185116293),(1386,1153045214430601417),(1387,1153060607928934601),(1388,1153045214095081631),(1389,1153045213625295005),(1390,905324690708570245),(1391,9372081014208897974367),(1392,101165338640517),(1393,9334881263145278742681),(1394,8523251547150365376687),(1395,75564874335441879278280861),(1396,846777897163235461),(1397,1035937873579024425),(1398,16913170553),(1399,8855473099851636269140),(1400,1044962122310688903),(1401,959382182505652377),(1402,77380661366797577248817318),(1403,1022420481855627428),(1404,968391031027835033),(1405,9445872513900076605660),(1406,1013430327111630998),(1407,1148541614467629206),(1408,131952670613609),(1409,8523224525002509566087),(1410,7748813945510779784094504364523575),(1411,633901772974177021198832230500),(1412,549700692145365843257385468049),(1413,5030552625516973389041000359534712),(1414,1135011021691650204),(1415,1076461478293684399),(1416,633902378470018916152197423266),(1417,828762948898250902),(1418,8560329696077853819015),(1419,111225861422538290866479152),(1420,131951059410985),(1421,77075810226509984157679766),(1422,8117414159882394960005),(1423,13208332683068834390054),(1424,69824827088918),(1425,1080961229026295973),(1426,76773578771606326192816276),(1427,1153045214430716063),(1428,792725353370058887),(1429,13208440776058035019846),(1430,959382179284066437),(1431,828762947421675668),(1432,1080990361453142057),(1433,1153060607929049247),(1434,1148518522441425049),(1435,77380587498728999716487330),(1436,11275640973),(1437,1121528813467541688),(1438,9445872508401511735444),(1439,9408969982265559056532),(1440,1035946125218201747),(1441,77075810226508334890238102),(1442,7859069664260307075112),(1443,1736825),(1444,8486403092793753395252),(1445,77380661434346623051677854),(1446,7859141737249454235781),(1447,628948803891247398021525471367),(1448,1080962874736451636),(1449,109959283875945),(1450,131956831363177),(1451,2064505),(1452,9445818456959444811983),(1453,7859263343234412232836),(1454,66498779207020608142491780),(1455,12080586852),(1456,1474681),(1457,9408979020254092632274),(1458,9408924972110828724393),(1459,455617249381100916695742120071),(1460,532369834232725859626782916743),(1461,860283745827127432),(1462,846777897163571333),(1463,8117414161532199346324),(1464,66497856883338167914307732),(1465,99136086640987943144554504),(1466,131957301805221),(1467,594257162724064806676216750104),(1468,9334975842585274433676),(1469,923346238124040346),(1470,64987621932496274090868764),(1471,64079746868077093224218708),(1472,1139540462862303411),(1473,65894058146376852752597022),(1474,77075699505508196780597405),(1475,16644735060),(1476,1657391190910001193),(1477,544758000001881679439592751252),(1478,7932901679850289528979),(1479,968373436358566035),(1480,77078171589914098054824056),(1481,1085495069048594558),(1482,16643981397),(1483,2031828),(1484,112163609419941),(1485,990909030104211613),(1486,1139527817807437981),(1487,13208337187766832390185),(1488,1697914241036107814),(1489,14362288214),(1490,210021687222334),(1491,1148536116574019785),(1492,1139527817807634633),(1493,990909030104211589),(1494,9150589481488032718968),(1495,626470506219336877185846263984),(1496,61150491679154695724429164440912732168),(1497,8228216240753963761694),(1498,1153060607123431581),(1499,9408852910117267636248),(1500,6383334645262242160775),(1501,136905372795105),(1502,16913170516),(1503,66498779337645890406359197),(1504,968387732626989206),(1505,16644022392),(1506,74960337607122626161082516),(1507,1040453574143418569),(1508,1148557009375576286),(1509,9408924968811890991249),(1510,122060489285767),(1511,1148557009375445182),(1512,349852481234505183871241725886571300176040),(1513,1153060608063275196),(1514,990910129817165981),(1515,108312969494662),(1516,833265443577184296),(1517,8523251546600273993878),(1518,7859128208855432986724),(1519,119860593524836),(1520,631425591586668718407550746814),(1521,631422264494694302494345109649),(1522,9408924972108949561510),(1523,614084757342418436571433992340),(1524,1396146123605008409),(1525,76170591758968490734878868),(1526,1035937876733272169),(1527,8560329696078257004680),(1528,8892262985418564313228),(1529,7932816107058785976420),(1530,631425893485965129097560735903),(1531,65894390187793823386845316),(1532,626472621138346745410595561624),(1533,1148557009375109293),(1534,1148548762098712766),(1535,968389382095954055),(1536,136353669906533),(1537,124829892900946060258566199),(1538,69521425950599287018160262),(1539,99135754586070623149162501),(1540,227053312335894),(1541,69520245219352135872135336),(1542,14228717640),(1543,136905372786872),(1544,959382182773817476),(1545,131957301543053),(1546,8892262976071775912072),(1547,138552693006420),(1548,140754199961781),(1549,9187325326054764413096),(1550,16912253013),(1551,67103316034419602213765266),(1552,138550679740470),(1553,16912924726),(1554,8043739798320541401236),(1555,1396185709312139289),(1556,77380661366798129219485894),(1557,2941239),(1558,197366498385958),(1559,77380661380303426583543967),(1560,140754200436967),(1561,140204444623079),(1562,140204444623080),(1563,1148557009912430780),(1564,1148557009912316094),(1565,131955623329893),(1566,62871189992352237745176712),(1567,6641544022998964535348),(1568,1130504673687797908),(1569,14462706768234515324934),(1570,1040449725516660871),(1571,8855504629451168391316),(1572,56826192044975357254910100),(1573,8892267488467496321164),(1574,17046683773),(1575,1157564758922084464),(1576,12214509622),(1577,14228570166),(1578,1080983771162443888),(1579,571990141716267030),(1580,237503035195447),(1581,15436062822),(1582,7859209291242790887558),(1583,138552693194853),(1584,968391031363379333),(1585,80273342496893),(1586,16107864176),(1587,968389382498754719),(1588,7933059328928803708956),(1589,8560226109437932347527),(1590,8560244123836441755780),(1591,1134987379439861861),(1592,626461136084909589234153734276),(1593,70126220951332925597876358),(1594,440756830163169145189180882972),(1595,8892375589155761168519),(1596,594281344819665938696702656648),(1597,1044949476249747589),(1598,8560244127685135638726),(1599,959382182505652371),(1600,116558836768798),(1601,138552693473310),(1602,16643981365),(1603,4685981958661636284457),(1604,77380661420845722727334094),(1605,77380661434356521609445582),(1606,1148557009174143198),(1607,14228103268),(1608,631425893781194083127220600988),(1609,16644472952),(1610,8523395679379461947524),(1611,8301958157414907936913),(1612,8117490733720443977873),(1613,9445881522748665798861),(1614,7674638264415529607308),(1615,8892267488468435869836),(1616,8523301086745326813319),(1617,7785372775352454250637),(1618,8523224525002509770911),(1619,64382089111547529435299997),(1620,14362320982),(1621,139104932995256),(1622,9372081033455855206584),(1623,117661972078678),(1624,1144046262788169902),(1625,170427993546777),(1626,130305551278212),(1627,7859141737249454194841),(1628,936845489248256133),(1629,140202431144134),(1630,1076486768202145926),(1631,981886983952621719),(1632,1144052860663316671),(1633,9408979025202364457129),(1634,1153045214564835529),(1635,77380587521257993372164148),(1636,139104932864184),(1637,140204444491960),(1638,905324692319182981),(1639,9335178533710866424028),(1640,1139534415078654100),(1641,1013428127752511641),(1642,6789226075723727536263),(1643,999917328870596761),(1644,140753059086456),(1645,64382089111547529032573060),(1646,9445872508944623018080),(1647,7932928714642126086279),(1648,63778253305456582278062212),(1649,1035950523265114246),(1650,69521167673658758919274630),(1651,9408924968812025708689),(1652,828749752879349895),(1653,828749752879423623),(1654,14093884491596093440062),(1655,1153058409979240617),(1656,108313439436965),(1657,101165338624135),(1658,1139547611097014425),(1659,66498779337648090234650756),(1660,6789217068525479428228),(1661,7674638263315883761800),(1662,990912328840544404),(1663,139650057355365),(1664,1153060606586691772),(1665,6789108968389319204997),(1666,6457112614357020278920),(1667,450660955346230907172350394502),(1668,118211795796118),(1669,7859128219301800099880),(1670,1153045214430568593),(1671,12618036865012607426579),(1672,119860593524857),(1673,120960709206212),(1674,633902377326298265033976938658),(1675,227054990180374),(1676,1035925232349929606),(1677,9445872506202488479932),(1678,13208364209366677250121),(1679,197370860912702),(1680,968391031162069127),(1681,6789226075724600041607),(1682,84628017435285879810891796),(1683,67405731727066671241920652),(1684,1153054010859307209),(1685,9150301217023463555192),(1686,1540278906014588953),(1687,990910129817165977),(1688,9445872508950931742893),(1689,136904701313193),(1690,75264155684704446714396840),(1691,122060489285782),(1692,828762947891413139),(1693,120960574963845),(1694,7268863942938726662278),(1695,1144046262788145329),(1696,3800421132488084480022),(1697,9445881516149314019487),(1698,9445818456959444811977),(1699,990909029500035205),(1700,9371914347487110922366),(1701,1144031963700273247),(1702,9335137992517187502225),(1703,1148557009174118590),(1705,9445881521099398504670),(1706,1148536116774953113),(1707,689133216293068933),(1708,707149264204210309),(1709,544759511306613043529272934533),(1710,13909313446075121041416),(1711,9445881516150522241214),(1712,9187437916045448609949),(1713,10604380257),(1714,9445881514501254660255),(1715,9408879933364501004454),(1716,13577312605488242302993),(1717,9445881516149314142367),(1718,9335178530960543547549),(1719,1697904892972556313),(1720,45943830283361617287807000),(1721,905324690440110215),(1722,905324692453400711),(1723,10604445793),(1724,136902687924377),(1725,206716307120201),(1726,1153045214564835473),(1727,118211594543254),(1728,9187325324955051303060),(1729,140204444623049),(1730,1153045213557809297),(1731,981897982155882520),(1732,1139528917520588948),(1733,140754200355017),(1734,1013429776953188487),(1735,117112082899092),(1736,1139547611097530552),(1737,1148544913002610895),(1738,131954818097257),(1739,140204713124024),(1740,887310291930628229),(1741,9187518998432538239112),(1742,1612420065218322502),(1743,9371954918370355814558),(1744,140204444549345),(1745,423386198426705951),(1746,68010121088617062100770900),(1747,210015244632119),(1748,1720444884228038711),(1749,77380661434355418943291554),(1750,812149115788747784043698135065),(1751,122060220809351),(1752,131957301747884),(1753,999917328669073543),(1754,122060220833927),(1755,1396163717401862169),(1756,9408965504507206557855),(1757,1860034479021023257),(1758,8523395679382683246727),(1759,118211594215559),(1760,77077839584536372819968158),(1761,17047126142),(1762,257517825001475639486164705288),(1763,1040455223679312073),(1764,77380587633858430155210914),(1765,238052790689814),(1766,1153045214429700177),(1767,9445818463557252817116),(1768,31739152230397205680303013565392134277),(1769,572013783833567273),(1770,3800421132487614603286),(1771,140754199847065),(1772,716156463324659847),(1773,636377652609971868687901335700),(1774,8191286701271551254663),(1775,1139528917520589001),(1776,8191322758109539254407),(1777,1139527817807241369),(1778,1139528917520195737),(1779,1153060607593439420),(1780,8264857501485405077600),(1781,9445881516150320914622),(1782,138003609215111),(1783,1013428127148531847),(1784,1013431976714674377),(1785,6789217068525815013509),(1786,968373436022988947),(1787,120960574455955),(1788,77380144857966262831538351),(1789,999917328065290393),(1790,9408852908469007302810),(1791,1153061706366836926),(1792,140754199945369),(1793,1013431975909367965),(1794,1013427028241260745),(1795,131957436235919),(1796,12618144956902162227225),(1797,7010555477762455486575),(1798,968389381894627481),(1799,9335183036758724542576),(1800,1400689310684733502),(1801,227057674674207),(1802,1148557009912447198),(1803,9335178530961348853917),(1804,9445818456959444689053),(1805,70124486754712069675851909),(1806,11437553330685045162015),(1807,1013429776952729733),(1808,8892344050210917433480),(1809,7859159753297432559769),(1810,1022438075987951764),(1811,950360688592978068),(1812,64381498707634834069553192),(1813,170437120548886),(1814,9335065929424987136153),(1815,9482747966750479745108),(1816,1139547611097129129),(1817,981897982156275784),(1818,9371954918371362455710),(1819,136904701305001),(1820,38387564200851427920691238),(1821,2576145827361938038853907807453232),(1822,111225344864159682557190192),(1823,14093884489946423287870),(1824,1008926177124515936),(1825,9335047910074916995096),(1826,116560312967252),(1827,8154384229017440518280),(1828,7859258844035449143429),(1829,1153060608667254963),(1830,824258249356419222),(1831,549710364806472495737670254724),(1832,103915929854108),(1833,846777347407683748),(1834,990909029500002437),(1835,959367338091946117),(1836,8117526774614708363397),(1837,963883583378350217),(1838,89464348029142593159110664),(1839,101165338615944),(1840,77380661434356520938283156),(1841,4685981958111478079561),(1842,8486502191235465855176),(1843,1139534415213011140),(1844,76774980796214072717860999),(1845,77077913403056559163367583),(1846,76472860084825802690330777),(1847,9445746397715535364253),(1848,120960709206149),(1849,1139534415213011077),(1850,855785096552554662),(1851,8560226109437932413073),(1852,1139537711398125655),(1853,1697926885419704361),(1854,140754199961753),(1855,13577312604388730732561),(1856,1860056472676524094),(1857,89464347903039054343864345),(1858,4686017987458655248425),(1859,1035941177416278183),(1860,15237506058024617959497),(1861,67704494910301063121977368),(1862,1139511323186667673),(1863,6752323575429251383431),(1864,59847953106111429574983815),(1865,9334620009832106082334),(1866,1139532208471277596),(1867,1153058409375244441),(1868,8302030215556687446044),(1869,1035923583082487951),(1870,9372085538152712339582),(1871,104465954168995),(1872,77078356093389130196861087),(1873,1396163717401862163),(1874,981897982156111924),(1875,7010591510957722427527),(1876,54709649410832983379918876),(1877,981897982156128310),(1878,111225861386504545709457449),(1879,1135026966690889852),(1880,9298172442926567202940),(1881,9371959419221405409406),(1882,1035947774888738918),(1883,9408979009256023105689),(1884,101167217795220),(1885,101165338624023),(1886,981897982156013608),(1887,83572547641368),(1888,1148522919883980959),(1889,77380661434346622716108958),(1890,6752224486340569366628),(1891,10469802081),(1892,15033172021),(1893,9445881514501053210783),(1894,6457121613859492298888),(1895,5131994374424140835062396730089526),(1896,1085469776657326242),(1897,626464157218677831915835392145),(1898,860288145685758111),(1899,633902378470176560832933511326),(1900,6678405983748827086872),(1901,77380144857960215047700649),(1902,9371774752393350267028),(1903,8264965591174996852832),(1904,1474723),(1905,626455392838612595821153370271),(1906,139100301754455),(1907,9335137992517187502287),(1908,11474370266437979136041),(1909,824248351939559476),(1910,9150409306713055330424),(1911,76775645027646455489609894),(1912,42372976196676532995588376372647837832),(1913,8892375605650314879142),(1914,1121528813467394217),(1915,75566202455965444049256580),(1916,72544367756494956485927066),(1917,1153058409308160169),(1918,9150598491985956544632),(1919,9150598490336890331256),(1920,1153054010859290769),(1921,9150598493085333971064),(1922,9335137992517053178015),(1923,9408979020254092689567),(1924,11274723368),(1925,16107044917),(1926,140754199961769),(1927,828755250840281223),(1928,15033172053),(1929,5645383803774993989662),(1930,55617266207344130883035289),(1931,2064469),(1932,1013431426018943123),(1933,1013431976714690705),(1934,9335065932723052249140),(1935,92915712581717),(1936,83021651435551),(1937,108203546837467422882717769),(1938,631424986754742959875395149974),(1939,74959267587872811111186552),(1940,9371662145907978174590),(1941,9297983259302731743356),(1942,51682885427231),(1943,6752310067929776644246),(1944,1153054010859290829),(1945,1121528813467279513),(1946,68010231796101449700802584),(1947,108203546837467972772749385),(1948,9335174024612942373033),(1949,1071983718196207782),(1950,76775645027646452603887779),(1951,9335169517714511872120),(1952,14093884491596093440031),(1953,77380587633854580723564701),(1954,8560329705973861654694),(1955,5172640921854877449831331848855574),(1956,1153061709319626942),(1957,1085494517682479270),(1958,8560329705973257265287),(1959,8560244123832280973383),(1960,9335047913926496157736),(1961,8892407130847169839230),(1962,824242854582583393),(1963,9408699760789754757279),(1964,1085495618804056136),(1965,138003474981060),(1966,1139527816062607517),(1967,123155772080153),(1968,1139540462795194525),(1969,38387195238940657974698025),(1970,1148557008301424797),(1971,9445854493995417649176),(1972,77380661434356521609183406),(1973,9445746396615688183967),(1974,9445746396615621025951),(1975,72543223797123918272233608),(1976,1121496923200757896),(1977,1121496923200757908),(1978,11474446833129337110590),(1979,9445872513900076564689),(1980,17046683701),(1981,860291444757594268),(1982,8523220018653901873302),(1983,680113369231581239),(1984,76473745582598280105418804),(1985,1121528813467713737),(1986,136902688022697),(1987,139102516387987),(1988,1139547610426384585),(1989,1121523314298626201),(1990,8523301086194899755143),(1991,15033630805),(1992,123155503644701),(1993,123155772538976),(1994,15435874389),(1995,1148554809278111897),(1996,554635524795102814611664461865),(1997,990909029164556421),(1998,55616233072562067508748343),(1999,1121523862711476248),(2000,80273342496821),(2001,101167352012950),(2002,1130507972356915350),(2003,8560226109437932413063),(2004,1013429776953188485),(2005,3837386676580274069545),(2006,631425893485978639896442847391),(2007,89464680079540369936924708),(2008,8191340761509711290518),(2009,1153061707440578761),(2010,10470228065),(2011,905324690440093841),(2012,16107602032),(2013,1157564208629399648),(2014,557121078272726585324201902213),(2015,37388999905275950695666966307821125765),(2016,8191286718314182787217),(2017,8301967182756440096913),(2018,1126017018657079459),(2019,9335169515514951745656),(2020,860289795288826018),(2021,114912388489348),(2022,1139534415614607388),(2023,76473450434699700037329097),(2024,136354475212825),(2025,123157382332441),(2026,9445854489055131861064),(2027,5192923324204900933566749348364340),(2028,75264229494182245739954328),(2029,72543851193610550935871685),(2030,66498963818600725992767636),(2031,9335052420825128099997),(2032,116557896908825),(2033,9335174024612942618772),(2034,76470314042282625911210012),(2035,5172640916414822468984641104887836),(2036,9408979020254092632212),(2037,1144001175227211801),(2038,136350046027801),(2039,139653010145305),(2040,77380661420846272550281435),(2041,9408979025202297561247),(2042,1008928926440464542),(2043,116558836432921),(2044,9335047913926496256052),(2045,810734800855269401),(2046,936857034120347781),(2047,7464560635917711306806356922400809),(2048,76472860084840647641071748),(2049,557139516457713707757530652805),(2050,7674561686727914750087),(2051,1076480171736342663),(2052,77380587593328784234422472),(2053,139104395993301),(2054,9335174024612942618777),(2055,136904701190297),(2056,15033860192),(2057,120960977641668),(2058,139102919499972),(2059,72543408178985816348983408),(2060,108202661339699891323461673),(2061,15033376864),(2062,16644833376),(2063,17046683769),(2064,1335417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751469,get4 s2751469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c5c58b990569 0x1bfc4878cd10bca 0x17bc40c4d518932 0x12442518e40a047) (w 0x1d6c68e8750a04b 0x243c2c38fdca04f 0x3ac67b50299056 0x110c6fe816b000a)) (q (w 0x2ed464d8fad1a22 0x12646988b370476 0x168c80f416ba03e 0x2cdc140816b1db6) (w 0xda20b5c4991a62 0xb9c66885e5169a 0x2d3624c892f01ee 0x126480f84cf1dcd))) (q (q (w 0x126469d900099ef 0x19f60f8867c9a23 0x149a707ce0f1205 0x3b6e2d582090712) (w 0x22d2299c54b0a65 0x314080454b8bd6 0x40062fc88189f5b 0x380480045858b0a)) (q (w 0x3852816c8a32057 0x2cdc2d483271fea 0x375445285f91032 0x117c81687570222) (w 0x1ff447688a30fa2 0xc9c2c28832864f 0xd02193c8a30fa2 0x180c648856b1fe6)))) (q (q (q (w 0x3d247008e7d1bae 0x3fce2ee8d108b0b 0x32d4816c5dd11e9 0xaac07f8d1b0c52) (w 0x2c644f2821aa05f 0x3dae20e8f6a9633 0x40a624c87c72051 0x3fca818c499205d)) (q (w 0x40ce24c8f770fd6 0x21d281ac3cb06a9 0x2cc659888770a6e 0x20143fb85351001) (w 0xe9c81650379662 0x126456b85011206 0x40b66988b3695af 0x13fa81cc53d01b1))) (q (q (w 0x350c7ab503b899e 0x3dc4684d439ad6 0x206c5da8ec691a3 0x3d5e2f785eb1146) (w 0x115c0a9844519c1 0x46c1a84ce19caa 0x3954670845d0242 0x40f607884a719c3)) (q (w 0x70c3ac87a30efe 0x40fe3ea81c70376 0x1ffa820c2830481 0x92414750438bd6) (w 0x3d6e7ad8628a08b 0x3b2a823cedb001d 0x7c41604ecb8b5a 0xb740918b248583))))) (q (q (q (q (w 0x1bf4378504981ee 0x129c07e869e8de3 0x2efc651818e8d3f 0x129c07e80c28dfb) (w 0x231e5c488c68187 0x129c07e831917cd 0x7745fc88269713 0x3a345af41dd83b2)) (q (w 0x22ec25a894d106a 0x1dfc2768f570ca2 0x1bec48b85eb0386 0x40fc4274be78bfe) (w 0x213e2f5904317ce 0x213c5f3c1c70eb1 0x1a7c5af484f8bd6 0x17f433381c30efe))) (q (q (w 0x17ac42784ed1eae 0x109c20d88d2909f 0x40fe14189da9947 0x287a825c06d0dd9) (w 0x3d480b4a1f8b2a 0x41362f58872a02f 0x22f2827cf5d0efd 0x1e8a2b9c5731a3a)) (q (w 0xb9c82748bd8bd6 0x41462f58834a09f 0x70c2f5904f1035 0x1e2a427c84f0bde) (w 0x3d0c3b7504f8386 0x17ac3ac50538f6e 0x2072427c84f20ab 0x71c42750578bde)))) (q (q (q (w 0x41662488ea4909f 0x175a82dc5eb1161 0xd522ebd02d0502 0x3a9c762505d8012) (w 0x40b476a898d1d4f 0x36a4c6c2db1a62 0xb6c0fc81ff17ba 0x3a147dd40db9cae)) (q (w 0x22947ab87fd1066 0x40643ac4bdd909e 0x1d443a3874b0eb6 0x24ac8058bdc9d0b) (w 0x3b16427901a97bb 0x2c1e2f58f6b160d 0x12647b5c65f12b9 0x28861b98a209f77))) (q (q (w 0x3542811c84f2045 0x354632f82dd01ee 0x3b145ee8b6120aa 0x7b433b84bca0bf) (w 0x15cc0ed835f07d6 0x76e1e681f3163e 0x343c510839b148a 0x1a6c42e837300be)) (q (w 0x245c4cc88f30e0a 0x17fc38186bf0df6 0x337482d904d03db 0x2ed4427904320be) (w 0x2fb47628b610cbe 0xd7e24c8fce83e7 0x3374583810d1179 0x2d846a8835f20aa)))))) (q (q (q (q (q (w 0x126432f81f3085e 0x7ce4278bdd1d8a 0xd7e3d081b50ead 0x12c40828a6b0036) (w 0x16540f588e108ca 0x406468e87e31066 0x183445283731146 0x1bec47989992046)) (q (w 0x1ff443886670bfe 0x7cc563884f1eae 0x165c74443cd8bfa 0x119607b8b3c87d7) (w 0x16543b389371b55 0x1d4474290271e46 0x12f63ac87610e8a 0x3640da85eb1d25))) (q (q (w 0x12f482680d983da 0x11942ff86fb1332 0x213c5b08bb52086 0xf3424c81f3158e) (w 0x12f63068ffe83db 0x14047ff87eb1d39 0x12f42b9c4990f8e 0x1f8e38086f30932)) (q (w 0x20143ff8b2b1015 0x28840ed839a917b 0x23443b08d0f00be 0x406470988390f52) (w 0x1c1434d88b511b2 0x1c0c35f891711e6 0x1bec4cc88bd10ba 0x86a0edc3730bfe)))) (q (q (q (w 0x1d9c02f80d903ba 0x22ec80c883f1cda 0x1c1434d884f0bfa 0x22f45b081db04f2) (w 0x2b1c2ff86fb1332 0xf340f6865306e6 0x3a0c3ac40d983e6 0xf3c2b88e6d048a)) (q (w 0x2c5c3928631106a 0x39ec2cb8f2306e2 0x21740ed827901b2 0x266448b86f3117a) (w 0x1c1437d87010d36 0x2b1c30d83730bfe 0xf340f6865303e6 0x86a06cd04d16c2))) (q (q (w 0x1b2c1228415015a 0xf3c1f386730ae2 0x1bcc3188b170e4a 0x1c0434d88f3122e) (w 0x9e42ff87050df6 0x36482d40ad8b2e 0x18343298afa81b3 0xe5c55f41db8932)) (q (w 0x110c51b41dd8ca6 0x3e9c1be8bde83db 0x33442218d8d06c2 0x206c07b892f16ba) (w 0x1f543ac8e550bde 0x36476284990bd6 0x9162fe81f30ad2 0x1bcc4be8dcd0b79))))) (q (q (q (q (w 0xeb21cbc5970e02 0xd841dd83b5007a 0x383c07580ff0846 0x1ea42fc8f6d1042) (w 0x2cf424c87e1116a 0x12f41cb85728737 0x12640da839b04f2 0xe5e2ff87010de6)) (q (w 0x14e21cdc1f30a95 0x2b445d43cd8632 0x194c1cd85eb10a2 0x1c0437988c7072e) (w 0x186c2b482450bfe 0x3641c9884f0bfa 0x3b1482181f31476 0x31547b687a8815b))) (q (q (w 0x7ce4b4876681b3 0x416a122c13305b1 0x36a445d40ad815a 0x17ac80581db116a) (w 0x17fc37d89171d8a 0x197c67b816a83b7 0xe5e24c8f0682d7 0x1d3a1cdc16b16c1)) (q (w 0x33545ae43cf81fe 0x20d407b82951cae 0x17ac5b0897f0faa 0x126405682130bde) (w 0x76e0ed8ec520aa 0x3b140ed900b16a9 0x35bc285863283b7 0x1c1435581110656)))) (q (q (q (w 0x221f3c6fb122e 0x3b8a20ac419084a 0x1f541cd44bd8672 0xe6e0568ec50bd6) (w 0x263202ac055180d 0x20d45af87d51cae 0x4341f385eb0f46 0x3b1424c865f0736)) (q (w 0xe6e0ed80ad0bfe 0xe6c4a98fbb0a59 0x343c0fa439b909e 0x6f47f241f586e6) (w 0x29122b4c1b50a17 0x194c2f7881b176a 0x213c2f588a31176 0x6f43c2457183b6))) (q (q (w 0x12f475382d68ae7 0x206c5ec8e5701b6 0x1f543d188350bde 0x15c408683e70bd6) (w 0x76c1cd8b550bfe 0x2b682d80ad0426 0x3cea06dc32b1b75 0x213c73c41db8b66)) (q (w 0x8fc18e439b815a 0x17842ae871a863b 0x12f6578815287cf 0x407a2b8d00b1d89) (w 0x2d842b884650ca6 0xfe427c46cb9d8a 0xd9c6398fdd1fb6 0x110c2f080f70006))))))) (q (q (q (q (q (q (w 0xfe62fe856f125e 0x13e42588b0508c1 0x17fc37d88f3122e 0xfe41b483d10656) (w 0x334473680ad0d96 0x3b145b0849901ee 0x41442fe85710ade 0xfe67628b611cda)) (q (w 0x18ac230cb75056d 0x212c823869c8d97 0x402c36590210e37 0x178422183f906c2) (w 0x24bc66885dd0bca 0x2d8424c80ad01ee 0x6f43b843f99d8a 0x22f61fc905490bb))) (q (q (w 0x1dda468c5eb1489 0x234445e48e1837a 0x2d84762865f176a 0x254e0de876a926f) (w 0x25f63c88ea11015 0x1f8a4bfcfe70f15 0x86a3f1c7670ca6 0x9e402f83cd01be)) (q (w 0x86e0de876c81bf 0x1d821e6c31911a1 0x25f23f1c7470fc6 0x3494470497d8f66) (w 0x1f8c0da897d0a16 0x1c1434780ad109e 0x3f410d450b8bfe 0xedc12d81f68437)))) (q (q (q (w 0x2a7433a86770d22 0x1e1413c837100a6 0x5240de81090efe 0x1bec48b869b00be) (w 0x13c38086f3118e 0x13e2ff87050d1e 0x42636583db0c55 0x236443e80df1015)) (q (w 0x142a06fcb3d0ca6 0x17f406f80d701fa 0x17fc382869b16c2 0x37e49b8ec507f2) (w 0x17742f283cd0211 0x2d8424c86ff19a2 0x4267628937117a 0x3f410d804f11c1))) (q (q (w 0x37c06d810901ae 0x1bec0568509117a 0x13e49b8b610bfe 0xd343f98dad10a1) (w 0x1afc027834b069e 0x1b2a027c5ff0e06 0x17ac36b40df8e36 0x110c1b080de8213)) (q (w 0x33442ee85e50bc2 0x91206fc4990dfe 0x2fe44a941f78416 0x25fa06fc0df03a2) (w 0x7143b587171806 0x1c5a10dc1b5037a 0x1a0c3b887691f1a 0x6d410d81bd038a))))) (q (q (q (q (w 0x17fc37d80df01fa 0x2b42fe893720aa 0x13c1fc8b610932 0x8ec816404f9d8a) (w 0x2e4c0b540df847e 0x2d84056804f0aae 0x10bc2eb416b9d8a 0x89a122c55d0cbe)) (q (w 0x149450e8e5b0552 0x175c768859f083a 0x2d343a2825ba05a 0x155c66786290b0e) (w 0x126469880df047a 0x1d1459b434d8cbe 0x176c2ee8ef3125e 0x37c11e8557069a))) (q (q (w 0xd3632f84991a62 0x37c11e855704b5 0x1eea12dc65f1a62 0xd3e00681d70d8e) (w 0x96c2cf8bd30a41 0x36c1a7825ba05a 0x8f41a685ff0df6 0x197c698816b01be)) (q (w 0x1264056845f0aae 0x5ae0278b611d8a 0x3ae41b38cf306a1 0xb9c5a6843f19a2) (w 0x3b145b0804f20aa 0xd3c07b9054869f 0x6f43b4434f96c2 0x1e2a1e6c31906e3)))) (q (q (q (w 0x6d41e681bd1e0e 0x254480f43cd8632 0x2d847628499079a 0x1bec06d834f02d6) (w 0x39d20b5c34f0bfe 0xc642b443cd85b6 0x254442c883e87f3 0x3b541b843f987f2)) (q (w 0x217416d83cd1d72 0xc5c1888319047a 0x21648284371821a 0x213c0b583f906e2) (w 0x2d847628499015a 0xf320b5c34f009e 0x3f446843718402 0x5ae5b0834f02d6))) (q (q (w 0x212c3a782e71d71 0x334422283e706ca 0xab4113434f8dfe 0x105c5b18d3f134a) (w 0x1ac1f383b30a4a 0x1d3c12283830406 0x3dc07580ff0e8a 0x9162ae8499069e)) (q (w 0x212c0e98f451f89 0x17742f083e706c2 0xab62ae86ff19a2 0x25040de80a30ed1) (w 0x18bc7dd885d1e7a 0x3f40da821b0ad2 0x1bec15680eb01fe 0x5ac2ae82450bfe)))))) (q (q (q (q (q (w 0x2b44278b61009e 0xe6a027cec50932 0x3b14056845f069a 0x28e02786111b2a) (w 0x96c3ea85450f89 0x3b9469880df047a 0x197c30880a3028e 0x1264056845f1b2a)) (q (w 0x28e02785291d8a 0x5ae24c8f6b1601 0x3f42b881bd0a7d 0x13c0b58245055a) (w 0x2b47628b610146 0x28e2fc8f98809f 0x28c056c5f91161 0x3d8c413416b9ef2))) (q (q (w 0x8f60278cd88437 0x2352122c04f1925 0x1ba4328869b13f2 0x3d8c80c81f111ba) (w 0x22dc40388c11046 0x202a12dc8ab10f2 0x200453d88050af6 0x27e2156c45f0ffa)) (q (w 0x22ec51790190dc2 0x28e05680a303e2 0x28c40e821b1031 0x12d451c40a3855a) (w 0x21c43fb887d10ee 0x193c32d80a310ea 0x13c30d823d04b6 0x86e0278c848147)))) (q (q (q (w 0x28c1228a9914c9 0x8f627281b08147 0x3b2432d83370361 0x206411e8ea48363) (w 0x20ac32d8c9b0362 0x6c6051856d0ad6 0x209a0b5c16b1e11 0x20643f78b490592)) (q (w 0x26ec0d8816b103a 0x15ac32d8e7d14ca 0x1d1a051c0a30ada 0x71c3b1416b838e) (w 0x8f60e389c08363 0x240a12dc1c70eb5 0x2ddc3b34327864e 0x28c11e8ec8866f))) (q (q (w 0x193c32d8336869b 0x139482c43378ec6 0xcc632d8c9b0662 0x28c1a68fd30e91) (w 0x126481985008147 0xd3432e8c84869b 0xd3e051900b009e 0x208c3dc900b0ad5)) (q (w 0xd3e02780a3069e 0x13c1cdc1c30f0d 0x22ac1f3cbb5079b 0x1d5a1fcc04f069e) (w 0x2ed41fc8e0113ae 0x71c3fe450b869e 0x71c60c88328a7f 0x14fc1b9853d0cfa))))) (q (q (q (q (w 0xfe61a783f90a16 0xe6a285c1c71065 0x6c60d8804f1d1a 0x201c46e82c91076) (w 0xd3c32d86511156 0xb2602783f906e6 0x8541ca85050f05 0x266434d86bf0dde)) (q (w 0x7c480c86e90dce 0x6c441d827906e6 0x22dc40388d5081a 0x40dc027834f1156) (w 0xcdc3ab41b18592 0xb7c7ae8f5e866f 0xcdc33e81c71066 0x6c432782ad135a))) (q (q (w 0xfe416490370ad6 0x6c61a7804f06e6 0xd3c5da8e0112f1 0x6c4452804f1182) (w 0x15ac4d6825a855b 0x230445282ad0cb6 0x6c61a7804f0362 0x380412dc1c70ea1)) (q (w 0x21c40278879069e 0x26b412d42ad8362 0x21c4156865b0ad6 0xd3c02781b110f2) (w 0x1d8a156d00b0363 0xab423282c9837a 0x2ed40d8804f0f0e 0x40a459e42ad869e)))) (q (q (q (w 0xd3c1568cc92062 0xc9431942ad8362 0x102c20485830d86 0x1c3c39285bb0c62) (w 0x3c8c4cc86e50dde 0x235446e82790b2e 0x22dc40388c1206e 0x194c43088cb10f2)) (q (w 0x6c4156865d0cbe 0xf9c12241b1809e 0x3f418c86fc848b 0x208c027839b094e) (w 0x86e02788ab0436 0x86c32d8c310361 0x9e45d88b72855b 0x1bcc35e8697081a))) (q (q (w 0x129c2c29024864b 0x6c41568fd5064e 0x1c5a193c60d0436 0x401419bc1c30392) (w 0x53c1aa8c911dae 0xef407280f501e2 0x3ddc73087d71826 0x117c48988ed1206)) (q (w 0x86c3038e01055a 0x3a920a7c3270c1a 0x128c2c28bdf0bf2 0xc9e70084a70922) (w 0x39840a780f10639 0x183419388ed0c52 0x53e10d8e01055a 0x2ed477280f112f5)))))))) (q (q (q (q (q (q (q (w 0x3b1c2fc8a8a863b 0xd3e0e1876c864f 0xe56156831d064d 0xc741ca8e011f69) (w 0x3e4a1cac21b055a 0xe54451902b063a 0x117218ec2ad0436 0x363c5cc43958c42)) (q (w 0xae46c085e515e6 0x33c465b43e781ee 0x1884497845d0bca 0xfe607b83e7062e) (w 0x86c18e81b11432 0x102c17590008817 0x1df2205c21b1146 0x7140de872f0186))) (q (q (w 0xab42058ee50eae 0x202c19587f08187 0x35b41ed86ca8817 0x2e7422e85dd0bca) (w 0x119625380fd0632 0x14fe77285059f6a 0x118c36889c50649 0x2722192cebb096a)) (q (w 0x1c2419585458bf2 0xc94300814b0b2a 0xc9620684b5028e 0x20d42ca832b0e11) (w 0x15a630082e50296 0x33541aa8f551b31 0x20d22b6c7d50bca 0xc942b4856d1f3a)))) (q (q (q (w 0x3ee425a85e1081a 0x11746f18f8708ca 0x3ee2192c0f1094e 0xc96232832504f2) (w 0x11941928cff1455 0xfe2192c64f0c36 0x17e476343f985d6 0x15b60e187848ad3)) (q (w 0xc965118325064d 0x6c41928f090fdd 0xab4061853f07f2 0xfe44dd821b063a) (w 0xab418e80c30a7e 0x403477240c38436 0x19746648fe32062 0x163a10dc0c30362))) (q (q (w 0xb243c342ad9a02 0xc760de87868593 0x30a192c34d0185 0x1e1a192c3252016) (w 0x3b943b181bd1712 0x12f2193c04f0436 0x1ce48018b5d1a56 0x1e1c0d781c10f56)) (q (w 0x178407b87e50da6 0x15bc0d88499125e 0x13c10d83250cbe 0x13b450c80c3064e) (w 0x16c20d8c1b10186 0x11d4134851d07f6 0x192432585dd1f4a 0x9fc5098224864b))))) (q (q (q (q (w 0x1c04381e31e2a 0x163a193c2e700f2 0x30dc27382530b8e 0x12f64e68b11149a) (w 0x18da28ec44108d9 0xb5c4cd83210962 0x15c62ac851e8a7f 0x22e22c1c2eb150d)) (q (w 0x163e2fc85858bea 0x167e456866111ad 0x171e263848b09f1 0xb522ebc4d11e35) (w 0x13741c84611852a 0x2ef2318c46f08e2 0x194c64546779b2e 0x1a4624684fa8cfb))) (q (q (w 0x2d1a35ec5f71125 0xef448146c3809e 0x36c35646c78c1e 0x1b2e136834281b7) (w 0x1b860e281b50e31 0x205a38dc04905b1 0x1c1a392c815002e 0x1f343b5c04f002e)) (q (w 0x1f160088007001a 0x140a3f1c37908d9 0x13243f145158a2a 0x293c4f287f68fc7) (w 0x212e2648cc48fe7 0x221a427c0170f91 0x149a428c899002e 0x217623688598bc2)))) (q (q (q (w 0xe42430c5fb1021 0x35f245ec3f1001e 0x130c34848c78992 0x2346001813a9197) (w 0x12e625c85990c6d 0xd420f6c49303d9 0x2a022ccc1390262 0x183433348e18996)) (q (w 0x204a489c62d0c56 0x1c7249bc72100f6 0x1ec03a87190236 0x1ca408d904a80f7) (w 0x554679807b0f36 0x2e94237407b82b6 0x17946c749418bba 0xd4c1aa846c92a3))) (q (q (w 0x25e63308c3092a7 0x5bc1e584dd034d 0x1c1c6aa84910686 0x8e4119831f0bda) (w 0x4941ec8351047e 0xc642f4870a92fb 0x17b4383497d92fa 0x1e644be8d2f12ff)) (q (w 0x20ba4bec7c10376 0x30624c6c831002e 0x84c2b5499b8cc2 0x30643278bbc934b) (w 0x47456987069377 0x1f2466a89bb164a 0xb524ddc29505ca 0x1f6c081c10315a2)))))) (q (q (q (q (q (w 0xa5417289bb01de 0xd224ddc8831c8a 0x9e42ba49e58616 0x2866062813c8aeb) (w 0x391250ec64f182d 0x28764418a1d1832 0x28864dd81c70ea5 0x28be4dd81bd0ea5)) (q (w 0x28945b6896d0e0d 0xb7c3a682d1040e 0x348a51bc7c9052a 0x11f44b687070416) (w 0x1e746528ed5144a 0xa5416f8a37036a 0x1f2451787791c8a 0x28be44189bb0ea6))) (q (q (w 0x4cc096847d0e0d 0x1f2416882d51daa 0x10d464f4a37852a 0x19c450d817f144a) (w 0x9dc0ec88890e56 0x1f2454e821704f2 0x7ac4dd875300be 0x1ba434d82df146e)) (q (w 0x152451b81eb163e 0x6f43bc4a3785be 0x17e440a8a371477 0x28bc44281b50f3a) (w 0x22044dd87531106 0x1a7460b4a2f9442 0xb4251bc7c903f2 0x78c3388a371ba2)))) (q (q (q (w 0xa5417187c90dee 0x78451b8a1a949f 0xb8c3e480dd05aa 0x4b43834a37852a) (w 0x28de5278a370266 0x15ec4468f391109 0x28dc3ce84c114d2 0x28844408ef51112)) (q (w 0x223c4418a2f0ff2 0x28764418e45143a 0x288600b804f1101 0xdfc0e981d70a45) (w 0x123c1e54a2f8f9a 0x293e7d08810946f 0x34003801118c5 0x29ee32a895694cb))) (q (q (w 0xad43ed85f70fa9 0x74400681d505d6 0x44003800d149e 0x193c7b44a4f8fca) (w 0x2a7652787449503 0x28da55fc42b1c05 0x17a43f44a37893e 0x323257dc76b158f)) (q (w 0x3457d4b018996 0x2bee54e80070022 0x4ac2418ce308e1 0x363c1b444838882) (w 0x126424d831e960b 0xadc16e897d0fa2 0x1f6c65b8d2f15e6 0x1c1c22085ef0f6e))))) (q (q (q (q (w 0x8fc0e881d50466 0x3400380110f82 0x25f622383ca863f 0xc7a583c49f1be1) (w 0x1d1454e8afb0bda 0x16841c88474863f 0x2a76324864b0bba 0x19a256ac49715a9)) (q (w 0xc7a57dc64b1a9e 0x25f46384b17838e 0x1c0088527070a 0x25f60eb81d3001a) (w 0xad2592c5f70dad 0x74400681d50d06 0x2cde63187e883ab 0x1fa2427c21b109d))) (q (q (w 0x4459b4b498be2 0x1fb259bc00d000e 0x8e4190832b1502 0x2d5624d845c969b) (w 0x2b125aec4cb14c1 0x16dc29085231b42 0x1f4411c81d703a6 0xf4c27d4ac5962e)) (q (w 0x2d8e215850096bf 0x4418f81c50e3a 0x1f4424e800d000e 0x1fa432e897d162e) (w 0x2b142ac85170be2 0x4458b87d10dae 0x1f2228bc00d000e 0x16cc264851d0bee)))) (q (q (q (w 0x1274783497d8472 0x2bfc1658b4b0796 0x25f447084cb0b4e 0x8fc664865d1196) (w 0x3400380110dae 0x2d240e981d70a4e 0x1f442db86d70a2e 0x340038011162e)) (q (w 0x3e2431c884e847f 0x74c0068a650fd2 0x1f3458b87d103ae 0x184c644423f847e) (w 0x346c1568f5a8a2f 0xaac77042ad8932 0x8cc2db8b3d055a 0x1f4459b865d1992))) (q (q (w 0x21843e44233962e 0x3400880070466 0x15f42cb839e8467 0x3d9431687ed11fe) (w 0x14a43ec83190942 0x30643ee8b4d0c06 0x9e42db823f0cba 0x332411982e90d92)) (q (w 0x4458b87d1166e 0x52119c00d000e 0xc7c119823f837a 0x8ce00680070022) (w 0x34119810910c5 0x13ea119c0070022 0xe7e26182ad8916 0xf2a31cc49b17a9))))))) (q (q (q (q (q (q (w 0x2c223ecc4970916 0x4944cb484f826e 0x25f6119895290c3 0x1f744a68dcb0e25) (w 0x361c23881050256 0x13343ba8799036a 0xf1c4be84b10996 0xd541dd83c106a6)) (q (w 0xd4c238497d8466 0x361c4d8823306aa 0x25f472081c70376 0x8cc1dd83c1078e) (w 0x159449d497d88be 0x29964338cec932f 0x148c28f82690b65 0x2b162ac8c728a47))) (q (q (w 0x115257fc08d030d 0x6fc7204b178936 0x2bcc47a86830e9e 0x318c385885108b2) (w 0xf1c4be835506a2 0x204411983bb0782 0xba469948f59f42 0x2d260e3874e966f)) (q (w 0x15ba5a5d00f1dc9 0x2d36293851f0402 0x36ba5b6c4d11bb9 0x130c6d74b758992) (w 0x2e262f988da96ef 0x7fc1124ba5802e 0x17a43b24bb185b6 0x2f6607a845897a7)))) (q (q (q (w 0x2f7607180f30f81 0x1f025f6c1271d1d 0x1f025fcc11d024e 0x23d2601c06d00c2) (w 0x4c603cc550012 0x1314609c4231b1a 0x195c27d87c70a02 0x31560329004986f)) (q (w 0x322e2ac837b18f9 0x2e666c78b9908b1 0x10ac4694c938572 0x187c1594cc5883e) (w 0x70c457461f8bbe 0x13c46e8cc9199f 0x28c44478d2f1142 0xc643c582e70c42))) (q (q (w 0x33762b289ac99b3 0x33741f38cd91c01 0xa4c20243e785d6 0x55c6a48f29007e) (w 0xeac248800f0b5e 0x25447c583a70742 0x28fc1fc862b1a7a 0xbc118831704a6)) (q (w 0x196c4d68ddb19e2 0x33241f38e010c3e 0x2c14579431785d6 0xc5c62688de874f) (w 0xc5e413888f12d2 0x1afc696805503e9 0x1b7436f88f31332 0xe5446f41f586e6))))) (q (q (q (q (w 0xe5628385f106b2 0x15fc46f8cc91fdd 0xacc45081f5072a 0x181c43485e50882) (w 0x10fc3ba80331822 0x15842b288d910fa 0x231445d82130a52 0x2a0a019c2e91a66)) (q (w 0xcc30441f58c42 0x3f429c403385d2 0x223c0f181d90066 0x237418b8767104e) (w 0x33c45aa878a8067 0x93c0e388af037a 0x1742127c767055e 0x94e118824704a6))) (q (q (w 0x1d9a157d03910f9 0x237418b8395838e 0x126c07e8b6e87cf 0x22bc3b381bd0f16) (w 0xc5c019824f07ce 0xce44788dd104e 0x2d2127c02f1f35 0x3eba18bc0bf07ee)) (q (w 0x135c69b43e784f2 0xfe6011815a87ef 0x9e44f2450781ea 0xbc01584588b5f) (w 0x3de4019402b8882 0x122c24b88bc8067 0x11ca2e8c4fb09fe 0x1e2a30fc3fb07fe)))) (q (q (q (w 0x3d34639462b8926 0x129424980088dbb 0x21a61c28ab68dbf 0x3cc2019d01f0065) (w 0x3340c34951892e 0x11ec0b84969818a 0x2ade2228c7e93cb 0xd32582c48b19f9)) (q (w 0x2dbe32e86030ac2 0x1e2a63fc4c31a6d 0x124c22b4cd981e2 0x338e0788b5499bb) (w 0x27744ed825d1d21 0xb940aa49db8132 0x33c624d84f893bb 0x33de22280eb08ad))) (q (q (w 0x22b267fc4cd1c9d 0x1162687cd971996 0x17e441248c99192 0x115c0128b5a9a47) (w 0x126c6718cf302b6 0x34ae6648a7896b7 0xeac0678b99196d 0x554679815b06a2)) (q (w 0x33cc1aa40cf95e6 0x2322067c0cf088a 0x33c283c5071c4e 0x20944b38609019f) (w 0x33243f4844f1a56 0x259e2fb88149193 0x34ae1dc83c30959 0x7240e389370e91)))))) (q (q (q (q (q (w 0x2fdc1bc8008926f 0xee41fa8c8a97ef 0x1d222b8c5710a46 0x206c2a18935038e) (w 0x1824301865d1032 0x14a42db8b511046 0xfcc1e98ea496a3 0x2ccc7eb4d3188ee)) (q (w 0x2a1c32e84991f02 0x145e1e18516950f 0x353e1de849f1ab5 0x19746a8c5f11049) (w 0x35be07681529ab7 0x10f2055c26f0155 0x39540d84d1f9a3e 0x35426bec8170e4a))) (q (q (w 0x35426d5c45f0e4a 0x36ae40d8dab0932 0x205c2648f1d1aa1 0x3a926d5c81b1b56) (w 0x1c9446584c91e62 0x36ac54288250cba 0x36b654288252016 0x3ddc3f5860f1d49)) (q (w 0x19746d585010f8e 0x259c6d68a85104a 0x259c40d4dab9036 0x1dbc0d7879292cf) (w 0x36ac27d849b150e 0x17c44644a8792ce 0x206c6ad8a869b57 0x160e2488582950f)))) (q (q (q (w 0x206461f81bb0f25 0x7243904c3f950e 0xfc4549ca931ab7 0x169c2924dad87fa) (w 0x356c60a8d070cca 0x206440b81450436 0x34c42008a92828b 0x3a946d6814508da)) (q (w 0x363c2c1802906ca 0x2a1c40c8d3b08b2 0x30fc0018005201e 0x18240a686031532) (w 0x39541e983b4828b 0xfec752838f06ce 0x110422186dd0296 0x2a640a681450bc2))) (q (q (w 0x403c54388190c12 0x35420a2cc3f0006 0x403c54788170436 0x5160a285591036) (w 0x17c44128de31515 0x206440d814508a2 0x35f46a84145950e 0x30fc40d814512ea)) (q (w 0x48c4064145a01e 0x1c24197832b0f26 0x14ac7db87210826 0x55413c8597096a) (w 0x365c4138a871032 0x104c4b187ee8827 0x15ec4094413904a 0x365c41384b50826))))) (q (q (q (q (w 0x104e4128a871032 0x2a2a228c32b1c71 0x1142295c64f12f6 0x7c42958827096a) (w 0x51c20989351392 0x16dc54388190bfa 0x270c19b4413904a 0x30c0dd8793207a)) (q (w 0x104c40e900f028a 0x209454388190f6e 0x165c1958d1e8187 0x30c0e18958828b) (w 0x117c4128725002e 0x2082061ca871032 0xbb405180c314ce 0x20943928509150e))) (q (q (w 0xcc43c940a388be 0x1c941958329104e 0x159430140c388be 0x1e4c1cb8fd28663) (w 0x30c1958329104e 0x1d2422f88250e4a 0x77440c40c38146 0x6d406481c70f26)) (q (w 0x8ec25389291b62 0x6f4829876f0462 0x1edc2fe80a30e92 0x183431785b70576) (w 0x142428188250c9e 0x6c2064c8251b2e 0x32440e8b4b1b16 0x32640d88250c9e)))) (q (q (q (w 0x124470a84db1d49 0x139c4a486290b82 0x37941a08f7b1922 0x180c30682e51aaa) (w 0x776412864f0c0e 0xd046bf812f0541 0x179c6488ea505fe 0x140c25384a30922)) (q (w 0x265c2b0855b0fae 0x181c301860d05de 0x77422088250c9e 0x179c28a847083bb) (w 0x18340ee82c50596 0x209432786070c06 0x128c3eb41dd8882 0x3d2426a8ea51bbe))) (q (q (w 0x183422081dd1872 0x36c20eec8250c9e 0x24a447684550b82 0x24ec327862f0bfa) (w 0x4cc23542a1904a 0x203456b881105b2 0x9a472880c901f6 0x77440b85590b62)) (q (w 0x179430686291872 0x398441082a1088a 0x18bc2fe89290b82 0x3d247fc893b14ba) (w 0x3502150c8250c9e 0x1d2440681110186 0x2d2c1768f0d103a 0x365c15088130436))))))))) (q (q (q (q (q (q (q (q (w 0x193c40d81dd102e 0x32440640c3904a 0x77440b864f1e1a 0x4443a442a1904a) (w 0xb1641280a31e8e 0x20344e4833d1ff5 0x207415087ef058a 0xffc2d085a71042)) (q (w 0x30c40d81dd102e 0x126440c8ff91b2e 0x156440e42a1904a 0x1d240518dd7029e) (w 0x38542708793036e 0x12647fc88190542 0x206c0ee88170c9e 0x28e4128d971276))) (q (q (w 0x20846c185610435 0x23b44c7880d0192 0x1edc061893b0146 0x77440b88250c9e) (w 0x30b421e40a392ce 0x49423840c383e2 0x2b2469a82ef0bc2 0x12c40e640c986fe)) (q (w 0x20744be81f11296 0x1fbc07080ed0656 0x4944e1880d0192 0x1d247b887211af2) (w 0x71c49b81c90ede 0x20845a888270386 0x113c3928a670146 0x6ec3c988251026)))) (q (q (q (w 0x53e54388188193 0x197466340c98192 0x1d247e98813104a 0x7340da8792839b) (w 0x40f454541cd8e92 0x20543db81bb0f26 0x3244098a871032 0x1d22064c1cd104a)) (q (w 0x398c4108cf50d9e 0x28c4138b4b103a 0xe4c0d888250192 0x209422f87250192) (w 0x2084731881c839b 0x209c10d8e311696 0x1c9406483930146 0x2032051c82508be))) (q (q (w 0x290a051c0a3039a 0x379454540c98ac2 0x28c40b81c70e92 0x254a051c967104a) (w 0x73664a8135025e 0x1c220eec0030201 0x1441bb421b84f2 0x10342a78a2916e6)) (q (w 0x28e051814e80a3 0x28a0a7c65d0699 0x4dc53042a1950a 0x1484024821c858b) (w 0x2f341c843778a3e 0x4dc23a43979976 0x2ae20180aa8827 0x1932201c44117b1))))) (q (q (q (q (w 0x2404478443d9df2 0x2d84150882288d7 0xfd41f8846a8543 0x14560928d3689cf) (w 0x3992295c329103d 0x19f22c1c3c30986 0xd941d745c18996 0x1c861dc8d9e8cfb)) (q (w 0x1c961b1809307c9 0x1d262d084db1791 0x4012196c32d0d41 0x172c05f46a180c2) (w 0xa7409882d48edf 0x1ede07a8b2c8f27 0x17fa3ebc0f51199 0x3141a947ef925a))) (q (q (w 0x203628e8db514c2 0x4012408c1691719 0x124c51a4815807a 0x77600581dc902f) (w 0x31e22a80c7090d 0x326a40cc0990175 0x9b436c481b8ca2 0x207e30686491b92)) (q (w 0x110469d880d12e9 0x208e328881e9043 0x35a2413c26d0b65 0x2aa459548cd8a82) (w 0xbb43b249299e82 0x474383492d9012 0x9247e44935824e 0x109c62a493785ee)))) (q (q (q (w 0x25262a885fe884f 0x3aba0a4c7f30291 0x126c68647f3898e 0x259e18687789297) (w 0x25ee43f85f3113d 0x1ef24cbc5ed0f55 0x35744a447bd91ea 0x1f82514c05f0aa2)) (q (w 0x17a446b42338466 0x28d62f688d48fc3 0x2f2501c4471405 0x131c0d24a858856) (w 0x28d44444a8782c2 0x2a2e0e28736946b 0x1eb2549c6151569 0x6d43b44aa98bd2))) (q (q (w 0x2cb60938b0295af 0xa5451f8b431db9 0x2d2e2f4887a9687 0x2d4607380f90f79) (w 0x2d863a980170ea9 0x2dce3fc80170ff5 0x2e3639781b90f41 0x22225e4c5f5113d)) (q (w 0x5c44e4bd98bf6 0xe246b34c2d9116 0x195c60c43898416 0xa6e14d8982987f) (w 0x41221e7c0eb079d 0x15541d84c55966a 0xec61a983510f7a 0x10961b084250769)))))) (q (q (q (q (q (w 0x138e1dc83bd09c5 0x215a648c653103d 0x6a264dc48b092e 0x2e4c1194cc782be) (w 0x293e8108a4e9727 0x40925d2c5ed1749 0x4ac5fc4cf58932 0xb1626682c497f3)) (q (w 0x204228ac4d70a29 0x3dc1e74811853e 0x341e2508d4c879f 0x139a223c44716ed) (w 0x110c40b44e789b6 0x21063288840902f 0x353a25ec64f0979 0x14d479b4b77800a))) (q (q (w 0x11ae26d846a9a1b 0xfaa549c5db1525 0x3dc1d343eb8a6a 0x322e1dc8c8a874f) (w 0x5225a1ceb91685 0x3f437e4149828e 0xede2a083b68dfb 0x294a5d2c5fd1749)) (q (w 0x184c7f84a538222 0x131c27e4d318cb2 0x40844c74d4d891e 0x26a64d48a0a9a9f) (w 0x35460b0815d180d 0x356e442853b0ff1 0x268a586c2311619 0x38343ee4d5d8cb2)))) (q (q (q (w 0x32426b3c35306aa 0x10745ef4c918996 0x5c4414d798852 0x19847804d7d9126) (w 0x1f1c2158bde9b3f 0x32c41d64dad8a02 0x15640a5837b0b56 0xf962c583e48297)) (q (w 0x162e2508319031d 0x38ca213c08f084d 0x21b22d5c41f0856 0x19744db4cb18be6) (w 0x204c17589b78c0e 0x37262658dae9027 0x2b626e5c0e91bed 0x33fa5afc4cd16be))) (q (q (w 0x21845708159007a 0x17c441a4cff824a 0x312e21a8c4a9b9b 0x374600b804f1109) (w 0x375e442863920ad 0x1ef45a880870b15 0x2b440e4ddb971e 0x230440ec65d176a)) (q (w 0x225400b88851ba2 0x20747ca88849bbb 0x37742f68dd6903b 0x6a240ec81d1182) (w 0x146c0ae8187126e 0x375e62f88b88a37 0xab26eece010145 0x29e441242ad898e))))) (q (q (q (q (w 0x23246fbc2eb1be3 0x383e0d787889c1b 0x338c7074e138936 0x3c47074e3387a2) (w 0x1f1c757844308ae 0x1eb47098e330f5a 0x227c26687ac9c1f 0x1c4c3558c270d9a)) (q (w 0xcac69988c319da 0x38ce2588aab11ae 0x13fa71cc55f1775 0x132c32b8d551c1e) (w 0x13fa548c7651522 0x383e75784e789ce 0x195c3b28a911bb9 0x195c2478e0e9523))) (q (q (w 0x6f43c44e0f8996 0x13ec5488e0f1c8b 0x13fa548c4cb0cae 0x2a44707c4fb07a6) (w 0x1eb2548c6570996 0x14d478f4e4f928a 0x223443d88c31cb7 0x23243df900f11ae)) (q (w 0x398644f88091e66 0x1d9408887431079 0x398644f88091cc2 0xeda736cf1f1011) (w 0x1542bd8803097e 0x1b9435f86ef0e1e 0x3c8c2cb86e71332 0x2324687876511be)))) (q (q (q (w 0x21944678e6d111a 0x21ec1b988b909da 0x156c2b088c311ae 0x202473085290aca) (w 0x396c46b4055913e 0x3e1433646e79e66 0x22e2401c8090cdb 0x20242a0cf1f0a82)) (q (w 0x227c446880310f6 0x21ec29788b89cc3 0x235c55688c31e3e 0x202444688031cc2) (w 0xcac6a04803913e 0xdd419686329a83 0x3474372870f076e 0x20f406e82431172))) (q (q (w 0x15ec56f84bf1a82 0x233c1b98d170dde 0x165c44f87e910ca 0x34cc4618d0f11be) (w 0xcac42f86e881bb 0xcb63898da68487 0x1d0c41e837589d6 0x165c06e887b0aca)) (q (w 0x1d9446b88c311be 0x23245558d331a1e 0x227c40484ed1006 0x350441e405580aa) (w 0x230c6878f0d11be 0x13b44988efb10f6 0x154082889f1012 0x21c07d8fbe81bb))))))) (q (q (q (q (q (q (w 0x1bc0de87890936 0x4cc096873b0e16 0x3504377883d1ad2 0x14d42bd8d1715be) (w 0x34cc461859706e6 0x167c02a81051012 0x37432b88df09da 0x15044464055913e)) (q (w 0x13b42cf880900aa 0x15643d889f01ba 0x403c44686e71185 0x21ec02a87651192) (w 0x223202ac89f1012 0x1d921dbc8c90cda 0x20f42cb83b706ea 0x159456487431186))) (q (q (w 0x195c2cf88df00aa 0x2024276889f01ba 0xdbc121850c80ab 0x38cc237846d020a) (w 0x235c54888df0b2e 0x34ea06ec4411556 0xb143d684411c26 0xdbc2cc84708487)) (q (w 0x12c4278892908aa 0x1eb41218c11101a 0x110406e883d058a 0x2a4446f89630fd2) (w 0x14a43038aab11ae 0x182445c8d331186 0x22e462f880900aa 0x1d944648c5e80ab)))) (q (q (q (w 0x37c202ac8b900aa 0x156404805505d2 0x12c42698f2d0f59 0x90e2a48e5c81bb) (w 0xdd65138e0d1119 0x66418388550175 0x23c64b849f031e 0x3abc39d87890856)) (q (w 0x134406b81c5037a 0x1a2c3d68d25098e 0x1d946dd81b50d5a 0x37446f832b06ea) (w 0x71439d40dd80aa 0xbac4648dd68333 0xd241838b70876f 0x1e2435980fd0936))) (q (q (w 0x84c1ce81bd0d82 0x126c72244bf80be 0x37420384f909d7 0x1e2407e8b548a1b) (w 0x12fc1ac8541837a 0x153c513888d0a1a 0x25e446b832b04f2 0x1d9402a90391186)) (q (w 0x150417743b7876e 0xaec02a8213028e 0x1d941758d22897f 0x349225fc359097e) (w 0x1a6c75182c30002 0x6f436086ab0d1e 0x602f8111073a 0x143400084bf1171))))) (q (q (q (q (w 0x25e446b854f04f2 0xbbc81c82a31186 0x21944468df70eca 0xcac15d80550426) (w 0x235c13c82428003 0x1a9c55686971172 0x40e402f8db71186 0x23241db8765104a)) (q (w 0x154513888d0002 0x17e46ee40018656 0xede29b8c86873b 0x230a25fc0751add) (w 0x110c758450d876e 0x1d922a0c3a308ae 0x39122ccc37509d6 0xbbc2cc854101fa))) (q (q (w 0x1d9402a82130576 0x1434000887b06ea 0x42c727450d80aa 0x15061ba8765020a) (w 0x143444f86391c89 0xdd415d82ef0eca 0x3aba286c0550426 0x25445678e390b06)) (q (w 0x13b42cf88d71862 0x3abc1ff8a0a8b07 0x10bc4ae8f830916 0x227c000887b0abe) (w 0x235c2cf89510b06 0x21ea286c4ed0a1a 0x30cc6c188c32072 0x37427584fa8b33)))) (q (q (q (w 0x237c548889f0cae 0x3761ba87650a1a 0x125c758903b1d5d 0x37443d8c370916) (w 0x195c548889f0b32 0x1d9402a850d11be 0x347c45c40dd86ea 0x2b2446b88c30b2e)) (q (w 0x237c19580551676 0x2df4649450d9996 0xc1c0de80a3128a 0x6d41a482430f5a) (w 0x21ec02f86ad0d26 0x11041ba876500aa 0x150413c88b91812 0x444f84410b06))) (q (q (w 0x237c195850d10f6 0x602a80dd1996 0x31f206ec5971a3d 0x375a121c3ad07b2) (w 0x1a8c161450d8002 0x6d43d64541953e 0x33e4275824e8b07 0x84c16f82950ce2)) (q (w 0xdd43b2850d107a 0x13ae513888d00aa 0x1f1c3d6842b0fe5 0x1cec24d850109f6) (w 0x6f40e28789036a 0x289c44683750eca 0x2c0c09985828b33 0x182407f856b0e16)))))) (q (q (q (q (q (w 0xb7c14a843f09d6 0x84c2db85f90146 0x22e41ba876500aa 0x143441e8a27111a) (w 0x13ac2cf859889d7 0x39143b244eb89da 0x34643e9458386ea 0x1d341688f2b0e76)) (q (w 0x289476a8b13038a 0xa5410987e9062a 0xb7c56481b50f5a 0x20f427583750eca) (w 0x28c2c180550a1a 0x2ca40cc44eb94f2 0x1c2c128824705aa 0x286c60d896d1e56))) (q (q (w 0x1eb42c184eb0dee 0x28c16f8295036a 0x1d9402a821314f2 0x156286883d06ea) (w 0x154051cb5711b5 0x58424784868333 0x69423b84aa86eb 0x58421e44eb831a)) (q (w 0x4146ea443d8c26 0x184c26c86488a1b 0x1edc2f28ad28b07 0xe9c2f28cda8b33) (w 0xbac05146339592 0x110c245892e8147 0x6660cc88ac8cdb 0x964347c1bb0f59)))) (q (q (q (w 0x3dc0aa815b0b32 0x276a051c0a30332 0x38c561425989c2 0x375a34bc29501e6) (w 0x4a46b940a38146 0x17942308d6c8d47 0xc6422b89bf0bba 0xeca230c0fd094e)) (q (w 0x10bc6ae46a786fa 0x1b9e1c18c6a8d83 0x15e21f7c55907dd 0xd9c22e45798962) (w 0x1d0e5878c0a8e1f 0x1aea3e9c2892081 0x203460846bb8c02 0xf0c25547f38882))) (q (q (w 0x111460844ab8772 0x20366078cac9007 0x37ea412c08d14ed 0x23c05d48558992) (w 0xff61fe86c490bf 0x1bd2362c3cb17ed 0x127444c4865899e 0x133c44c48c9891a)) (q (w 0x17ac44e4899898a 0x24c62fc82a0919f 0x227460182eb02a1 0xd42f581050182) (w 0x1d5407788f9057e 0x21fc1ad8050806b 0x3e2c175886f1eba 0xd435c85eb113a))))) (q (q (q (q (w 0x15fc44f8891112a 0x19cc34486b70eaa 0xcac06e8849112e 0x72439681bb0b02) (w 0x17e415081c30ef6 0x54201ac891038e 0x227417583e91806 0x1aac15f85eb020a)) (q (w 0xd2028c0ef0e26 0xcac02884b30972 0x1dec3aa857f113e 0xa840e4872d0386) (w 0xd644881c70bf2 0x3a028c0eb03bd 0x327a060c44716ea 0x37604e81a902f2))) (q (q (w 0x220a0efc59b1cd5 0x267a259c04f0bda 0xb745a144b98cbe 0x6440908f128aff) (w 0x2f7c12c86d68b03 0x57c0b0815d0482 0x16043ea81a30356 0x35212cc08f011a)) (q (w 0x90436b844305f2 0x27c04e809917be 0x90217cc7d50346 0x2745ef881705fa) (w 0x2343ea809f033a 0x4cc36b419d811e 0x13845ef46738e6a 0x3dfc41a468983da)))) (q (q (q (w 0x212645d86b78ce6 0xbe40ce81a90d12 0x5e4046808702fe 0x13445ef4897811e) (w 0x4bc36b4945898e 0x225c4498963826a 0x6740d489451146 0x21c047808d05f2)) (q (w 0x2f7a0cec17902fe 0x22e217cc4dd09ae 0x1d6244bc4b30bd2 0x2f445880610d9e) (w 0xd545ef83f31db6 0x115c2f08443088a 0x251445182f91126 0x2c124cfc09d0faa))) (q (q (w 0x107c2188bdf06d2 0x23c0e388a319e2 0x16043ac817f010e 0x22ec04e899f034a) (w 0x24dc17b88350686 0x6140ce8ed51d82 0x2343ea817f02f2 0x10120bcc087011e)) (q (w 0x9b402580b18162 0x3c0d5838704ca 0x62c36b8161026a 0x2740bc808714e2) (w 0x6920cec08f05f2 0xbe40ce817b12c6 0x67604e8087011e 0x212217bc7b51069)))))))) (q (q (q (q (q (q (q (w 0x2f7c45181a51546 0x5ee249849b02f6 0xd0e20f88430179 0x16b413880b30809) (w 0x71c45148439176 0xe43ac83431093 0x29c436b800f0b02 0x21c0bc809d02f6)) (q (w 0x2c24b1c161011e 0xfc405e40b1807a 0x9b412f80b10096 0x3c4b181ab04ca) (w 0x29c40c586d702c2 0x5e4043808f02f6 0x5ee0ce8893013a 0x21c12f825917cd))) (q (q (w 0x27c212cc8a3013a 0x2b2c17b426d8926 0x184057803b0eb2 0x2bc12c80bc815f) (w 0x22ec0ce8893013a 0xffc4a288a30d12 0x5e41368bdf07e6 0x3042057c17b011e)) (q (w 0x1ed43ac85811386 0x1b5c39a8445106a 0x251445d88a3015e 0x674449817b0d12) (w 0x6a2057c087011e 0x2fca0bdcec109c2 0x1d643da88931022 0x69476a8581106a)))) (q (q (q (w 0x6760af87d5198e 0x18460884450dad 0x1ed43ac81531386 0x1f5476a819f106a) (w 0x96435b81a284b3 0x22ec0ce82f91126 0x62c24d88a302f6 0x1f54057824102be)) (q (w 0x2f7c04f8087011a 0x2be047817904da 0x228c449867b1069 0xbe408286731176) (w 0x6a40d18689128a 0x1b5c04c8175011e 0x5e604380af01d2 0xcb20bdc9451091))) (q (q (w 0xafc20286ab0b2a 0x39a440b810517be 0x904181817b034a 0x5d404780b304be) (w 0x1b5c04c80f10eb2 0xc8404380af01d2 0x3b5441a8ec11176 0x5ee04687d502f2)) (q (w 0x2f7c1b48443162d 0x3824451841f0862 0x224c05e86a913ea 0x41409a8039057e) (w 0x1d640ba808f034a 0x3a436b809901e2 0x22ec1908087015e 0x5e476a88351d82))))) (q (q (q (q (w 0x5ee0bd808d0faa 0x228c0cec7b51125 0x22ec0bd894505f2 0x5e476a8ec1106a) (w 0x1f5405780f10eb2 0x3072057c08f011a 0x2bc4418179802e 0x5ee04782f91126)) (q (w 0x59414f818515cd 0x2f7c12086d70c2e 0x1f5404f809d0132 0x5ec043808f011a) (w 0x228c33d884282cb 0x11441a88930686 0x4cc09a8039008e 0x9040828bdf0dae))) (q (q (w 0x331c0d5816102ba 0x2343ea81650352 0x5960bd8087011e 0x160409a819d0eb1) (w 0xfc420f804b1146 0x99412f80b1017a 0x3b5441a82410d96 0x2c63ea8ec11176)) (q (w 0x4d40bcc1791125 0x2c411d831b030b 0x2c63ea8ec11daa 0x2f7c0b081850349) (w 0x220c043808f0162 0x2340b2817b015e 0x69409781788163 0x220c05886d702ba)))) (q (q (q (w 0x2be0bd8087015e 0xbfc06a8181090d 0x90436b844b0606 0x27404c819717be) (w 0x594057819b013e 0x234047808702f6 0x125460e40af8faa 0x3072058c0e91106)) (q (w 0x5745ef80b1133a 0x220c06581a1013e 0xc4c5bc40b181d2 0x220c05885f31172) (w 0x57405787d501d2 0x161415040b1813a 0x61c065ca250626 0x2bc3ea809d0162))) (q (q (w 0xfcc5ef40b182ba 0x11dc05d83d301ab 0x1f540c38189126e 0x13ac00b889282cb) (w 0x694057894505f2 0x12a460e417b9106 0x5940c1817b0303 0x5ee44180af034a)) (q (w 0x71c451842b1289 0x5ec0c689370176 0x59407480e10eb2 0x2bc3ea80b1034a) (w 0x107c78c40b182ba 0x146c0c480bb1092 0x66c0cf80c50eb2 0x2bc3ea80b10b02)))))) (q (q (q (q (q (w 0x17ec44140b182ba 0x27c26881a882cb 0x6240e388a31e32 0x2bc2c080c50eb2) (w 0x32a0bdc0b102ba 0x1f540bd81a3013a 0x220a065c0b102ba 0x3a404f8bdf0302)) (q (w 0x61c0d381a308ee 0x2c40658969031a 0x3072058c0af02ba 0x110468840cb8942) (w 0x60626d8b9082f7 0x31120c1c4970e1d 0x2cfc15041858252 0xa5416e8cb6833b))) (q (q (w 0x6860348ce8833f 0x1ef212cc11b0f79 0x145a14fccf901c6 0x131c1ba42f789aa) (w 0x13c00b888885f3 0x54c03487bc85ff 0x135469b4303897e 0xcb624b895a8637)) (q (w 0x1a8c3de434381ee 0x2a3a1bacccd0d0a 0x11244d943ff9a7a 0x2b843de829d0f96) (w 0x112609586a30f7e 0x1f82225c2ff11ad 0x4c43de42ff85fe 0xdfc63d44878272)))) (q (q (q (w 0x2e943aa44eb8aaa 0x11dc280451b8ea6 0x17b43bc458189fe 0xec01c82d68c2f) (w 0x2af463f8bf68ce7 0x130c6a246898262 0x11043f183cb0fb2 0x130e2aa8a2e8797)) (q (w 0x115c67b824f06a9 0x1ade05187648d47 0x2252365c5ed1101 0x288444847bf9ba2) (w 0x1f5625988928f97 0xba43ecc5f50541 0x205e4dd87528fc3 0x3ec2421c5f31111))) (q (q (w 0x1974465494589b2 0x258e02a88ac92b7 0x258a4cec0171121 0x4343d1499f8bea) (w 0x21b2086c8931176 0x17d402a49b3943a 0x276e17489309387 0x38dc41a89f19a66)) (q (w 0x351c6e588f49417 0x20f47c4850a943b 0xaac680450b9b9a 0x197400c817b1cce) (w 0xbbc41881c71066 0x51c505850b0362 0x11aa0bdcdcd107a 0x2722235c5a7070a))))) (q (q (q (q (w 0x31e20bdc17b14c6 0x17842368471029a 0x314a285cd3506fe 0x178436e417b82f6) (w 0xe14264886908e6 0x28be15182ee8dbb 0x56a538c0171e2d 0x47c6b387b701ea)) (q (w 0x11040bd82330252 0x359a3dbcc51105e 0x29de2208c1101ca 0x311453b8d990805) (w 0x1edc201c4411592 0x5ec628882f0466 0x20c40d88c208f6f 0x2b2450588350f6e))) (q (q (w 0x1ede0bd8c51105e 0xd7253bc1351889 0x308a1aec8330f6e 0x5ee0bd835d1992) (w 0x2d6a067c0f7019d 0x17cc40b435d81e2 0x2fe458188f48f6f 0x2a4614a80f301c6)) (q (w 0x2c0c01e8b6d03b5 0x2b8407286d70416 0x3dc43938b2f0462 0xb9466581af0f46) (w 0x1e8a0edc77f02f6 0x76c0918727835e 0x8cc1ae817b0efe 0x1d643db817b05ca)))) (q (q (q (w 0x205a0edc17b0be2 0x93c67c47b793d2 0xb7c6b0849b01fa 0x17cc3fc4aab852a) (w 0x2c6255ecaab155b 0x1e9c357869516d6 0xc1c5128ae50642 0xacc42981d91672)) (q (w 0x288c11982950ce2 0x52256fc2df1592 0x35c0bf8a2516d6 0x260c05a8b188293) (w 0x286c50481d91672 0x1abc34a868d0292 0x288c0a382330f4e 0x2d437041498642))) (q (q (w 0x286c5048b391306 0x1d3416f8149060e 0xfc082803916a2 0x2b7c5a88b030266) (w 0xb7c14a8ac9157a 0x282c0bd85f50542 0x1dfa0a4c1db028e 0x28260de868d8be2)) (q (w 0x282255ec1b50f45 0x1ffa0a4c1db0292 0x36b439841db8be2 0x3a54449895b038a) (w 0x3b9432e84ed1262 0x1ec415089c10f62 0x2b7e0a4805502f6 0x2b9e3bc80170ef5))))))) (q (q (w 0x1540bd869915bd 0x231c6c34adf8292 0x7043a0871516be 0x26f44ad81bd035e) (w 0x2b7c34c82a11dca 0x15432e817b0f62 0x6f43b041498292 0x2aac3048785019e)) (q (w 0x30ec7dc82df0466 0x5ec5058149116a 0x1a6658d8edc8293 0x26ec3d8c1b11019) (w 0x1a64095889b1592 0x2cb414f80f31be6 0x1d8411982df052a 0x34cc8b50bee))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9298280533166182596663),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16979255381),(12,9335174029560744943764),(13,824258248752439446),(21,118211795525765),(25,139649050722388),(26,4543789627942352545594866261221417),(39,139102516093015),(40,9298118379386046562428),(41,89464348029139843910148101),(42,138555177050236),(44,900799093062967305),(45,99135754568056224505602065),(61,6789090951236795219984),(65,900812294652559497),(66,131953274978448),(81,138550613057660),(84,67102983763327300746215558),(85,131402243891334),(86,15435874357),(87,716158662146629732),(88,5866771761404971090020),(96,1013428127752880263),(97,4058747622507218919465),(99,41542878107970445532528149560772698246),(100,139104932995241),(101,1013431422730141781),(103,8597142106236498755737),(105,116010960257179),(106,1004422577698472036),(108,5192891137763879513674653631381534),(109,1445725305213214745),(110,4888610422728648514998616997470353),(111,9445872508950931792053),(129,524942193997013566982808838279),(131,1396149973036507155),(132,80273342496889),(134,1144031963700297753),(135,761165517469425716),(140,1040455223410417811),(159,963870386419859607),(161,954848893111279751),(162,4685981958111746252841),(164,1121528264114577462),(165,5152348606011160997626634615423073),(167,9335174029560744943816),(178,14227898421),(181,92369178075176),(188,14362116181),(189,1121528264114225206),(192,9408956492909435781240),(193,1013427027905249413),(194,1040449725516685447),(204,16912449632),(206,9408969982263881269300),(207,959367338091905177),(208,905324690842787975),(216,1139527817136242775),(229,8265145769249180598430),(230,8523395679379462021252),(231,1148554810352271544),(234,959367887847710748),(237,11275313192),(238,810733705035423879),(239,77077913371531361771774111),(243,94569275629700),(244,98967590576260),(246,1148538315798208669),(249,9371617095063800545304),(250,9482770489700781113445),(251,8523251546600273862791),(253,981897982155915292),(254,1616862092798517303),(262,819750800968704134),(263,1035927981531660455),(264,1035923583082487942),(269,314470926191642825358326612009),(270,833265998501306502),(271,76169374120719644240347284),(279,139104932995303),(281,1966243),(283,633898146676441616215547707565),(286,10201342005),(287,702641815212294169),(288,102266259734690),(289,8560284662281073664198),(290,9445872512798751989847),(294,9445872477612233072813),(295,120960574595205),(297,77380624486820780614983845),(299,1067474069576982676),(300,8855153311844110745732),(301,109961364119624),(309,8191345248066774179987),(310,8080633274370178130068),(317,1491011),(318,92368641335345),(328,1080987069898621072),(329,1144037465621446814),(333,860288146155643045),(335,594266836123207892679391232132),(336,1474612),(342,1153045214363558047),(343,628933990896997336276363714585),(352,4058752127205888040982),(354,1013428127954034847),(355,3449161),(356,136349912072312),(377,1116994424628510761),(379,9445881515601102069975),(380,9224385467181551575197),(383,131949516423255),(384,981889732597473426),(385,72542965475144645926355090),(393,1139514621251829917),(395,932341889620869256),(397,140202431144086),(398,136349911810073),(399,1335320),(401,1819512527802261548),(402,633902377990552206066352316566),(403,6678482549341814923397),(406,1013427027905683604),(408,140754200109225),(411,10470162529),(416,105015575683230),(417,8301994212603360354457),(418,76775976848335908837245078),(419,13577312604388730732607),(421,548888),(422,9445872508401511735496),(423,92369446510632),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(430,8301994201055870820505),(431,123155906756704),(436,112163609419908),(437,116561655931012),(438,116561924366468),(440,1040435979809628329),(442,8855405539813737537689),(443,71939646596776408280121521),(452,9408879933364500881543),(454,1035945575865450695),(455,963883583378350214),(456,1035941177416278150),(458,139648178307169),(459,77077507502626044510847176),(461,136349911810145),(462,1153058404073177189),(463,1153045214363574485),(465,75264155657681749908463764),(467,7859258841285327528068),(472,69822882403525879189782660),(475,572019281995685929),(477,923326993851793540),(479,8302003224201131188381),(480,932334193106534532),(482,1661884893657489481),(483,986377388634980484),(484,819750800968704151),(485,633898146196749706356990746787),(486,9335169511113079136343),(487,959366236432547864),(495,9445881522749269713084),(498,72845898136035275568423052),(499,10920981455021548027940),(500,1139511872942481555),(501,15237582624166085582921),(502,33249297426092078395867158),(503,9187518998432739565764),(507,120410952949910),(508,828753051414331525),(510,126457260597391),(511,64987621964039615572770950),(513,5050891984595037727262989521961014),(517,1144014372185038888),(521,8191322758108935544991),(522,1085487370991116421),(530,8892375595753301155976),(531,7564070381167729320071),(542,631421964071223011381980946589),(543,117111411613843),(547,123709756727431),(548,8855405539813737554073),(549,1080932088410931287),(550,981902380739747989),(552,38387564200851427920633894),(560,9335133482319080759453),(562,1139542661415739549),(564,1720497661725778023),(565,1153061707843297487),(574,828761848849604741),(576,1004404982089474194),(577,69521167687169556727668870),(579,1080982120351064196),(580,2292169806059954773563903186337800),(597,1135030266232471759),(601,139096341905495),(604,9335137992517187403981),(606,77078356174431381488050338),(607,905309847033135237),(609,1085494517279514710),(625,1144037465621446861),(626,9408979025202968649887),(627,9445881507354227957967),(629,8892371093253386739845),(631,1148555357825917087),(641,1884387),(642,9335133482317738344545),(643,7859141737247776342149),(645,2776769486841604351089250393725225170239692944),(646,5571380628855558955049),(647,77380587593326032367927453),(648,4685941425713019543593),(649,886432171444096440866301599782),(650,120410952949913),(651,9445881515601102094555),(652,138553498271797),(653,963886878691368984),(654,122060220833990),(657,76775645027646455489872070),(661,11437445226700862644246),(662,126457259958377),(665,1080990367828877417),(668,139648446742553),(671,945851176566060885467527635054),(672,2292093043198753985496359578574870),(674,1121498018819260440),(675,126451958226985),(677,16107118704),(692,10469777461),(694,131951865233505),(696,5152348606011197913643226270081222),(697,131951865233433),(698,4685981958109129048105),(699,572008833883758614),(700,1004372541730906137),(701,4685981958111276752969),(703,824258247879999636),(704,140752589643984),(705,1153061707037786271),(706,16912252981),(709,9335065910729531097228),(711,2064437),(712,138554573168781),(713,138554371571884),(716,7859141737247776252037),(718,1085494518957596873),(719,9482761497890326970464),(725,8302016732800453058632),(727,11806479219254102499369),(728,1080995317645164718),(729,1144046262788145326),(730,1144045712428351662),(736,77078356133924276428005582),(739,1013430326977495199),(740,136905372737705),(743,77380144848956864553672879),(744,77379738971042149819809991),(745,38387564223371075929227312),(747,1013430876330254481),(748,9335137996365679403184),(776,828762948898177174),(779,116558702518300),(780,1144052860663316666),(782,170432825581606),(783,131406069620886),(787,77078356174430831597912226),(789,9371941405372919562268),(792,69521167673658756234920070),(793,616563962889343858983386161284),(794,631418941572030871145016451222),(796,1013428127954018461),(821,828761847507329157),(822,1013430326977274009),(823,1769950938648330244),(824,1121496924677243028),(825,855785096552194183),(826,1823994134176776196),(827,1148554808405721172),(828,959366236768223379),(829,572010484828921878),(830,7859249834636969312389),(831,1720444883154165815),(832,34156139369251541321482288),(833,959366236432547868),(834,968375087102369939),(835,97318054699140),(836,68010010372119423368839315),(838,10470006812),(839,138549069316193),(840,1153060607929073883),(842,3449129),(843,60150848751905175040630933),(844,42208039780443430818662317086655512600),(845,3547433),(846,1139514621721690274),(847,1148557007496061085),(848,7674561691126296838279),(849,66498779207022258014027910),(850,3137847),(851,8560226112736668483719),(853,3547447),(857,3547457),(858,37783101282021519170609160),(859,138550612819992),(861,5172633494215048101902095211765894),(862,14362001493),(863,3514697),(864,1148550411231764639),(865,16979533911),(866,8043748803320638677191),(867,1153060608935690459),(868,756685010740740136),(869,123159530381408),(870,1396185707164459033),(871,4685936918815998140441),(873,9335065910730269368468),(875,80273342496868),(876,1153061709319880926),(877,257515709381291302889053274120),(878,70126220946838673497178280),(879,995412629462950021),(880,10604380185),(881,3449191),(882,3481959),(883,8560329696077853892743),(885,136347026006057),(886,900800198816596040),(888,24764162152),(889,3481969),(890,1153054010859307215),(891,1121499673590669445),(892,99136086640987943144570948),(894,66498779292603296593019037),(895,1139534415078768788),(899,954843394345042004),(900,314470926191642825358326612016),(901,1134987379439861884),(903,990909029768396933),(904,38387564200849228427616278),(909,7342659925882862485639),(910,657604719426961424),(912,1144037465621373086),(914,71334740861516989435453573),(915,10604019741),(922,959367336615452819),(929,72241804080033096134967464),(932,1148557009375387855),(934,1121500773102297223),(935,684627416702812184),(943,111225861386504544165945392),(949,9334710100518767632471),(951,77682376290318932411252872),(953,1139547611097522360),(954,1143994578694602878),(961,13577312604388730732585),(966,16108069005),(969,968375087236694163),(971,8892253978219175354504),(972,711649014467035166),(979,1441214007326769193),(984,5152348603290819590526042451017815),(986,572010484828921881),(987,1121512867729965080),(988,139104932921569),(990,131951194325124),(991,1139537163924217958),(992,963850593599782998),(993,1130524467044843668),(994,139102583545977),(995,140752589652175),(997,1139533865389334624),(999,1139534415213011092),(1001,1085469776657268881),(1002,139102583201892),(1003,990909026278645893),(1004,1474685),(1005,815235655193903188),(1006,819735405523927094),(1007,824258248953725061),(1008,136901614182525),(1009,1013428127752904905),(1011,1148536116775346326),(1013,1153060607123661005),(1015,25703686248),(1017,8191322759758337032324),(1018,1008886589873487968),(1025,959376681726009476),(1030,9372081033455251226808),(1031,60755311652703640501797012),(1032,968376734893375635),(1033,9187491968584946090036),(1034,7674741838409926541447),(1035,1121512867729408024),(1036,7674638255618497020039),(1037,1148557009375371469),(1038,1139537164662710374),(1039,9445881522747390787746),(1040,999920077985456290),(1041,9408979020803647176866),(1042,8892267487368790024334),(1043,1144046262788145343),(1044,77078356138419626764943519),(1045,139102919499976),(1056,77078356138425126470738101),(1057,131955623436400),(1058,1040432131384615062),(1059,77078356138425126470566036),(1060,15033204761),(1061,1153045214095073481),(1062,9408663734191356371094),(1063,549710363957796167558068674705),(1064,9335034403677772824780),(1065,6789217068525479428233),(1066,8302003220901925413017),(1067,1117012568181407864),(1068,1071983719068778662),(1069,7268841412844082880644),(1070,8781690632659889864870),(1071,7674768869354344947854),(1072,1013428126947205273),(1073,1116972980930379896),(1074,1153061708514468047),(1075,210560637919254),(1076,1040455223410835663),(1077,1148541615004549255),(1091,981901280825409620),(1099,8120991831),(1100,9408852910117939150934),(1107,855784546662424726),(1113,631425591512845717163984273598),(1118,8486484173537817460935),(1123,1153045214095073425),(1124,9335065932723589333078),(1125,1153060607929049303),(1126,13577312605488040976401),(1127,136353803968598),(1128,6715326495144419672197),(1129,1144034165945630846),(1136,1148557008301646014),(1137,138548935098465),(1138,855785096552554646),(1139,6936804533563372576901),(1140,1720444882952577055),(1141,779213455781740692),(1142,1153061709319733421),(1143,170427993604127),(1144,1148536116574019782),(1145,3383639),(1146,80273342496881),(1147,77380587593335930254500013),(1148,3383607),(1149,10604019809),(1150,968389381894381703),(1151,1720444884228038718),(1152,1153061708313116883),(1153,9445872513900076564684),(1154,66498963570875804693971084),(1155,1265559328744988697),(1156,188579062997086),(1157,8486331031906617188505),(1158,138003474981012),(1159,9445872506202152935572),(1160,4685981958110806728735),(1161,76473708756679523212951740),(1162,1148536116573626521),(1163,3383679),(1164,6936791010669057171596),(1165,7822108621017824526366),(1166,69824827285535),(1167,572008835561537558),(1168,139652204838965),(1169,1013428127551529110),(1170,959382182841196677),(1171,1148557009912430812),(1172,38387564200851427920756767),(1173,126455112474729),(1174,9298280511169976664088),(1175,990909030104211609),(1176,1474661),(1177,1148557009912299708),(1178,7822243730107432730708),(1179,105016045478050),(1180,633902378027486230457500319903),(1181,140204713124072),(1182,31133566520765789206003734),(1183,9408668240540568117398),(1184,14094442994028134785086),(1185,1040449725517078678),(1186,9408825870374541697174),(1187,990909030104408265),(1188,206716306792489),(1189,9445746392766927315089),(1190,210015244501047),(1191,1860056472676524126),(1192,1153054010859233485),(1193,8191322731717166416004),(1194,2629943),(1195,1153058409979388088),(1196,689132662241525788),(1197,1139547610023682263),(1198,1153054010859290825),(1199,7379386762146062336052),(1200,314474553079809160784839688240),(1201,138555176222816),(1202,9150274193224595308596),(1203,954848891298807869),(1204,846763051743076492),(1205,8855126288044705611828),(1206,846777897163399315),(1207,572008833883758630),(1208,7933005284632488460420),(1209,631407152995754114171500994708),(1210,120960709206164),(1211,59848580340445931772117127),(1212,136905372786913),(1213,138552828133462),(1214,968354193227153521),(1215,954843394345042041),(1216,1044947826982305928),(1217,105015844151461),(1218,9445872508949925167261),(1219,136904768299161),(1220,968389382095757447),(1221,626453277218428258123119820824),(1222,1139528367697477686),(1223,1148522920622260386),(1224,1148557009912398008),(1225,1153058409375244457),(1226,1153060607929073877),(1227,136350045741086),(1228,3383655),(1229,1121528813467394229),(1230,1139533865389129813),(1231,138555175993397),(1232,1148557008301629628),(1233,1153061707440586911),(1234,1080992019110232105),(1235,9335178533710127866013),(1236,77380550699847784446165189),(1237,10201571352),(1238,136904768397465),(1239,968358042658701342),(1240,689133764974657566),(1241,9187433421791803662420),(1242,13422796872),(1243,1121520015696658504),(1244,13422362677),(1245,1121512867729973332),(1246,14362001461),(1247,959379434061930644),(1248,10200981528),(1249,138555177050165),(1250,101165338624009),(1251,117661971955765),(1252,1121498015665127448),(1253,16912678936),(1254,1153058409375260853),(1255,9187433413538822389784),(1256,138548666081304),(1257,210015244443679),(1258,1013430876867526815),(1259,85772108308504),(1260,1148557008301383839),(1261,136901614182501),(1262,1121496922798080148),(1263,7859249834636969386117),(1264,12080840728),(1265,86871619936280),(1266,995397782834733202),(1267,9408974517204690936015),(1268,10201243672),(1269,14228324376),(1270,1139531116677685405),(1271,7674768858908179153032),(1272,136904701190245),(1273,6789226077373397647508),(1274,3514711),(1275,8560226109437798129797),(1276,10920981453922841731110),(1277,77078245444448234050519202),(1278,9334881264245931221125),(1279,75262642718388286111776792),(1280,69825297047590),(1281,1139534965237276850),(1282,139654889193525),(1283,1080963974516547638),(1284,10470006809),(1285,136904701190198),(1286,3800421132487614603295),(1287,1121528814003601461),(1288,1148555905367113890),(1289,6494042135699504857224),(1290,99135643833548586854195225),(1291,549700692219197857197899096214),(1292,7895918115861831000198),(1293,846777897297813668),(1294,8117526769664288407665),(1295,1148555358832025663),(1296,1139533859148005463),(1297,131954817966121),(1298,851279847053607069),(1299,16912449621),(1300,4464440867097980248089),(1301,1157562001888608356),(1302,1157565308677881968),(1303,833265997897203765),(1304,17046683733),(1305,76774980719650129266786446),(1306,136355549708400),(1307,1013431426018992285),(1308,4685981958111276490793),(1309,116558702215193),(1310,7379454324941129851014),(1311,828761849185280148),(1312,1474645),(1313,139104932995304),(1314,10469802009),(1315,711652309847171095),(1316,900799097895395409),(1317,136901614182485),(1318,1121499673590669476),(1319,1335449),(1320,1121500773102297238),(1321,71939646596776401702412313),(1322,136904768413877),(1323,1148548761561579679),(1324,1148548761762881695),(1325,1396163716931960863),(1326,1153061709319880894),(1327,10603634718),(1328,122060220833942),(1329,12214255669),(1330,38387564200847577482453014),(1331,139104932995273),(1332,14228103252),(1333,9408965508355497320607),(1334,255046176679795866753950859272),(1335,138550679355445),(1336,712789),(1337,7674638263315883761806),(1338,124809201172684),(1339,1040449725516734599),(1340,16912449589),(1341,1148554810352017592),(1342,1126024165952250003),(1343,64381867651527906635710611),(1344,77078356174462170967818414),(1345,139654889193573),(1346,8301958167859664371848),(1347,8302021208909404094606),(1348,1013430876867518663),(1349,131951059927065),(1350,123159530414176),(1351,118211795779732),(1352,571983915489871526578321498198),(1353,77078282306397989200248994),(1354,113260906135695),(1355,14227767349),(1356,136904768413849),(1357,569509848836932697064733999257),(1358,42540468476322859470383818767812706438),(1359,89464679944432381115809817),(1360,963859941059395735),(1361,1148531716178305178),(1362,8892267488468435869832),(1363,1720444884228038750),(1364,138549069291550),(1366,116559507857448),(1367,981897982156275909),(1368,963857191877664901),(1369,8117414164280441471121),(1370,631419243840446821342454792354),(1371,117111143178387),(1372,123709756727494),(1373,118210788761747),(1374,10604019737),(1375,1013431975707648145),(1376,38388006967746293204910118),(1377,60150848751903525773131908),(1378,616563963369035775440288284806),(1379,16912769145),(1380,136904701452472),(1381,71937838568131166416920721),(1382,9445872508401176191124),(1383,1153054010859249871),(1384,101166278189191),(1385,828761849185116293),(1386,1153045213960839369),(1387,86871887806489),(1388,1153045214095081631),(1389,1153045213625295005),(1390,905324690708570245),(1392,101165338640517),(1393,9334881263145278742681),(1394,8523251547150365376687),(1395,1139528367697264668),(1396,846777897163235461),(1397,1035937873579024425),(1398,16913170553),(1399,8855473099851636269140),(1400,1044962122310688903),(1401,959382182505652377),(1402,77380661366797577248817318),(1403,1022420481855627428),(1404,968391031027835033),(1405,77078171666487937311948990),(1406,1013430327111630998),(1407,6936754980772325261457),(1408,1148557009174143191),(1409,8523224525002509566087),(1411,1013431975708008605),(1412,549700692145365843257385468049),(1413,5030552625516973389041000359534712),(1414,138551150108828),(1416,633902378470018916152197423266),(1417,828762948898250902),(1418,8560329696077853819015),(1421,77075810226509984157679766),(1422,8117414159882394960005),(1423,13208332683068834390054),(1424,69824827088918),(1425,1080961229026295973),(1426,80273342496853),(1427,1153045214430716063),(1428,792725353370058887),(1429,13208440776058035019846),(1430,8523224525002509590663),(1432,1080990367828746281),(1433,1153060607929049247),(1434,1148518522441425049),(1435,136904701288617),(1436,11275640973),(1437,1121528813467541688),(1438,9445872508401511735444),(1440,1035946125218201747),(1441,828762948898046100),(1442,7859069664260307075112),(1443,1736825),(1444,684627416702812257),(1445,138551887863880),(1446,614090803816416128958354473143),(1447,628948803891247398021525471367),(1448,1080963426908545158),(1449,109959283875945),(1451,2064505),(1452,9445818456959444811983),(1454,1148541614467752086),(1455,1153045214095057055),(1456,1139528367697231896),(1457,1153045214430601361),(1458,9408924972110828724393),(1459,455617249381100916695742120071),(1460,532369834232725859626782916743),(1461,860283745827127432),(1462,8301967165713808564359),(1463,9335174021313602322601),(1464,66497856883338167914307732),(1465,1139528367697362984),(1467,8301958157964865077381),(1469,923346238124040346),(1471,64079746868077093224218708),(1472,1139540462862303411),(1473,65894058146376852752597022),(1474,77075699505508196780597405),(1475,16644735060),(1476,138555109081173),(1477,544758000001881679439592751252),(1478,123155906691168),(1479,968373436358566035),(1481,127558852305022),(1482,16643981397),(1483,2031828),(1484,959382182773956756),(1485,990909030104211613),(1486,1139527817807437981),(1487,13208337187766832390185),(1488,1697914241036107814),(1489,14362288214),(1491,1148536116574019785),(1492,1139527817807634633),(1493,990909030104211589),(1494,9150589481488032718968),(1495,626470506219336877185846263984),(1496,55315034761450421757214855),(1497,8228216240753963761694),(1498,1153060607123431581),(1499,9408852910117267636248),(1500,6383334645262242160775),(1501,136905372795105),(1502,16913170516),(1503,66498779337645890406359197),(1504,968387732626989206),(1505,16644022392),(1506,74960337607122626161082516),(1507,1040453574143418569),(1508,138552827101237),(1509,9408924968811890991249),(1510,122060489285767),(1511,1148557009375445182),(1512,349852481234505183871241725886571300176040),(1513,138548666638360),(1514,990910129817165981),(1515,108312969494662),(1516,131955623329845),(1517,8523251546600273993878),(1518,7896021699202881994838),(1519,119860593524836),(1520,631425591586668718407550746814),(1521,631422264494694302494345109649),(1522,9408924972108949561510),(1523,10201366625),(1524,1396146123605008409),(1525,76170591758968490734878868),(1526,824258248953766023),(1527,8560329696078257004680),(1528,8892262985418564313228),(1530,631425893485965129097560735903),(1531,8043748802220925706402),(1533,1148557009375109293),(1534,1148548762098712766),(1535,968389382095954055),(1536,136353669906533),(1538,69521425950599287018160262),(1539,8855419053362740609158),(1541,69520245219352135872135336),(1542,14228717640),(1544,959382182773817476),(1545,8855450585157538005193),(1546,8892262976071775912072),(1547,138552693006420),(1548,140754199961781),(1549,9187325326054764413096),(1551,67103316034419602213765266),(1554,8043739798320541401236),(1555,1396185709312139289),(1556,77380661366798129219485894),(1557,2941239),(1558,1139547059529613432),(1559,77380661380303426583543967),(1560,140754200436967),(1562,140204444623080),(1564,1148557009912316094),(1565,131955623329893),(1566,62871189992352237745176712),(1567,1148554809278128309),(1568,1130504673687797908),(1569,14462706768234515324934),(1570,1040449725516660871),(1571,8855504629451168391316),(1572,56826192044975357254910100),(1573,8892344049661161619596),(1574,17046683773),(1575,1157564758922084464),(1578,7859137233648753041561),(1579,571990141716267030),(1580,237503035195447),(1581,15436062822),(1582,7859209291242790887558),(1583,138552693194853),(1584,968391031363379333),(1585,80273342496893),(1586,16107864176),(1587,968389382498754719),(1588,7933059328928803708956),(1590,8560244123836441755780),(1591,1134987379439861861),(1592,626461136084909589234153734276),(1593,70126220951332925597876358),(1594,440756830163169145189180882972),(1595,8892375589155761168519),(1597,1044949476249747589),(1598,8560244127685135638726),(1599,123709756727446),(1600,116558836768798),(1601,138552693473310),(1602,16643981365),(1603,4685981958661636284457),(1604,77380661420845722727334094),(1605,9187518996783472173257),(1606,1148557009174143198),(1607,14228103268),(1608,9408979012007419895970),(1609,64383048427813253481406612),(1610,8523395679379461947524),(1611,8301958157414907936913),(1612,8117490733720443977873),(1613,9150598491986426708088),(1614,7674638264415529607308),(1615,8892267488468435869836),(1616,8523301086745326813319),(1617,9371927889075674161278),(1618,8523224525002509770911),(1619,64382089111547529435299997),(1620,14362320982),(1621,139104932995256),(1623,117661972078678),(1624,116561655341128),(1625,170427993546777),(1626,130305551278212),(1627,7859141737249454194841),(1628,936845489248256133),(1629,140202431144134),(1630,1076486768202145926),(1631,981886983952621719),(1632,1144052860663316671),(1633,9408979025202364457129),(1634,9371959419221404950654),(1635,8191210155471250104462),(1636,139104932864184),(1637,140204444491960),(1638,905324692319182981),(1639,139653010145309),(1640,1139534415078654100),(1641,1013428127752511641),(1642,6789226075723727536263),(1643,999917328870596761),(1644,9371905340287721914396),(1646,986405430476644500),(1647,7932928714642126086279),(1648,66498779297092601092710548),(1649,1013427027301343385),(1650,69521167673658758919274630),(1651,9408924968812025708689),(1653,828749752879423623),(1654,14093884491596093440062),(1655,1153058409979240617),(1656,1013431976244936861),(1657,101165338624135),(1658,1139532216055480416),(1659,120960574726291),(1660,6789217068525479428228),(1661,7674638263315883761800),(1662,990912328840544404),(1663,557138005042184789482498416793),(1664,1153060606586691772),(1665,6789108968389319204997),(1666,6457112614357020278920),(1667,9335137992517186986129),(1668,118211795796118),(1669,7859128219301800099880),(1670,13208440776058034905161),(1671,1148554806526181472),(1673,120960709206212),(1674,633902377326298265033976938658),(1675,227054990180374),(1676,1035925232349929606),(1677,9445872506202488479932),(1680,968391031162069127),(1682,84628017435285879810891796),(1683,67405731727066671241920652),(1684,1153054010859307209),(1685,1135030266232430748),(1686,1540278906014588953),(1687,990910129817165977),(1688,1148550411634614491),(1689,136904701313193),(1690,75264155684704446714396840),(1691,122060489285782),(1692,828762947891413139),(1693,120960574963845),(1695,1144046262788145329),(1696,4685936913317500477462),(1697,77380661380295180246335647),(1698,9445818456959444811977),(1699,990909029500035205),(1700,9371914347487110922366),(1701,1144031963700273247),(1702,9445746396065931976861),(1703,1148522920622260345),(1704,72543150154257864512987270),(1705,9445881521099398504670),(1706,1148536116774953113),(1707,689133216293068933),(1708,707149264204210309),(1709,8486457129394494054484),(1711,9445881516150522241214),(1713,10604380257),(1714,9445881514501254660255),(1716,13577312605488242302993),(1717,9445881516149314142367),(1718,9335178530960543547549),(1720,45943830283361617287807000),(1722,905324692453400711),(1723,10604445793),(1724,1085491219885858916),(1725,206716307120201),(1726,139102583947364),(1727,118211594543254),(1728,9187325324955051303060),(1729,140204444623049),(1730,1153045213557809297),(1731,981897982155882520),(1732,1139528917520588948),(1733,140754200355017),(1734,1013429776953188487),(1735,117112082899092),(1736,1139547611097530552),(1737,1148544913002610895),(1738,131954818097257),(1739,140204713124024),(1740,887310291930628229),(1741,9187518998432538239112),(1742,1612420065218322502),(1743,1121528813467697297),(1744,140204444549345),(1745,423386198426705951),(1746,68010121088617062100770900),(1747,210015244632119),(1748,1720444884228038711),(1749,9187491975733852708965),(1751,122060220809351),(1752,131957301747884),(1753,999917328669073543),(1754,122060220833927),(1756,9408965504507206557855),(1758,8523395679382683246727),(1759,118211594215559),(1760,77077839584536372819968158),(1761,17047126142),(1762,257517825001475639486164705288),(1763,1040455223679312073),(1764,1148541614467727495),(1765,120960574529683),(1766,12214837302),(1767,9445818463557252817116),(1769,572013783833567273),(1770,3800421132487614603286),(1771,16913170556),(1772,716156463324659847),(1773,5132043908952739868304146605154438),(1774,1153058404073177140),(1775,1139528917520589001),(1776,8191322758109539254407),(1777,1139527817807241369),(1778,1139528917520195737),(1779,1153060607593439420),(1780,8264857501485405077600),(1781,9445881516150320914622),(1782,138003609215111),(1783,1013428127148531847),(1786,968373436022988947),(1788,77380144857966262831538351),(1790,9408852908469007302810),(1791,1153061706366836926),(1792,140754199945369),(1793,1013431975909367965),(1794,1013427028241260745),(1795,131957436235919),(1797,7010555477762455486575),(1799,140752589668557),(1800,1400689310684733502),(1802,1148557009912447198),(1803,9335178530961348853917),(1804,9445818456959444689053),(1805,70124486754712069675851909),(1806,11437553330685045162015),(1807,1013429776952729733),(1808,8892344050210917433480),(1809,7859159753297432559769),(1810,1022438075987951764),(1811,950360688592978068),(1812,64381498707634834069553192),(1813,170437120548886),(1814,9335065929424987136153),(1815,9482747966750479745108),(1816,1139547611097129129),(1818,9371954918371362455710),(1820,136905372737737),(1821,2576145827361938038853907807453232),(1822,111225344864159682557190192),(1823,14093884489946423287870),(1824,1008926177124515936),(1825,9335047910074916995096),(1826,138548935098393),(1827,8154384229017440518280),(1828,7859258844035449143429),(1829,1153060608667254963),(1830,824258249356419222),(1832,103915929854108),(1833,846777347407683748),(1834,990909029500002437),(1835,959367338091946117),(1836,8117526774614708363397),(1837,6235508460302409310281),(1839,101165338615944),(1841,4685981958111478079561),(1842,8486502191235465855176),(1843,1139534415213011140),(1844,76774980796214072717860999),(1847,9445746397715535364253),(1848,120960709206149),(1849,1139534415213011077),(1851,8560226109437932413073),(1854,140754199961753),(1855,13577312604388730732561),(1856,1860056472676524094),(1859,1035941177416278183),(1861,67704494910301063121977368),(1862,1139511323186667673),(1864,59847953106111429574983815),(1866,1139532208471277596),(1867,1153058409375244441),(1868,8302030215556687446044),(1869,1035923583082487951),(1871,104465954168995),(1876,54709649410832983379918876),(1877,981897982156128310),(1878,111225861386504545709457449),(1879,1135026966690889852),(1881,9371959419221405409406),(1882,1035947774888738918),(1883,9408979009256023105689),(1885,101165338624023),(1886,981897982156013608),(1887,83572547641368),(1888,1148522919883980959),(1889,77380661434346622716108958),(1891,10469802081),(1892,15033172021),(1893,9445881505703953555615),(1894,6457121613859492298888),(1895,5131994374424140835062396730089526),(1897,626464157218677831915835392145),(1898,860288145685758111),(1900,6678405983748827086872),(1902,9371774752393350267028),(1903,8264965591174996852832),(1906,139100301754455),(1907,9335137992517187502287),(1908,11474370266437979136041),(1909,824248351939559476),(1910,9150409306713055330424),(1911,76775645027646455489609894),(1912,42372976196676532995588376372647837832),(1914,1121528813467394217),(1915,75566202455965444049256580),(1918,9150598491985956544632),(1919,9150598490336890331256),(1921,9150598493085333971064),(1922,9335137992517053178015),(1924,11274723368),(1925,16107044917),(1927,828755250840281223),(1928,15033172053),(1930,55617266207344130883035289),(1931,2064469),(1932,1013431426018943123),(1933,1013431976714690705),(1936,83021651435551),(1938,631424986754742959875395149974),(1939,74959267587872811111186552),(1943,6752310067929776644246),(1944,1153054010859290829),(1945,1121528813467279513),(1946,68010231796101449700802584),(1951,9335169517714511872120),(1953,77380587633854580723564701),(1956,1153061709319626942),(1957,1085494517682479270),(1959,8560244123832280973383),(1960,9335047913926496157736),(1961,8892407130847169839230),(1964,1085495618804056136),(1965,9445872497405590012092),(1966,1139527816062607517),(1967,123155772080153),(1968,1139540462795194525),(1969,38387195238940657974698025),(1971,9445854493995417649176),(1974,9445746396615621025951),(1975,72543223797123918272233608),(1976,1121496923200757896),(1977,1121496923200757908),(1978,11474446833129337110590),(1980,17046683701),(1981,860291444757594268),(1982,8523220018653901873302),(1986,136902688022697),(1987,139102516387987),(1988,1139547610426384585),(1989,1121523314298626201),(1991,15033630805),(1992,123155503644701),(1993,123155772538976),(1995,1148554809278111897),(1999,1121523862711476248),(2000,80273342496821),(2001,101167352012950),(2002,1130507972356915350),(2003,8560226109437932413063),(2004,1013429776953188485),(2005,3837386676580274069545),(2006,6641530511650326749316),(2009,1153061707440578761),(2010,10470228065),(2014,557121078272726585324201902213),(2016,8191286718314182787217),(2017,8301967182756440096913),(2019,9335169515514951745656),(2021,114912388489348),(2022,1139534415614607388),(2024,136354475212825),(2028,75264229494182245739954328),(2031,9335052420825128099997),(2032,116557896908825),(2036,9408979020254092632212),(2037,1144001175227211801),(2038,136350046027801),(2039,139653010145305),(2041,9335183028512857096392),(2042,1008928926440464542),(2043,116558836432921),(2046,936857034120347781),(2050,7674561686727914750087),(2051,1076480171736342663),(2052,77380587593328784234422472),(2053,139104395993301),(2056,15033860192),(2057,120960977641668),(2058,139102919499972),(2059,8855396506223854534768),(2060,108202661339699891323461673),(2061,15033376864),(2062,16644833376),(2063,17046683769),(2070,77380587593326032837787810),(2071,5192923324204900911041602775326869),(2074,65894242622850078675615876),(2075,1080990367829262441),(2076,3800421132487614603289),(2078,76472417308913291784069273),(2079,42207877481547381159018756632776679560),(2081,11275280424),(2082,1080967826297438376),(2087,139648446742625),(2090,10201538584),(2093,15436030054),(2094,65894242622850079749456006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6431385f10145 0x1a6645a82330ec2 0x22a2555c33b15c9 0x6c234cc699038e) (w 0x4ac2014adf9592 0x24c2201c17b0466 0x5ec50588b50d32 0xb7c49846998292)) (q (w 0x2c16253897495cb 0x5ec17282df13c1 0x1fe62fb87f893c3 0x17e40b24b0f8ffe) (w 0x2c5e2fc877e82cb 0x20224f0c1c713c1 0x1e42404c7ff0be2 0x17dc40b4b198376))) (q (q (w 0x4dc5a18b03079e 0xf3e14a87590e82 0xf3c0958a911685 0x17ec40b43cf88be) (w 0x6ec1e782a10806 0x100e0bd869913c2 0x27843ac83cf1261 0x6ec201817b0d32)) (q (w 0x6c440b43cf838e 0x1b447a4403802e 0x27740ad8cf3023a 0x72439849dd81e2) (w 0x1d640e1877f13ba 0x27840e388170bf2 0x5e240bc69902f6 0x5e61e788170bf2)))) (q (q (q (w 0x1a8a3d8cac90f61 0x388c73e880d0c42 0x1d545488b2d033e 0x8cc3d88295038e) (w 0x1ec60dd879e8d47 0x1d545488b430246 0x100c78b480d838e 0x20340a38ac91376)) (q (w 0x71c3db44038d46 0x100e15086a30806 0x329c351c5f11d8d 0x3c5c14a8aab14d2) (w 0x1ada406c2330c4e 0x8cc313880d038e 0xf3c0bc82a10806 0x5240bd8a0b13c2))) (q (q (w 0x17c445141798d32 0xa54596829e879f 0x5c56f8880853f 0x100e44883cf115a) (w 0x1df4589812b1f21 0x8cc37b89fd0d3a 0x1d5c5a88f5e8c4f 0x121c67c829f1606)) (q (w 0xa7e20182950c4e 0xa7c201c5f112c5 0x282c0bd90111146 0x61a14fc1790292) (w 0x17844a1462793ca 0x228c572829e8d33 0x5260bd814902f2 0x1b9c3fa836513ed))))) (q (q (q (q (w 0x1dcc2f8859e82f3 0x3b2415082df139a 0x154c2db88331146 0x26cc43f417b8292) (w 0x127c2478008853f 0x1dce2f98a688b3f 0x5242a98bbb02f5 0x160479a850082f7)) (q (w 0x2036512818e8b03 0x5246e6822f1079 0x12542548886902f 0x12a62fd886c892b) (w 0x2a624a1c6df1a75 0x71c0bd49b38aa6 0x1d642a2860882f7 0x26cc0a4855302f6))) (q (q (w 0x2dfa0a4c8170292 0x1eb20bdc77901f2 0x128428045458bea 0x26ce4f888ba902f) (w 0xbba4eec7d911bd 0xaec67b845701ca 0x18244d981f5088a 0x22ec6c581490ab2)) (q (w 0xada0faca31111e 0x370c4f0c29901d6 0x28c4447803303ea 0x1c4032877483eb) (w 0x27c60e381f280cb 0x199424884570bf2 0x328c2188443115e 0x362c1c186e718ee)))) (q (q (q (w 0x28c444788bb0ab2 0x10c480a866493ef 0xd941da84331946 0x15643f689f70762) (w 0x7d4518888f1b16 0x117407f82ee8763 0x333c31543b59caa 0x13d4332841911a6)) (q (w 0x1cf40e488ae8c57 0x17c400043b18762 0x22ec0a483b11f12 0x3aca000ca31111e) (w 0xd521d8c4f52026 0x11541da85e115e2 0x156430481490576 0xec010877493ef))) (q (q (w 0xfd42f0852508b2 0x18ac533843b0296 0xec445789f707a6 0x362c3f683a50752) (w 0x194518888f0ab2 0x52e4d981f50002 0x1d41d2c1c50ecd 0x15641d683830eea)) (q (w 0x7d400080650e7a 0x1a41d2414b8296 0x1cf40a583650eea 0x223c0fa800100ca) (w 0xa8c4f840019462 0x1966e188af1462 0xd541018af1044d 0x19942e28f5306ce)))))) (q (q (q (q (q (w 0x11142218ee514a6 0x115c59b86030bc2 0x25d445080330fda 0x156c4c3876700ca) (w 0x202c0a48a31111e 0x356403083548297 0x6c44ee41f582a6 0x223c03289751142)) (q (w 0x52c10980011462 0xbac71384568297 0x1940a583950407 0x28c4019888f115e) (w 0x14045e884f880cb 0x7141b7873d198a 0x389c3b3805f1b8a 0x80c45085e10886))) (q (q (w 0x52415d897508ae 0x443e854f0066 0x25e446c8b371016 0x7ca0a5ca31111e) (w 0xa8c0a580fd0a72 0x28c4447806506b2 0x17d40a788de8297 0xa8403289790002)) (q (w 0x196518888f0296 0x52e10981b11409 0x22ba101c1b11505 0x237c00c84a7209e) (w 0x19422988bb0be2 0x30c2032ca31111e 0x19603285b7189e 0x22ec101c2130405)))) (q (q (q (w 0x22ec101888e844f 0x264c7728a828407 0x80c405855b130e 0x80e51888bb0002) (w 0x22bc3ba84970181 0xbbc0e38ab701fe 0x228422082bb028e 0x35246228774872b)) (q (w 0x1d9c1d2c0e501ea 0x181c689855b072a 0x22842208a8f0c06 0x19444781490406) (w 0x11041d242039462 0x110453b8fea872b 0x80c68984f1115e 0x19454783950ece))) (q (q (w 0x2812101ca31111e 0xa846bf88d30946 0x80c3ba843f018a 0x43f687f308ee) (w 0x1945478d130882 0x370a101ca31111e 0x194547820301fe 0x202a032ca31111e)) (q (w 0x28c444789b3044e 0x600080651142 0x1c3a032c9431821 0x552101c0090dbe) (w 0x8bc496422784b2 0x23d212cc2130fc2 0x3ed45828f8701f6 0x11040dd874114ee))))) (q (q (q (q (w 0x1d4c77283958eaa 0xe942fa892c874b 0xa8417682590ec2 0x267a12cc21305d2) (w 0x9643ab86030cba 0x156c17682e90542 0x156c7cf42599a66 0x96612c8a4104b2)) (q (w 0x22021d2c1290f79 0x40bc17743a9933a 0x3e2424c80191992 0x25e40a482bb0cba) (w 0x27ac12c89cb075b 0x17c43d143b18eae 0x6c400b88808877 0x11de1e7896288a7))) (q (q (w 0xbac80845399b2e 0x156e4d689308a9f 0x110407b86211925 0x171670082eb1a5e) (w 0x1714315c5f71101 0xa847c584531122 0xf3c4b188a30bf2 0xd222e2c3b104b2)) (q (w 0xd340b2427d84fa 0x19746ee822f1f12 0x25f442843498c36 0x1264004800f0026) (w 0xd244cf470f893a 0x32523f6c3b10b8a 0x33c3b943a5874a 0x1fb415082eb135a)))) (q (q (q (w 0xec42e2834912c6 0x6141a840cf863e 0x25d46898d3b01ca 0xffc15043498882) (w 0xe9408f8c948763 0x17840a68470874b 0xaec69a837f1b36 0xec42c43ff8292)) (q (w 0x1fb60928bc08b8b 0x1ef41c585c51889 0x117c4d8868502b2 0x21662fb879c8fe7) (w 0x18ca469c44319b9 0xbac12c80f70a0e 0x220c4d585f50542 0x2bc458a45078be6))) (q (q (w 0x250e6c082a08c67 0x89a283c5f10a0d 0x25f2113cceb0cd6 0x1a14077866b19e6) (w 0x3554421497d85d6 0xaec34c8d349087 0x2f3435d46998292 0x220a4c3ccbb09aa)) (q (w 0x23ea4c9c0170362 0x264c44983850fda 0x33c28382591172 0x25f4520499d8eb2) (w 0x70c0e4877f0e62 0x22d412c89931126 0x141c45c8759045e 0x128c1a4497d819e))))))) (q (q (q (q (q (q (w 0x264c449897d1106 0xc7c12c88b917be 0x25f64ce87590a0e 0x220c3d1903d1d8d) (w 0xc7c00b899d8376 0x1d6428388b9019e 0x35423649b392fa 0xffc28585e11cee)) (q (w 0x26cc4498d3506fe 0x156445c822f1592 0x9640a482bb12fa 0x1d6428380cf09da) (w 0x33c28a88fa81ab 0x264a06ac75901aa 0x3544498017133a 0x141c12c831f1172))) (q (q (w 0x24c206ac759019e 0x141c06a83ff8146 0x23ee17581548a17 0x33a104c2091569) (w 0xfe44d7497d8376 0x142c17588fb15c6 0xfe606a897d1262 0x35247dc64f103d)) (q (w 0x17e406a497d8bee 0x17dc0e18778933b 0xfe61fc80d5019e 0x1da24d9c1c30eed) (w 0x1fb44eec1bb0386 0x378c2488aaf070a 0x110454783491b12 0x142c18f80cf07f2)))) (q (q (q (w 0x11040c290168693 0x142c11780d51876 0x19ac3f943f98692 0x16542fc82a105d6) (w 0x6ec19b87771c76 0x35451180cf0386 0xfe413c850b045e 0x24c21fcc1490656)) (q (w 0xfe425883a501e6 0x8bc06a8349063e 0x3bc49843f98a16 0x3541a483f90fe7) (w 0x4327839c87f3 0x142c06a850707f2 0xfe606a82590ff2 0x3d407281850f79))) (q (q (w 0x8bc1a483f90882 0x3dc49841858a16 0xfe60e180ce8693 0xd241fc87f315cd) (w 0xd2628580d5030a 0x5540ad80231235 0x267415089cf15c6 0x5c0dd83f915ce)) (q (w 0x142c0c28349019e 0x7644e284888fe7 0x33c15082eb15c6 0x17e4117889b04f2) (w 0x21fc1fc835b15ce 0x2dcc51187f310de 0x142c11780d504b2 0xe721adc349030a))))) (q (q (q (q (w 0x388a1cec0d50a0e 0xc1c1758c930bca 0x17e401a86810542 0xe7432780010656) (w 0x226c511840d04f2 0xd6c0d887fb10de 0x142c11781850692 0x52412c80cf09da)) (q (w 0x25f43a9403581aa 0x17dc3a94185806a 0x1d841ca80ce8693 0x9640c281b1045e) (w 0xd601a85070eca 0x33c15d850505dd 0x1564304814904b2 0x15642ad803514ce))) (q (q (w 0x1d920c2c0d5006a 0x354283818507fe 0x3542838c5e830b 0x2d440c540d5830a) (w 0x319c4c481951c86 0x11b47da8d770632 0x34d41bf86990bc2 0x26741508f8b16c2)) (q (w 0xd40c280d5045e 0x52415d8259019e 0x6545a88c48806b 0x71c0da87a11312) (w 0x8bc6c5865d006a 0x178423686990bc6 0x2cdc0a482bb1a6a 0x3d7a067c31906fe)))) (q (q (q (w 0xd406780d5838e 0xea2067cd8b0cba 0xd432e80cf038e 0xcfc0d440cf9b16) (w 0x289457f4185813a 0x39c0ae8185170a 0x61c0468b84832b 0x71c01a4259830a)) (q (w 0xd6e067897a85df 0xe562cf8f1906a5 0xeea1cec1b51901 0x35440ae84230e4a) (w 0x63c0c58591073a 0x36c3d38307072a 0x8cc1bd838316a2 0x3ea463d40db8656))) (q (q (w 0x31f42bc8b068707 0x5841c188f51b1a 0x5740a48559006a 0x68c413852487f3) (w 0xe401b803b1916 0x15641c18c6d1b1a 0x1fc2f880b087ff 0xe0c63683ff06ae)) (q (w 0x17841ce83f905f2 0x52406d85710bb6 0x375c59b8035028e 0x1564332800106b6) (w 0x2c615080cf1b16 0x2c462b85f312cd 0x4440678dd704f2 0x52401a82a106b6)))))) (q (q (q (q (q (w 0x156412140b18002 0x36c1ca857281b7 0x10c437384f91916 0x247c0e284b10e6e) (w 0xd6c088832b0162 0x8cc0008149006a 0x33c6c585590cca 0x375c59b8aad0542)) (q (w 0x31f2058c2a1019e 0x198454640db8ab2 0x33c6eb8d8b0162 0x2a32058c2a105de) (w 0x375c17780b10cae 0x2c615080cf1b16 0x19943fa841509d5 0x137c09a812f09ae))) (q (q (w 0xbe40da87a085f3 0x17842368699006a 0xdfc0a482bb1a6a 0x16cc13780ba85f3) (w 0x99c05d426f9a7e 0x9bc29283c9043a 0x36c1ee803900fe 0x13cc1c183ef0766)) (q (w 0x25e46d08dc70dba 0x178423682ef05f2 0x2c469a837f0d32 0x51c0a482bb019e) (w 0x18246c58b37006a 0x1b82058c2a10ab2 0x1ef4373800f0b8e 0x381427884f319ee)))) (q (q (q (w 0x6f438b40cf924a 0x13e421880db838a 0x3c245845701fa 0x2c44bc80cf1c0a) (w 0xd415085591b16 0x33dc2458012819f 0x38144bc80cf0f7a 0x33e15080b1124a)) (q (w 0x1ffc3bf830d0f4d 0x87638986b30be2 0x149420280a10419 0x369c10e857284df) (w 0x9bc2ca821d8656 0x1fc67b84f10936 0x51c0a482bb0f7a 0x1546c58b37006a))) (q (q (w 0x368400089791f12 0xdec2ac84170766 0x165424d821c80ff 0x115c07e821c84df) (w 0xec292859504de 0x105c1bd83b300fe 0x15401a8925019e 0x368400089791f12)) (q (w 0x2cdc05881490ab2 0x3fc1aa407f8542 0x17842ac86330746 0x363482e40cf888a) (w 0x2210ec423082e 0xd54562849706f6 0x111410e8633019e 0x8cc03f85e10886))))) (q (q (q (q (w 0x2cdc0a482bb12f2 0x1fe05885590542 0x3d7a067c0092069 0xbbc23b421d85de) (w 0xbe67af803484df 0xbe617c84a708ed 0xbe21adc5f11169 0xbe603f80b105de)) (q (w 0x3a1c1c3650769 0x5e420d839591a6 0x1df439780fd137e 0xd43fa81bd038a) (w 0x1564304838319ee 0x5e60a482bb166e 0x178422190070a3d 0x5e21c1c45708ba))) (q (q (w 0x2c403f82f905de 0x71c3fa407f8542 0x37120bcc0350163 0x2244451805f0a92) (w 0xd640e387fd10e2 0x3fc220845d05f3 0x5241b781791756 0x5e667b8b37006a)) (q (w 0x180456681c708ed 0x17847138c730aa6 0xaec5d580ff049e 0x5e459b80350292) (w 0x1ef42a98c72873b 0xaec0bc839d06ae 0x5e667b8b370292 0x224445184530805)))) (q (q (q (w 0xd4220839d838e 0x36fc1ce43a3966e 0x186411d85b30a4e 0x179c1dc83bd1a02) (w 0x115415382ab06d2 0x2cdc01a83a31822 0x181c2a981790006 0x304407e80d4873b)) (q (w 0x5e400180d5806a 0x57c1248ab48747 0x62405d86fd0076 0x1ad43978099200a) (w 0xd641b483d107ba 0x1df43d080fd08ba 0x114c4b181bd036a 0x224445188a900be))) (q (q (w 0x2cdc01a87fd10e2 0x154c0bc8003001a 0xe761d18441073a 0x289418a830f0411) (w 0xf740c78209801a 0x71c1ce430f86d2 0x18f4390439d806a 0x179467c43a386d2)) (q (w 0x87401a43b59822 0x18041da80fd043b 0x5e40018b37073a 0xe742f080d4873b) (w 0xc3a06ac1790006 0x3f4608845d0bc2 0xc33281bd0efa 0xf745789004861f)))))))) (q (q (q (q (q (q (q (w 0x11741c185e106d2 0x3d7c00180fd1822 0x24743d081c50e5e 0x114c18786550002) (w 0x2cdc01a81491122 0x71c06a860302f2 0xe8c292430f806a 0x14746df8a771a26)) (q (w 0x5e4001830f0882 0xbe206ac0d50c06 0x3541b781790716 0xbe601a8149166e) (w 0x21c444889071a49 0x117406b82ef0ffa 0x2cdc01a814905f2 0x5e406a838b06de))) (q (q (w 0x1acc13e8a8a81ab 0xc1c6d3832b0e26 0x8c405c81e7056e 0x148477785951a7e) (w 0x2bc429180430092 0x401a81490c02 0xf441ee8adb0006 0x17942f083690772)) (q (w 0x25e407e8c1108ba 0x12600180d5166e 0x51c1d68a0912c5 0x35459b84ed006a) (w 0x126150807f0092 0xfd428f860109f5 0x13e20bcc3f107e6 0x32a401a81490af2)))) (q (q (q (w 0x5e400084ed12c6 0x110c2208183019e 0x1ef45d580ff0bc2 0xeb44bc8cf70092) (w 0x35459b8035028e 0x1e7a024c2a100fe 0x2af20bcc4d3036a 0x13ea0c1c4d30be2)) (q (w 0x1e4213ec0d50cae 0x60c4b142f9836a 0x9f406a803509da 0x2cdc01a8147075a) (w 0xa8403f804901aa 0x3fc1278e268093 0x3f450441839756 0x33242768963076a))) (q (q (w 0x1240c18035166e 0x12603f82a101aa 0x13b44b18a090069 0x25a06ac4990936) (w 0x25e05e80b70496 0x2242125c00f180d 0x35410e424f838e 0x354137421d8092)) (q (w 0x126024821d094e 0x18aa06acf111101 0xd44248049038e 0x5c2f88a26843b) (w 0x6f43698ae684df 0x35e22f80d704fb 0xc841958c390001 0x44423184b1057e))))) (q (q (q (q (w 0x23e447980350292 0x258c06b8d250d16 0x2cdc01a80490ee6 0x87427681490542) (w 0x35e024807f181a 0x195c4ad870f103d 0x127c51d430f8996 0x261a1c1c5f3110e)) (q (w 0x15427d838308f2 0x11ac6658035061e 0x92a187c4cb0cae 0xe0e24f8f19091e) (w 0xc3e119830f18c9 0x92a1ceccaf1125 0x32c257424b8026 0x107c27f84f90cba))) (q (q (w 0xf0c26481c50e62 0x13e21d1c0350772 0x35440c443ad8856 0x2bc00180f9076b) (w 0x32c26681cd157e 0x6f40da877f0f46 0xe8c0e287310466 0x2be01a839d0bee)) (q (w 0xc07c80870769 0xe0c26681cd075a 0x6f40da87790f3a 0x231a065c233006a) (w 0x16544b089630cba 0x4142a081eb10ba 0x32c1c284c908e6 0x52419584ed006a)))) (q (q (q (w 0x3f8444482791106 0xe741878001015e 0x35c2948035181a 0x874150804900fe) (w 0xa8459b8049161e 0x1fe0e388808003 0x35440c480870871 0x1dcc4b140af8006)) (q (w 0x12401a80cb838e 0x180c32e821c81af 0x32a000c00101ae 0x401a822f0092) (w 0x12600780ce8003 0x181a065c5f90001 0x52415d86031fb2 0x41518035028e))) (q (q (w 0x1244251824a806b 0xd432e88a2819f 0x201ac0cb05de 0x42fa803514f2) (w 0x195c4ed86068003 0xd66d0856510e6 0x32e26584e70b81 0x1f6206bc2e90541)) (q (w 0x52602a89b51f0a 0x309c3cd84cd10dd 0x18dc38986ab0d9a 0xbb441687510656) (w 0x21f42cb8cc905c6 0xd4000887510ee 0x309a01ac1490962 0xd210ec32b1eea)))))) (q (q (q (q (q (w 0x17240a4865d0662 0x8be6588054806b 0x204c174ccc91385 0x332411742ef85da) (w 0x1ca2117c86d1496 0x1a4427b85ab038a 0x1f844b1865d0932 0xd6117803509da)) (q (w 0x26da117c9b500a9 0xbbc3a84035806a 0x17cc4424035806a 0x15943dc814885df) (w 0x17c402a4035806a 0xc3e24d8dca8293 0xcc61258d8d0d4d 0x351a1d1c1f107cd))) (q (q (w 0xe0c0c743ad894e 0x2fc04e809f208a 0x21c01680251ffa 0x12440638456805b) (w 0x1f4c65c40c78c1e 0xf2626a8ebc876b 0x1b2217ec2fd0c31 0x174428e43e79a76)) (q (w 0x11043f143ef8002 0x4262851687e3 0xfe670082a087e7 0x1b621ffc4910d8d) (w 0x100e26d88f107f6 0x1fb220ac4e11f81 0x4bc239437986f2 0x2f465c80808847)))) (q (q (q (w 0x118e07d8e2888a7 0x1d24411881b0791 0x2aec36443c98f66 0x11ae2208d8f1c92) (w 0x11ac22a80391c8d 0x2e9c75e8d0906c2 0x1d1a235ccbb0882 0x3424095813705f2)) (q (w 0x1fc42058a6485f3 0x414235880b05f2 0x14744008d090962 0xdbc82188070002) (w 0x102e31c82a085f3 0x3cc223cc0fd0541 0x12265678ebd093a 0x191a247c4290971))) (q (q (w 0x30ba257c5a31bf2 0x3bc15044b989be 0x139e2af866481df 0xe5a275ca510541) (w 0x3af21cbc3c309aa 0xa6415044f189ba 0x13ce1728cd48533 0xa82282c6551ad5)) (q (w 0x3f440645078dee 0x142e70c888681fb 0x26140478c9f0625 0x197c7828d4d110e) (w 0x5cc7e687c9086a 0x148e2158da48627 0x148c40b865d170d 0x1e347b04541898e))))) (q (q (q (q (w 0xc4c1508319031a 0x3f3427c852302c2 0x222c2f7854102e6 0x3f342a084fb0cba) (w 0xc54150431382e6 0x7960f282a0862b 0xa820f0c1e10541 0xac415042eb85d6)) (q (w 0xad615a82a08563 0xa8223ec47d0541 0xacc150454191ca 0xb7e16f82a08567) (w 0xa8207bc0f70541 0xae415042b7856e 0x154e48c82a08573 0x4022acc8e70541))) (q (q (w 0x3e415041018546 0x39e07382a081f3 0xa82071c0e30541 0x3cc15040eb81d6) (w 0xaae15582a081e7 0xa8207fc0ff0541 0x78c15042e785ce 0xb6e16d82a083c7)) (q (w 0xa8216ec2dd0541 0xa9c1504295852a 0xa5e14b82a0854f 0xbd2188c3110541) (w 0xa8c17842f58546 0x7a615181e885e3 0xa82154c2a90541 0x24bc15043198632)))) (q (q (q (w 0x15ce50d82a08ae3 0xa822bcca4d0541 0x27f4150459193e6 0x16ae51282a08b47) (w 0xa822d9c6710541 0x273415045c7935a 0x174657482a08b93 0xa82300cb350541)) (q (w 0x2be4150461995e6 0x93612682a08c67 0xa8231bca3f0541 0x1a74150421f843e) (w 0x18f676e82a08c73 0xa82338cb110541 0x2c4c15046819636 0x1a4656982a08d17))) (q (q (w 0xa8234ccaf70541 0x2e3c150469d973a 0x1ace3ef82a08d4f 0xa8235ac8530541) (w 0x20a415046c797f6 0x1b665e282a08d9b 0xa8236ecc1b0541 0x10fc15046e7977e)) (q (w 0x1bde68582a0887f 0xa82387cca70541 0x1d3415046838d06 0xd161a282a08e43) (w 0xa82392cb710541 0x3334150474d9892 0x1f265ea82a08f1b 0xa823eccc690541))))))) (q (q (q (q (q (q (w 0x2e2c15047df969e 0x1fce6fa82a08fc3 0xa823fcce2d0541 0x386c15047db8fb6) (w 0x205e65b82a0901b 0xa82407c80f0541 0x318415046798cf2 0x20a669782a0904f)) (q (w 0xa82424cbe30541 0x19ac15046858d0a 0x214e5da82a08cd7 0xa8242ecc5d0541) (w 0x396415048879cae 0x239672982a0918f 0x3942473ce4d0541 0x229c15048f18546))) (q (q (w 0x23ce74682a0914f 0xa8247ac9a70541 0x3b0c150401b8036 0x24665fa82a0920f) (w 0xa8248dced90541 0x2e141504845908a 0x24964b682a0923f 0xa82497c9730541)) (q (w 0x3aa415049319d6e 0x259e78a82a092c3 0xa824b6cae30541 0x3d7415049739986) (w 0x1b4e36982a092f3 0xa821f4c3e90541 0x2104150497b9d2e 0x25f64c582a09083)))) (q (q (q (w 0xa824c2c2a31ef5 0x1a7c150437186e2 0x1bf637e82a08d3f 0xa8206fc0df0541) (w 0xc9c1504987a05a 0x12f625e82a0864f 0xa824c5cc190541 0x754150499b9336)) (q (w 0x26761518fac83ab 0xa82232c4650541 0xe9c15049a79c46 0x26b667b82a0874f) (w 0xa824dbcbed0541 0x2adc15049bf9762 0x273661f82a0938b 0xa824edcb430541))) (q (q (w 0x2d4415049f198aa 0x77615181dc93e7 0xa82151c66d0541 0x1844150458b8b16) (w 0x28e05182a08c23 0xa82336cc410541 0x376c15049f79c4e 0x118623082a093fb)) (q (w 0xa8234bc6970541 0x67c15045998b32 0x281652a82a0833f 0xa8235bc6b70541) (w 0x2f74150437586ea 0x15fe2bf82a09417 0xa824f0c9e10541 0x5ec150405180a2))))) (q (q (q (q (w 0xd0e1a182a082f7 0xa82113c2270541 0x9641504195832a 0x82610482a084b3) (w 0xa820c1c1830541 0x2e6c150427d84fa 0x288e7cb82a09437 0x221207ec0fd0541)) (q (w 0x282a150c88b0002 0x282e0aa815900d2 0x289624984a50495 0xb5456882210421) (w 0x245c14a3f82b2 0x5c3ce4a41801e 0x3ecc6c34a4b809e 0xd2432b83f3065a))) (q (q (w 0x1702526c7630eb2 0xb2c491484b9096 0x35f22e0c8e10b82 0x262c2e088e18bf2) (w 0x170666486570002 0x29463ce80170f3d 0x6401a8a2f04f9 0xa8400b889484fb)) (q (w 0x15413e8cc894a7 0x15400c85c11096 0x29341c980010cae 0x169c79f8c9084fb) (w 0x194c06545c19602 0x30b42e0884a8197 0x194c59e86530466 0x2f0c13ec27d11b6)))) (q (q (q (w 0xfcc7d9824a8b83 0x17062e0832d0cae 0x1dca20bc4171825 0x247a13ec27d0b82) (w 0xdc2425c5ab1566 0x11ec0b64a4d925e 0x105c6e3851682db 0x295626584ff1a52)) (q (w 0x1bfc0628daf12a5 0x2d7426584411ce6 0x9640c285aa92a7 0x9662208ba6830b) (w 0x11040088e050d11 0x251e22089468d13 0xd42532c4411c09 0x1c2c32f8e670796))) (q (q (w 0x39c436b87bd0be2 0x251c344844117fe 0x1a2682d88c08797 0x11c2433c8671b51) (w 0x30409d8c7f0d8a 0x2bf4007413b8fc6 0x4ea362c3811246 0x251e53283cb0882)) (q (w 0x3144918c7f0025 0x17c4028492394ca 0x29944138c710dae 0x147422087e31bde) (w 0x34ec0804051899a 0x1104491894700a2 0xd4409486c480a3 0x3954072831f08aa)))))) (q (q (q (q (q (w 0x1b165328441028e 0xefa491d0550ec5 0x30409d87bd085e 0x1b140288d4701d2) (w 0x115c53283cb0882 0x17c446d40518882 0x11043f1824a8183 0x3a602884970916)) (q (w 0xfc464d85e91d5d 0x122c24b80e91c72 0x2fda028c0510932 0x1ef2074c48d093a) (w 0x2a5c1fc413b82ba 0xae21e5c65f1116 0x142a1f8c0f305ce 0x125e32c8d4d09a6))) (q (q (w 0x142e30984d50c89 0x45608a84b71279 0xfe225bc017144d 0x185c3c346c58cc2) (w 0x189e313818e8fc7 0x54a229c43508a5 0xeea4a3c0690252 0x21fa513c0ed01c2)) (q (w 0xbac44986bd1b56 0x18f2532c89d137a 0x3d43e04a6981de 0x1e46758e5f02b6) (w 0x22440e4872d0f62 0x21fc44e82ed14ca 0x196c1fc46bd8d7a 0x196c4de83f88f63)))) (q (q (q (w 0x2a0e44d889f113a 0x2a0a545c65507f1 0x6ec4d84a839952 0xbac4378a0b0f1a) (w 0x2994448889d137a 0x282e0e1877a9363 0x26f4175856b0c11 0x26c41c98a830b6e)) (q (w 0x1af635e889d0002 0x12b24d8c29914fd 0x17a445644ad87a6 0x2a0e2f4873a94ff) (w 0x12622284430091 0x1c6a548c7cb14fd 0x263c323471b808e 0x18842e78638955b))) (q (q (w 0x12f616f84bc8b9f 0x2abe2d581e50db1 0x363c49f82f508f1 0x357a17ac5dd0bbe) (w 0x79415b4ab38cb2 0x2fc255bc315156b 0x13c255dc849010e 0x129464c44d789ae)) (q (w 0xf243a48f5089e3 0x92c063846c8793 0x2ea4633898909ae 0x201c22087b314ce) (w 0x3d441f34989a086 0x11c426e8135025e 0x2e21f3c4410a3a 0x35a471e871f04e6))))) (q (q (q (q (w 0x165c59589990dde 0x2e600088010a5e 0x32ac31685f90555 0x1ffc05c88050cb6) (w 0xf41ee83d107b6 0x3d441c88d8f08aa 0x137426b87fd1016 0x1fdc22084cd09be)) (q (w 0x41f383fd06de 0x2e64c49043100e 0x12642538fb50ff9 0x2e42378821024a) (w 0x2c6405cc4410f66 0x1b244ce8b4084e7 0x39cc23186f7168a 0x201c22080010dfe))) (q (q (w 0x15ac49d43e7a086 0x1ff21e4c80b0792 0x2fda139c3e704e6 0x1ecc235864f07fe) (w 0x410c4038ba914ce 0x24a43ff43e78882 0xf9c40584bb08c7 0x14440287fd05f2)) (q (w 0x4400827314ce 0x2e43c89043100e 0x202c17c846284e7 0x200453383e7100a) (w 0x12c405c87910002 0x410c40382731b5e 0x6ec3fe42f98882 0x1e44000856b0f72)))) (q (q (q (w 0xbe482188070172 0x4a40db874687cf 0x36bc27684e91afe 0x1e44317844104e6) (w 0x2e617c882b0172 0x20ac05c84890ff9 0x410c40383e70cb6 0x417c83c905f2)) (q (w 0x2e64049043100e 0x76c02a865d1329 0x1ff20dbd043100e 0x6c20edc1b70386) (w 0x40f43c8427394ce 0x202c73189110fee 0x1ecc0788acd0c9e 0x1fc425380011002))) (q (q (w 0x76c3b68273100a 0x1fec0db87fd1012 0xbe682188070172 0x1fc417c86cf0e8d) (w 0x2e43fd80011002 0x1db425388fb1016 0x6dc3fe880903b6 0xbe63d99043100e)) (q (w 0x201c17c8e7d02d5 0x5ae0db87fd2086 0x118217cc2731009 0x398c3fb87ff0bf2) (w 0x20040b5865b100a 0x202c05c87fb0002 0x76c3b684a711f6 0x1ecc0db87fd1012))))))))) (q (q (q (q (q (q (q (q (w 0x14020b5d043100e 0x12640dbc3ff082e 0x201c2db81db8cba 0x40f41a743c9a086) (w 0x18bc36782930e8e 0x1fec00088010f66 0x410c403816b0172 0x5ae1e487fd0fe2)) (q (w 0xfe4149c8531f69 0x202c32783c90ffa 0xf9e821880702d6 0x2a02231c4a7069d) (w 0x2b3407888f1130a 0x28bc231893311da 0x202c3278d9707ce 0x41e487fd02d6))) (q (q (w 0x5ae82188070b6e 0x3c2416f8979069d 0xd3e821880702d6 0x1ff41e4cae51991) (w 0x201c3ff816b069e 0x2e43fd81b12086 0x201c05c87fb05f2 0x63a05cc8092086)) (q (w 0xe420b5c08701f2 0x41e18ab9088e 0x197c18c862c85f3 0x2e605c8b0e869f) (w 0x21b2002c00511a1 0x475a4391a072 0x40e45b043c390ae 0x5c43682a10796)))) (q (q (q (w 0x111e06b8cc887cf 0x71439583131475 0x17ac6164463802e 0x1226223846b9afa) (w 0x15c43aa804f0ec5 0x122424c86290bba 0x13c18e4489888e 0x233c44944d790a6)) (q (w 0x122422384d70d93 0x11aa244c44708d6 0x15c2235c4890cba 0x135e17389a70bca) (w 0x13c3b184650639 0x11ac24c84d70d92 0xc76244865f0cba 0xb22235c4470f0d))) (q (q (w 0x118c7fb4489888e 0xc64361848889af 0x111c4674489863a 0x122624486c39126) (w 0x1eac4d68f0f06a9 0x126422385710306 0x3324616444785ce 0xc7c0d782e7088e)) (q (w 0x1f52223c489028e 0x111e22384898bd6 0x111c573804f08d5 0xc7618e83190d86) (w 0x309a223c39316dd 0x3212235c32b1c22 0x23ea223c31d088e 0x223c7e68da30962))))) (q (q (q (q (w 0x118c23581bd0f3a 0x1caa231c373002e 0x2ccc27f88cd0a46 0xfac52884b10dde) (w 0x223c48e8aef0af6 0x118c5b082ed1996 0x8cc65780171112 0x30b40008a530cba)) (q (w 0x271c00b84d687d7 0x30b41f58f3316c2 0x17bc18e84471afa 0x34047f9431d863a) (w 0xfae24c8f5b0c52 0x243a223c4c11251 0x28bc2b582ab1b9e 0x1974664860307d6))) (q (q (w 0x12640d8889d0002 0x481c8a5288c7 0x118c6168b61073a 0xc7405c83930576) (w 0xbac4c8888e873b 0x14242fc81450ad6 0x264c1508c2d1112 0x299400b81b107ce)) (q (w 0xc7405c8393073a 0x35021cec489063b 0x32144b243e78222 0xa5449782d088c7) (w 0x12262f6875288d7 0x117c5e9804f16c1 0x4e41028f2e89af 0x860108a8e8a47)))) (q (q (q (w 0x5e44780171141 0x444a83b71135 0x157c18e886e8ad7 0x224a314ca430bfa) (w 0x93c31488310792 0x93e2fe86bd0eaa 0x1d521e4c0c90171 0x17f435e8629838e)) (q (w 0x224432e898a8d87 0x23ea364c9bd0d86 0x1af43aa87cd02f2 0x93c2b588a10bfa) (w 0x5e636488310172 0x224a226c44d0bcd 0x191419085950186 0x127446488991e92))) (q (q (w 0x2284327860d02f2 0x93c00088950ad6 0x30e36488310172 0x30e06186c31121) (w 0x25e444881bf0ef5 0x17f435e87551992 0x224c65780c301ae 0x5e602081aa8187)) (q (w 0x39fa061c9bd0185 0x27476641bf8822 0x212c3348eca849f 0x8b405c44119576) (w 0x1b0e2f282b28ad7 0x1b2607182990569 0x2e7a37bcb6b0481 0x19ac39c46ff9856)))))) (q (q (q (q (q (w 0x1d1e09588e68e3f 0x1db608f812910c5 0x11c2182c2970609 0x4a40ab803d0d86) (w 0x55e2f980a28253 0x2a944248cfb123d 0x1e462ef82b28d87 0x33cc0ad80230f79)) (q (w 0x19e03380b88f67 0x2d0236dc1f10db5 0x2e208fc001023e 0x124400742298452) (w 0x78447247f18946 0x377c0638bf68fef 0x3c9a063c3810882 0xe060d581a70132))) (q (q (w 0x3a7c16881f90b55 0x2d23fdc2db052a 0x99c3cc808700da 0x2a6c1688127023a) (w 0x353c34087fd8ff6 0x180414a83150b56 0xb7414a82b305ba 0x1ffe07786010e32)) (q (w 0x276c2d5898f0ff9 0x1ffc3d589430c6e 0xb744b0871901de 0x18bc14a82bb0c02) (w 0x8c68247fd863e 0x18dc3a7891f010e 0xb4448d812d0b66 0xa5416f872109d6)))) (q (q (q (w 0x1ad405a47ff867a 0x2740fc825d1003 0x1d3c23e8087123e 0xb44099812d1236) (w 0x201619e8295127e 0x6ac11880990421 0x201e19e84df109e 0x2ec323842d0cd1)) (q (w 0x3f404e826904ba 0x13c17ac4a505ea 0x201c3aa85ed0ea6 0x251420a8d87011e) (w 0xcf418f829505b2 0x16b410148098ec6 0x349a405c1ed1596 0x2da36fc4e10dbe))) (q (q (w 0x5f46ff82b70046 0x80c55d84110cd2 0x7b436f81850326 0x17b40438753009e) (w 0x4b43aa891b0e9e 0xb6c40481370266 0xcf43ff8763100a 0x1ff46bb87151f6a)) (q (w 0x13b40e181bb0392 0x1d8a0c2c31f052a 0x1adc4e681938bd2 0x80e0c2875713b2) (w 0x64a208c42b10bd 0xb520c9c2bb13fe 0x17a4108876305be 0x64e14a81930676))))) (q (q (q (q (w 0x15e416f824716cd 0x17a418a808d0ec6 0x19323fec295131e 0x3c435818d090a) (w 0x107c21583830b62 0x23459480b70512 0x3a2d8c0410076 0x1ffe559843513de)) (q (w 0x2a1405e841f001d 0xc140b387ff051e 0x16ac2d88a110482 0xb6401d8041040a) (w 0xc7c14a81930ffa 0x107c1ca41678e7e 0x27ea0c9ca85017a 0x21ac1188263090a))) (q (q (w 0x10ac07e8189120a 0x11e424d800b0166 0x27ec309800e8167 0x339c1478263080a) (w 0x2dc046808f10d6 0x126c23c81930166 0x64e4e687628167 0xe405987530bda)) (q (w 0x1cfc18f803f008e 0x35c40dc871502ce 0x80c3a081af0c5e 0x189a102c1850eae) (w 0x8d418a808d12d2 0x184c26289fa872b 0x98c20f842b1b0e 0xa3a242c0b5016e)))) (q (q (q (w 0x2d405b8485086a 0xc3c3a9428f863e 0x1d3c4e687630bda 0x64a147c28f010e) (w 0x1d3c098830f0a36 0x16cc49141938eae 0x1d5c14781930046 0x2846c34193872a)) (q (w 0x27ec050c6131422 0xa3e5588b770996 0x325c0508bb713f5 0x2ac147874f019a) (w 0x81448d83950326 0x35c43ab831f02ce 0x6bc39f81850c5e 0x80c3a081b90e2a))) (q (q (w 0x1d3c06683048143 0xe542ac87910482 0x11ac2a087fb03f2 0xb6c39f891b125e) (w 0xa140f089be8157 0x7fc03182d1131e 0x1c5405082db0156 0x80c3a081af0372)) (q (w 0x562050c31f052a 0x43c3bd80ab8256 0x1e7a0b3c2dd0ef2 0x6bc3ce810f0156) (w 0x205c4b3852902ce 0x8c414281e1045a 0x2ae03c82dd052a 0x221c087c8590f45))))))) (q (q (q (q (q (q (w 0x4744db81af0f32 0xb7430080ab0d02 0x1f8a0b3c0a1063e 0x64e19381e30b66) (w 0xf041458a951c41 0x80e03c87bd0fea 0x80c07988870325 0x1a04168811d02ce)) (q (w 0xc7c14a80ab131e 0x26dc16e8601030a 0x1fec3f140ab8142 0x5442d98ef1059e) (w 0x78c443807307e2 0x59e16e829501e6 0x64e38e81b90f31 0x64c08e80e30afd))) (q (q (w 0x59e4db860102ce 0x59c0e081af0e31 0x284300831f0156 0x239c485801a8157) (w 0x1e620b3c2dd0037 0x59c093811d0cd6 0x18040e081af0e32 0x59e05580a105ba)) (q (w 0x1da4479843b0d6d 0x1c7c43141938c02 0x216c67189348407 0x81608e8127002a) (w 0x81433585990e55 0x17b416e895902b6 0x49c16e89cd0406 0x6e418f822d823a)))) (q (q (q (w 0xa3e05081670326 0x2a6c1688a131815 0x21c1ca806d131e 0x1df439787f501de) (w 0xa54093811d051e 0x6e416e8601063e 0x28405581670326 0xb74055801b030a)) (q (w 0x27474d401b8142 0x134c19e81ab114e 0xaec06d876918ea 0x6f40da862f052a) (w 0x323455440a18036 0x133c2088a408157 0x13ac3d580ab098a 0x346419d826704d2))) (q (q (w 0x2ae14a86350422 0x17b424f80fd0f39 0xcec26284cf1482 0x6d43c7898f011a) (w 0x339c4f941678dc2 0x17b43ce4185831e 0x59c0c2849b0327 0x263c3d58315011a)) (q (w 0x2ac16a82d905be 0x28431a878f0dc2 0x2ae00d81b5052a 0x265a0c2c49b021d) (w 0x5c467385170cae 0x3f40c6879d0902 0xcec18a808d030a 0x18d43c7898f066a))))) (q (q (q (q (w 0x64a07ec00b052a 0x1040b8c7ab0166 0xb64275871b0076 0x1b843c780ab01fa) (w 0x6c0da82950c6a 0x39c3cc40ab8142 0x1a0449781ff08fa 0x229c49f8fa305aa)) (q (w 0xa5405080ab05b6 0x2202050c01b036a 0x1f2c04785ed05ea 0x229c40388ab1c82) (w 0x21344a284eb082a 0x1f4439787a1067a 0x51c14a80a10efa 0x6f40da81c7038a))) (q (q (w 0x27440040a18036 0xa541668d190422 0x3b7c04380f90266 0x212413188b28157) (w 0xb4416f80f91016 0x2ad207ec33d052a 0x3f40c2c91f0b56 0x1f2c2f688810dbe)) (q (w 0x2ac16882df1156 0x3e419e87d1052a 0x2ae09b8edf010e 0x2ac16d87fb0ab1) (w 0x1cbc3d08edf067a 0x1fdc48f40ab8efa 0x1fec74f82d103f2 0x3f619e829505b6)))) (q (q (q (w 0x2042f682df1615 0x1b0c24b87431092 0x10d46b28a370936 0x1ef432c8ab31796) (w 0x3f419e82950e3a 0x38642c1800884c7 0x9a626986591566 0x612147ce0f0011)) (q (w 0x134c6b2828f0b5a 0x2120c2c0f9000e 0x1d3405382711f7a 0xadc0f28023123e) (w 0x175a147c0f9000e 0x9c4551808502fa 0x18ec14785ab014e 0x2abc48f4085800e))) (q (q (w 0x3e4003808509de 0x134c134843d030a 0x20c0184085828e 0x3e4701842b07a2) (w 0x17b439540838126 0xc403880a78e72 0x20c20b8cf106c6 0x167c049818f0552)) (q (w 0xb7c16680850012 0x10f407c80fd052a 0x4cc096826304d2 0x6f405080ab09a6) (w 0x51c0e281c7036a 0x29a038c33d0036 0x2f5c0be8fbd118e 0x19b43c881a90d6a)))))) (q (q (q (q (q (w 0x29ac13386570bba 0xb443a18c0b1aca 0x3f413180f900e2 0x134c19e8133025a) (w 0x6f405080ab052a 0x51c0e281c7036a 0x133c78d40718036 0x34464b8dfd1482)) (q (w 0x2ac43cc8a19019a 0xe439081708107 0xa54041871b007e 0x15e43d540858f1e) (w 0x1e7405a85ed1306 0xcd40598315011a 0xfc0238039131e 0x20e3c78083010a))) (q (q (w 0x21674c849b1901 0x11e438781f908d5 0x27343d585ed0f3a 0xa54042808305b6) (w 0x102c08740838f1e 0x2ac03886e10106 0x71c0da81bd0142 0x1c600d8147038a)) (q (w 0x1e244e685e90f0d 0x2ac038876913b2 0x71c0da81bd0142 0x1e2200dc01b038a) (w 0x27640de87870bd2 0x1ada038c01b0002 0x2163b180838bd2 0x6c00089d900e2)))) (q (q (q (w 0x24e6dc884a80e3 0x27640008b571785 0xb43e180928143 0x1cec24d81ed1c3e) (w 0x28411984d31bae 0xdc414a81f713e6 0x276426981df067a 0x1ef40388085038a)) (q (w 0x7dc4ec812d03be 0xa5409184d3067a 0x2d5a016c01b0002 0x6d43d5879f1496) (w 0x216016801b0002 0x24e3b185e91ae1 0x6c000862f010a 0x259a042c17309da))) (q (q (w 0xb740778aab0f66 0x6c14a8233010a 0x32fc11a8aac810b 0x16ac59c81870f22) (w 0x293c0778aab12ce 0xf92050c29505ba 0x2dec24f80950852 0x191418a8cbf10d6)) (q (w 0x2bd42ed898f066a 0x4f402280470a4e 0x34c432c80a11542 0xb400d80850b36) (w 0x2b0c40686b2810b 0x2d945f2855703ae 0x25610082db052a 0x190c31f838309f5))))) (q (q (q (q (w 0x328434c8b4d0712 0x3e44f981e11586 0x8cc497898f0b56 0xb6c1b88aab012a) (w 0x6c0008295010a 0x16ac47582b8810b 0x256165833b131e 0x16ac4b48b390571)) (q (w 0x31452682951556 0x2c1c00940a18022 0x148432c856f06f6 0x2ff432586131526) (w 0x2ae00880010c9a 0x325c3708ebf0e81 0x2ac26284cf0026 0x1d3418a85ab0b52))) (q (q (w 0x293404a80a1059a 0x44062811d019a 0xb400d8295010a 0x6f40d78740810b) (w 0x25456b873e812b 0x6bc0dc822c8143 0x2ae01680850142 0x1e640e0866b0e31)) (q (w 0x2aa059c0a112c2 0x2cb408e80b3149e 0xaec04280a105ba 0xb400d862f052a) (w 0x174427a8f6e810b 0x34542d586590e4a 0x21c52682951556 0x169c30a864c8157)))) (q (q (q (w 0x5ac0c3859f13ca 0xe1412540b3810e 0x192c3098a930cb2 0x2cc2d585a90c9a) (w 0x24a055c0ab059a 0x6c000862f036a 0x214095809509da 0x263c0554093805a)) (q (w 0x1b8407c8b77072a 0x24c3a0878f0f32 0x132c09881390142 0x6c01680850256) (w 0x2166bb835e805b 0x4072049c12b026e 0x6c0168001038e 0x25600d80011246))) (q (q (w 0x61c5f0833513c9 0x1c942558b390396 0x16ac38789670f22 0x23cc0778aab149a) (w 0x180416e8a4f023a 0x6c0008295012a 0x52049c02d0126 0x1df204ac7f50386)) (q (w 0x18044ee8e8b035e 0xb431782bb028e 0x3ed47c940ab8126 0xb404980ab0167) (w 0x24e2f58762805b 0x1c605080710165 0x27cc0ae8ab50f79 0x77c0d38a170b56)))))))) (q (q (q (q (q (q (w 0x3df442684d303a6 0x2ae14a833d03ee 0x1e62062c49b10b1 0x234120816b02c6) (w 0x16ac062818b031e 0x1e3c105820713e6 0x3140c740cd8f46 0x11e442c40c58f46)) (q (w 0x263c2d5808d018a 0xa5406682d90676 0x2ac3d1878f0dc2 0x31600d81b5005a) (w 0x1bf40b38bdb0b55 0x1e7424d894b1cde 0x31432c84350bda 0x6d4370878f0f56))) (q (q (w 0x2ac4228001052a 0x248a055c01b005a 0x1c400d80ab0002 0x154c55a874e8157) (w 0x246c0e48715011a 0x21448f81730eae 0x3e455a40c58b56 0x1cbc04685530fea)) (q (w 0x16ac06281c5038e 0x3df442681d3123e 0x2ac042833d03ee 0x6c016829500e2) (w 0xb7407789da80e3 0x540d787988157 0x276c062c0f301c6 0x180416e8b2d0156)))) (q (q (q (w 0xa5400d802d00e2 0x70403687188037 0x1c5a016c7690f32 0x6bc0dc801500da) (w 0x33cc0ad811d005a 0x40c062401582aa 0xb7414a801501ee 0xb601d82d4802b)) (q (w 0xb7400a8123052a 0x17b46168b8880e3 0x17fc1b98ba0818b 0x25944428d5b12be) (w 0x25dc0f580c510fe 0x70405380991d22 0x5447b880f70fc6 0x35d467f838d00e2))) (q (q (w 0xb7414a8b6d1606 0x540918147063e 0x266c2f6885680e3 0xeec3de83c1078e) (w 0xc7c07980e30fb6 0x48c038857f028e 0x3b542a04015802a 0x3bc091857e80e3)) (q (w 0xb7431e40c5802a 0x3460558014819b 0x3f63d581b90405 0xa544cd86910f79) (w 0x17b4102410385ba 0x29c0dc8192821f 0x3f4087806d0b32 0x344093811d0206))))) (q (q (q (q (w 0x5cc0a3831f05ba 0x3bc0ad80c5002a 0x1e6200ac2dd002a 0x2e32062c7f50376) (w 0x474062866b1ac6 0x5416e8123024e 0x1cbc0e0877c818b 0x8c4738967066e)) (q (w 0xb74079815100da 0x31400a8147063e 0x3f6062857e81a3 0x40e44083a902ad) (w 0x38c04acceb0129 0x1df40e0872f01fa 0x5416e87a10156 0xcda055c0d1018a))) (q (q (w 0x3bc07189dd012a 0x18f4068801505ba 0x6c16e80c50156 0x6ec534877c812b) (w 0x540628095035e 0x122200ac01b05ba 0x21426b87550816 0x2560da80150322)) (q (w 0x17a43d689790325 0x17b40bd4095812a 0x1d52062c1330157 0x3ef40c340d189ae) (w 0x2bb207ec0870ba2 0xec802410f8626 0x29c2f6810e827b 0x3440e280950bfa)))) (q (q (q (w 0x16410b410f802a 0x1c14013869b016a 0x97422d85ff06aa 0x24ac51e81eb04ce) (w 0xb445eb80b90fc2 0xce40ec81330ff6 0xad42c882b3194a 0x11e40ea870f0e6a)) (q (w 0xa54068810f0936 0x16604a8173002a 0x16602c840b168d 0x25638a81c70e5d) (w 0x43e0e281c90ead 0x1adc14486670499 0xa543a785e916d2 0x71c36541578bfa))) (q (q (w 0x1c3c23e808d02ae 0x3e8c2a0868b1daa 0x6c14a81370d4e 0x1640878095010a) (w 0x71c5484157802a 0x16400a815701a2 0x15e44c18b2880b3 0x39c2d5808d0fea)) (q (w 0x1a2c76a833301f2 0x22ac275863d05aa 0x15e20abc2950fa2 0x2345dc8b290d0e) (w 0x3b5407c891b0b56 0x13ac31e82d50d16 0x55c0e3831f0ec6 0x1640b9801b052a)))))) (q (q (q (q (q (w 0x540878095010a 0x8c68282d082af 0xad40438ed50b56 0x1d3c0b1c6370566) (w 0x5cc14a831f1236 0x3b7c07c816282cf 0x4b40b381c70fa2 0x43c04a81570266)) (q (w 0x55e00a8295010a 0x10ac2188383015d 0x21c65c8c4b083e 0x114a057c09d01f2) (w 0x2bc77687bd1676 0x4b409981f904ba 0xa5419c82d1013a 0x3f607c80fc82c7))) (q (q (w 0x179c4288cc11815 0xf041ab80011dea 0xf1c3de83550776 0x1c3c2d580fd1dda) (w 0x4b40998137052a 0x302c0408c3c81fb 0x42bc817f19de 0x3bac21a8b3b0cc2)) (q (w 0x1c0e882330fca 0xa54099816301fa 0x1d140da878e8103 0x4e42fb810c81fb) (w 0x6d43ce89250f32 0x16ac14a870f0036 0x1d52086c01501fa 0xacc48d81391642)))) (q (q (q (w 0x5cc08687410ece 0x3f42d58295020a 0x6c02c81570102 0x6d43b140fd802a) (w 0x396c3cd41638f56 0x10d421886dd0f52 0x1e744c1879f017a 0x4e401f80390e42)) (q (w 0x1e6423c82310476 0x15e41598925021a 0x6d43d282950a0e 0x55c04081630002) (w 0x43600a80590036 0x43418c843b00a9 0x55c0408163036a 0x43600a80590036))) (q (q (w 0x1d840b3c6610c0d 0x246c15983070aea 0x43ad8173052a 0x86a0b8c0b9065e) (w 0x10c43b090370b2e 0x1d6c3b38407086a 0x97c05e417d8172 0x3f43aa84c102fa)) (q (w 0x4e401f80390e42 0x58c00081710006 0x4343a08767065e 0x5402c81570102) (w 0x13042bd403f8036 0x1aca07ec0010eb6 0x1d5409c84871236 0xd477a876101fa))))) (q (q (q (w 0x4343a08767007e 0x5400d808102c6 0xd60ab805902e6 0x2cec4cc8b1f0ea1) (w 0x2b0410a87610d26 0xb44298827703d6 0x3b540ec87590172 0x18dc2d980550d66)) (q (w 0x1d5448d897d0e9e 0x1d0409b8133025a 0x1c5400081b90eb6 0xa5418f87630ece) (w 0x1640b980150036 0x1cc201fc03502ae 0x4b438e85a30292 0x71437087390266))) (q (w 0x55c02c8035007e 0x1f7c137872c806b 0x1cac38e873103fe 0xb5407c847901ce) (w 0xa540e287390c7a 0xd40ab80590036 0x7f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,819742003801809029),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,12282175540),(11,1144053407936053374),(12,9335174029560744943764),(13,17114259508),(16,968391031027474565),(21,118211795525765),(22,6789226075723526119559),(25,139649050722388),(26,828762947287441460),(31,6789226064178250678297),(36,117112150016204),(39,139102516093015),(40,123709488275657),(41,89464348029139843910148101),(42,138555177050236),(44,828762947287195700),(45,99135754568056224505602065),(50,7859258844585137512596),(51,84121834545192),(56,55617339985312126753488948),(61,6789090951236795219984),(63,123159530078233),(65,138546585698328),(66,15033680024),(73,136349643218968),(74,123155504037904),(75,62871669594184056575164548),(80,10604478616),(81,138548733771828),(83,136353670103056),(84,67102983763327300746215558),(85,7822090597272727748636),(86,15435874357),(87,557126216871560751848782602292),(88,1008886589873487897),(89,15033663640),(92,1376296),(96,138555109081189),(97,139104932773974),(98,524941890879993346747078705180),(99,76472749413385053704609954),(100,139104932995241),(101,9408979020254428274903),(102,9371770232298968088628),(103,1139542661952872654),(104,117657945710616),(105,116010960257179),(106,15034122336),(107,136901614182452),(108,5192891137763879513674653631381534),(109,10470162457),(110,4888610422728648514998616997470353),(111,9445872508950931791924),(113,84122639949876),(115,86321663205428),(116,76472860120872193237770402),(117,117107988783156),(119,86321931657268),(121,84122639835188),(123,117108257234996),(124,86321663090740),(127,117107988668468),(128,5756068780064155664437),(129,8265105231900637397044),(131,1396149973036507155),(132,80273342496889),(135,15033630737),(138,255046177048793809618980880415),(140,1040455223410417811),(143,1121514518138265747),(148,64986699608804486940778548),(157,8855153314043402436740),(158,7674597723221850685575),(159,963870386419859607),(161,954848893111279751),(162,4685981958111746252841),(164,138555177050213),(165,76774648759293553408385065),(167,9335174029560744943816),(171,1008907483882954804),(177,136350046290040),(178,1736757),(179,136905372737720),(181,8117414155483543019572),(182,995397782834741403),(188,8191210144476133769351),(189,7822090597270244720668),(192,9408956492909435781240),(193,990909028358987828),(201,116558836736030),(202,631416521395993790661925150772),(204,16912449632),(206,9408969982263881269300),(207,959367336950964276),(208,905324690842787975),(216,1139527817136242775),(219,77380587588825184607051977),(223,13577312604388730675217),(230,8523395679379462021252),(231,1148554810352271544),(237,9335174029560744943817),(238,702645114753835061),(240,95119098552372),(241,92919806599220),(242,95118829854772),(243,94569275629700),(244,94569074032693),(246,1148538315798208669),(249,9371617095063800545304),(250,522459663867091640850098307217),(253,981897982155915292),(254,1616862092798517303),(260,631419243840446822990715346996),(262,819750800968704134),(263,1035927981531660455),(264,1035923583082487942),(270,38387564200847579160174617),(271,76169374120717993496444980),(275,72542338294853338922098740),(276,8560118003803140194344),(279,1135044010396155976),(281,1966243),(283,633898146676441616215547707565),(286,10201342005),(287,702641815212294169),(288,102266259734690),(289,8560284662281073664198),(290,9445872512798751989847),(293,131956026753228),(295,6457121621556275019912),(297,77380624486820780614983845),(299,1067474069576982676),(300,1148536116775346377),(301,109961364119624),(309,8191345248066774179987),(310,8080633274370178130068),(311,6778708053),(313,9335174030109695082583),(317,1491011),(318,77077876451008417751007352),(328,1080987069898621072),(329,9445872493553204863028),(330,12282388532),(331,12550823988),(332,12013690932),(333,860288146155643045),(335,9187442435589269807188),(336,116556286443604),(337,1013430326977044532),(339,101716839276596),(341,103916265185332),(342,1153045214363558047),(343,628933990896997336276363714585),(344,846777896962129972),(345,846777896961998900),(346,828760198978109492),(347,846774597487591476),(348,846777896022474804),(352,4058752127205888040982),(354,1013428127954034847),(355,3449161),(356,136349912072312),(365,101717107875892),(366,101717107744820),(367,136901614297140),(371,101716168220724),(372,136904298659893),(373,136901614051380),(375,126458065297510),(376,1116994424628641845),(377,1116994424628510761),(379,9445881515601102069975),(380,1121520016971981000),(382,1144052860663316669),(383,131949516423255),(384,981889732597473426),(385,72542965475144645926355090),(391,123709353599123),(392,139100906020916),(393,76472860080309007312625748),(394,103915459944500),(395,932341889620869256),(396,139100905775156),(397,140202431144086),(398,9335065928868989313079),(399,1335320),(401,1819512527802261548),(402,633902377990552206066352316566),(406,1013427027905683604),(408,594281344856536910495453610119),(416,105015575683230),(417,8301994212603360124980),(418,76775976848328761340510260),(419,13577312604388730732607),(420,116558433919000),(421,548888),(422,9445872508401511735496),(423,76473450484242045186842676),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(429,16107151472),(430,8301994201055870820505),(436,112163609419908),(437,116561655931012),(438,116561924366468),(442,8855405539813737308212),(443,71939646596776408280121521),(444,968387732828315801),(448,5030587284512900177438913567162488),(449,1080987620459790493),(455,963883583378350214),(456,524947026748403106550892535833),(459,1148544363515273416),(461,136349911810145),(462,1139534415144755255),(463,1153045214363574485),(465,10920981455022487576612),(466,72544072572557129944342660),(467,7859258841283448307764),(468,1139533865390080096),(470,1139527817203261573),(472,64987621964039613358063668),(474,72845455315074671814230149),(475,572019281995685929),(477,923326993851793540),(479,8302003224201131188381),(480,932334193106534532),(481,981897982155620454),(482,1661884893657489481),(483,986377388634980484),(484,139104932995112),(485,76473450434695297963589716),(486,9335169511113079136343),(487,15033409632),(495,9445881522749269713084),(499,4685936913317500477465),(500,1139511871331786804),(501,9445872500154369114300),(502,33249297426092078395867158),(503,77380439947316950917095624),(505,9445881520549575532763),(507,120410952949910),(508,140754199715892),(510,126457260597391),(511,1153060608935682261),(513,9445881522746920943823),(517,1013428127953821748),(521,8191322758108935544991),(523,1080987620258488521),(529,999917328065093779),(530,8892375595753301155976),(531,7564070381167729320071),(541,10604224542),(543,117111411335220),(547,38387564200851427450994719),(548,8855405539813737554073),(549,1080932088410931287),(550,75566202636138020875944085),(552,38387564200851427920633894),(560,9335133482319080562740),(561,1116976830227611732),(562,1139542661415542836),(564,1720497661725778023),(571,138555177042016),(572,117108525670452),(574,828757449729155124),(577,69521167687169556727668870),(579,1080982120351064196),(583,1139543211977195725),(586,9335047913376740253780),(596,116561654906933),(598,9298167940976811319452),(599,77380661420846272885686447),(601,139096341905495),(603,8322211925),(604,77380661380299578292846751),(606,9408979025199075967028),(607,905309847033135237),(609,1085494517279514710),(619,83571004596248),(625,1144037465621446861),(626,9408979025202968649887),(627,77682855991273379860316361),(629,1121500773102043188),(631,1148555357825917087),(632,7859236316688510255249),(633,9187302805305969246343),(641,1884387),(642,9408961006404130816159),(645,1153061708313092311),(646,5571380628855558955049),(647,77380587593326032367927453),(648,4685941425713019543593),(649,886432171444096440866301599782),(650,120410952949913),(652,138553498271797),(654,122060220833990),(657,7932924208295196221575),(661,11437445226700862644246),(662,126457259958377),(665,1080990367828877417),(668,1148554809211027552),(671,945851176566060885467527635054),(672,855785096552300596),(674,138549068734494),(675,126451958226985),(677,16107118704),(679,1121519464933957728),(685,136904768168037),(692,10469777461),(693,8560118009300698333224),(694,131951865233505),(696,990909030103982132),(697,846777897297674292),(698,4685981958109129048105),(699,572008833883758614),(700,1121499673590530100),(701,4685981958111276752969),(704,77379554427031419207483416),(706,16912252981),(709,9335065897534787518516),(711,2064437),(713,138554371571884),(716,7859141721853539688500),(718,1085494518957596873),(725,851275997957562420),(727,11806479219254102499369),(729,1121496923536261172),(730,1144045712428351662),(736,631421963886715028350084219000),(738,8781690626611434561671),(739,136904768167988),(740,1153058409375260724),(743,42041724011790268927789950927698673716),(745,38387564223371075929227312),(748,9335137996365679403184),(776,828762947891413044),(779,116558702518300),(780,959382182505422900),(782,170432825581606),(783,131406069620886),(788,117657945514070),(789,123159530217568),(792,69521167673658756234920070),(793,968391031027605556),(795,828760199582089268),(796,1139514621251829812),(798,9371774752391269875764),(822,1130504672546816052),(823,1769950938648330244),(824,633902378470018916152197267508),(825,855785096552194183),(826,1823994134176776196),(827,1148554808405721172),(828,959351393092788276),(829,572010484828921878),(830,7859249834636969312389),(831,1720444883154165815),(833,959348643239198748),(834,968375085223272500),(835,97318054699140),(836,16644882534),(837,828762948495392820),(838,10470006812),(839,138549069316193),(840,828760198239789108),(842,3449129),(843,60150848751894729076154420),(845,3547433),(846,1139527817807241268),(847,1148557007495864372),(848,7674561691126296838279),(849,10470006881),(850,3137847),(851,968361341596360756),(853,3547447),(859,138546787024920),(861,5172633494215048101902095211765894),(862,117658012811350),(863,3514697),(864,1148550411231764639),(865,5172611198900231592598311581843508),(866,1121528813467148340),(867,1148557009375043636),(868,828752501658509364),(870,77078356138419625489850420),(871,4685936918815998140441),(873,9335065903582705516596),(875,80273342496868),(876,74960337548573631176671284),(877,2109625638609076444636702149255176),(881,3449191),(882,3481959),(883,66498779337645890406162484),(885,136347026006057),(886,900800198816596040),(888,24764162152),(889,3481969),(890,1153054010859307215),(891,57733070850102169126928520),(892,99136086640987943144570948),(895,11474343244838134538281),(899,954843394345042004),(900,314470926191642825358326612016),(901,1134987379439861884),(903,64382089098034530724585524),(904,38387564200849228427616278),(910,657604719426961424),(915,10604019741),(931,968374536943902772),(932,1148557009375387855),(935,684627416702812184),(943,111225861386504544165945392),(949,9334710100518767632471),(950,9150553418602596302968),(951,77682376290318932411252872),(953,1736829),(954,1143994578694602878),(961,13577312604388730732585),(966,905324690439970868),(968,1130506872912248884),(969,968375087236694163),(971,8892253978219175354504),(979,1441214007326769193),(984,1139547611096883252),(985,8855265908431999107218),(986,572010484828921881),(987,1121512867729965080),(988,139104932921569),(990,131951194325124),(991,1139537163924217958),(992,963850593599782998),(993,1130524467044843668),(994,139102583545977),(995,140752589652175),(996,990910129816969268),(999,1139534415213011092),(1001,1085469776657268881),(1002,139102583201892),(1003,990909026278645893),(1004,7933059328927326437404),(1006,819735405523927094),(1011,1148536116775346326),(1013,1153060607123661005),(1014,968387732626989209),(1015,25703686248),(1016,1139532216055480455),(1017,968358592548855860),(1018,1008886589873487968),(1020,9335065929424986906676),(1025,959376681726009476),(1031,60755311639179097522995252),(1032,968376734893375635),(1033,9187491968584946090036),(1034,7674741838409926541447),(1035,7859141735599247138868),(1036,7674638255618497020039),(1037,1148557009375371469),(1038,1139537164662710374),(1039,9445881522747390787746),(1040,999920077985456290),(1041,9408979020803647176866),(1042,8892267487368790024334),(1043,968391031362986036),(1044,990910129816936500),(1045,139102919499976),(1056,77078356138425126470737972),(1057,77077876405949331800039536),(1059,77078356138425126470566036),(1060,631422264347052794260856381492),(1061,5172559195142712139902418035023924),(1064,9335034403677772824780),(1065,1153060607123234868),(1066,8302003220901925413017),(1067,1117012568181407864),(1068,116558836572190),(1070,7859209280796557885492),(1072,1013428126947205273),(1073,1116972980930379896),(1074,1153061708514468047),(1075,4685981958109129007126),(1076,1040455223410835663),(1077,1148541615004549255),(1099,8120991831),(1118,8486484173537817460935),(1123,8117526774614707970100),(1125,1153060607929049303),(1127,136353803968598),(1129,120410818715796),(1136,139102583947317),(1137,138548935098465),(1140,1720444882952577055),(1142,1153061709319733421),(1143,170427993604127),(1144,103915594154037),(1146,9335178533710127669300),(1147,77380587593335930254500013),(1148,3383607),(1149,9408979025201693687970),(1150,968389381894381703),(1151,1720444884228038718),(1152,1153061708313116883),(1153,9445872513900076564684),(1155,77380661434346622581719092),(1156,188579062997086),(1158,138003474981012),(1159,9445872506202152935572),(1160,4685981958110806728735),(1161,76473708756679523212951740),(1162,1148536116573626521),(1163,3383679),(1164,631425893485965129096285642804),(1165,5608481308422950846488),(1166,69824827285535),(1167,77075441242078467832651828),(1168,139652204838965),(1169,16644243480),(1170,846777895552704564),(1171,1148557009912430812),(1172,38387564200851427920756767),(1174,9298280511169976664088),(1176,9408979009254412460084),(1177,1148557009912299708),(1179,105016045478050),(1180,633902378027486230457500319903),(1181,140204713124072),(1182,31133566520765789206003734),(1184,14094442994028134785086),(1187,968384431072116871),(1188,206716306792489),(1190,210015244501047),(1191,1860056472676524126),(1192,1153054010859233485),(1193,9408979012007084335266),(1194,2629943),(1195,1153058409979388088),(1197,1139547610023682263),(1198,1153054010859290825),(1201,138555176222816),(1205,8855126288044705611828),(1206,9334881253798960111668),(1207,572008833883758630),(1208,7933005284632488460420),(1209,9408979025202364358708),(1210,120960709206164),(1212,1139527816062410804),(1213,1153058409375014964),(1215,954843394345042041),(1216,1044947826982305928),(1217,105015844151461),(1219,77380587593326032367927348),(1221,140754199961652),(1222,1139528367697477686),(1223,1148522920622260386),(1224,1148557009912398008),(1228,3383655),(1231,138555175993397),(1232,1148557008301629628),(1233,1153061707440586911),(1234,1080992019110232105),(1235,7859159753297231028276),(1236,77380550699847784446165189),(1237,10201571352),(1238,120960574447668),(1239,968358042658701342),(1240,64381166666242057993084980),(1241,109961632555080),(1242,13422796872),(1244,13422362677),(1245,1121512867729973332),(1248,10200981528),(1249,138555177050165),(1250,117111142899764),(1252,1121498015665127448),(1253,16912678936),(1255,9187433413538822389784),(1256,138548666081304),(1257,210015244443679),(1258,1013430876867526815),(1259,85772108308504),(1261,828762946817654836),(1262,10604478561),(1263,7859249834636969386117),(1264,959370085729984564),(1265,86871619936280),(1267,9408974517204690936015),(1268,10201243672),(1269,14228324376),(1270,1139531116677685405),(1272,7859137223203191201844),(1273,1080950232232017972),(1274,3514711),(1275,950360687451996212),(1276,10920981453922841731110),(1278,5132043908952739769223854485979188),(1280,69825297047590),(1281,1139534965237276850),(1282,136904768413748),(1283,1080963974516547638),(1284,10470006809),(1285,117658213949526),(1286,3800421132487614603295),(1287,1121528814003601461),(1288,1148555905367113890),(1290,99135643833548586854195225),(1291,549700692219197857197899096214),(1293,990909030104014900),(1294,8117526769664288407665),(1295,1148555358832025663),(1296,1139533859148005463),(1297,1148554809277882420),(1298,1080985420899664029),(1299,7563894739682481840262),(1300,4464440867097980248089),(1301,1157562001888608356),(1302,1157565308677881968),(1303,833265997897203765),(1304,17046683733),(1305,76774980719650129266786446),(1306,136355549708400),(1308,4685981958111276490793),(1311,576949578330841125005674356886),(1313,139104932995304),(1314,10469802009),(1315,711652309847171095),(1316,900799097895395409),(1317,1139497575264215070),(1321,9335088446873300566118),(1322,1153061707440644297),(1323,1148548761561579679),(1324,1148548761762881695),(1325,1396163716931960863),(1326,1153061709319880894),(1327,10603634718),(1328,122060220833942),(1329,12214255669),(1331,139104932995273),(1334,255046176679795866753950859272),(1335,138550679355445),(1336,712789),(1337,7674638263315883761806),(1338,124809201172684),(1339,1040449725516734599),(1340,16912449589),(1341,1148554810352017592),(1342,1126024165952250003),(1343,138553498476640),(1345,138548129767440),(1347,8302021208909404094606),(1348,1013430876867518663),(1349,1148554810351624244),(1350,123159530414176),(1351,118211795779732),(1352,123159664599136),(1355,14227767349),(1356,136904768413849),(1358,42540468476322859470383818767812706438),(1359,89464679944432381115809817),(1362,8892267488468435869832),(1363,1720444884228038750),(1366,77380661420844620061180066),(1368,963857191877664901),(1369,1148550411231813822),(1371,6567820099297731452980),(1373,5172611198598000137694654288142388),(1377,60150848751903525773131908),(1379,16912769145),(1381,71937838568131166416920721),(1382,9445872508401176191124),(1383,1153054010859249871),(1384,101166278189191),(1386,1153045213960839369),(1388,1153045214095081631),(1390,905324690708570245),(1392,101165338640517),(1397,1035937873579024425),(1398,16913170553),(1405,77078171666487937311948990),(1409,8523224525002509566087),(1410,1139528917520195732),(1412,549700692145365843257385468049),(1414,138551150108828),(1419,10469416988),(1422,8117414159882394960005),(1425,1080961229026295973),(1426,80273342496853),(1427,1153045214430716063),(1429,13208440776058035019846),(1432,1080990367828746281),(1433,1153060607929049247),(1436,11275640973),(1438,9445872508401511735444),(1443,1736825),(1444,684627416702812257),(1445,138551887863880),(1449,109959283875945),(1451,2064505),(1452,9445818456959444811983),(1455,1153045214095057055),(1457,1153045214430601361),(1461,860283745827127432),(1472,1139540462862303411),(1475,16644735060),(1481,127558852305022),(1482,16643981397),(1483,2031828),(1484,959382182773956756),(1487,13208337187766832390185),(1489,14362288214),(1494,9150589481488032718968),(1495,626470506219336877185846263984),(1497,8228216240753963761694),(1500,6383334645262242160775),(1502,16913170516),(1505,16644022392),(1507,1040453574143418569),(1508,138552827101237),(1511,1148557009375445182),(1513,138548666638360),(1516,131955623329845),(1520,631425591586668718407550746814),(1523,10201366625),(1524,1396146123605008409),(1525,76170591758968490734878868),(1527,8560329696078257004680),(1528,8892262985418564313228),(1531,8043748802220925706402),(1534,1148548762098712766),(1536,136353669906533),(1538,69521425950599287018160262),(1542,14228717640),(1544,959382182773817476),(1546,8892262976071775912072),(1547,138552693006420),(1551,67103316034419602213765266),(1554,8043739798320541401236),(1555,1396185709312139289),(1556,77380661366798129219485894),(1558,1139547059529613432),(1562,140204444623080),(1569,14462706768234515324934),(1571,8855504629451168391316),(1573,8892344049661161619596),(1574,17046683773),(1580,237503035195447),(1581,15436062822),(1585,80273342496893),(1591,1134987379439861861),(1595,8892375589155761168519),(1597,1044949476249747589),(1601,138552693473310),(1602,16643981365),(1603,4685981958661636284457),(1604,77380661420845722727334094),(1606,1148557009174143198),(1607,14228103268),(1610,8523395679379461947524),(1614,7674638264415529607308),(1615,8892267488468435869836),(1621,139104932995256),(1625,170427993546777),(1626,130305551278212),(1630,1076486768202145926),(1634,9371959419221404950654),(1635,8191210155471250104462),(1636,139104932864184),(1637,140204444491960),(1640,1139534415078654100),(1641,1013428127752511641),(1642,6789226075723727536263),(1643,999917328870596761),(1644,9371905340287721914396),(1647,7932928714642126086279),(1648,66498779297092601092710548),(1650,69521167673658758919274630),(1653,828749752879423623),(1654,14093884491596093440062),(1656,1013431976244936861),(1657,101165338624135),(1658,1139532216055480416),(1662,990912328840544404),(1664,1153060606586691772),(1665,6789108968389319204997),(1667,9335137992517186986129),(1668,118211795796118),(1670,13208440776058034905161),(1671,1148554806526181472),(1675,227054990180374),(1677,9445872506202488479932),(1680,968391031162069127),(1684,1153054010859307209),(1685,1135030266232430748),(1686,1540278906014588953),(1688,1148550411634614491),(1691,122060489285782),(1692,828762947891413139),(1693,120960574963845),(1697,77380661380295180246335647),(1698,9445818456959444811977),(1701,1144031963700273247),(1703,1148522920622260345),(1705,9445881521099398504670),(1706,1148536116774953113),(1707,689133216293068933),(1708,707149264204210309),(1718,9335178530960543547549),(1724,1085491219885858916),(1725,206716307120201),(1726,139102583947364),(1727,118211594543254),(1729,140204444623049),(1730,1153045213557809297),(1735,117112082899092),(1736,1139547611097530552),(1737,1148544913002610895),(1738,131954818097257),(1739,140204713124024),(1740,887310291930628229),(1742,1612420065218322502),(1743,1121528813467697297),(1745,423386198426705951),(1752,131957301747884),(1753,999917328669073543),(1754,122060220833927),(1756,9408965504507206557855),(1758,8523395679382683246727),(1760,77077839584536372819968158),(1764,1148541614467727495),(1765,120960574529683),(1766,12214837302),(1769,572013783833567273),(1770,3800421132487614603286),(1771,16913170556),(1772,716156463324659847),(1775,1139528917520589001),(1776,8191322758109539254407),(1777,1139527817807241369),(1778,1139528917520195737),(1779,1153060607593439420),(1780,8264857501485405077600),(1781,9445881516150320914622),(1782,138003609215111),(1795,131957436235919),(1797,7010555477762455486575),(1799,140752589668557),(1802,1148557009912447198),(1803,9335178530961348853917),(1804,9445818456959444689053),(1806,11437553330685045162015),(1810,1022438075987951764),(1813,170437120548886),(1815,9482747966750479745108),(1816,1139547611097129129),(1818,9371954918371362455710),(1820,136905372737737),(1823,14093884489946423287870),(1826,138548935098393),(1829,1153060608667254963),(1834,990909029500002437),(1839,101165338615944),(1841,4685981958111478079561),(1842,8486502191235465855176),(1843,1139534415213011140),(1844,76774980796214072717860999),(1854,140754199961753),(1856,1860056472676524094),(1859,1035941177416278183),(1864,59847953106111429574983815),(1866,1139532208471277596),(1877,981897982156128310),(1878,111225861386504545709457449),(1885,101165338624023),(1888,1148522919883980959),(1891,10469802081),(1892,15033172021),(1895,5131994374424140835062396730089526),(1897,626464157218677831915835392145),(1898,860288145685758111),(1903,8264965591174996852832),(1907,9335137992517187502287),(1908,11474370266437979136041),(1910,9150409306713055330424),(1914,1121528813467394217),(1915,75566202455965444049256580),(1918,9150598491985956544632),(1919,9150598490336890331256),(1921,9150598493085333971064),(1922,9335137992517053178015),(1925,16107044917),(1928,15033172053),(1936,83021651435551),(1938,631424986754742959875395149974),(1953,77380587633854580723564701),(1957,1085494517682479270),(1959,8560244123832280973383),(1964,1085495618804056136),(1965,9445872497405590012092),(1967,123155772080153),(1969,38387195238940657974698025),(1971,9445854493995417649176),(1974,9445746396615621025951),(1977,1121496923200757908),(1980,17046683701),(1987,139102516387987),(1991,15033630805),(2000,80273342496821),(2001,101167352012950),(2002,1130507972356915350),(2003,8560226109437932413063),(2005,3837386676580274069545),(2010,10470228065),(2017,8301967182756440096913),(2019,9335169515514951745656),(2021,114912388489348),(2024,136354475212825),(2031,9335052420825128099997),(2036,9408979020254092632212),(2038,136350046027801),(2039,139653010145305),(2042,1008928926440464542),(2052,77380587593328784234422472),(2053,139104395993301),(2060,108202661339699891323461673),(2061,15033376864),(2062,16644833376),(2063,17046683769),(2076,3800421132487614603289),(2078,76472417308913291784069273),(2079,42207877481547381159018756632776679560),(2090,10201538584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751469 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c31e84790f6d 0x16400a801b007e 0x1a1c05e403f806a 0x1a4c10a4081886a) (w 0x1d8429b82791d02 0x15e405c81d90102 0x16ac01d804103fe 0xc8407c891b03d6)) (q (w 0x18f43ad82d50d16 0x1d8c3b3800109d6 0x5400d8295063e 0xd40ab805902e6) (w 0x2ce405a4081807e 0xec02081ff1646 0x15e407380f90f7a 0x2ce409e403b8b56))) (q (q (w 0x10d477a8211068a 0x1a2c2d585790076 0x431e8fa305aa 0xd40ab801b052a) (w 0x2494431403b807e 0xce476a85ab08fa 0xac2020c5410fca 0x16ac5dc8a730d0e)) (q (w 0x3bfc2a083391daa 0x1040018099150e 0x6d401d87ab0fca 0x55c01a803f0102) (w 0x15ca01ac29500b2 0x7ec04880bb1306 0x2c18081a509a2 0xccc0068ed50266)))) (q (q (q (w 0xb404b403b8132 0xc14a803b077a 0x1bea016c0990266 0x1ddc6bd803b9d02) (w 0xfe21a84310f0a 0xb412482550175 0x1e2c3c08099007e 0xc8405981bd01b6)) (q (w 0x2c0c00d800d1daa 0xd40508133052a 0x50c31b402d802a 0xa5401680d1058a) (w 0x2840068ed50166 0x15d2016c015006a 0x1cfc3ad8761061a 0x198402a8a090ece))) (q (q (w 0x7fc3038cc90172 0xc8401682c905aa 0xa5458180b30036 0x5401a80a10266) (w 0xd405081330a82 0x13c30b402d802a 0x4dc2a0403f8ef6 0x2842f48789007e)) (q (w 0x1060de8015006a 0x87a02cc2c50c2d 0x16430b803f0d06 0x28414a81bd0082) (w 0xb400a80350166 0x3441628b46805b 0x2cc050802d0083 0x152016c015006a))))) (q (q (q (q (w 0xb240598cc91356 0x20600a8035005a 0x6f4664868d00a9 0x2cc01682c90102) (w 0xb22016c015006a 0x5401682df0bd2 0x1e2402c803e806b 0xb240de80b3006a)) (q (w 0xd600a802d05be 0xb2401a80410165 0xd600a802d05be 0xfe2508589069d) (w 0xb416f80151245 0x2941c384048083 0x92c4f984070b2a 0x163412b87830b76))) (q (q (w 0x1664f682790afa 0x20616583211281 0x33144fe808d1029 0x2964f6803f0e7a) (w 0x104c05287ef0101 0x133402081c50bba 0x2e42a6801b006a 0x162040c02d05b6)) (q (w 0x15340408e170de2 0x128418c82db0172 0xd4266802d007e 0x1ce477f84f880b3) (w 0xb7c26689ed00b2 0xd42508041038a 0x11e47694059805a 0xc4a040c739185a)))) (q (q (q (w 0x20405380a58bda 0xb416f80590103 0x8c42508041038a 0x28d401a803f08ca) (w 0xfc232802d05be 0x5e416c4059806a 0x27cc0408133099a 0x8c425082950da6)) (q (w 0xfc2328059007e 0x71401682df05b6 0x30b201fc0350082 0x16623280a7014a) (w 0x1b640c580270275 0x128418c89f30b16 0x13342918a168103 0xa54040813300b2))) (q (q (w 0xd4c266841280b3 0x244288013001e 0x1774307858710a6 0x23d41a7865f1e0a) (w 0xb6c00a803f00b2 0x1040e2802d05be 0x341a01fc0350942 0x1dac38e87cd099a)) (q (w 0x1c00682330fca 0xb416f803f0022 0xfe02081c5006a 0xe04584831502d5) (w 0x5ac09e886280b3 0x3c0c0478c9f0b56 0xb647e18efd00b2 0x63202cc435052a)))))) (q (q (q (q (q (w 0x20945f881971dfa 0x3b542d5808d0512 0x162040c4350672 0x166040816b1dda) (w 0x274625808f1e05 0x29621a85ab01ba 0x27c7768cc70769 0x127c77e8f031f86)) (q (w 0x39c0c540a7886a 0x29c02c80d182ba 0x16639c8081014a 0x2ac06280990345) (w 0x2060b9818b08f2 0x11e405581751031 0x3f0c00740a582e6 0x116c38340a78266))) (q (q (w 0x29c1a883550bda 0x1f4c052818f011e 0x10d4040816102be 0x632040c0d102d6) (w 0x234144818f014a 0x20621a80811daa 0x29d417e80131ded 0x1344263808f001e)) (q (w 0x37404e8c4b015e 0xc542d58ed50506 0x2bb2046c435052a 0xfc04680810936) (w 0xd402081c500b2 0x2a0c00d802d05be 0xd401682df00b2 0x16601f8041038a)))) (q (q (q (w 0xb7c02c8ac70fc9 0x92a02cc03f005a 0x36141c18b2716c6 0x16400d8663006a) (w 0x6e01682df007e 0xfc00d8a830e71 0x1040e2802d05be 0x6c16f901c8037)) (q (w 0x6e0168041038e 0xb7c00d85e902c5 0x64a01ac015005a 0x1eb4525879f0816) (w 0x58c02081b5006a 0xb7c00d80850142 0xf7a00ac015005a 0x13c4c6401b8c1a))) (q (q (w 0x136c125402d9062 0x33ac3ee403589aa 0x49413582f11a06 0x6ac0ba8b6a807f) (w 0x10c0fa8061034a 0x11bc6ac83531cd2 0x9ac09288fb08e6 0x9941c38e908083)) (q (w 0x23c03081ab1d56 0x3b4c0c787dd013a 0xfc18c80ef02d6 0x27b43dd826b0082) (w 0x298c077403f824a 0x3562020c0611bb2 0x5743ee4043824a 0x10451381890086))))) (q (q (q (q (w 0x1374755808f0f76 0x5d437b404193da 0x6940d58bb902be 0x3c44c68041007e) (w 0x26403081210f76 0x6c2021c0611bb2 0x378c6e581f51d9e 0x20c44c6903d01e2)) (q (w 0x93c76940598f76 0x1f7403c80ed010e 0x164020826b007e 0x125201fc7bb0086) (w 0x1444bf4041894e 0x16659287068087 0x26a427b84cb0b69 0x1f943308a670abe))) (q (q (w 0xdb41dc83d90086 0xd4422f84c30472 0x10e3de842f00a2 0x6d43c783bf047d) (w 0x3f2c1b58351063e 0x38c43dd40438086 0x13c0d8831d0fca 0x1f041b086ed18de)) (q (w 0x1b5c3de83510086 0x21e53387e48103 0xda463187e9009e 0x20402187c10f7a) (w 0xf64280404386a2 0x19841b5836d085e 0x10c38385ed0fca 0x1c1a021c3510f7a)))) (q (q (q (w 0xc7c1a840818bee 0x23402180b0811b 0xc7c73380b08087 0x21c0d8408d8086) (w 0x2343de87c10f8a 0x20638586d70102 0x1ef408480c90fc9 0x1862040c0810e16)) (q (w 0x2041aa80431f42 0x1f743678774810f 0x1ef42b08e3112e6 0x1ef422a8cf504e6) (w 0x21c3a783550086 0x1c2c02783c310ae 0x2041e083c70776 0x115425381008103))) (q (q (w 0x3e84040408d88b2 0x1fd40438b488103 0x1f0438580431cce 0x158c05c40438102) (w 0x21e21784168103 0xfca052c68302f5 0x13746d940a78cae 0x2be3df8a528157)) (q (w 0x399204ac10f0129 0x5342cc40b18002 0x3260008c88818b 0xfba06dc2dd0d2d) (w 0x8cc1d240dd80a2 0x3f600383b481cf 0x2f82080c051175d 0x440ca41098002))))))) (q (q (q (q (q (q (w 0x43e0008afa821b 0x9f2096c0071575 0x188c2e741338bfa 0x4f6028814e8277) (w 0x182c0a1c2ed0171 0x53e2b080b8829b 0x2e20abc2850171 0x78405c415d850e)) (q (w 0x58e2b280b882bf 0x2e20b8c5570171 0xb8c05c41758aba 0x5ee14580b882f3) (w 0x2e20bec2810171 0x1e405c417f84fe 0x1f603e80b880f3 0x2e2039c0730171))) (q (q (w 0x18c05c406f80de 0x1ae03580b880c7 0x2e20c2c1e30171 0xb6c05c418785c2) (w 0x62e11080b88313 0x2e20c6c1f90171 0x1dc05c418f8402 0x64611180b880ef)) (q (w 0x2e20c9c1ff0171 0x35c05c419585ce 0x65e11280b881af 0x83a05cc22b0171) (w 0x84c10641a78426 0x6c610982108353 0xa320e0c21303cd 0x84c51741cb8426)))) (q (q (q (w 0x74e10982f083a3 0x1822021c04300b1 0x318c02140598286 0xa5416e89a68087) (w 0x2e4c1a9851e83ab 0x1dd41ab87bd0b36 0x18220ebc7bd02e2 0x1bc05f41d981ae)) (q (w 0x2ada0efc08902ae 0x43a0f0c5df01f2 0x247a0f1c33f0b52 0x3e423e866d09de) (w 0x5740be824083cf 0x1f404083b282bb 0x62c69c804282fb 0x62e0c3807300ce))) (q (q (w 0x4c00780090085 0x2b3c69482f90013 0x3272009c6611c1e 0xdc05d417f82fe) (w 0x49c0214037817e 0x10a05dce5f02b2 0x1d4a05dc0bb0ce6 0x10a0fbc765009e)) (q (w 0x13c43641f980ce 0x7fe185887a83f7 0x92a100c0e10085 0x337c10042038916) (w 0x2b84095815902aa 0x49c08e80428403 0x48408d8042840b 0xb5c32086068243))))) (q (q (q (q (w 0x335c17284711d0e 0x50a103c0010256 0x43038603134a 0x23bc4aa85ae8417) (w 0x187c322420d8652 0x83e26f81250192 0x22b2108c2e51065 0x3b2442942138be2)) (q (w 0x10a10ac9630c9e 0x86e2f2844509e6 0x87c58681b105a1 0xb7414a81d519aa) (w 0x6bc3d0421f81ee 0x2e7a110c77d1aaa 0x19540a642239332 0x8ae0c2819e844b))) (q (q (w 0x3422116c5f11a1d 0x58c0ec423999ca 0x12c40f5851283b3 0x266448b8aa70a7e) (w 0x74c079423b8b2e 0x5320e9c15302b2 0x111a11fc65b029e 0x61415c424986e6)) (q (w 0x86c5cc424d81e6 0x10a127c0f7033e 0x16ca12acac31a42 0x1822015c0ff0056) (w 0x9760bc825782c6 0x290c65581d1029d 0x143c725852284bf 0xf641ed81dd09d2)))) (q (q (q (w 0x2346088d7f06d2 0x2c00181391b6a 0x23632d882b0882 0x2c147c380fb0085) (w 0x776220823881f7 0x18c411cc03d1a11 0x82131c0010882 0xe411c4021804a)) (q (w 0xb4c13281b08473 0xa7409887930363 0xa740d882d484cb 0x1a403a87f5023a) (w 0x2a620d8c2e50002 0x1cc3fa811d0316 0x50c0ac418b80ce 0x8b4457418b8316))) (q (q (w 0x48c3d0824904cf 0x2a640a788a90316 0x50c00088a51146 0x8b60a1822c8317) (w 0x8b445781fd1a19 0x2294438818b1066 0x8fc109418b8002 0x62e451818b1152)) (q (w 0x2e20fec07302b5 0x2e616b82d50536 0x228a0e7c14f039d 0x62e0c581630ab6) (w 0x99a109cd970425 0x62c2af88a9028a 0x8b600088a51146 0x101c440836f0cf9)))))) (q (q (q (q (q (w 0xcbc384826f1252 0x84c45785970982 0x47409187f50f42 0x22941168833024e) (w 0x9e445185290002 0x62c304855f1152 0xa64407412382b2 0x37a445185f901c6)) (q (w 0x14e4457891d0f42 0x6c403a88330086 0x153c0c5812300d2 0x182454589a480d3) (w 0x62c00085f905d6 0x1e8203ac8a300d2 0x3dc4f880cd1e42 0x40c03a88af0fa2))) (q (q (w 0x14340aa40cd88be 0x20cc538888101ee 0x21c40c582eb019a 0x33600088a500d2) (w 0x22941b9853d0a21 0x17d406641038002 0x2a6432d89a4819b 0x20cc06688ad1cfa)) (q (w 0x21c403a88af0206 0x1a6000818b00d2 0x22ac03ac45f1521 0x1b24021406980d2) (w 0x33603380730322 0x40e2e185cd0c8d 0x48e13a83230579 0x6140af8edf00e1)))) (q (q (q (w 0x1a2c31c40718fa2 0x1f440388edf0af2 0x62e0a78d90824f 0x1c409380ff0b65) (w 0x22bc2bd84c10f42 0x445287d1097a 0x95c438818b1152 0x1c6764845f0752)) (q (w 0x1c205cc0b90451 0xf4c257407182f2 0x161c00d86250c72 0x71c35b401b8c1a) (w 0x12742468008824f 0x6c62648b588323 0x16d447b81cb0ba9 0x132c6e48c048427))) (q (q (w 0x72e13081ca845b 0x217422b8d8f0405 0x122c26284fc8407 0x98620e80088493) (w 0x2b3c1cf89510011 0xab4268800884cf 0x13ec245808684d3 0x9c6267800884df)) (q (w 0x22137c26f09fd 0x2b5413784cf098a 0x19c0398fa084df 0x47407189da80cf) (w 0x9ce0c282b4823b 0x6240c981390c21 0x9d603488908273 0x137c19e81370649))))) (q (q (q (q (w 0x37b465e846c84fb 0x9fe324864b0bba 0x1d2a140c7970011 0xada142c1c7002a) (w 0x26c12542878bca 0xde01b80bd011e 0x44003800d0085 0x49418d8008800f)) (q (w 0x194c52a400d86f2 0x23e04389d48023 0x26e1678937032d 0x1d5a0cbc4d50011) (w 0x46c033427584ea 0x142c004411b82b6 0xa2e3a486510036 0x24e4614815d046d))) (q (q (w 0x5c42cd84d314b2 0x3b4a0b8c6591a62 0x88a020c9f30082 0x414111c47306de) (w 0x1e9c1908f24846f 0xb0c50f82c0851b 0x7c42ff87050d56 0x3e458e82b6851f)) (q (w 0x4246e0864481f3 0x1d6a084c5df052e 0x91c53942978a56 0x14ec11b828e848f) (w 0xa3e0928d56846f 0x2205dcae10175 0x6c0cb429b89b2 0x65e3288bcf0e92)))) (q (q (q (w 0x4b6096806d0501 0x3dc31081290761 0x41471542819052 0x17bc0ca8280853b) (w 0xaa65a385fd0cd2 0xf6412584030105 0x11042f786331052 0xaa45a38397028e)) (q (w 0xd4063851c8553 0x2d5c01ac2331bbe 0x3782154cb470552 0x1a7c05942bd826a) (w 0x19a42f782c1968e 0xa4a166c2a90bfa 0xaa41668b470bde 0x3b040ab8a728527))) (q (q (w 0x1924322809f07ea 0x1ef2167c2331912 0x2f4a031c06300de 0xa4e0e382a90526) (w 0x254167860d14fd 0x32cc3d084df0166 0x1aac14988330eae 0x14cc15485ff0e0a)) (q (w 0x1ac1d74293859a 0x289425689710f7a 0x11044138455138a 0x17bc12583610466) (w 0xd4119c66905ee 0x2d1c2fe829304b2 0x64c2b380b88527 0x120c0c3812b0472)))))))) (q (q (q (q (q (q (q (w 0x9f40428b470bfa 0x8ca05cc293059a 0x2e401a82590bfa 0x12440044035968e) (w 0x206c3a488230173 0x3a1c0228474830f 0xa540c48272808b 0x17bc0414233890e)) (q (w 0x14741fd8c8d0473 0x2d1c2208035045a 0x102c2f48e4484e7 0x14741fd8c8d0bde) (w 0x2d1c2208035045a 0x14401a427384e6 0x34ea01ac273168e 0x11040738d93019e))) (q (q (w 0x36f402080b284e7 0x72438a808503c6 0x110422782730eae 0x1c5a385ef006a) (w 0x9f60c288168083 0x1062f780410105 0x654073810904f9 0x39e13986691aaa)) (q (w 0x1aac087829d08e9 0x10438285a7070a 0x17f4073874b0bfe 0x2d1c2f780350882) (w 0x39e0a380848083 0x57c12041098082 0x1c075881113c2 0x21c40df872e8483)))) (q (q (q (w 0x17fc38086f3038e 0x22a402d8876837f 0x10dc0ef81bf0e6e 0x231c1b383591b62) (w 0x244c2be824103ae 0x4240f18dbd0c72 0x2f1c220862f0bfa 0x1c0c35f85ef006a)) (q (w 0x2d1c06780410bfe 0x71c53f405b800e 0x2d2020c05b0082 0xa44037808902ae) (w 0x3b04097840503ae 0x169c31782bd0336 0x424003838508ea 0x2f1c02085a7021e))) (q (q (w 0x1065a38441006a 0x184402180ff0465 0x63c0c481390f26 0x1474434820280b7) (w 0x1be00384411b92 0x16c0378d950081 0x2d1c01a8bc70bde 0xd40c38b56806b)) (q (w 0x22fa01ac007168e 0xd6437c8839046e 0x2d1c28e863306de 0x1c0c35f86fb0aa2) (w 0x183416080351292 0x1060e385ef0d6e 0x16e17989790165 0x2d1c2f786b704e6))))) (q (q (q (q (w 0x1040e385fd006a 0x1040c381268083 0x10600385ef168e 0x3554037cde513b9) (w 0x10443d825b016b 0x1062f78015168e 0x10423680c7024d 0x1c2f78b470882)) (q (w 0x379411040418bd2 0x31c2fe805a818f 0x1042f78035168e 0x17bc00a804114fe) (w 0x28a43e780828083 0x21741b78a8f06b2 0x17bc220851d1b92 0x1c5a380350082))) (q (q (w 0x16e0038952806b 0x16c02880351695 0x10a01acb470082 0x3dc6c7404181ea) (w 0x17bc04280838882 0x2426f84cb168e 0xd601a84db09aa 0x31e040807d0849)) (q (w 0x1c8a067c4210011 0x3ab201fc83d007e 0x4940ac40f5881a 0x43e0b180588213) (w 0x602093c82d0e96 0x4be00388231036 0x180a0abc14f0c05 0x1147d2418782c6)))) (q (q (q (w 0x14143248a9d0bba 0x1954000833d026e 0x1e04078875a808b 0x66e66c8766826f) (w 0x6fe4a384bf0085 0x8020ebc0010159 0x75c64241df85ca 0x806507860283c7)) (q (w 0x3ea0efc12b03bd 0x2360038a67011a 0x2292022c4df0089 0x269430140fb903a) (w 0x17e409e88a28407 0xedc0ef88328443 0x4005826483bf 0x107c21580088017))) (q (q (w 0x8360f8820c8467 0x2211bc65f04cd 0x197c2668e191dce 0x232c0d880088483) (w 0x182a0d8c65f091e 0x124c004425b82c6 0x3f1c0974265894a 0xfdc004412f8e92)) (q (w 0x9f626d8dea84e7 0x16aa148c0071421 0x1c4c74293800e 0xaa60038670853b) (w 0xf0215ec007108d 0x1c36642c1800e 0xb3e003870e859b 0x3252169c00717ed)))))) (q (q (q (q (q (w 0x1c42442d7800e 0xb6e003891885b3 0x2c22170c0070a1d 0x1c7a142e3800e) (w 0xbb6003903c85cf 0x261a178c00719c1 0x1c25e42f5800e 0x73600381cc85ef)) (q (w 0x207a17cc0071d81 0x1c41042fd800e 0xc1600387d28603 0x7d206dc00701b5) (w 0x1c25c41f5800e 0x3a600380e8861b 0x212a189c00706b9 0x1c5564315800e))) (q (q (w 0xc7600388fa8637 0x25c209dc0070275 0x1c361431f800e 0xc960038d428647) (w 0x95200dc0070035 0x1c04d4255800e 0x576003815c8137 0xa2a0f3c00703cd)) (q (w 0x1c0b8428b800e 0x1e003819682e3 0x232c2ec82d30201 0x3a412141018cbe) (w 0x16f411d86ee81d3 0x38403341978b2e 0x230a070c15902aa 0xc9e00082438bea)))) (q (q (q (w 0x592160c0ab0581 0x886642823d0442 0x267a162c2c50f45 0x886642823d0442) (w 0x411ec5fb1109 0x26bc07687688653 0x70c0ad8159024a 0x47c03381430376)) (q (w 0x3b67648c850442 0x110409587e7040d 0xcbe6cb858e840f 0xba2199c9bb105d) (w 0x88464280ed0286 0xba61db8f7881db 0x11a4530433583ae 0x1e543778125122e))) (q (q (w 0x20fc41b81bb01ea 0x269454c40f58002 0x2cc419a80f5066f 0xedc49040f58002) (w 0xcca194c0f50652 0x3d419483358bf6 0x1e9c19080ba81eb 0x4ac172823b0d5a)) (q (w 0xedc3be88330612 0x3d445288af03be 0x2ee0008b31023e 0x218456c8b5f1179) (w 0x77e09e89c281eb 0x1eba11dc001047a 0x4f46698055041a 0xedc49083b70882))))) (q (q (q (q (w 0x321411080ed0476 0x8ec0ef83348477 0x321411080ed0176 0x1e146f28bd88177) (w 0x22a42fa88d70386 0x270c09e8bd88477 0x88405d823b190a 0x4f6327820a8177)) (q (w 0x82e3d0820d1159 0x355411dc1bb0a89 0x82e6aa83270416 0xe8a11ec2ef1185) (w 0x1ab4349828d054a 0x245426f85dd0446 0x6ec6418b31024a 0x4f4105823d0a32))) (q (q (w 0x6ec3ca420b8002 0xb941078833047b 0xa966cb860d0c9e 0xa9419a820714dd) (w 0x132c06e42078416 0x32c4e140dd8cae 0x1ea2103c001040e 0xcda105c1bb1086)) (q (w 0x82c46b42a58002 0x4f610388a9027a 0x81c09e80dd17b1 0x3b464282210176) (w 0x33ac57086ec8177 0x3760dd8a490f36 0x37443881df0951 0x20b409582e5032e)))) (q (q (q (w 0x2cc408f887d076e 0x21dc13c800110ea 0xa3432781fe81bb 0x88c2ee86ad041e) (w 0x1e6c5d98125122a 0x443a8b310376 0xa94416862f10ee 0x32c106887a823f)) (q (w 0x21c432b80f50f36 0xe5c152882d023e 0x2ec43a887701ba 0x3214000822101da) (w 0x3c2c1db80ac8177 0xba453140ad9ef2 0x374172844881bb 0x2ec110810f03ae))) (q (q (w 0x28aa06ecf0b190a 0x1a4c14689f90616 0x177406482230d5a 0x4941bc891509be) (w 0x7c429b862f0002 0x298c0dd8a5f03ae 0x3b4172832e81db 0x444b140ed821e)) (q (w 0x75c3d188a3041a 0x195c707800c81eb 0x17e445180f50996 0x365c0088210801b) (w 0x3b400685f512c6 0x88406e8f0b021e 0x22006cc850176 0x1f9a008c7491036))))))) (q (q (q (q (q (q (w 0x11046088c25000a 0x1f9a05dc001072e 0x1954303827d0596 0x3214046877c81bb) (w 0x97c0de8237001a 0x228a046cc85001a 0x2344cf40ed858a 0x27040b281c7190a)) (q (w 0x3741168084811b 0x181c0a781d1008a 0x19540008441186a 0x3214006808d02ca) (w 0x17d45338a78808b 0x32140068045011b 0x3760a78608808b 0x2dc10940f58286))) (q (q (w 0x115431683dd11e2 0x196c3f885870fd6 0x2de6c780f10002 0x3c405b85f511c5) (w 0x35fc1fe800f1b1e 0x110468481dd04c6 0x145409280f50002 0x6ec3d2400f82ca)) (q (w 0x3c037823a816f 0x1984133400f82ca 0x3e00781651d92 0x3c1cb80110b1d) (w 0x2a62007c1650002 0x23400740118abe 0x36642800d008a 0x7a2007c09f012d)))) (q (q (q (w 0x394020404584a6 0x1be19c903e8083 0x56a046c091017d 0x1b6a048cceb0082) (w 0x30b204bc53d06e6 0x398c39440e58932 0x1cdc399873d0e5e 0xf9c41940f58e5a)) (q (w 0x47e7af8274821f 0x24603c81430121 0x321400680c31791 0x59625a8f78827b) (w 0x1d9c3d780910e79 0x7440b14091911e 0x65e32786031b2e 0x58c49d892d04ad))) (q (q (w 0x342b4811e83af 0x77635e8754823f 0x197410181791991 0x321400084ed12c6) (w 0xe743a541df8bea 0x10e20f4ccc90286 0x14043e387eb0466 0x12643d281ff9666)) (q (w 0x3400080af035e 0x1eba057cc850cba 0x1e0c0d786ef129e 0x2423f86250afa) (w 0x1fac258826910d6 0x140427d87c7080e 0x332400c81d10082 0x3220e8c65d0932))))) (q (q (q (q (w 0x134c4d18e1507ea 0xedc3ce80170c1a 0x2bc0e8898d035e 0x12dc32e81e91662) (w 0x13b4642800112c6 0x47c2fa800d03ba 0x2cc40e84017837a 0x12dc4368cc90286)) (q (w 0x443a84ed12c6 0x5c3a885f5190a 0x340de81dd023e 0x1ea200bc11f03be) (w 0x222424c81af03fe 0x13b44b184b70cba 0x77400b85f5190a 0x5e08f800d037a))) (q (q (w 0x258c00681db11c1 0x5c642811f09da 0x227a00bcb170bea 0x19c0ad40af8186) (w 0x4dc0a18f8700cf 0x229446181c70eb6 0x26e2064c1730002 0x1c4087411f9cc6)) (q (w 0x43e064811f10e2 0xbe43728d9d14b9 0x6d423387a10da2 0x23b441984b10222) (w 0xdcc29a864f063a 0x71c43888af00e2 0x5c06484a7021e 0x29e40068c85015e)))) (q (q (q (w 0x3de43678a6280e3 0x43e0b1893b04ba 0xecc4c0841b0011 0x34b40e2836f0e5e) (w 0x12c43548fdf13ea 0x244410e8c270f42 0x1ac08788af1066 0x2bc253893b143a)) (q (w 0x321412e8163001a 0x5c064807114f2 0x9ac0334071990a 0x1d9c0cd87af0286) (w 0x43e2538173063a 0x249c15f857d068d 0x1b4404886ab0de6 0x12c423381c90daa))) (q (q (w 0xdcc25381bb021e 0x47e2068e630a6a 0x297418d82f90f29 0x15f437785b90b2a) (w 0x193c4938d1711da 0x6ec0e480910c1a 0x14d4731840d023e 0x19a08fc4a706e6)) (q (w 0x1d447c3814301e2 0x19e0388c85002e 0x2540bb814302a9 0xf8c703817f0346) (w 0xbe40048a5d07aa 0x24cc00081ed09c2 0xb9c25388ed124e 0x5520bbc60d0c9e)))))) (q (q (q (q (q (w 0x5dc042814301e2 0x6ec0e4810f0122 0x216731811f020a 0x3a441b78b2b0eb1) (w 0x72430e871503d6 0x1c4c38686ab0dc6 0x1c443a08e3f020a 0x1d9c2cb89110656)) (q (w 0x2874035812700b2 0x19c0eb816304ba 0x32425b84a7010a 0x9d46428017015e) (w 0x38202cc00d00e2 0x3c434780678236 0x9d402c8765125a 0x34642801700e2))) (q (q (w 0xaec0cb80ac80b3 0x71c76440718002 0x1e947b98836810b 0x24600081bb0cf6) (w 0x2b600082ed016d 0x4140fa81c901e9 0x193c46280ad0122 0x4dc6f18acd1f0e)) (q (w 0x5cc64280010eb6 0x5c253800d04ea 0x1e6c0788f728123 0x2702056c751105a) (w 0x9d40dd80ad05da 0x321400b83b7001a 0x38610d8de28193 0x3243a0879501e2)))) (q (q (q (w 0xedc0dd80ad075a 0x1640488275002e 0x2140068c85015e 0x3c43278acc815b) (w 0x129c3a8887d0193 0xba4064807081eb 0x38441f4071894e 0x3260b987670336)) (q (w 0x3c47fa84270129 0x193c18e8acd1206 0x287403880c90c1a 0x129c05680f5075a) (w 0x1640428091002e 0x1c60068c85015e 0x12c42be83c50b7d 0x10340a5831d124e))) (q (q (w 0x14dc03883931cc6 0x2bc00b84a70122 0x9d402c8279190a 0x16653c800d010a) (w 0x2232038c00d11c1 0x12dc02c808591c2 0x3c2c0068c85015e 0x19740c3834c80b3)) (q (w 0x1ee40db89a48123 0x24432e80010942 0x321400b805900aa 0x164642805500e2) (w 0x1dc0358042802f 0x1ae0a1831280b3 0x1d4a038c2af1189 0x17d400b40778666))))) (q (q (q (q (w 0x2460bc8604802f 0x385417e85a10171 0x55c00b40ad9036 0x29c409e40c9990a) (w 0x9a437a800881c3 0x367a07ac951055a 0x6cc3b887230936 0x43e07a8795035a)) (q (w 0x17e445180f50f45 0x6d464280170cb6 0x71c642899f038e 0x277c63b80428237) (w 0x38e4451411f8866 0x17d4042412790e6 0x21608d800d0bf6 0x21f208dc36f023d))) (q (q (w 0x1e0208fc8af1c72 0x3c4033413d8386 0x2143b2892d11c6 0x17d400b8c850cb6) (w 0x1142b540678192 0x1cac03c8d0302f6 0x4143bc8e2f0392 0x50c33d81c30bea)) (q (w 0x19c447875300ee 0x2140ee85b70002 0x321400b814f001a 0x534048874a808b) (w 0x2a6448e883680cf 0x43ad88c50f4a 0x19c523867a80f3 0x3404281dd029a)))) (q (q (q (w 0x2466428017029e 0x17d43d6891d1079 0x24432d89e31532 0x53c006808503ba) (w 0x20fa048cc85002e 0x1d9c3d78a991b46 0x53c03c83730122 0x1146a58c85002e)) (q (w 0x116006808503ba 0x24f41f681eb1c15 0x7ac565407986e6 0x5840048a6d0b4a) (w 0x1bc0d184e3009a 0x27403c810505c6 0xb8411883390506 0x1d640e1873f094e))) (q (q (w 0x14f427680170cb6 0x72438a8f630e96 0x12d464280010eb6 0x2744042800d03ba) (w 0x1be04280450ea6 0x243c22e87d71969 0x1e0409b84a702a6 0x20dc33d81c3020a)) (q (w 0xe4c00b865b1cfa 0x1bc006808503ba 0x41218c850002 0x129c01f4079990a) (w 0x70c3b8403f907a 0x7247b1803f0123 0xfe006808503ba 0x1cec67580411ee5))))))))) (q (q (q (q (q (q (q (q (w 0xfc73e82e50cb6 0x17d40e48c85002e 0xfe037804500f2 0x44428f6300ed) (w 0x321400080b68083 0x1de04289c080df 0x5c32d8e7d0479 0x3d8c03b858f190a)) (q (w 0x3214020803f00de 0x3404281dd008a 0x8943ad403f9ef2 0xa6a022c14f0002) (w 0x12c46d1874109ca 0x2140ee881b015a 0x321400b8655001a 0x1141b9806713a2))) (q (q (w 0x53c0a6800d03ba 0x5c042803f0caa 0x50c0e74045990a 0x21401f80450ea6) (w 0x802022cc85002e 0x321400b803f0caa 0x1be401804280cf 0x206c41584e50011)) (q (w 0x20d450687a30b0a 0x3404281dd0726 0x19c03b86551cfa 0x5c01f8c85008a) (w 0x22e201fca970bf2 0x2142fc8759047e 0x1d2a022cc85002e 0x112033c75104ba)))) (q (q (q (w 0x5940ee40458bea 0x1d9203bc00d010a 0x5c042875114ce 0x280445d4079990a) (w 0x78c2fc804503e2 0x39f4531404580ee 0xfc02280790cb6 0x20f203bcc85002e)) (q (w 0x11403b887b0022 0xfc00b8c8500f2 0x360c4dc40118bea 0xfc64280170022) (w 0x5c80589628023 0x340428275190a 0x267a01fc0110bea 0x9d401f87530796))) (q (q (w 0x21400b8c850022 0x362f780e1001a 0x902008c18d05a1 0xd444f401793da) (w 0xd4457403f91be 0x12640d840459122 0x1e6214826080ef 0x20f2042ca211159)) (q (w 0x128c05c402d805a 0x230c07d8780815b 0x22ec01a8892816f 0x226c01a88d88173) (w 0x21dc02888888193 0x21bc25b886c81c3 0x23e4f6808e81e3 0x10a07dc1fb10dd))))) (q (q (q (q (w 0x17ac05c41378132 0x2ac21180428287 0x2b41b282d309ba 0x11044ba84590922) (w 0x52e32c826e8157 0x1d6a0a6c4b703ed 0xa418b414f876e 0x4941bc827282c3)) (q (w 0x2ae6ef80aa82cb 0x220bbc3850fd9 0x10a0bcc26d09e2 0x924004417b80c2) (w 0x5fe32c886512a2 0x12ec4b74187886a 0x3eac1b787ed0f46 0x20d4458832b03e2))) (q (q (w 0x340518829015a 0x343d8419795d6 0xfe417582808337 0x214c50541a3801a) (w 0x34276862f0cce 0x3418c8d6c8363 0x22843068a0b0367 0x1bcc3c1857d0362)) (q (w 0x17f420685ff0e02 0x13c44d80fb0aa2 0x28e443a41b1889e 0x89c39941b790ee) (w 0x3d8c48e87a50392 0x6de00684b5036e 0x1df201dc32b0075 0x73e006866710a6)))) (q (q (q (w 0x1da453b803b0f01 0x1f3c20580a50f0a 0x6f465981c7039e 0x113c2ff87050d56) (w 0x3401a84410bfa 0xc64143869c8077 0x6ca052c00d08f2 0x18a20e7c4a7121a)) (q (w 0x11e40e741d1809e 0x340ec41cf801a 0x76600689b083af 0xc8c067c797019d) (w 0x4840ec804300c2 0x7b407b82d9025a 0x9dc04b4061801a 0xe6a02ec40f00ba))) (q (q (w 0x237402e873900c2 0x5040238208812f 0x2746dc81ab0f22 0x126c0868315067e) (w 0x11e00684d308f2 0x27614c80eb0569 0x272070c0e11135 0x19941fc409d801a)) (q (w 0x992086c00d0ece 0x110450d86a70582 0xbac03d412d801a 0x7c47b18e1d0ea2) (w 0x3aec2bb4141801a 0x11e40a0875b05d6 0x12d40e4832b0002 0x3433f87130d56)))))) (q (q (q (q (q (w 0x4f47b189b28283 0xe620a0c0010282 0x1a4c02b8217003a 0x17a446e401d8d72) (w 0x3bc35381be80af 0x23f20d5c00d024a 0xc8a0dfc043063e 0x38bc4bd41df801a)) (q (w 0x1eca0f1c00d0ea6 0x7a6006896d01de 0x7920fac4b7015d 0x3415841e5801a) (w 0x7ee00682b483ef 0xada0ffc00d0565 0x3415c4201801a 0x8260068478840f))) (q (q (w 0x3aa071c00d01c5 0x3407940eb801a 0x82e00682aa81e7 0xa5207fc00d01fd) (w 0x34153420d801a 0x8460068310841f 0x15c2109c00d0631 0x344b54217801a)) (q (w 0x87600685728437 0x2722110c00d139d 0x341494223801a 0x89e00685b2844b) (w 0x1722116c00d0b8d 0x3430c423b801a 0x8fe0068632847b 0xaa2120c00d0c6d)))) (q (q (q (w 0x343484243801a 0x94e006869c8493 0x67212fc00d0d4d 0x34363419d801a) (w 0x98e00682cc84c3 0x10fa134c00d0dcd 0x34167426b801a 0x9ce006878c84db)) (q (w 0x1f6213bc00d0f91 0x343f9427d801a 0xa1e00683f88507 0x209a146c00d0cf1) (w 0x344144293801a 0xa6600682d8852b 0x214a14dc00d0d09 0x3431e42a5801a))) (q (q (w 0xaa60068906854f 0x24c2155c00d05b5 0x341f442ad801a 0xac60068840855f) (w 0x7ca159c00d0d3d 0x3406f41f3801a 0xad600682f481bf 0x102a15bc00d05ed)) (q (w 0x344c542b9801a 0xb060068464857f 0x26b2162c00d074d 0x344ed42cb801a) (w 0xb3e0068812859b 0x184216cc00d0b15 0x3405142db801a 0xb8600689f68147))))) (q (q (q (q (w 0x36a171c00d08c1 0x340cf40db801a 0xb960068a04833f 0xdd2173c00d0d6d) (w 0x344f042e9801a 0x31600680c485df 0x286a17ac00d0685 0x344bc42f7801a)) (q (w 0xc2600687f885fb 0xb72151c00d0545 0x3416f42dd801a 0xc2e0068a2285bf) (w 0x3ba175c00d05d5 0x3407b40ef801a 0x60e006818281ef 0x5aa188c00d13e5))) (q (q (w 0x34362416b801a 0x4ee006813a862b 0x65206bc00d01ad 0x3400a4195801a) (w 0x4a60068128802b 0x3420c2c00d0309 0x340c440d1801a 0x57e006815e8313)) (q (w 0x2a2a127c00d049d 0x343a34317801a 0x33600680cc8633 0x75200dc00d0035) (w 0x3412641d5801a 0x476006811c849b 0x79a10fc00d043d 0x3409c41e7801a)))) (q (q (q (w 0xae006802a8273 0x782115c00d0455 0x3414241e1801a 0x1e0068006850b) (w 0x3e2145c00d0515 0x3414040f9801a 0x3600680828503 0x5ea041c2eb1991)) (q (w 0x54e07781531ab2 0x48402180e302a9 0x21fa071c1a104e6 0x40e443c417b8722) (w 0x128404741a1913a 0xc442f28dbc811f 0x332218dc20703ee 0x264519431d81ae))) (q (q (w 0x1d441678878863f 0xc8e4b188da859f 0x22aa193c4090ebd 0x1d5c0348329808a) (w 0x4d418f8036865f 0x1284119816b0086 0x97c03189ed0426 0x19941434037899a)) (q (w 0x4d65d181dc80c7 0x8d417d81c105dd 0x5b614a828302da 0x8d641a85eb1075) (w 0xa0e3d185eb0f55 0x167400442ef8376 0xbbe177901c85f7 0x2f0a18fc5eb1115))))))) (q (q (q (q (q (q (w 0x840b043338bd2 0x11046088065151e 0x17ac0cb41618412 0x65405580ad02ee) (w 0x415430d80f7052a 0x59460840ab96ae 0x8fc00681251b32 0x41540b2c44101ee)) (q (w 0x2982055cb470156 0x1d8c0068125175a 0x71c09a80ab1116 0x129c13440ab85de) (w 0x2ac80e41978426 0x3ac07f80428157 0x3fc0c281fa847f 0x2ae00a80aa81ff))) (q (q (w 0x10c07581310599 0x8340c4813901fe 0x2e542f680aa81d7 0x61410340ab8156) (w 0x702098c3110086 0x35c06e402f805e 0x181a09cc0ab01bb 0x18bc09c866501ae)) (q (w 0xbf47da41398156 0x2ac06181a301ae 0x3bc09442ef8272 0xabc109813117ce) (w 0x4a676380d70316 0x17dc08481bb0f39 0xd2406b822d019a 0x4e406182ef0252)))) (q (q (q (w 0x352084c1c70156 0xb0431541298346 0x2cc06b818b1146 0x4e406181090252) (w 0x34ac05841098156 0x82460840b18602 0x1a9414b41298882 0x71c1118741129a)) (q (w 0x1822098c00105d6 0x4c409cc60709ce 0x9f4169851d0962 0x94c0b981090c5e) (w 0x4141048d8f11a6 0x110417b82651afe 0xbac0ad41318156 0x4a40e380210ea2))) (q (q (w 0x4c605582090262 0x4e413ec2eb1f69 0x1d8214bc0ab0c5e 0xa5c0d18a67038e) (w 0x4c44d980ab0262 0x1d8460a80948263 0x2ac17581c7000a 0x5840ad8094800b)) (q (w 0x181c30486650b9a 0x840148d7f000a 0x4a454780650056 0x1104317820904a6) (w 0x1609883930156 0x59414a8d2b1c69 0xae01582548043 0x847da4065841a))))) (q (q (q (q (w 0x2ac31780b104fa 0x2540d18fb4812b 0x4c41c980ab000a 0xdbc37f82c2800b) (w 0x7c4237846d020a 0x71c4f48220812b 0x4e4055800505d6 0xba2094c0ab0c5e)) (q (w 0x299c0e3876105d6 0xa9a094c0ab0252 0x4a460641318256 0x71c4f54129800a) (w 0x5863b982e68273 0x8b44d282870cb6 0x4e40a383930002 0x1405581090252))) (q (q (w 0x1aac2588c58800b 0xcac0f882c3012a 0xb7c005802a8253 0x4140948833041a) (w 0x110417b82651afe 0x1445288a30a62 0x18ac08480ab0002 0x2c2015c0051146)) (q (w 0x157c54682eb0042 0x18bc116819b0146 0x1401580ab1152 0x1401580b2800b) (w 0x8617489a4800b 0x40a7822d05d6 0x142db80ab0212 0x4010822c8057)))) (q (q (q (w 0x1941a440218b6e 0x843ac874b0016 0x424055802b0446 0x28fa005c1c7000a) (w 0x20ca010c12b0632 0x140848145002a 0x400588a51146 0x18a444840058156)) (q (w 0x2ac2fe80050d7a 0x22dc2598238800b 0x65426b87628017 0x1241be80428057) (w 0x39540be82170596 0xbf41e64049818e 0x12dc18f80050056 0x17c4002800b05ce))) (q (q (w 0x2d5a005c0050016 0x71c005402b809e 0xbf41e4856c8017 0x71c00580d705ce) (w 0x375c0c5888880cb 0x2c0fa80d700ca 0x1d82032c00508be 0x2c31780dd00c6)) (q (w 0x143da80650c36 0x2ae538875280c7 0x3732063c7b50009 0x242416840dd84ba) (w 0x9b4082818d08ce 0x21cc10682a706e6 0x82431788b1106a 0x35c00084b50be2)))))) (q (q (q (q (q (w 0x2c00286a301ba 0x1943b9806300ca 0x80411881c08017 0x18e7d3813b0352) (w 0xbea032c5890381 0x11742f0844306c2 0x31ec03140dd842e 0xdec2ce84190bc6)) (q (w 0x3d6406e80ad1e96 0xaec1c98dd31182 0x11742c4802e80c7 0xbe25381cf014a) (w 0x6cc10080f900c9 0x129c0cb85dd0bca 0x12d4031839b0426 0x13c25b846311aa))) (q (q (w 0x5441d4063800a 0xb9c027876300c6 0xba031c0050016 0x71c031402f8412) (w 0x375c18f8d7c80c7 0x1422f84b700c6 0xbc16040638666 0x196c1758956805f)) (q (w 0x22d43ac887300cb 0x1cfc0328784814b 0x37612081c080cb 0x395422b85e505c2) (w 0x21dc0cd87508213 0xbc0e180648253 0x6dc1728838805f 0xbac0cd80f7134a)))) (q (q (q (w 0x3d8c14240658002 0xbc09480650eb6 0x4005800505ce 0x18840c1402f80c6) (w 0x89c12081ff0382 0x19615f82df041a 0x1d2a017c1c7005d 0x3d9a09cc2e5045a)) (q (w 0x4e609c855f0cca 0x8240ec811b173d 0x275c38a8a470a62 0x157c11687590eb6) (w 0x1ea082c1050002 0x4143b082eb01ee 0x1c342bb891d0dc6 0x4e40e4894d0656))) (q (q (w 0x1425a862f0726 0xbc30d80630016 0x4160a0800480f7 0x1ec08280151b99) (w 0x71c01780630016 0x1ee2af822c805f 0x78c11d86cf105d 0xa844448e2f0abe)) (q (w 0x4162fe845f03ea 0xa7c0209039105d 0x7d4150810501e2 0xbc3b985fd08be) (w 0x2e002800b00c6 0x20ea017c14d0ec5 0x112c46a4041805a 0x31c12282e680c7))))) (q (q (q (q (w 0x2c2db8667000a 0x1425b8b870c5e 0x22dc3ea88b8820b 0x41400a80408237) (w 0x22da082c00508be 0xccc08241398bd2 0xbac51c8256820b 0x43ac88b110e6)) (q (w 0x5060a2813c8277 0x12d44588e630275 0x75c4d9413b8002 0x1473185b70582) (w 0xb04000813d0016 0x414173800b0b6e 0x50409d413d818e 0x16dc00282e70582))) (q (q (w 0x4f408280010016 0x8ac127413b818e 0x19c0eb882d027b 0x1d6c09e883680cf) (w 0x403383931cc6 0x3dc032809080cf 0x19c14285b70582 0x41409d81c705ce)) (q (w 0x1d42032c0050016 0x35c3058163050e 0x398c143875a80cf 0xa1c0a740918002) (w 0x1ed4000809100ce 0x186c3328105000a 0x18bc00585b700ca 0x281c29485d28277)))) (q (q (q (w 0xafc3058279106e 0x12d4111809100ce 0x4ec0e380010b6e 0x18bc2db861b0cca) (w 0x14005810500ca 0x6147a78b2a80cb 0x7ac38682290dc6 0x2ac2288ced00fa)) (q (w 0x220c25a832b018e 0x398c078816301ae 0x4142fe81f50542 0x194002845f0016) (w 0x24600a882e80cf 0x117c08281f500ce 0x242033c065000a 0x7d415080671472))) (q (q (w 0x2c00284b508be 0x2e03281050bfa 0x2e00580650ee5 0xa94032c0690165) (w 0x1404288ab0cb6 0x2c454800b115a 0x16dc160806480cf 0x2c00288ad00ce)) (q (w 0x35400588a30be2 0xc245a340058016 0x3512032c0050017 0x197c217808101d2) (w 0x5c3bf406780ee 0x1e8c0de84ed1d2a 0x1aac03287591966 0x224c00285ff0e0a)))))))) (q (q (q (q (q (q (q (w 0x64406f4017916a 0x404033815d0992 0x5c29485470a5a 0x224c45a80050cbe) (w 0x2b643d140178a12 0xc546bc8759036a 0x197c00b88b712b6 0x5e0028893116a)) (q (w 0x2d1c00282371125 0x5c4588001116e 0x21540c84017916a 0xc6409882b501b6) (w 0x1432f862f05ba 0x3b40d6877e80cb 0x2d1c41a84ed054a 0x224c03287590cbe))) (q (q (w 0x22e40028017106a 0xb7c0b34065916a 0x20d403288b700cf 0x22e445a8005002e) (w 0x19681c8126802f 0xbac06b88350eb2 0x466488b105be 0x22e400b845f0236)) (q (w 0x5e45a800509da 0x143ac83150271 0x5a034c017116a 0x12c447440818bd2) (w 0x1dfc15c8c8e810b 0x5c0028069037a 0x1cc09040179126 0x1d62034c15502b6)))) (q (q (q (w 0x2460028661050e 0x1984276806502ad 0x24400088b1000a 0x22d400b8081116e) (w 0x5c15f8834802f 0x20445b80050cc2 0x2b840fc4017916a 0x49414d806582b2)) (q (w 0x17ac00b4081832a 0xc2418a8c008123 0xb9c04188d5000a 0x5c2f88017000a) (w 0x31e26680128157 0x28421a8acf0b01 0x31c3a081b90e2a 0x2ac3b087630cc2))) (q (q (w 0x286002809103ba 0x2ae220826b183d 0x8fc69d848b1849 0x13346de81cd10d2) (w 0x8dc42c40c78882 0x222a06ac4ed0646 0x17dc06dc4cd0026 0x6d406a84cd00ee)) (q (w 0x24419180a1002e 0x227203bc00509da 0x13b419180770186 0x310a03bc091000a) (w 0x14c10c866f03e2 0x1da029c2bb04f6 0x52203bc0170be2 0x235400b80a1863a))))) (q (q (q (q (w 0x30e03b80050122 0x26941c985f701c1 0x30c0a480010f72 0x24446a8005002e) (w 0x17c400b407780ee 0x1db416b40c380aa 0x37e07b815a81ab 0x122034c0f700d1)) (q (w 0x243c0c18cb5085e 0x65432f80e519a2 0x6bc3d5404981ee 0x3a603480e18f0e) (w 0x21e2076ca7100ed 0x197c072839d12ba 0x554062806e81cb 0x3dc0ad8cf301c6))) (q (q (w 0x4062f28268818b 0x3e410082510381 0x894080826c820b 0x1407280c08203) (w 0x24441d845f002e 0x3740fd40e580ee 0x39600a80e481bb 0x2632093c0051c72)) (q (w 0x1264804413b873a 0x49c0a4813d8cc2 0x50600280e5002e 0x3c602a813b01e1) (w 0x140a081270be2 0x39403b845f002e 0x3940338004802f 0x6bc3c24017802e)))) (q (q (q (w 0x24446a40e58f52 0x3140724091802e 0x24400b82eb0626 0x1c4c4e940e5800a) (w 0xcac16180d90d56 0x7c468083eb0222 0x82c6f384551072 0x12641ff82bf01ae)) (q (w 0x1dc32e8cc90032 0x140488001117e 0x30c00b80e50ec2 0x222203bc091000a) (w 0x5e00b807701da 0x41203bc1951245 0x3bc16c8c471702 0x5c2db807705e6))) (q (q (w 0xb9c00284a10426 0x246643801680ef 0xabc00b85b703d1 0x1de17380771246) (w 0x1dc3bf85eb0f0d 0x30e2fb82a080ef 0x6bc03b40d9916e 0x3961ce886e80ef)) (q (w 0x218203bc0770505 0x3e409040ed86fe 0x34462383031702 0x1dec10984a101de) (w 0x1bac04880b701da 0x1427680e3032a 0x1cfa07cc0170b6e 0x1407c8755011e)))))) (q (q (q (q (q (w 0x844069408f85ce 0x7c01182d90402 0xa3c0e980a90bca 0x7341c58cd301e6) (w 0x1bac04880b702ee 0x13b4040812510c2 0x248c00284cd002e 0xb9c002808f01ca)) (q (w 0xf5c21c401f80ee 0x13e40a98a8905b2 0x218425080ef04be 0x1dc426681ab024a) (w 0x1400f88310e96 0x1dc17380170b6e 0x140768688803f 0x126407b82f0811f))) (q (q (w 0x2440478134816f 0x5c07181950dd6 0x392047c92300ee 0x5ba005c0050016) (w 0x179405482010422 0x334c69b8d570046 0x4641c580f303a6 0x2c46080d502ee)) (q (w 0x49443086eb0122 0x13340b980170102 0x23c491800501ca 0x8d400f807705ce) (w 0x2b44021400b8666 0x4c408e82db01e6 0x7e16e862f0256 0x7c0ee800b1746)))) (q (q (q (w 0x22c2005c9230016 0x17c400fc8350122 0x20c051800103ae 0x2c1168529000a) (w 0x33406f877280ef 0x28c1168077134a 0x5c2db808305d6 0x1de002800b0002)) (q (w 0x1d643a5814f0141 0x2c000801700ee 0x40104077800a 0x26ac17282df041a) (w 0x1dc16f8cc900aa 0x1400585fd03ba 0x1db407981fc8017 0x2d1a010c29b00ca))) (q (q (w 0x2d1a032c00500a2 0x22e40328b530076 0x17ac00b85b7106a 0x264123403b8016) (w 0xc6c02182330382 0x196068816b13da 0x22dc00280511801 0x219a040c03b00ef)) (q (w 0x5c41d832b0216 0x1eac01b82c88107 0x18bc0e287390106 0x13b419181470b6e) (w 0x300201bc017000a 0x22dc0da87ab018e 0x20401b88c1000a 0x1eaa01bc03b0016))))) (q (q (q (q (w 0x1406380ab010a 0x192040c83b028e 0xc1c16484cd0942 0x7143d387ab0e72) (w 0x51c2db8005036a 0x1bac04888c10656 0x14c50a4065802e 0x2a7c193888b03de)) (q (w 0x1a5437981070102 0x1ac447c8917058e 0x17c03286ad0d5e 0x244460807710f2) (w 0xdc375827905e6 0x22dc41d83230656 0x5c00284ed0076 0x17a401bc00b028e))) (q (q (w 0x14e5ca888a8077 0x5401b803b1785 0x20bc04882a0806f 0x7c028803b8bee) (w 0x1ee415f8529134a 0x16dc02a865d063a 0x142fe8001002e 0xae4522800a803f)) (q (w 0xdc00f85f1000a 0x2e01b801f0ee6 0x5c41a83b71161 0x224c05788ce803f) (w 0x2c44985f10016 0xde2f5811a8017 0x17a42fe800b08be 0x22dc000801e80bf)))) (q (q (q (w 0x1c9c3bf401f80be 0x1406b806b00d2 0x1d62032c05f116e 0x1c4c3558065184e) (w 0xcac458801f11fe 0x5c45b88350002 0x1d8a032c05f0016 0x1d8a034c0d7032a)) (q (w 0x1a466482fd01d2 0xb22035c00500be 0x20ec1ce887905c6 0x2c22f85b701ae) (w 0x51c002801700be 0xbf4164407780d6 0x51c03b80819992 0x1ae02f800500d6))) (q (q (w 0x1de19185f100c9 0x17c00284ed00d6 0x20e2f8832280d7 0xb3c17180b701c1) (w 0x16dc41d8763073a 0x1402f800b08be 0x53c1114085802e 0x23e00b800105d6)) (q (w 0x17c27680850105 0x20a042c00500ca 0x13b4042808f1992 0x194035800500be) (w 0x69c09f804a80cb 0xeac11884011eda 0x36c427b824b0742 0x3d6c04383610c06))))))) (q (q (q (w 0x8fc1ff83eb1a36 0x400c865d0416 0x117c00b85b705e6 0x20400284990016) (w 0x51c035800500be 0x13b402f807700ca 0x17c029404b800a 0x197412d40538096)) (q (w 0x14276832301e2 0x35c02f800b08be 0x1602580530ee6 0x1400f85430075) (w 0x5402f80170096 0x22dc44b80b8800b 0xd43b3400b800a 0x65403480178eaa))) (q (q (w 0x4bc46e401f800a 0xee00281dd11aa 0xcba025c00b0bd6 0x65402482fd13ba) (w 0x117c017804f00c6 0x12600282e70096 0xaa2025c5eb0015 0x18340c085e70502)) (q (w 0x23743b18441001a 0x140c00f804b03ba 0xcba006c0050a12 0x13c029c7ab0376) (w 0x23747f48005001a 0x34017804f08c6 0x113c17380490b6e 0xd800a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(2,127),(3,1148557009375387838),(4,14631420108),(5,2031716),(6,74961259840719326858772504),(7,515045625780870991603714556036),(8,7010591510958326538280),(9,1121528813467713751),(10,183),(11,684616420713742360),(12,9335174029560744943764),(13,1153061709319905485),(14,124523196671875395038265349),(15,101710597259288),(16,9150553435645160652840),(21,14295179351),(22,963870384137904182),(23,1116976278793805848),(25,139649050722388),(26,17114521721),(27,136353804157049),(29,76473708635018554082246680),(31,1134976383652405334),(32,1117010367546884150),(33,9798992004),(34,1008875593884500054),(35,2843659471274944350673458176536668969685418129),(37,2031737),(39,139102516093015),(40,123709488275657),(41,9150593953746343886872),(42,138555177050236),(43,139654620758141),(44,110510717607976),(45,1148557008301646037),(46,31133418915280304348667921),(48,77077913290430280233066641),(49,1117024657305632855),(51,136905372737719),(52,101712878960664),(55,959376681725902980),(56,628943060570866151695617171481),(57,84121834528808),(58,123153423269975),(60,132506252427473),(61,136905372541081),(62,110511187370024),(63,123159530078233),(67,123709689569481),(70,7674768869355418689672),(73,136349643218968),(74,549710364953614070321619853353),(75,22655962908372416298822132555103914937678958092329),(77,472950223541218124266982146088),(78,117110337732755),(81,16912687228),(82,9335173959183611002904),(83,1148554810285105371),(86,139103053717710),(88,623997043697243931566235254940),(89,15033663640),(90,9408979006509391487073),(92,69277353541718),(93,5172631008058362095565158887915668),(96,138555109081189),(97,116556286443621),(98,117110337691801),(100,1080933187922559062),(101,9408979020254428274903),(102,1049439878515859496),(103,72845824353546634821509256),(107,16711622696),(108,136353669906534),(109,72846082635005055862767700),(110,828760197904236585),(111,117110337642632),(113,110513267925145),(114,9335065928874358128695),(115,15033679897),(117,118211795673128),(122,1153054010859233439),(123,14295441557),(125,9335016381576574042184),(126,8892267494514810273925),(127,959367887646138408),(128,8117526769116344860829),(129,9408965510005503017137),(132,66498779297104695317921833),(134,76776087826070365851861016),(135,633900564638729781968841916441),(138,255046177048793809618980880415),(141,136353804157028),(143,9372067518251275124808),(144,87421443301508),(145,122112945239815046927032358),(148,9335174007562927931416),(150,968391028544610436),(153,77078208559968936361394324),(154,14362001432),(155,716152614832693380),(156,16644022372),(158,9335174030110500757704),(161,8456708182),(165,1148550411231862985),(175,11611185192),(176,16913170456),(178,968391030222348441),(182,532378598022481770166770237481),(184,9408924972110761418792),(186,128108608430120),(188,64382900799801523545735313),(189,529902417261743879431704092697),(191,1148550411231862992),(195,1148550411231862929),(196,12416639016),(199,127005875298344),(201,100616522227752),(202,12416393256),(204,16912449632),(206,1148555906038071444),(207,117110270623897),(208,614082944396136117078457655321),(212,819750800901324841),(216,626470203323745137077040980009),(223,7933045818128042442884),(229,797231701709414441),(232,9335016388725480300641),(234,117110606323865),(237,9335174029560744943817),(238,117655797940248),(239,77077913267912282096148616),(240,138000320405637),(242,11611185285),(243,77076658781231627703132293),(246,1148538315798208669),(249,1143996227424780312),(250,136903559970901),(251,103366442500260),(253,101167016476820),(257,9445854494003337691177),(258,100615582834820),(259,103366442385556),(260,14295474325),(261,12685090965),(262,1499315),(263,12416606357),(266,77078208487904742300680288),(269,1080948033208582228),(270,103366442541220),(271,76170813097362880814325801),(272,1121512867863625752),(274,12685000861),(278,16712007833),(279,1135044010396155976),(284,16912424984),(286,117112082825369),(287,14295408774),(289,9445881522745175900343),(292,101167016386693),(294,846777895284154408),(300,1148536116775346377),(304,140204713058477),(305,1148557009375387807),(306,121510330744989),(307,1153054010859249877),(310,959367887646474397),(311,1153061707440627913),(312,1148541615004664012),(313,110513267875973),(314,123159664394264),(315,120960709206173),(319,77380661330763833568460990),(323,17181909145),(325,1148557009375576279),(326,117108324352147),(328,140204578291884),(329,118211795820677),(330,120960709206169),(332,9408924942419518267537),(334,140200551833772),(336,116556286443604),(337,123709756711065),(338,140754468642973),(340,9445881522747390451870),(341,9408979020803647176863),(342,1148557007965626521),(344,9408979020803848446135),(345,140204712829085),(347,140204713124023),(350,9408979020803848446100),(351,17181909175),(352,139104328786077),(354,959382182773858436),(356,136349912072312),(358,101167351906452),(359,1013419875374792728),(366,12416639129),(367,16711622839),(368,116010826104980),(371,16912449560),(373,16711622809),(374,9335011878529253220505),(377,1116994424628510761),(378,1013427027905683609),(380,140200551743647),(382,139102516609181),(383,131949516423255),(386,132503634845841),(388,1139534415213011097),(389,140204444491929),(390,9445881516149850865823),(391,123709353599123),(394,136905372737689),(395,140204444623001),(398,139104932864040),(401,138546787582048),(402,9445881516149313994911),(404,1117015861346697302),(406,1013427027905683604),(407,1117015861346697240),(408,594281344856536910495453610119),(409,2031741),(416,105015575683230),(421,548888),(429,16107151472),(436,112163609419908),(443,71939646596776408280121521),(455,963883583378350214),(459,1148544363515273416),(461,136349911810145),(462,1139534415144755255),(486,9335169511113079136343),(487,15033409632),(541,10604224542),(550,75566202636138020875944085),(571,138555177042016),(641,1884387),(654,122060220833990),(677,16107118704),(713,138554371571884),(736,631421963886715028350084219000),(738,8781690626611434561671),(826,1823994134176776196),(827,1148554808405721172),(845,3547433),(848,7674561691126296838279),(853,3547447),(861,5172633494215048101902095211765894),(864,1148550411231764639),(932,1148557009375387855),(951,77682376290318932411252872),(953,1736829),(988,139104932921569),(993,1130524467044843668),(1037,1148557009375371469),(1127,136353803968598),(1129,120410818715796),(1152,1153061708313116883),(1181,140204713124072),(1201,138555176222816),(1224,1148557009912398008),(1228,3383655),(1232,1148557008301629628),(1234,1080992019110232105),(1237,10201571352),(1242,13422796872),(1253,16912678936),(1267,9408974517204690936015),(1281,1139534965237276850),(1294,8117526769664288407665),(1302,1157565308677881968),(1304,17046683733),(1323,1148548761561579679),(1324,1148548761762881695),(1325,1396163716931960863),(1331,139104932995273),(1341,1148554810352017592),(1342,1126024165952250003),(1362,8892267488468435869832),(1368,963857191877664901),(1369,1148550411231813822),(1390,905324690708570245),(1438,9445872508401511735444),(1443,1736825),(1445,138551887863880),(1451,2064505),(1475,16644735060),(1483,2031828),(1484,959382182773956756),(1489,14362288214),(1502,16913170516),(1505,16644022392),(1524,1396146123605008409),(1525,76170591758968490734878868),(1527,8560329696078257004680),(1534,1148548762098712766),(1544,959382182773817476),(1546,8892262976071775912072),(1547,138552693006420),(1554,8043739798320541401236),(1558,1139547059529613432),(1562,140204444623080),(1574,17046683773),(1581,15436062822),(1636,139104932864184),(1637,140204444491960),(1656,1013431976244936861),(1662,990912328840544404),(1671,1148554806526181472),(1703,1148522920622260345),(1705,9445881521099398504670),(1706,1148536116774953113),(1729,140204444623049),(1739,140204713124024),(1756,9408965504507206557855),(1770,3800421132487614603286),(1810,1022438075987951764),(1908,11474370266437979136041),(1928,15033172053),(1991,15033630805),(2024,136354475212825),(2038,136350046027801),(2039,139653010145305),(2060,108202661339699891323461673),(2061,15033376864),(2063,17046683769),(2076,3800421132487614603289),(2090,10201538584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751469 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1d8a00bc005002d 0x7c02581dd02ca 0xbc0ca80c4803f 0x2e1a006c00d003e) (w 0x345cb401f8bee 0x241548a02801b 0x19443a4801b0c86 0xaaa003c28b000e)) (q (w 0xc94056800909b2 0x6e40d865104c2 0x3402d81c70651 0x12c46e889d11b6) (w 0x126005801f000a 0x32003c263000d 0x194c137405f838e 0x237402f88ab00cb))) (q (q (w 0x236c024845f185a 0x3f4202fc0050096 0x117c02f8879073a 0x12c41d88db0092) (w 0x99413b400d801a 0x2c2f8800c8093 0x10c0ce8a7c8017 0x2c0758036801b)) (q (w 0x83419d80108097 0x8fc00640118312 0x2d1c2f4804a801b 0x57c04d821c8097) (w 0xb541688039053a 0x3fc136800d0326 0x360088189041a 0x140c00588dd003e)))) (q (q (q (w 0x1402588b70a12 0x46002901e8017 0x2fba00fc0050285 0x7a025c009010e) (w 0x1ae5a3805f8056 0xcb402c83311439 0x824187849b11a6 0x2274034802080b3)) (q (w 0x122010c06b0ec6 0xacc46e404984b2 0x22dc060800500d6 0x2c03580d900d6) (w 0x1ac01081470592 0x22dc17e80c08043 0x1ac1cd806b00d2 0x1ac00588b70186))) (q (q (w 0xcb40254069838e 0xa8c07b817500fa 0x21e41ce80c08097 0x22dc3b1804b00ef) (w 0x117c00588c11076 0x1ac03488ab0042 0x23040b88fec8097 0x1a445588dd0016)) (q (w 0x1f6002804b00d6 0x23040ba80590591 0x51c03488ab0016 0x1ac03e88d50096) (w 0x22ac010845f00ee 0x1ac45b883b00d2 0x1ac45b800b0186 0x23140068b468043))))) (q (q (q (q (w 0x8fa006c0050a06 0x7dc0fd809b0072 0x445a38d4f02be 0x340c782d505a2) (w 0x840c4820d0016 0x1cc04d824c801b 0x30a025c189040a 0x26a02cc8b701d6)) (q (w 0x2740fb80430072 0x2ac40618189041a 0xcf40af804b00b2 0x63c16a82d1053a) (w 0x3445b88dd1182 0x2c010820d0312 0x14518400b800a 0x37c2fb888e801b))) (q (q (w 0x2c06b822d019a 0x8600287671176 0x37a01cc0cd0459 0xb9a025c00b01ae) (w 0x365c0b040598be2 0x12c005802101ae 0x1a63b981f48097 0x2c06b80390095)) (q (w 0x2c06b8d968073 0x2fac0f38c248097 0xe5c05d8b991822 0x17f400081dd0882) (w 0x12c4e5406b8ea6 0x2ca010c0210072 0x35c46f8cc905fa 0x1401081470016)))) (q (q (q (w 0x1444788bb0be2 0x12e0028c4c8073 0x343c010c1c70041 0x1ce00580d70072) (w 0xe40108ccb079d 0xe6039800b01ae 0x2c4b1831d1e21 0xe42f980210072)) (q (w 0x862f588dc8017 0x1d9c43e88d900f6 0x46a01cc0051176 0xb9c05288b7006a) (w 0xa54031889a80e7 0xa9425382f30ca2 0xea031c00b05fa 0x233a01dc45f006a))) (q (q (w 0xb9c01d832f079a 0x1cc1738063000a 0xa1c3b0403b8072 0xb9c516812914ce) (w 0x29ea01dc0390076 0x2e1c43688890442 0x1ce00b876280c7 0xe403183330075)) (q (w 0x1d4418b887680ef 0x35540b681be80fb 0x2c22080490526 0x1f46c1835a8103) (w 0xe4031803b00ee 0x4ac139886e8077 0x3dc16e82cd01ba 0x1ce039800b041a)))))) (q (q (q (q (q (w 0x3dc16e824901b9 0xe4031803b041a 0xac3b140778016 0xec031807300ee) (w 0x2b7406e40738072 0x157c3b0821b043e 0xb7c15b860900fa 0xec10680730002)) (q (w 0xe6005803900c6 0x1ec450802b11b9 0x1d9c43e88d900a2 0x33c201dc0050072) (w 0xa8c17a808704e2 0x1de03c817e80e7 0x1ce151807310ee 0x101203cc0350269))) (q (q (w 0x164c1d085d50396 0x279c4808341047a 0x61c3608ab30b42 0x2426780870cb2) (w 0x1ee00582a305ea 0x1e601d802b00f1 0x1ee07b82bd00f5 0x279c03d8555043d)) (q (w 0x2418588d5057a 0x1cc03c82cf05ea 0xec01c80f70546 0x360c04940398016) (w 0xe43a887590ec2 0x18c44740398076 0xe60e380050072 0x2364008811f11b9)))) (q (q (q (w 0x406a01dc0050072 0x360c45440638072 0xec03180391156 0xa6406781de80c7) (w 0xe4438407383da 0x52c01d403980c6 0x195c13740638072 0x18c2a588d500f3)) (q (w 0x2d2a031c0390076 0x8ba03dc03501f6 0x21dc03d8879027a 0xe603180390076) (w 0x223c4368d831111 0xe60028039170e 0x1cf201dc22502f1 0x7240128029017e))) (q (q (w 0x8f416285cb0b9a 0xbac11682e1050e 0x1d9c0f9801111ba 0x1445780330726) (w 0xe400288af038e 0xa601a8ba2804b 0x1bc608803d0b89 0x38940818376807b)) (q (w 0x2641ee80bd0f86 0x10b42cd80f70d42 0xc141ee80be80c7 0x1114146816908b6) (w 0x4840a880630086 0xa32031c42d01ee 0x2fc021830502d2 0x10b403183e10d42))))) (q (q (q (q (w 0x4842cd8a570012 0xa24216808c8087 0xa3409b81a480c7 0x2426c8cfd08f6) (w 0x10c17c806306d2 0x3a021c12101ee 0xf402183b90842 0xc2007c59b01ee)) (q (w 0x1492018c3670116 0xc140d480890ede 0x29646dc8d5305f2 0x2426c861314ae) (w 0x2c001859b071e 0x27c52c80fc8013 0xc4004842109c2 0x166c07b800f00da))) (q (q (w 0xa4408185248063 0x10b455280bf0352 0xc2cd838f0012 0x79460a800b05f2) (w 0xc40078023004e 0x9401580288013 0x8e32882a4801f 0x9e002831700a5)) (q (w 0x4540ee800700b1 0x4281875b03e2 0x1d5c3a587410ec6 0x1e00580270eb2) (w 0xc5c39c81c9065d 0x1472013c00500c2 0x137c0f080030d76 0x1ac186812d186a)))) (q (q (q (w 0x1954104801b03ba 0x48c10c40038ec6 0x1a6c00e8675009a 0x45c08980730d56) (w 0x375438a86e91332 0xc02e901906e6 0x1524000875b03e2 0x1d743ab874b0ec6)) (q (w 0xd2c1c980270eb2 0x2439c40038016 0x77404b81c91182 0xc5c6aa832f1076) (w 0x26002800b0726 0x26aa00ec4df0161 0x6c17380030012 0x9401c800f000e))) (q (q (w 0x1e32882428007 0x415416e81d516ae 0x9e02c88b68013 0xb740ea8317000e) (w 0xa632a82be800f 0xc00480070ec6 0x6c5ab4003804a 0x11dc455400781ce)) (q (w 0xc0038023038e 0x39c0014009804a 0x229481c88908047 0x20cc4558001003a) (w 0x24011801b038e 0x9401c8393000e 0x22aa003c00b0006 0x1c00781c70052))))))) (q (q (q (q (q (q (w 0x1d4a001c0250006 0x144478b87062e 0xe0018881038e 0x1e11680011349) (w 0x1d84064800991aa 0xea007c0050016 0x3a00dc5a70b52 0xc01c839305fe)) (q (w 0xe41c987610012 0x22a40e3800b0006 0xc5401040038006 0xc00288bb0ece) (w 0x7c13381dc8013 0xc2c3a9400f8cb2 0x13c11c401d970e 0xa8c03b401f801e))) (q (q (w 0x296c07a87408047 0x7c480c86e90d56 0x1d2c3b180010eb6 0x3c00f80230eb2) (w 0xe40048659003a 0x1d9a004c00b0006 0x144478033033e 0xb9c01189aa801f)) (q (w 0x24007801d0562 0x99c45040098006 0x2374000866100e2 0x2c1c9883f0022) (w 0x19c46e400f800a 0xe4447800f0022 0x3e00280090006 0x1e7a00fc65904cd)))) (q (q (q (w 0x7c32c81b501ea 0x3fb40008c5a8047 0xc8c07a800b2072 0x9632c84ed073a) (w 0x8c012810f1075 0x7e32c805f003e 0x24045f485951dd1 0xc8406d80950f3a)) (q (w 0x14bc0f884cb04fe 0x220c417817b0002 0x7c5c38b470542 0x196400480390726) (w 0x540058003001e 0x3e19f8bfc8013 0x2c00086570405 0x235401580c8803f))) (q (q (w 0xe4c46c8889003e 0x1400180390012 0xa1c310810c8007 0x7cc1758109040e) (w 0xcc00185b70ece 0x23740e3800b000a 0x1443e88af0022 0x12404080b28013)) (q (w 0x1d4400388788047 0x16dc01180078016 0x1eac176839a8047 0x9613a80270376) (w 0xb9c07181bb0875 0x9414382eb0c9e 0xb04059402584ea 0x16dc01289ab05ce))))) (q (q (q (q (w 0x16dc02f80070046 0x2d5a003c0090006 0x8e0a3803503a2 0x1401180750089) (w 0x960e380068047 0x2e1c44782210ced 0x5a003c005000e 0x194c0278b3d01ee)) (q (w 0x1c00185b716ae 0x6402c40178022 0x16dc45d81f311ba 0xba00cc0050006) (w 0x2cf407b820b1992 0x9e17386531342 0x9c4d5830b1785 0xb3c02881dd0032))) (q (q (w 0xc2db8007002e 0x5c00e888e802f 0x112003c005000e 0x1c0158005038e) (w 0x660e38006802f 0x6445582150165 0x1c0048017028e 0x2401283ce8013)) (q (w 0x5e02880368013 0x13b446e80650645 0x15200cc017000a 0x662db801903b6) (w 0x21e402d804f01c9 0x21f400f887b105a 0x6600285b70032 0x90a00bc0170011)))) (q (q (q (w 0x170432989a10416 0x1427688dd0646 0x640a385b7002e 0x5e00180070012) (w 0x7602a82df1991 0x21ec43c805b01f5 0x6400e801710fa 0x5e00280090006)) (q (w 0x1e402540198666 0x26d400b80090032 0x1c03f8009802e 0x32c306844c802f) (w 0x332c1078c170a06 0x400b8133014e 0x2e1c447888310da 0x16dc00381470012))) (q (q (w 0x2372003c0050006 0x22da004c0050022 0x6c2008c0050172 0x227200bc00b006a) (w 0xb9c00b8763016a 0x129c15640178b6e 0x5c027802f0736 0xe4c001832f0012)) (q (w 0x2600282e7000e 0x24ec002822d0ecd 0xb9c0048001134a 0x1c1c980030b6e) (w 0x147f740098016 0x5c0118fd0802f 0x71c49d88ac8033 0x6400089a5002e)))))) (q (q (q (q (w 0xe4c00185b70012 0xccc004c00b000e 0x269411689aa802f 0xe4c2db80170002) (w 0x2c0018009000e 0x5c0e383ce802f 0x26445de40098012 0x220444781c70442)) (q (w 0x245c38001134a 0xc2db80070726 0x2282004c0050016 0x5e00287670612) (w 0x5a00cc39d0081 0xb9c00c845f00b6 0x140108010802f 0x462f88010803b))) (q (q (w 0x245c38139002d 0x3c0804021800e 0x3e269849b008e 0x1c00b85f10041) (w 0xfa00bcb870012 0x1401a802d073a 0x236c02d889c8043 0x3a00ec01d0042)) (q (w 0x640cc400f8036 0x66276801d08be 0x1402b40118022 0x1ce4104800e8037) (w 0x6f40e287ab0f0e 0x20ec0d081b51182 0x4422f801b0bd2 0x5c0a382f30032)))) (q (q (q (w 0x2e1c00480070726 0x258a007c0150016 0x3132008c4ed0f72 0x44d28011003e) (w 0xc00580050b6e 0x3c00480070726 0xa002c44f0007 0x145cb4007801a)) (q (w 0x2e2f980028013 0x241758d970146 0x3e3c001400d800e 0x132c009400d801a) (w 0x3e0048007001a 0x3c065800b00a9 0x24003800d0002 0x14001800900d2))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h64 h108 h114 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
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
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751469 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u101 Z1999 101),Z3096⟩,⟨⟨Z191,Z4115,Z191,Z191⟩,Z1215,(R u101 Z2317 101),Z3339⟩,⟨Z506,(R u85 Z1487 85),(R (R Z2487 u80 80) u108 108),Z3862⟩,⟨Z715,Z1800,Z2765,Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4046,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,Z2047,Z3200⟩,⟨⟨Z336,Z4132,Z336,Z336⟩,Z1282,Z2371,Z3525⟩,⟨Z543,Z1553,(R Z2642 u123 123),Z3901⟩,⟨Z770,Z1847,Z2840,Z3972⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3247⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2401,Z3660⟩,⟨Z562,(R Z1600 u96 96),Z2659,Z3919⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 Z1894 101),Z2886,Z3992⟩⟩,⟨⟨⟨Z172,Z4097,Z172,Z172⟩,(R u85 Z1158 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3307⟩,⟨Z486,Z1428,Z2428,Z3784⟩,⟨Z648,Z1749,Z2691,Z3936⟩,⟨Z920,(R u101 Z1940 101),(R u121 Z2942 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,Z2017,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z285,Z4120,Z285,Z285⟩,Z1224,Z2329,Z3424⟩,⟨Z516,(R u32 Z1512 32),Z2594,Z3880⟩,⟨(R Z719 u80 80),Z1810,Z2794,Z3959⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4051,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1039,Z2051,(R Z3207 u122 122)⟩,⟨⟨(R Z349 u69 69),Z4137,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1325,Z2375,Z3578⟩,⟨Z547,(R u32 Z1559 32),Z2647,Z3906⟩,⟨(R Z774 u80 80),Z1857,Z2850,Z3977⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u121 Z2106 121),(R Z3260 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1372,Z2413,Z3680⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2663,Z3923⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1901 101),Z2897,Z3996⟩⟩,⟨⟨⟨Z176,Z4101,Z176,Z176⟩,(R u85 Z1168 85),(R (R Z2196 u41 41) u59 59),(R Z3316 u96 96)⟩,⟨Z492,Z1435,Z2432,Z3792⟩,⟨Z656,(R Z1761 u114 114),(R Z2695 u114 114),Z3940⟩,⟨(R Z934 u114 114),(R u37 Z1960 37),(R u58 (R u57 Z2947 57) 58),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,Z2030,(R u121 Z3138 121)⟩,⟨⟨Z289,Z4124,Z289,Z289⟩,(R Z1233 u96 96),Z2361,Z3505⟩,⟨Z522,Z1533,(R (R Z2618 u49 49) u59 59),Z3885⟩,⟨Z724,Z1814,Z2803,Z3963⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,(R u85 Z1060 85),Z2055,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z392,(R Z4141 u114 114),Z392,Z392⟩,(R Z1336 u122 122),Z2382,Z3617⟩,⟨Z554,Z1572,Z2651,(R Z3910 u114 114)⟩,⟨(R u16 Z781 16),(R Z1868 u108 108),Z2855,Z3981⟩⟩,⟨⟨⟨Z151,(R Z4087 u114 114),Z151,Z151⟩,(R u85 Z1108 85),Z2148,Z3292⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1389 u123 123),Z2417,Z3721⟩,⟨(R Z612 u80 80),(R u101 (R u65 Z1692 65) 101),Z2667,Z3928⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z2907,Z4000⟩⟩,⟨⟨⟨Z180,Z4105,Z180,Z180⟩,Z1180,(R (R Z2220 u108 108) u123 123),Z3321⟩,⟨Z498,(R Z1442 u96 96),Z2464,Z3828⟩,⟨(R Z670 u69 69),Z1770,(R u37 (R u21 Z2710 21) 37),Z3945⟩,⟨Z945,(R u101 Z1985 101),(R u58 (R u57 Z2951 57) 58),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1014 u28 28),Z2043,Z3155⟩,⟨⟨Z331,Z4128,Z331,Z331⟩,(R u121 Z1271 121),Z2367,Z3514⟩,⟨Z534,Z1545,Z2630,Z3897⟩,⟨Z765,(R Z1842 u44 44),Z2814,Z3968⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),Z2060,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z402,(R Z4146 u114 114),Z402,Z402⟩,(R Z1340 u122 122),Z2390,Z3652⟩,⟨Z558,Z1596,Z2655,Z3915⟩,⟨(R u32 (R u16 Z785 16) 32),(R u101 Z1889 101),(R Z2880 u64 64),Z3985⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,(R u85 Z1112 85),(R (R Z2167 u108 108) u122 122),Z3298⟩,⟨⟨Z472,Z4164,Z472,Z472⟩,(R Z1393 u123 123),Z2424,Z3760⟩,⟨(R (R Z616 u80 80) u108 108),Z1712,Z2681,(R Z3932 u114 114)⟩,⟨Z883,(R u101 Z1936 101),Z2911,Z4004⟩⟩,⟨⟨⟨Z184,Z4111,Z184,Z184⟩,(R u32 Z1200 32),(R u101 Z2310 101),Z3328⟩,⟨Z502,(R u85 Z1478 85),(R (R Z2483 u80 80) u108 108),Z3854⟩,⟨Z705,Z1796,(R u101 (R u85 Z2745 85) 101),Z3950⟩,⟨Z967,(R u101 Z1995 101),(R u58 (R u57 Z2955 57) 58),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u101 Z2000 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z192,(R Z4116 u114 114),Z192,Z192⟩,Z1218,(R u101 Z2320 101),Z3341⟩,⟨Z507,(R u85 Z1488 85),(R Z2537 u114 114),Z3863⟩,⟨Z716,Z1801,Z2766,Z3956⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4047,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1031,Z2048,Z3204⟩,⟨⟨Z343,(R Z4133 u114 114),Z343,Z343⟩,Z1288,Z2372,Z3572⟩,⟨Z544,(R u32 Z1554 32),(R Z2644 u123 123),Z3902⟩,⟨(R Z771 u80 80),Z1848,Z2841,(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u121 Z2096 121),Z3257⟩,⟨⟨(R u1 Z408 1),Z4152,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1366 u28 28) u59 59),Z2409,Z3663⟩,⟨Z563,(R Z1601 u96 96),Z2660,Z3920⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1895 101),Z2892,Z3993⟩⟩,⟨⟨⟨Z173,Z4098,Z173,Z173⟩,(R u85 Z1159 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3312 u96 96)⟩,⟨Z488,Z1429,Z2429,Z3787⟩,⟨Z650,Z1751,Z2692,Z3937⟩,⟨Z923,(R u101 Z1941 101),(R u121 Z2943 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z2023,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z286,Z4121,Z286,Z286⟩,Z1227,Z2356,Z3432⟩,⟨Z518,(R u32 Z1513 32),Z2613,Z3881⟩,⟨(R Z720 u80 80),Z1811,Z2795,Z3960⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1040,Z2052,(R Z3209 u122 122)⟩,⟨⟨(R Z352 u69 69),Z4138,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1326,Z2376,Z3579⟩,⟨Z548,(R u32 Z1560 32),Z2648,Z3907⟩,⟨(R Z775 u80 80),Z1860,Z2851,Z3978⟩⟩,⟨⟨⟨Z139,Z4084,Z139,Z139⟩,(R u85 Z1105 85),(R u121 Z2109 121),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1373,Z2414,Z3690⟩,⟨Z594,Z1659,Z2664,Z3924⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z2902,Z3997⟩⟩,⟨⟨⟨Z177,Z4102,Z177,Z177⟩,(R u85 Z1169 85),Z2209,Z3317⟩,⟨Z495,Z1436,Z2433,Z3816⟩,⟨(R Z665 u69 69),(R Z1762 u114 114),(R Z2696 u114 114),Z3942⟩,⟨Z936,(R u37 Z1961 37),(R u58 (R u57 Z2948 57) 58),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,Z2031,(R u121 Z3143 121)⟩,⟨⟨Z291,(R Z4125 u114 114),Z291,Z291⟩,(R Z1234 u96 96),Z2362,Z3508⟩,⟨Z528,Z1536,(R Z2619 u59 59),Z3886⟩,⟨Z761,Z1818,(R Z2804 u114 114),Z3964⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,(R u85 Z1061 85),Z2056,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z395,(R Z4143 u114 114),Z395,Z395⟩,(R Z1337 u122 122),Z2385,Z3619⟩,⟨Z555,Z1591,Z2652,Z3911⟩,⟨(R u16 Z782 16),(R Z1869 u108 108),Z2856,Z3982⟩⟩,⟨⟨⟨Z155,(R Z4088 u114 114),Z155,Z155⟩,(R u85 Z1109 85),Z2161,Z3293⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1390 u123 123),Z2418,Z3722⟩,⟨(R (R Z613 u80 80) u108 108),(R u101 (R u65 Z1698 65) 101),Z2678,Z3929⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z2908,(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z181,(R Z4106 u114 114),Z181,Z181⟩,Z1182,(R (R Z2221 u108 108) u123 123),Z3323⟩,⟨Z499,(R Z1445 u96 96),Z2469,Z3829⟩,⟨Z671,Z1773,(R u37 (R u21 Z2716 21) 37),Z3947⟩,⟨Z946,(R u101 Z1986 101),(R u58 (R u57 Z2952 57) 58),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4042 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1015 u28 28),Z2044,Z3158⟩,⟨⟨Z333,Z4129,Z333,Z333⟩,(R u121 Z1274 121),Z2368,Z3515⟩,⟨Z539,Z1546,Z2636,Z3898⟩,⟨Z767,(R Z1843 u44 44),Z2837,Z3969⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),Z2061,Z3239⟩,⟨⟨(R Z403 u80 80),(R Z4147 u114 114),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1341,Z2392,Z3654⟩,⟨Z559,Z1597,Z2656,Z3916⟩,⟨(R u32 (R u16 Z787 16) 32),(R u101 Z1890 101),(R Z2881 u64 64),Z3986⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,(R u21 Z1142 21),(R Z2168 u122 122),Z3301⟩,⟨⟨Z475,Z4165,Z475,Z475⟩,Z1422,Z2425,Z3763⟩,⟨(R (R Z617 u80 80) u108 108),Z1726,Z2682,Z3933⟩,⟨Z896,(R u101 Z1937 101),(R u121 Z2939 121),Z4006⟩⟩,⟨⟨⟨Z185,Z4112,Z185,Z185⟩,Z1201,(R u101 Z2311 101),Z3333⟩,⟨Z503,(R u85 Z1481 85),(R (R Z2484 u80 80) u108 108),Z3858⟩,⟨Z706,Z1797,(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨Z968,(R u101 Z1996 101),(R u58 (R u57 Z2956 57) 58),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,Z2009,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z193,Z4117,Z193,Z193⟩,Z1220,(R u101 Z2322 101),Z3412⟩,⟨Z512,Z1496,Z2560,Z3864⟩,⟨Z717,Z1808,Z2778,Z3957⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,Z2049,(R Z3205 u122 122)⟩,⟨⟨Z344,Z4134,Z344,Z344⟩,(R u58 Z1306 58),Z2373,Z3575⟩,⟨Z545,(R u32 Z1557 32),(R Z2645 u123 123),Z3904⟩,⟨(R Z772 u80 80),Z1851,Z2842,Z3974⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u121 Z2100 121),(R Z3258 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1368,Z2411,Z3668⟩,⟨Z564,(R Z1603 u96 96),Z2661,Z3921⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1896 101),Z2894,Z3994⟩⟩,⟨⟨⟨Z174,Z4099,Z174,Z174⟩,(R u85 Z1166 85),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3314 u96 96)⟩,⟨Z489,Z1430,Z2430,Z3789⟩,⟨Z651,Z1753,Z2693,Z3938⟩,⟨Z926,Z1957,(R u121 Z2944 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,Z2028,(R u121 Z3132 121)⟩,⟨⟨Z287,Z4122,Z287,Z287⟩,(R Z1229 u96 96),Z2358,Z3434⟩,⟨Z519,(R u32 Z1516 32),(R (R Z2615 u49 49) u59 59),Z3883⟩,⟨(R Z721 u80 80),Z1812,Z2799,Z3961⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4053,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1041,Z2053,(R Z3210 u122 122)⟩,⟨⟨(R u16 Z371 16),Z4139,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1328,Z2379,Z3614⟩,⟨Z550,(R u32 Z1562 32),Z2649,Z3908⟩,⟨(R u16 Z778 16),(R Z1865 u108 108),Z2852,Z3979⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u85 Z1106 85),Z2112,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1375,Z2415,Z3716⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),Z2665,Z3926⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),Z2903,Z3998⟩⟩,⟨⟨⟨Z178,Z4103,Z178,Z178⟩,(R u85 Z1170 85),(R (R Z2217 u108 108) u123 123),Z3318⟩,⟨Z496,Z1440,Z2435,Z3823⟩,⟨(R Z668 u69 69),(R Z1763 u114 114),(R Z2697 u114 114),Z3943⟩,⟨Z943,(R u37 Z1971 37),(R u58 (R u57 Z2949 57) 58),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1011 u28 28),Z2033,(R u121 Z3144 121)⟩,⟨⟨Z293,Z4126,Z293,Z293⟩,(R u121 Z1265 121),Z2365,Z3510⟩,⟨Z531,Z1543,Z2623,Z3895⟩,⟨Z763,(R Z1839 u44 44),Z2806,Z3965⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4057 u114 114),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),Z2057,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z400 u80 80),(R Z4144 u114 114),(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1338 u122 122),Z2388,Z3620⟩,⟨Z556,Z1592,Z2653,Z3913⟩,⟨(R u32 (R u16 Z783 16) 32),(R Z1870 u108 108),Z2858,Z3983⟩⟩,⟨⟨⟨Z156,Z4089,Z156,Z156⟩,(R u85 Z1110 85),(R (R Z2164 u108 108) u122 122),Z3295⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,(R Z1391 u123 123),Z2420,Z3724⟩,⟨(R (R Z614 u80 80) u108 108),(R u101 (R u65 Z1703 65) 101),Z2679,Z3930⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z2909,(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,(R u32 Z1193 32),(R Z2222 u123 123),Z3325⟩,⟨Z500,(R Z1446 u96 96),Z2475,Z3830⟩,⟨Z702,Z1785,(R u101 (R u85 Z2736 85) 101),Z3948⟩,⟨Z957,(R u101 Z1987 101),(R u58 (R u57 Z2953 57) 58),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1020,Z2045,Z3187⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,(R u121 Z1277 121),Z2369,Z3521⟩,⟨Z541,(R Z1547 u96 96),Z2639,Z3899⟩,⟨Z768,(R Z1844 u44 44),Z2838,Z3970⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),Z2062,Z3245⟩,⟨⟨(R Z404 u80 80),Z4148,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2394,Z3656⟩,⟨Z560,Z1598,Z2657,Z3917⟩,⟨(R u32 (R u16 Z789 16) 32),(R u101 Z1891 101),(R Z2884 u64 64),Z3990⟩⟩,⟨⟨⟨Z160,Z4095,Z160,Z160⟩,(R u85 Z1156 85),(R (R Z2169 u108 108) u122 122),Z3302⟩,⟨⟨Z480,Z4166,Z480,Z480⟩,Z1423,Z2426,Z3775⟩,⟨Z645,Z1727,Z2683,Z3934⟩,⟨Z898,(R u101 Z1938 101),(R u121 Z2940 121),Z4008⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,(R u32 Z1202 32),(R u101 Z2313 101),Z3335⟩,⟨Z504,(R u85 Z1482 85),(R Z2485 u80 80),Z3860⟩,⟨Z707,Z1798,Z2753,Z3952⟩,⟨Z969,(R u101 Z1997 101),Z3052,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4031,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z2011,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z284,Z4119,Z284,Z284⟩,Z1221,Z2325,Z3417⟩,⟨Z515,Z1500,(R Z2564 u49 49),Z3868⟩,⟨(R Z718 u80 80),Z1809,Z2793,Z3958⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4049,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1038,Z2050,(R Z3206 u122 122)⟩,⟨⟨Z346,Z4136,Z346,Z346⟩,Z1317,Z2374,Z3577⟩,⟨Z546,(R u32 Z1558 32),(R Z2646 u123 123),Z3905⟩,⟨(R Z773 u80 80),Z1856,Z2849,Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u121 Z2102 121),(R Z3259 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1369,Z2412,Z3670⟩,⟨Z565,(R u32 (R u16 Z1614 16) 32),Z2662,Z3922⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z1898 101),Z2896,Z3995⟩⟩,⟨⟨⟨Z175,Z4100,Z175,Z175⟩,(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),(R Z3315 u96 96)⟩,⟨Z491,Z1434,Z2431,Z3791⟩,⟨Z654,Z1756,(R Z2694 u114 114),Z3939⟩,⟨(R Z932 u114 114),(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,Z984,Z2029,(R u121 Z3137 121)⟩,⟨⟨Z288,Z4123,Z288,Z288⟩,(R Z1230 u96 96),Z2359,Z3439⟩,⟨Z521,Z1532,(R (R Z2616 u49 49) u59 59),Z3884⟩,⟨(R Z723 u80 80),Z1813,(R Z2802 u114 114),Z3962⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2054,Z3211⟩,⟨⟨Z391,Z4140,Z391,Z391⟩,Z1331,Z2380,Z3616⟩,⟨Z551,(R u32 Z1563 32),Z2650,Z3909⟩,⟨(R u32 (R u16 Z780 16) 32),(R Z1866 u108 108),Z2854,Z3980⟩⟩,⟨⟨⟨Z149,Z4086,Z149,Z149⟩,(R u85 Z1107 85),Z2117,Z3291⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1384,Z2416,Z3719⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),Z2666,Z3927⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),Z2906,Z3999⟩⟩,⟨⟨⟨Z179,Z4104,Z179,Z179⟩,(R u85 Z1171 85),(R (R Z2219 u108 108) u123 123),Z3319⟩,⟨Z497,(R Z1441 u96 96),(R (R Z2456 u44 44) u64 64),Z3826⟩,⟨(R Z669 u69 69),Z1765,(R Z2699 u114 114),Z3944⟩,⟨Z944,Z1983,(R u58 (R u57 Z2950 57) 58),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,(R Z1013 u28 28),Z2042,(R u121 Z3150 121)⟩,⟨⟨(R Z298 u69 69),Z4127,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1268 121),Z2366,Z3512⟩,⟨Z532,Z1544,Z2626,Z3896⟩,⟨Z764,Z1841,Z2811,Z3967⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),Z2058,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z401 u80 80),(R Z4145 u114 114),(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1339 u122 122),Z2389,Z3644⟩,⟨Z557,Z1595,Z2654,Z3914⟩,⟨(R u16 Z784 16),(R u37 (R Z1888 u5 5) 37),Z2859,Z3984⟩⟩,⟨⟨⟨Z157,Z4090,Z157,Z157⟩,(R u85 Z1111 85),(R (R Z2166 u108 108) u122 122),Z3296⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,(R Z1392 u123 123),Z2421,Z3756⟩,⟨(R Z615 u108 108),(R u101 (R u65 Z1704 65) 101),Z2680,Z3931⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1935 101),Z2910,Z4003⟩⟩,⟨⟨⟨Z183,Z4110,Z183,Z183⟩,(R u32 Z1199 32),(R u101 Z2304 101),Z3327⟩,⟨Z501,(R u85 Z1475 85),(R Z2482 u108 108),Z3832⟩,⟨Z703,Z1791,(R u101 (R u85 Z2742 85) 101),Z3949⟩,⟨Z962,(R u101 Z1988 101),(R u58 (R u57 Z2954 57) 58),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4045,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,Z2046,Z3188⟩,⟨⟨Z335,Z4131,Z335,Z335⟩,(R u121 Z1280 121),Z2370,Z3524⟩,⟨Z542,(R Z1550 u96 96),(R Z2641 u123 123),Z3900⟩,⟨Z769,Z1845,Z2839,Z3971⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1069 85),Z2063,Z3246⟩,⟨⟨(R Z405 u80 80),Z4150,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2399,Z3658⟩,⟨Z561,Z1599,Z2658,Z3918⟩,⟨(R u16 Z790 16),(R u101 Z1892 101),(R Z2885 u64 64),Z3991⟩⟩,⟨⟨⟨Z161,Z4096,Z161,Z161⟩,(R u85 Z1157 85),Z2170,Z3304⟩,⟨⟨Z484,Z4167,Z484,Z484⟩,Z1424,Z2427,Z3782⟩,⟨Z647,Z1728,Z2690,Z3935⟩,⟨Z899,(R u101 Z1939 101),(R u121 Z2941 121),Z4009⟩⟩,⟨⟨⟨Z188,Z4114,Z188,Z188⟩,Z1214,(R u101 Z2316 101),Z3337⟩,⟨Z505,(R u85 Z1484 85),(R (R Z2486 u80 80) u108 108),Z3861⟩,⟨Z714,Z1799,Z2764,(R Z3953 u114 114)⟩,⟨Z970,(R u101 Z1998 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4026 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
