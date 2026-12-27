import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1561413 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433647) (lf 51132995510293) (lf 3326211)) (node (lf 12013723795) (lf 855784546461073558) (lf 139103053766813) (lf 3506497)) (node (lf 100615985488007) (lf 69823216672815) (lf 1603345246266867780) (lf 3441021)) (node (lf 53330676293661) (lf 180325276221448) (lf 8523800631) (lf 138552693194836))) (node (node (lf 11074117765) (lf 4362477613) (lf 1761367) (lf 3424537)) (node (lf 46732801187861) (lf 12685107355) (lf 69825498701911) (lf 3342667)) (node (lf 101715094462613) (lf 140200551866527) (lf 15906472108) (lf 86871619387416)) (node (lf 123705863954577) (lf 13758931085) (lf 17114816731) (lf 123705863954577))) (node (node (lf 11208351879) (lf 12282405043) (lf 14564384921) (lf 3211559)) (node (lf 99516339626117) (lf 68723570810925) (lf 140202833862863) (lf 3211615)) (node (lf 1286173) (lf 106115691421873) (lf 202317522141232) (lf 117658213859356)) (node (lf 3557072901) (lf 14027448463) (lf 1153060608667254972) (lf 3557072901))) (node (node (lf 112711552966797) (lf 846777897163571364) (lf 53332555767885) (lf 3506485)) (node (lf 47832446984211) (lf 103915996946589) (lf 1585320401457348688) (lf 3375473)) (node (lf 122606352326807) (lf 117111747289221) (lf 679987) (lf 2064508)) (node (lf 1417261) (lf 123709085573265) (lf 141304359002305) (lf 1417261)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 12544308434414017740820) (lf 3482023)) (node (lf 29138736029715) (lf 12953526455) (lf 139103322218701) (lf 3342663)) (node (lf 6715326495144419672198) (lf 96114251522628260181950494) (lf 1958087) (lf 3359103)) (node (lf 53330676293649) (lf 14631420108) (lf 17248755897) (lf 139653010145376))) (node (node (lf 13221798021) (lf 106114751783057) (lf 12618104419007622332438) (lf 3277083)) (node (lf 86321931657363) (lf 16845856923) (lf 69825498701855) (lf 3424597)) (node (lf 7969714099905612644488) (lf 140200551768223) (lf 69826438094895) (lf 105563317338136)) (node (lf 123705863938201) (lf 5436465223) (lf 14020088513050675347548) (lf 123705863938201))) (node (node (lf 13356032135) (lf 12282388627) (lf 1008925627905638552) (lf 3162411)) (node (lf 6641530511650192507012) (lf 106115557187765) (lf 122610245099679) (lf 3440993)) (node (lf 121508719730843) (lf 9445602264933595545776) (lf 958563) (lf 98966650126366)) (node (lf 30239724199943) (lf 8781650092566125265038) (lf 14093884496544902398014) (lf 30239724199943))) (node (node (lf 96217938927759) (lf 846777897163456660) (lf 53332555702301) (lf 3424567)) (node (lf 84023517438318590189256710) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3482023)) (node (lf 8191210140627843104910) (lf 5839052807) (lf 2056371) (lf 116560312827956)) (node (lf 4094009381) (lf 5839167571) (lf 17249050849) (lf 4094009381)))) (node (node (node (lf 872488965) (lf 16040468655) (lf 117112149942421) (lf 3293449)) (node (lf 15944596496389) (lf 12416622745) (lf 121510330736797) (lf 3457353)) (node (lf 13745439023113) (lf 106115691372719) (lf 1941613) (lf 3473791)) (node (lf 88521357631641) (lf 7315628109) (lf 8523849851) (lf 88521357631641))) (node (node (lf 4764803079) (lf 105564995960976) (lf 999917878962176150) (lf 3490077)) (node (lf 117108525670547) (lf 68723839311931) (lf 105784551419033653416149022) (lf 3359063)) (node (lf 7969822190145161560200) (lf 35738356162593) (lf 16040714415) (lf 138548666662936)) (node (lf 123705863905425) (lf 7449731143) (lf 114852565098911132447113276) (lf 123705863905425))) (node (node (lf 1677860873) (lf 11363464594523139899412) (lf 14967087323) (lf 3309867)) (node (lf 30238247673875) (lf 139100906021045) (lf 140202699579551) (lf 3539297)) (node (lf 121506572181645) (lf 9445602263833815416992) (lf 974947) (lf 123155906297886)) (node (lf 12282290311) (lf 6510223439) (lf 140203773386943) (lf 12282290311))) (node (node (lf 927837191354310790) (lf 11437512784544503578646) (lf 68725718491165) (lf 3178813)) (node (lf 100615985504407) (lf 69823350956091) (lf 141302345474209) (lf 3506547)) (node (lf 18144022470681) (lf 14430036103) (lf 137454121795762) (lf 123157516910646)) (node (lf 11879686285) (lf 5839151123) (lf 1157564759124213952) (lf 11879686285)))) (node (node (node (lf 10000343173) (lf 8781505959783715618958) (lf 990910679573217428) (lf 3277077)) (node (lf 46730922074117) (lf 4094124083) (lf 1826911) (lf 3195211)) (node (lf 1261025489527685140) (lf 140200686117039) (lf 8389501005) (lf 1179664)) (node (lf 88521357598865) (lf 15906513101) (lf 8523833403) (lf 88521357598865))) (node (node (lf 9597689991) (lf 3959857203) (lf 123709622509781) (lf 3211553)) (node (lf 117108525703317) (lf 68723839311925) (lf 123710025195679) (lf 3490135)) (node (lf 87421711769747) (lf 11806208975238779502624) (lf 7449976881) (lf 98966515908636)) (node (lf 8265006124671624773784) (lf 100949364644900102929432590) (lf 1153060609606910172) (lf 8265006124671624773784))) (node (node (lf 83572078723204) (lf 11363716799950764670996) (lf 68725987057755) (lf 3375413)) (node (lf 30238247673863) (lf 139101174472885) (lf 9371954918371161129118) (lf 3506533)) (node (lf 86441664369572614550798358) (lf 696389) (lf 1007699) (lf 1572928)) (node (lf 1433773) (lf 53331750395921) (lf 1153061708313116862) (lf 1433773))) (node (node (lf 7674638256168252850312) (lf 855785096552530086) (lf 139103322218715) (lf 3375425)) (node (lf 118209782161559) (lf 69823350956079) (lf 9445746397715736690848) (lf 3219847)) (node (lf 53328528793625) (lf 180325276237892) (lf 958549) (lf 123158187999296)) (node (lf 15906218149) (lf 14698602707) (lf 3227907) (lf 15906218149))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 12544308438262509879364) (lf 3350935)) (node (lf 7748434236364146507923) (lf 106115288719541) (lf 123709890928845) (lf 3522881)) (node (lf 118208171532423) (lf 69823216672799) (lf 1603345246266867748) (lf 3473789)) (node (lf 35736342700049) (lf 181425459019852) (lf 7986667575) (lf 123159664394326))) (node (node (lf 13221601413) (lf 3288702993) (lf 12618104422856248672326) (lf 3473689)) (node (lf 46732801122309) (lf 12819325083) (lf 53332690001951) (lf 3359055)) (node (lf 101715631349909) (lf 105015642808479) (lf 1957999) (lf 1245208)) (node (lf 123708011454623) (lf 15906611405) (lf 17114816699) (lf 123708011454623))) (node (node (lf 13355835527) (lf 12550840499) (lf 15101272277) (lf 3227943)) (node (lf 117108525670533) (lf 68723570810909) (lf 123710025097375) (lf 3318163)) (node (lf 51129237069845) (lf 106115557171361) (lf 202317387923504) (lf 123155772080156)) (node (lf 1315079681447600132) (lf 14966972615) (lf 2089087) (lf 1315079681447600132))) (node (node (lf 918828892453707908) (lf 846777897163571348) (lf 68725987057749) (lf 3522869)) (node (lf 30238650327047) (lf 139100905971885) (lf 12986944728738600452128) (lf 3408241)) (node (lf 122608365609119) (lf 13691822212) (lf 111830139851395718072385586) (lf 2080894)) (node (lf 3288703013) (lf 123709085556881) (lf 17249067233) (lf 3288703013)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 102762974726246480931749908) (lf 3514795)) (node (lf 46730922074131) (lf 12416639129) (lf 123709890863261) (lf 3375433)) (node (lf 7895918115861830975622) (lf 106115691405495) (lf 1958055) (lf 3383707)) (node (lf 87045020344130017658339344) (lf 1679437) (lf 1777849) (lf 139654889193596))) (node (node (lf 1105927) (lf 106114751766673) (lf 12618104422856248573974) (lf 3293467)) (node (lf 99516071190675) (lf 1548349) (lf 69825364451415) (lf 3473749)) (node (lf 7969822190145161576596) (lf 7084410014100092207262) (lf 1648386740299874350) (lf 116558433779736)) (node (lf 106113677893777) (lf 6376005711) (lf 14020088513050675347516) (lf 106113677893777))) (node (node (lf 1122313) (lf 1482805) (lf 6376104027) (lf 3195179)) (node (lf 7822122132367603810436) (lf 106115557187741) (lf 140202699612319) (lf 3473761)) (node (lf 103914654638229) (lf 9445602264933595545760) (lf 958547) (lf 105563719991326)) (node (lf 161631296610310) (lf 1712209) (lf 14093884496544365527102) (lf 161631296610310))) (node (node (lf 113810124972175) (lf 1499191) (lf 68725987057693) (lf 3473719)) (node (lf 87421443301523) (lf 9298023808194401632412) (lf 123710025179297) (lf 3506545)) (node (lf 8191210140627843072142) (lf 1468220762757849094) (lf 1859795) (lf 123157382692916)) (node (lf 7315234853) (lf 6107603027) (lf 17249050817) (lf 7315234853)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 121510599237781) (lf 3326217)) (node (lf 29139004497941) (lf 12953526425) (lf 139103053717661) (lf 3490121)) (node (lf 18143619768329) (lf 106115691372703) (lf 1024109) (lf 3539327)) (node (lf 88521357631633) (lf 7315496973) (lf 8389615707) (lf 88521357631633))) (node (node (lf 1543626759) (lf 105564995944592) (lf 972895731106496662) (lf 3359007)) (node (lf 117110136283283) (lf 68723570860085) (lf 105785658228184424664121374) (lf 3408215)) (node (lf 10404369013426501156891) (lf 35738221944865) (lf 140203773255855) (lf 139648178307096)) (node (lf 123708011454609) (lf 5302181903) (lf 14020088509751603462204) (lf 123708011454609))) (node (node (lf 9739988966106397196292) (lf 11363716799950764785700) (lf 9224371956933029675162) (lf 3326251)) (node (lf 47830433718291) (lf 139100906021021) (lf 140202699514015) (lf 3391845)) (node (lf 8117414155484147122316) (lf 1613893) (lf 974931) (lf 139648580960286)) (node (lf 100067236438150) (lf 6510223437) (lf 1153061709118554334) (lf 100067236438150))) (node (node (lf 44533509398537) (lf 11437512780695877238806) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 118208171548823) (lf 35738356211759) (lf 9445746397716005191888) (lf 3252619)) (node (lf 35736342749213) (lf 4765294601) (lf 1024117) (lf 139650191573046)) (node (lf 15906250925) (lf 14430150867) (lf 3162371) (lf 15906250925)))) (node (node (node (lf 11074084997) (lf 1450033) (lf 972894631594852500) (lf 3277079)) (node (lf 46732801155093) (lf 8254873627) (lf 53332690034775) (lf 3244363)) (node (lf 1261021641035644936) (lf 140200686117023) (lf 8389500973) (lf 105562780467216)) (node (lf 106113677910169) (lf 14027432077) (lf 17114833147) (lf 106113677910169))) (node (node (lf 10134560903) (lf 3557187603) (lf 14564384981) (lf 3244321)) (node (lf 99516071190661) (lf 35738221912093) (lf 123710025162959) (lf 3539287)) (node (lf 120407194837147) (lf 1441187619047604256) (lf 202317522370640) (lf 100066027552796)) (node (lf 8265006124671624773776) (lf 14027448519) (lf 1153060609606910140) (lf 8265006124671624773776))) (node (node (lf 86321394720901) (lf 101716973740181) (lf 53332555816989) (lf 3391797)) (node (lf 47830433718279) (lf 106115557073053) (lf 9371950412022486253726) (lf 3539301)) (node (lf 86441664369572614550798350) (lf 5704818693) (lf 1007667) (lf 1736788)) (node (lf 1532077) (lf 794705) (lf 1148555359906676926) (lf 1532077))) (node (node (lf 1543675923) (lf 855785096552530070) (lf 123709890977949) (lf 3408193)) (node (lf 100615985488019) (lf 69823350956063) (lf 9445746396616225063072) (lf 3375485)) (node (lf 53330676293663) (lf 1477224662940811272) (lf 958517) (lf 138551351017536)) (node (lf 15906349229) (lf 14430134419) (lf 3252619) (lf 15906349229))))) (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 12544200348022960848916) (lf 3416479)) (node (lf 1220629) (lf 101717107974297) (lf 139103322218709) (lf 3547567)) (node (lf 118209782210711) (lf 69823216607263) (lf 1603345245595533348) (lf 3506557)) (node (lf 53328528744465) (lf 1695949) (lf 2105561) (lf 139652339056726))) (node (node (lf 11074183301) (lf 4362477585) (lf 12617996332616565440534) (lf 3490073)) (node (lf 83418980732527781374738436) (lf 16845889723) (lf 69825498701903) (lf 3375445)) (node (lf 119307817394325) (lf 140200551833775) (lf 8523735119) (lf 98966247473176)) (node (lf 88521223381137) (lf 14832738445) (lf 1144052860663316666) (lf 88521223381137))) (node (node (lf 11208417415) (lf 12148170899) (lf 14564368537) (lf 3309863)) (node (lf 117110136348821) (lf 95507501207548606221221916) (lf 140202833862815) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 141300197728417) (lf 974965) (lf 139648446742556)) (node (lf 11544076420) (lf 16040845519) (lf 14093884496544902529118) (lf 11544076420))) (node (node (lf 87420906365063) (lf 828761849185206420) (lf 53332555767837) (lf 3359031)) (node (lf 47832447049751) (lf 139100905971869) (lf 1585320401457348640) (lf 3441009)) (node (lf 7010483411371519295630) (lf 1630279) (lf 2056419) (lf 100067638165556)) (node (lf 4094042157) (lf 123159329751244) (lf 17249067201) (lf 4094042157)))) (node (node (node (lf 9798992004) (lf 11879702695) (lf 12544308438262509764628) (lf 3547567)) (node (lf 29139004465171) (lf 106115288703129) (lf 139103322218653) (lf 3408201)) (node (lf 1253401) (lf 106115691405471) (lf 1630375) (lf 3408255)) (node (lf 87046200935750735069642768) (lf 6241787981) (lf 17181638840) (lf 87046200935750735069642768))) (node (node (lf 1543577607) (lf 105564995961004) (lf 122610110881943) (lf 3326235)) (node (lf 117108257235091) (lf 35738222026805) (lf 69825364418639) (lf 3490133)) (node (lf 7969822186296669536392) (lf 9371810785588751483038) (lf 17114718415) (lf 117657945423896)) (node (lf 123705863938193) (lf 7449747535) (lf 14020088513050675216444) (lf 123705863938193))) (node (node (lf 1677795335) (lf 33538661834789) (lf 6376087579) (lf 3244331)) (node (lf 1237015) (lf 139101174472891) (lf 140202699579599) (lf 3490145)) (node (lf 121506840682645) (lf 9445602264933595480224) (lf 958515) (lf 116558836432926)) (node (lf 12282355879) (lf 6510223439) (lf 14093884494345342271550) (lf 12282355879))) (node (node (lf 113810124955783) (lf 11437260579116744491030) (lf 68725718556749) (lf 3506487)) (node (lf 100615582834835) (lf 1564735) (lf 123709890961569) (lf 3539313)) (node (lf 8191210140077751713934) (lf 14430101703) (lf 1859763) (lf 138550545711156)) (node (lf 11879686309) (lf 5704933395) (lf 141304224555201) (lf 11879686309)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 121510330671253) (lf 3522835)) (node (lf 46731190542357) (lf 864792845495992472) (lf 139103053652125) (lf 3539273)) (node (lf 18143619751945) (lf 140200686117047) (lf 893005) (lf 85771570872336)) (node (lf 106113677910173) (lf 14027432133) (lf 8389615675) (lf 106113677910173))) (node (node (lf 2617434119) (lf 1466419) (lf 999917878962077846) (lf 3440927)) (node (lf 86321931657349) (lf 35738221977645) (lf 123710025195735) (lf 3424599)) (node (lf 10404369013426366930962) (lf 1441187619047702576) (lf 139654017433774) (lf 86871887822876)) (node (lf 7084274890716363292816) (lf 7449862223) (lf 141304224768189) (lf 7084274890716363292816))) (node (node (lf 84122371432581) (lf 11363716799950764785684) (lf 1810525) (lf 3178801)) (node (lf 30238650343447) (lf 106115557138605) (lf 9371954918371161194702) (lf 3424613)) (node (lf 8117414157133615890572) (lf 5704884293) (lf 974899) (lf 1474612)) (node (lf 385069) (lf 663629) (lf 1153061709118554302) (lf 385069))) (node (node (lf 7674566190327676371080) (lf 11437512784544503480342) (lf 105181121517887267174711324) (lf 3277119)) (node (lf 100615582834823) (lf 35738356211743) (lf 8302034753247350751392) (lf 3449251)) (node (lf 18144022437905) (lf 5436399625) (lf 8389566549) (lf 116561118134336)) (node (lf 12684992677) (lf 14698586323) (lf 3187075) (lf 12684992677)))) (node (node (node (lf 13221568645) (lf 35737416622097) (lf 990909030104334484) (lf 3375385)) (node (lf 29139004465157) (lf 12819341499) (lf 69825498701915) (lf 3260747)) (node (lf 1261025489527685128) (lf 105015911309471) (lf 8389501005) (lf 116557896908816)) (node (lf 123705863954585) (lf 14832738501) (lf 16980599003) (lf 123705863954585))) (node (node (lf 11208302727) (lf 3959873587) (lf 119311441764505) (lf 3178789)) (node (lf 117108257235077) (lf 68723839311917) (lf 140202833862871) (lf 3178845)) (node (lf 981886983818403986) (lf 1441187618913386528) (lf 202317522370608) (lf 105563585773596)) (node (lf 1351717) (lf 14966989007) (lf 1153060609606779068) (lf 1351717))) (node (node (lf 95118293082253) (lf 103916265447573) (lf 68725718605909) (lf 3424565)) (node (lf 47832447000599) (lf 139101174472877) (lf 1843297) (lf 3285391)) (node (lf 105014166282395) (lf 565253) (lf 811091) (lf 1753174)) (node (lf 1532079) (lf 663569) (lf 17249067261) (lf 1532079))) (node (node (lf 82814444134824463330082835) (lf 828762948696850582) (lf 139103053766869) (lf 3440961)) (node (lf 118208171532435) (lf 34638576148511) (lf 6644342821) (lf 3391869)) (node (lf 35736342732825) (lf 180324605132808) (lf 7852433461) (lf 139650862661696)) (node (lf 15906218125) (lf 1744981) (lf 3260675) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 12544308438262509879316) (lf 3449251)) (node (lf 15944596496403) (lf 12416639157) (lf 123709890928797) (lf 3211591)) (node (lf 118209782145159) (lf 96114251527134608856825886) (lf 1603345246266621988) (lf 3539325)) (node (lf 53330676293657) (lf 1794253) (lf 2105529) (lf 138553498501216))) (node (node (lf 13221666949) (lf 11215908654132681342992) (lf 12618104422856248672278) (lf 3522841)) (node (lf 83418980840616371454885892) (lf 12550824091) (lf 53332689936415) (lf 3391829)) (node (lf 101715094446217) (lf 140200551833759) (lf 8523735087) (lf 100065759117336)) (node (lf 106113677893785) (lf 15906480269) (lf 2072701) (lf 106113677893785))) (node (node (lf 13355901063) (lf 12550856883) (lf 15101272217) (lf 3326247)) (node (lf 117110136283269) (lf 95509714830349899919622172) (lf 140202699612375) (lf 3408225)) (node (lf 85837127663781805736230924) (lf 7121298999747529801888) (lf 1007733) (lf 1294366)) (node (lf 1368103) (lf 14966972559) (lf 14093884496544902529086) (lf 1368103))) (node (node (lf 113809185431687) (lf 846776247694688404) (lf 68725987057741) (lf 3408183)) (node (lf 47832446984199) (lf 139100905906333) (lf 1585320401457250336) (lf 3457393)) (node (lf 8191075032088930599054) (lf 5839118407) (lf 2056403) (lf 105565196386356)) (node (lf 7315267629) (lf 1728595) (lf 141304358772929) (lf 7315267629)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 121510330785989) (lf 3383707)) (node (lf 46732801122323) (lf 12953526453) (lf 139103053717709) (lf 3424585)) (node (lf 18143619768341) (lf 140200686117051) (lf 130857051930790) (lf 3441023)) (node (lf 87046201075363972919820304) (lf 6241755205) (lf 2056315) (lf 87046201075363972919820304))) (node (node (lf 2617319431) (lf 97318457409680) (lf 999917878962176198) (lf 3391773)) (node (lf 99516339626131) (lf 35738222026781) (lf 69825364418591) (lf 3539285)) (node (lf 7969822190145161576584) (lf 1581121) (lf 17114718383) (lf 123155503644696)) (node (lf 123708011454621) (lf 6375989319) (lf 14020088513050138345532) (lf 123708011454621))) (node (node (lf 1677795333) (lf 33538661720085) (lf 8255135771) (lf 3260715)) (node (lf 17044108140563) (lf 103916399665309) (lf 122609976598687) (lf 3514795)) (node (lf 121508719763613) (lf 9445602264933327044768) (lf 1007735) (lf 117658348077086)) (node (lf 11745419399) (lf 663631) (lf 141304358887647) (lf 11745419399))) (node (node (lf 113811198828687) (lf 11437512784544503578662) (lf 68725718556701) (lf 3522871)) (node (lf 118207768879251) (lf 35738356244535) (lf 123709890896033) (lf 3359091)) (node (lf 1318945) (lf 13893165191) (lf 1728691) (lf 139650057355316)) (node (lf 12685025453) (lf 6107619411) (lf 17248821441) (lf 12685025453)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 990910679573217476) (lf 3178773)) (node (lf 29138736029701) (lf 4228358203) (lf 8265136760400524181660) (lf 3162443)) (node (lf 10330320810210796666888) (lf 106115691307167) (lf 892973) (lf 86871082516496)) (node (lf 123705863954589) (lf 14832771277) (lf 8523833435) (lf 123705863954589))) (node (node (lf 4765048839) (lf 3691421747) (lf 999917328870719638) (lf 3178785)) (node (lf 99516339658901) (lf 35738221977629) (lf 140202833862875) (lf 3473751)) (node (lf 10404369013426501148690) (lf 1441187619047702560) (lf 7449976913) (lf 1277980)) (node (lf 8264866511433774596240) (lf 7449731087) (lf 141304224522429) (lf 8264866511433774596240))) (node (node (lf 79174032212100) (lf 11363716796102272647188) (lf 53332555817045) (lf 3244337)) (node (lf 47830836387863) (lf 106115557138589) (lf 8265145767599913156766) (lf 3457381)) (node (lf 1302559) (lf 630853) (lf 1007715) (lf 1490998)) (node (lf 163831125229612) (lf 6510223437) (lf 1153061709118423230) (lf 163831125229612))) (node (node (lf 7674638247921714299016) (lf 105015777091735) (lf 123709890978005) (lf 3350935)) (node (lf 118207768879239) (lf 69823350956087) (lf 9445746397716005191840) (lf 3187075)) (node (lf 35736342749209) (lf 5436383241) (lf 8389566517) (lf 117660629778496)) (node (lf 11611185293) (lf 14295916691) (lf 3195139) (lf 11611185293)))) (node (node (node (lf 10000375941) (lf 4362477615) (lf 990910679573102740) (lf 3408153)) (node (lf 46731190509573) (lf 12685107379) (lf 53332690001999) (lf 3293515)) (node (lf 1261025489527668744) (lf 140200551866551) (lf 8389500973) (lf 85772107743256)) (node (lf 106113677910161) (lf 15906480325) (lf 16980598971) (lf 106113677910161))) (node (node (lf 13355786375) (lf 3691405331) (lf 15101272279) (lf 3309861)) (node (lf 117110136316053) (lf 68723839311901) (lf 123710025162911) (lf 3277149)) (node (lf 981886983952621714) (lf 106115691421881) (lf 1657385143260282928) (lf 116558702215196)) (node (lf 3557138469) (lf 16040730831) (lf 1139548160517701820) (lf 3557138469))) (node (node (lf 112710479126669) (lf 101716973625493) (lf 68725718605853) (lf 3473717)) (node (lf 30238650327059) (lf 139101174472861) (lf 53332690051105) (lf 3309935)) (node (lf 122606352326811) (lf 5704884293) (lf 811059) (lf 1835104)) (node (lf 12483674284) (lf 6510223377) (lf 141304359002337) (lf 12483674284))) (node (node (lf 10134659219) (lf 855785096552431766) (lf 121510733455517) (lf 3473729)) (node (lf 118209782145171) (lf 69823216705591) (lf 7315431461) (lf 3416479)) (node (lf 53328528777241) (lf 180325276237832) (lf 8523800663) (lf 117661971955796)) (node (lf 8707709976289488437388) (lf 51132995624981) (lf 3293443) (lf 8707709976289488437388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e3631086f50d91 0x17223c7c24104f5 0x160418187918b22 0x1e561f484268f27) (w 0x1e5e2d485590805 0x181c30487010d56 0xd6428386d50dae 0xc640ef46098a26)) (q (w 0x15642e4430f861e 0x1bfc36943198aa6 0x10923cdc6e30f33 0x1ac4212c42b0aa6) (w 0x10ae08e861d0c1e 0x8dc2be809b04a9 0x1e7e266842e8f3b 0x1a2c3d0c70b0d61))) (q (q (w 0x1e9638586648f47 0x46413887a78c3a 0x1eae04d87a9846e 0x1b1c3d6c6ff0df9) (w 0x13943d8c5a90f5f 0x1ed628e84670f67 0x174a3dbc0dd0231 0x1e8430e47b98ace)) (q (w 0x4743dec4270f77 0x156c13847bf80a2 0x1c3c33687c18b92 0x1ad435c86070c16) (w 0x15542b084268f87 0x16e42b384188f8b 0x1f2611b82708f8f 0x166c2dc47cb81ca)))) (q (q (q (w 0x1f3e07984308f9b 0x1bec3e8c70b0e11 0x1f563e184268fa7 0x16041f480e5095e) (w 0x1f663d686e28faf 0x1f323edc09304a9 0x17a43bc47dd8bba 0x17bc3bd47798bd6)) (q (w 0x77a3bcc7790f0e 0x4ba186c30d062e 0x1bfc31743178336 0x166c2f085bc8c5f) (w 0x1f8605f84188fbf 0x1f8e358870b0d49 0x1d623f2c6ff0cf5 0x17743bd47e78526))) (q (q (w 0x17ac3be47e98bca 0x1a623bec7e90f16 0x166c2de478b8df2 0x1fae16c87de8fd3) (w 0x1c243f6c70b0d89 0x158a3f8c4e70fdf 0x1972377c60f0dde 0x1e9432c47f38dea)) (q (w 0x1fde2ae85048feb 0x1a9a3fcc32704f5 0x1ff636387fb8dfe 0x1b323f6c7ed0d61) (w 0x200634087ff8d9e 0x1f9432d480389ce 0x113c14d8136900b 0x113e3f387228537))))) (q (q (q (q (w 0x17123f3c6f50d51 0x202621188078ab2 0x16ea405c2910ea9 0xbdc2e4480d8b36) (w 0x20463858678901f 0x19e2409c5df0fd1 0xcec13788158f4a 0x1ce405f873e902f)) (q (w 0x9642a682509033 0x96638586e084a3 0x139a318c60b0c61 0x1b0c34f481b8d8a) (w 0x20760eb83830ca2 0x202240fc24504c5 0x16f21d9c3b3076e 0x152c20643b785b2))) (q (q (w 0xaac2de4405880a 0x75c30186529013 0x20861f984188ca7 0x16f2411c55f0a09) (w 0x167c0ef482585ca 0x1f3e26887ce904f 0x206405b80b90ed1 0x206624984188ed3)) (q (w 0x77a414c1910e8d 0x1bfc32d482b83da 0x20be3678660905b 0x102412b88318d5a) (w 0x20d62be82371067 0x20de36b86e90d55 0x13a241cc5050812 0xb94131483b8ffa)))) (q (q (q (w 0xc7e18f81de907b 0x1032408c8110e11 0x1b3c356440d9076 0x20ce2be8832907f) (w 0x1722420c5110b81 0x158420448438b2e 0x194632881d6908b 0x209212cc2590e11)) (q (w 0x3141314709891a 0x11441ce8388908f 0x212627c84fb0786 0x32425c319084d) (w 0x51a426c0f701de 0x90441e484f88d6 0x69c16f8350907b 0x214e40a833690a3))) (q (q (w 0x9543f9c7f30e01 0x24c23582c30b5a 0x1bd438048558aee 0x2166371854290af) (w 0x1c9a42dc7d30b55 0x1d9242ec725050e 0x217642e828b0522 0x16aa42fc2f704dd)) (q (w 0x214c13748618a26 0x1bf2431c58105ee 0x219619b87e58fca 0x1ad2433c60d0e0d) (w 0xcea434c70f0dea 0x1a3a435c17b05f6 0x21be364886d8dea 0x219e33788670b55)))))) (q (q (q (q (q (w 0x19a2438c59b0ba5 0x9bc334c70f0dea 0x1bcc2fc470f8b92 0x21d6002864d10e7) (w 0x107243bc2e303bd 0xb4443b487988aa 0x1a6a43dc26310ef 0x21ce1c1800510e6)) (q (w 0x16b23d8c7b109c1 0x16b237ec6050dfa 0x9ca43ec4e90f5e 0x140a307c60f0cca) (w 0x90413246658aae 0x15fc250842290ff 0x1a9c37f868c9103 0x160417b88169107))) (q (q (w 0x217e2c0885e902f 0x9ba442c2f70675 0x22262c08887846e 0x222e16982e703bd) (w 0x1a2a446c7ef0b91 0x180c300488f8f4a 0x180e2ae85008c03 0x181435386d30806)) (q (w 0xc740fa81de8da7 0x9043c7826504c6 0x304057800c9123 0x1ae636786b89127) (w 0x2bc40f48958cda 0xbb42c785c8903f 0x226612381de912f 0x101a444c2f71111)))) (q (q (q (w 0x226e2be84650142 0x1c3a44ec5910b59 0x16442c084a90606 0x22861ed84e6913f) (w 0xcda451c7af09d1 0x16a2400c4e51002 0x229635486070e02 0x160c21148a7880e)) (q (w 0x201419b48a987d2 0x13a2456c2551157 0x160c3e548af87b6 0x168e2d181de8f97) (w 0xcf4458c7e50b55 0x9ca459c2b90aee 0x1b3c34948b5912a 0x189e30686268d27))) (q (q (w 0xd441a782db0619 0x33408e48b7832a 0x22ee1ef84e69173 0x1ce245ec3590805) (w 0x1f9c38048bf812a 0x16b42ac84068fcf 0x181c30587010d5a 0x12305c65d0cc2)) (q (w 0x1e722fcc5fb0bf2 0x15d430545fb8556 0x181c35484068c17 0x16b412a87010ac2) (w 0x26c15c85750c16 0x73444c827a8c0f 0x1aa612082608cbb 0x95a337c60d0cdd))))) (q (q (q (q (w 0x198a356c09b046e 0x21d40eb460d8c1a 0x21d6143887e8cc7 0x95243fc86f09d1) (w 0xae42ad860b8c16 0x181e04d85750c0e 0x229a326c64d03ad 0x22662ba854f0aa6)) (q (w 0xe0a453c5570a01 0xb240ef469b8d36 0xb8416781de8593 0x230e3f285b29183) (w 0x1b2c373c6e90dcd 0x231e2748543118b 0x13a4464c86f06f1 0xde2465c3db06b2))) (q (q (w 0x15a413348cd86b2 0x132c09d8452919f 0x1194206413b8b42 0x196c37f861e88a7) (w 0x1bfe42282568cb7 0x98a468c02504c5 0x1ba434841f583ea 0x22fa469c6230d23)) (q (w 0x220c20448bf8136 0x235602d81549107 0xcea46bc2870d51 0x14438c48d98cfa) (w 0x2376143878e91b7 0x237e0c3817f0e79 0x187a470c55b0b91 0x17cc00248e38ff6)))) (q (q (q (w 0x1a9c20345f38bea 0x22d421445f58c0a 0x101c47181188c0b 0x22d647184068d4f) (w 0x19f4310c6f50c41 0x1752473c11911cb 0x155413648e98b36 0x13c08f426d84ea)) (q (w 0x23ae1f9843084eb 0x23b61ed88c909cd 0x21ee0e9824110f5 0x47a477c5610851) (w 0x20bc12a48f1812e 0x1fb4273482f8c4a 0x234c08e48f3884a 0x1d74250876291eb))) (q (q (w 0x23e609c808291ef 0x206247dc68b1199 0xc0c3eb48fd87ee 0x18162c186048faf) (w 0xfa4232883b1135 0xb0c050860a91ff 0x22ac129460b8aee 0x240628985a89157)) (q (w 0xa9e15482a70ae1 0xaa628d82c10b55 0x1e2e1c1878b0d81 0x1b3436786810679) (w 0x225644a84288d9b 0xb22481c7051201 0x11ac3d842c985aa 0x1fd63fa8254920b))))))) (q (q (q (q (q (q (w 0x241e19d881504d9 0x106a473c8e70679 0x5f419e490987e6 0x11bc305490b857e) (w 0xa2c078827a8c17 0x140e2af8502921b 0xd3c1a582290591 0xd44115830e921f)) (q (w 0x1632488c2d70696 0x7b41304913887e 0x24560f985bb0ad2 0x101a037c06f02d1) (w 0x9642a0416988de 0x163248cc5c5122f 0x24762f7891b8886 0x247e0ec81db0659))) (q (q (w 0x248600480070215 0x8ba491c52f03bd 0xd3c1a5821103de 0x16ac42b86d4924b) (w 0xa7417548578a0e 0x24a625d842e924f 0x234612088d111ad 0x101a495c3fb0865)) (q (w 0x77a3f1c7950fc6 0x175a16dc2cb05b6 0x15e4204492d898a 0x90c0e28260925f) (w 0x12413e493183b6 0x1e8c1be4933808e 0x1b9637a86e486fb 0x2ec098801b04c9)))) (q (q (q (w 0xd4418882da8f47 0x1f9c2d84935869e 0x1bd436a49378816 0x24e641b85008dab) (w 0x246249dc5110b75 0xd6420449198b22 0x24fe25f84f8927b 0x13da4a0c48b09f5)) (q (w 0x9e24a1c4b508f6 0x251618a85d50a16 0x215e1ac851310ad 0x9f24a3c3770a0d) (w 0x16324a4c4330a1a 0x1ba436b494b8bde 0x4bc00c812a8daf 0x253605b82688dd3))) (q (q (w 0xd3a347c6e50d1d 0xb24186820d841a 0x8ac18646e585aa 0x8624a7c34b06a2) (w 0x1b94186822900d2 0x1a64a782d50592 0x98a10cc2d704d1 0x2142de82d58ad2)) (q (w 0x1b96201840908aa 0x6f42b4893b0a0d 0xd4249dc26904c6 0xe8c276852103e6) (w 0x9e24a8c5bb0b7a 0xc2c0ef4953839a 0x255e18a827892ab 0x9a24acc43911d5))))) (q (q (q (q (w 0x20aa4adc0190036 0x9a4121882b841e 0x106a4aec35104c6 0x1f642a1495f817e) (w 0x229420147d98b52 0x25861ee8380914b 0x13ea4b1c3f312bd 0x180400249658732)) (q (w 0x259e2c887d88c03 0xd2a4b4c4bd0869 0x9e24b5c2ab05da 0x9f2106c311041a) (w 0x11bc3a2496d83a2 0xcb614e832c92df 0xbaa18fc325063d 0x50c0ac42eb83ba))) (q (q (w 0x1a9431a84090806 0x1ac435a870b0dea 0x15e41f48359084e 0x85610a82788c6b) (w 0x1ac62cd83250baa 0x9043c7821304f9 0x9f63c7832d0427 0x10c20fac1f504c9)) (q (w 0x144c458432d897a 0x13c409846b58ae6 0x1a0e34286828deb 0x1e3a4b8c3dd0a85) (w 0x5cc31a478f863e 0x84c448827c92e7 0x21da109c24104c6 0x254a448c2410d62)))) (q (q (q (w 0x11413c4975864a 0x25e6191895292ef 0x21d242bc57510ad 0x121420c497b837a) (w 0xb7416681de92fb 0x26062b485d492ff 0x106a3f1c3e90fc5 0x230c19c4983803a)) (q (w 0x164442b43398a26 0x216e42d879090af 0x143a4c2c5090ba5 0x175a4c3c5d30aca) (w 0x26262d181df0642 0x262e16c895d0695 0x7124c6c4af0f21 0x258a0fbc02103ee))) (q (q (w 0x15f43564963887a 0x234614388d08d5b 0x203a4c7c28f1295 0x15d40b4480f8b02) (w 0x2456171891482d3 0x1f0a4c6c57f1319 0x67c4a747c38b02 0x1ed62b987b4929f)) (q (w 0xeca304c5730c11 0x160438743b3895a 0xce62b983388e1f 0x2542034c19f00d1) (w 0x17fc00249518bda 0x17de2fb80048bff 0x1f2002c5fd0009 0x19240eb407d8c2a)))))) (q (q (q (q (q (w 0x185632581d68bfb 0xe0a0ebc64f03ad 0x1a641c146498d2e 0x193e34e83828c97) (w 0xe0a34bc69f0705 0x1a8c1dc43838d42 0x158e37885628773 0xee2319c70b0c65)) (q (w 0x1b3c31243b98e16 0x1f6342807c8c4b 0x19222fec6f70bf9 0x1be42fb46498dee) (w 0x185637c86148bef 0x190a325c6f90c95 0x1b7400246438de6 0x75e36e81d6800b))) (q (q (w 0x1842327c6dd0c9d 0x1b0c31546118d86 0x17fe36185fe8c57 0x18b2342c6c30d2d) (w 0x19dc323462d8cee 0x184e33b86128c8f 0xeca32ec65d04fd 0x3b400643b38afe)) (q (w 0x8e433140ed81ea 0x6c0e246778476 0x9c234bc26503ea 0x218234cc2f501ca) (w 0x19bc138469d8ae6 0xe22350c7130d3f 0x16f2351c4b70982 0x1b3e29086c383f6)))) (q (q (q (w 0x107c36ec39f0ace 0x1214378c7c70832 0x2b405e800c8de7 0x89428989708def) (w 0x175c10b832a8df3 0x17e2385c59b10e2 0x109c21283f106d2 0x1b3e36785b890c3)) (q (w 0x1f342cd8417073e 0x1f2a4c8c48512e3 0x1fd617a82370fea 0xd2c114822b12a9) (w 0xc441a7495586a2 0x264e4aa897f0452 0x9824cac187115d 0x24c64988243004a))) (q (q (w 0xd2c48a820f03be 0x5524cbc98b06a2 0x21ca4ccc26903ee 0x10124cdc3ed07d6) (w 0xf6c1c0499d812a 0x119404a840c933f 0x268e47184049343 0x21fc1c049a5823e)) (q (w 0x269e0fc852090ff 0x211412a49a98746 0x209a422c82d0ff6 0x209e2e085bd03e6) (w 0x175a4d5c43b0b19 0xb644cb49ad8b36 0x26be0fc81c4932f 0x15a41308263004a))))) (q (q (q (q (w 0x98a4d8c5c10b7a 0x77a121c2431262 0x17e2498c22b0452 0x127442149b381a2) (w 0xf441eb83829087 0x14842b485be87a3 0x7dc02e805f04ce 0x3f4041405d82aa)) (q (w 0x2bc09c824507f6 0x20e252838280bf 0x127442187ef09c9 0x8fc13840af88ae) (w 0x4621ebc0d10273 0x9c2067c08b019e 0x1e9420385610aa6 0x46430f861d0ff6))) (q (q (w 0x167c2de49b581aa 0x134418d89ac936f 0x64c39e49b98bc2 0xa41b141938e36) (w 0x124c06284189377 0x26fe1d185bc937b 0x10624e0c68f0701 0x21c2ff49c3818e)) (q (w 0x271e2ad826e938b 0x14942cc84611039 0x210c2e685c909c2 0x272e2f089ac9393) (w 0x1c5a4d9c0d91365 0x9c24e6c1ab032a 0x1f443e049cf81aa 0x1f0636886c50cde)))) (q (q (q (w 0x1a724e8c46309d1 0x1e063c089d38b22 0x19d2162c6710589 0xc1e14b830703ae) (w 0x16b2338c4cf0869 0x81c2e349d58b2a 0x178440649d7840a 0x80c4e389d693b3)) (q (w 0xc9c4d649c7840a 0x27760f285b293b7 0x16a24eac2b113a9 0x13442eb49df914e) (w 0x278e2cd832713c3 0x1afc045808708e9 0x279634d864f0bf2 0x279e13385690b79))) (q (q (w 0xcda4f4c55f0a01 0x14442dc49eb8556 0x7942d549ed8b36 0x229c2d541e58a3e) (w 0x27be1e6837e914f 0x7924f8c0290019 0x27720f2c51f0cca 0xbb42e4451f83ce)) (q (w 0x27ce066843493bb 0xe024fac07100ed 0xc22437c4e710de 0xfac20143098cea) (w 0x2396472811e8ceb 0x172e2e6854f0b95 0x203a2e6c33b1022 0x1e943e882710ab6)))))))) (q (q (q (q (q (q (q (w 0x188c348838093ef 0x27ee312811c93f3 0x106420d839d06c5 0x27fe00480b313fb) (w 0x712432c8651139 0x227614386a911a2 0x28060de82ab11ad 0x237413e891f1139)) (q (w 0x22c6458833684fb 0x280e252849d0d09 0x2816252849d0d35 0x1062503c5810b8d) (w 0x2032504c3f30876 0x17744d64a0b8bba 0x144422a86d2941b 0x283e2cd8a0b0b7a))) (q (q (w 0x1a448782170591 0x13a2034c19f129e 0x15a413243d987b2 0x32e0a680ca9423) (w 0x284e08f878d09cd 0x40c50ac3710865 0x15a44d485ba942f 0x118c28986d29433)) (q (w 0x15e450746d38af2 0x1cd44888716941f 0x1e9413847178ea6 0x16044fb49118cf2) (w 0x1f062c087c093ef 0xaf428d88c30679 0x27de17b89f69187 0x101a46cc62111b1)))) (q (q (q (w 0x282a50dc4e50ffa 0xfec00649bf937e 0x13943f785c4943b 0xa1c448889c8fdf) (w 0x28864608262943f 0x7e446b4a23818a 0x166c4488a1f0b76 0x211a46bc2870bba)) (q (w 0x3543a748478556 0x28961df8534943f 0x139a513c4630c11 0x28a61e68379075e) (w 0xd8a0b4c09502d1 0x1341b54a2b873e 0x1e5a516c38106f2 0x15cc28ec51d06be))) (q (q (w 0x10ba3cbc7ad0ff6 0x7ac0e14a2f898e 0x28c615c85aa83d7 0x28ce24184770711) (w 0x1d1a51ac4410b19 0x17a42c64a378946 0x28ee2f1858c9473 0x7c1d2815100c5)) (q (w 0x7e03a807903e2 0x5cc17d84af0c69 0x1e62238a3880c7 0x1be20a8c6970261) (w 0x229a1d2c3dd1382 0x157449b49c18a26 0x15642d849378aae 0x1b5c41f87030816))))) (q (q (q (q (w 0x1d1a205c5010db2 0x111c51d46d9931a 0x28f60508736931b 0x163251fc01d0019) (w 0x17ac2c64a418bca 0x15ec15c89c09487 0x13943f684269383 0x291607c84308fdb)) (q (w 0x1e442c886fd0e19 0x23a237ec46b0586 0x1540984a478bc2 0x292e02a80ec9493) (w 0x231e11283df118d 0x4c2526c0290389 0x9a2527c12b0076 0x740148131068a))) (q (q (w 0x228e45185b2868b 0x994528c1f50389 0x295616f873694a7 0x23a2115c22b068d) (w 0x60447f4a57863e 0x5ec25184e691ff 0x22f62bc88bc94b3 0x1e4252dc52f0ba9)) (q (w 0x85c10a4a5d8afe 0x3ec080800c842b 0x297e080874681f7 0x32530c3f30865) (w 0x2372531c0c70166 0x25b246ec24112ee 0xd644ce49778202 0x14bc4c08956933b)))) (q (q (q (w 0xf6c2a14957839a 0xb2c49888b69303 0xb7c24987de8597 0x1fc022800c94cb) (w 0x1392533c27b04f2 0x17ac4d5488d911a 0x34c06d860094d3 0x1a6c1c1886114d7)) (q (w 0x29be0f9834894db 0x14941b383b30771 0xd421d9c7d10f42 0x14ea1dcc1ab1262) (w 0xb2c4a74a7184b2 0x176410882da8597 0x22dc0ca831b0696 0x175c10a85a2929f))) (q (q (w 0xd1a10ac31f0bb2 0x23aa18fc19f1262 0x17942eb48eb8876 0x208621c882094e7) (w 0x20aa53ac05112c1 0x170253bc6a90616 0x24e42044a79890a 0x264e0d9899294f7)) (q (w 0x41c21a84bf04f9 0x24ce1208933087e 0x1fb253ec3590809 0x116424d8a7f87de) (w 0x22bc3d785b29503 0xcf228cc4670a32 0x10a228fc2bd0a3e 0x189408c4a8381ba)))))) (q (q (q (q (q (w 0x9c20c4a858cc2 0x268c08c4a87882e 0x98c12289f09347 0x24c08c49f184d2) (w 0x2a2e0c381189513 0x1f0a4f8c9f10839 0x1392546c4a105ee 0x2a3e25084650302)) (q (w 0x1f3a418c83104a9 0x176221ec3f3087a 0x28412a4a918982 0xa8416b813c9527) (w 0x2a5616f85c08543 0x1aea54bc4930b7d 0x14bc474469f8d3e 0x1a0c19e4a998652))) (q (q (w 0x166c194892c9537 0x17a43844a9d8bd2 0x2a7e29685d28e13 0xf8427c4aa189a6) (w 0x10c41e184329547 0x2a9614882628787 0x2822553c28f04c5 0x8dc4e74aa9891e)) (q (w 0x2aae1498a34939f 0x2ab620c839d0835 0x2abe32f86d70a09 0xcda558c36d0f3d) (w 0x5ec2724ab39222 0x2ade2c8880e956b 0x10c24e7c303139d 0xfcc21d842f008e)))) (q (q (q (w 0x2ae60228432808f 0x1e6e280879b0a75 0x47255dc19709ed 0x2e440c4abd80a2) (w 0x2b064b285c0957f 0x2b0e15f817d066d 0xbd4562c177066d 0x2b261fb8418958f)) (q (w 0x24a2418c8310811 0x16e2565c36d07e6 0xe541cc84170ace 0x2b3e148858c959b) (w 0xcda568c19d09b5 0x9c235ac17d0d6a 0xf742a04ad385ee 0x1fc42e54ad5844a))) (q (q (w 0x2b5e25184e48fe3 0x163256cc3f90861 0x11142c64adb8bba 0x15bc286843295bb) (w 0x2b86242841695bf 0x2b8e24285df0f99 0x4b2572c0bf04c9 0x1362573c01d004e)) (q (w 0x29bc40644d9870e 0x2ba615c833694df 0x9ca575c09b0f6d 0xdc450e4aed8f8a) (w 0x14d250ec4350862 0xc0440e42118422 0x16443d94aef85fe 0x9923d9c57508c6))))) (q (q (q (q (w 0x2bc61208287018a 0x1fbe23185910fdd 0x2bce2a6854504e1 0x2bd604780a30c01) (w 0x166c19485dd13c1 0x4f6151813c93c3 0x3742c187c504e1 0x77a151c7a10f4a)) (q (w 0x16f42dc81fb053a 0x9a40a6835095ef 0x2a260b88a88829b 0x28ba33bc67704a9) (w 0x15a41064a2f87f2 0xbdc250884a841b 0x10fc4c74af98b06 0x2bf6222895e95f7))) (q (q (w 0x109a57fc499084d 0x15bc1324807900e 0x111c1488a3884cb 0x28d61488a349603) (w 0x2b72581c43f1475 0x12842e24b058522 0x5e456b4b078b22 0xe9c0fe852095af)) (q (w 0x2c26145807883fb 0x13ea585c48d0b79 0xe3423a4b0d877a 0x2c3e1498a4288eb) (w 0x2372560c4891581 0xe5c56648dd850e 0x1a662c18698959b 0x26fa3cbc46d0f2d)))) (q (q (q (w 0x160c54149bf8b36 0x26462ef89909507 0x271a422c57d1089 0x152449b49c78b02) (w 0x9e01383448a93 0x5321a2c5ed1325 0x5fc4d0414d85ae 0x229e2b988a6926f)) (q (w 0x230a0f2c1e303c9 0x12b41d948c38442 0x264e2c18aec8767 0x9f2403c57f100d) (w 0x2bec499427d850e 0x26862ee8a0e9267 0x8c611881d90465 0x26fa119c3f713fd))) (q (q (w 0x15fc58349bf8bba 0x9e146802693ff 0x792146c32512ad 0x15dc37e41e58ae6) (w 0xece1e783b2864b 0x24aa37ec2871265 0x2c065492b80fe 0x11841c140cb800e)) (q (w 0x2444e2493388ae 0x7e4526841c8123 0x20944f385c10ace 0x255e24980c505ca) (w 0x5524e2c3a70a41 0x283e2e081fd83fa 0x2bb6201883f1205 0x2c1e1f4857506b2))))))) (q (q (q (q (q (q (w 0x2292588c1c104ad 0x15d42ab855d09fa 0x2c4e2ef8870914b 0x2c562ce84811049) (w 0x163258bc39f0b81 0x1e844c94b19850e 0x2bd449949938f4a 0x2c6e2be88bd0812)) (q (w 0x2abe2bd8aaf04ad 0x1eee08c87bb0f29 0x2c7614b829904dd 0x2c7e1ed85131145) (w 0x12ca590c0d3084d 0x1402259c64b0d82 0x15742a583570a2a 0xfe61fc84368d83))) (q (q (w 0x8fe070823f04e5 0x4aa524c0bb1491 0x2b92591c0ef0156 0x1e12528c0bf14a2) (w 0x1d4a3c2c4a90946 0x1d3e3c2874f0942 0x39425783031095 0x1996332869c8ea7)) (q (w 0x13da3c2c9230a1d 0x17744384923961a 0x2c9624685be961b 0x2c9e101820b0a81) (w 0x24b2594c43915c1 0xca40374b2b8636 0x8dc488833480df 0x2b72488c2f70b02)))) (q (q (q (w 0xd40744b2d8be2 0x172a074c27104de 0x12ac2e24917922e 0x1a0c19a44ab8b2e) (w 0xf841c445c58e0e 0x177c4ed4b2f87c6 0x35c0bb811c9663 0x139c1c684e49667)) (q (w 0x2b1617d8ac4966b 0x22b22aac55511c1 0x17242a3855502f6 0x72a470c2fb0952) (w 0x180259bc5ff0c8a 0x2340ac815b0066 0x56a046c09d0286 0x2bd409a81590066))) (q (q (w 0x1af40468475011e 0xeb41c186490c5a 0x18cc27284e7166a 0xcdc34087ff0cf2) (w 0x210c2e4859911c2 0xbec2e5817b0f22 0x28243ad40338952 0x1ffc27284550eba)) (q (w 0x5ec04283370d02 0xcc2bf84a905f6 0xbec2aa817b115a 0x23601985450952) (w 0x140209ac09b1159 0x139427384010a6e 0x19ec34087990ffe 0x15442e58337115a))))) (q (q (q (q (w 0x15540198545011a 0xce17d817b0952 0xcc3898683066d 0x54a019c17b05f6) (w 0x240128021027e 0x23621f8a388043 0x286a0a1c3db0a81 0xde20acc49b08ae)) (q (w 0xe220adc3cd06ce 0x291c4d6852d08a2 0x27643f583a30bc2 0x104c24b43ad85b2) (w 0x53413484eb0803 0xa3c2c6845106a2 0x1fac1d185e1161a 0xeb418781f903e6))) (q (q (w 0x100223ac2d913b2 0x16340a6826912a2 0xe220a6c2d9051e 0x1fac1d184018a5a) (w 0x13ae23a82d913b2 0x1f8c042828f04d1 0x1cbc39584a30af2 0x394275847908fa)) (q (w 0x1c9c3f584550b06 0xb644ec81f9062a 0xeb4187831b0e42 0x42428483f889d7) (w 0x98413482450196 0xa3c0a689ab06a2 0x1fac1d1859b0bc2 0x13ac39682d913b2)))) (q (q (q (w 0x7cc0fc84750ba2 0xeb418a830f0636 0x552065c2d913b2 0x2c5a0a6c15302be) (w 0x24c39f415f873a 0x5dc06b87ba8747 0x7640ee82e8875b 0x127c24d869a87f3)) (q (w 0x15f415b8a9288eb 0x14de1aa887289d7 0x8dc2c180dd04e1 0x17462c88b068a8b) (w 0xb0c23785130815 0x17942ea440b8afa 0x192606e84248c67 0x1af613985611505))) (q (q (w 0x2ca2390c0e1084d 0xfcc543472787e6 0xbcc40e472b890a 0x201640283348e5b) (w 0x24b2421c1870675 0x12455c48e1864e 0x181e23186068093 0x172a429c8530a89)) (q (w 0xbdc54687c50d42 0x105a496c4a101ba 0x13824a8ca8706c6 0x211250dc3db0942) (w 0x2e40954a938136 0x145c28a881c9573 0x2396472833c960f 0x1f0c350c7c50d41)))))) (q (q (q (q (q (w 0xbdc06e8ab7162f 0x22942804b298afe 0x22f2452c6090daa 0x1a723f3c5a90fce) (w 0xaac12a45c58b8a 0x19262508648966b 0x140259cc0d10231 0x94a0f5c50503d6)) (q (w 0xd6442242398472 0x117433a45058136 0x1ec331467586b2 0x112c2d44663802e) (w 0x11641e84b3b8b26 0x16aa59ec4e509ce 0xcd259fc5950566 0x2ba25a0c2bd0442))) (q (q (w 0x11842744ae9830e 0xc401786bc9687 0x185432046bd81ba 0xe361c68542968b) (w 0x19425a3cb450395 0x4c2178c2f905e2 0x7420f4b49803a 0x3943e286989697)) (q (w 0x119c1ec47c58946 0x3a4002861a87b3 0x186e0d38ab881d3 0x226a3fbc3590fed) (w 0x18343fd84eb0ac2 0xed41d585409137 0x2cc62628b309573 0x11ce32786bf08e5)))) (q (q (q (w 0x16aa327c31b1395 0x75c33946bf8b2a 0xd9c1c142c7858e 0xad40df82508ce7) (w 0x2d3e1708998969b 0x2d4605b82851079 0x1dca35fc2b10d7d 0x1cca3a2c74516a2)) (q (w 0x32e39287310196 0x1cc62de88970695 0x1dce2c789dd04f5 0x9ec185831103bd) (w 0x1d163a287328617 0xea61d483b10a75 0x225e236845d0d35 0xe3211cc2b30471))) (q (q (w 0x2ae422584730722 0xe4618a89ca871b 0x175a126c24d0ddd 0x1d943b3859b062a) (w 0x1dbc3b385e10ede 0x38607081388897 0x1d243b3864f0edd 0x11ce17986508273)) (q (w 0x12ca162c5fd0589 0xbf6577881d05fa 0x1db209cc1390ed9 0x65438a444b8896) (w 0xde20c9c193033e 0x1d1a1d5c3af0756 0xca40ef44b38f96 0x193e15c85b28bc3))))) (q (q (q (q (w 0x94a377c0310851 0xad432847498ab6 0xafc39b4765855a 0x39c1b484288ecf) (w 0x1f2e41487368edb 0x1fa2414c5130a0d 0x2a223f4c5df1116 0x6bc3a549cb81ae)) (q (w 0x2cc43a349dd832e 0x1d6255cc7610eae 0x2d4e3b087570722 0xc76191831d03bd) (w 0x135a065c0cb0e51 0xc8e4d688e9078a 0xe22474c4810711 0x1d525aac4cb09a6))) (q (q (w 0x2d5e3ab873716a2 0x2d6615a81bf04a5 0x72a0c6cad50319 0x8fc0708ad58412) (w 0x2d6e2b68278847f 0xb5616c82d5076d 0x18021adc35b0a6d 0x171a1dbc08b0132)) (q (w 0x275c19a45378a4e 0x14f6293853c93af 0x77a5aec97f0695 0x111c0954b5f83f2) (w 0x23142a04b618352 0x1cd454787508a83 0x1d0c04a872e918b 0x2a3e06d85fe8e5f)))) (q (q (q (w 0x9040fa830b0425 0xd6402883a496c7 0x2d9e1ad840896cb 0x20e2585c5e91615) (w 0x98413181bd010a 0x102447187b696d3 0xf6c41d48e387d2 0x2a343ca483b917a)) (q (w 0xb944a64b6b8942 0x174623185d0929b 0x2db623281811075 0xe6427d8ad109e5) (w 0x1b3c2dc8385070e 0x2dbe34186ec95a3 0x15e449d88370dc9 0x26fc2908a0a8dcb))) (q (q (w 0x1ff63fe8a1a8a43 0x1a444b04837917a 0x29ea49dc6ab00a2 0x149c59b4a7b8af2) (w 0x46c3b685c7009e 0x1a9431387a10fa2 0x2dc606e85830d5e 0x238a5b9c2e50dc9)) (q (w 0x2dc2471c09502fa 0xf5c138826d0ab6 0x19bc06e858305ee 0x5e43f64b718d5e) (w 0x11ec245838896eb 0x24e649c840288f7 0x24e441f85571205 0x240e28985750806))))))))) (q (q (q (q (q (q (q (q (w 0x29ca5b7cb6f0675 0x128c5ba4b778636 0xecc345815a96eb 0x89446c811c8d17) (w 0x87c19d4b7980a2 0x14ce29985da96f7 0x160c3b6836906f9 0xdf61be8a8296fb)) (q (w 0x2bda4fcc9f90239 0x166c5068b0d042e 0x2de60c18b7896ff 0x2c4a5c0c52f1115) (w 0x2dc5b94b138a5a 0x24e61ac893896e7 0xe225c1c4490b19 0x21a44544b858912))) (q (q (w 0x12b62568367156e 0x70433b82f913ad 0x1abc3068251169a 0x1024422867b0e1a) (w 0x87c29e48458afa 0x21a6026811a8a7b 0x211430f88a981b6 0x275e1f483590a0a)) (q (w 0x102441c824d0d49 0xda4439424d8afa 0x2ad62518ab49073 0x231a5c3c68d1199) (w 0xbc30248c78312 0x240a302c36916fa 0x824183490386b2 0x20c62be8830860f)))) (q (q (q (w 0x60c028822511c9 0x2e260bb811891cb 0x2aea5c5c3591061 0x156c4eb4abb898a) (w 0x15fc04d83e91062 0x5dc17a87aa93af 0x2e3e1608306971b 0x11d2205c5490815)) (q (w 0xda458d44758c86 0x56e0ad8549919a 0x18dc0c6c18d0675 0x2cdc2f9821f0a4e) (w 0x1b9c44480e10eda 0xadc341866f0f42 0x70435786a50d56 0xfa441a84091062))) (q (q (w 0xbdc11b83590afa 0x220c4cf46378fae 0x624112833a9063 0x87c293818c906b) (w 0x1c4459b86830dce 0xbdc407870f0e26 0x1e520c6c5f90c76 0x200c41a463b8d3e)) (q (w 0x21121efc3df0312 0x9362af855b049a 0x46a1adc23b06b6 0x36c30f86b30dde) (w 0x1bbe2ff82f08d3f 0x11ca387c23715a5 0x12343f4447385de 0x15fc25783ac8e23))))) (q (q (q (q (w 0x1fa654d86ec875b 0x5f4275865b15d5 0x7a41634835846e 0x21160c488ba858f) (w 0x2d9a2fac5f50ccd 0x1b1c36287fb0766 0xfa40ac83db09ce 0x111c27c41598afa)) (q (w 0x1fec34885489107 0xd641f486b30d6e 0x1ade19985428a93 0x1eec06980db02b1) (w 0x35c5c44159830e 0x187c3fd893c8f77 0x26c2be83e90f76 0x2a6e44585bc9177))) (q (q (w 0x2b4e269852d1619 0x17ea474c49511d1 0x115435d85bd0c1a 0x15f41f487e3084e) (w 0x17d22fdc5830136 0xbb43d5854509be 0x166c2fd84990bae 0x160c04d857d07d2)) (q (w 0x1f8e10788268beb 0x2bae39180790ebd 0x286a5b3c2df1615 0x2bd43fd89330d8e) (w 0x152444083691636 0xd641f483db0d16 0x1c8c1498aeb0d17 0x5bc52a87309103)))) (q (q (q (w 0x286c273845508ca 0x1fec3e886c707b6 0xfa41ac84090d4a 0x1284149857f0afa) (w 0xfa43fe84068e63 0x22043988aea8ffb 0x1cc63ac87230526 0xb744bf830f14b5)) (q (w 0x148252dc59b1103 0xa4c39b885103e6 0x1d8c52dca5b101a 0x12cc5a94af58142) (w 0x1abc176831b0cde 0x115422884070bae 0xff44df87df092e 0x166c2be85a707d2))) (q (q (w 0x1e452d81411102 0x2bd43b1859b0526 0x26b2259c7310e46 0xf162cd85d5078a) (w 0x1122259c4b30eb1 0x262c16a8a4309da 0x20da398c725051e 0x69c507483787d2)) (q (w 0x20dc22a84650e72 0x2864552498b8ed6 0xa4c4c582d504d2 0x1b961ac86e485ab) (w 0xb56149807905a9 0xfa416a86e50edd 0x20dc3b542d58526 0x1dbc3b584651317)))))) (q (q (q (q (q (w 0x286616f82d90e72 0x1cc4149807905aa 0x26c216ac42107fa 0x13b616c899709da) (w 0xa3c2108a430892 0x115441347258e4a 0x83c4cb876f1316 0x49450c83510696)) (q (w 0x1c941498b0f00f2 0x83e25983fd05aa 0x160c25180e50c69 0x112c09c876b0e72) (w 0x494176845104d2 0xd441a4849702de 0x14840f981f910a2 0x169c40689bf0fbe))) (q (q (w 0xa4c58784470b86 0x166c065888107fa 0x12cc2d3820f0b86 0x17ac3ac40cb8eb2) (w 0x1022065c0cb024b 0x18343fd86ad09fa 0x1aec35986b90ac6 0x8dc2fd87950b1e)) (q (w 0x26c2be83e901ba 0xa3c14487550eae 0x10841fe84491486 0x15fc2f580cb021a) (w 0x2d1209cc4a109ba 0xbfc18081cb037e 0x18342a282730d5a 0x102430286af0cde)))) (q (q (q (w 0x15f42bf83e906b2 0x1d5c11b80dd0136 0x1c6449d840883e7 0x1634224834506b2) (w 0x10841fe81f30512 0x15f42f5810d07d2 0xb3449841f38136 0xc4c0cf8955069e)) (q (w 0xa3c276858c833f 0x17ac3aa875f041f 0xa245c141f383e6 0x32c09c81f2859b) (w 0x12bc181863a8273 0xb5606e85f483e7 0x1d8c16a82cd0ead 0x32c086842107fa))) (q (q (w 0xb3626e81390bd6 0xb343aa828f1705 0x32c086842107fa 0x25fa166c4dd0bd6) (w 0x17ac19f85d50a5e 0x8d435842d58b36 0x1e7412a875705aa 0x115440982ab12fe)) (q (w 0x20b41f4857d080e 0x5c408c861f0ff6 0x35c5b38737012a 0x1d7c2cd8b2b0e8e) (w 0x83c3aa42d58bd6 0xb343b1875f05aa 0x1d6406585eb0272 0x7140cb80208197))))) (q (q (q (q (w 0x167c2e081f9141e 0x2b4c195402193ce 0x83e0ec81db0273 0x29ea166c1f7119d) (w 0x3940f942d586b2 0x14bc52341f3846e 0xd1636384e0867f 0x25fc16e830f067d)) (q (w 0xcfe4088554861f 0x203a190c3210bc1 0x16741c4444b8fa2 0x125e145858c88a3) (w 0x295a259cb8114ad 0xb9c25944fd8a5e 0x16e44b286ce8967 0x1d1a2b1c1a90aab))) (q (q (w 0x114436745e193b6 0xc7618e865c88a3 0x1d1c2de8a991115 0x166c2708a5908aa) (w 0xfa41ac815a89c3 0x21b436387fb07b6 0x1cdc270815b8d92 0x138606583db11fe)) (q (w 0x2bdc4df84810801 0x2c3450682171116 0x23fc39b84e10932 0x32c3b183db0b36) (w 0x13861cc86ce8803 0x158e223848d0ac5 0x17d622381a909f5 0x1d5a14ec29d05d1)))) (q (q (q (w 0xaac3a38a570fea 0x2c2c0ec8a9d0a5e 0x2ae22fdc59b0e22 0x1cdc2d388351176) (w 0x32c2be875f0bf6 0x1d5c11b8b8a8c0b 0xadc30287231612 0x15f41f485fb0e6e)) (q (w 0x1d8c200875f0196 0x138627085b88c0b 0x28439185630e6d 0x1d7c2cd86050136) (w 0x2022200c4010ec6 0xecc47d45638b1e 0x139a302c367079e 0x12841ed818702b6))) (q (q (w 0x4ca31ac7230ebe 0x34c03e8795089a 0x14f43b2862b0bfe 0x170412685111622) (w 0x18343d086e70d3e 0x1aac3fd82ab055a 0x10244eb86af0d4a 0x15fc2be83e906b2)) (q (w 0x50424680cb075a 0x32c20086350e46 0xadc1ac89d680fb 0x1004391807d0e6e) (w 0x2c44029407d8196 0x1abc309835b0c1a 0x21144998795005a 0x18142a488310812))))))) (q (q (q (q (q (q (w 0x15fc1f4835902b6 0x1ff422b83db0942 0x4343af81338afa 0x2c2431b875682b7) (w 0x1f4086815b09ba 0x1f606584010afe 0x2df20adc68b0ebd 0x6341ac863b005a)) (q (w 0x7cc17b858f0932 0x1d5c56884f7046e 0x111c584848d0352 0xfa4210815b09ba) (w 0x28c065857f0b86 0x1cdc04d8723011e 0x1f6200807d0142 0x566250857f02b1))) (q (q (w 0x4ca0adc21f0ec9 0x17743b180cb02b2 0x1a2c03e85e90ebe 0x17a42ee87630ebe) (w 0x235203ec75500fa 0xcfc4564133816a 0x63629687b882b3 0x8dc17b880504a9)) (q (w 0x93621c872a83e7 0x12aa037c4d300dd 0x179c595433f8afe 0x3862c180e086b7) (w 0x29da200c5810e1d 0x15ec58843418682 0xaa62bb82a88957 0x2d622a4c5790ce9)))) (q (q (q (w 0x15cc41445e78af6 0x184e2bb8a308c0b 0x2402315c5770c9d 0x160c3b646358ae6) (w 0x18ee2bf87528c6f 0x4d2327c0d51719 0x15a43b941358afa 0x1a2e2c186bc8ceb)) (q (w 0x13b211fc003047d 0x1c4d744ed8bda 0x15a42df856f13e2 0x314134849304c6) (w 0x17a448d469f85ca 0xd0614183408d5b 0x2daa35dc5811259 0x160c11f46bd8afe))) (q (q (w 0x1c3e06b8b74847f 0x1d8a388c573163d 0x1482392c07d11ae 0xb944a68a0b03f2) (w 0x60423284e88e57 0x1ce61ac892e8e63 0x2a2c39b87090ebd 0x1d4e06580dd11c6)) (q (w 0x2dcc5758b6d0e6d 0x189c3a987230522 0xd642bc87390d5e 0x17742cd80cb07d2) (w 0x1f439287570ec6 0xb9424689b08e4b 0x1dae3fd87388ea7 0x155c2cb8b0705a9))))) (q (q (q (q (w 0x1f442e585c90a4e 0x101216ac7390d4a 0x166416a476d871a 0x1f4421185c906ce) (w 0xfa439c86a50f42 0x1dac36342d58afe 0xfa4391818709ce 0x2db45ab44238ebe)) (q (w 0x1d7c25083db0846 0xcea211c0cb07d2 0x141c17685c70a72 0x1b5c0de8a670aae) (w 0x1b945b486830fa2 0x1aac0be86a911a2 0x1cdc43b86af0d4a 0x25e41ac85790e72))) (q (q (w 0x2bac1d687470ea6 0xfa421184dd0bd2 0xa1c2bf824b0196 0xb521d6c7570482) (w 0xeb417b875f0942 0x2dc439c42d58196 0xeb61d680cb07d2 0xeb4391829115d5)) (q (w 0x1f439282d509ba 0x60c028811e85ab 0xadc5858736875b 0x90c5af44238556) (w 0x1ac44488261101a 0x5f408c4261850a 0x9861208260850b 0x1cda0acc159066d)))) (q (q (q (w 0x21441e86b1812a 0x128423287ec8e4b 0x1c94399871f0afe 0x1c96042883d07d2) (w 0x1c7e0c081870e3d 0x84c066872f0e4a 0xcbc0428287107a 0x1af43b147258196)) (q (w 0x1c8c065875701ba 0xb5403e875f0e4a 0x4345b687448d7b 0xf6c52c472584d6) (w 0x109c3d086c5118a 0x10843a787250afe 0x3c40668b5107d2 0x214065832f0426))) (q (q (w 0x15fc03147258516 0x1c943c487430ea2 0x2d4410980cd01e2 0x214065807d065e) (w 0x18e35e828b05aa 0x1cdc38c82e500b9 0x2db43e583df08aa 0x1d5c3eb82f7106e)) (q (w 0x32c250808507d2 0x1f4031875f0ec6 0x90a02ec2d50d7a 0x7e4134406385a2) (w 0x3c643b81df101a 0x209422a83e91075 0x25439b85dd0b36 0x32c16a8723030e)))))) (q (q (q (q (q (w 0x1d1a0fcc05d00fa 0x19bc3d087c51532 0x119445e86af0d4a 0x1b9407882e50e6e) (w 0xfa413080630eae 0x17740fc82910196 0x17403e82d5010a 0x134c194853283f3)) (q (w 0x98602a81288427 0x7640ed81390789 0x2c544df85210712 0x235c2ee872f05ca) (w 0xbb407289728273 0x2c342ea87510932 0x3c43a1852f1532 0x4e414880630e56))) (q (q (w 0x21446b87710b06 0x7e42ee859b05aa 0x32c197805d00fa 0xb9458a802080bb) (w 0x862f4848d0e12 0x2c04031c6b10e45 0x17416a80850042 0x149c2e6402180fa)) (q (w 0x5541668b2480bb 0x1f6172848d03fa 0x1402065c6970259 0x1a2c08e40f1960e) (w 0x19f43d287a10c42 0x87c32941398cf2 0x10020fec22103f3 0x12dc1c442cd8cde)))) (q (q (q (w 0x11e425c84f685ab 0x21dc4db81de8653 0x173606684008a67 0x95a358c7bd0231) (w 0x1af611d80d3150a 0x176178805d0ca1 0x1b961f880d30d61 0x17615682b500b9)) (q (w 0x3405883f711f1 0x74607d828103a2 0x2d3412881c10ced 0x56c02e46778af6) (w 0x174178833680bb 0x2d3406d804f0bfe 0x189c3068119023e 0x1b9427386d10d06))) (q (q (w 0x10843b188f70afe 0x27b2372c3db030e 0x148c1c4853b091e 0x276c2ea83c50996) (w 0x1b9c3dd8747064e 0x1d6c36886cb0c4e 0x1782193c59b0042 0xc9c2738a590932)) (q (w 0x14da193c6e50bba 0xf6c19345e18ab6 0xd8a193c755030e 0x6b406184171582) (w 0xadc21187370ace 0x12142f484430556 0x95417885e08dcb 0x20b42ff8b4d0cee))))) (q (q (q (q (w 0x19e433d80d30fa2 0x1c64372833d11ce 0x1d6c028804f009a 0x17862bf857b0042) (w 0x1cdc2b480c303a1 0xbec15b84230e8e 0x1a0419d833d05da 0x1d6c2f0811f0c4a)) (q (w 0x34c37741d18042 0x189433d8119066e 0x13433b8661105a 0x36c47745e1809e) (w 0x1e8433b825506d2 0x47c30f861d105a 0x89438c86e50bc2 0x1d6c0e88221043e))) (q (q (w 0x7462bf857b0042 0x1d1c56683290711 0x5bc0bb84fb1246 0x27d438c45e1890a) (w 0xe9c11680070032 0x3244728385159a 0x1b3c1fb83f903f6 0x264440985fb0846)) (q (w 0x1d8c2cd8b3115c6 0x121437985e103a2 0x1d7c2bd84430bd2 0xc9c19780210eb6) (w 0x663ab87230eaa 0x74623e848f0711 0x23f20fdc54109cd 0xa2435643278162)))) (q (q (q (w 0x139c3c68118874f 0x150625180d70847 0xe4624c839111ed 0x1440cfc19f0e31) (w 0xe442a08a130e8e 0x67c3a343918842 0xf6c1c88179030a 0xa242f586ad0ebe)) (q (w 0x843ad87570eb2 0x124c54a40198032 0xe4618787de833f 0x107a00cc0190e45) (w 0x8a441345e1804a 0x128433a45fb869a 0x166c36187cc8ceb 0xcdc0ad833a8d87))) (q (q (w 0xbe429b415b85e2 0x16c061815485f3 0x130c035816a8dcb 0xd2c3f1835082d7) (w 0x87c0eb83088ddf 0x1b4425088a08613 0x28941dd850e8e13 0x1cae1ea853a8e4b)) (q (w 0x1942397c22105e1 0xcf2157c2af0576 0x1caa15dc3370e5e 0xcfe19f83830a2a) (w 0x704255835d1045 0xfbc360869a8a2b 0xd8a1f7c42710c2 0x7543b2472b872a)))))))) (q (q (q (q (q (q (q (w 0x17fc0adc15b0576 0xbb45ad850e83ab 0x201c18c83650a46 0x1e843e88427084a) (w 0xc041f88b368e5f 0x1e841518993084e 0x26fa3a2c0dd0b06 0x109c1c4854b166a)) (q (w 0x28341e284990996 0xdea265c7890bba 0x72c2748369071e 0x193440e864307a6) (w 0xcf21bdc49b093e 0x78e15a825103c6 0x4345837b10c1 0x160c32686430396))) (q (q (w 0x9cc0c381e301ba 0xbbc11b80dd0b06 0x1d420f1c54505e6 0x3742c181e30996) (w 0x151417682370d32 0x19bc38985c883c7 0xbd40bb885284a3 0x132e356875a86f7)) (q (w 0x1e8430f882d03c5 0x189434086230d22 0x1e9420086270da2 0x1d7c06e8a8b0c3a) (w 0x6413582950996 0x11420f1c7590042 0x121427d892307c6 0x5bc3ad87190886)))) (q (q (q (w 0x37408d811900a2 0x2b341c444518042 0x68c19484fb1246 0x1d6c3a38443090a) (w 0x78c010863b0bd6 0x6430e87d10f42 0x1d8c24283908653 0x78c01083290eb6)) (q (w 0x78c2f5801908a2 0xbb412885448653 0x124c2de85fb0b1e 0x5fc38c873705be) (w 0x46c08c805102de 0x843ad80dd0b06 0x14543a242518942 0x192421380370a96))) (q (q (w 0x20b43cc87a11326 0x1284128861f0c3a 0x9462f580dd0b06 0x464228c78d115d) (w 0xe4439b845502fe 0x1d7c128876314ca 0x6406e80210eb6 0x663aa832903c6)) (q (w 0x78e15a822103e5 0x19342ff8643047d 0x6600c872284a3 0x1cf2194c4931535) (w 0x1b743e344cb93ba 0x152e2498819083e 0x25c06d810f03a9 0xd5c41c40db8112))))) (q (q (q (q (w 0xfba2fdc38106fe 0x19e433d87a10f32 0x1341b4842a8c77 0xaec29382ae8857) (w 0x37457c42bb867e 0x1d1401b8648867f 0x128406e87a11326 0x1d1401b84248c93)) (q (w 0x1a663d080dd1326 0x75631d836903a9 0x17a431dc4430de5 0x2143a2c75f0dbb) (w 0x61c0ea474f8032 0x25c250857f0eb2 0x1f4440383b10112 0x7563d084a1084a))) (q (q (w 0x1d6406d83db1005 0x36e0ea810f0942 0x1d6436281871141 0x1d3c00c80db0942) (w 0x756249873681b7 0x7344bf8349104e 0xbb42f582890e5e 0x1e842bf84270632)) (q (w 0x1d143ab87d10942 0x15bc16e830a8633 0xd4c0ea841d0b7a 0x15fc144867510de) (w 0xf6c3ab84a10bd6 0xc640668111021e 0x21404987450fa2 0xa2452a86ee83ab)))) (q (q (q (w 0x1b1450d84550bd6 0xf6c273816f0eae 0x1d140ea86c50942 0x6406d8093010a) (w 0x756010875a81b7 0x15fc42540db81b6 0x100454686690617 0x3743ac84a105ee)) (q (w 0x139c0b78a0e8633 0x124c16f86490d8a 0x24c04283db0e6e 0xc642f584a1012e) (w 0x75406d80190e9e 0x2a6419440db8eaa 0x13f419443198b36 0xca62cd84930d86))) (q (q (w 0x1cda06dc0db0ec5 0xca62ee83290126 0x264a1d8c3190e85 0x139c17986c5166e) (w 0xaac24c88530856 0x166c36185bd1312 0xe4439e88df01ba 0x24c39d83db03a2)) (q (w 0xc6454c8089012e 0x21436e85dd0762 0xc661948ad30126 0xec61c2838709ad) (w 0x16f4169870b0d9e 0xc6439b849314ca 0x36c2cd85dd0652 0x24c04284210dba)))))) (q (q (q (q (q (w 0x1d5400cc1d50032 0x17cc30b80a481b7 0x7561f88720814b 0x1c2a06dc0db0e45) (w 0x156c17c43198762 0xca6112871885f3 0x2b82032c06500e9 0x2b342b3807586c6)) (q (w 0x2f409184fb15a2 0x1b7435684850bd2 0x924140442b888a 0x13f61fa84168503) (w 0x185e3d287a10f89 0x148233ac445161d 0x23d41bf429d853a 0x1b3c1cf841e86ff))) (q (q (w 0x1632377c59b0f9a 0x269c2dd470b851e 0x104c55382690ad2 0xb6414789b1091e) (w 0x159c20b44138e16 0x121454380748b77 0x73c1b7850e80eb 0x1fc06445318a62)) (q (w 0x1c8622284968e17 0x2c14390820f0539 0xa242c6420f878a 0x48c2cd8554878b) (w 0x1bcc35684850856 0x159c03a442b8886 0xd0e1a184fa8aab 0x57a397c5bd09c2)))) (q (q (q (w 0x1d420b8acd0686 0xd0e242872f0ace 0x16f4515856715c1 0x974063872f94f2) (w 0x15523a2c4850e77 0x155624284e1159a 0x13a23a7c4c11625 0x26c2234c3d308d2)) (q (w 0x1a84185476f85b2 0x39618180e50f86 0xc2e30b86c51569 0x16f2350c1ef0459) (w 0x88423945bb8b76 0xf423b8c33d066e 0x1dce27384e508b6 0x2dea04ec09d0a29))) (q (q (w 0x1a143b882af05e6 0x1e261b383ee8a2b 0x14523c6c02f0bf1 0x17fc157451588d2) (w 0x1e5606e8400855f 0xadc33b82f904a9 0x4ee1fa813a85f3 0x9d21f8c3f11641)) (q (w 0x190432285f70122 0x9d63c484248123 0x1bdc39b802b05f1 0x99a17cc0b9010a) (w 0x20023c4c5bf134e 0x1cdc0c082f7056e 0x124c3af88f70ec6 0x19523dec42108aa))))) (q (q (q (q (w 0x2c1439145fd8bfa 0x189c45c8b628cab 0x139c50986d1010a 0xcdc2b1880e8f87) (w 0x1b4436286830fa2 0x189c384456385ee 0x12640fd4709823a 0x166c2ea89ad0a46)) (q (w 0x1b1430b874683f7 0x11540e8899515a6 0xc6454c85328f8b 0x1b0c36785bd05a2) (w 0x235c2cd87570f8a 0xcbc21086550ec6 0x742168c75f01b6 0x1c52107c493041e))) (q (q (w 0x7ea18cc1810312 0x19418c83db0652 0x49c006829d0646 0x2b405e80b90246) (w 0x138437789c5070e 0x10843e686c30d9e 0x2b742228b05065e 0x83a032c75f0b36)) (q (w 0x152a032c065065e 0x1943b141278172 0x1114093406585a2 0x139a093c95701b6) (w 0xf6c0c087bd0ac6 0x1c843aa87370eae 0x128409385c301b6 0x180415d41fb80ca)))) (q (q (q (w 0x1f0c026804f0bfe 0xfc419f8757050e 0x1e843e883b30dce 0x1b4436286cb0d06) (w 0x1cdc1ed818709ce 0x12842bf85c30caa 0x1d7c03281fb024e 0x257c55689ba80cb)) (q (w 0x11141348aa50ade 0x29345724127817e 0x16dc3f0841f0ade 0x111405f812705c6) (w 0x734531887a824f 0xa1c12088dd04f2 0xbdc3ab41cd81b6 0xe7c3c441fb8ec6))) (q (q (w 0x107c2b3856f152e 0x1a7c1728589137a 0x7ea107c493018a 0x1c220e6c2ed039a) (w 0x1c7c3b1875701ba 0x1d5c324881a853b 0x13c1ed876311ee 0x1c7c2108723053a)) (q (w 0xfc410f82ae853b 0x1a0c3d0833b066e 0x13402786d10d8a 0xf6c2bf87c309ce) (w 0x1d8c39b872311ee 0xa74143871f0842 0x177406d820f039a 0x49e1488126839b))))))) (q (q (q (q (q (q (w 0x3340cc828b0255 0xfbc17c832903f6 0xecc19e8337013a 0x18343cc87a10fa2) (w 0x1b1c36287470d06 0xadc27380330da2 0x108447b84450302 0x1d8c2bf83db0af6)) (q (w 0x4c45278a3e813b 0x1c6417d83de841f 0xa7639b81a50f96 0x107c14e8587041d) (w 0x1cdc24980b9064e 0x1d543b188f7013a 0x49c22285dd0842 0x196032875f039a))) (q (q (w 0x104c3ac409d824a 0x27604e806501b6 0x19404e86750eb1 0x1d1421580da80cb) (w 0x17a422186ad0dba 0x392032c0650842 0xbfc2e4409d895e 0xab412940e58b32)) (q (w 0x2cdc32081c10c2a 0x39c2f3857b0396 0x183444380e104e2 0x1b4a070c2370cde) (w 0xae4458412586b2 0x7361448a40824f 0x49a157c44115b5 0x462093c17705f6)))) (q (q (q (w 0x144c3d942bb8136 0x171c29c861285a3 0x196430687d10e0e 0x15dc11b825503e6) (w 0x1c42171c5810b22 0x16044e742f988d6 0xfa441f893c8633 0xcfe262894e8647)) (q (w 0x11e42ce83870d9d 0xa0c27683c487bf 0x244a141c0db0bda 0xe9c3bf43c58bda) (w 0x25f2141c283078a 0xfcc21c824d0192 0xa0e1448282874f 0x1d721e2c2891225))) (q (q (w 0xa0e14183ef8042 0x2c2414185ed0789 0xf162b5850e8507 0x4221f8c4bb1545) (w 0x151c2d94413800e 0x14942e5442b8b5e 0x542024479894a 0x1b443138099023e)) (q (w 0x4ea299c6c70ff6 0x4c08c413b88fe 0x20545794013823a 0x152e17b8865066e) (w 0x18841eb80130c01 0x158e33c867d0f4a 0x1b1408e807309cd 0x1ce06e82a30c3a))))) (q (q (q (q (w 0x9b4009878d0239 0x1b44337862707ae 0x1cc24f838307b2 0xac410e864d0ca6) (w 0x2a0419b833b057a 0x21ca039c0dd0b06 0x4c08e83d9005e 0x1ffc1eb826d093e)) (q (w 0x1a043d282a30c42 0x2a0403986790cfa 0x1932039c0dd0b06 0x266a10ec51f13aa) (w 0x1014203802d002a 0x208200ac119023e 0x16442e2402d818a 0x142421743d985ee))) (q (q (w 0x101e2eb85d90ace 0x125a28fc2b70065 0x251224bc4470bde 0x7bc0ef85a3053e) (w 0xc54146834f0696 0xa7e235896683bf 0xb5c1a583411269 0x5c59b4341835e)) (q (w 0xcd22ccc03500f6 0x1e2c258459d8572 0x107c22a842a8963 0xd8a27fc35309fe) (w 0x28c07445a3955a 0x50a047c237011e 0xd9c21240a396de 0x118c092834481d3)))) (q (q (q (w 0x10962fe8226868b 0xd122d7c5130855 0x140c255434587b6 0x7042bd882d0f32) (w 0xe5e1cb84f68a07 0x32427d814b0e5d 0x32624286f30aaa 0xcf22d9c47709ed)) (q (w 0xb22e2c2250306 0x10e4064402d890e 0x10e642085008193 0x171e25e843f085d) (w 0x17f63b882bd08e5 0x185611b82b91565 0x1b1a052c4630149 0x18aa324c8af024a))) (q (q (w 0x147232ac7ad0a26 0x2642ff451d88da 0x10ec20d46758116 0x1b4e2f289aa8d87) (w 0x144c1ac846f0815 0x1bbe24384168817 0x119c22c849f1039 0xb040df87488de7)) (q (w 0x42a384c57b0552 0x9043c78215098a 0x1c7e2ba87e6842b 0x1c861ed8125170d) (w 0x1ce4283824f114d 0x15f43fd87990f5a 0x1564214472f86b2 0x177c1ef47458a9e)))))) (q (q (q (q (q (w 0x155c2a389388bbf 0x2242fb45478ab2 0x1dfe2f18aba8e93 0x1e2655689bb0835) (w 0xbbc379478b84d2 0xcdc27484e7040a 0x11d40ea4205867a 0x16d413141d5847e)) (q (w 0x1fdc20144758ad2 0x100e2bc87fb0f32 0x2bf22dac56f0f15 0x13a22d1c4450b46) (w 0xa42f046f388ce 0x8a611482da8bc3 0x1e362bb82b91155 0x2f400d86f50bc1))) (q (q (w 0x127c1e688f28deb 0x1ece383862a8f1f 0x1b0a3dec3f30d85 0x961f98029004a) (w 0x1b0e02680350239 0x1f0e248847f0711 0x17823e2c36d1251 0x17b41a147c79466)) (q (w 0x1c402c80768687 0xfe40da81ef0016 0x167c0a582e9074e 0x12142dc85c11092) (w 0xe141268a2b12fa 0x1c9c03a83a1072a 0xd0c21884bf0866 0x157421c400b87e6)))) (q (q (q (w 0x1e6454984090556 0x2b6202cc57d0ff6 0x11fc20c4075896a 0xa2c222812a8297) (w 0xfdc059841885d3 0x1b4444d86c68167 0x5f404988ac874f 0x28ec3c343f9846e)) (q (w 0x13c45a4443995b6 0x2b9225aca870836 0x293c00680810f12 0x20620c84f10256) (w 0x293c52684f1083d 0xfdc00681f515ca 0x12d2040c0810ade 0x20604086f504ca))) (q (q (w 0x174c13b850912d1 0x176225ac4bd0bae 0xcb42e3850904ee 0x10fc2f184b50ace) (w 0x18d213bcb03097a 0xcb62c887930fa6 0x1c7a0c6c5e30319 0x1c0436a85010aba)) (q (w 0x12d62b985910c6a 0x1c7a278c9250ba9 0x167e28983e90a8e 0x2872124c2491291) (w 0x1b1456b45c7909a 0x1b1c4ca45ed8546 0x3f400646f58ff6 0xa5207eca1d0206))))) (q (q (q (q (w 0x1c2a081c0f3020a 0x2c31d80c90162 0x23421f85e9049a 0x10cc1b8800c8017) (w 0x9360ba89f88193 0x4144ac463b87ba 0x1b1c3d686348e17 0xb1238fc5911436)) (q (w 0x9fa162c2ff0602 0x2c5c3c8472795be 0x164431a47878afe 0x24d411489548c6b) (w 0x10de08284368453 0x1f36027804d0bf1 0xb123cfc7b90f3d 0x61c03942c585ee))) (q (q (w 0x1f4e17b8a0680e7 0x1f5e22080f315b1 0x1f7e21d83f3085d 0xbee25482fb0b95) (w 0x1f86254817909cd 0x197226cc38509b1 0x12bc196422b8456 0x118c1f4870e8cbb)) (q (w 0x1f9e05e89828fc7 0x323fac0bd1695 0x11e02388eb00fe 0x2af23fbc4d906c5) (w 0x11c50447fd830a 0x20061f9843b150e 0x229a401c7af115d 0x14d2402c7990f5a)))) (q (q (q (w 0x180c39c4807842e 0x1e643fd83590a26 0x1d2604b87488c07 0x46a18bc0f3062d) (w 0x1574557480991b6 0x1cdc23785a8901b 0x3d44b648118ec2 0x204e082874681eb)) (q (w 0x1da1f7c3ef0eb5 0x28a035c06b07c2 0x1dc0dd481582f6 0x20662f18b188377) (w 0x13520d9c1b307e1 0x9ca26ac385070e 0x1ce240dc27115aa 0x18fc2f9867507da))) (q (q (w 0x18fe026804f0c7a 0x225c04580990bf1 0x37444a826c8ceb 0x17ac555482187d2) (w 0x1c2e25f870a9047 0x4ca264c4c90fad 0x6840b54133834a 0x1f5e2bb8b3e82d7)) (q (w 0x1bba072c58101c9 0x13040c646ef8886 0x2762bf809c831b 0x168a3cfc4cd0f3d) (w 0xd9c3c745a3817e 0x100e1ac84028f1f 0x1af22a0c1790a81 0x128c2f646bd8112)))))))))) (q (q (q (q (q (w 0x49e2bb81268947 0x3822f6c0510c75 0x26c02c40e18b06 0x14560c0851480b3) (w 0xeda175c1d905d5 0x18ee08f811d01b2 0x2a2a412c3d31685 0x13c02689b313ca)) (q (w 0x61c34d83830c76 0x209e230845708c6 0x13430083b71671 0x95231dc63b009e) (w 0x552414c2370aee 0x1f6a418c48d05ca 0x9c23edc5770586 0x1dfa14bc299052e))) (q (q (w 0x20214cc4870886 0x2c45644081817e 0xebc10482fc906b 0x2a0c2a28273084e) (w 0x160c11b87a50f42 0x17bc1a542fd81ba 0x24fa41bc28f05ae 0x20c241cc4bf072e)) (q (w 0x17c006889300b6 0x774116405b835a 0x25ac12a405f83b6 0x1d52116c23704e2) (w 0x12e42d94831959e 0x16ce17689b48973 0x14453a88d30235 0x20f61f487389077)))) (q (q (q (w 0x238241bc95d106d 0x15a42e948418bc6 0x13c4106822e908b 0xc541a7834b03de) (w 0x168c2b78a5083df 0xb7616e8a6e841b 0x20da1a7c68d12c1 0x6bc16b828f0bde)) (q (w 0x5604a801489e3 0x126c1c183d10de5 0x267a1e8cb3d093e 0xd9c4f7449f8096) (w 0xac411e8ab28b47 0x1ffc2b183d0847b 0x241c34081c90563 0x160c06e821f1086))) (q (q (w 0xac434041c9830e 0x4e2158c58301ba 0x2084053413981ba 0x47408c802f0062) (w 0x4001858301ba 0x9c401b88ee8003 0x18743d287a104da 0xafc0eb86190002)) (q (w 0x2d0419d8337043e 0x3742c1823d0272 0xbe1b0841e8003 0xf8c26d85e309f5) (w 0x2502053c385070e 0x161c4c241d7832e 0x8742fe8b7a8ac7 0x22c02687cd0bfe))))) (q (q (q (q (w 0x189c3d68a8b023a 0x22bc36886c70d06 0x11c4fe421d8aea 0x119c342404787e6) (w 0x19f436485fd132a 0xafc17c45fd830e 0xbcc42142f98302 0x8744d9864d043e)) (q (w 0x1b4434188c30a66 0x22bc36387ad13aa 0x251a10ec575030e 0x145c19e854303d2) (w 0x15740f546198442 0x47c39c804f0c7e 0x98605a82608de7 0x70a410c1d50c01))) (q (q (w 0xa5c32641c38c7e 0x18fe1eb87cd0222 0x175a188c31112a5 0x1e8413a45a18b42) (w 0xd8c20e48378f32 0x3741c984b0883b 0x18bc2a581470856 0x1f4455b867b0f5a)) (q (w 0xbdc15f83370cf2 0x37411e8136828f 0x11c41c184b10c5a 0xf5c55b844d028e) (w 0xcdc33c87a50fa2 0x4de2c082f7057e 0x51e142817d11b1 0x138a017c483005d)))) (q (q (q (w 0x1fc20e845507b6 0x1124490810b0762 0x290424c8161085a 0xc5431985d90ace) (w 0x17940f7816f09ba 0x47431386d10a16 0x9e413d8045019a 0x5bc46d8315021a)) (q (w 0x14fa03fc5e503de 0x9e63b083db0a26 0xb6c37383490436 0x58408e81b70c46) (w 0x1e1413f82dd019a 0x43414685090a16 0x5bc46d84dd062a 0x18cc2f2852303de))) (q (q (w 0x15a42b6824714e6 0x192203fc31500fe 0xa4c520416188c6 0x294c055800c836f) (w 0x15dc2c8885a83df 0x1fb42ac888c848f 0x121c27b427b8942 0x19a43c9427f835e)) (w 0x131c56c428d8632 0x1fac4d48268862b 0x134c2d913b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2535516621670626671890671887130631),(2,220453289377796),(5,9335065929424987127960),(9,1261025489527685125),(10,56497869182777844610487680625038041113),(12,9334863232798682423321),(15,66800826099900788803485832),(16,16979255381),(18,118211795525765),(19,77681453790995008613195909),(22,1013428127954018461),(23,8302007727800557142149),(25,4685909879624235917343),(35,999917878962200708),(36,972895731106242695),(44,1032519373351505825481913442329),(45,626465669888670932639407022214),(46,122106193677446372066238496),(47,12886433969),(49,85772108210197),(50,16980287575),(52,9445602261634590695569),(53,68009715098090362155139208),(55,9408771818932743168154),(57,309514329482496960372060397585),(58,1013430327178879126),(60,139103321915545),(62,9335065910729732497556),(63,77076142272408008189026329),(64,77681785917967723622998169),(65,15053115174632360198220),(70,139103322169528),(71,421969742839399216664811600057862973464582),(72,89168609517391311655813126),(78,69824827285535),(81,4058720581118245339168),(82,2535541388932638598572930024652804),(83,4564094348578037161118214621741201),(87,38387748641265069089865760),(89,990910679572979859),(100,7969961829221199396996),(101,65288783476258499906945172),(103,10330559504839942021139),(109,139100301754455),(112,130869429999520497954889774),(114,1720444882952609847),(116,1540282755446333462),(118,100615582834820),(120,881448370435926785273295749166),(122,828762948696744071),(125,100615985488004),(126,999917878961758340),(129,7932964744540468797591),(146,229256563794005),(147,314474553411841525468658655257),(153,8117414155484079988869),(154,210469454010749894714980565017),(155,1416267477242473177036154120601520987701452820),(156,11843201538727830822919),(157,1148538315798208669),(158,981889732597473426),(161,202317522280496),(163,19647332181191590783664148),(165,8080646798916378140820),(166,67405731857672160349945996),(168,65288783476258500376731796),(172,2576153250165031468994611160285204),(173,14906410433261427138592),(175,1153060606586691772),(176,68725986992160),(180,12544348966810663755801),(181,8301967182756440096913),(198,140202833764559),(201,725166955476254736),(207,9445872506201683009693),(217,77379554463065167384551569),(219,140202229637273),(221,37222603098597377750967094208105644168),(225,841824918306384960193407557636),(228,309514329482496960372060577817),(230,140202229637303),(232,139103053717710),(234,846844682976088740185206349843),(235,77379554463061318959358109),(239,9445881489759491514528),(241,38387674710153792818880532),(242,1711563579859542061),(245,107605171366712480335560708),(247,6789217068524472680580),(249,314471831225602389870454898708),(250,828761849185280148),(251,1351821),(252,1842007985615151148),(253,139650191073343),(254,224854490431537),(258,479170744280054140312516114750020593745952),(262,959367887847628932),(263,65289263105105319632732306),(264,139654017433777),(265,1148555357825917087),(266,348491517433478685555724420855985937203334),(268,7121271974300132548756),(270,37782510945685360687374361),(276,77378373727311666556936337),(277,477902286077393015659140661393),(278,3457034776187504008906131758849075242554540052),(280,12886352016),(281,118761551470739),(284,11363757363134139375652),(286,309520675531379685483857838102),(287,1396277518533058579),(289,103366643876021),(291,314474553264267588822505062453),(292,65289927304998759641038995),(294,24181025289111941813510152),(296,8215143438599560104123080311357444),(300,3137905),(304,65287897924442826694860933),(306,950360688592978068),(308,9408978994412817653908),(310,1396149973036613654),(314,107607016050124852797030404),(315,140202833797303),(316,1657463208720212016),(317,314472436869247950683319304214),(318,9371810781190369296534),(319,77379554490087315307241629),(320,855784545655636115),(321,139103321989303),(322,10330469431197724491796),(326,38388006882151508784439321),(331,11437512783995016241174),(332,1148541614333091997),(333,1270082716897075218),(334,48664909515185864703483932),(335,314474553190480614178142158877),(336,8043649714781443809426),(337,15237433991081979469849),(339,124258908332187),(340,1711436586065240109),(343,1148557007630303385),(344,6510962997101668689532791006896134),(349,10330559516384881221654),(354,38385719337267581029810204),(355,37479061866046405432614940),(356,106115557138606),(357,9445602261633114284177),(358,15975452360722967076886),(360,4686035998008270299168),(362,1148541615004565708),(365,106115557081245),(366,77380661434330680401526957),(369,314474551308705532734266056724),(372,7859137222103276896404),(373,1135012671898640540),(376,1819524072808636460),(380,68725986828317),(381,14093884489946423107615),(382,68623342616573736732573137989661982745),(387,38083524784862568407949342),(388,311980537269035558754561916958),(389,3579082729298489434143),(390,106115691282591),(391,140204712665277),(392,869295895434641583),(394,1148538315999994006),(395,65289927228437564365152392),(396,11437553313092724842521),(398,828762948294140054),(399,58337681405932864185557137),(400,140200551743647),(401,1932108017655521300),(402,314474553264218049226603929629),(403,1139529467276009619),(404,9664208945),(406,4686035996358868394015),(412,37782326356634788933533728),(415,77380661308229890432295069),(416,77379554359465331914088605),(417,9335065929974743048377),(418,68725987065941),(423,228702982119432),(429,1148555359034024095),(445,26296534923593984560586777),(446,26297162157935633918795784),(447,2951794321361308139528),(449,224306412503116),(454,111225750629473961313173532),(456,140204712886465),(459,77379554490087315038904480),(465,7822122094977765023765),(466,562987341178871816),(467,13023838211936405069853),(468,202317387915335),(469,180326282944580),(470,1261043631469527057),(473,227057674674255),(475,1842018978516606982),(476,77378373745327715944472721),(481,972895731106570390),(482,130856045297830),(488,15054128499941815541792),(491,11437512784544503373843),(492,4686035980413802307632),(495,140754468741339),(503,16980295892),(504,77379554463065167384281233),(508,287221736446443472858439196697),(512,11437553318590417379350),(513,229254349103140),(514,1531274456545656852),(515,9445881505704557863102),(517,4612068857384620236820),(518,287231408959917638049996210196),(521,6715326495144419672197),(529,29319919473846178935914516),(530,2361444477154332344336),(533,1711436585126035516),(539,8191322758108935544991),(540,1148536664584323168),(542,1148536116774953113),(549,15237582629113283747895),(551,12415664152),(552,154487894016032),(553,287231408701640696420439924756),(564,1585320400316006429),(569,1819489987813892140),(570,9482766002593493065876),(572,1720444883154100286),(573,123709890871453),(587,123708011634841),(591,180329101664324),(593,29319845718411576177057817),(597,1387137825643855877),(598,38388006850642805812371511),(600,29017724957496355706208286),(601,9445881522745175892125),(602,4686036004055450034244),(604,77379554476576516424859807),(612,120410952949913),(613,8301899612812734611484),(618,1144037465621446861),(620,1144037465621373086),(624,1153060609606779089),(629,11363577191111095369757),(630,9335065930523156611253),(632,1013416031178432660),(638,990912329042010308),(639,940899719710127775767996104741),(641,1878060421798330373),(642,1878047777884643353),(650,871606505301550601014392315933),(652,4612208489315644702752),(654,14021056788619827257421),(655,4685909879623765975069),(656,140204712624300),(664,124258706907271),(665,13023815693936053395461),(667,14093884496544902135855),(670,1657394489108996143),(672,3579060207449779937300),(674,11437373172956055117849),(675,67627213619285),(676,186925366075477),(682,9445872500154570547409),(689,1148555358832746681),(716,207187025819000853),(718,11806479192865823432752),(719,68725651464277),(720,1153061707239350462),(721,1477234009930588168),(727,208915598639164),(729,3874227464195013304542277006467092),(730,65289853418943272866701460),(733,77380587498748243787415740),(738,1441187618913198097),(739,999917878961709188),(741,1720444884026638398),(742,11437661439067005837365),(744,572025878663061589),(751,140204712927451),(752,990910679572848773),(755,1387144422915194925),(758,306261818769326097),(761,213856219611140),(762,9445746396615687774361),(763,216055242866692),(764,218254266122244),(765,812115869812244589168069509124),(766,8518921547863294814031104818208793),(767,222652312633348),(768,224851335888900),(769,1878069771875557396),(770,195721458909220),(771,4612122914324849532953),(772,68725651447844),(773,562996686222671901),(774,3547445),(775,15237542059880044871702),(776,3318025),(777,14020088513050138124341),(778,309520675531379683284700364822),(779,15237447501881062907935),(780,911231475118424244790340354057),(781,65289853441461269392728214),(784,3449113),(786,3514649),(787,3547417),(789,14020088505352482988085),(791,3416349),(792,3514653),(794,208915733127260),(795,1540278906819895303),(797,15090697706923012390937),(799,51509978314521723991617864425764200457),(801,3252519),(803,3350823),(805,216060075294796),(806,217707194990636),(807,35666447917888307183476761),(808,222105241501740),(809,224854020571180),(810,1878069770264780853),(813,2531609),(814,4686035995259021221919),(817,17531121683045630425079814),(818,114861087508183985141809188),(820,3137847),(823,3547447),(824,7969961827575153287318),(825,1837518131829506119),(826,37782363340203722644037638),(827,93089686457301146481623046),(833,3547457),(834,222657145061452),(837,103374594950219900188172295),(839,3023177),(840,3481929),(841,3514697),(843,828761849185075337),(844,124826276771591381934350340),(845,217709342736460),(846,208915598884924),(847,1139527816062607517),(848,105565801291950),(849,140202833862860),(851,287229897544375165541547163668),(852,846777897297813668),(854,139103322153144),(856,292182262238213470250569220116),(858,37783433161279211506475033),(859,13577290070994813689889),(860,3514711),(861,38387453493357689371549721),(862,35062058741003645136085011),(863,14020088509751603241019),(864,23891435597),(865,1261029338288168967),(870,1589806406616612896),(871,1153060609606779084),(873,1148536116775231672),(874,3449189),(875,3481957),(876,14094024110882599657534),(878,139103322153108),(882,66498779238544706290983045),(883,3481969),(884,7969822190145161576581),(887,1013427028241186973),(888,9445872497405791477908),(889,59157542524975481896998100332223602708),(890,1535780805421834265),(891,117108257235078),(892,202318528651281),(894,9371959417570392973447),(895,841892318282196381833751724052),(900,1711537191580508205),(901,1013428127954034847),(903,35666890761360860283920409),(904,563003285909766176),(907,42539210825787456959340892480929497104),(911,572025878663102551),(912,68725986992198),(914,9371963917873096016038),(915,65289927214926767093866646),(917,14027366532),(918,222852783929048802568889098284),(919,15385147566806520184885),(920,12986944723789992697885),(924,186922681647124),(925,5192923324204900924559548483018901),(930,1540298698364862486),(932,1769943792292634630),(935,140204712927439),(937,9445872500152422801565),(946,1819489987679658030),(947,85770296107069),(948,689132662241525788),(949,229253879316500),(950,61151384132409519189228543473266950164),(951,9445872497404247736501),(952,14906410399176231149600),(953,15054128484548450975773),(956,141295566454848),(958,141295700901952),(959,9408852908468805558429),(960,14020660519682112651324),(962,9408857399971791863974),(963,38388006882169101574660118),(964,972894631594598548),(965,65289853518024663893450900),(966,37781330218939061262123040),(967,436896997912608790),(968,14093884498194169839678),(970,93696436884977388666396697),(971,229256563695693),(972,3416421),(973,4280140080439831953476),(974,11363577188362450542617),(975,77380661366789332052598982),(976,3383639),(977,65288783476258500376731781),(978,3383607),(979,2547993),(980,292172589650934328110566522900),(981,292179541232660548004851425302),(982,3416445),(983,3121505),(984,309521886338974382107604516944),(985,15938549889018276356149),(986,4612235510914549915680),(987,10330568524683647590420),(988,1153061708313116883),(989,10330568530181138620436),(990,118211795779732),(991,292182262238213470250569220113),(992,13023973324872827199510),(993,121510330744989),(994,1013428677844287695),(995,8302007727800624390277),(996,11437512784544503603222),(997,88520953937948),(998,218254735982601),(999,9408812373322977501337),(1000,3383679),(1001,14093884496544365289527),(1002,314472436758544965494146261014),(1003,1711436585125765173),(1004,37783433390988083417710640),(1005,11363757328498918924313),(1006,140204713017564),(1007,122060220833990),(1008,12987079838375883300889),(1009,37783285731455555479003161),(1010,3121473),(1011,7969952822022145908869),(1012,1661864000654540832),(1015,314474553264276597673174933536),(1016,38387453493361538668937248),(1017,3121461),(1018,8117540287059971874949),(1019,9371954918369751449732),(1020,9408668240540568117398),(1021,3416405),(1022,1261061223655587857),(1023,3514721),(1024,122060556394709),(1025,209463475404832),(1026,1878069771338547260),(1027,139654017433791),(1028,1261087062178840596),(1029,12416393268),(1030,3062465790150860636180),(1031,14093884496543291547703),(1032,114857250725031541075705941),(1033,118209782145054),(1034,4058720581118245339167),(1035,38385793097219529056239648),(1036,1148541614534615221),(1037,93702598237104098211184646),(1038,3320765255823988736044),(1039,846777897163399315),(1040,67963718636146764121166733167250423812),(1041,139102650900633),(1042,1585320400853245984),(1043,693275741882415855264615292953),(1044,11363757332347545362452),(1045,105015844151461),(1046,3416373),(1047,10367592619970448998420),(1048,140751985123380),(1049,25692699239112873404039188),(1050,990910679572783251),(1051,126045754236906414467629060),(1052,77379554463065167250063519),(1053,306258520033099793),(1054,186922815889428),(1055,3514709),(1056,1148555359033942175),(1058,1153061708313116851),(1059,7859141737249454137405),(1060,77379554463061318557016224),(1062,118207768879236),(1063,703187724824897537175839735820),(1066,37783433305389451108917273),(1067,572025877857533988),(1068,228705666990128),(1070,101708449873944),(1071,11437553318590417354790),(1073,38385793119740276106379296),(1075,11474437830878757224508),(1076,1261021641035644935),(1077,11806488217657465503775),(1078,3449161),(1079,3579091732649654616072),(1080,1153061709319880926),(1082,100617461989524),(1084,959382182505381981),(1086,309521886338924839761984585760),(1087,3579082725450399875080),(1089,9445746397715199426713),(1090,11806488200064608370720),(1091,11437512784544503603238),(1092,11437553318590417379366),(1093,139100905914525),(1095,2695479),(1097,99516339626118),(1099,1783494178157273166),(1100,4612222006162847604756),(1102,103366375415980),(1103,38388006895662307465281567),(1104,193520556818464),(1105,309520072655047512638869700640),(1106,127244054722935084603318340),(1107,14021128846213328175164),(1108,1261055726097432583),(1110,287221736446443471758726266900),(1111,193520556802080),(1112,309521886338974364513270726688),(1113,37783433354935644281241632),(1114,10367592637564782788628),(1115,9445602261634255151261),(1118,186923151433810),(1119,810733700538114069),(1120,103915996954781),(1123,486442092244508689),(1124,194069171585092),(1125,436899747094642720),(1126,180325611864134),(1128,103366375415941),(1131,140204712583349),(1133,9663881225),(1134,104465887043719),(1135,864776896871931929),(1137,287228386387037615004250775577),(1138,292766962805800977),(1140,139103053660317),(1141,122060220833942),(1142,436900845599621152),(1144,10330415389651463372805),(1147,139652338819167),(1153,68725651447890),(1154,309521886338974382107604418589),(1155,19647332212727234408218646),(1156,972895731307806868),(1157,11806479192864883712025),(1158,855784546461016217),(1159,77378373754333815486283921),(1160,38385793119740276307787798),(1162,9445872477612233072813),(1163,4685968442363652587568),(1164,38388006990268139162959920),(1165,140752589594808),(1166,123709353894072),(1167,1144019871287582878),(1169,9445746396616225054880),(1171,9298023809294114586780),(1173,972895730300788883),(1177,1837521980522930254),(1178,77378373727311667630702749),(1179,35062427820024499074736153),(1183,77379554463065167451390111),(1185,77379554476576516559077533),(1187,13134604257417039740937),(1189,123709555220664),(1190,9334881263145278742681),(1191,77380661294719091550183581),(1192,990910679573217484),(1194,77378373745326616365760657),(1195,1153060607123431581),(1197,846777897163235461),(1201,968391031027835033),(1203,38388006981259840262373424),(1206,828762948696719495),(1207,9371648620263943938133),(1208,77380661434345525553570002),(1210,1148519072331612335),(1211,828762948696793223),(1212,828762948696924319),(1213,100617461858341),(1216,202317388062768),(1219,9445881514501053399206),(1220,9445881505701738938527),(1222,140202833543321),(1223,123709555220661),(1226,1585320401322909721),(1228,66497856883338167377436820),(1229,3136320334185749331972),(1230,1531274456545337369),(1231,180326417072136),(1232,15385733114479583600708),(1233,27808430103891370167156756),(1234,27808430103891370167140360),(1237,140751918506168),(1241,1787959290313760772),(1244,1148557007630377119),(1247,140204712763580),(1248,14021128846210643796021),(1249,8117540287063797440645),(1251,14094708658021262041135),(1252,520009945263166711303397157643139103965228),(1253,10330568523584068886553),(1254,869283249304879120),(1256,12987070831176964505632),(1257,208915733127228),(1263,114861087508183985142071364),(1264,1148557007630229663),(1265,9445881522746920722591),(1268,1603345246266622003),(1269,1441255788969967648),(1273,999917878962077719),(1275,15237582613718174720022),(1276,2951785314162053398536),(1277,1932061834005889032),(1278,972894631594459268),(1279,14093884498193632993367),(1280,100617461145637),(1281,1824027674583752780),(1282,1783495277937418316),(1284,120960709206164),(1288,1130504673687797908),(1290,972895731106103431),(1291,972895731106177159),(1294,999917878961684612),(1295,7895918079571503816727),(1296,6789217068525882155156),(1297,7859141737249454276765),(1299,68725986992164),(1300,12987985061900917964832),(1301,15906414724),(1302,99143944872889204607582233),(1303,1148538315999994054),(1305,123709890928846),(1306,140751918243993),(1307,86867928932439),(1308,139103322177720),(1309,140202833805496),(1310,85767611654165),(1312,140202229637304),(1313,139102718009528),(1314,8191327264458147291289),(1316,65288783476248604302254213),(1317,824242854582952073),(1318,13221855397),(1319,7969822190145161560199),(1321,828761849185075332),(1324,12986944724889504325663),(1326,14093884498192559169598),(1327,100615448485918),(1328,972895731307823254),(1329,117110136283270),(1331,7010591510958326325380),(1332,1139528917520490680),(1333,1842020078028251140),(1334,6936876266711220201467943093215236),(1336,210563859578960),(1338,180324470562833),(1342,186923151433748),(1343,292183169190877666690411528214),(1344,37783285731457754636484630),(1345,12617964804669589348377),(1347,990910679573217413),(1348,10330415389101976133654),(1349,10330613566177009647636),(1351,14942254526617757040644),(1352,9445881514501254799550),(1353,15384967400829514850329),(1359,1153061709118423247),(1360,1153061709118300319),(1363,869298094323679380),(1364,1139528917520588948),(1368,1148536666665402575),(1371,14093884498192558989367),(1375,9335025395928627650713),(1376,77380587521266241387331744),(1377,11806479192865823236121),(1378,11806488200064943775769),(1379,11806208974138932191257),(1381,1013428677844312271),(1383,140751985352857),(1387,12986944727638752878617),(1389,140204712853688),(1390,140751784050841),(1395,7969880750134456926341),(1396,96718677692073663508422681),(1398,37783433390979286854942788),(1399,38386715538020300621275180),(1400,959367338091905181),(1401,1396180210076278806),(1405,123709488111797),(1407,12618577314011262107670),(1409,140202833797304),(1412,139103321907353),(1415,139102718009497),(1418,1153060607526084765),(1420,140751985369269),(1422,11437512783995016241190),(1425,65289927187903518518485139),(1427,202315508604967),(1428,38388006882169101775986713),(1430,76776087713465529613615257),(1431,123709689569425),(1433,10330568530181138620424),(1435,207187024543793156),(1437,14020088509751603486811),(1440,1441220604597878829),(1443,261234070108037126),(1446,1387144422915153940),(1447,66497709295870380772401300),(1450,140202699489439),(1454,77380587377136758250913952),(1456,8301863581822666064020),(1457,9371774752393350267028),(1458,562996687027773457),(1462,436895898602577949),(1467,1148555358832697503),(1468,292768062317445137),(1471,1153061709319749852),(1474,1139534415615705294),(1479,311998671193245788186297557022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561413,get4 s1561413 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561413 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fe08380ff0019 0x41e3aa88bf0745 0x2d8a1c9c7d71039 0x1cfa085c3f70216) (w 0x184a1d1c46308d6 0x1bfa1d8c59d0fca 0x1bb4371860d0ff6 0x17a41ef43f78afa)) (q (w 0x36c2f48782883b 0x10b625b85a081b7 0x1c42226c7f30c25 0x267a238c2b9030e) (w 0xd7404b85030d1a 0x118c2cf4503809e 0x14fe501815a8a17 0xbc42a985590a6d))) (q (q (w 0x2a4c5a687390eca 0x19ec3e8882d0ff6 0x118429f8a030cf2 0xd641ed8579081a) (w 0xfb42ff454b830e 0x1a0c3fd815b0e72 0x1b44363804d009e 0xf6c2a584e710de)) (q (w 0x10ba2a5c359030e 0x240c1b2849907ce 0x10be2318721068a 0x1e7a2b6c8a90ced) (w 0x13ea2cec52d06da 0x118c48145a187c6 0x27f4056800c8c5b 0x2f43de463387e6)))) (q (q (q (w 0x111450a863315ce 0xd4c43c463387e6 0x1bfe53889fe8c93 0xa1c58c80810e45) (w 0x17bc3ac47118eae 0xa2439447939236 0x1e4e3c9879f8516 0xba61748a4b0261)) (q (w 0xac33b47bd8516 0x6c43de80850dee 0x1b9c37c853d0e32 0x274c38387030c1a) (w 0x1c8c145898d0ec6 0x1c443aa87930572 0x952015c5130eae 0x1c0430686d513d2))) (q (q (w 0x1d8c4e983590e0e 0xa2c2b98513131a 0x1b5c38288a68cef 0x19da37bc6ab107e) (w 0xe9233bc7570572 0x12c02a871906b2 0x6a45b0813101da 0x19dc04280a10e6e)) (q (w 0xac3ad87230516 0x6a44b743a58eae 0x1d543d1860910ae 0x182442b87328c13) (w 0x98c52981bd0556 0x2064120875b10ea 0x25b400646098eaa 0x1c8c05d80ab01da))))) (q (q (q (q (w 0x1d5442e82410c12 0xae3ab802b074a 0x1d5c01584970eb1 0x2ac4a587288157) (w 0x1d5c015879f0056 0x6a405b81508057 0x3b62f783408157 0x180c302808512f5)) (q (w 0x5461ac85790f32 0xac1a0c4470e45 0x156422682548057 0xe9615c85770ac2) (w 0x144c1ac86f70e71 0xae404d83a5089b 0x2b143b143a58a26 0x1c2c4008747097a))) (q (q (w 0xae429e856c892f 0x1eec3a3453d8a26 0x1d7429e87630532 0x189c30686e7092e) (w 0xae438387030d06 0x1eec3ae453d890e 0x198413b87470c4a 0x156c3b182550532)) (q (w 0x15dc29e861313a6 0x1c6229ec5130572 0xe5427d85ed035a 0x6343a3838901ae) (w 0x121c22185e30532 0xe2206bc35307ea 0x2a3c178460987c6 0x13d424c8a5d084e)))) (q (q (q (w 0xd4c30281bf165e 0x1bec3e887a10afe 0x171438c87010daa 0xae44e987070d06) (w 0x16440938747032e 0xf9c1fa80d70ec6 0x282420c841f0eba 0x14f404280970112)) (q (w 0xe943ad8443090e 0x180c42c40d78a26 0x255410d871907ba 0xa242f781af126a) (w 0x35c2bb82ab0eb2 0xac04d87570a26 0xd6446d834e85e3 0x6bc11487190a0a))) (q (q (w 0xbc43ac82890bde 0x8a6015875701ae 0x1d643ad82891239 0xac3ab80d70452) (w 0x3142f08a5281af 0xa1c2218af1090e 0xaac42b42298482 0xa1c43a8263037a)) (q (w 0x1b643ae42f18482 0x1bf44b6810105da 0xbc4060889314ce 0x1d6c14382410ec6) (w 0x297c4b642f18452 0x90404288930f76 0x85422a8b4e869f 0xd3c5298009000e)))))) (q (q (q (q (q (w 0x2c0c3ae83e91206 0x1c340d682f10bc6 0x2d940a887190c3e 0x90408687590eb6) (w 0x1d54114828701da 0x35e015875701ae 0x40448f89271139 0x90414388dd12da)) (q (w 0x141c50085b081db 0x1aac41f86d70e0a 0xd642378547133a 0x242a080c5730eb6) (w 0x42c341806b0652 0x943e382eb0d42 0x1e2434b870703ee 0xafc2d5887504c6))) (q (q (w 0x1d642c88a63001a 0x20644c7876301da 0x15cc08084430466 0xa1c12087370a26) (w 0xac08685a70eae 0x87c2b6406b81ae 0x189c306875d01db 0x1d1c38388b30e16)) (q (w 0x164409389d302fa 0x28ec2f787630eb2 0x24c28984431236 0x1f1451941018586) (w 0x15b43ae83f3092e 0x189c306890b043e 0xb0c04984430d06 0x1d7431289ca8217)))) (q (q (q (w 0x21041f986610e8e 0x11543b1841704aa 0x274c1a9855b0b1e 0x1c1c4e086130c56) (w 0x110c2bb810b0db6 0x1d6416180930a26 0x1d5c39b81010512 0x1ac3aa80d70056)) (q (w 0xb0c205875a8203 0x1d5408081070e6e 0xae01580d700d6 0x6b41f8860909f5) (w 0x16430f83ad0e32 0x26c21f841d06b2 0x1d6c3ac83ef091a 0x1d542f482830e6e))) (q (q (w 0x1d843ab8b090e46 0x843a040598056 0xa1c04687530e7e 0x1d842f4875700b2) (w 0x2341f740598056 0x5ac1c4406b850e 0xbb406681a11072 0x2b1419b82850e8e)) (q (w 0x239433d861f0e32 0x1d643b1817d0a0a 0x1d540a081070eb6 0x1d62046c43f0e46) (w 0x107413b808d056e 0x164035875507de 0x17a43ab82831612 0x2a02cc02b0ec2))))) (q (q (q (q (w 0x17a42218b191612 0x1d8402c80650eba 0x32005c7570056 0x2304468881f12ee) (w 0xae120828712f2 0x32202cc3b70ce5 0x3e4319406b81fe 0x2a1c035408d8eae)) (q (w 0x1aa06bc493064e 0x17ea07fc0ff0492 0x1c2418441018b46 0x2ba4599823913a6) (w 0x189c30687ad067a 0x40434a868d0d06 0xf6c0c3857b0d7a 0x116428985030572))) (q (q (w 0x1f5c184410788e2 0xcf45748b3313a6 0x1a3434186270f5a 0x144c15c81870d2a) (w 0x22441781168217 0x42c08080d30476 0x61c2bd8107037e 0x144c28182b907b6)) (q (w 0xf42069c47108b2 0x1b443eb854303f2 0x188c31387ad0dce 0x1a6a083c1870c3e) (w 0x22408887cd0f1e 0x1834076833c8217 0x29ac1e886d10d06 0x140c15c81870232)))) (q (q (q (w 0x20b45a640ed8a26 0x42c076861f020e 0x11c428c845901a6 0x643b082b90a26) (w 0x1d742bd818707b6 0xa2414587230eb2 0x4463ab82870eaa 0xf4419e87d703f9)) (q (w 0x18343ff867b0e0e 0xae40c38661105a 0x1d5c1458722822f 0xe242668a9e824f) (w 0x12cc4df85bd0902 0x1d8a0a8c5dd0b36 0x1d6c0a8816b8a96 0x4443ab82870eaa))) (q (q (w 0xa243ac41f7824e 0x26c3ad41f98eae 0x1d5c143875503ee 0x26520fbc12703f2) (w 0x1d6c39b8465074e 0x49c0fb81f90eaa 0x1d6a0fbc757050e 0x10ec06b416b82d6)) (q (w 0xa0400640d787e6 0x7440ac8a8705da 0xf0c50a84990a1a 0x1d1c08188eb0866) (w 0x15ec15b80930a3e 0xa1c3aa87370ec6 0x35c46f83f30876 0xa24093811103ee))))))) (q (q (q (q (q (q (w 0x1d5c14487590eae 0x2ac40e889708207 0x10ec1f981030bba 0x1cda081c11103ee) (w 0x1ac058815985f2 0xfcc21d8a09150e 0x1154401862a80d7 0x181c289875b00d6)) (q (w 0x1ae3ac8761030e 0x49c08882870eaa 0x40e3ab82890206 0x26ac51189750be1) (w 0x5843ad41118482 0x1d5417c87370222 0x1d843ac818700d6 0xf9c21b874680d7))) (q (q (w 0x18b424c817906ca 0x4461a281610e42 0x1264254881311d5 0x164454384550f62) (w 0xfcc3b180ff07b6 0x4443ad86d30876 0x1d84289857300d6 0x1d5428f874680d7)) (q (w 0x16dc1e186a9020a 0x1d8c0128a8703a2 0x1d6456d873701fe 0x10ec1f980d71356) (w 0x79c113402594d2 0xea417d8143060a 0x1a1c1b5852508f2 0x23343e685f70cae)))) (q (q (q (w 0x1f4443686e7019e 0x144027804d0c4e 0x1b4436286c90d96 0xf6c25487e110de) (w 0x1cda067c17906b2 0x33c3b18151126e 0xd642bc83db0842 0x4462ee89e281af)) (q (w 0x17ac189819516b9 0x1d5404d816b0eb2 0x44449b87370056 0x1d1c082831d03b2) (w 0x1d6c2bc835901ae 0x9603583db004a 0x3e422087271219 0x3fc0b186e88057))) (q (q (w 0x1ba2035c0f9148a 0x3d45b6800d0f96 0x1ac2b783e707f6 0x208c3ac87470056) (w 0x3e4220842f0ec2 0x12c14e812e8057 0x139c4378755074e 0x55c0bd84a904fa)) (q (w 0xabc3ac87630056 0xf6c21787611046 0x3e4046875b06b2 0x1d5c01287230882) (w 0xb22012c1030016 0xae12088d10622 0x8601080650eb5 0x2e422281a505d1))))) (q (q (q (q (w 0x5540f8822e80d7 0x30c16d83470dca 0x35e2f281de811b 0xfba07cc513053d) (w 0x107a07fc75d00ca 0x69c05c8835041e 0x1ec422a846b0e6e 0x73447b87630b22)) (q (w 0x1fa437c4105888a 0x1ac38c83290312 0x1d6417c82b90e6e 0xf6c289857b020a) (w 0x3b45a6810680d7 0x34c28c84590216 0x61c08b84710572 0x34e1ed85130af6))) (q (q (w 0x1d8c27387af13a5 0x1fa076c3db11ee 0x3b403fc0d70356 0x144c451846b0e6e) (w 0x29b2082c72307b6 0x41e22c87a10766 0x274c3d886fb08ce 0x23dc3b1857f0b22)) (q (w 0x144c082816f01ae 0x416391875d07b6 0x1ec407d84550119 0xc7c2c8822b03ba) (w 0x1d1c47b87630626 0x6140bc80d70e32 0x41a046c72302de 0x164436287b10f6a)))) (q (q (q (w 0x23dc3b184e70afe 0x1fc3ae83db0a26 0xaac1618737011a 0x140c0698759020a) (w 0x1d5c1ed806b0e46 0x1d84289857b0eba 0x1ae081802501fe 0x1d84035850b0eb5)) (q (w 0x1ae012875d01fe 0x23043ad89751659 0xbe40de8737144e 0x2ec3b0875910ea) (w 0x7bc01088d10056 0x1cda010c24101ea 0x1d8417c80ed108e 0x1d8203fc75d00ca))) (q (q (w 0x1fc1f7875b05a2 0x18a03fc8f70ec6 0x1d1a046c0851442 0x1a9c3f180cd0ff2) (w 0xfa4231808d1132 0x562046c7230482 0x15cc046875b1446 0x235c4ba87610a26)) (q (w 0x1c8c120818700fe 0xf6c2a0407f8eba 0x21453383130e8e 0x1fc3ac802b14a6) (w 0x9043ae80210e46 0x40c012806b0eaa 0x1992010c00b0eae 0x144c2b987990f5a)))))) (q (q (q (q (q (w 0x2c010875e804b 0x863e18a868017 0x17b2015c0cd1035 0xa3c10c406b81aa) (w 0x1e643d689de80ff 0x105a046c5130ae6 0x1fa069c3f30876 0x2134064407f818a)) (q (w 0xfcc05680bd0193 0x35e06e8284817b 0x1e8434881d50bf5 0x187431183570f4a) (w 0x1e3c540811d13f2 0x1b8207ac0dd0b06 0x29b207dc6e3106e 0x1f5c21240e981d2))) (q (q (w 0x1acc3cc87ad03ca 0x150c29d820701d2 0x3a6289850301f6 0x191408c87a71035) (w 0x8dc2c186850216 0x40e02680dd0f1e 0x15141398b8f04a9 0x3742c1866d0cc2)) (q (w 0x27f2082c577046e 0x5740a941078042 0x186248806102aa 0xf4432982f30391) (w 0x119c410410b830e 0x1ffc177810a8223 0x61c34081390562 0x49e177823c822f)))) (q (q (q (w 0x45c0e4863f066d 0x1b443378627023a 0x3740c381270216 0x94423941178b06) (w 0x4c345811705e6 0x19bc31387a1023a 0x49c08586d10d8a 0x45e2c180dd030e)) (q (w 0x4be30b86c514b1 0xe4a09cc4d101f9 0xbdc17141438552 0x23e01a808e82a3) (w 0x1834200888904ae 0x8dc17b85810cde 0x1f443e9415d8afa 0x1e6c29d85570dc2))) (q (q (w 0x9c4047826e82c7 0xffc397408f846e 0x5ae289808d0c06 0xcbc227894b0ebd) (w 0xa520d3c75f0682 0x121436e86ad0e76 0x110c005826b0bd2 0x149c29280f08357)) (q (w 0x172c07285570b2e 0x1e6433c87d1101e 0xbdc3ac40e58cf6 0x220a078c00b0ec6) (w 0x2a420dec447072e 0x13143a341c98a5a 0x6740de8388839b 0x1d6417a81cd0e8e))))) (q (q (q (q (w 0x2c2f1842d0392 0x1c8c078875f05da 0xd6440240f1834e 0x2ec065419d8a26) (w 0x13ca05dc56f143a 0x159c1c4848909c2 0x32e21a843106da 0x20b43ad84eb0e6d)) (q (w 0xca436e833b0cf6 0x5bc0d881a90246 0x20e41c441bd846e 0xca40b983f10e8e) (w 0xfbc0f988ad083a 0x8dc2f483fd0142 0x155427d40a1856e 0xca419a4173890a))) (q (q (w 0x2b041f180e50556 0x248c27b83890932 0x107439b848d0bea 0x15ec3ad83590142) (w 0x6f40b985e9088e 0x17a441880790ec6 0xfba050c00b088e 0x12f427d81230dba)) (q (w 0x1e45c28b7f09c2 0x177c2cd874f0bd2 0x261a03cc0a1088e 0xf62050c52d0776) (w 0x1544ad83290556 0x293c0988245001a 0x111c0d480b70156 0x11bc45287008157)))) (q (q (q (w 0xd6405587371022 0x2042b9875b0a26 0x1d842c8800b159e 0x1d7c22380f100f2) (w 0x173409540818e46 0x22c4383816f0cde 0x15dc2c885130d3a 0x1d5415c82e3010a)) (q (w 0x1d8400584470102 0x1c8c078875f00f2 0x1d5415c89d28103 0x1662055c7610522) (w 0x100444482530a6e 0x1bec337860d0fa2 0x15dc17180ab0e0e 0xa443aa82370572))) (q (q (w 0x2c2c085910102 0x3c43af80790ec2 0x28f43ad40818e46 0xfc427b8a3308f6) (w 0x38412a875d097a 0xca410f816f0c1a 0x1a741d888b10e0e 0x144c2bb82b9046e)) (q (w 0x87c01a86628157 0x221c138825304aa 0x19bc30683351682 0x15dc15c82370d06) (w 0x248c25b86088247 0x5ce0d884f709f6 0x11540b986f90e31 0x48c37687070c56)))))))) (q (q (q (q (q (q (q (w 0x144c055854f0b2a 0x111c2f18acf0eaa 0x1d8404087630016 0x1c8c3af80f100f2) (w 0x32203cc1a70eb2 0xfcc5048a87015a 0xf940dd81308103 0x1a84003802300e2)) (q (w 0x2ac408387e705d6 0x1e2c106843d073a 0x137404083f3017e 0x18b43b0407180f2) (w 0x227c3a540ab87d2 0x3401c8164815b 0x1ba418b8b230542 0x274a01cc19b01e6))) (q (q (w 0x8dc12a860d0e0e 0xaac04280390eaa 0x132407983470256 0x110400587470336) (w 0x1d6a01cc5730526 0xc9439b81250c36 0x2fe2c087910e1a 0xdc450b803d0789)) (q (w 0x2fc3aa8b23001a 0xc5c37485c70932 0x1d1c05fc19b01e6 0xa4c22082ed100e) (w 0x32603c800b0b86 0x259c3a684550101 0x1104289842f07b6 0x1eb40a140f18ae6)))) (q (q (q (w 0x1b8c292845908ce 0x150c48c89670ed2 0x144c2b9859101f2 0xf6c4b340f987b6) (w 0x15cc28980f908c6 0x12640cd812b0436 0x2fc37483010b8e 0x844078819b01e6)) (q (w 0x110406480390436 0x2c2c085c30526 0x3cc338403980f2 0xe41b68747017f) (w 0x2043ad40398882 0x1e4220845508c6 0x2c01c84a9065a 0x29043b1403980f2))) (q (q (w 0xa4c22080390193 0x1d8201cc8230ec2 0x1d6a078c759161e 0x1d82078c0f1088a) (w 0x41e1fe80f987de 0x3c63ac803901e2 0x1e2091c0390eb9 0x48c3ad81258a16)) (q (w 0x48e3ac80f1088a 0x1e43ae85d10191 0x6da064c2930072 0x1d6a0b2c7590246) (w 0x3c43ac81230192 0x2bbc111818a82e7 0x1ffc3c8854309ce 0x1c0c38287d10dce))))) (q (q (q (q (w 0x16040a1809d0df6 0x18e429384a10b22 0x62e37f85250c96 0x1da41068027083d) (w 0x5cc56e818b0eaa 0x1154235845908ce 0xa4c00584a10f62 0x5943b185910192)) (q (w 0x144c2b9807907b6 0x1d743ac80f10246 0x2a9a013c7590072 0xe616b80c50b6a) (w 0x1f7a013c0270e45 0x1dba064c36d099e 0x52a078c5eb051e 0x13fc012412387ea))) (q (q (w 0x963d68513100a 0x1fd438c8455118d 0x293c075800d00aa 0x1f2c22281310256) (w 0x144c28582f90eb6 0x55c3ae802700f2 0x2e439b40558e46 0x15428582f90eb6)) (q (w 0x1d74391802700f2 0x3ae092875c80ab 0x1cdc306846b0f65 0xae404280b904aa) (w 0x39c35f8b468173 0x384138826f0e0e 0x88410f82050662 0x199c36386e30a86)))) (q (q (q (w 0x2e41ed80250cf6 0x144c075875b088a 0x1d742c1857300f2 0x1d5415c800b046e) (w 0x9c39180550522 0x2e61ed812e80ab 0x2c03c80270eba 0x3202ac0550e8e)) (q (w 0x2c8c05b8a49149e 0x91a070c4410522 0x1d8c2c082f70a26 0x2c2e381390932) (w 0x15422080270572 0x5bc130873681cf 0x110403c80270302 0x3cc073871900aa))) (q (q (w 0x9c03c818900aa 0x17c2075c7550e46 0xa4451a86e90272 0x3ac391844101e6) (w 0x9c197807909ba 0x1d1c0b780550b4e 0x1f3c26880ba81d7 0x13741488a350be2)) (q (w 0x169c013832f00f2 0x2ee02a80f30882 0xca41d182ed0671 0x14240cc81910bb6) (w 0x9c15c80790dd2 0x1f3c2b3843d0eaa 0x3cc22084d1086a 0x1f3c2b3856300aa)))))) (q (q (q (q (q (w 0x3cc22084d1086a 0x144c458412580aa 0x4943b182f70b22 0x1d5415c857701ce) (w 0x2ee013800b0176 0x1d1a038c07112c5 0x2ee39180eb0176 0xae419b86550cf5)) (q (w 0x39c23580a481cf 0x1e3400b807b01c6 0x8dc15c82f5115a 0x1a7200bc17b0aee) (w 0x1eb400b86150a9e 0x1d5415c83370cf6 0x2ec0bd800b05ea 0x1c200bc079004e))) (q (q (w 0x15451a85f10522 0x13742d38027065e 0x1104217407180f2 0x1c43ad807900aa) (w 0x15400b87230882 0x28bc2638562802f 0x1c600b876080ab 0x14441c484950fb9)) (q (w 0x177428080550b3a 0x1d8c2a88adb0b36 0x2bcc11b840104e2 0x39203dc00b004e) (w 0x1774052c7630952 0x334579807b1062 0x9c17a807100f2 0x1e6433c87a50016)))) (q (q (q (w 0x285402b40bb8cf6 0x98c0d2801b0ade 0xb944a6812b025a 0x73c3c2401b8522) (w 0x222c17382d300af 0x28541c4856b137e 0x2602073c31506e2 0xe2424a87dd0a22)) (q (w 0x3943b18315099a 0x9c03c85c70932 0x19fc37380710016 0x28a429540e58af6) (w 0x222c0198201102a 0x1ffc33e886d0556 0xbd40bd833b0d02 0x26fc2ce83888067))) (q (q (w 0xcc05285dd062a 0x37c07185ff0dbe 0x15ec072800f00f6 0x1e6405d801b0eaa) (w 0xcec33c867b0f4a 0x9c03c82f502f6 0xce3a380710016 0x14c22a80311195)) (q (w 0x3bc006800f0266 0x694025812901ee 0x21fc253893280a7 0x194c308805310de) (w 0xf6c15582ad0eca 0x127c094405382f6 0xcdc33e80bb10da 0xbd40bd875500a6))))) (q (q (q (q (w 0x6943ad874701c2 0xca4110821f044a 0x2c01380790066 0x14e1ac875a8067) (w 0xfb459b40338066 0x70401a8b270e72 0x5742008889011e 0xd6337858105ee)) (q (w 0x1d8c4f0888b1341 0x1a4c3fd86eb006a 0x14c1c086950d1a 0x9c03c83db0eb6) (w 0x12c0ab84210016 0x64400d81290eaa 0x6e038803301e6 0x10cc33786450055))) (q (q (w 0xc404f86d10bfe 0x154c1f383ed06ca 0x103443f84e90ac2 0x6042328b6d1196) (w 0x1d6c39b80530af2 0x1e400d800b07b6 0x60439a401b804e 0xca2015c33b10d6)) (q (w 0x19e4015821b00ee 0xef41e382f713ee 0x1f7c3b180cd0932 0xdb455880bf0786) (w 0x8c23e8389003a 0x2045548abf13fa 0x1e400d83f31212 0x6e038800b004e)))) (q (q (q (w 0x2a405a80e70019 0x17742ce8adb0242 0x1cdc1d38730803b 0x1e456d801d1016) (w 0x604229401d804e 0x222459389c88047 0x19bc3e886e70d8e 0x1abc35286ab0ff6)) (q (w 0x3dc50a83e70812 0x171c00681e30932 0x2dc05480b50eaa 0x7ec2c080230e6e) (w 0xf6c2bc801d0ec6 0x2c135875b00a6 0x1e400d808500e2 0x6e00d80bd004e))) (q (q (w 0x3fa00ec0650eb9 0x3e200dc0710036 0x5c00d8441088a 0x1541c440178e46) (w 0x287a00dc9bf0b3a 0xca4483402381ba 0x19743bb402785ee 0xbdc13d402b8e96)) (q (w 0x1d9c3b040318b06 0x2343638ad68067 0x1d1a01ac77d0e96 0x61c05c80ed1542) (w 0x1d7c3ac875d0ec2 0xa3c2c383890de2 0x99c13283610556 0x15bc1fa83f3083e))))))) (q (q (q (q (q (q (w 0x270c06385e10ace 0x2cc00680170016 0x37425086b08097 0x1c646f875d0b02) (w 0x7ec47b80dd0fa9 0xfcc3af87590eba 0xa3c00b826b07ce 0x2c3b185810b1a)) (q (w 0x1584056877a80f3 0x1c446f8023004e 0x13543af816d00ee 0x124022803d0082) (w 0xa9429a850f038e 0x16940ee805f054e 0x15c41c2838702be 0x3141b183950742))) (q (q (w 0x105c042825b04ba 0x2c3b1807913fa 0xa3c0258007002e 0x5643b0403d8b1a) (w 0x3743ae40418eb2 0x1c6020875e80bf 0x9740628363137e 0x12c00389fd082e)) (q (w 0x1ee01e858d051e 0x230417082cf00ad 0x1840a685d680af 0x99c52681db027e) (w 0xd8c1d0805702a6 0x1c05980c5083e 0x1d7408b876080af 0x7600e80408103)))) (q (q (q (w 0xfd41f9875f00ae 0xf403d85670ade 0xf6025858d051e 0x143c1b185cf09b1) (w 0x1f7c0248a1701a6 0x2412020c00707e6 0x144c39b857307b6 0x1d8c2c8875d0942)) (q (w 0x740788a410ec2 0x15bc52940498b0e 0x1243af405793fa 0x10402b80c50093) (w 0x12c003803d0b0e 0x179456d8070807b 0x1243ef8a1709b2 0xd8c4fe80c50b0e))) (q (q (w 0x1c01e856b082e 0xa3c03840418096 0xe7c020858d0b72 0x27f420b80c506c6) (w 0x1c01e85650ad6 0x1cb4039403d8096 0x1c64093878f1502 0x3742c187590ec2)) (q (w 0x7b40b781e100ee 0x1061338155038a 0x1ee4170832109ad 0x7403c80410baa) (w 0xa3c03285090b0e 0xe843af8a530eba 0x5c0058411072a 0xdc401f8043000e))))) (q (q (q (q (w 0xe241c5856f0ace 0x12c01e836f07ea 0xa3c00e875e807f 0xf41b880490b1a) (w 0x107c00ec0c50096 0x7420c403d807e 0x75c26d401d807a 0xe141ca858709e6)) (q (w 0xb420f812306c6 0xb6003801d018a 0x1cda01ec7bf0e35 0xfe38986831586) (w 0xfa020c58709e5 0x1264020403f85ee 0x2c3ac803f156e 0xa3c0d587610ec6))) (q (q (w 0xb400e8017021a 0x17c01340438eaa 0x14c439283e1038e 0x105c27e856b0712) (w 0x1c3b1800b06c6 0x35c2584049802e 0x55c09b814508be 0x1241c583e3036a)) (q (w 0x19f427b862f0c42 0xafc19b85870cf6 0x1f4c1da82f702fa 0x2adc24c80470b22) (w 0x6ac3b08763007e 0x2c26e8017021a 0x2143ac8737000e 0xb4021872b083e)))) (q (q (q (w 0x1d5400e828f000e 0x132c257803c805b 0x8c3ae802702de 0xbac0b781970282) (w 0x161c0e381d309ee 0xeec1de83bf0a1e 0xa3c00b826b165e 0x2c3b185810eaa)) (q (w 0x10424c8b288047 0x1d743b080170016 0xe2401187590ec6 0xfd41f9802f04ce) (w 0x17842b783e70ad6 0xb400689c3018e 0x43414781ab0166 0x8e3aa801d002e))) (q (q (w 0x741c2818d12a1 0xb625e8046804f 0x262201ec01d0eba 0xe6411881b503fe) (w 0x97429783e30736 0x1ee41c480c504be 0x1cac20b84fd083e 0x5c08684f309ee)) (q (w 0x7401385e3051e 0x29c0d680328083 0x2de433c8719158e 0xb43a382f50546) (w 0x2c00b803d01ba 0x7426286a30932 0x5c08681ab0082 0xb61478759003a)))))) (q (q (q (q (q (w 0x31c1fa802f0711 0x8c013802d1386 0x992011c755003a 0x9e4e180c70bc2) (w 0x1d640fd86b50e6d 0xb40198758805b 0x9c02b80c5005b 0x1d843b185ef0b22)) (q (w 0x8c51c8a3b0b1a 0x5c005826b003a 0x10543c5401d8eaa 0x9ac0164023881e) (w 0x164424380170016 0x12143b085e30ec6 0x1d8c2c8802c804f 0x2c135852d005b))) (q (q (w 0x6d2017c761002e 0x13e41e4806700da 0xac01f8ab68067 0x2c135802c8057) (w 0xcaa01ec761002e 0xf04298804502ce 0x4f42b284ef0142 0x7242e98033054a)) (q (w 0x9ac1b7803d0d46 0xbc00b810d0016 0x1eb42b985ac8067 0x5bc3ac83370cf6) (w 0x74c050850f1092 0x163c13382ab05d6 0x1e2417685650ad2 0x6340e485d30836)))) (q (q (q (w 0xbc3b0800b04d6 0xb4119800d018e 0x1d8400b800b04d6 0x130c0158762805b) (w 0xcc01684990982 0x11dc22a80170016 0x12143b084870906 0xe2456580270466)) (q (w 0x9e4c7848308ee 0x1d7a015c28f0071 0x5fc401402d804e 0xac01687370c6a) (w 0x290c52087610ec6 0xae22a8017051e 0x1cdc0fd8329028d 0x27f400f80850eb2))) (q (q (w 0x6e408480070076 0x3341de83c7099e 0xdb41e18ab10fbe 0x123c3ae838907e6) (w 0x8cc038806508fa 0x5c0158027021a 0x1d5400e800b04d6 0xb61858746803f)) (q (w 0x1d74109875f006a 0x8c5588a111182 0x2c1a9840f0052 0xe242c38057002e) (w 0xac2f885c308aa 0x124c062847f0922 0x1c3c3a34023804e 0x160c51182130ebe))))) (q (q (q (q (w 0x1d742b3856f07ce 0x17c401189090836 0xe2400580170b0e 0x124c062847f0922) (w 0x8e22a80270056 0x128c36289950e95 0x84c24c82ed0546 0xa629685d30baa)) (q (w 0x53c037802d0eb1 0x15a43c482670292 0x1d7422a80290ace 0x3141c480230b3a) (w 0x2c015847f0922 0x1e241334029802e 0x174c3dc802d8ad2 0xb62b3802c805f))) (q (q (w 0x175417684a30e8d 0x230401784d3005a 0x1d7429684550052 0x3141c480230b3a) (w 0x2c00b847f0922 0xc2011c0270ebe 0x1dea014c0dd030e 0x1d743af80290e3e)) (q (w 0x104a014c0170016 0xf0c3ef89fd099e 0x1d8c01483f306da 0x124411983890046) (w 0x7c24980c508fe 0x7422a80270056 0x5c086800b04d6 0x10bc3b0401d8eaa)))) (q (q (q (w 0x8e3af801f8eb6 0x16fc060858708e9 0x126428880fd0b82 0x61c00587f102c6) (w 0xe02013c2e5002e 0x1e9434883d70f9a 0x209c34d861d0c46 0x1cdc3a380270a4a)) (q (w 0x115c067857907b6 0x7ec1ac846508c2 0x11543af87590eb6 0x170c210826b002e) (w 0x9e011800b0b02 0x100c37386190385 0x21fc34187fb0f32 0x1b4436386cb0a66))) (q (q (w 0x61c4ca857907b6 0x1d7c3ac875b00a6 0x5c3aa801d004e 0xe2417289be804f) (w 0x24dc2ce80550e6e 0xf6c56d85dd0b36 0x1d6c029801f0af2 0x7401387630ebe)) (q (w 0x2aa00fc755002e 0x9e3af875b07de 0x7400f80298eba 0xae44b8902803f) (w 0x178c20e8b8516fd 0x6b42d0402d897a 0x250c1f88388805f 0x12d2018c1ad005e))))))))) (q (q (q (q (q (q (q (w 0x2144cc40338a26 0x15e40ce86030556 0x7ec4f585c0806b 0x1404340802d0a22) (w 0x157431285e90f8a 0x1bcc3b0845507ce 0x1e6430184050812 0x7c005826b0ff6)) (q (w 0x15e402980170eb2 0x1d1a016c01d0eb6 0xa1438c80d50342 0x1cdc016861f075a) (w 0x7c005810d00c6 0x7400b875b0eb2 0x1c6403587468073 0x2c01c81ad032e))) (q (q (w 0x740298017003e 0x1f4042802c8073 0x2d9453a87610d1a 0x5c3ad8759003e) (w 0xe43aa801d00a6 0xc42c380348077 0x1f43b0808d08aa 0x1d6c00f802d010a)) (q (w 0x1c6401c801d00a6 0xde201cc7550076 0x1b8c34683cf0752 0x11741f58902807b) (w 0xf451683d50706 0xfe344868d0a26 0x1d842f4848d0061 0xe430f863b007e)))) (q (q (q (w 0x7c005803b0e32 0x7402980170eb6 0x12fc06540398842 0x1d8403a87470bd2) (w 0xa1401f80cd01aa 0x1cdc016861f0c76 0x2c086803900c6 0x5c3ad8759003e)) (q (w 0xb6210801d00a6 0xe64a18b2f127d 0x1c3401e84b1101d 0x115422e846d006a) (w 0x161c3b185910066 0x1d8428980390bc6 0x12fc07e800700b6 0x60c39b87470e32))) (q (q (w 0xb40b7817d02ee 0x7c26e800b0842 0x14c00b875b0eb2 0x72a016c755003a) (w 0x199c359826d0c6e 0x161c0b180350a4e 0x13d427b86430796 0x2ca42568499112e)) (q (w 0x374135876303f6 0xfa448184550a26 0x1cdc5b28719035a 0x2c00b857911c6) (w 0x13dc01782d4806b 0xd42f180399246 0x1cdc38c8455035a 0xfa44718b651206))))) (q (q (q (q (w 0xb43ae83ef0ec2 0x1d643ad80530af2 0x1d5400b801d003e 0x118c10e401f8016) (w 0x1a6c29287f0805b 0x290c0114035940a 0xa4147858d0bde 0x7c147858d0bde)) (q (w 0x1d7a00ec01d0eaa 0x8e00e801f887e 0x2bb2014c6690fa5 0xee2bc846d06be) (w 0x20f4541863700b1 0x1fec3cb87a10a92 0xfe1f4861f0c3a 0xfa441e86751179))) (q (q (w 0xaa020c36906ce 0xfa404c808b0bf2 0xae00b836906ce 0xdd428986b70899) (w 0x1b9c01587b70236 0xfc1f480410d56 0xae005801701ba 0x6741be81e90385)) (q (w 0x2641ac87990c0a 0x10a435987fb107a 0xac1f4858301ba 0x1d743ac800b002e) (w 0x8e3ad8023020e 0xae29684cd10e1 0x7401184430ebd 0xee441d87188047)))) (q (q (q (w 0xb5c2788243010a 0xa3c2f783590e6e 0x3743aa80230ebe 0x110c3ad800b002e) (w 0x1d6a01fc75f003a 0x1063af801d0886 0x189c40480690e8d 0x5a435386af02e2)) (q (w 0x1041f4809508de 0x5c00580dd007e 0x17bc27687610ae6 0x1d7c3aa8023051e) (w 0x1d7c57d875d003a 0x1d82011c7550046 0xd2c0b0830d122a 0xb5c0ca88b7030a))) (q (q (w 0x24dc03487370e32 0xd641ed80cf0e8e 0x5e42d9403f8af2 0x1484042874705ba) (w 0xb6413489b908aa 0x8c00b800b01e2 0x10ec3ad8755051e 0x253c38b4041803a)) (q (w 0x5bc0bc81850e6e 0xd140b089370932 0xfc3b180410ec2 0x1d6c1ac85790b0a) (w 0x5c3ae843b07b6 0x1d541478023003a 0x1061ac8032807f 0x54162404388c6)))))) (q (q (q (q (q (w 0x16043f785c90a4a 0xe0a00ac4630b22 0x146c00a84a5093a 0x1f4431d851d0b52) (w 0x1b1431387fb0f5a 0x274443e86d10d8e 0x56231859107b6 0x5fc0c2890f0e29)) (q (w 0x11443fe404582de 0x5c01f800b01ba 0x1a451b40498046 0x1e84009871904ea) (w 0x1b1c36286270f32 0xa3c02488af0da2 0x161400580dd0b06 0x8c00e8017007e))) (q (q (w 0x11ac39b40498eaa 0x161414780450092 0x108422480650ec2 0x7400b810d007e) (w 0x1163aa802309ba 0x9ec3b1831b0e8d 0x2c06e85830946 0x11ac0bf804505da)) (q (w 0x112403287610e6e 0x5c086803f0842 0x11601184dd003a 0xd44336816f13f5) (w 0x12e176882b04e2 0x7b40248a4d10f1 0x12c1a5834902de 0x8d42b783b911b6)))) (q (q (q (w 0x31403f8aa70486 0x11242c2804505ae 0xfc210858301ba 0x5c086800b051e) (w 0x8c26e801d0eaa 0x12842eb8762807f 0x159c1f384270932 0x5c06e85830046)) (q (w 0x19244cf40458016 0x1a443688045115e 0x187431186270f42 0x112400580dd023a) (w 0x43401184dd003a 0xf42022c421002e 0x1e942c184e90222 0x186408b40498f42))) (q (q (w 0x189c3cc86e70232 0x1b4436386cb0d06 0x1dc2025c57301ba 0x119c15e86790d0a) (w 0x12c274810b0092 0x1d643b081271502 0x1141ed804f009a 0x160c01f80230f1e)) (q (w 0x255c005801701ba 0x4342108449018a 0x8c26e801d002e 0x17f45a040458eaa) (w 0x189434086210216 0x122025c6270da2 0x13415e82210d9a 0x46408e80130102))))) (q (q (q (q (w 0x1e3c21083db0096 0x3742c181271502 0x742c280448093 0x11642c987b0808b) (w 0x61c3ac404b8936 0x8c00b803f008a 0x1a7c2c48956808b 0xd544368a2c80af)) (q (w 0x22bc34483830d92 0x160405788270c76 0xbdc23c83db030e 0x2c7406c81ca80b3) (w 0xe0c40e8647052e 0xcdc412821f0442 0x189c34086d1110a 0x1f4423c80590c4a))) (q (q (w 0xbdc2c080af0f4a 0x20c2734059830e 0x1874362863b104a 0x1d6c05783db00b2) (w 0x5c17b81870b02 0x1d6402cc0230016 0xfc00e875500ae 0x17e01f875880b7)) (q (w 0x10ec3ad85750029 0x17c0c3875d0ec2 0x114011801d00b6 0xe2200ac00b002e) (w 0xb9458a805b937e 0xb43b085dd0056 0x1d543ae843b0eb6 0x2c00b8023003a)))) (q (q (q (w 0x543b18045005b 0x1d8a00ac03f0eb2 0x10843ac802d00b2 0x137400e810d0892) (w 0xb601f80170046 0xc8409d80610711 0x11405c8746808b 0x1d6435d87630a5a)) (q (w 0xb421d80c50eba 0xfc00b8023003a 0x85c46085230016 0x1d82022c755002a) (w 0x16606e84a10f0e 0x1840fa8b551089 0x5e43a5832105c2 0x42a02fc0c5030e))) (q (q (w 0x49c15886c51682 0x1d643b080010092 0x37402c876300be 0x10ec02b875d0b06) (w 0x16142c5802d008a 0xbb4011801d0eaa 0x2c01f8017002a 0x1a0428a87588003)) (q (w 0x47431386d10c4a 0x237c3d2823f0f9a 0x2c00b80dd0046 0x190c0008737007e) (w 0x47404387cc802b 0x1a6c00a861d01ae 0x5c06e802311be 0x1cdc01f87590016))))))) (q (q (q (q (q (q (w 0x116c53f40158002 0xdcc0f5402d8936 0x15342af85611506 0x17cc048863d1036) (w 0x4740098087009a 0x189c3cc87a101ae 0x1b4436386c50cde 0x1e3c016801508d2)) (q (w 0x160c06e87590e6e 0xfc00088df0016 0x4e3ae8023002e 0x22bc36387fb14f9) (w 0x8c232803f11be 0x5c0008737012a 0x74009843b0eb6 0x1f3450284e48003))) (q (q (w 0x1fec06883d30d8e 0x29f44d189a5081a 0xfe2009c57906b2 0x82c0514015856e) (w 0xe3c516401d8406 0x139c29f84790d12 0x19e43898653115e 0xad410f86910ffe)) (q (w 0x19b43d2866f055a 0x222443188170cd6 0xbdc0c383db046e 0xcdc1568b468047) (w 0x189433c85e70d86 0x199c33687a5105a 0x3fc21d875a805b 0x23c432d84aa807f)))) (q (q (q (w 0x3642fc87cd008b 0x8dc3d5803501a2 0x115c23083db0b02 0x11201ac09b0026) (w 0xfdc29d4045809e 0x19342928517037e 0x19b440d40498d36 0xaec4fc8625009a)) (q (w 0x11402486431366 0x115c01a82ff0602 0x160411b801308c2 0x199a01ac3db0136) (w 0x17e440d83ed0ed6 0x20ca024c6431366 0x187c434404f901a 0x193428289b30092))) (q (q (w 0x8dc17f8301058e 0x15e0df809b0b02 0x1343e4888f0701 0x1b044cd405981b2) (w 0x1e64389873908f2 0x17e333866f0ff6 0x2cdc1c0868f164d 0xf5c13888870226)) (q (w 0x160402b805900be 0xd42be83db126e 0x70411b809b009e 0x26c11b8359009e) (w 0xf3429487f0806b 0x26cc502869b0c9a 0x1eac009804508c2 0xad41568581015e))))) (q (q (q (q (w 0x61c04d82f7115a 0x4e01a857d046e 0x5c00085a7007e 0x1b9c3b640358016) (w 0x87c33d867f0ff6 0x17fc326815b00ba 0xab406880d91366 0x160411b88ad0f56)) (q (w 0x15f417b80150136 0xe3412c8536807f 0xd6439c84050ab2 0x165c1ea869a80af) (w 0x14dc1d58b271366 0x1a44373885f0802 0x1a94355866f0fa2 0x7042c080570d5e))) (q (q (w 0x8dc04d8359009e 0x15e2be82f7002a 0x13433686250235 0x8dc4d980490802) (w 0x1ce2024c09b0b02 0x1c3434d87fb07d6 0x245c2e583d5079e 0xccc326852700ae)) (q (w 0x6fc01f82f7055a 0x8dc04d804f0382 0x36459b403f86b2 0x15e20083d7009f) (w 0x3fc21f80350ebd 0x9c40278886806b 0x20fc39c855307da 0x14143ce86670cc2)))) (q (q (q (w 0x26c11b82ad05de 0x7e00f80fe809f 0x2dfc02cc4d10e8d 0x20fc06a8a7d08aa) (w 0x1e7430f86611516 0x1d8c2ee80ff0a0a 0x400f809b006a 0x29f202ec0170016)) (q (w 0xaac2de84550dea 0x1d8c2ee859b00ba 0x400b809b006a 0xebc271405d803e) (w 0xf6c3448a2d119a 0x26e447488df0c76 0x43412580190016 0xd43b185dd0056))) (q (q (w 0x1abc313835901fe 0x1fec36386ab0d22 0x26c00f845514fa 0x2a2200fc001002e) (w 0x2c3a3873701aa 0x115453e86af0c4e 0x7c00080170136 0x1d8c2ee859b0b7a)) (q (w 0x166c2de88e9006a 0xd43b185dd0056 0xc3c3ac401f81fe 0xd43b1805d003e) (w 0x7e07f843b0eb6 0x15a01ac0970089 0x1fda00ec01d005a 0x34c543800d142e)))))) (q (q (q (q (q (w 0xb600f83f31002 0x92c00c85dd0eba 0x137400b810d0002 0x116249801f064e) (w 0x2c13582950b19 0x41258017021a 0x1160228057803e 0x67c2dd80c31455)) (q (w 0x7c2f582df0de2 0x1163ad80450926 0x17600b817f0e6d 0x1ffc40084991142) (w 0x170415582550cc2 0xfcc54380d31456 0x2c11b857b0bd6 0x3240e88a09010a))) (q (q (w 0xe4202fc001003e 0x1f82030c59d03a2 0x35425483030f82 0x1843b183db0e8e) (w 0x17ac00b800b00be 0x92c00c875d003e 0x11400b810d0002 0x1d0417b801480bf)) (q (w 0x7401140618eee 0xbdc2c08237006a 0x15c2ee876300ba 0x92c00c804500be) (w 0x2c00b8001021a 0x1dcc1a988c8803b 0x7441b2849901a6 0xf0c53088eb0c02)))) (q (q (q (w 0x1ea406680d101b2 0x160411b83db006a 0x2c02b85dd0ec6 0x5c049801f07e6) (w 0xd9447640238002 0x12641a9800d1256 0x282440080d3150e 0x1d2c50b80c903a2)) (q (w 0x7439e80230606 0x17743b1806107e6 0x2c02e805f00ae 0x5c086824b0032) (w 0x114000857b003e 0xd0c3af40198eb6 0xb200ec01f1486 0x543a183270926))) (q (q (w 0x177406d876305ee 0x7402b85e90ef2 0x2c2bd80190eb6 0x41258017021a) (w 0x112a00ac01f0b4e 0x20cc32c84990ab2 0x3c0e084ab01fa 0x4c000400f846e)) (q (w 0x5c00a85a70016 0xc3c02d40138ec6 0x166c015805700aa 0x3fc0098adb0bba) (w 0xc3c00d4013803e 0x17742cd805707de 0xff400f85a70872 0x202200cc013002a))))) (q (q (q (q (w 0x33400dc455116a 0x159c1f384350d9e 0x1f141b684bb0366 0xf7c2be809b0712) (w 0x8e0d18838803b 0x464155816f1581 0x19b441686250f3a 0x1d1c06a83190cce)) (q (w 0x1d7c00e80230136 0x2c00085eb01fe 0x4c00a801f002e 0x193200ec0190ec6) (w 0x199c38689c7009e 0x12401f850503e6 0x193c3a88359001e 0x17a406d877903c6))) (q (q (w 0x1d8c2c0801d00ae 0x2c125810d0032 0x5c04d801f0b4e 0x4c00080150afa) (w 0x16440148400801f 0x18a414d88548027 0x34406c8011000a 0x464427814501aa)) (q (w 0x19843128631023e 0x8dc3ed82c308d6 0x5fc00080930016 0x3c3b04005802e) (w 0x182a002c0050023 0x1d6c0058001046e 0x200200ac00f0ec2 0x661f987c51466)))) (q (q (q (w 0x6425e89d30ec5 0x1f6c30687070eba 0xb0c00b800b046e 0x34a00ec0150002) (w 0x10ac453835308aa 0x197c36b82c30a26 0x1d843ed860d0e0e 0x2c0008237001e)) (q (w 0x5400e8783002e 0x1e0a00ec00f0ec2 0x5400e84430876 0x3240844005800a) (w 0x2400380210786 0x5c086800b04d6 0x1d62003c3f30876 0x4400080170c0e))) (q (q (w 0x115402c88008013 0x1d8c00b800108e2 0x4400582f705ea 0x282422a85ae802b) (w 0x22b433d80850f5a 0xae43ad801515d2 0x8dc0048759030e 0x442bb80170016)) (q (w 0x5e421140098002 0x285406683db0e8e 0x2c439b4015942e 0x12640428015001a) (w 0x10ec00b804713fa 0xd87e6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,52),(2,704541),(3,118211795460229),(4,14429978721),(5,54),(6,968391026732179484),(7,253),(8,124),(9,38388006954214600514904086),(11,24),(12,1013431976446320853),(13,547213022973671684306299437076),(18,15385557452101199568956),(19,123159665344599),(23,77379554481080115515334801),(24,77379554481080116186423441),(25,572025878327500868),(26,238718270189019141),(28,633902377437140877203553362065),(29,563017029335531597),(30,228705666981956),(32,69827377725525),(33,69827377766485),(37,37783211994024354503123024),(41,1736773),(53,306275013311537169),(70,229256563753028),(78,69824827285535),(116,11419297417659570975138525025076594735262483005456),(122,2535541387121168470152288288178180),(125,13614228602836563968004),(128,812117985543140905508285775876),(129,1967616587058224129016872330010633),(130,71116253667614365630179750541390979092),(154,210469454010749894714980565017),(161,7707625171273678506501643878965294),(168,38388006751549868504162324),(181,15385147571204566581301),(201,725166955476254736),(217,77379554463065167384551569),(228,1153061707440578750),(278,3457034776187504008906131758849075242554540052),(294,24181025289111941813510152),(314,107607016050124852797030404),(316,1657463208720212016),(319,77379554490087315307241629),(326,38388006882151508784439321),(332,1148541614333091997),(357,9445602261633114284177),(358,15975452360722967076886),(369,314474551308705532734266056724),(382,68623342616573736732573137989661982745),(387,38083524784862568407949342),(396,11437553313092724842521),(401,1932108017655521300),(415,77380661308229890432295069),(429,1148555359034024095),(445,26296534923593984560586777),(447,2951794321361308139528),(449,224306412503116),(466,562996687028002841),(515,9445881505704557863102),(573,123709890871453),(604,77379554476576516424859807),(641,486442089626935301),(674,11437373172956055117849),(718,1153061706836664527),(719,68725651464277),(767,222652312633348),(774,3547445),(775,15237542059880044871702),(787,3547417),(795,1540278906819895303),(797,15090697706923012390937),(805,216060075294796),(808,222105241501740),(823,3547447),(844,124826276771591381934350340),(846,208915598884924),(860,3514711),(864,23891435597),(883,3481969),(887,1013427028241186973),(892,202318528651281),(900,1711537191580508205),(917,14027366532),(919,15385147566806520184885),(924,186922681647124),(930,1540298698364862486),(932,1769943792292634630),(959,9408852908468805558429),(960,14020660519682112651324),(970,93696436884977388666396697),(972,3416421),(976,3383639),(978,3383607),(980,292172589650934328110566522900),(982,3416445),(984,309521886338974382107604516944),(994,1013428677844287695),(1003,1711436585125765173),(1004,37783433390988083417710640),(1017,3121461),(1026,1878069771338547260),(1028,1261087062178840596),(1037,93702598237104098211184646),(1044,11363757332347545362452),(1046,3416373),(1052,77379554463065167250063519),(1053,306258520033099793),(1075,11474437830878757224508),(1111,193520556802080),(1112,309521886338974364513270726688),(1133,9663881225),(1160,38385793119740276307787798),(1169,9445746396616225054880),(1185,77379554476576516559077533),(1187,13134604257417039740937),(1233,27808430103891370167156756),(1254,869283249304879120),(1257,208915733127228),(1273,999917878962077719),(1284,120960709206164),(1338,180324470562833),(1342,186923151433748),(1344,37783285731457754636484630),(1407,12618577314011262107670),(1435,207187024543793156),(1437,14020088509751603486811),(1443,261234070108037126),(1467,1148555358832697503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1561413 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x3600680070e6d 0x443b180430eb5 0x64c39a4015801a 0x47c06a8051139a) (w 0x76197816f0232 0x176410d852304f1 0x3c18d84d1069a 0x5e44d1401f8bca)) (q (w 0x7400f874701aa 0x183437388290556 0x29f435786ab0c4e 0x404d846306b2) (w 0x5400b80110016 0x14004800d0eb6 0x248c1f3801a8013 0x932006c7c50366))) (q (q (w 0x236c38c83cb01aa 0x20e401784fb0e8e 0x32008c3590916 0xe2425d836d13e6) (w 0x2c0d789430022 0x10fc00b80010136 0x15dc3af87370bde 0x36000800f0ec2)) (q (w 0x1bbc003872b09f5 0x1d6c21f83f3090e 0x1d8a003c5ef035e 0x12fc25e8735051a) (w 0x1cfc008c0190932 0x343af843f000e 0x1d8400080170016 0x440054007801e)))) (q (q (q (w 0x3621f8001002e 0x1cf400683a50e7d 0x18ea006c001002e 0xc6453a8639031e) (w 0x11b422e864b0706 0xf4333861f0d1a 0xd64289816b0082 0xb8a008c5770eea)) (q (w 0x5617b82b90136 0x22c4383810f0599 0x5428982e30f02 0x164400882b905ee) (w 0x1d842bb80170016 0x460038001001e 0x19fc38e86e70df1 0x5615c8337026a))) (q (q (w 0x1d2c38d835900d5 0xbb40b780150eea 0x101c3bf84f70062 0x178c25e859d08f6) (w 0x411b80110ec6 0x3421f80170016 0x460078761000e 0xa343a582b902a1)) (q (w 0x12fc25e80850ec6 0x121c00c8a090932 0x421f800d0022 0x3c3b080170016) (w 0x14004875f000e 0x1fcc41440058eba 0x183a003c5770b56 0x4741bf861d006e))))) (q (q (q (q (w 0x1942004c0d9009a 0x1f5c29d8543040e 0x20b43d686e70e12 0x3628986670cd6) (w 0x8dc01a810301e9 0x4606e85831502 0xd5c457808d0d8d 0x44005401588ce)) (q (w 0x541ed80050002 0xddc4024011802e 0x190440d8667001a 0x46402687490bfe) (w 0x8dc01a8513023a 0x15642c982fc802b 0x2014384869d06ae 0x187c30e882d0f5a))) (q (q (w 0x22400a40198a26 0x3742c180190232 0x9cc1048b46802b 0x1ea408c861d0f4a) (w 0xe11b80030112 0x1d1436083cf0285 0x2cdc1b486370012 0x9cc13a82091676)) (q (w 0x1eb43d287a10a8a 0x160c30f861d0f32 0xd4289857701ba 0x1e644a34009846e) (w 0x190440d8667001a 0x13412787490bfe 0xc004811d0232 0x4400a82c10566)))) (q (q (q (w 0x3742c18237006a 0x15dc0058017000a 0x219a001c5130002 0x24443ca80130a72) (w 0x16442bb80dd0572 0x199c330822c8013 0x26c1f4872f0646 0x362bb80dd0b06)) (q (w 0x1a008c46701d1 0xa643b140138586 0x1d7c3a387370eb6 0xdec0be83a50012) (w 0x2c00081870572 0x260018005002e 0x7242c5847b0efd 0x562f7831b067e))) (q (q (w 0x110c2c5800d0eb5 0x1400080170016 0x167c3ad400d8bde 0x1c6401c8455090e) (w 0x1400a874702ea 0x1d6400685ef002e 0xc0b785130012 0x1d1c2c7835a802b)) (q (w 0x24c1618171000e 0x5c00580150e6e 0x1d6428980030002 0x24c00940158012) (w 0x1d6c24c827e8027 0x1bec04d80970d32 0x4c39b89d3000e 0xe2200cc5130b22)))))) (q (q (q (q (w 0x13ec491841f072a 0x26c3ad84870972 0xd7434c401b810a 0x1c64404883b0c3a) (w 0x248c24c838907c6 0x121c13f84b909f6 0xbf4352401d81ba 0xfa439c803b08ba)) (q (w 0x74029875b0066 0x1cdc00c82c10036 0x164404e87470026 0x17bc00680150ec6) (w 0x5bc005800109ba 0x144c00b80050006 0x1ec2006c0090eb2 0x12c2c884a10022))) (q (q (w 0x46289857707b6 0x150c3ec84df01f5 0x1c155834d0436 0x5bc2bb80dd0b06) (w 0x1e289850307b6 0x163c2ac8aff16ed 0x5c00280dd0b06 0x41435c80070016)) (q (w 0x17940bc87470636 0xc0c280110ec6 0x160c06e800d0ebe 0x2c00b8001000a) (w 0xc1a003c0090eb2 0x942a282730e12 0x1a34337860d0f5a 0x4542c581010d2a)))) (q (q (w 0x1c16580850112 0x1c6400887630bca 0x61439b804b0e8e 0x5fc1ed850302f2) (w 0x1d64006875f004e 0x160c21082370012 0x42bb800b01ba 0x144c00b80050006)) (w 0xf0ec2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h50 h56 h64 h115 h116 h122 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3981 u20 20) u84 84)
  have u81 := (R (R Z3982 u20 20) u84 84)
  have u33 := (R (R Z4020 u20 20) u84 84)
  have u97 := (R (R Z4021 u20 20) u84 84)
  have u36 := (R (R (R Z4022 u20 20) u84 84) u100 100)
  have u53 := (R (R Z4028 u20 20) u84 84)
  have u117 := (R (R Z4029 u20 20) u84 84)
  have good : Claims4 f s1561413 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1129,Z2135,Z3327⟩,⟨(R u65 Z446 65),(R Z1393 u123 123),Z2365,Z3618⟩,⟨Z555,Z1571,(R (R u50 Z2562 50) u52 52),Z3876⟩,⟨Z793,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z3012 57),Z4122⟩⟩,⟨⟨(R u65 Z67 65),(R u56 Z1197 56),Z2170,Z3434⟩,⟨Z478,(R u85 Z1481 85),Z2388,Z3670⟩,⟨Z594,Z1595,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3919⟩,⟨Z812,(R u101 Z1938 101),(R u121 Z3143 121),Z812⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1265 121),(R u124 Z2259 124),Z3500⟩,⟨Z502,Z1518,Z2416,Z3752⟩,⟨Z671,Z1634,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3951⟩,⟨(R u50 Z903 50),(R u101 Z1988 101),(R Z3210 u122 122),(R u50 Z903 50)⟩⟩,⟨⟨Z293,(R Z1336 u122 122),Z2340,Z3569⟩,⟨Z528,Z1543,(R (R Z2456 u44 44) u64 64),Z3826⟩,⟨Z757,Z1756,(R u57 Z2928 57),(R (R Z4032 u20 20) u84 84)⟩,⟨Z1076,Z2046,Z3294,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),(R Z2141 u44 44),Z3335⟩,⟨Z462,(R u124 Z1427 124),Z2369,Z3651⟩,⟨Z559,Z1579,(R u116 (R u115 Z2626 115) 116),Z3880⟩,⟨Z797,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 Z3097 124),Z4140⟩⟩,⟨⟨(R u65 Z71 65),Z1216,(R Z2194 u44 44),Z3446⟩,⟨Z486,(R u85 Z1493 85),Z2392,Z3710⟩,⟨Z613,Z1599,Z2826,Z3925⟩,⟨Z816,(R u37 Z1959 37),(R Z3179 u64 64),Z816⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1277 121),(R Z2271 u100 100),Z3517⟩,⟨Z506,Z1527,Z2421,Z3760⟩,⟨Z707,Z1654,(R u57 Z2916 57),Z3964⟩,⟨Z953,Z2009,(R Z3234 u64 64),Z953⟩⟩,⟨⟨Z334,(R Z1340 u122 122),Z2344,Z3575⟩,⟨Z534,Z1547,(R (R Z2461 u44 44) u64 64),Z3830⟩,⟨Z774,(R u36 Z1774 36),(R u121 Z2941 121),Z4039⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),(R u124 Z3302 124),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1159 85),Z2152,Z3357⟩,⟨Z470,(R u124 Z1436 124),Z2373,Z3656⟩,⟨Z567,Z1584,Z2753,Z3884⟩,⟨Z804,(R u37 Z1913 37),(R u57 Z3106 57),Z804⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1233 u84 84) u120 120),(R Z2219 u123 123),Z3456⟩,⟨Z492,Z1504,Z2404,Z3716⟩,⟨Z617,Z1614,(R u115 Z2851 115),Z3938⟩,⟨Z821,(R u37 Z1970 37),Z3183,Z821⟩⟩,⟨⟨(R u36 Z159 36),(R Z1309 u28 28),(R u101 Z2304 101),Z3524⟩,⟨Z515,Z1533,Z2427,Z3764⟩,⟨Z715,Z1658,(R u57 Z2920 57),Z3972⟩,⟨(R u115 Z982 115),(R u56 Z2019 56),Z3257,(R u115 Z982 115)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1364 u28 28),Z2349,Z3598⟩,⟨Z544,Z1557,Z2477,Z3840⟩,⟨Z778,(R u115 Z1811 115),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4056⟩,⟨(R u85 Z1105 85),(R u57 Z2080 57),(R Z3314 u120 120),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1180,(R Z2166 u122 122),Z3417⟩,⟨Z474,(R u21 Z1452 21),Z2382,Z3663⟩,⟨(R (R Z588 u28 28) u44 44),Z1588,(R u56 Z2767 56),(R (R Z3900 u20 20) u84 84)⟩,⟨Z808,(R u101 Z1934 101),(R u57 Z3118 57),Z808⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),Z2250,Z3470⟩,⟨Z498,Z1513,Z2412,Z3722⟩,⟨Z645,(R Z1630 u64 64),(R u56 Z2863 56),Z3944⟩,⟨Z826,Z1983,(R Z3205 u122 122),Z826⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z1314 u28 28),Z2332,Z3563⟩,⟨Z520,Z1539,Z2432,Z3782⟩,⟨Z747,(R u50 (R u36 Z1726 36) 50),(R u57 Z2924 57),(R (R Z4019 u20 20) u84 84)⟩,⟨(R u85 Z1060 85),Z2026,(R Z3262 u123 123),(R u85 Z1060 85)⟩⟩,⟨⟨Z404,(R Z1389 u123 123),Z2358,Z3614⟩,⟨Z548,Z1562,Z2486,Z3868⟩,⟨Z784,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 (R u50 Z2954 50) 57),Z4070⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z3321,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),(R Z2138 u44 44),Z3328⟩,⟨Z455,Z1421,Z2366,Z3619⟩,⟨Z556,Z1572,(R (R u50 Z2563 50) u52 52),Z3877⟩,⟨Z794,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3015 57),Z4124⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1198 56),(R Z2191 u44 44),Z3436⟩,⟨Z479,(R u85 Z1487 85),Z2389,Z3680⟩,⟨Z603,Z1596,Z2806,(R (R Z3922 u20 20) u84 84)⟩,⟨Z813,(R u101 Z1939 101),(R u121 Z3144 121),Z813⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1268 121),(R u124 Z2261 124),Z3501⟩,⟨Z503,Z1519,Z2417,Z3756⟩,⟨Z678,Z1644,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3952⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1995 101),Z3211,(R (R Z904 u17 17) u20 20)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1337 u122 122),Z2341,Z3570⟩,⟨Z529,Z1544,(R Z2457 u44 44),Z3827⟩,⟨Z760,(R (R (R Z1761 u97 97) u100 100) u114 114),(R u57 Z2929 57),(R (R Z4033 u20 20) u84 84)⟩,⟨(R u21 Z1077 21),Z2052,(R u124 Z3296 124),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),Z2142,Z3337⟩,⟨Z463,(R u124 Z1430 124),Z2370,Z3652⟩,⟨Z560,Z1580,(R u116 (R u115 Z2627 115) 116),Z3881⟩,⟨Z798,Z1905,(R u124 (R u116 Z3098 116) 124),Z4167⟩⟩,⟨⟨Z88,Z1222,(R Z2195 u44 44),Z3447⟩,⟨Z488,Z1500,Z2394,Z3712⟩,⟨Z614,Z1600,(R (R Z2832 u51 51) u53 53),Z3929⟩,⟨Z817,(R u37 Z1960 37),(R Z3180 u64 64),Z817⟩⟩,⟨⟨Z141,Z1288,(R u37 Z2278 37),Z3519⟩,⟨Z507,Z1529,Z2424,Z3761⟩,⟨Z709,Z1655,(R u57 Z2917 57),Z3966⟩,⟨(R (R (R Z959 u17 17) u20 20) u51 51),Z2011,(R Z3235 u64 64),(R (R (R Z959 u17 17) u20 20) u51 51)⟩⟩,⟨⟨Z335,Z1341,Z2345,Z3577⟩,⟨Z539,Z1550,Z2468,Z3831⟩,⟨Z775,(R (R Z1791 u33 33) u51 51),(R u121 Z2942 121),Z4041⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u124 Z3303 124),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),Z2156,Z3359⟩,⟨Z471,(R u124 Z1439 124),Z2374,Z3658⟩,⟨Z570,Z1585,(R u56 (R u50 Z2764 50) 56),Z3886⟩,⟨Z805,(R u37 Z1915 37),(R u57 Z3111 57),Z805⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1234 u84 84) u120 120),(R Z2220 u123 123),Z3460⟩,⟨Z495,Z1507,Z2406,Z3718⟩,⟨(R Z642 u5 5),Z1620,Z2852,Z3939⟩,⟨Z823,(R u37 Z1971 37),(R Z3184 u64 64),Z823⟩⟩,⟨⟨(R Z162 u20 20),(R Z1310 u28 28),Z2325,Z3525⟩,⟨Z516,Z1536,Z2428,Z3776⟩,⟨Z722,Z1712,(R u57 Z2921 57),Z3980⟩,⟨(R (R Z983 u81 81) u84 84),(R u36 Z2022 36),(R Z3258 u123 123),(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨Z372,(R Z1365 u28 28),Z2353,Z3602⟩,⟨Z545,Z1558,Z2482,Z3854⟩,⟨Z780,(R u36 Z1822 36),(R u57 (R u50 Z2951 50) 57),Z4064⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),Z3317,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1182,(R Z2167 u122 122),Z3427⟩,⟨Z475,(R u21 Z1467 21),Z2383,Z3665⟩,⟨(R (R Z589 u28 28) u44 44),Z1589,(R u56 Z2768 56),Z3903⟩,⟨Z809,(R u101 Z1935 101),(R u121 Z3132 121),Z809⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),(R u124 Z2252 124),Z3471⟩,⟨Z499,Z1514,Z2413,Z3724⟩,⟨Z648,(R (R Z1631 u28 28) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3945⟩,⟨Z827,(R u101 Z1985 101),(R Z3206 u122 122),Z827⟩⟩,⟨⟨Z284,Z1317,Z2333,Z3564⟩,⟨Z521,Z1540,Z2434,Z3783⟩,⟨Z748,(R u36 Z1727 36),(R u57 Z2925 57),(R (R Z4023 u20 20) u84 84)⟩,⟨(R u85 Z1062 85),(R u56 (R u36 Z2028 36) 56),(R Z3263 u123 123),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1390 u123 123),Z2359,Z3615⟩,⟨Z550,Z1563,Z2487,Z3873⟩,⟨Z787,(R (R u36 Z1840 36) u44 44),(R u57 (R u50 Z2955 50) 57),Z4077⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),Z3322,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),(R Z2139 u44 44),Z3331⟩,⟨Z459,Z1423,Z2367,Z3620⟩,⟨Z557,Z1573,(R (R u50 Z2565 50) u52 52),Z3878⟩,⟨Z795,(R u101 Z1889 101),(R u124 (R u116 Z3095 116) 124),Z4132⟩⟩,⟨⟨(R u65 Z69 65),(R u56 Z1202 56),(R Z2192 u44 44),Z3437⟩,⟨Z481,(R u85 Z1488 85),Z2390,Z3707⟩,⟨Z604,Z1597,(R u56 Z2814 56),Z3923⟩,⟨Z814,(R u101 Z1940 101),(R Z3155 u117 117),Z814⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1271 121),(R u124 Z2265 124),Z3505⟩,⟨Z504,Z1521,Z2418,Z3758⟩,⟨Z694,Z1648,(R u57 Z2914 57),Z3960⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u101 Z1998 101),(R Z3232 u64 64),(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨Z331,(R Z1338 u122 122),Z2342,Z3572⟩,⟨Z531,Z1545,(R (R Z2458 u44 44) u64 64),Z3828⟩,⟨Z771,Z1765,(R u121 Z2939 121),Z4034⟩,⟨(R u21 Z1078 21),(R (R Z2058 u100 100) u120 120),(R u124 Z3297 124),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1156 85),(R Z2143 u44 44),Z3339⟩,⟨Z465,Z1432,Z2371,Z3653⟩,⟨Z565,Z1582,(R u116 (R u115 Z2630 115) 116),Z3882⟩,⟨Z799,(R u37 Z1907 37),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z799⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1230 u84 84) u120 120),Z2203,Z3449⟩,⟨Z489,Z1501,Z2399,Z3713⟩,⟨Z615,Z1603,(R u115 Z2849 115),Z3930⟩,⟨Z818,(R u37 Z1961 37),(R Z3181 u64 64),Z818⟩⟩,⟨⟨(R u36 Z150 36),Z1293,(R u37 Z2291 37),Z3521⟩,⟨Z512,Z1530,Z2425,Z3762⟩,⟨Z710,Z1656,(R u57 Z2918 57),Z3970⟩,⟨(R u115 Z980 115),(R u36 Z2016 36),(R Z3236 u64 64),(R u115 Z980 115)⟩⟩,⟨⟨Z344,(R Z1362 u28 28),Z2346,Z3578⟩,⟨Z541,Z1553,Z2474,Z3832⟩,⟨Z776,(R u115 Z1808 115),(R u121 Z2943 121),Z4048⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),Z3306,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2161,Z3410⟩,⟨Z472,(R Z1441 u84 84),Z2375,Z3660⟩,⟨Z576,Z1586,(R u56 (R u50 Z2765 50) 56),Z3896⟩,⟨Z806,(R u101 Z1932 101),(R u57 Z3112 57),Z806⟩⟩,⟨⟨(R u1 Z102 1),Z1235,(R Z2221 u123 123),Z3463⟩,⟨Z496,Z1511,Z2409,Z3719⟩,⟨(R Z643 u5 5),(R (R Z1628 u28 28) u64 64),(R (R Z2856 u117 117) u120 120),Z3940⟩,⟨Z824,(R u37 Z1972 37),Z3188,Z824⟩⟩,⟨⟨Z178,(R Z1311 u28 28),Z2329,Z3545⟩,⟨Z518,Z1537,Z2429,Z3778⟩,⟨Z723,(R u36 Z1723 36),(R u57 Z2922 57),(R (R Z4017 u20 20) u84 84)⟩,⟨(R u21 Z1044 21),(R u56 (R u36 Z2023 36) 56),(R Z3259 u123 123),(R u21 Z1044 21)⟩⟩,⟨⟨Z401,(R Z1366 u28 28),Z2354,Z3610⟩,⟨Z546,Z1559,Z2483,Z3861⟩,⟨Z782,(R u36 Z1825 36),(R u57 Z2952 57),Z4068⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),Z3318,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1190,(R Z2168 u122 122),Z3432⟩,⟨Z476,(R u85 Z1475 85),Z2385,Z3666⟩,⟨(R (R Z590 u28 28) u44 44),Z1591,(R u50 Z2770 50),Z3907⟩,⟨Z810,(R u101 Z1936 101),(R u121 Z3137 121),Z810⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),Z2253,Z3488⟩,⟨Z500,Z1515,Z2414,Z3742⟩,⟨(R Z669 u69 69),(R (R Z1632 u28 28) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3946⟩,⟨Z883,(R u101 Z1986 101),(R Z3207 u122 122),Z883⟩⟩,⟨⟨Z287,Z1326,Z2335,Z3566⟩,⟨Z522,Z1541,Z2435,Z3823⟩,⟨Z753,(R u50 (R u36 Z1728 36) 50),(R u57 Z2926 57),(R (R Z4024 u20 20) u84 84)⟩,⟨(R u85 Z1066 85),(R u56 (R u36 Z2030 36) 56),(R u124 Z3291 124),(R u85 Z1066 85)⟩⟩,⟨⟨Z429,(R Z1391 u123 123),Z2361,Z3616⟩,⟨Z551,Z1565,(R u50 Z2551 50),Z3874⟩,⟨Z789,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2956 57),Z4078⟩,⟨(R u85 Z1112 85),Z2117,Z3323,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R Z2140 u44 44),Z3333⟩,⟨Z460,(R u124 Z1424 124),Z2368,Z3644⟩,⟨Z558,Z1577,(R (R u50 Z2567 50) u52 52),Z3879⟩,⟨Z796,(R u101 Z1891 101),(R u124 (R u116 Z3096 116) 124),Z4139⟩⟩,⟨⟨(R u65 Z70 65),(R Z1203 u20 20),(R Z2193 u44 44),Z3439⟩,⟨Z484,(R u85 Z1490 85),Z2391,Z3708⟩,⟨Z605,Z1598,(R u56 Z2815 56),Z3924⟩,⟨Z815,(R u101 Z1941 101),Z3158,Z815⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1274 121),(R u124 Z2268 124),Z3506⟩,⟨Z505,Z1524,Z2420,Z3759⟩,⟨Z697,Z1653,(R u57 Z2915 57),(R (R Z3963 u20 20) u84 84)⟩,⟨Z936,(R u101 Z1999 101),(R Z3233 u64 64),Z936⟩⟩,⟨⟨Z333,(R Z1339 u122 122),Z2343,Z3574⟩,⟨Z532,Z1546,(R (R Z2460 u44 44) u64 64),Z3829⟩,⟨Z772,(R u36 Z1770 36),(R u121 Z2940 121),Z4035⟩,⟨(R u21 Z1080 21),Z2064,Z3300,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1157 85),Z2148,Z3341⟩,⟨Z469,(R u124 Z1433 124),Z2372,Z3654⟩,⟨Z566,Z1583,(R (R u115 Z2646 115) u123 123),Z3883⟩,⟨Z801,(R u37 Z1910 37),Z3105,Z801⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1231 u84 84) u120 120),(R Z2217 u123 123),Z3452⟩,⟨Z491,Z1503,Z2401,Z3715⟩,⟨Z616,Z1606,(R u115 Z2850 115),Z3931⟩,⟨Z819,(R u37 Z1969 37),(R Z3182 u64 64),Z819⟩⟩,⟨⟨(R u36 Z156 36),Z1305,(R u37 Z2296 37),Z3522⟩,⟨Z513,Z1532,Z2426,Z3763⟩,⟨Z713,Z1657,(R u57 Z2919 57),Z3971⟩,⟨(R u115 Z981 115),(R u56 (R u36 Z2017 36) 56),Z3245,(R u115 Z981 115)⟩⟩,⟨⟨Z346,(R Z1363 u28 28),Z2348,Z3579⟩,⟨Z542,Z1554,Z2476,Z3833⟩,⟨Z777,(R u115 Z1810 115),(R u121 Z2944 121),Z4049⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),(R u124 Z3309 124),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1170 85),(R Z2164 u122 122),Z3412⟩,⟨Z473,(R u21 Z1449 21),Z2377,Z3661⟩,⟨(R Z586 u28 28),Z1587,(R u56 (R u50 Z2766 50) 56),Z3897⟩,⟨Z807,(R u101 Z1933 101),(R u57 Z3117 57),Z807⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),(R Z2222 u123 123),Z3469⟩,⟨Z497,Z1512,Z2411,Z3721⟩,⟨(R Z644 u5 5),(R (R Z1629 u28 28) u64 64),(R u56 Z2862 56),(R (R Z3943 u20 20) u84 84)⟩,⟨Z825,(R u37 Z1974 37),Z3200,Z825⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z1312 u28 28),Z2330,Z3547⟩,⟨Z519,Z1538,Z2430,Z3780⟩,⟨Z724,(R u50 (R u36 Z1724 36) 50),(R u57 Z2923 57),(R (R Z4018 u20 20) u84 84)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u56 Z2025 56),(R Z3260 u123 123),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z402,Z1373,Z2356,Z3613⟩,⟨Z547,Z1560,Z2484,Z3866⟩,⟨Z783,(R u36 Z1831 36),(R u57 Z2953 57),Z4069⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),Z3319,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u56 Z1191 56),(R Z2169 u122 122),Z3433⟩,⟨Z477,(R u85 Z1478 85),Z2387,Z3668⟩,⟨(R (R Z591 u28 28) u44 44),Z1592,(R u50 Z2771 50),Z3918⟩,⟨Z811,(R u101 Z1937 101),(R u121 Z3138 121),Z811⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),(R u124 Z2255 124),Z3495⟩,⟨Z501,Z1516,Z2415,Z3746⟩,⟨(R Z670 u69 69),Z1633,(R u56 (R Z2882 u52 52) 56),Z3950⟩,⟨(R u50 Z901 50),(R u101 Z1987 101),(R Z3209 u122 122),(R u50 Z901 50)⟩⟩,⟨⟨Z288,Z1328,Z2339,Z3568⟩,⟨Z524,Z1542,Z2439,Z3824⟩,⟨Z754,(R u50 Z1729 50),(R u57 Z2927 57),(R (R Z4025 u20 20) u84 84)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u56 Z2031 56),Z3293,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1392 u123 123),Z2362,Z3617⟩,⟨Z554,Z1566,(R u50 Z2560 50),Z3875⟩,⟨Z790,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z3011 57),Z4114⟩,⟨Z1128,Z2124,Z3325,Z1128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
