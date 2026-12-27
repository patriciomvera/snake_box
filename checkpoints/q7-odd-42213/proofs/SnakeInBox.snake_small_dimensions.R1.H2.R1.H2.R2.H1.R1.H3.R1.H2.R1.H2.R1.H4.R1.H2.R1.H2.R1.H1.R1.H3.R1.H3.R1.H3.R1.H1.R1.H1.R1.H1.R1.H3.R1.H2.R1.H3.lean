import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1882415 : Store4 := (node (node (node (node (node (lf 1122313) (lf 140754200363224) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 3539313) (lf 1499191) (lf 1499191)) (lf 6376005711) (lf 122609976598687)) (node (node (lf 100615985504407) (lf 137454927200446) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738221977629) (lf 1245208) (lf 35738221977629) (lf 35738221977629)) (lf 1744981) (lf 1892455)) (node (node (lf 8191210140627843104910) (lf 3473689) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 1753174) (lf 1581121) (lf 1581121)) (lf 119311441764505) (lf 16712016103)) (node (node (lf 1441928) (lf 3391829) (lf 1441928) (lf 1441928)) (node (lf 127008023060679) (lf 126458870415456) (lf 127008023060679) (lf 127008023060679)) (lf 68725987057741) (lf 13577312605488510992432))) (node (node (node (lf 13490135177) (lf 208915598770236) (lf 13490135177) (lf 13490135177)) (node (lf 12752183446) (lf 3473785) (lf 12752183446) (lf 12752183446)) (lf 16040730831) (lf 1585320401457348640)) (node (node (lf 100066162573463) (lf 17249018097) (lf 100066162573463) (lf 100066162573463)) (node (lf 106115557138589) (lf 131951596797976) (lf 106115557138589) (lf 106115557138589)) (lf 1531274456545656852) (lf 15973802182)) (node (node (lf 53330676293663) (lf 3522869) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238511067168) (lf 1966192) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 136903762043081) (lf 16712081641)) (node (node (lf 163831125229612) (lf 3318163) (lf 163831125229612) (lf 163831125229612)) (lf 1646665) (lf 123709890928845) (lf 2048210))) (node (node (node (lf 46731190542357) (lf 1153060609606910140) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 3391869) (lf 35737953558553) (lf 35737953558553)) (lf 16040714383) (lf 9445746397716005191840)) (node (node (lf 10330428900450345598984) (lf 141304224751841) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138551351550108) (lf 1294366) (lf 138551351550108) (lf 138551351550108)) (lf 119311441748167) (lf 62129454243913)) (node (node (lf 53330676293649) (lf 3522881) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (lf 136903762026697) (lf 13429788191944442740780)) (node (node (lf 62126769446957) (lf 3490145) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125705) (lf 53332690001951) (lf 843863))) (node (node (node (lf 117110136348821) (lf 140754267521246) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 3539325) (lf 1548349) (lf 1548349)) (lf 62128917192721) (lf 1603340847951945796)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 1490998) (lf 12953575607) (lf 12953575607)) (lf 972895731106496662) (lf 136904835916005)) (node (node (lf 123708011454623) (lf 3457353) (lf 123708011454623) (lf 123708011454623)) (node (lf 125358017413317) (lf 131953610063926) (lf 125358017413317) (lf 125358017413317)) (lf 1810525) (lf 16175194343)) (node (node (lf 1387141674337476628) (lf 3309933) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7315628109) (lf 15101321431) (lf 140754200363224)))) (node (node (node (node (lf 40133852274697) (lf 2072827) (lf 40133852274697) (lf 40133852274697)) (node (lf 1556663) (lf 3408249) (lf 1556663) (lf 1556663)) (lf 6375989319) (lf 14967038111)) (node (node (lf 118208171548823) (lf 17249050873) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723839311925) (lf 109961363914776) (lf 68723839311925) (lf 68723839311925)) (lf 186923151433796) (lf 131407277777095)) (node (node (lf 1318945) (lf 3522841) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779568176) (lf 1835104) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 123709622509769) (lf 15638257865)) (node (node (lf 1900720) (lf 3424597) (lf 1900720) (lf 1900720)) (node (lf 127008023109831) (lf 131956428636256) (lf 127008023109831) (lf 127008023109831)) (lf 68725987057693) (lf 13577312605488242360368))) (node (node (node (lf 7674566190327676371080) (lf 208915598639164) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558581) (lf 3506553) (lf 35737953558581) (lf 35737953558581)) (lf 16040714439) (lf 1585320401457250336)) (node (node (lf 117658348617879) (lf 17249018081) (lf 117658348617879) (lf 117658348617879)) (node (lf 139101174472885) (lf 138548666662936) (lf 139101174472885) (lf 139101174472885)) (lf 990910679573217428) (lf 1908841)) (node (node (lf 35736342732825) (lf 3408193) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208974138999439392) (lf 2031736) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 136903762043033) (lf 16712016073)) (node (node (lf 7315267629) (lf 3408225) (lf 7315267629) (lf 7315267629)) (lf 12101532530700077023300) (lf 123709890928797) (lf 991335))) (node (node (node (lf 46732801155093) (lf 1153060609606779068) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 3416479) (lf 35737953542169) (lf 35737953542169)) (lf 1712209) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 141304224751809) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (lf 122609976631447) (lf 66528037642341)) (node (node (lf 88521357631641) (lf 3547567) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042054213) (lf 109963377180726) (lf 55531042054213) (lf 55531042054213)) (lf 136904298930377) (lf 131957302001868)) (node (node (lf 62126769446929) (lf 3514795) (lf 62126769446929) (lf 62126769446929)) (lf 181425459019852) (lf 12913148743045081579550) (lf 843831))) (node (node (node (lf 116558702772373) (lf 140754267521214) (lf 116558702772373) (lf 116558702772373)) (node (lf 35738222026805) (lf 83572547584016) (lf 35738222026805) (lf 35738222026805)) (lf 123709085573321) (lf 15839592677)) (node (node (lf 86322065875085) (lf 3547567) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 1572928) (lf 12953575583) (lf 12953575583)) (lf 123709622509781) (lf 15638257893)) (node (node (lf 88521223381137) (lf 3490121) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630279) (lf 138550679928886) (lf 1630279) (lf 1630279)) (lf 53332555767885) (lf 131957436235982)) (node (node (lf 1540277) (lf 3408241) (lf 1540277) (lf 1540277)) (lf 15906480325) (lf 123710025162911) (lf 17181909224)))) (node (node (node (node (lf 10268844169) (lf 68726792364093) (lf 10268844169) (lf 10268844169)) (node (lf 1499286) (lf 3424633) (lf 1499286) (lf 1499286)) (lf 7449862223) (lf 1843297)) (node (node (lf 118209782161559) (lf 17249050849) (lf 118209782161559) (lf 118209782161559)) (node (lf 68723839311901) (lf 123155503644696) (lf 68723839311901) (lf 68723839311901)) (lf 186923151433748) (lf 15973810407)) (node (node (lf 18144022470681) (lf 3309867) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806208975238779568160) (lf 1867876) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 136904298930391) (lf 136904835899593)) (node (node (lf 15570698376) (lf 3490133) (lf 15570698376) (lf 15570698376)) (node (lf 117661570236615) (lf 138553498501216) (lf 117661570236615) (lf 117661570236615)) (lf 68725718556701) (lf 13577312604388730732592))) (node (node (node (lf 1220629) (lf 1711436585126035516) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 3539321) (lf 31339772813337) (lf 31339772813337)) (lf 13893165199) (lf 1585320401323032608)) (node (node (lf 1253401) (lf 17249018049) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 1277980) (lf 139101174472861) (lf 139101174472861)) (lf 972894631594852500) (lf 62129454243941)) (node (node (lf 53328528777241) (lf 3440961) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744829) (lf 2064508) (lf 141300197744829) (lf 141300197744829)) (lf 123709622493385) (lf 1941613)) (node (node (lf 1450033) (lf 3440993) (lf 1450033) (lf 1450033)) (lf 12101532530700077023240) (lf 139103322218653) (lf 991319))) (node (node (node (lf 46732801187861) (lf 17249034479) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 3441021) (lf 66524279119897) (lf 66524279119897)) (lf 62128917192777) (lf 9445746396616225063072)) (node (node (lf 972865490711134344) (lf 9482761497348356702400) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356244511) (lf 126454441230366) (lf 35738356244511) (lf 35738356244511)) (lf 999917878962176198) (lf 62129454227529)) (node (node (lf 88521357631633) (lf 3408201) (lf 88521357631633) (lf 88521357631633)) (node (lf 125908377215173) (lf 123157516910646) (lf 125908377215173) (lf 125908377215173)) (lf 136903761928345) (lf 138554573168844)) (node (node (lf 131954281685136) (lf 3539297) (lf 131954281685136) (lf 131954281685136)) (lf 1695949) (lf 15101321435) (lf 712759))) (node (node (node (lf 1237015) (lf 140754267390142) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 1179664) (lf 68723839311931) (lf 68723839311931)) (lf 123709085556937) (lf 15571132612)) (node (node (lf 103914386186389) (lf 3408153) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292319) (lf 1638472) (lf 12819292319) (lf 12819292319)) (lf 119311441764553) (lf 16175145191)) (node (node (lf 123708011454621) (lf 3195211) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 126457259802696) (lf 56630687899719) (lf 56630687899719)) (lf 68725987057749) (lf 1974385)) (node (node (lf 1482900) (lf 3457393) (lf 1482900) (lf 1482900)) (lf 15906611405) (lf 15101321423) (lf 17181909208)))) (node (node (node (node (lf 13490069641) (lf 208915598770268) (lf 13490069641) (lf 13490069641)) (node (lf 12752183446) (lf 3449251) (lf 12752183446) (lf 12752183446)) (lf 14027448519) (lf 1585320401457348688)) (node (node (lf 118209782210711) (lf 17249050817) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723570810909) (lf 125354526933016) (lf 68723570810909) (lf 68723570810909)) (lf 186922681532436) (lf 15571148998)) (node (node (lf 35736342749209) (lf 3424565) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238779502624) (lf 1884262) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 123709622509721) (lf 16712016101)) (node (node (lf 1900680) (lf 3211615) (lf 1900680) (lf 1900680)) (node (lf 126457663258823) (lf 138553901154406) (lf 126457663258823) (lf 126457663258823)) (lf 123709890978005) (lf 2056403))) (node (node (node (lf 29139004497941) (lf 1153060609606910172) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 3219847) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 9445746397716005191888)) (node (node (lf 10330428900450345598996) (lf 17248821441) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100905971869) (lf 100066027552796) (lf 139100905971869) (lf 139100905971869)) (lf 1761367) (lf 66528037642343)) (node (node (lf 53330676293657) (lf 3473729) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231151776) (lf 105565196386356) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 136904298930389) (lf 68727060930661)) (node (node (lf 62126769446959) (lf 3473761) (lf 62126769446959) (lf 62126769446959)) (lf 12101532530700077006856) (lf 1826911) (lf 991287))) (node (node (node (lf 99516339658901) (lf 17248936127) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023577) (lf 3506557) (lf 66524816023577) (lf 66524816023577)) (lf 62127843385361) (lf 1876069)) (node (node (lf 972865490711117960) (lf 3416479) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738356211743) (lf 1474612) (lf 35738356211743) (lf 35738356211743)) (lf 999917878962176150) (lf 66528037642313)) (node (node (lf 106113677910173) (lf 3424585) (lf 106113677910173) (lf 106113677910173)) (node (lf 116561924391109) (lf 125356540198966) (lf 116561924391109) (lf 116561924391109)) (lf 6376104027) (lf 1957999)) (node (node (lf 1482805) (lf 3391845) (lf 1482805) (lf 1482805)) (lf 14631420108) (lf 123710025162959) (lf 206716307046456))) (node (node (node (lf 30238650343447) (lf 140753462083774) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738221977645) (lf 100065222246416) (lf 35738221977645) (lf 35738221977645)) (lf 14430150867) (lf 15839568068)) (node (node (lf 103914654638229) (lf 3424537) (lf 103914654638229) (lf 103914654638229)) (node (lf 105565935550622) (lf 1736788) (lf 105565935550622) (lf 105565935550622)) (lf 136903762043093) (lf 136904835915977)) (node (node (lf 123708011454617) (lf 3293515) (lf 123708011454617) (lf 123708011454617)) (node (lf 118211393167559) (lf 125359358771296) (lf 118211393167559) (lf 118211393167559)) (lf 53332555767837) (lf 13577312605488510992464)) (node (node (lf 12617949332) (lf 3482023) (lf 12617949332) (lf 12617949332)) (lf 1695823) (lf 15101321375) (lf 16712007896)))))
set_option maxRecDepth 65536 in
private def p1882415 : Prog := (q (q (q (q (q (q (q (q (w 0x1e213bc29304ed 0xa4c14842e98026 0x4da176c26b05d7 0xbac13d42ef8046) (w 0x972178c1df040e 0x80c10942f3851e 0x5fc117819085eb 0x88c0fc417f80b2)) (q (w 0x91e143824685ef 0x7f2043c0bd010d 0x72c10042f98452 0xa4e149826085f7) (w 0x98411b826b0319 0xbfe07081a685fb 0x842138c27304e1 0x89417a42118406))) (q (q (w 0xbd60e581fe844b 0x3cc122826904bd 0x47c095430180d2 0xbbe0c182ee8607) (w 0x99217ec2fd0251 0x88c0fd426584e6 0x9341438284860b 0x1a61228068850b)) (q (w 0x8e16080230561 0xa52122c0850571 0x82c03c8247848e 0x29e0078163014e) (w 0x672123c2470415 0xa1c12b40d581aa 0x80c10c425784da 0x9b6176820a8433)))) (q (q (q (w 0xa4611b82910411 0x8de11b82610245 0x48a130c2ed0319 0x82c14a823904c6) (w 0xb5c0e782d88473 0xa5608a818c84c7 0x7e20c4c26d0311 0x9cc12d426d827e)) (q (w 0x90e11d824284b7 0x492091c0d30245 0x82c139c29704ca 0x4c0ae80a30417) (w 0x92611d824885db 0x9f2103c273040d 0x794137827384fe 0x95c075427d831a))) (q (q (w 0x45406981b5031a 0x34c0da80ea831b 0x79411d828084af 0x9fc12c423b84a2) (w 0x34409342418482 0x9fe149823c84b3 0x8fa16dc1f505b5 0x34017423f850e)) (q (w 0x80c10d4287803a 0xc2608f8136860f 0x7fa018c2410061 0x1240c4424182aa) (w 0x3cc17982668093 0x2401b418982e6 0x7d416a400982aa 0x67407d819a806f))))) (q (q (q (q (w 0x8260e7820881f7 0x82a029c0530011 0x594092420b82ca 0x53e0a781fc824b) (w 0x65216ac1c503fd 0x5ec0c9411d823a 0x96012824482f7 0x20a0cac1b903fd)) (q (w 0x4ec18441b98172 0xc2e006807e85e7 0x942186c179026d 0x204012425184a6) (w 0x5600a8124804b 0x3ca092c08d05d1 0x97c079425384ba 0x94e147825281e7))) (q (q (w 0x312079c26901e5 0x74c107425d850a 0x9a6175820884bf 0xa520ecc1d90349) (w 0x4417e4285809e 0x9fc094428f82be 0x9fe101821c8253 0x746079827903a1)) (q (w 0x89c0c180bb04fd 0x3f607e8212844f 0x9fa109c10503bd 0x38409a4279817a) (w 0xc3e121828c85d3 0x312188c0ab00f5 0xb32189c09d016a 0x2ec10f43158156)))) (q (q (q (w 0x4f408f82e8862f 0x5ce0ab8172827b 0xba608f813f0255 0x842043c027010d) (w 0x88c13f42118446 0x8de0ae82368633 0x1fa18dc0190559 0x2a403d431d8152)) (q (w 0x76c10c431f855a 0x3f607e82108643 0x762032c00100c9 0x42c07341bd837a) (w 0x52c0fe41a38346 0x9c6138828a83b3 0x7f2191c23103f9 0x34c11c43258456))) (q (q (w 0xc9e11681fc8473 0x62a194c22303f9 0x46413e432b84e2 0x984106411980e6) (w 0x9f611481fa84c3 0xc0a184c13f0611 0x4a401743038276 0x46008804d02be)) (q (w 0xbba094c00f005d 0x8020a0c11f0282 0x5240fc415f8456 0xbbe0aa82f48403) (w 0xbd605b80470189 0x45e039811703c5 0x4d20e4c1c904f9 0x55416a427d81ce)))))) (q (q (q (q (q (w 0x31605180c482ab 0x76a022c0450251 0x51419241118222 0x69408580e48253) (w 0x8b40fc40e5834e 0xc960db81f685ab 0x3f20dfc1bf0481 0x24417a40fd8406)) (q (w 0x136026828e8123 0x18a07ec22301f9 0x73c1304241838e 0x7c41734261822a) (w 0x85610a81e8851f 0x74210cc2230431 0x1ae0ef81e300d6 0x6920e8c1c703fd))) (q (q (w 0x1403041ff8376 0xbd60a2832285cf 0x9f20f1c11503c5 0x5140af427d823e) (w 0x1f400b80b082bf 0x74044432380f6 0x13c06440898166 0x61c11b826a865b)) (q (w 0x13c062432f81a6 0x40408180ea818b 0x40612e81f681d7 0xae212ec0b90575) (w 0x28c10643318372 0x26c04f80688667 0xa9400982d080d3 0x27604e81008137)))) (q (q (q (w 0x39204fc07d056d 0x7b416542d18382 0xcde00b809e866b 0x4bc01580bd0105) (w 0xca2015c337010a 0x1ec00d80b10066 0xcd40608121013e 0xaea015c0850056)) (q (w 0xac01c80bd863e 0x33401981fc8073 0x1f4041807b0036 0x21419a81210576) (w 0xae15b802b0072 0xae2019c1c103f5 0xae015803983ea 0x33607e81d30421))) (q (q (w 0xcca07ec1c703f5 0x540b28265052e 0x4861158334802b 0x5960e081cb05b9) (w 0x19a024c1710091 0xac20b2c23902ca 0x84161815d0092 0xaba0e9c02b0146)) (q (w 0x81c00682d300a6 0xacc1318239002a 0x57402481f505ae 0x48411481d3006e) (w 0x14e01580a3066a 0x2208cc0510231 0xabc006829f00b6 0x54103811905a6))))) (q (q (q (q (w 0xb5c16c82630472 0x21401b815d03ea 0xcd409080530452 0xb8a004c02b0146) (w 0x92411482990412 0xb7c152809300f2 0xcd409080770136 0x56004802b0146)) (q (w 0x73c00381190535 0xa8c11482a902ca 0xbb415381f10472 0x28c004801502ba) (w 0x2616683350056 0xb840ff82170105 0x56004812103e2 0xbbc01082d10569))) (q (q (w 0x4bc02481f10542 0x214176815d0146 0xe40158335002a 0x4bc168828e802b) (w 0xcd400a800902aa 0x49c068819c8043 0x74017823d0526 0x24c02780850026)) (q (w 0x71c01580210556 0x5417283350012 0x2600a82db0242 0x2419a822d0575) (w 0x7c401982c68013 0x2619a8009002b 0x792010c23b0185 0x144065402b84e6)))) (q (q (q (w 0x241118334806f 0x2400a83348013 0x86c087827e8013 0x23c03c40158406) (w 0x1460b682248093 0x5600a81db060d 0x312029c13f04f9 0x8c40a7405b8126)) (q (w 0xc140d5800880f3 0xc3c017408f866a 0xb240d982c48137 0xb2c1198032818b) (w 0x42608481a88067 0x43e19281150655 0x46619282710509 0xb3a018c03101d9))) (q (q (w 0xada090c095012e 0xb9c14e407b80f6 0x5560598082824f 0x8da0b2c3110575) (w 0x70c0d3416d81a6 0x4ec09a40e181c2 0x604073419d823e 0xb0209cc1370272)) (q (w 0x7b41604181811e 0x37e06f81348353 0x37a0ccc0d30331 0xafa06fc1770286) (w 0x39a0a1c2c1011e 0x7bc1654177820e 0x6e60dc82b90367 0xcca0e9c0190605))))))) (q (q (q (q (q (q (w 0x44c175818f02b2 0x44e06180210496 0x7e409a81cb0345 0x2cc10e821f03ce) (w 0x73c0bc822b0226 0xbfc1604113828a 0x1e417a8142828b 0x34009809e80f3)) (q (w 0x19c0028074813f 0x94401b414380c6 0x45c08982810586 0x6d4051808b00e6) (w 0x10c0118034806f 0x94406180cb016e 0x1403681e10502 0x73c01b829d024e))) (q (q (w 0x22c0a5812f036a 0x1605180250572 0x52c00281d10589 0x160a58329059a) (w 0x52c00282f90591 0x5040cc82be800b 0x2dc13d82b104ee 0xb0c08a802103ca)) (q (w 0x6c4051808b0226 0x1cc0934021839e 0x71c162402380da 0xb2401180210286) (w 0x9415c82cd05f2 0xaf41948323056e 0x8615d814b05de 0xb1c011c1c10349)))) (q (q (q (w 0xadc00281d70042 0x52c15d83290646 0xb02002c2ef057a 0x52010c00503e2) (w 0x8415040158446 0x6fc16840218596 0xb2c0028021058e 0x47c0f440058542)) (q (w 0xd60a381928043 0x19201bc1ef0571 0x4540f180ed00da 0xa24139828b04b6) (w 0x8610180208087 0xda032c1bb0589 0xa8400281a9004a 0x9613082c4800b))) (q (q (w 0x59c0b4811b01ed 0x47201bc1910326 0x5f40ba80f702d2 0xcc201bc22f006e) (w 0x1ea039c00503e6 0xd2045c2b70156 0x1ea01ac22f02f2 0x5ca055c0990146)) (q (w 0xc04133831303da 0x76c07f825300d6 0x1c403780f90376 0x94413981e303be) (w 0xc940ab828d0512 0x75c04b8119021e 0x1402781970356 0x1ae16481150182))))) (q (q (q (q (w 0x1ae03581c70595 0x30e0cd80fb03a9 0xaa065c1c70432 0x324162824f039e) (w 0x184033806d038e 0x91400e80310002 0x67a015c0c1000a 0x80c11040c9839a)) (q (w 0x5bc0eb821f046a 0x2d40c440ed8166 0x95c03240b58602 0x3fc08181db0086) (w 0x8411082bf016a 0x55c0b781dd0406 0xa2c12d804f021e 0x78c03780710166))) (q (q (w 0xa2413981df01f2 0x46408a81b703ee 0xb040608005012e 0x1ac0cd404383da) (w 0x8d40e7821f058a 0x77c0e68043059a 0x6140ee80b301da 0x13c087816f022a)) (q (w 0x25c0fb828904e6 0xb2c0db80c1000a 0x81410983008087 0x13c080809d02c2) (w 0x1c4144827302ae 0xa34128832d00de 0x304002809703ee 0x3cc034807a80cb)))) (q (q (q (w 0x95c15f40698132 0x3440648021058a 0x41408180eb03be 0x8415f4071822a) (w 0xb04038806902b6 0x1bc03282cd03da 0x94412d8273065a 0xa34145828902ae)) (q (w 0x4040fb810f0232 0x13c08a81b7012e 0xe2032c0c1000a 0x5c4158822304f2) (w 0x27c17e403982de 0xb1412f80d302b2 0xafc07a830500d6 0x88c10c80210642))) (q (q (w 0x13c08a81dd0406 0xb040b780c1000a 0x1a603282cb0072 0x80c17b813103d1) (w 0x1a40e0806b834e 0x19416580390582 0x70403580e48073 0x564091406981d2)) (q (w 0x35c0cf820f058a 0x76c0ef80f5039a 0x6c407481dd03ae 0x2fa035c2bf058e) (w 0x8640c18133010a 0x7c4160802100d6 0x80c111801503d2 0xa4c1398069058e)))))) (q (q (q (q (q (w 0xe40c5826b04de 0x14027811503ba 0xe603282cb0182 0xafc120816d0589) (w 0x31c058801900da 0xadc055807b00fa 0x9d4135825100b6 0xb2c0608005009e)) (q (w 0x1a601c82cd00ca 0xaa035c31b00f9 0x13c08a81f501ba 0x24c0d880650596) (w 0xe416680c1000a 0xc2414382e88057 0x93411f802b0582 0x194165809300b6))) (q (q (w 0x4540c5816f02b2 0x1a414a815d057e 0xb340608005009e 0x1ac15b402b8072) (w 0x57415f81630056 0x140278069052a 0xae01c82cd0182 0x394136811f0429)) (q (w 0xac16380230382 0x1a414a815d057e 0x1941658039059a 0x304002804f01d2) (w 0x69410a826c8047 0xae16381c1023e 0xb1201cc1550045 0x69c06d818d0186)))) (q (q (q (w 0xc6416681c102ba 0xae405b82b10306 0x77401582bf0072 0x2cc0608005009e) (w 0xb440118043058e 0x8c02180e9058e 0x4b201cc1f10057 0x36400580410076)) (q (w 0xc14e80cb00aa 0x42c08680310002 0x7407a80db02ee 0x4e41568053026a) (w 0x2dc15880a70306 0x4fc08f80830572 0x3a404982ed057e 0x304002804f022a))) (q (q (w 0xb0400a82cd0362 0x8c05980430072 0xe01581a103ba 0x4440ae80cb0049) (w 0xf400c8041057e 0x1ec03e80b1007e 0x304002804f0156 0x7740598015059a)) (q (w 0xc15b802b0342 0xb0401180430306 0x8c05b82b10072 0xc04182b88007) (w 0x20a001c0230166 0x2e00182b904ba 0xcba00cc1ed0065 0x7d4005402382ba))))) (q (q (q (q (w 0xae0f7800a804b 0xb14018c1c70185 0xbac10681cf0067 0x2640b1818704d6) (w 0x22c05e807b059a 0xaec08a81dd056e 0xe601582cb0006 0x3f2018c1dd0061)) (q (w 0xc15d80310466 0xb1a018c02b0596 0xa84039814b032a 0x4604680108077) (w 0x494166815d048d 0x8a01ec099015a 0x3341664023822a 0x134156803d0046))) (q (q (w 0x4540ee82bf01a6 0xb2c00580030576 0xe401882c50056 0x8c09f83268047) (w 0xac16580030576 0xc9a011c0250582 0xb2c01182a10296 0xaec01282c10056)) (q (w 0xc9c15d40238006 0x264067402b8006 0xbac156820900ae 0x77c178827b02c6) (w 0x8b405d821f03ae 0x4fc16081710562 0xc15d81150056 0x73c0da802302de)))) (q (q (q (w 0x2c0d982cd058a 0xa40d183168057 0xc2409f802d026a 0x6cc08f803b045a) (w 0xc15d80e90582 0x8c0b7800b0102 0x940ee802b0186 0xb2c05d8014804b)) (q (w 0x5c40f680190562 0x8c01280210582 0x560ee80030576 0x3bc036800100c1) (w 0x73c12a827b03ca 0x34c0da811502da 0x42000c015057e 0x76415882a1003e))) (q (q (w 0xab40c0822d044e 0x33418a80ad056e 0xaec0ee8001059a 0xb14069800b0006) (w 0x2c0d98015057e 0x70c0a240018062 0xaf40f681eb058e 0xa0a001c2cb0002)) (q (w 0x2e04b81f70522 0x7da008c1ef0661 0x71406140158136 0x18c00380748033) (w 0x7e0e5800780ce 0xafc04782010581 0xafa011c1c501aa 0x544004c2c10012)))))))) (q (q (q (q (q (w 0xaf400183270292 0xaf4001801f0002 0x1a00fc1dd0002 0xaf4060801f0356) (w 0x8a003c1dd0002 0xb5200cc0190466 0xb1c0d3806701e2 0xaec00c82c5035a)) (q (w 0xc00f81ab000e 0x60ee8001057a 0xa40bb805902f5 0xb0a001c137026a) (w 0xb0a003c00100f2 0x660e0800102be 0x7e000822b0585 0x7c00c82fb05a1))) (q (q (w 0x7c0a982d0803f 0x6600c80010586 0x8ac094814f0011 0xb0c00c82c7035a) (w 0x1c0ee80330002 0xb400d807c800f 0xb0401080c1000a 0x59400382cb03da)) (q (w 0x6ac06180c48013 0x2400880b08033 0xcd200dc0070596 0x1c0dc401f800e) (w 0x5400e830c8047 0x4161813b023e 0x12c00481dd0032 0xaec00382cb012e)))) (q (q (q (w 0x6c01180050616 0x66156801f0582 0xc2c00c820b057d 0x6c01182bb014a) (w 0x261568009059a 0x25c0fb82690505 0xae200cc0070596 0x24400a81010112)) (q (w 0x2c1654015808e 0x94400a400b800e 0x5604b81f7051a 0x7dc141829304b1) (w 0x67c00382cb012e 0x64162800b039a 0x3403e400b857e 0x2a403d400b8016))) (q (q (w 0x2403b800b0576 0x6600381b28017 0x9c01780470561 0x6415c8245003a) (w 0x26415d807f001a 0xb2c0fb828d0486 0xaea00cc023000e 0x2c00c80970022)) (q (w 0xb32005c0070596 0x2bc00082c300a2 0x2e004800b059a 0x6dc16380e10579) (w 0x4600382cb035e 0xa8400280170639 0x2c0b581d2802f 0x5c00082c30022))))) (q (q (q (q (w 0x1c16581a90012 0x2e0a680368013 0x5e0b4816701ed 0xac200cc1070211) (w 0x12400a82b9010e 0xb3402882ac802b 0x5404c80a30142 0x4c0fb828d0492)) (q (w 0x8c15d80050242 0xadc00382cb057e 0x7c16080110012 0x4aa009c0010586) (w 0x3400782ad02d6 0x7dc1468249002a 0x4161813b0022 0xb2c0028121023e))) (q (q (w 0xb3415d80a3000e 0x7c16080130042 0x87a002c009056e 0x76c014800d8172) (w 0x2c09e80df00b2 0x8bc0bc82f3023e 0xc085800c8017 0xe117817901ce)) (q (w 0xac402e80450559 0x38c00b817f0322 0xc9414682430006 0xb404a800b057a) (w 0x4ec00482b703ba 0xbcc00e819d023e 0x7c160801302f2 0x1411780070596)))) (q (q (w 0x5a001c0010586 0xd416381910032 0xc150807300be 0x4c09d8005045e) (w 0xb0400082c302f2 0xe1648001803e 0x416481bd058d 0x724001400183d6)) (w 0x10596 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1882415 : (runProg 5 (evenMask 217) (s1882415,get4 s1882415 0) p1882415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h81 h92 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1882415 := ⟨⟨⟨⟨⟨Z141,(R (R Z3103 u92 92) u123 123),Z141,Z141⟩,⟨Z1341,Z3832,Z1341,Z1341⟩,(R u37 Z1960 37),Z2426⟩,⟨⟨Z544,(R u127 (R Z3263 u123 123) 127),Z544,Z544⟩,⟨Z1512,(R u81 Z3921 81),Z1512,Z1512⟩,Z2117,Z2594⟩,⟨⟨Z774,Z3436,Z774,Z774⟩,⟨Z1606,(R u81 Z3998 81),Z1606,Z1606⟩,Z2253,(R u84 Z2682 84)⟩,⟨⟨(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),Z3708,(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92)⟩,⟨Z1799,Z4134,Z1799,Z1799⟩,Z2343,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),Z3862,(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,(R u101 Z1987 101),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u127 Z3295 127),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1538,Z3936,Z1538,Z1538⟩,(R (R Z2143 u44 44) u58 58),(R (R (R Z2646 u83 83) u113 113) u123 123)⟩,⟨⟨Z787,Z3570,Z787,Z787⟩,⟨(R Z1631 u64 64),(R u81 Z4010 81),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2257,(R u84 Z2691 84)⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3756,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,Z1818,Z2366,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨⟨Z472,(R Z3206 u122 122),Z472,Z472⟩,⟨Z1400,Z3874,Z1400,Z1400⟩,(R u101 Z2000 101),Z2484⟩,⟨⟨(R Z590 u44 44),Z3302,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1550 u86 86) u93 93),(R u81 Z3962 81),(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,Z2198,Z2653⟩,⟨⟨Z797,Z3619,Z797,Z797⟩,⟨Z1712,Z4041,Z1712,Z1712⟩,Z2263,(R Z2778 u53 53)⟩,⟨⟨Z1197,Z3762,Z1197,Z1197⟩,Z1853,Z2389,(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨Z504,(R u127 (R Z3258 u123 123) 127),Z504,Z504⟩,⟨Z1500,Z3879,Z1500,Z1500⟩,Z2031,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z671,Z3333,Z671,Z671⟩,⟨(R u127 Z1586 127),(R u81 Z3986 81),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2220 u123 123),Z2675⟩,⟨⟨Z813,Z3656,Z813,Z813⟩,⟨(R (R Z1761 u66 66) u97 97),Z4061,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2329,(R u127 Z2837 127)⟩,⟨⟨(R (R Z1311 u25 25) u58 58),Z3816,(R (R Z1311 u25 25) u58 58),(R (R Z1311 u25 25) u58 58)⟩,(R u37 Z1913 37),(R u127 Z2414 127),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z159,(R u127 (R u121 Z3132 121) 127),Z159,Z159⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),Z3859,(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123)⟩,(R u37 Z1969 37),(R u127 Z2427 127)⟩,⟨⟨Z545,(R u127 Z3291 127),Z545,Z545⟩,⟨Z1513,Z3928,Z1513,Z1513⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2626⟩,⟨⟨Z777,Z3439,Z777,Z777⟩,⟨(R Z1628 u64 64),(R u81 Z4000 81),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2254,(R u84 Z2683 84)⟩,⟨⟨(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),Z3710,(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92)⟩,⟨Z1808,Z4137,Z1808,Z1808⟩,Z2345,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z401,(R (R (R Z3181 u58 58) u61 61) u64 64),Z401,Z401⟩,⟨Z1395,Z3863,Z1395,Z1395⟩,(R u101 Z1996 101),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u127 Z3296 127),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1539,Z3938,Z1539,Z1539⟩,(R Z2166 u122 122),Z2647⟩,⟨⟨Z789,Z3615,Z789,Z789⟩,⟨(R Z1632 u64 64),(R u81 Z4012 81),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2259,(R u84 Z2693 84)⟩,⟨⟨(R u21 Z1080 21),Z3759,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R Z1839 u44 44),Z2368,(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨⟨Z475,(R Z3207 u122 122),Z475,Z475⟩,⟨Z1406,Z3875,Z1406,Z1406⟩,Z2011,Z2486⟩,⟨⟨Z595,Z3303,Z595,Z595⟩,⟨Z1553,Z3965,Z1553,Z1553⟩,Z2209,Z2658⟩,⟨⟨Z804,Z3620,Z804,Z804⟩,⟨Z1726,Z4053,Z1726,Z1726⟩,Z2266,(R (R Z2802 u86 86) u117 117)⟩,⟨⟨Z1202,Z3763,Z1202,Z1202⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2408 u63 63),(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R u127 (R Z3259 u123 123) 127),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1501,Z3895,Z1501,Z1501⟩,Z2042,(R (R (R Z2589 u82 82) u113 113) u122 122)⟩,⟨⟨Z702,Z3339,Z702,Z702⟩,⟨(R u127 Z1589 127),(R u81 Z3988 81),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2250,(R u84 Z2677 84)⟩,⟨⟨Z814,Z3658,Z814,Z814⟩,⟨Z1765,Z4063,Z1765,Z1765⟩,Z2340,(R (R Z2855 u87 87) u117 117)⟩,⟨⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z3827,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,(R u101 Z1937 101),Z2415,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u84 Z184 84),Z3178,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),Z3860,(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123)⟩,(R u37 Z1972 37),Z2435⟩,⟨⟨Z548,(R u127 Z3293 127),Z548,Z548⟩,⟨Z1516,Z3931,Z1516,Z1516⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2642 u83 83) u113 113) u123 123)⟩,⟨⟨Z778,Z3524,Z778,Z778⟩,⟨(R Z1629 u64 64),(R u81 Z4002 81),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2255,Z2687⟩,⟨⟨(R u84 (R (R Z1038 u82 82) u83 83) 84),Z3713,(R u84 (R (R Z1038 u82 82) u83 83) 84),(R u84 (R (R Z1038 u82 82) u83 83) 84)⟩,⟨(R (R Z1813 u67 67) u97 97),Z4139,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2348,(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z459,(R (R Z3184 u58 58) u64 64),Z459,Z459⟩,⟨Z1397,Z3864,Z1397,Z1397⟩,(R u101 Z1997 101),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z565,(R u127 Z3297 127),Z565,Z565⟩,⟨Z1542,(R u81 Z3942 81),Z1542,Z1542⟩,(R Z2167 u122 122),Z2648⟩,⟨⟨Z790,Z3616,Z790,Z790⟩,⟨Z1636,(R u81 Z4014 81),Z1636,Z1636⟩,Z2260,Z2753⟩,⟨⟨Z1182,Z3760,Z1182,Z1182⟩,(R Z1843 u44 44),Z2371,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨Z478,(R u127 Z3239 127),Z478,Z478⟩,⟨Z1410,Z3876,Z1410,Z1410⟩,Z2028,Z2487⟩,⟨⟨(R Z616 u92 92),Z3316,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1556,Z3974,Z1556,Z1556⟩,(R Z2217 u123 123),Z2659⟩,⟨⟨Z805,Z3653,Z805,Z805⟩,⟨Z1752,Z4056,Z1752,Z1752⟩,Z2269,(R (R Z2803 u86 86) u117 117)⟩,⟨⟨(R (R Z1232 u86 86) u87 87),Z3764,(R (R Z1232 u86 86) u87 87),(R (R Z1232 u86 86) u87 87)⟩,(R u101 Z1889 101),(R u127 Z2411 127),(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨Z512,(R u127 (R Z3260 u123 123) 127),Z512,Z512⟩,⟨Z1504,(R u81 Z3899 81),Z1504,Z1504⟩,Z2048,(R (R (R Z2591 u82 82) u113 113) u122 122)⟩,⟨⟨Z703,Z3433,Z703,Z703⟩,⟨(R u127 Z1598 127),(R u81 Z3994 81),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2251,(R u84 Z2680 84)⟩,⟨⟨Z819,Z3663,Z819,Z819⟩,⟨Z1773,Z4107,Z1773,Z1773⟩,Z2341,Z2859⟩,⟨⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z3829,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,(R u101 Z1939 101),(R u127 Z2416 127),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u84 Z186 84),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1392 u83 83) u92 92) u123 123),Z3861,(R (R (R Z1392 u83 83) u92 92) u123 123),(R (R (R Z1392 u83 83) u92 92) u123 123)⟩,(R u101 Z1985 101),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z557,(R u127 Z3294 127),Z557,Z557⟩,⟨Z1519,Z3932,Z1519,Z1519⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2644 u83 83) u113 113) u123 123)⟩,⟨⟨Z783,Z3566,Z783,Z783⟩,⟨(R Z1630 u64 64),(R u81 Z4004 81),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2256,(R u84 Z2688 84)⟩,⟨⟨(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),Z3752,(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92)⟩,⟨(R (R Z1814 u67 67) u97 97),Z4152,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2356,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z471,(R Z3205 u122 122),Z471,Z471⟩,⟨Z1398,Z3868,Z1398,Z1398⟩,(R u101 Z1998 101),Z2482⟩,⟨⟨(R Z588 u44 44),(R u127 Z3300 127),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1545,Z3945,Z1545,Z1545⟩,Z2170,Z2652⟩,⟨⟨Z796,Z3617,Z796,Z796⟩,⟨(R Z1655 u92 92),Z4035,(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2261,Z2764⟩,⟨⟨Z1191,Z3761,Z1191,Z1191⟩,(R Z1844 u44 44),Z2382,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨Z497,(R u127 Z3246 127),Z497,Z497⟩,⟨Z1413,Z3878,Z1413,Z1413⟩,Z2030,Z2541⟩,⟨⟨(R Z617 u92 92),Z3331,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1559,(R u81 Z3984 81),Z1559,Z1559⟩,(R Z2219 u123 123),Z2664⟩,⟨⟨Z806,Z3654,Z806,Z806⟩,⟨(R (R Z1760 u66 66) u97 97),Z4057,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u37 Z2278 37),Z2806⟩,⟨⟨Z1288,Z3776,Z1288,Z1288⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2413,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z518,(R u127 (R Z3262 u123 123) 127),Z518,Z518⟩,⟨Z1511,Z3902,Z1511,Z1511⟩,(R u121 Z2093 121),(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨Z709,Z3434,Z709,Z709⟩,⟨(R (R Z1600 u87 87) u93 93),(R u81 Z3996 81),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,Z2252,Z2681⟩,⟨⟨Z822,Z3668,Z822,Z822⟩,⟨Z1796,Z4133,Z1796,Z1796⟩,Z2342,(R Z2880 u64 64)⟩,⟨⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z3830,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,Z1958,(R u127 Z2418 127),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1882415 ok1882415)
