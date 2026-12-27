import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2721343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1729451534465302592) (lf 57349) (lf 57349)) (node (lf 52231030431759) (lf 14228455508) (lf 52231030431759) (lf 52231030431759)) (lf 35738356260897) (lf 16846135515)) (node (node (lf 110511187370117) (lf 3391797) (lf 110511187370117) (lf 110511187370117)) (node (lf 56628540137479) (lf 116561655005256) (lf 56628540137479) (lf 56628540137479)) (lf 8486466157489704943750) (lf 1859683)) (node (node (lf 15944596496389) (lf 3457381) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 6376005711) (lf 16040911023)) (node (node (lf 6715326495144419672198) (lf 105563317338136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107989974220161174) (lf 103366625961301253300994070) (lf 17114800375))) (node (node (node (lf 4630814725) (lf 3178761) (lf 4630814725) (lf 4630814725)) (node (lf 2214846493) (lf 125356405981236) (lf 2214846493) (lf 2214846493)) (lf 1728707) (lf 8389369933)) (node (node (lf 918820095555379332) (lf 3375425) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824393) (lf 125358687682646) (lf 97318121824393) (lf 97318121824393)) (lf 99135754527527676485877768) (lf 1062975421309026468)) (node (node (lf 117110136283283) (lf 3359091) (lf 117110136283283) (lf 117110136283283)) (lf 12953460905) (lf 8781650092566125265038) (lf 15973613744)) (node (node (lf 119307280507029) (lf 98966515908636) (lf 119307280507029) (lf 119307280507029)) (lf 8254890043) (lf 9076798002144061472918) (lf 16712122584))) (node (node (node (lf 4764852231) (lf 3490073) (lf 4764852231) (lf 4764852231)) (node (lf 88521357598865) (lf 138550679928886) (lf 88521357598865) (lf 88521357598865)) (lf 125908377215173) (lf 1135028616763637916)) (node (node (lf 927837191354310790) (lf 3244363) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288703013) (lf 16643981419) (lf 3288703013) (lf 3288703013)) (lf 745549) (lf 9076870067985174806694)) (node (node (lf 30238247673875) (lf 3342715) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 5839167571) (lf 2056439)) (node (node (lf 10404369013426501156891) (lf 100066161770526) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 95509714830349899919622172) (lf 66526426865737) (lf 114852565098911132447113276))) (node (node (node (lf 40133315338247) (lf 3227943) (lf 40133315338247) (lf 40133315338247)) (node (lf 55528894275589) (lf 14227767363) (lf 55528894275589) (lf 55528894275589)) (lf 56630687883271) (lf 122609976598687)) (node (node (lf 5570256915) (lf 3424599) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 5167947789) (lf 13429788191944845393964)) (node (node (lf 87421443301523) (lf 11275468816) (lf 87421443301523) (lf 87421443301523)) (lf 12148048020) (lf 102762974708232082422267924) (lf 8389566549)) (node (node (lf 85837127663781805736280084) (lf 1597475) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691372703) (lf 136903761928345) (lf 1148555360443678942)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 88521357615255) (lf 1376363) (lf 88521357615255) (lf 88521357615255)) (lf 106115624206496) (lf 16846119067)) (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196615) (lf 13422649416) (lf 96218610196615) (lf 96218610196615)) (lf 57729259987013) (lf 1053968771944571074)) (node (node (lf 46730922074117) (lf 3408231) (lf 46730922074117) (lf 46730922074117)) (lf 1369121227842879504) (lf 7449731143) (lf 140203773452495)) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813337) (lf 103367511432038389123694614) (lf 17114783975))) (node (node (node (lf 13221568645) (lf 3326221) (lf 13221568645) (lf 13221568645)) (node (lf 2214846481) (lf 138550545711156) (lf 2214846481) (lf 2214846481)) (lf 55530505183301) (lf 51132995575837)) (node (node (lf 25840603766799) (lf 3227973) (lf 25840603766799) (lf 25840603766799)) (node (lf 92919873962120) (lf 138552827412566) (lf 92919873962120) (lf 92919873962120)) (lf 119311039013063) (lf 61029942616103)) (node (node (lf 99516071190661) (lf 3252619) (lf 99516071190661) (lf 99516071190661)) (lf 3691421747) (lf 5436448841) (lf 958547)) (node (node (lf 119307817394325) (lf 109961632350236) (lf 119307817394325) (lf 119307817394325)) (lf 16845889723) (lf 48934106603593) (lf 8523849851))) (node (node (node (lf 79187223900077411688054791) (lf 3326235) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 106113677893785) (lf 109964048269376) (lf 106113677893785) (lf 106113677893785)) (lf 117111747289221) (lf 8523604059)) (node (node (lf 82209907429036952849055752) (lf 3391821) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7315365933) (lf 17046683755) (lf 7315365933) (lf 7315365933)) (lf 1679555) (lf 66527500738633)) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 5839151123) (lf 2056419)) (node (node (lf 120407194837147) (lf 116558836432926) (lf 120407194837147) (lf 120407194837147)) (lf 35738356211743) (lf 5973286937) (lf 16980590812))) (node (node (node (lf 40133852209157) (lf 3195179) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692598437) (lf 15301640259) (lf 125905692598437) (lf 125905692598437)) (lf 118211393167559) (lf 1144036915530088606)) (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (lf 4228243471) (lf 14027432133) (lf 16980484301)) (node (node (lf 100615985504407) (lf 9664225296) (lf 100615985504407) (lf 100615985504407)) (lf 34638307680295) (lf 121510599237781) (lf 7852433461)) (node (node (lf 121506840682645) (lf 15301640227) (lf 121506840682645) (lf 121506840682645)) (lf 140200686117023) (lf 1117012018962432152) (lf 1148553160883421374)))) (node (node (node (node (lf 106662426886276) (lf 3326211) (lf 106662426886276) (lf 106662426886276)) (node (lf 7010483411371519295630) (lf 17047027838) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115624206496) (lf 8389369947)) (node (node (lf 42333143965709) (lf 3506487) (lf 42333143965709) (lf 42333143965709)) (node (lf 127004935774343) (lf 117661971955796) (lf 127004935774343) (lf 127004935774343)) (lf 48933166964745) (lf 107598678076773038304280644)) (node (node (lf 46732801187861) (lf 3539303) (lf 46732801187861) (lf 46732801187861)) (lf 12953460911) (lf 14966989007) (lf 16040960209)) (node (node (lf 31337759285257) (lf 10201423896) (lf 31337759285257) (lf 31337759285257)) (lf 35737953542169) (lf 119311441649815) (lf 16577781943))) (node (node (node (lf 13221666949) (lf 3522833) (lf 13221666949) (lf 13221666949)) (node (lf 2214830105) (lf 13087719478) (lf 2214830105) (lf 2214830105)) (lf 55531042086981) (lf 121510733455517)) (node (node (lf 87420906365063) (lf 3342663) (lf 87420906365063) (lf 87420906365063)) (node (lf 876603) (lf 15772450916) (lf 876603) (lf 876603)) (lf 119310502109321) (lf 108203214782563847118798886)) (node (node (lf 117108525670533) (lf 3473785) (lf 117108525670533) (lf 117108525670533)) (lf 3691405331) (lf 12396576851988690042896) (lf 974899)) (node (node (lf 972865490711134356) (lf 126454307012636) (lf 972865490711134356) (lf 972865490711134356)) (lf 33539064504349) (lf 8120901719) (lf 17114833147))) (node (node (node (lf 10134610055) (lf 3490077) (lf 10134610055) (lf 10134610055)) (node (lf 864779649745649816) (lf 126456722931776) (lf 864779649745649816) (lf 864779649745649816)) (lf 8412670172895966150788) (lf 8523604047)) (node (node (lf 7674638256168252850316) (lf 3375445) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11611185293) (lf 139654889193596) (lf 11611185293) (lf 11611185293)) (lf 1794255) (lf 1007723)) (node (node (lf 30238650327059) (lf 3441023) (lf 30238650327059) (lf 30238650327059)) (lf 93091568007182266614972436) (lf 14295916691) (lf 1859763)) (node (node (lf 981886983952629915) (lf 136350046027806) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307647519) (lf 136903762043093) (lf 8523833455))) (node (node (node (lf 92918464454791) (lf 3326251) (lf 92918464454791) (lf 92918464454791)) (node (lf 125906229502117) (lf 876611) (lf 125906229502117) (lf 125906229502117)) (lf 118210990497927) (lf 6376103969)) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 118209782161559) (lf 138548129792016) (lf 118209782161559) (lf 118209782161559)) (lf 93696104730989123407855638) (lf 990910679573217428) (lf 8121147479)) (node (node (lf 990879889489084564) (lf 16912449571) (lf 990879889489084564) (lf 990879889489084564)) (lf 105015642808479) (lf 8255152219) (lf 8523849793)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 13087703092) (lf 1318945) (lf 1318945)) (lf 680003) (lf 68725718605853)) (node (node (lf 95118293082253) (lf 3162431) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035923583082487942) (lf 15772319828) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 57729259970569) (lf 130307497435301)) (node (node (lf 99516071190675) (lf 3244399) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 13893165199) (lf 15973843152)) (node (node (lf 84628054252196339615170568) (lf 139648178307096) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11511056563710617616408) (lf 9076798002144061571270) (lf 8121032793))) (node (node (node (lf 1543577607) (lf 3277079) (lf 1543577607) (lf 1543577607)) (node (lf 4362346521) (lf 125356540198966) (lf 4362346521) (lf 4362346521)) (lf 97926681079912863791333380) (lf 139103053717661)) (node (node (lf 96217938911367) (lf 3457353) (lf 96217938911367) (lf 96217938911367)) (node (lf 1925293) (lf 15435915366) (lf 1925293) (lf 1925293)) (lf 936859236700815496) (lf 1108016365720846502)) (node (node (lf 7822122132367603810436) (lf 3195259) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 14027432081) (lf 811091)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 66526426882073) (lf 17114816699))) (node (node (node (lf 13355901063) (lf 3522847) (lf 13355901063) (lf 13355901063)) (node (lf 417827) (lf 138551351017536) (lf 417827) (lf 417827)) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3490133) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 5436448837) (lf 2056427)) (node (node (lf 47830836371463) (lf 3211649) (lf 47830836371463) (lf 47830836371463)) (lf 12148162724) (lf 1744981) (lf 8121131109)) (node (node (lf 51131384569883) (lf 12080021539) (lf 51131384569883) (lf 51131384569883)) (lf 106115691405495) (lf 136903762043033) (lf 69826438225983))) (node (node (node (lf 110512261111943) (lf 3211569) (lf 110512261111943) (lf 110512261111943)) (node (lf 1026915284316102788) (lf 16912449603) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 127008023044231) (lf 761945)) (node (node (lf 46730922074131) (lf 3309923) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 14832738445) (lf 69826438094895)) (node (node (lf 100615985488007) (lf 10200834072) (lf 100615985488007) (lf 100615985488007)) (lf 100617327796375) (lf 1761367) (lf 8523800631)) (node (node (lf 52231030448159) (lf 12886278208) (lf 52231030448159) (lf 52231030448159)) (lf 7084410014100092207262) (lf 6107586587) (lf 1024121))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 86441664369572614550798358) (lf 14362673238) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592317) (lf 14832853147)) (node (node (lf 110512261111941) (lf 3424565) (lf 110512261111941) (lf 110512261111941)) (node (lf 10846928735012479320070) (lf 117661166649416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1646665) (lf 6913040483)) (node (node (lf 29139004497941) (lf 3506533) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 7449747535) (lf 17114718415)) (node (node (lf 7895918115861830975622) (lf 10201096216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107986125593821334) (lf 103367511432038939215151126) (lf 16712130791))) (node (node (node (lf 78582687194285503361908741) (lf 3326217) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 18144022437905) (lf 126455917625396) (lf 18144022437905) (lf 18144022437905)) (lf 1859779) (lf 6241755165)) (node (node (lf 918828891648401540) (lf 3408193) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792726454291169416) (lf 126458199326806) (lf 792726454291169416) (lf 792726454291169416)) (lf 99135754527527676485861384) (lf 129757741613220)) (node (node (lf 86321931657349) (lf 3391859) (lf 86321931657349) (lf 86321931657349)) (lf 11879653521) (lf 1712209) (lf 15839396016)) (node (node (lf 88520954929289) (lf 100066027552796) (lf 88520954929289) (lf 88520954929289)) (lf 4228341787) (lf 9076798001593970114710) (lf 16712122584))) (node (node (node (lf 2617434119) (lf 3522841) (lf 2617434119) (lf 2617434119)) (node (lf 106113677910169) (lf 139650191573046) (lf 106113677910169) (lf 106113677910169)) (lf 117111478853765) (lf 1135028616360984732)) (node (node (lf 44531361882121) (lf 3260747) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288702989) (lf 16644923512) (lf 3288702989) (lf 3288702989)) (lf 745551) (lf 66527500755045)) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 6107603027) (lf 2023651)) (node (node (lf 10404369013426501148690) (lf 105563719991326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 48933972287513) (lf 139105067180253))) (node (node (node (lf 40133852209159) (lf 3309863) (lf 40133852209159) (lf 40133852209159)) (node (lf 10773348923200854310916) (lf 14228676692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 82814444134824463330082835) (lf 3473751) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 7315628109) (lf 16980484325)) (node (node (lf 100615582834835) (lf 98965710602256) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 102762974726246480931749908) (lf 8389566517)) (node (node (lf 85837127663781805736230924) (lf 13422362659) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200686117047) (lf 1117012018962530504) (lf 1148555360443678910)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 122606352326799) (lf 1925288) (lf 122606352326799) (lf 122606352326799)) (lf 12953567408) (lf 9224371956933029675162)) (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 136352864600136) (lf 127005338443943) (lf 127005338443943)) (lf 40136939708425) (lf 1876069)) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 7449862223) (lf 140203773452463)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 122610110882003) (lf 17114783959))) (node (node (node (lf 11074117765) (lf 3293455) (lf 11074117765) (lf 11074117765)) (node (lf 4362346527) (lf 139650057355316) (lf 4362346527) (lf 4362346527)) (lf 55531042054213) (lf 68725718556701)) (node (node (lf 43432789811215) (lf 3342661) (lf 43432789811215) (lf 43432789811215)) (node (lf 96768366002312) (lf 139652339056726) (lf 96768366002312) (lf 96768366002312)) (lf 114912455614601) (lf 57731273252903)) (node (node (lf 117108257235077) (lf 3375481) (lf 117108257235077) (lf 117108257235077)) (lf 3959857203) (lf 44535388905489) (lf 958515)) (node (node (lf 119307817394313) (lf 116558702215196) (lf 119307817394313) (lf 119307817394313)) (lf 16845856923) (lf 66526426882133) (lf 8389615707))) (node (node (node (lf 10134560903) (lf 3375389) (lf 10134560903) (lf 10134560903)) (node (lf 106113677893777) (lf 116561118134336) (lf 106113677893777) (lf 106113677893777)) (lf 125908377182341) (lf 6376054863)) (node (node (lf 114909770817673) (lf 3178833) (lf 114909770817673) (lf 114909770817673)) (node (lf 7315234829) (lf 17047576702) (lf 7315234829) (lf 7315234829)) (lf 1794253) (lf 893035)) (node (node (lf 30238247673863) (lf 3359103) (lf 30238247673863) (lf 30238247673863)) (lf 93089501971846011145191444) (lf 102157552558725185994768402) (lf 2056403)) (node (node (lf 120407060603027) (lf 117658348077086) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956087) (lf 8120901657) (lf 139105000063196))) (node (node (node (lf 40133852274697) (lf 3244331) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063557) (lf 15302418532) (lf 99517145063557) (lf 99517145063557)) (lf 127007486189767) (lf 1144036915530023070)) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 14832771277) (lf 16980484269)) (node (node (lf 118208171548823) (lf 117657408552976) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 119311307415701) (lf 2023543)) (node (node (lf 121506840682637) (lf 15435874339) (lf 121506840682637) (lf 121506840682637)) (lf 105015911309471) (lf 1117012018828214424) (lf 9408965512754617893054)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 8191075032088930599054) (lf 100067638165556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953452704) (lf 6241869853)) (node (node (lf 24740957888517) (lf 3522871) (lf 24740957888517) (lf 24740957888517)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (lf 57729259986953) (lf 107598678076773038304280612)) (node (node (lf 46732801122309) (lf 3178861) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 16040730831) (lf 16040960177)) (node (node (lf 84626873552489231146975240) (lf 15771828248) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023605) (lf 135804250415255) (lf 16577650871))) (node (node (node (lf 13221798021) (lf 3490067) (lf 13221798021) (lf 13221798021)) (node (lf 2214830097) (lf 109963377180726) (lf 2214830097) (lf 2214830097)) (lf 46734412128261) (lf 139103053766813)) (node (node (lf 113809185431687) (lf 3375433) (lf 113809185431687) (lf 113809185431687)) (node (lf 10994736881380318609442) (lf 136354743648356) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 119311039013001) (lf 108203214755541699262988326)) (node (node (lf 117110136348821) (lf 3506553) (lf 117110136348821) (lf 117110136348821)) (lf 92484965266054652776169490) (lf 14027448521) (lf 1007715)) (node (node (lf 972861642219094152) (lf 10469859356) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570860085) (lf 5973401625) (lf 16980599003))) (node (node (node (lf 11208351879) (lf 3522845) (lf 11208351879) (lf 11208351879)) (node (lf 864779649745649808) (lf 12885778496) (lf 864779649745649808) (lf 864779649745649808)) (lf 1630279) (lf 8523603999)) (node (node (lf 7674638256168252850312) (lf 3391829) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 1794243) (lf 1941739)) (node (node (lf 47830836371475) (lf 3506559) (lf 47830836371475) (lf 47830836371475)) (lf 93091568025196665124454420) (lf 14698602707) (lf 1728691)) (node (node (lf 981886983952621714) (lf 138549069316126) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216672815) (lf 119311441764505) (lf 8523833439))) (node (node (node (lf 110510650499207) (lf 3440943) (lf 110510650499207) (lf 110510650499207)) (node (lf 125905692565637) (lf 1925187) (lf 125905692565637) (lf 125905692565637)) (lf 127007083520135) (lf 778329)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 15906480325) (lf 1957999)) (node (node (lf 100615985488019) (lf 139647641436176) (lf 100615985488019) (lf 100615985488019)) (lf 93696104703966975552176150) (lf 972894631594852500) (lf 8121147447)) (node (node (lf 990878240020267148) (lf 17046683683) (lf 990878240020267148) (lf 990878240020267148)) (lf 140200551833775) (lf 6241869851) (lf 1040505)))) (node (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 18144022470681) (lf 109963242962996) (lf 18144022470681) (lf 18144022470681)) (lf 811075) (lf 6241820749)) (node (node (lf 112710479126669) (lf 3211583) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981531652230) (lf 136353669906516) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 99135754527527676485877828) (lf 129757741859012)) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (lf 12953460909) (lf 16040845519) (lf 15973843120)) (node (node (lf 84628054252200188107210760) (lf 86871887822876) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1531963) (lf 8191327264458147414166) (lf 113643491687329514818043960))) (node (node (node (lf 2617319431) (lf 3375385) (lf 2617319431) (lf 2617319431)) (node (lf 88521357631641) (lf 126456051843126) (lf 88521357631641) (lf 88521357631641)) (lf 117111747322053) (lf 139103053652125)) (node (node (lf 113811198697607) (lf 3490121) (lf 113811198697607) (lf 113811198697607)) (node (lf 1532079) (lf 136354877866086) (lf 1532079) (lf 1532079)) (lf 972888033719779464) (lf 1071983720075411622)) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550856883) (lf 14027399313) (lf 811059)) (node (node (lf 17044376608787) (lf 10603487262) (lf 17044376608787) (lf 17044376608787)) (lf 33538661785629) (lf 5973385289) (lf 16846119099))) (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 811043) (lf 139650862661696) (lf 811043) (lf 811043)) (lf 47833655336967) (lf 122610245099679)) (node (node (lf 1812111379) (lf 3539285) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 5436448781) (lf 1941613)) (node (node (lf 47832447049751) (lf 3342721) (lf 47832447049751) (lf 47832447049751)) (lf 12148162708) (lf 102762974726248130400632900) (lf 8121131093)) (node (node (lf 51131384602653) (lf 12214255651) (lf 51131384602653) (lf 51131384602653)) (lf 106115691405471) (lf 136903762026697) (lf 115457101795695841518534718))) (node (node (node (lf 92918464454789) (lf 3244337) (lf 92918464454789) (lf 92918464454789)) (node (lf 1026919682631049348) (lf 16913031292) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 7896134315035445444742) (lf 761889)) (node (node (lf 29139004465171) (lf 3375461) (lf 29139004465171) (lf 29139004465171)) (lf 12819226767) (lf 15906480269) (lf 13503584176538449985582)) (node (node (lf 118208171532423) (lf 11275534360) (lf 118208171532423) (lf 118208171532423)) (lf 105015642742935) (lf 52232641470487) (lf 7986798679)) (node (node (lf 34636696870935) (lf 1376323) (lf 34636696870935) (lf 34636696870935)) (lf 9371810785588751483038) (lf 8255135771) (lf 8389599297))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 86441664369572614550798350) (lf 15302197348) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 96716463925156082222497824) (lf 16846151899)) (node (node (lf 92919001391241) (lf 3506485) (lf 92919001391241) (lf 92919001391241)) (node (lf 10847144907794593103878) (lf 125357748158536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535120453701) (lf 106993846205060452603936802)) (node (node (lf 46731190542357) (lf 3539301) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622097) (lf 5436465167) (lf 17114718383)) (node (node (lf 7896026205551489900690) (lf 13087473688) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1107989974220062870) (lf 103367511405016791359471638) (lf 16712130775))) (node (node (node (lf 10000343173) (lf 3178765) (lf 10000343173) (lf 10000343173)) (node (lf 35736342749209) (lf 12080472116) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 8389369885)) (node (node (lf 918828892453707908) (lf 3547567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 96768366002340) (lf 15772336214) (lf 96768366002340) (lf 96768366002340)) (lf 114912455614661) (lf 1892455)) (node (node (lf 99516339658901) (lf 3506547) (lf 99516339658901) (lf 99516339658901)) (lf 12953460881) (lf 5436465225) (lf 974965)) (node (node (lf 119307817394327) (lf 105563585773596) (lf 119307817394327) (lf 119307817394327)) (lf 8254873627) (lf 1777753) (lf 2040024))) (node (node (node (lf 4764917767) (lf 3244315) (lf 4764917767) (lf 4764917767)) (node (lf 106113677910161) (lf 12885450816) (lf 106113677910161) (lf 106113677910161)) (lf 125907571875973) (lf 1826911)) (node (node (lf 82209907356971112272592904) (lf 3293515) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094009381) (lf 16912449643) (lf 4094009381) (lf 4094009381)) (lf 12175328519692063703106) (lf 57731273498697)) (node (node (lf 17044108140551) (lf 3391869) (lf 17044108140551) (lf 17044108140551)) (lf 33538930286629) (lf 5704933395) (lf 2023635)) (node (node (lf 87421711769747) (lf 13087522846) (lf 87421711769747) (lf 87421711769747)) (lf 35738356244535) (lf 66526426865689) (lf 139105000063196))) (node (node (node (lf 13745036271621) (lf 3326247) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517413531813) (lf 14362001475) (lf 99517413531813) (lf 99517413531813)) (lf 98531217785703672605851654) (lf 140202699514015)) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (lf 3154436111) (lf 7315496973) (lf 15906676941)) (node (node (lf 118207768879251) (lf 100065222246416) (lf 118207768879251) (lf 118207768879251)) (lf 34638441930791) (lf 102762974726248130400518164) (lf 7852564565)) (node (node (lf 88521223397525) (lf 14227767331) (lf 88521223397525) (lf 88521223397525)) (lf 106115691307167) (lf 977398781112287384) (lf 1148555360443547838)))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 1597575) (lf 1597575)) (node (lf 122608365609119) (lf 16644374648) (lf 122608365609119) (lf 122608365609119)) (lf 12953567392) (lf 1810525)) (node (node (lf 15944059559941) (lf 3424567) (lf 15944059559941) (lf 15944059559941)) (node (lf 100616656707719) (lf 138551887888456) (lf 100616656707719) (lf 100616656707719)) (lf 57729796874311) (lf 55531981545509)) (node (node (lf 29139004465157) (lf 3457383) (lf 29139004465157) (lf 29139004465157)) (lf 11879702697) (lf 7449731087) (lf 131407143362735)) (node (node (lf 31337759301641) (lf 125354526933016) (lf 31337759301641) (lf 31337759301641)) (lf 35737953558553) (lf 122610110881991) (lf 17114783927))) (node (node (node (lf 13221601413) (lf 3326223) (lf 13221601413) (lf 13221601413)) (node (lf 18143888220177) (lf 105565330604086) (lf 18143888220177) (lf 18143888220177)) (lf 46734143692805) (lf 68725718491165)) (node (node (lf 9961593105863934074886) (lf 3211591) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 96768365985928) (lf 126459138850916) (lf 96768365985928) (lf 96768365985928)) (lf 119310502125705) (lf 56631493189671)) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5436448785) (lf 974947)) (node (node (lf 720660063086346376) (lf 117658213859356) (lf 720660063086346376) (lf 720660063086346376)) (lf 1126004372998078618) (lf 48934106603545) (lf 8523833435))) (node (node (node (lf 11208302727) (lf 3391773) (lf 11208302727) (lf 11208302727)) (node (lf 106113677861009) (lf 117660629778496) (lf 106113677861009) (lf 106113677861009)) (lf 7822338331541218279556) (lf 8523604055)) (node (node (lf 6493974569610265067656) (lf 3342673) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (lf 1925325) (lf 909419)) (node (node (lf 47830433718279) (lf 3383707) (lf 47830433718279) (lf 47830433718279)) (lf 93091568025198314593337380) (lf 14430150867) (lf 2056371)) (node (node (lf 837756402579759250) (lf 125354929586206) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576148511) (lf 66526426767385) (lf 16980476124))) (node (node (node (lf 9740205138888510980100) (lf 3260715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229469349) (lf 15435874371) (lf 125906229469349) (lf 125906229469349)) (lf 113812943986823) (lf 1144036915261587614)) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122137102) (lf 15906513101) (lf 15906480301)) (node (node (lf 100615582834823) (lf 126453501706256) (lf 100615582834823) (lf 100615582834823)) (lf 93694038668630720082395158) (lf 121510330671253) (lf 8523817079)) (node (node (lf 720662262378037388) (lf 1925155) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200551866551) (lf 1794139) (lf 8523849849)))) (node (node (node (node (lf 872488965) (lf 3375365) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 105565196386356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 565315) (lf 68725718605909)) (node (node (lf 9887797121270329483268) (lf 3211577) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005338427527) (lf 126458065109076) (lf 127005338427527) (lf 127005338427527)) (lf 57729796874309) (lf 107598678058756990325784612)) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318390276241) (lf 14966972615) (lf 16040730801)) (node (node (lf 84628054144109948558278664) (lf 136349643374616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279119897) (lf 135804653068487) (lf 9372063017957162926262))) (node (node (node (lf 1105927) (lf 3522835) (lf 1105927) (lf 1105927)) (node (lf 4362346525) (lf 116560447045686) (lf 4362346525) (lf 4362346525)) (lf 55531042021381) (lf 139103053717709)) (node (node (lf 96217938927759) (lf 3408201) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433773) (lf 138553766936676) (lf 1433773) (lf 1433773)) (lf 972891882211819716) (lf 131407143297191)) (node (node (lf 117110136283269) (lf 3539321) (lf 117110136283269) (lf 117110136283269)) (lf 12282405043) (lf 14027448465) (lf 1007699)) (node (node (lf 972865490711134344) (lf 136349911810076) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738221977645) (lf 66526426882121) (lf 16980598971))) (node (node (node (lf 13355835527) (lf 3440927) (lf 13355835527) (lf 13355835527)) (node (lf 303139) (lf 15772155968) (lf 303139) (lf 303139)) (lf 47834058006599) (lf 52232909938719)) (node (node (lf 7674638256168252833928) (lf 3424597) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 47832446984211) (lf 3539327) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025198314593222676) (lf 14430134419) (lf 1126035161941164210)) (node (node (lf 1286173) (lf 139648580960286) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 136903762043081) (lf 8523735103))) (node (node (node (lf 92919001325703) (lf 3457327) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229436549) (lf 16643981379) (lf 125906229436549) (lf 125906229436549)) (lf 127008023109831) (lf 778321)) (node (node (lf 15944596496403) (lf 3514795) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 13758931085) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 85772107743256) (lf 118208171532435) (lf 118208171532435)) (lf 93696104730989123407757334) (lf 990909030104334484) (lf 8523800679)) (node (node (lf 990879889489035404) (lf 12080971828) (lf 990879889489035404) (lf 990879889489035404)) (lf 140200551833759) (lf 6376087635) (lf 8523817025)))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 18144022470673) (lf 116560312827956) (lf 18144022470673) (lf 18144022470673)) (lf 1614019) (lf 8389369941)) (node (node (lf 112711552868493) (lf 3277119) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824421) (lf 138552693194836) (lf 97318121824421) (lf 97318121824421)) (lf 99135164195684672269221896) (lf 129757741858980)) (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (lf 11879686289) (lf 14966972559) (lf 130857723101360)) (node (node (lf 84628054252200188107194376) (lf 10469269532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4228358203) (lf 9076798002144061571222) (lf 16712122584))) (node (node (node (lf 4764803079) (lf 3408153) (lf 4764803079) (lf 4764803079)) (node (lf 88521357631633) (lf 12214689846) (lf 88521357631633) (lf 88521357631633)) (lf 125907840344261) (lf 995415378645057692)) (node (node (lf 927837190414786694) (lf 3162443) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128655344124076) (lf 138553901154406) (lf 128655344124076) (lf 128655344124076)) (lf 972891882211819656) (lf 1108012517094375590)) (node (node (lf 1237015) (lf 3277179) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 941365585509941392) (lf 679987)) (node (node (lf 32437673631771) (lf 11275583518) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810925) (lf 8120901717) (lf 2072701))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351717) (lf 13422362691) (lf 1351717) (lf 1351717)) (lf 56629748359175) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 6241755205) (lf 68726792429645)) (node (node (lf 47832446984199) (lf 85771570872336) (lf 47832446984199) (lf 47832446984199)) (lf 99517749035156) (lf 102762089264516544363790356) (lf 8121131061)) (node (node (lf 85835946946058649289785356) (lf 12885426211) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200686117051) (lf 119311307448473) (lf 140204578824415))) (node (node (node (lf 110510650499205) (lf 3277107) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 17046683715) (lf 1368103) (lf 1368103)) (lf 8486430125394151096454) (lf 729121)) (node (node (lf 46731190509587) (lf 3391845) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 1695823) (lf 17114718439)) (node (node (lf 118209782210711) (lf 98966247473176) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 52232641372183) (lf 7986798647)) (node (node (lf 52228882915351) (lf 1597608) (lf 52228882915351) (lf 52228882915351)) (lf 9371806279240076607646) (lf 104576584825608357357961242) (lf 1024065))))) (node (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 86441664369572614550765582) (lf 15436415078) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691323553) (lf 14967070875)) (node (node (lf 110512261177481) (lf 3522869) (lf 110512261177481) (lf 110512261177481)) (node (lf 100617059377319) (lf 126457259802696) (lf 100617059377319) (lf 100617059377319)) (lf 48933166964805) (lf 15504023779)) (node (node (lf 29138736029701) (lf 3359079) (lf 29138736029701) (lf 29138736029701)) (lf 1369129474381430828) (lf 6375989319) (lf 16040714415)) (node (node (lf 7896026205551489900678) (lf 109961363914776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558581) (lf 103367511432038939215052822) (lf 16712130743))) (node (node (node (lf 11074084997) (lf 3244301) (lf 11074084997) (lf 11074084997)) (node (lf 2214846489) (lf 136351522422836) (lf 2214846489) (lf 2214846489)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 17043571204103) (lf 3178821) (lf 17043571204103) (lf 17043571204103)) (node (lf 792726454291169416) (lf 136353804124246) (lf 792726454291169416) (lf 792726454291169416)) (lf 110514274869385) (lf 57731273482279)) (node (node (lf 117108525703317) (lf 3539315) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 5436465169) (lf 958563)) (node (node (lf 88520954912905) (lf 13087506460) (lf 88520954912905) (lf 88520954912905)) (lf 12819325107) (lf 5973401685) (lf 2056315))) (node (node (node (lf 4765048839) (lf 3277083) (lf 4765048839) (lf 4765048839)) (node (lf 88521223381137) (lf 13087801408) (lf 88521223381137) (lf 88521223381137)) (lf 125908377247941) (lf 6376087639)) (node (node (lf 82209907429036952849072136) (lf 3342667) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7315234853) (lf 16913358972) (lf 7315234853) (lf 7315234853)) (lf 1695949) (lf 66527500755017)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (lf 31339638464533) (lf 6107619411) (lf 2023603)) (node (node (lf 102815008792731) (lf 109961766567966) (lf 102815008792731) (lf 102815008792731)) (lf 35738356211759) (lf 8120901705) (lf 16980590828))) (node (node (node (lf 40133315338245) (lf 3162411) (lf 40133315338245) (lf 40133315338245)) (node (lf 95119098552453) (lf 14362894422) (lf 95119098552453) (lf 95119098552453)) (lf 98531217821735768159698950) (lf 1004422578034032798)) (node (node (lf 10403094675) (lf 3539287) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 100344827939109294114897932) (lf 15906676909)) (node (node (lf 87421443301511) (lf 105562780467216) (lf 87421443301511) (lf 87421443301511)) (lf 31339772698647) (lf 121510599237829) (lf 7852564533)) (node (node (lf 121506840682651) (lf 14362001443) (lf 121506840682651) (lf 121506840682651)) (lf 140200686117039) (lf 1117012018962530456) (lf 1148555359906676926)))) (node (node (node (node (lf 1597587) (lf 3293443) (lf 1597587) (lf 1597587)) (node (lf 105014031999119) (lf 16912810108) (lf 105014031999119) (lf 105014031999119)) (lf 106115624206496) (lf 6241869909)) (node (node (lf 24740957921293) (lf 3473719) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875314855) (lf 139651399532616) (lf 127005875314855) (lf 127005875314855)) (lf 44535120453641) (lf 57731139018789)) (node (node (lf 46731190509573) (lf 3506535) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783057) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 31338296188949) (lf 126454038577176) (lf 31338296188949) (lf 31338296188949)) (lf 66524279136281) (lf 122610110881943) (lf 16577781975))) (node (node (node (lf 11074183301) (lf 3457297) (lf 11074183301) (lf 11074183301)) (node (lf 35736342732825) (lf 12214362166) (lf 35736342732825) (lf 35736342732825)) (lf 55530236715013) (lf 139103053766869)) (node (node (lf 9961593105864873598982) (lf 3227975) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 483373) (lf 15301697636) (lf 483373) (lf 483373)) (lf 119311039013061) (lf 108203214782563847118798918)) (node (node (lf 99516339626117) (lf 3449251) (lf 99516339626117) (lf 99516339626117)) (lf 3959873587) (lf 5436416017) (lf 974931)) (node (node (lf 7969714099905612644488) (lf 125354795368476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738222026805) (lf 5973401673) (lf 114248139091603012690067514))) (node (node (node (lf 13355786375) (lf 3440925) (lf 13355786375) (lf 13355786375)) (node (lf 725166411895472272) (lf 125357211287616) (lf 725166411895472272) (lf 725166411895472272)) (lf 8412634141899923931268) (lf 6376054815)) (node (node (lf 7674638247921714299016) (lf 3277139) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 1695939) (lf 876643)) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025198314593337364) (lf 14698586323) (lf 1859795)) (node (node (lf 981871590655615122) (lf 126454441230366) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705591) (lf 119311441764553) (lf 2089087))) (node (node (node (lf 84122371432583) (lf 3309867) (lf 84122371432583) (lf 84122371432583)) (node (lf 125905424130181) (lf 15436636262) (lf 125905424130181) (lf 125905424130181)) (lf 127008023060679) (lf 778333)) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 14027432077) (lf 139104127590573)) (node (node (lf 118207768879239) (lf 136349106503696) (lf 118207768879239) (lf 118207768879239)) (lf 93696104730989123407855654) (lf 990910679573217476) (lf 8121147495)) (node (node (lf 8117288054694580748428) (lf 16643981347) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551866527) (lf 6376104027) (lf 1040509)))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 12080144436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 581699) (lf 51133398294557)) (node (node (lf 86321394720901) (lf 3277117) (lf 86321394720901) (lf 86321394720901)) (node (lf 1035927981531660455) (lf 14227955796) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 44535120437257) (lf 107598678076773038304034852)) (node (node (lf 86321931657363) (lf 3211631) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 16040714439) (lf 15906513073)) (node (node (lf 84628054252200188107210772) (lf 138548666662936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023577) (lf 122609976533143) (lf 2039929))) (node (node (node (lf 1006706695) (lf 3178773) (lf 1006706695) (lf 1006706695)) (node (lf 2214797329) (lf 117659958689846) (lf 2214797329) (lf 2214797329)) (lf 97926090784102505085681668) (lf 121510330736797)) (node (node (lf 113810124972175) (lf 3424585) (lf 113810124972175) (lf 113810124972175)) (node (lf 1532077) (lf 139653278580836) (lf 1532077) (lf 1532077)) (lf 7969930299079227113608) (lf 1108016365720846534)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550840499) (lf 14027432137) (lf 1007667)) (node (node (lf 972865490711117960) (lf 138548935098396) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738221977629) (lf 48934106505241) (lf 17114816731))) (node (node (node (lf 11208417415) (lf 3490079) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 136352327729216) (lf 319523) (lf 319523)) (lf 56630151028807) (lf 69825364418591)) (node (node (lf 1204243) (lf 3473749) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 1679437) (lf 1925347)) (node (node (lf 30238650327047) (lf 3178881) (lf 30238650327047) (lf 30238650327047)) (lf 99517816152213) (lf 14698569875) (lf 8389599349)) (node (node (lf 51129237069845) (lf 1376291) (lf 51129237069845) (lf 51129237069845)) (lf 96114251527134608856825886) (lf 119311441666201) (lf 8523604031))) (node (node (node (lf 110511187370119) (lf 3178801) (lf 110511187370119) (lf 110511187370119)) (node (lf 810742502202318980) (lf 16644595832) (lf 810742502202318980) (lf 810742502202318980)) (lf 118211393151111) (lf 778273)) (node (node (lf 29138736029715) (lf 3539297) (lf 29138736029715) (lf 29138736029715)) (lf 11745419407) (lf 15906611405) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 86871619387416) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730988573316399126) (lf 990910679573102740) (lf 8523800663)) (node (node (lf 1302559) (lf 12215189558) (lf 1302559) (lf 1302559)) (lf 140200551768223) (lf 6376087579) (lf 1040449)))) (node (node (node (node (lf 4630683653) (lf 3522823) (lf 4630683653) (lf 4630683653)) (node (lf 35736342749213) (lf 117659824472116) (lf 35736342749213) (lf 35736342749213)) (lf 1630403) (lf 6241820701)) (node (node (lf 95118293049477) (lf 3350935) (lf 95118293049477) (lf 95118293049477)) (node (lf 92919941079177) (lf 139652204838996) (lf 92919941079177) (lf 92919941079177)) (lf 99135754527523827993837576) (lf 125909249589412)) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 16040714383) (lf 130857723101360)) (node (node (lf 88520954929301) (lf 11275567132) (lf 88520954929301) (lf 88520954929301)) (lf 4094124083) (lf 9076770979996205891734) (lf 2040054))) (node (node (node (lf 2617368583) (lf 3473689) (lf 2617368583) (lf 2617368583)) (node (lf 106113677910173) (lf 136351656640566) (lf 106113677910173) (lf 106113677910173)) (lf 112713432342661) (lf 1135028616763703452)) (node (node (lf 927837191354318991) (lf 3195211) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 972891882211803272) (lf 1108016365720617126)) (node (node (lf 17044108140563) (lf 3309947) (lf 17044108140563) (lf 17044108140563)) (lf 12550824083) (lf 1728595) (lf 111830139851395718072385586)) (node (node (lf 50029859676187) (lf 98966650126366) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810909) (lf 5973385241) (lf 8389501021))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 13423370312) (lf 55528894341157) (lf 55528894341157)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 5570224147) (lf 3408215) (lf 5570224147) (lf 5570224147)) (lf 3288719375) (lf 7315497029) (lf 68726792429613)) (node (node (lf 84023517546408279781031942) (lf 86871082516496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 99517749035156) (lf 102762974726248130400632852) (lf 8389566565)) (node (node (lf 85837127537679366701088780) (lf 548899) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115691372719) (lf 136903762026649) (lf 140203773386943))) (node (node (node (lf 92919001325701) (lf 3375413) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628540203047) (lf 17047249022) (lf 56628540203047) (lf 56628540203047)) (lf 8486466154191170060422) (lf 12986931216839938277408)) (node (node (lf 46732801122323) (lf 3424613) (lf 46732801122323) (lf 46732801122323)) (lf 16040452239) (lf 5436465223) (lf 16040911055)) (node (node (lf 118209782145159) (lf 100065759117336) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220161190) (lf 103367511432038939215151174) (lf 7986667575)) (node (node (lf 52231030431767) (lf 13423149128) (lf 52231030431767) (lf 52231030431767)) (lf 1581121) (lf 14967087323) (lf 991297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a023d7c6d10f5d 0x15fa569c5c70b7a 0x15fa56ac4590b5e 0x26d256bc45f0c96) (w 0x1d1c1c24ad98c72 0xcd41c0437d86fa 0x2b6e1358360870b 0x15042c14add825e)) (q (w 0xb4616881ec95bf 0x2b861ee83e70579 0x1602571c94711f9 0x23742c0c5870e5e) (w 0x66c2c3c83b103a 0x2b9e32785b315cb 0x1602574c4f50145 0xd3a575c64f0b66))) (q (q (w 0x2bb619487690216 0x2bbe3c5865f0b31 0x22cc578c94d11b9 0x2bd64a6888895e7) (w 0xca40cb83711076 0x251257cc10b15ef 0x216c1314945928e 0x2bee0018803100a)) (q (w 0x2f2150c2a10811 0x1d4435c4afd85fe 0x16b40cb4aff8e8e 0x2cc0674b01829e) (w 0x1f82059c4d5014a 0x113a581c7450e96 0x15bc2b886e30062 0x2c162a787b30f8a)))) (q (q (q (w 0x160c583caf11075 0x1cc439e85829613 0x2c3619483709617 0x1ec43e24b0f82b6) (w 0x15042d4855e9623 0x2c563c5859c9627 0x25344a54b1782d6 0x16a40ad85849297)) (q (w 0x168258cc5410efe 0x15ca2cdc59b0e8a 0xd3a58dc1350886 0xe441db8b1d8206) (w 0x2baa58fc73d0e52 0x1b8c5104aeb8292 0x1b8c5494b219452 0x1d043e24b23953a))) (q (q (w 0xf6c1f282bc964b 0x2ca612181b4964f 0x292a595c6830d5d 0x2cb652b8a490bb6) (w 0x2cbe2ef85e11501 0x2cbc54585dd1535 0x261c2ed89889663 0x2132599cb31132a)) (q (w 0x1ec43e4484d928e 0x23744a688d0966b 0x220c497884e966f 0x2cee3718b109673) (w 0x23b259ec3e90421 0x2cdc2b04b3f929a 0x1d6c2d5857f1683 0x248439f4b438a82))))) (q (q (q (q (w 0xfdc15e4921903a 0x220e4978882968b 0x1f925a3c47100b9 0x247c4714b4987d2) (w 0x2bd443f4b4b921a 0x1f8a5a7c36f169b 0x1e443d883e30dfa 0x273c4e989d516a3)) (q (w 0xfd41be4b539382 0x2d5e39c869496ab 0x2d663c683f50701 0x23bc5adc94711a5) (w 0x2d7e22084ba96bb 0x292a5b0c6e30d35 0x23725b1ca490bba 0xd4259fc67f167e))) (q (q (w 0x2ce41a94b658716 0x23d44794b6783c6 0x17ec1d281c291e7 0x2da63c983808bf7) (w 0x2dae52d8b591459 0x23525b6c46f0b3d 0x2dbe42788d5925e 0x2cf25b8c1e30ac6)) (q (w 0x2d7433f4b3d8486 0x2dce21d856e96bb 0x2dd62a085a70ab9 0x16825bbc7b10f8d) (w 0x16863c5866308e2 0x2de651985dd1469 0x266a5a1c7711685 0x2bd44504b7b8492)))) (q (q (q (w 0x17dc2f9867e96fb 0x2e063a3835a96ff 0x289a5c1c3130579 0x2a7a5c2ca1b0bc2) (w 0xdba5c3ca9915c2 0x15da172c2e905ca 0xc842094b898876 0x2d961948b649717)) (q (w 0xd2e1aa872b0695 0xd563c087851555 0x2e36500812d13e9 0x2a6a5c7c7870f45) (w 0x1f325c8ca27025a 0x1d343e34b938dc6 0x206640c8850972b 0x2146515812d153d))) (q (q (w 0x131443788eb1189 0x1c1415e4b978566 0x1e143d04b998daa 0xe0a5cdca8b1506) (w 0xce41ad4b9d851a 0x102a5d0c121173f 0x11c40084ba38642 0x2e9e1328360974b)) (q (w 0x15762ae87290ac9 0x90c2b2c3e90821 0xacc40988709753 0x9240928a1490e3) (w 0xe2c5a78b649757 0x22044a3892c969f 0x2ebe2a68570975b 0x2eac4db8b351371)))))) (q (q (q (q (q (w 0xca43b98b4e9757 0x2ec63c68380969f 0x102a5d9c28d06f9 0x2b3a5dac26515c2) (w 0x1ed415e4bb78eee 0x2c5e3318b169773 0x12f25ddc6390ae1 0xaf25dec4bb09d2)) (q (w 0x251c4404bbf859a 0x29de53b80109783 0x2f0e31d86e90f99 0x23645e2c8f51109) (w 0x15845e4c351178f 0x2f2e3b48329070e 0x2f362eb85e1154d 0x2f3454585d91505))) (q (q (w 0x240448f88d6979b 0x2f4634a8561179f 0xaf25e9c28706f9 0x1e043ce4bd587da) (w 0x236647a88d897af 0x2e925ecc7810f3d 0xc841564ba5883e 0x2f7636d87cc97b7)) (q (w 0xaf25efcb5b1259 0x2f861f283db059e 0x1c62483c94d120d 0x1d4c1c14be38dc6) (w 0x1e341c14be58e8a 0x2fa6193838297cf 0xaca5f5c73d0ac1 0xa44155486f90de)))) (q (q (q (w 0x2fbe28b870e97db 0x72e2ab81cb0c15 0xab25f8c3170559 0x1c8a5f9c31304ca) (w 0x222a5fac6eb062e 0xca44408371102e 0x1dcc3ae8b650716 0x27164e2801097ef)) (q (w 0xab45fcc2d30e35 0x2ff619a835a97f7 0xaaa5ffc5b10b01 0x9242094c018642) (w 0x301649789489807 0xdba5c4c6371711 0x16943d24c078796 0x302e09181b69813))) (q (q (w 0x1d52606c4410d3d 0x1cf41a747bb8f76 0x30462ed879c981f 0x1f8245bc92f116d) (w 0x24bc4464c138f62 0x30564948808911b 0x230260bc00310d6 0x30562628003182a)) (q (w 0x230260cc3290699 0x1e0c3cf4c1b9252 0x307e326857e983b 0x251c45a4c218eee) (w 0x18cc3054c2391a6 0xca41b74c258392 0x20464098810984f 0x131441289371179))))) (q (q (q (q (w 0x30a639c86909027 0x205c46988fd0ab6 0x23f647a88e4902f 0x4745cf4c2b9122) (w 0x30b619d82bc973f 0x1d52617c12f17f9 0x4442af4c318f66 0xd42619c7690c3e)) (q (w 0xf642064c3584ba 0x293c2158a48986f 0x30ee3fe8a2c9873 0x30f62a0877f0afd) (w 0x1c6c28786ed09a9 0x157a61fc41f0e42 0x17443ce4c418a82 0x311661585809887))) (q (q (w 0xe24587c77f161d 0x31263dc82bc988f 0x1604625cc2b06e5 0x2b9a626c14f0652) (w 0x23d445d4ae78292 0x313e3f78a109177 0x210a628c0f303e5 0x1b6c38d48439036)) (q (w 0x315611f841298a7 0x156a62bc7ef1485 0x4144d04c598856 0x252646a894898b7) (w 0x103262ec7fd14b5 0x20240014c5f847e 0x2cdc60f48099016 0x202e2a087770abe)))) (q (q (q (w 0x307e17a82ef0815 0x1bc2630c5230e31 0x318e38d872109da 0x2882632c5230e41) (w 0xe02633ca1b0856 0xd62634c293185a 0xea43aa4c6b866a 0x224e40d889298db)) (q (w 0x301a637c28b0579 0xca41a84c07871a 0x221a638c10b0712 0x305c159481b9036) (w 0x305e1388c6a910f 0xdba435c86b0565 0x23042624c738e76 0x7260e4860a9183))) (q (q (w 0x20f263ac7b70cba 0x284a440c881128e 0x285263bc391071a 0x31de63b8a2d0712) (w 0x31e63b4810b06a1 0x2be2603c779180d 0x31ee3bc814707aa 0x20fc45cc91f1171)) (q (w 0x316e0858c5a98fb 0x258263fcc7d0339 0x1bbc34e4c8180d6 0x1de40a383749907) (w 0x321e3fb89f8990b 0x322611c82311349 0xa645cb5b1079 0x3152401c8051006))))))) (q (q (q (q (q (q (w 0xf546424805864a 0x323630f855e990b 0x53c5808b070b09 0x1612647c5410efe) (w 0x53c1948c919896 0x1b646244c938efe 0x157c64581968db3 0x3256645855e9893)) (q (w 0x325e12a825918f1 0x27e264cc2450811 0x2b9a64dc9f7071a 0xcec1d64ae7844e) (w 0x327e3d887e2993b 0xdb2650c5411841 0x27021b6c3750e62 0x1fdc50843758292))) (q (q (w 0x31363bf8c4c9947 0x1612652c44b0d3d 0x41c0ce4ca78e7a 0x207444483729953) (w 0x34604c80d0903b 0x22264208bc5069d 0x15da5e2cc7d0335 0x19345084c7d8896)) (q (w 0xcf43aa4cab9406 0xfbc3f54cad8aa2 0x1da430f880a995f 0x1dfc6484cb18222) (w 0x32ce2f087a49923 0x157a65ac5d90f49 0x280a65bc693179e 0x15342ce4cb98bb2)))) (q (q (q (w 0x32be3dc8cae9977 0x1dfc1bb8c2b0b09 0x32fe3f78a5a997b 0x3132660cb4d069d) (w 0x15342b94c4d8712 0x33164a688fa9987 0x32f2663c73b0d25 0x1c6a664c3d502b6)) (q (w 0x302665c72109da 0x16b464742f785ee 0x161439c86ae991f 0x333e3158b12999b) (w 0xd62668c0e50271 0xb3c3e3874d059a 0x3356315855e99a7 0x335e0de81bf172d))) (q (q (w 0xaf266ccc8b0329 0x308c2514cdb8e16 0x301660288fe9847 0x1e4c0bb85550b3d) (w 0x337e0bb8a7699bb 0x338656f8b370abd 0x652671c0f306b5 0x1d942b04c95992a)) (q (w 0x339e5278c3919cb 0x4f40a48b6b1385 0xcdc13c835899d3 0x251c4844ceb856e) (w 0x16402d838299db 0x1bd437b8b9699df 0x33c639c86b28deb 0xa62679caf3093d))))) (q (q (q (q (w 0xe0c1c08cef05ea 0x161267ac1710b3e 0x11642d48b13166e 0xdda589c5410ef6) (w 0x254444787db0e6e 0x242c486892f123e 0x23d448786b299ef 0xaf2472c8e50e76)) (q (w 0x104c18d8311186e 0x16144728cbc99f3 0x33dc35848e58ef6 0x158c4a487c099ef) (w 0x23fe49788fe9293 0x2c9a5e7cbcf0d21 0x33ee20684130636 0x234a486c91f1219))) (q (q (w 0x20460548d399da 0x29c054888699db 0x80c10381bd0376 0x247c4804cfd843a) (w 0x33fe30685769203 0x10342098319164d 0x340e3a6835a9a03 0x341e0798d058f92)) (q (w 0x34262ad85610c1a 0x1612685c29306fd 0x2bc44954d0d99e2 0xaf2688c5811a1f) (w 0x71c1d64d1387b2 0x1e341f1837e9a2b 0x9401383609a2f 0x2f7e5ef855e9a33)))) (q (q (q (w 0x2b1a68dc6e30f8d 0x331446e4d1d8f8e 0x116421585850d2a 0x3cc1b04cc58d06) (w 0x34865ca83589a3f 0x26d25dfc2f1177d 0x1d84079812519aa 0x349619b8bbe9a47)) (q (w 0x349e209835b06c2 0xd62694c12d0ae5 0x10942514d2b8ea2 0x34be3a8835c9a5b) (w 0x1f8a698c54d1a51 0x13ec05242f385e6 0x13ee4088002814b 0x7840f1808f19ad))) (q (q (w 0x2c40694811843a 0x2f561f98bd49a67 0x15842ad81d70405 0x253449788d110aa) (w 0x10ac2c188dd11c2 0x75e3b285410b52 0xfcc3f182f906fd 0xe0a1f9c78d0f62)) (q (w 0x215619a838505ea 0x23763a087b5057a 0x342a470c6830d61 0x140c4494d8f22) (w 0x1a0c3594d0b800e 0x34de3bd84591a6b 0x34e61f1878d0709 0x1f8a69dc0b70a41)))))) (q (q (q (q (q (w 0x33642ae4d3d8db2 0x34fe2db8a8a99b3 0x61264dcc9b1301 0x4e20c2c1870016) (w 0x2b7a0c3c00b000a 0x24bc4854d418b52 0x1da40888cd49217 0x33862a08ce0925f)) (q (w 0x15fa6a1c0290ae5 0xf841be4d4588b2 0x216645288589a8f 0x1b625dbc771176d) (w 0x35263f487e50e0a 0x10e42628c1b1151 0xcd40b48b589153 0x32bc5a28d489837))) (q (q (w 0x29025a2c7890dfa 0x104a657c9d302b6 0x1d243504d4b8636 0xaf41f787e48d43) (w 0x1b4c3e34d4d8db2 0x10341ad8d270e9a 0x1f9c3a087e89a4f 0x273c0ad8a3a8fcf)) (q (w 0x2a342158ab48fd3 0xcd419c81889a9f 0x2bf628f8afc8313 0xbda574c02d15d1) (w 0x1b5438742f780a6 0x120620f84808e1f 0x1a2223ec41f08f9 0x107c23d46898846)))) (q (q (q (w 0x114620e845088f7 0x113a226c41d0899 0x107c23f444f883a 0x1bc636986f088ff) (w 0x310a5f7c6d517dd 0x1e1c3cf4c438f0a 0x34c62e98d309aa3 0x1b826a9c12506b5)) (q (w 0x95c14146e18d96 0xa1612b82848507 0x152a199c2590665 0x105421c454b8832) (w 0x118e20b84628873 0x1192233c41708cd 0x1b3437d4465882e 0x10de20a84368df7))) (q (q (w 0x98a342c6cf0d09 0xe24576426384aa 0x2d963ae8b6495db 0x2fb22d0c17b0b41) (w 0x1da46384bed80f2 0x32862d38ca098e3 0x2b5269bc6c51a6d 0x1dec56b4ad58ef6)) (q (w 0x2d3e3ae8b4e95af 0x2fea66ac76119a9 0x169c4054bfb862e 0x31ee1c48c7a9017) (w 0x31a2649c3891925 0xae461f4c698f22 0x30fe0a78ce88573 0x2c12674c2451a01))))) (q (q (q (q (w 0xe2457c4b0589a6 0x1bd636686f495f3 0x2ca67bc77d19ed 0x1dec66240b3801a) (w 0x2bee12a8afa998b 0xa407c80f0005 0x20340014807900e 0x8e40a80228007)) (q (w 0x38a024c81f0091 0x20d4071480d9066 0x205643382b281c7 0xaca40fc8690565) (w 0x21d417642b390da 0xbb643982ec9067 0x1312199c87d0665 0x22fc2624835917a))) (q (q (w 0x21a646184c490cf 0x1312436c8c50989 0x232427344c5918e 0x152e467854a89cf) (w 0x1a122fec8e90bf9 0x248c39f468591f2 0x21d6493873e90e7 0x1eba39fc9250e7d)) (q (w 0x25043d7487d927a 0x22fe49c87ae917b 0x139a3d7c93f0f5d 0x251c2fe44e7928e) (w 0x21ce4a388728bfb 0x20ca417c91f105d 0x23d44204833923e 0x215e47a88569083)))) (q (q (q (w 0x214a406c8f51019 0x22944184853914a 0x12645280489063 0x2262071c8a501c5) (w 0x24dc40a4899926e 0x20d649b8834902b 0x201a42ec93b10b9 0x24ec40f48079276)) (q (w 0x219e49d8866903f 0x2182452c93b117d 0x24a445748619252 0xe48d8002915f) (w 0x21a2159c91b0565 0x23ac41548699236 0x203e475880e9057 0x20b2436c8eb10d9))) (q (q (w 0x227c424482d913e 0x219644f88649093 0x20a2411c89f1045 0x133c0084829913e) (w 0x10862108010899f 0x4220ec41d0021 0x107c008489f93c2 0x108e2118010883f)) (q (w 0x42264c4c90021 0x27f400844d389a6 0x230e5358010917f 0x42462ca5f0021) (w 0x291c00848c794c6 0x233e53d80109193 0x42474ca7f0021 0x28c400848eb94ce)))))))) (q (q (q (q (q (q (q (w 0x23e6537801091eb 0x4248dc9850021 0x269c008491f9432 0x3e00784d48023) (w 0x1352004c00909a9 0x96c342400d801a 0x1a16634837c89ab 0x2c12491c5a71961)) (q (w 0x1e4c67a49258996 0x2ce00280b2924f 0x2322494c6c51989 0x101249bc16d02c6) (w 0x24e61e48b0f16fa 0xcae196832b110d 0x29da443c441097d 0x2b0c004800d001e))) (q (q (w 0x5b40b1841c9277 0x5b40b18a76927b 0xf240ad8370927f 0x251e3c886bc9283) (w 0x224c1b84985851e 0xaa4166827a934f 0xd3a4f0c29117da 0xce41ae49fd975a)) (q (w 0x2f545d84a1984da 0x1d6c3ac8a929463 0x286c22c8a22948f 0x298e37e871a94bf) (w 0x304c3f282fd07f1 0x14ac27343f98f62 0x1b7431684290122 0x2adc2158a8e89cf)))) (q (q (q (w 0x18b620f84ba8a57 0xcd4533c26b06b9 0x2a3c3648ab694d7 0x29ee3fa8ad094df) (w 0x16ac56f4a7f8ff6 0xa342104b058ee2 0x1d6455a4b7d97ca 0x1b2451047578eae)) (q (w 0x1b245464c699436 0xfb45df4cb1956a 0x2bfc15582a906fe 0xfb6147878d0dfa) (w 0x24e2662c6fd15fd 0x2c3a49cc3b7070e 0xf241c383291982 0x1b9c14586d899eb))) (q (q (w 0x1bf453187e30d72 0x1ae2680c6870f12 0x1e3434386fd051e 0xc3c18c8d129aab) (w 0x2a6a6abc413081a 0xbc1ac4d598b7e 0x33ae67583371ab7 0x103466982f1057a)) (q (w 0x30526aecd270826 0x15726afc5450a86 0x322c2ae4d61820a 0x4146b1c19d1917) (w 0x97434a4d658c3e 0x156c079873906c2 0x2d6c57187650aba 0x2d6c5f5834e9acf))))) (q (q (q (q (w 0xb3c5dc4beb9782 0x1f925dcc7cd0f92 0xb4c13c4d698f62 0x1d341ac835b005e) (w 0xd6a6b5c7cd0f92 0xaf2675c33719d6 0x2022187c319061e 0x1d2c2cf43198282)) (q (w 0x35be19b8d149adb 0x1ecc32d85531849 0x2b0c187896e984b 0x57c0018838861f) (w 0x504198837082bf 0x35c6307855a9073 0x21ca6b9c78b1ad1 0xfa44e04d758d1a))) (q (q (w 0xf8c4ea4d779486 0x65a6bbcd7707c2 0x24ea6bcc0f9027e 0x35cc28d8d7b8cb2) (w 0xdc26bec78b193e 0x2bd42af873d0e5e 0x65c41e883b16b6 0x1cf41b84d7f828e)) (q (w 0x360e3da87c89b03 0x361633183e91ae5 0x361e4b3823d1349 0x24ea6c4c46915dd) (w 0x2ddc3e484f70c5e 0x18d45b94d8b8f62 0x198432d893a96e7 0x3d607a880e9b1b)))) (q (q (q (w 0x24006800f1191 0x2400688e89b1f 0x1f406a4d919596 0x1cc699407d812e) (w 0x34ce04c80cc80e7 0xf8420440b18162 0xc660a583189b27 0x3656125823f12bd)) (q (w 0xdc26cbc17f11d1 0xacc44e4d99828e 0x103a44ec39d07ae 0x173c2b84d9b8786) (w 0x1986330859a9b3b 0x1ce03e807314ed 0x1f60ba817b14ed 0x156a66fc17f19bd))) (q (q (w 0x2dda6cfc419082a 0x368e5708da18dd6 0x1b826d2c23f0ac9 0x1b2e36588351226) (w 0x21da6d3cb27081d 0x20d44654da9902a 0x11bc2cc48358a62 0x13ec45548cb8f1e)) (q (w 0x10de20a801f086e 0x22ae2a685cf0b39 0x102a6d5c3f51ad1 0x5dc4674dad87c6) (w 0x10c440b4daf82fe 0x9142b24db18dba 0x11602286b29b67 0xb6e17082db11c1)))))) (q (q (q (q (q (w 0x1a4c6dac9011261 0x1d643b786830f36 0x15742188d5e9b6f 0x1aba6dccd9f0abe) (w 0x10c0224dbb8a16 0x36f64218934808b 0x1f926dfc79b0336 0x1ec41fa878b0cc6)) (q (w 0x21ee404887a9b83 0x370e568866313a5 0x25cc4ea82451b4d 0x1bf43904da79596) (w 0x371e34186909b8b 0x1a5e26e84e30d2d 0x2c9a6cec54d1b39 0x1d343e44dc98dd6))) (q (q (w 0xb7416f82069b97 0x3736271869085bf 0x1ada6e7c6fd0fcd 0x374e37e8dd188de) (w 0x1163b786830089 0x12e26eac54d0ae9 0x1dbc69a4dd78a76 0x376636d87c49a6b)) (q (w 0x128a6edc0330839 0x1bac13c4ddd8a5e 0x378601984509bbf 0x378e2a685cf16d9) (w 0xe126f2c76f11c1 0x4d44674de78f26 0x37ae11f81d29bd3 0x29626c7ca551b1d)))) (q (q (q (w 0x2d226f6c7ff0ff2 0x37be56889d31b86 0x23326f8c32512e5 0x136c04a85311052) (w 0x20a60a383728a63 0x23362b984f10c81 0xd6a498c90d1261 0x3c20f4df3864e)) (q (w 0x352418d840e9beb 0x230a6fbc3e9047e 0x148c25e4df98012 0x103c6e487229bf7) (w 0x1c0414986b89b93 0x36b418d8d488527 0x23aa6d6c78d07c6 0x2a940078009001a))) (q (q (w 0x37f61ef840a954b 0x1ca6ffc3e10815 0x5fc2cf4073847a 0x12da700c79308e2) (w 0x12c49d85370876 0x36242cc859f0cb2 0x380e238854d0f16 0x1ec46d08bd50fc9)) (q (w 0x381e2a685a29c0b 0x24ea704c5430ab5 0x81a705c63b0c66 0x36342cd4e0d90ae) (w 0x2b846a4407d80fa 0xc445708d3c9c1f 0xfa43f34d3d8636 0x384e217849e9c23))))) (q (q (q (q (w 0x24ea70ac13317f9 0xc9464c4e178f66 0x14ec1228dc89c33 0x1bf46654dc9864a) (w 0x19fa70dc6fd1a7a 0x15344654e1d8c1a 0xbe415e48cb8b9e 0x1d243da86bd0d6e)) (q (w 0x387e3e687c90dd6 0x24ea710c5230cfd 0x113a711c5330a6e 0x38962b8857309e2) (w 0x3532713c7b50f8d 0x36846b98c1305fa 0x38ae37587c69c53 0x346ed4e2d857a))) (q (q (w 0x1f843a486b69c5f 0x38ce44989109c63 0x230271ac3f71a91 0x35c2324c6510c92) (w 0x3c6c84d718a86 0x346fc4d919596 0xc4415e4ab19562 0x7a409c4df98636)) (q (w 0x38e66fc840a9c6f 0x167a71dc24b0825 0x23bc33f4e3d88f2 0x390657186909c7f) (w 0x37d2721c3250825 0x1a426fac46908e2 0x48420f4e4589b2 0x39262a68b1a9c8f)))) (q (q (q (w 0x12ea725c43f097d 0x1a22726cbbd08a2 0xa425a46898dae 0x4842b946d7897a) (w 0x356e6ad835a9c9f 0x7d2728c6f311c1 0x1c143f14e538136 0x1ba431a8b109cab)) (q (w 0x1c141fb87e29caf 0x396e099835a9cb3 0x38e272ec1471395 0x377c1ac4e3999d6) (w 0x1d043a387c71ab6 0x119e45884669bbf 0x33526eec06b1bb9 0x115c6dd4e5f820a))) (q (q (w 0x10a436e86909cc3 0x17245454e638ebe 0xf241b84e658b96 0x13cc2274e67828e) (w 0x36a66d483089cd3 0x1df41e3827f06dd 0x39b614083729cd7 0x21bc435880f0632)) (q (w 0x140c27f86ae9cdf 0x1c403d88c88a07 0x39ce48b86fa9ce3 0x166273ac6fd0e39) (w 0x1bf435b4e778cb2 0x374e3c58dd29cf3 0x39ee21a81090ab9 0x3382737c77d1cdd))))))) (q (q (q (q (q (q (w 0x132c31f4e7d8eb6 0x23cc499463f8c86 0x39fe2ed87a48c87 0x2d22740cd1b1bbd) (w 0xea43e34b498f02 0xbc466982bd0dc6 0x327a669ca0b0826 0x1b8c3e24e838f1a)) (q (w 0x3a1e1f1840c9d0b 0x3574669ccd30819 0x1ce44a44d5d9416 0x23642b147338e66) (w 0x1f0434887351206 0x34f22b1c75f0e66 0x1c8a399c7890dfa 0x206c1a949498dca))) (q (q (w 0x1ce41b386b29a7b 0x2bc4483857f0b02 0x3a2e3f98a109d13 0x1fe45074e8d941a) (w 0x3a465eb8a109d1f 0x3a2a749cc431405 0x5c42ce4e958f1a 0x102c3898b769d2f)) (q (w 0x3a6e1f18e99993e 0x1fe45088a0f1d2a 0x27e44fb8e958fe6 0x283474ec3930716) (w 0x1fcc5064e9f8f4a 0x5c45f2859e9d43 0x10345f087c697cb 0xf746fc4be198aa)))) (q (q (q (w 0x1082751c40d0826 0x1fe45064ea580ee 0x3a463fb8e909d4f 0x2832754c7ff1419) (w 0x145423e4eab9d22 0x157a757c59d1d5b 0x1ffc755472f8e5e 0x2ddc3718e389d57)) (q (w 0x3ac65088a0f1b46 0x1e9450687f30ff2 0x56c5824eb39416 0x27fc3638a069d6b) (w 0x3aac75989f89d6f 0x1a7a74fce9f13ea 0x3ac44fc4eab9a5e 0x282c3ff87f30ff2))) (q (q (w 0x200c45384389d63 0x229e57e87ea8873 0x3a7c2f08eb11419 0x3ace5ad8c3295fb) (w 0x27d275cc78d1d35 0x17845068afd1d3a 0x9242064afd9d3e 0x3a5674a8a0c9d3b)) (q (w 0x2b52453c74d114d 0x354474a4cf199e2 0xe2c75889f49d2b 0x27dc74f85d9141a) (w 0x90c67d4ebb9d2a 0x280c3278ebd937a 0x1a7275dca0b1d76 0x338275fc6e704e2))))) (q (q (q (q (w 0x4446704ec182b6 0x56c3b48ec38c3e 0x17642ef8a031402 0x3a7c2d2838b141a) (w 0x267c75d8e9513ee 0x3b1612189bd0492 0x1dcc3bf8cb91419 0x3b1e5ec8a0c9973)) (q (w 0x56c75e4ec99d62 0x156c4688af11a82 0x150450587650856 0x313e7648c4e9d7b) (w 0x2584765c24d1c85 0x2bc46a04ecd8a5e 0x19fc4de88ed02b6 0x283c66982190486))) (q (q (w 0x280475e8a05189e 0x16942ec85df1406 0x3a544fb8cb91d76 0x2bf44ff8ecd1d3e) (w 0x313e7648a111d42 0x15d401986991cd1 0xd6c3a687530f96 0xd045008b8d06c2)) (q (w 0x187c6a9899e8f97 0x18343e487cb0e9a 0x103469284128f97 0x2e34124836106b6) (w 0x283c312861d133e 0x282c1a08c4f0f96 0x3a8c50847cb95fa 0x32e47628a0b0fde)))) (q (q (q (w 0x3a544fb87cb13ea 0x282c6fc4b8d9d3e 0x10ac3718a04989f 0x160c46f8b5b0ab6) (w 0xea44de87c702b6 0x2ee43068c4f07b6 0x283c206841305e2 0x28042a08769171a)) (q (w 0x28342ec85df1406 0x1f2c4fa838b1d8a 0x3a544fb8ebb1972 0x27fc74f85a51416) (w 0x2f6450843a995fa 0x2bf64fc87f70f97 0xea44fc8ea90752 0x15841a386948753))) (q (q (w 0xd1e3b28b5b15c6 0x27da5c6c76518b1 0x2cdc5c64c4f9aa2 0x1a1c34e4c5995aa) (w 0x334e2a6859e9973 0x2b7a692c11d117d 0x35445064e958ef6 0x1e343cf4e9f9d62)) (q (w 0x25ec4fa8395141a 0x3a6274fce9f0752 0x10ac6b04ea19b46 0x3aa622c85809ac3) (w 0x3a7c4fb838f1d8d 0xa6274fc3a912f6 0x18e459a4eb180ae 0x3a3674f8e8c9d77)))))) (q (q (q (q (q (w 0x1aba163c2c70d95 0x1e7a75ec5811696 0x1602592c6e3164a 0x22ec47e84a1031a) (w 0x3b165a586b2831b 0x27d2763c79f1d19 0x27dc1c48e819d02 0x283c76387410f0e)) (q (w 0x28441d4897b0fde 0x28021d4ce8d1d3e 0x16cc2df8a031886 0x3a7e2a6856e9d1b) (w 0x1e8a763c77719c1 0xfa42064ec98baa 0x359c45a4ecd847e 0x3b463c08d689d9f))) (q (q (w 0x2f42769c7850f3d 0xac0664bd18856 0x2bc44838ccc8057 0x3b561ec8bbe999b) (w 0x31aa14cc2ef0531 0x2f3c2b04ed59daa 0x3b6660e8a069daf 0x334a6b0c5c31ac1)) (q (w 0x10ac2ae4edb82fe 0x4bc6924edd8b76 0x17bc2fa855e9a4b 0x95c12c836e8bdf) (w 0x3b860a785849dbf 0x344e2058dfd1a25 0x1d52771caf51255 0xc42b84ee58d0e)))) (q (q (q (w 0x8c46b24ee78ade 0x16fc64581969acb 0x322e08282310c3e 0x25a2605c07f1815) (w 0x17c03582ab063e 0x18743b08d9e9dd3 0xd6c19c8dda9dd7 0x40c0cb4eed86c2)) (q (w 0x65a778c2311ddf 0x1572779c38d0472 0xd3a77ac1050c3e 0x1c143f34ef7978e) (w 0x4c422185769df3 0x3bf623586b69df7 0xd8277fc7890e12 0x1bf43f04f0184da))) (q (q (w 0x174c58b4f038f12 0x1e3c6e84b178a9a 0x3c16088834e9ba3 0x36d63cd8db50d29) (w 0x2dda74cc78b1d31 0x1e3c2cf4f078dc6 0x3c2e16982769e13 0x2ea2786c3211805)) (q (w 0x2240d94f0f8642 0x2db63c78b6c9e23 0x15ca5d7c5d3175d 0x11bc25d4f138882) (w 0x1c0c33287e69e2b 0x14c606185309e2f 0x239a78cc6ef16ed 0x2bc465049a7934e))))) (q (q (q (q (w 0x17642ad8a6511a2 0x105420c84170b4a 0x3c763d88e589e37 0x167a78fc81b1209) (w 0x1672790c59d0a2a 0x19aa791c7850ba2 0x3c962ce859f0a2a 0x51c793c38906e1)) (q (w 0x2140d64f298652 0x16fc77a42418482 0x3cae19182aa9deb 0x12fa466c8cd0ae1) (w 0xf547944f2d8a6e 0x166402c859c9e5f 0x3cce23b859a9e63 0x3cc279ac769142d))) (q (q (w 0x3cde3c2854d0ba2 0x3baa79cc8571121 0x1b8c34e4f3b8b76 0x3cfe02b859e9e7b) (w 0x10643b4810b0ac1 0x1e9c4394f41882a 0x3d16035819a9e87 0x106420b85b31dc1)) (q (w 0xc8c3904f478efe 0x14bc37989691e93 0x105c24d86af0a46 0xaaa4b4c41b082a) (w 0x173c5b94f4b80ea 0x49c5dd4f4d8a9a 0x3d4629984be9e9f 0x6b27a9c3211e95)))) (q (q (q (w 0x183459a4f5580ea 0x38a63c58e289eaf 0x3d663a0874b1e61 0x3ce61018f3906e1) (w 0xd3a7adc32910e5 0xc843914f5d8652 0x3d862a884209ebf 0xab4154830d0535)) (q (w 0x3d962a885709ec7 0x3cca713c6e31c4d 0x16ac3cd4f3382de 0x15447894f678eb6) (w 0x3bde77b85609ed3 0x3dae28885130fcd 0x1f127b6c0890979 0x13a4276856f0e96))) (q (q (w 0x3dc62a98f309edf 0x3d1a764c7851d91 0x29844c18eeb166e 0x3dce2aa8b6c9dd7) (w 0x16942f085db1dd5 0x1e947648a65145e 0x3dd65c0879e9dd7 0xd6c30680f316e9)) (q (w 0x29847a08a170f92 0x1e7c2ed87410e8e 0x2d6c7758a790f4a 0x10547a385b311be) (w 0x2dd67648a65145e 0x2dd65ba8cb31305 0x1a7478d826d1e69 0x29a459286e30c1a))))))))) (q (q (q (q (q (q (q (q (w 0x29e44fd89690d8a 0x2d6c45c890d1e76 0x29b461088df11c6 0x1d0c3c0878314fa) (w 0x2994530877f0f3e 0x1e942d285d90bbe 0x29745178419082e 0x17943d24eeb96ea)) (q (w 0xd7279ac5591e37 0x9b479dc69f0ad6 0x25a43628a691e83 0x1d1c3c187a514da) (w 0x2b924b4c79f0e86 0xc8477484110432 0x29f432687f7148a 0x324c13e879f0f02))) (q (q (w 0xdc41e184170832 0xe2447388930652 0x3cd45308969142e 0x238c45c890d0af2) (w 0x2dd452e85c91e8e 0x260c517814f0efe 0x26c06a49699dd6 0x27ea517c5391307)) (q (w 0x3b4c532496992d2 0x3cc6f9496992d2 0x2996299872094bb 0x1c8c534c5130e35) (w 0x29c44ef8da894db 0x14cc22084b493bf 0x368c2054a7188d2 0x291453989fb0642)))) (q (q (q (w 0x29e43f98a7d0ffe 0x25a453a8a738ff2 0x2dd60968bae92d3 0x16725d7c4411d3d) (w 0x1d3c34d4c938aa6 0x3a7e19e83829b53 0x3ba634f8f0b0d35 0x46c7b44eeb8e9e)) (q (w 0x3cd617386fa9e17 0x1aca7a3cd5112d1 0x3d1c53a4f6984fa 0x18346ec4a7394e6) (w 0xd0c4394dd98d22 0x3de61f1837c9eef 0x2f927bdc28f0705 0x2f963c9804d009e))) (q (q (w 0x32ea7bec4cb0cd5 0x4b45fe4cbb8f26 0x9b408c835c9eff 0x3e0e04481b49f03) (w 0x11427c2c56b0d3d 0x3e1e25a86d709e6 0xdca7c4c10b1601 0x3c4634f8b9616)) (q (w 0x2a6654c800d0012 0xd626b7c3ef1add 0x3e3e1368f8d866e 0xaaa5c1c30b1705) (w 0xdfa7c8c28b061a 0x15b42284f938f22 0x1e2435b4f958062 0x378e3c78de29f2f))))) (q (q (q (q (w 0x3e6637e87890d7d 0x3e6e1e783d3172d 0x9b425086c5149d 0x3cc471835d1172) (w 0x6542c08c771936 0x1ac29784590336 0x8dc516814f0316 0x3e7e0798b809f3b)) (q (w 0x9b42af8765149d 0x2d6c3e483590c1a 0x3e7c3268e9511be 0x294463b8c9b14b6) (w 0x1d1c3c187870f02 0x15040c585a50e82 0xa0a64dc5d5149a 0x3e7e35786b305ce))) (q (q (w 0xdc27d0c6871309 0x13ea392c72b0e4a 0x246a7d1c0ff0226 0x264c004800d001e) (w 0x3a0e5ea8e829f4b 0x3e9e1ca875d0f35 0x1dfc585cb0b06e1 0x3ea65788af5029e)) (q (w 0x3eae1b081e90825 0xd3a7d6c21b1ddd 0x154c73b432b8656 0x17740db4e778f16) (w 0x1d243e34faf8112 0xdcc02385849f63 0x24d4495889315e2 0x23f46a04fb382ba)))) (q (q (q (w 0x1dfc587815b1122 0x3ed643687ae9a83 0x193439f88fd15bd 0x9642a085a70eee) (w 0x36f43cd473f84b6 0x15044944fb7832e 0x34dc5a585809253 0x114c2c04fb988b2)) (q (w 0x3ef60b8859e9f77 0x2e727dfc13514cd 0x173c7244b9d82fe 0x3f0621586949c93) (w 0x29aa7e1c7ff13b9 0x1fd44f94a6b8252 0x5b40b1889e9f8b 0x1fd63fa89dc9f8f))) (q (q (w 0x1d41be82ab1daa 0x464094889f051a 0x27cc6a889ef13da 0x299a7e4cbfd0f1a) (w 0xcd47e48fc70252 0x3f1e5358fc694cf 0x2ff408c8129113d 0x299c7e38383051a)) (q (w 0x1a246364a67866a 0x27b4132826d057a 0x36f66de819c98db 0x21540758c6d06b1) (w 0xcd41c1828f070a 0x21546ad889e90ab 0x215619a8383051a 0x31b613580250551)))))) (q (q (q (q (q (w 0x3b545ea8fc513b9 0x12c15482ab04ca 0x27b41bd8c6d113e 0x31b60728d5113de) (w 0x1a8c37187fb13e1 0x8bc7db86c313d2 0x27723fdc76f072e 0x1d6c2e287fb0642)) (q (w 0x944f2899d055a 0x3efc1358031025e 0x15c147889f13d6 0x4f40728c6d06fe) (w 0x35444f7833510aa 0x1fee0798a6712f2 0x27b413283211a25 0x299e1ef8bd290ab))) (q (q (w 0x1fd419a885506b1 0x27bc3fd878d13e6 0x3b40c147f59aa2 0x1fd45fe47fb851a) (w 0x21562ee8b1a8feb 0x2dda3fac7f513ad 0x24343584c6d8dd2 0x3c44f4d13911e)) (q (w 0xdca44fc009001a 0x19347dc4ed5829e 0x1e043c189f313d6 0x3f1e3cf8fc584ae) (w 0x1d0c3a38f3b0bc9 0x27a4136879f0f4a 0x276c2bc814f1f8e 0x1724241818b0fea)))) (q (q (q (w 0x3f1e76989e69e77 0xf0c5d14f3b9e76 0xdcc1bb8c071936 0x19342c188e71126) (w 0x27940a789f30a82 0x16942ed89e70f02 0x278c3d28ec90f3e 0x276c12c82571e76)) (q (w 0x1dac3cf4c078fea 0x3cee1368f3c9937 0x238c4868d3713d2 0x278c3268459187a) (w 0x17844f989eb13ca 0x1e043c185a50bbe 0x279c3cf87a50e86 0x326c6038979196a))) (q (q (w 0x301e3fa89db04ae 0x275a7e4c2430819 0x173c7894c07980e 0x1ca42c14fcb8a9a) (w 0x1bf43c48c9e9f9b 0x346c1908e389f9f 0x27b46d189ed0816 0x27bc4f98fc30f62)) (q (w 0x301c4f787f3180e 0x38e6279844c980f 0x21ca7e8c7ef13e5 0x96c12c87610a82) (w 0x1ea40a7873e9fa7 0x27944f989790ec2 0x1e9473f87810bc2 0x27c43fa89db0f3e))))) (q (q (q (q (w 0x1cfe76989e7180e 0x17947e28f4113d1 0x278c2d7818b029e 0x1e9476989e70e7e) (w 0x275c3cf87470e86 0x30f27a0c7f513b6 0x177c4f28fd311be 0x193422c8f4112f2)) (q (w 0x1e0c4f989eb0f52 0x276c3cf87a50f02 0x326c60389f10fea 0x279c39f89e30b5e) (w 0x1874620473f9da6 0x1fd63c487e48f53 0x27bc60387f913e1 0x1bf4631473f8e7e))) (q (q (w 0x3106116819c980f 0x3d5264dc7f913dd 0x11042ba4f4182da 0x1e7c3c08fd09eab) (w 0x29963818a649f8b 0x3b527e8c5db17ad 0x276412c82570712 0x177c3d24ed58e7e)) (q (w 0x326e7e28c9a9fa7 0x16ac7e2c38b0f35 0x31c45a68ed49fab 0x2d3639f89d904aa) (w 0x1fcc4ee8b5113e5 0x27c436189eb0ffe 0x2bd476a89db1936 0x325c5e0892d0f36)))) (q (q (q (w 0x1cfc4ec8769072a 0x3a144f44b518b56 0x18345a887a713e2 0x16ac64d810b0abe) (w 0x1da412d82591242 0x96e2a0873f13b2 0xf0c2018e9d13b9 0x92461b8b8296a3)) (q (w 0x276c7e189ed1806 0x33e25a8cb511dbe 0x27741c589db13da 0x30de39f89d90726) (w 0x30dc1248c331339 0x1cfc4ec839313ba 0x30cc786899c986f 0x275c7e1873f13b2))) (q (q (w 0x25e42a085ab1d3b 0x2242f1425b84b6 0x27ba7e1c1b1035a 0x30dc4bc425b84b6) (w 0x30de39f89d9072a 0x30dc64b8e9d12f1 0x27642a0825b10fe 0x96e4f785ab0e7e)) (q (w 0x4444ce8b5113ad 0x325c1a8834d12f2 0x27643b4825504b2 0xf8c5d14b518e7e) (w 0x27743f989f3186f 0xe2c1c989d713b6 0x206c39f89d916a2 0x27bc12d88db1126))))))) (q (q (q (q (q (q (w 0x26741218be084b7 0x116466489231376 0x27cc4f585e113c6 0x1e943a087810f06) (w 0x27b412c82570f3e 0x96c2a0873f13b2 0x2d344bc8c9b13e2 0x2d366a889da93af)) (q (w 0x27ca5a8cc0904b5 0x275c4ee87f717b2 0x96c5a68b5104b6 0x1f2431c899c84b7) (w 0x193422c8c4c933b 0x27ac4f1897913af 0x176c2ef89db13e6 0x1e1c3c087830b4a))) (q (q (w 0x276412b879f0f4a 0x278e12d89e50e7e 0x1f225a6c74b0ae9 0x1ffc4f74b518c72) (w 0x3c1c4f94be193c6 0x3f244ee4c978fe6 0x26ec76f83c317c2 0x96412b837302b6)) (q (w 0x3f3c4f5425792f2 0x27a437586c315c2 0x1fcc4f98c9716ee 0x16c43ff879b13ba) (w 0x27b412b8af51256 0x27bc3ae8c9b13e2 0x95e39f89d913c6 0x27743f98eb913e5)))) (q (q (q (w 0x326c4f889798ffe 0x278c4f7825713b6 0x278c3f989ee84af 0x27a436189ea9377) (w 0xf8c64f8c970dfa 0x1e6c4ed89dd0f1a 0x2bd44968ed50ffe 0x326c4f8887f1782)) (q (w 0x16e439f89d90eba 0x27cc4f189ef04ae 0x40c4ce49e99376 0x27cc3d889e906a2) (w 0x95412c82571376 0x326c4f8825b13ca 0x27644f189ef0eba 0x25e44ed42558e7e))) (q (q (w 0x278c4f782550716 0x1cfc4ec8c9b13e2 0x1dc43cf89ee84ab 0x157a12ac2550ed6) (w 0x9547e34257978e 0x96e4f6889e84b3 0x1c3a39fc1651ee5 0x227e38d87230a26)) (q (w 0x1c0c32c8c6d04b5 0x9544f38c9f1ae6 0x27744f9878b1b46 0x279c4f687ff0fe6) (w 0x95612c89ef04aa 0x1f3212cc0330899 0x175c5b6425b8dd6 0x26761e18d6892f3))))) (q (q (q (q (w 0x233212ac25513e1 0x326c12a48cd8256 0x106e20d84d484ab 0x3c8a26ac4f11f29) (w 0x173c5d749bb8a9a 0x276e2ee8f0a93b3 0x34d239fc5d70e7d 0x1b0c6f249dd8d86)) (q (w 0x116361804493c7 0x3d9a4f2c3251b65 0x13ac7b749e78ee2 0x27ae3c98eda93d3) (w 0x29c24f6c7931739 0x18bc49249ef8b9e 0x27c62df8d64924b 0x24e24a0c77f1281))) (q (q (w 0x1b0c6db421f843e 0x27ce1c68e669273 0x3b82538c5c91bb9 0xe247c44b9d8efe) (w 0x24a62d48928975f 0x2faa4f0c00513c1 0x1e347024be18ed2 0x325e3c48e1a97d7)) (q (w 0x36c240bc765102d 0x173c7014c9b8ec2 0x34d63b88e7c9993 0x3a1a666c77b1999) (w 0x1dfc7d94d658492 0x36ce3be8e889b63 0x3e2a0c6c5b70319 0x13443364db78efe)))) (q (q (q (w 0x1d0c35f46698cd2 0xce47c0466d8d76 0x1afe3b289288d77 0x325a494c07913c1) (w 0x189c64d44cd899a 0x27862d58d348c4f 0x325e25d80311c99 0x326e506807914ed)) (q (w 0x33743c98b7d0b3d 0x34d61328c6a96fb 0x3776002800b1c6d 0x3796307861b0989) (w 0x3d612a810101e9 0x3412080c00f1c5d 0x1582701c6390266 0x2f844964e059eee))) (q (q (w 0x27f25f0cfa7072a 0x27f63ae8fa7072a 0x26e45158d531331 0xd4270dc7470f02) (w 0x308c2ad4e2f84c2 0x308e2a085a90856 0x1c8a21cc2550871 0x353218ec6eb063a)) (q (w 0x270c3c08da11e3a 0x1914326864f14b6 0x9b44fc4e3794aa 0x109452786e30d46) (w 0x2d6c670855d0eca 0x26040a78adf11be 0x1e7a733ca2d0efe 0x183473ec7c90e82)))))) (q (q (q (q (q (w 0x178471b8e671d13 0x17545268d510b4a 0x3a763cb8483165a 0x3b563d986330f91) (w 0x3cc0928e371ccd 0x1e142d28b81149a 0x292c6a8879f0f4a 0x399e73e860d0c72)) (q (w 0x36da76dc4f30f99 0x293a6dbcaf515e2 0xab413e826d1a6e 0x1bcc6324edf8556) (w 0x1a0c3628ebd0942 0x39c40908a19149e 0x259c1918edf00be 0x210c45c890d1f3a))) (q (q (w 0x11642c088e711c6 0x1d1c3c18a4914a2 0x53c4fc879f1cfe 0x293471b85b30efe) (w 0x26046a88a2d1886 0x2d6c79d8ce69c6f 0x11642a08b9d11be 0x3a745288a4d1492)) (q (w 0x1d0c3c187850b4a 0x3544516879f0f4a 0x269471b8a4b020a 0x2e72673c9811cce) (w 0x339c4fc4e37960e 0x966278825899cf 0x1b8c592869b0d3a 0x2d6c5c68a4f1ce3)))) (q (q (q (w 0x187c2a08c2111be 0x296c5258a4908b2 0x16942ef85e114a2 0x29343a187830f02) (w 0x339c65a879f0f4a 0x1612673ce67134a 0x11642db85490286 0x3c7c34a4e678ef6)) (q (w 0x36aa74ec76706a2 0x2c1c56f4dab8f1a 0x53c5894b07832e 0xc244ef887a9dbf) (w 0x31cc358487b84aa 0x2aea16ec2e105ba 0x1aba170c7710ef6 0x6624efc68308b2))) (q (q (w 0x2ada639c38f029e 0x1ec43fa4ee18fe6 0x3c2e3c687548feb 0x29045688c1b13a5) (w 0x160a78fca29132e 0xa341544f238286 0x5944744f6780ea 0x1fe45684f6f82de)) (q (w 0x50c22f8c149ee7 0x305612a8e950afe 0x3dde3bd84590b09 0x1dfc69b8e3306e5) (w 0x391e09a8e469f03 0x3e263c585530b45 0x3e2e0aa833106e5 0x95440188370229))))) (q (q (q (q (w 0x2c1468789e6822b 0x343e0968ada906f 0x2aaa7cac7ef151d 0x27527cec6530c9e) (w 0x3e767ce89cb0c9a 0x3ece3b687731485 0x2b427e3c7ef159d 0x2b1c7518fd78fe6)) (q (w 0x3f663fc8fd6958f 0x28da7edcfc71599 0x2a9a7eec7710ee6 0x3f767ee8a3f0efe) (w 0x2b0c36987f91a39 0x177c096835b0e9a 0x307c0d582aa9a3b 0xc8468e82bd1716))) (q (q (w 0xd6c1b0833704ca 0x4b41b04d1d825a 0x3bb469881889fbf 0x6cc121805706b6) (w 0x3474096829f036e 0x3d4c20e4fdf9fbe 0xd6c3a983390ae6 0x3f7c68e8d0f025a)) (q (w 0x257c119899a9a1f 0x884114895c9a3b 0x1b5466d4d1d9a3a 0x345a66dc7890d82) (w 0x16c2cd4fdf851e 0x13c2cd4fe180ae 0x19542c14fe38096 0x22c42324fe58292)))) (q (q (q (w 0xf408484fb1fcf 0x9546bc819b032e 0x42421985609fd3 0x11944568867100e) (w 0x7e41b68839008e 0x2d6c5788b9d1fd2 0x24ac32a88931086 0x279c41b8935125a)) (q (w 0xe3c0a4875b0a82 0x1d3c2ba443384aa 0x33f612a8cfc9fd3 0x204266bc25519ad) (w 0x95437a481184aa 0x200e12a88028deb 0x201a001c2550005 0x9546af480784aa))) (q (q (w 0x13ee12a84fa9abf 0x203a404c2551011 0x954437480f84aa 0x21c612a887090df) (w 0x2052435c25510d5 0x95440f481584aa 0xace12a82b2903f 0x57a6dcc2551b71)) (q (w 0x9545cb415f84aa 0x10de12a8436972f 0xc6244ec2551139 0x954737431984aa) (w 0x3e6e12a8f9a9cdf 0x3e8a195c2550655 0x148c391425584aa 0x26542e98aa69f47)))))))) (q (q (q (q (q (q (q (w 0x17442ef898a9fd7 0xa341554feb9fd6 0x10a43484fed80ea 0x17644c44fef972e) (w 0x35444bf4ff19522 0x218c1424ff38bbe 0x17fc3354ff5901e 0x3fe6407886e9fef)) (q (w 0x36606c80db0405 0x36e3cb8feb1fe1 0x3fc6546852f12e1 0x1c727fdc70f0e39) (w 0x20827fec2d3059a 0x290a410c06d1006 0x3ffe6a8879f0f02 0x400643588610505))) (q (q (w 0x21cc6dc85f11f69 0x1d40da4fb596b6 0x400e605893f14ee 0x2afa5e8c68317a1) (w 0x2c1a802c7810f06 0x1c62803c77f029e 0x1312804c6e90a6e 0x18cc7d2500b89f6)) (q (w 0x115424d500d8c76 0x2e8c4bd500f8a4a 0x103a4c9c9931b46 0x1cec35850118496) (w 0x24ac449890706e6 0x3b8c3cd5013926a 0x1e4c0bb859ca02b 0x1b8c39150178aaa)))) (q (q (q (w 0x3b6e2788edaa033 0x1f1c3e687b30c79 0x3f163b98fc4a037 0xa9280ec0831235) (w 0x2a6a80fc2ab004e 0x2afa2e1c5cd0b86 0x2d1a810c76d0ede 0x2d1e0b78fe11fc6)) (q (w 0x2b7a65dc1711975 0x9cc3514fe38b5a 0x40960a48b06a047 0x11e435e5027844a) (w 0x2302814c78f0522 0x30b2815c64b0c8e 0xdf41c08c2d850e 0x30b4518502d8f0e))) (q (q (w 0x2f543f54c2d86fa 0x1da41db8f04a05f 0x40c6213900a9e0b 0x15da7bdc7911ef5) (w 0x40ce221812b0bba 0x1dfc1c4814f06e1 0xc8450550358652 0x40de027847a9417)) (q (w 0x22be46088af08c9 0x6da81cc1710705 0x2c4a81dc1b501ca 0x51c0cb503d8c1a) (w 0x41064218198a07f 0x3ac61bf8eb10701 0x2214821c8411f59 0x411e3c487e2a08b))))) (q (q (q (q (w 0x1602824c14f1b6d 0x13ec7f3504b829e 0x4136018844c9fcf 0x413e1b9873d1739) (w 0x160a828c1230359 0x46c0d9505382aa 0x5c40da505582ca 0xc4073841ea0af)) (q (w 0x185c31488c081cf 0x2e7208ac809022a 0x24d4449814f1b02 0x295230bc92b15e2) (w 0x2e5a314ca0b0ffe 0xb243494d81878e 0x2f6456142c9858a 0x1fdc52a46298c52))) (q (q (w 0x18a63148acb1416 0x3432505c45919e1 0xdf252ac46102ba 0x1d1c1ac4ac382e2) (w 0x33c602d8f3e9597 0x282e57889071415 0x1c6a686c05b08f9 0x18a631486d30daa)) (q (w 0x6c2369c80f10c5 0x1bc0da46d5824e 0x3cc2128cfe80df 0x3cfe02a847c99ff) (w 0x412a82cc0f71cdd 0x1854704504b8c9a 0x42c5f04e098856 0x50c0a684fa97c3)))) (q (q (q (w 0xf401d904ea0b7 0xe8c0e0504f829e 0xa1440f885ea0bb 0x31f60988c7ca0bf) (w 0x4142830c1251f85 0x574404505180fe 0x29561408a54a0c7 0x419617182eb0d61)) (q (w 0x3c42833c12b0365 0x175c7c14f118bae 0x1b5612486d4a0d3 0x168a5abc42b16ad) (w 0x154109506b8ea6 0x13ec23085848427 0x37342ad506da0b6 0xccc4904dcd8862))) (q (q (w 0x36ea158c6d10562 0xac44608c1508be 0x2bc42a080031012 0x382423242b1920e) (w 0xcce27d88b1098a 0x119626284310ab5 0x26e44d18d391349 0x3edc82d8de49163)) (q (w 0x157c3b886710c96 0x2d6c2a085ab0eb6 0x283a6ddc9e7125a 0xac430a8e098f92) (w 0x157c2b0860d086a 0x50c4fd83410a82 0x281c3418741029a 0x26f41f083850f22)))))) (q (q (q (q (q (w 0xac64fb813d0292 0x373415880f317f9 0xe143c88a070d06 0x4f40a489bd07c2) (w 0x15043b8875b106e 0x2d6c3ff89f90b56 0x279c495892d15c6 0x32aa158c9f70752)) (q (w 0x27dc15886451b5a 0xac63ff89f90af2 0x8b4111905d1019 0x13ec03688390662) (w 0x413c26288491046 0x17bc26e842b086a 0x157c2b08b0118e6 0x15045ce85070eb6))) (q (q (w 0x1dc40a78fe30b56 0x373432384c480db 0x28244fd868320da 0x3f8c2a08b9d0a0e) (w 0x1fd2198caf1029e 0x32ac4de861587d2 0x1fd632285790c9e 0x1fb450887891bed)) (q (w 0xccc22d8433137a 0x19142a08b9d0a0e 0xcc450387f5141e 0x16ac571810901f2) (w 0x1b4082899f0eb6 0x224c421892d16b6 0x27ec5048933126a 0x24ac578814f1fc6)))) (q (q (q (w 0x189c3b883a913ce 0xcc450387f5141e 0x3f8c036810901f2 0x2b8c57882b1029e) (w 0x24cc449884316b6 0x279c49a892d1256 0x27ec50483a913f2 0x16ac3b8875b0ffe)) (q (w 0xac63d7892080db 0xcc600d848b0871 0x53419882390339 0x1dc441b857f0286) (w 0x24d442189fb00da 0x158426e892b15e2 0x15042d5875b0abe 0xea44f3892d16b6))) (q (q (w 0x6c24588a88667 0x10ce2c281990a0e 0x36ec338801b0339 0x15842af89351086) (w 0x279c4968b5b0a82 0xccc313c75b0b56 0xcce1d48a0913f6 0x14c15e81c70421)) (q (w 0xdf460b8d2505de 0x26f45fe83e11b26 0x4f40a7814913ee 0x17bc21946718c52) (w 0x157c2b084dd1fc6 0x8fc33844338a82 0x38222f7c149137a 0x267c1c28cd50e82))))) (q (q (q (q (w 0x27dc4de85ef07c2 0x10cc09e814f0292 0x157c306833313f2 0x16ac2a087710eb6) (w 0x1b45028a0913f6 0x24b45ad89351086 0xea44f3892b15e2 0x17bc3ff89f88667)) (q (w 0x4144cf806d140a 0x3c1c74743338666 0x2bc41998fe31956 0xea450289e71256) (w 0x1b63b8857900da 0xcce1e082b3112d 0x416c21c84550989 0xe1620b814d0286))) (q (q (w 0xf061da825f0695 0xf843f98fcf1421 0x305450387ff13f2 0x183c2b084dd086a) (w 0x283c4958af10ee2 0x16ac3ad855f0c3a 0x279c4968b5b0a82 0x26f40a789f7029a)) (q (w 0x42c31388370292 0xea44fd8a0913ea 0x19ec0ce45ef80da 0x50c0a685ef0662) (w 0x137431388370afe 0x2824085855f0ac2 0x2d6c57889f513f6 0x24d4496892b1086)))) (q (q (q (w 0x1d6c03683a913ce 0x1b62d585410ee2 0x402a198c12517f9 0x28b22f7c42d08aa) (w 0x2482198c9a50662 0x264c4cc46718742 0xe02406c9970feb 0xcc44c0482387c6)) (q (w 0x2b4469c8a408663 0x212631488dc9073 0xe041ec83df0579 0xcd45f348978c52) (w 0x1b4436789209153 0xcc61988a1491bb 0x264e37e86871f2d 0x106a580c78d1045))) (q (q (w 0x106e22a845910da 0x115420d886d0561 0x305e3148e828563 0x1a8a5eac62917a9) (w 0x22a45164c738dc6 0x137421c48a9942a 0x22f226ec55f0ac2 0x2ba1d0c5f10742)) (q (w 0x2cec52740af85d2 0x19c41a742e994b2 0x106c2f7832d0562 0x379412a85610a82) (w 0x11542a0860f0c36 0x18cc3328ab08563 0xeb40f88215067e 0x1ec42078df9038e))))))) (q (q (q (q (q (q (w 0x2adc4d789cd149e 0x22c44d0432d8c52 0x28ac5fe8a428837 0x290c1248cf88be3) (w 0x19c631489991372 0x17be213845b0bdd 0x274a458c7b31b21 0xf8c6b448bd8c9e)) (q (w 0x28e45278ab18f1a 0x28b46d589c29a4b 0x382637e90469b77 0x1e2434386fd0d71) (w 0x1e341f187e49d07 0x416e0b688cea09f 0x28ac5098ab11429 0x41be3a4869aa0bb))) (q (q (w 0x270a838c7430d35 0x306e4c08a5b1836 0x41ce00f85ef1fcd 0x1a6a83ac6ef04ed) (w 0x18a457050778d0e 0xaf631482bc95c3 0x2c9a059c6290165 0x18a45da4b278c52)) (q (w 0x1a163148684976b 0x33ea631c62918c5 0x18a45a24cfb8c52 0x33e63148cf8968b) (w 0x33a25dfc629177d 0x18a46a64ce98c52 0x28c63148a309a9b 0x221f6c62907d9)))) (q (q (q (w 0x18a46ab40098c52 0x2ee63148bb89aaf 0x3a006c6290019 0x18a46e4400f8c52) (w 0x2fae3148bea9b93 0x387a714c6291c51 0x18a47164e1f8c52 0x383e3148e0e9c5b)) (q (w 0x37e2750c6291d41 0x18a47514df98c52 0x368e3148da29d47 0x37d2399c6290e65) (w 0x18a45c14df58c52 0x40631481009707 0x40b2603c629180d 0x18a4817502d8c52))) (q (q (w 0x31be3148c6ea05f 0x288a314c6291859 0x26fc50a8a2b0c2a 0x270c19a8b6a8c2b) (w 0x306e60d8a2c96d7 0x21ba48fc009123d 0x18545144c2d878e 0x41ee08c88c8a0f3)) (q (w 0x41f6004800f11e9 0x23e283fc00f119d 0x4206004800f001a 0x265a036c06d12f5) (w 0x41b426250838ff2 0x156c6cf80f90862 0x1d6c2a08e7b0abe 0x29026cfc5ab0ee2))))) (q (q (q (q (w 0x36b63fc8ded1b5a 0x2572718c6fd1c61 0x361e6c38245047e 0x36b2836c6770335) (w 0x1fe44e950858c8a 0x42168428f72a10f 0x10c4457803d20d9 0x2e342ad8d9f173a)) (q (w 0x24ac4218b5b15e2 0x53c4f38935125a 0xd8c4b49083071e 0x15043258647210a) (w 0x1c82457c5ab0eb6 0x1fe4514506d8de6 0x3e9a844c10b210b 0x26045efc10b17be))) (q (q (w 0x2662845c75b142a 0x42363ad8a2b17be 0x3a3c3fc8f0f13a5 0xe2c6d848af915e) (w 0x3c3c4df508f8652 0x141c280849aa123 0x3dcc4578deca127 0x4256570840a915f)) (q (w 0x425e190808917e6 0x104c1898ae10819 0x426e59b8f76a133 0x5b4516828d1151) (w 0x193c45748a9945a 0x3aae1368eaa915f 0x3cc3fc8f011569 0xe3c6d6509d80da)))) (q (q (q (w 0x1fe453c89970c4e 0x22bc7b98645213a 0x36b67808ab6915f 0xc846d2509d81e6) (w 0x42268449082a13f 0x247a850c6e715c1 0x422248fc00f001a 0x1b9c34e5089915e)) (q (w 0x3f5461b897ea147 0x1b43b8875b12fa 0x428e13490a29fab 0xe3c852cc371425) (w 0x24b44f38fd51f4e 0x4234844855f16b6 0x1d6c2a0806d115e 0x1a6a457c5ab0ee2))) (q (q (w 0x1f9c3a185650e26 0x26f27eac3e91bee 0x10943228fd50c9e 0x27d4088899f0492) (w 0x2ea432790869fab 0x22be4578e8f0642 0x421e13486e70d45 0x422649a8893161d)) (q (w 0x22be6f688af1ee5 0x429e0b483f50c51 0x42a63c68bd51a91 0x2d6412088a7042d) (w 0x1e347a0816907ea 0x35dc62f89c0842f 0x37cc6d842419346 0x16146cf90730c2a)))))) (q (q (q (q (q (w 0x24ac5ad8af10ab6 0x53c1c789e7125a 0x1dc43ad85410482 0x1ec482789690b56) (w 0x203407c810501e6 0x2d6c23246158f7a 0x3f14847892d04aa 0x1854085897f08cb)) (q (w 0x25a42d5875b0a82 0x2e8a30ac7b1209e 0x1ef4406838f1aee 0x157c5ad892d13ce) (w 0x192c3238615114f 0x16ac3ad85410c9e 0x185632288af00da 0x2c9c62fcb830811))) (q (q (w 0x99419b823f1b3f 0x4141b0835b1372 0xc846ff4df381e6 0x189c1c78a4320e7) (w 0x29f42bc8f9d1be6 0x150430a8999211a 0x185603685ab0ee2 0x3c044e68ecd135d)) (q (w 0x3b3468d8a209d9b 0x3cc3fa81050216 0x229c32787b100da 0x16ac3ad85410c9e) (w 0x1fd6457861500da 0x2d6c1c7892d13cd 0x4274635855f1486 0x266455b908d04da)))) (q (q (q (w 0x150403686150fea 0x18562d587710eb6 0x131412a8d2713e9 0x281c595843108c2) (w 0x241c3c486f30ab6 0x24ac6b487e716b6 0x279c12183e9125a 0x1d6c2a083a9137a)) (q (w 0x29cc32285ab0ee2 0x3cc323864b0c9e 0x2ed419b8b828feb 0x902453c36106b6) (w 0x229c848811108ca 0x1d6c2a080f30fea 0x413c30a8a730b56 0x193c32288af0f62))) (q (q (w 0x2e8a120c6470c96 0x279c1d484659b46 0x9042af8b5b125a 0x22bc2d5875b0a82) (w 0x2400788be8483 0x3cc6938fd48feb 0x24b45ad855f0ab6 0x28144de89e70486)) (q (w 0x16ac3ad85410752 0x90c5bd4bb58c9e 0x2ed2766d09916f7 0x904457861508ca) (w 0x90c5c58a108483 0x3f562bc8f9d176b 0x104c20683d91705 0x18541208fd4a13b))))) (q (q (q (q (w 0x359c218902a8483 0x279c6d8892d1012 0xc9c136838f149e 0x2ff41ad8361145a) (w 0x2914079810901f2 0x16ac845898113f2 0x36ea30ac5410ee2 0x29143228627071e)) (q (w 0x296c4c086150c9e 0x353230ac8af0482 0xfdc77c46279cb2 0x36845c086269b63) (w 0x3f5652d8e598f62 0x232413e826f0551 0x4f40b0816706e6 0x293c5248089035a))) (q (q (w 0x156c2628431084e 0x423c4498b5b04aa 0xe2c1948935125a 0x8ec10b8a2d1f8a) (w 0x3f5450a8111134a 0x1dc43ad854101e6 0x296c4fc8a450b56 0x293c3418692884f)) (q (w 0x2b2c68d86db04ba 0x189c52887b116ee 0x3f1450a8da1168a 0x2d6c480892d1b76) (w 0x1504213855f11ae 0x296c3d885ab0eb6 0x192c32384279386 0x90445786450c9e)))) (q (q (q (w 0xcdc1fc42418c2a 0x3c746a646158e8e 0xd843a3861504ca 0x25fa457cbfd06b6) (w 0x1fea522ca130216 0xcec1d6837f0412 0x1fee3c68629057a 0x41fa120c7ff0481)) (q (w 0xaf278ec009001a 0x2b74467507f87de 0xcd45ac817902e6 0x42b62128c72a157) (w 0x1a52857c45b0b09 0xa2415450b18d06 0x25d4088897ca167 0x42c4c650b598b6))) (q (q (w 0x1bcc3f350b79442 0x42be0ae90aea173 0x26da120c66f0481 0x1f22855c9d32156) (w 0x20445f50bb8c1a 0x2f9e1468be6917f 0xaf25d9c16d1765 0x3eb285ec30d062e)) (q (w 0x8ec4e150bf8292 0x85c4e14b7b96f6 0x85e5bd8e8713f2 0x270c46483f51765) (w 0x45c0918e8713f2 0x2692091c21716f6 0x48e091899f1d9a 0x85e0a4821b1f6d)))))))))) (q (q (q (q (q (q (w 0x1b62766c771072a 0x426451650c18626 0x27dc55889f8a187 0x9b46354ab1941e) (w 0xfc41f582bca18b 0x431e3418f9e87e3 0x28b2855d0ab1481 0x106a864c8a717fa)) (q (w 0x278409e87c903d2 0x42ac3d890c901e6 0x41409e89e08837 0x420e8418a591072) (w 0x28b2855c80d1301 0x278409e846516d6 0x1b420d9083020a 0x28a220dc7f92156))) (q (q (w 0x106c509908b1d72 0x1fe42d587710a82 0x284c61b908a8837 0x5244f080f32192) (w 0x1dc42a090ab0836 0x1ffc3fc806d0b56 0x426461f89e08837 0x29625b5d0c901e6)) (q (w 0xcd45b550839d46 0x42648454b6ba186 0x1dc42a090ab16d6 0x1fe420d806d0b56) (w 0x394864441b8ffe 0x8fc68b828d0306 0x29644db83351a72 0x1b42bc8b351482)))) (q (q (q (w 0x60e30f861d0c1a 0x60c5098c371429 0x420a0c1c41b00da 0x60c30e860d166a) (w 0x60e12087ff0836 0x102c18583130ff5 0x265c3d8841b87c6 0x2f7a3fdc57912fe)) (q (w 0x1fec84c4b6b8eb6 0x150484587f916d6 0xd0403685ab0ee2 0x2dae20d8e868ff7) (w 0x26044cb8bdf8f62 0xfb44d84e8792fe 0x2d4e5a9823f1346 0x2d4c51683ed14a1))) (q (q (w 0x67402f801b182a 0x16ac0a681490432 0x317a5a9c5410ee2 0x2ec66bb8bb10676) (w 0x31e452880211829 0x30fc5aa8327051e 0x2d4c8618bb11386 0x5240a68a730ac2)) (q (w 0x206c5ad8af1027a 0x24b449588371086 0x42c7d38395126a 0x1d6c2a085791d0e) (w 0x183c03685ab0ee2 0x1fec30d861f0c3a 0x1b63ff82410306 0x20da0c1c7f92155))))) (q (q (q (q (w 0x60c3fdc14f071e 0x1b6120806d0ffe 0x27e441b813d1a71 0x60e1d489f513ee) (w 0xcc48648f0d1341 0x119460d4b538316 0x424450a4b558316 0x2d560c58f1f16aa)) (q (w 0x28525d8c8a72149 0x2ec460aca2d17fa 0x60c4f08bb181e6 0x2ec65d881829837) (w 0x119441cc8391451 0x285483d8c14987f 0x201c0098c3f1152 0x24b44f38399112a))) (q (q (w 0x54c5d8855f16b6 0x306c09e8b5502b2 0x16ac3ad85410ff2 0x54e0c1818b14e6) (w 0xcc45a98bab2131 0x183430e861f0316 0x268a0a9c18302a6 0x33e48614159986e)) (q (w 0x5660ac82490307 0x201c21c885f218d 0x81c28a899c8663 0xcc401a80a70902) (w 0xfb425c8a5108a6 0x13642978a490112 0x91c33f89670a46 0x1094539821916f6)))) (q (q (q (w 0xcc6516878d134a 0x19743328bc31b1d 0x28b452c81231386 0x22425c4123934a) (w 0x109422984851492 0x302c49b43998a46 0x145c3f048958362 0x259a454c4810a2a)) (q (w 0x148c29d867f0452 0x2241f688a90972 0x3d0409188950bc6 0x26943d8878d0662) (w 0x10940ac8a59145a 0x2d6c48688ed0ab6 0x44408980ff10b2 0x237c4718af101e6))) (q (q (w 0x27841d487f911ce 0x15e42ac883715be 0x1dc43ad87970a82 0x22fc2f141238b56) (w 0x9240d681b1009a 0x157c61980f3133e 0x24b41be833d16b6 0x279c3c683e31046)) (q (w 0x15641d489f713f2 0x1d6c3cb85410af2 0x30dc52042298b56 0x1a6422843318ff2) (w 0xab439184f30066 0x14bc51980890972 0x3ae429189650642 0x864126867f0662)))))) (q (q (q (w 0x23bc2bf84530306 0x30cc4688b5b15e2 0x1dc42a0855902b2 0x146c33341838b56) (w 0x18a2198cd69193e 0x18cc6c7462997aa 0x292458885370ccf 0x2bc46198ad5134a)) (q (w 0x150447788ed16b6 0x199e5e186669047 0x363a44ac6eb1622 0x36ec4b3865d0a72) (w 0x269411082331386 0x144c411867f112a 0x29445fa871b0a46 0x18a418b86eb14c6))) (w 0x1fe40c18a59145a 0x16ac091813d0452 0x247 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(17,124521868339641412000743429),(21,53198824209243672341971077),(34,13208413748962577801223),(36,130868802688602808906743815),(54,631395363865813796518007332949),(55,7969714099905612619911),(57,5030552625516973389041000359534712),(62,614083549412826601206813065336),(82,1067447680156934276),(87,9961593115210722435078),(88,435807185773826451725500874887),(89,4422080338314117699579800034803847),(104,62870636653085369849487502),(108,86441664369572614550757395),(109,1121515609998917656),(113,130869245464505973024653331),(115,896324638145159302),(122,14942159953224739758086),(128,981897982156251301),(138,144295177574126863061208438789530416365572),(145,347113438199205701231886218998477144637493),(169,347113438300659842233868610060427746263092),(172,77076142204837515734990876),(175,212945636025492529259076435972),(194,963870386419859607),(195,954848893111279751),(196,7896021713497137275014),(198,8701411239907704825711267949256729),(228,75566055071195379098968221),(229,9224371956933029240979),(235,160630060596891669320068071977207424327702),(265,67102725513416617487417479),(267,164716274055689075976741786635465931300884),(271,26296534901074886576562205),(288,38085627907365398196707413),(298,15089819494550180372486),(299,93393799624234754296659988),(300,995412079304810661),(301,16980345005),(305,1315106069726666756),(321,1324087980348203014),(322,1324114368627269638),(329,1108012517094252719),(332,1035925232349929606),(336,7121298989301028356233),(344,11402830889341544271521722002236221763822871998562114605059441701041905670),(345,1806001728584532012),(348,1071976571437711533),(350,12483674284),(355,37480722203628425615786021),(356,107598678058756990325727277),(360,6383316631413488566420),(365,108203214755541699464142895),(366,59489240650537402473218025833338626086),(367,86441664311034065799340054),(368,136354877857879),(370,93696104703966975552249871),(372,9408830375071331418176),(374,126941269622481847775969294),(377,9408965512751396298927),(379,113260906135695),(391,9150454357554480742416),(396,14647012062339038109700),(398,139102180974737),(405,3434472669205577010997255577311419462680887300),(406,2821354639031923669809148285920616430732296220),(408,77078356160939276384059550),(409,307041168638452088749129302044),(419,69288118900981029514072215501398286389),(421,11363464596172608667668),(426,136905774579798),(438,11437260579666835849238),(442,6715326459403781218327),(446,104465886920854),(450,17614299407966004495187798652459606020),(460,58034675030094392188248128),(464,15053110685878018875453),(468,1376313),(480,93091014645394101443600404),(502,1148544910854791304),(504,105015642783903),(505,1148557005482770607),(508,631425893670432554441829171358),(525,631424985795345613414399746200),(526,108311694327940),(527,109411205955716),(528,116008275722372),(529,124804368744580),(531,1551051625018110930908884158005653994440117191719139147806),(537,2096708343687157076980366556645598685327418915267044098068),(539,25390246441303524251942918),(540,247610980104290664207699984388),(550,954875284611965060),(551,1026932878649892996),(552,1026937276964839556),(561,12027664488512367419398),(562,140204712665257),(563,15053002578593220976646),(573,963883583378350214),(574,1035941177416278150),(575,1035945575462789254),(576,1035945575865442438),(610,15053020595190753755202),(612,112709740839044),(614,140203236368577),(615,113809252466820),(617,120406322233476),(618,125359158239381),(622,3791284591385592259339281184908107224923029508),(627,126035128835749417312296977),(637,1842008532686258180),(641,108203214755541699263078479),(661,9371972920119111884869),(664,24483625863555102776827908),(677,14757800630218742456338),(686,12544200349672429617172),(689,63140865368410444705342629295335899156),(690,1148524019664027807),(704,12617996333166656798742),(707,10367493556174091501590),(717,999917878962077846),(720,9408812373322373521543),(737,1117009261793714201),(759,2150158273491421285300415744196626),(760,1143995677668720692),(765,1270082716897075218),(766,126035018123768025208995866),(778,631425892784853725417055871134),(779,7646760601025529179849719768604697),(787,9408965512753543741599),(788,1148518521837527190),(790,65289410733093407115231364),(799,138553297895580),(801,3088737),(804,14610393321811133169730),(816,7969961827575153287318),(819,9335047910077265846336),(820,139652943757470),(822,130857387475110),(824,9371815253445391384600),(834,1040435979809554582),(836,15436906723),(843,107598678058756989990314020),(848,1130533264211607716),(861,1031423831812808851),(863,31133566489239492302766102),(869,37480722203628425615786028),(873,1328598175166021636),(874,7969952812676565639318),(875,972891882211819653),(876,140204578291884),(880,1639378441399271468),(888,1135037413527748780),(890,314470321470415540720478142508),(893,1648386740299874350),(903,1144045712428351662),(914,11437508280944943357974),(919,102763085514801162939441172),(921,140203236270257),(927,1040449724912705683),(939,138553766912117),(980,102763306875727848363696148),(983,14905536733288342437946),(989,9076816018191502762162),(997,16711483518),(1011,140203706269886),(1012,8486322015906839584791),(1018,981897982156013702),(1021,36573843389496063554936857),(1025,1751936540138848260),(1026,106113543676049),(1027,1769950938648330244),(1028,1787965337157812228),(1029,38387674831768577091616788),(1030,869278299422949400),(1031,1823994134176776196),(1032,3166850113202627131669033295454382120826470417),(1033,9924825742699498405954),(1034,1751958533056086060),(1035,1032474637598514425730978979908),(1036,3514653),(1037,3547445),(1038,124825944559043676800860182),(1039,1769972931565568044),(1040,21763099804354644795244548),(1044,767558489734897463723427094553),(1045,3318031),(1046,3350799),(1047,3481873),(1048,3547409),(1049,128452426897000134244352014),(1050,262470492148165809933201719312),(1051,36573843389496063554945046),(1052,76169447754543311553478708),(1056,3514649),(1057,3547417),(1060,9335183005420965167254),(1062,3416349),(1064,9371635122109512581172),(1065,3547421),(1066,7859258841835083341957),(1067,3514655),(1068,3547423),(1070,3219749),(1072,3252519),(1074,3350823),(1075,14499618272979467206722),(1076,14794766178158820032578),(1077,1783483730447679532),(1078,14942340130748496445506),(1079,1819512527466643500),(1080,1842030525603495980),(1081,126035018231867610875183154),(1082,130568490055422470280331314),(1085,143615855595693014157250052100),(1086,14757962780698666025018),(1088,2531609),(1089,3449141),(1091,8449581680390435315848),(1092,84931318742799567664070676),(1094,3449143),(1097,3547447),(1099,9076667379610442629270),(1100,3187007),(1102,311992928795602618697247981598),(1103,1144044063160664238),(1106,14499708363666732302394),(1107,1148524019999645844),(1108,77078245480481431196590214),(1109,9076798001594171465878),(1111,77078356052838589461242004),(1112,9372085538152712339582),(1115,3449161),(1116,3481929),(1117,3514697),(1118,1134993975838236759),(1120,14610298737421724516418),(1121,1026900988382969956),(1122,900800198816596040),(1123,954843394345042004),(1124,864771401797632064),(1125,1040453574143418569),(1126,623987674226953477861527462021),(1127,1134987379439861884),(1129,2941269),(1130,3449173),(1132,3514709),(1134,15237542093418975084594),(1136,108203214782563847118823462),(1138,17282053251296826546188019068156821526),(1140,1143994578694602878),(1141,963850593599782998),(1145,3514721),(1146,819735405523927094),(1148,1035908187637710950),(1150,3514711),(1151,3449189),(1152,3481957),(1155,3383655),(1157,3449191),(1158,3481959),(1165,684627416702812184),(1167,981897982156111924),(1168,124826092412252981700476978),(1169,4685864854623749578781),(1170,1139531116745236680),(1171,569517707998579924663146971289),(1172,8523422693281852891271),(1175,102763306749625409194074141),(1176,3088743),(1179,7084373967159050666048),(1180,36573991003988746660413476),(1181,1117012568181407864),(1182,887309742174822532),(1183,9150409303414520447096),(1184,93694961046367352297766943),(1186,3416445),(1187,1040455772025577638),(1188,125908041703600),(1189,3383679),(1190,1040435979809603759),(1204,1491011),(1212,8523364151435908554902),(1217,62871706577752443885592712),(1218,1040455772025577641),(1225,140203236565190),(1235,103669742742809814099181590),(1245,1121518367436087446),(1250,711649014467035166),(1259,2576121061911433025961610363322393),(1260,1031445275377049801),(1261,1031441426146336915),(1262,13208413748962578186278),(1263,886400735498763035597402202185),(1264,36573474445607390108893204),(1265,13208413752811003355174),(1266,140200685854865),(1267,13872496536164938457144),(1268,1139529467276435661),(1269,7969961830873688367239),(1270,968374537145360519),(1271,1031442526463713481),(1272,3136252768093556908040),(1273,93696104744499372198453273),(1278,2454463747326441678224943078383636),(1285,1022574139598789428403421913126),(1292,1031423831812767891),(1303,7563957791726800871560),(1304,1148518522240204950),(1314,6715425574331791884309),(1315,125358553636981),(1322,7261949424761318277199185171636231),(1326,12147122197),(1327,8486403092793753395252),(1329,140203572125872),(1330,140201625723056),(1331,869295345141883030),(1332,129756399526064),(1333,824258248953766021),(1334,15839387824),(1335,9371972920119112179817),(1336,12101532526851450413073),(1337,67),(1339,1116972980930379896),(1341,1144052852139696193),(1343,139654889152577),(1356,981901280825409620),(1362,981902380337037398),(1368,9408839369076446330934),(1377,968378385771577497),(1379,1135013219707879545),(1381,16577372324),(1385,116561655308377),(1386,12618036868861838114889),(1387,12618036865563303231567),(1388,9335169515514951041052),(1389,99517144924293),(1390,99517144998021),(1391,103367511432038939215175702),(1392,140200686117036),(1393,3416421),(1394,1906764406486890619787100750528520),(1395,3210048751587784073224),(1396,108313439240333),(1397,1540278906014392345),(1398,11363577188362450542617),(1399,9408812373322977894598),(1400,3383639),(1401,2810185),(1402,3383607),(1403,19607897943394122334570776875350802452),(1404,2393542236369772647757286555721750),(1405,30225580658762184805892100),(1406,16711680168),(1407,130857387319462),(1408,1148524020133937302),(1409,140203706269907),(1410,12618117933655130808342),(1411,19608019702233996569353263451172159508),(1412,84931392682915844300881942),(1413,56830784658964547859598668365763633174),(1414,93696104730989123407880214),(1415,93694961032856553415680031),(1416,140204713017564),(1417,287233222348656069942127542292),(1418,9408839395470833500310),(1419,1148536116774953113),(1420,103366367693365725098336287),(1421,7969952822025367494789),(1422,762606125262424593148619759641),(1423,11363568183911840456729),(1424,1067452076055625780),(1425,1067469668241670228),(1426,139104932896988),(1427,106115691282591),(1428,7969862721992052097160),(1429,108203214782563847118823494),(1430,8006751685094735937600),(1431,1121515614495211592),(1432,977365239832674376),(1433,977347095474798616),(1434,17114833116),(1435,2810197),(1436,2531613),(1437,140204712960220),(1438,77076142159802075190575246),(1439,12654889823513166348320),(1440,103669669072943054303297556),(1441,36573474423088291454156820),(1442,1148544913472061599),(1443,67103352950436192794558599),(1444,9408965514402811355295),(1445,2941271),(1446,1130524467044843668),(1447,36572293687334791633207316),(1448,139104999874717),(1451,881448370657337257603008897060),(1452,1148518522240098454),(1453,3416405),(1454,12581102847218328141856),(1455,8449581680389965529224),(1456,139103590695108),(1457,8006751703236677795904),(1458,11363739315200122454036),(1459,19275672069133640936976286897315938316),(1460,968378385771675798),(1461,77078245336345900074999960),(1462,8523368657784919367830),(1463,2793757),(1464,19275672131039408277628379748389519372),(1465,9335025395928628043977),(1466,990910129817165977),(1467,17114833132),(1468,8006706667240404090934),(1469,5940558740992907526172),(1470,65289927250955013417255044),(1471,12986917703841495646235),(1472,16577372308),(1473,106115355779241),(1474,8006697660043565269044),(1475,7822288786995836600404),(1476,7969952819276588228756),(1477,12953395360),(1478,102762421323925919114084425),(1479,16711876791),(1480,9150274193224595308596),(1481,16980418780),(1482,16980476083),(1483,262470492037476332793191841836),(1484,140203773083820),(1485,972887478728573000),(1486,103366404595866019574505497),(1487,12147990675),(1488,14295670931),(1489,12953567401),(1490,968384434159108228),(1491,99517413531796),(1492,1148524019664019609),(1494,3088693),(1495,84628017489329076144701465),(1497,855784545856987271),(1498,1144020418895749246),(1499,139654620700759),(1500,139102986313902),(1501,9335025395928627650708),(1502,972890232944377992),(1503,105015844151461),(1504,3416373),(1505,16980222109),(1506,99437395542479395497361416),(1507,2793781),(1508,103065206019002957306298388),(1509,1785062519713513864012229450694676),(1510,977365239832690760),(1511,103065206253218178899132484),(1512,19275915564526236647572706930163220500),(1513,855784546259771542),(1514,140200551833772),(1515,17114800344),(1516,2089209),(1517,106114214822024),(1518,16980344941),(1519,77078356016810342332309656),(1520,2454463747326441790823180771172377),(1521,139104194699472),(1522,7969961814377993674887),(1523,9408663734191557623943),(1524,1107986124788383795),(1525,140204712902839),(1526,1040442026653720711),(1527,1144045712428294318),(1528,95119098544264),(1529,869294245496037512),(1530,139102180974761),(1531,36572293687334791498874900),(1532,130853696282789),(1533,130853494923400),(1534,12282405012),(1535,12618117933655130685462),(1536,106114214838408),(1537,106114684526745),(1538,3121509),(1539,9408974511706863960236),(1540,2039897),(1541,7969754636151019479173),(1542,1031448573777617060),(1543,93091568128783305247465492),(1544,136905708183753),(1545,1148557009711120606),(1547,1148557009173799084),(1548,93091568025198314727579684),(1550,2040039),(1551,12953444519),(1552,12618144951954360123462),(1553,2353017036080536666313911580565512),(1554,1139531116677685405),(1555,93696104730989123407880230),(1556,107598678076773038304157764),(1557,2810167),(1558,122105418783589787358388268),(1559,100617461932165),(1560,9335160511064878760114),(1561,12544182333624451244061),(1562,93093376058319117262143508),(1563,140200686051497),(1564,8412616123095850721344),(1565,105565331103798),(1566,103366625961301253502320695),(1568,693273020434010430175254290440),(1569,16711868629),(1570,11474298200596664598550),(1571,93694961032856003525468185),(1572,19275672138467955724196192034754838548),(1573,103669742715787666243502102),(1574,232759326963731764562383650841),(1575,16711483446),(1576,990878240020201493),(1577,15973351533),(1578,106114684543133),(1579,139650191564854),(1580,2089338281477209058700046337982537),(1581,810733700538114069),(1582,139650862661757),(1584,15973843025),(1585,1135037963283333292),(1586,15973351505),(1587,8412616116498780954676),(1588,8412616116501197168692),(1589,12282405028),(1590,17114833101),(1591,1040433780048076967),(1592,11363577185613537116185),(1593,139103590449316),(1594,9408830389920510238877),(1595,864791196093325337),(1596,93090424309049696622772249),(1597,314463369482712331315556114457),(1598,8449599696438547423365),(1599,99437395542479395497345032),(1600,756683907134595081),(1601,1139536614974136484),(1602,93696436745360301518741529),(1603,12886278271),(1604,105563585519641),(1605,3136252768093556908054),(1606,102762974708232082421948436),(1607,215427259092119380839597547540),(1608,1785067471473744751977227037753366),(1609,9076798003793396162710),(1610,19275672138467955724088101795205906440),(1611,68916741666347340694462600),(1612,869299193499607185),(1613,9150490364358582894712),(1614,1126004372998119578),(1615,1148557009711120574),(1616,1540300897388240966),(1617,17047027777),(1618,1031448573777313925),(1619,103367511405016790554009622),(1620,693273020434118520414937350149),(1621,139652339400799),(1622,9224480046622218576019),(1623,9297978755151536250903),(1624,9298185943824139755625),(1625,16711753881),(1626,16711868569),(1627,157908964938879235701076567981177285410836),(1628,129757876101284),(1629,8191327264458348617881),(1630,1785067471473744778998824801976342),(1631,139650862653504),(1632,93998262389909286474366996),(1633,972895731307806868),(1634,140203236155558),(1635,107598678076773038303895588),(1636,77078171553884201188122744),(1637,15973589168),(1638,1022571721747150195846537592854),(1639,841837009925958029095454613524),(1640,7822122132367738052740),(1641,9076770979996407218326),(1642,102763306749625409193877524),(1643,2150128559605231334346751075393563),(1644,1866199586675050474065357273464840),(1645,77077544414117043620905126),(1646,972895730301067411),(1647,9150553435095270719608),(1648,2393611563733162676467502080507924),(1649,12148162581),(1650,102762421305909871135719444),(1651,1139547607808778304),(1652,12953313425),(1653,125356876406952),(1654,7969898751339095335045),(1655,1107994922022486151),(1656,9076770979996205637767),(1657,103669226351078687398985736),(1658,287228385649131817761157406740),(1659,21103725755664602793293956060455157782),(1660,12953510048),(1661,12953321631),(1662,389300641935207681905832873525591345864708),(1663,972894623742074901),(1664,9408879935012627415209),(1665,16845807764),(1666,139102986346644),(1667,139102986346517),(1668,841875697950393032850553847876),(1669,963870386419851397),(1670,1035941177416278183),(1671,959372835650085017),(1672,13909268418326325411862),(1673,93998336402091954316001318),(1674,9224227823600260079773),(1675,1148524020133937318),(1676,12147826821),(1677,16980590821),(1678,86871888756769),(1679,12148047893),(1680,139104060088484),(1681,56497220306621171344277607955120693330),(1682,77078356079876674463203382),(1683,1139516820744831124),(1684,7969952822025031950489),(1685,15235195044),(1686,99139185693987379016704008),(1687,124806717800596),(1688,968391031027835033),(1689,53199119357155448965939336),(1690,100617462063273),(1691,13208332683068834390054),(1692,1148524020133961878),(1693,71939277558301698171330705),(1694,130870499888153826834022420),(1695,9150485846462082768921),(1696,1906761930002459846718472539512863),(1697,7969952822021810364549),(1698,846786653983331405525146026057),(1699,869295344537821334),(1700,1148553159809417388),(1701,12953428128),(1702,9408947485157673500831),(1703,9298185943824139460677),(1704,2039991),(1705,99517748977817),(1706,1148544913941913769),(1707,106115154313361),(1708,1117009263874220057),(1709,12148162693),(1710,1139516820744896672),(1711,262468981064678267941168398340),(1712,102762421323924269040902169),(1713,1866199586675050582155596822380552),(1714,1148524020133765273),(1715,1032496700494722392713417367620),(1716,1148557009710989502),(1717,1139536064815734952),(1718,9261373529272213880982),(1719,9408965480315199152285),(1720,12544308437712955416644),(1721,1148557008100319422),(1722,8458066897759923977738387414466597),(1723,869299739899117598),(1724,693273021504043187489376247827),(1725,77078171589914098054824056),(1726,77078356169944825700270200),(1727,157906306158329487247986210662206088093716),(1728,17614096554156082120668585983862038572),(1729,16980345019),(1730,1148557007630377119),(1731,725166955476254736),(1732,9408812373322977894601),(1733,9408979024651333779576),(1734,9150589481488032718968),(1735,981897982156210240),(1736,1144034165945630846),(1737,869295345208918175),(1738,869283249304879120),(1739,76774722469722402436710526),(1740,767558489956262898957153460249),(1741,106114684551231),(1742,990910129817329812),(1743,7121280976551920533663),(1744,17114833069),(1745,140204712665279),(1746,1148524019664019613),(1747,76773910781469505353924624),(1748,129757741736132),(1749,1148557008100057247),(1750,9371761233895671971940),(1751,9298127387684947132540),(1752,140202632143007),(1753,8376892688969619483514553105850423),(1754,20106967047813608386982015733418360868),(1755,1022566885453503851782761398294),(1756,462803294968600701273900144005811613515780),(1758,113944505377854945593819144),(1759,20106967047813607907177487843408920584),(1760,1148557007630295199),(1761,9298163434072474353694),(1762,140203236393136),(1763,107598678076773038438522948),(1764,1139521219596640401),(1765,16980345011),(1766,59157542118927522824365464420080042061),(1767,140203236507838),(1768,1071983720075550921),(1769,1148544913740849353),(1770,990910129817288852),(1771,905332389907144840),(1772,7221164292122016912313637610954820),(1773,108312969494662),(1774,8154415732221512163463),(1775,1139546510713069736),(1776,1026937276964839589),(1777,1040449725718405270),(1778,15053020596840490975298),(1779,968378385771700374),(1780,76170185763930494244798588),(1781,65893578449967793822720146),(1782,16913006713),(1783,623997346740324037168890609694),(1784,1144020420103487504),(1785,5152209938892817497669212561416213),(1786,8043748802220925706372),(1787,9408947485158948462749),(1788,12953534641),(1789,972888033719287889),(1790,106115154444463),(1791,106115154444447),(1792,7969961829224622252167),(1793,139102516584605),(1794,4650168178185767948605416452004964240816775205),(1795,9076798001594171441302),(1796,140204511649982),(1797,9335169515514481582200),(1798,129660762420795607546511374),(1799,1148553159809441964),(1800,1148548761762930847),(1801,812120101569158100485777981445),(1802,117110270763165),(1803,9335183041156771053688),(1804,106115624067217),(1805,9187591007088039657496),(1806,12987503175092125958176),(1807,1139545961158901958),(1808,12987449131896866013216),(1809,1117012568382709880),(1810,68916741670855888258367620),(1811,16980418747),(1812,1148557008100319391),(1813,16980590765),(1814,139104999653550),(1815,762606126775057607192802918405),(1816,1148553160413659334),(1817,2941239),(1818,9408947485157740609695),(1819,84930285846742924660236313),(1820,1067469673342738564),(1821,106114684526737),(1822,74357461274957479163379847),(1823,15348114458274760884256),(1824,126034796825896133218549828),(1825,12953321617),(1826,881448370804924729788667142221),(1827,959376134184804486),(1828,968391031363379333),(1829,7969930301278451204229),(1830,68916741666347340694356100),(1831,7969952822025031950483),(1832,108207678930658481849278502),(1833,8117490718327281189009),(1834,1148555360443285679),(1835,140204712829133),(1836,9408979010355534749844),(1837,117110136520861),(1838,7895918079571503816727),(1839,102763306749625409193877529),(1840,886400735277397600364078424137),(1841,107599010100150317097787465),(1842,136352864346137),(1843,12618036865012607426579),(1844,1067478469435760772),(1845,93695551342177711003418671),(1846,767558491468895913001336619015),(1847,28317776302989068642133190450579977017154502541316),(1848,9335174023513498091720),(1849,1765480330611507246),(1850,1148547662855405744),(1851,1148538315999994054),(1852,1148553160413692102),(1853,102762421323925919113617413),(1854,16980582620),(1855,16711852233),(1856,1139548161255473204),(1857,140203236565158),(1858,139105000005852),(1860,16980582493),(1861,17047027833),(1862,136900472676377),(1863,16912810105),(1864,136903694549057),(1865,136903493222486),(1866,103366958029716727928627222),(1867,74357129233564152391721113),(1868,1148557007630377150),(1869,1148557009710751927),(1870,2109620692288900960889202582781972),(1871,1107986124788383891),(1872,140204713099457),(1873,17114341536),(1874,7785431306752970793092),(1875,16644374653),(1876,103366958029716727928528918),(1877,1031432078955454612),(1878,1035950523265114246),(1879,4990042280206309504225034221305990),(1880,74357424264358147099312296),(1881,15384980920975722192925),(1882,103367622112502831582208031),(1883,1035937876733272169),(1884,140204712665271),(1885,140204712829085),(1886,19608344260406572436277187413438677014),(1887,125909249466541),(1888,19608465930102068645621777045735596052),(1889,2393611563733015098010211117670422),(1890,103669742931986839857840166),(1891,2576153250166027710283027342082068),(1892,16711868617),(1893,12953264273),(1894,20106926453279003920802055338839973908),(1895,814619253580495464331171504196),(1896,1148557009912316094),(1897,2040023),(1898,16980336797),(1899,19275996696640531701773557191911440404),(1900,16711483494),(1901,16980222149),(1902,12544240884268099248148),(1903,2353014557480190524965911041089556),(1904,139653278539876),(1905,3088695),(1906,9224480049372071608498),(1907,990910679573217413),(1908,8449626707038980866180),(1909,8449559153044570308740),(1910,108314043252870),(1911,693273020434118520415205924886),(1912,84628054252211733247762454),(1913,84628054292745229137264660),(1914,1531270607113789465),(1915,19275591001400993670946697155134767124),(1916,140202632265903),(1917,8117540287063193264261),(1918,9076870067985174880457),(1919,1148544913740783817),(1920,125906229469332),(1921,140204511650014),(1922,93090424349583742737989661),(1923,17114833125),(1924,8523368657784919343254),(1925,9408965501757622247602),(1926,106114214764697),(1927,1148524019194257561),(1928,7933005268139210096788),(1929,8449581680390569533588),(1930,8523368657784315347080),(1931,140201625632927),(1932,140204712960173),(1933,1121513969188143256),(1934,1135026966690889852),(1936,9076770979996205965462),(1937,846786653651262990050518048787),(1938,628947896938632791211470209174),(1939,767558489956258394258014412822),(1940,93696104730988573517668377),(1941,92919873806472),(1942,972890232944361608),(1943,93696437024583479422345241),(1944,9076798002144061571207),(1945,8191327264457945718919),(1946,1648386740299874343),(1947,1121518367436087431),(1948,19608019637851744244579809760379093014),(1949,1139536614974202025),(1950,139103590695076),(1951,1035941177416278159),(1952,6752269527285920596103),(1953,126039777491838627939500082),(1954,693273021061321329719944331281),(1955,2039875),(1956,130855843733649),(1957,792726454291079303),(1958,1139528917520589001),(1959,9335025395928627650713),(1960,972891332455989384),(1961,869287647956377735),(1962,8449599694789079015572),(1963,17114832989),(1964,1130525566757953671),(1965,1032478869355459468289500438581),(1966,93091568025198314727579668),(1967,129756332302505),(1968,117112149426308),(1969,8486322021958314688646),(1970,990910679572709523),(1971,824251651548455047),(1972,108205022599511867673821254),(1973,140201759989950),(1974,7969930299079226892441),(1975,9371914347487110922366),(1976,9076798003793396162695),(1977,139654889193593),(1978,16711590036),(1979,103366958002694580072947734),(1980,1148524020133838998),(1981,1040432131183288470),(1982,1144036914724708510),(1983,117110270763161),(1984,2089338279360887753966861708214294),(1985,7969898756287098986646),(1986,8449626718586067517589),(1987,71637267500358471861739718),(1988,9408839397120100843670),(1989,93696104843579114092019731),(1990,12550840484),(1991,125906632220841),(1992,127005338443912),(1993,1040435979809603750),(1994,139651399524424),(1995,1148548762367180998),(1996,140203236311206),(1997,2576128490155799620174094440783916),(1998,139652339318879),(1999,7261830582517546880698291272990726),(2000,1040457421293019305),(2001,15839133777),(2002,981897982155882520),(2003,113643491687322916674248729),(2004,1022566885453503855081363529753),(2005,8154330174825319137437),(2006,693273020434118519865450110998),(2007,7859218291844841676948),(2008,16980476131),(2009,139650191532151),(2010,11512537576623235592170789922666399659385242894129856123005252863835291652),(2011,20106967047813607907177487843408920596),(2012,255046176938117856474140295190),(2013,12618469214426132832278),(2014,74356907868128918665355417),(2015,959366238378991749),(2016,881448370657337264749968695332),(2017,614082944839078682571887001748),(2018,113643491678315717419524149),(2019,139654620749944),(2020,106115624067225),(2021,1031442526463664276),(2022,103367511535625029246705686),(2023,140204712976574),(2024,140204444393673),(2025,16711852185),(2026,626464762345755994276282482752),(2027,139654889177209),(2028,17047715961),(2029,139654890193016),(2030,136353804632183),(2031,9408879915220948369577),(2032,999917878961823879),(2033,103367511432038389324652566),(2034,846786653540582525608260788249),(2035,252563344724350999821138575364),(2036,1022438075987951764),(2037,977398225181523992),(2038,824255500174696583),(2039,266401423530833523479219857332663364526229284976967724),(2040,1135017066924834897),(2041,1121515618521497624),(2042,30830043577577798159613956),(2043,1144036915731349662),(2044,262463237744553761983627837444),(2045,76775497444674020832575662),(2046,130855843766437),(2047,16711139382),(2048,32038674285319895036256262),(2049,5030572427117177516946135622762616),(2050,136905774579814),(2051,1906764406487444022121956890583060),(2052,139104194502857),(2053,262470492037476332790507159556),(2054,9335047910074916995096),(2055,99135754527531525179252804),(2056,869299193499590801),(2057,7646760607675248525644175455338518),(2058,93998447118591790729068600),(2059,999917878961954963),(2060,139103590547632),(2061,1139540462325563548),(2062,60754758119759446761586712),(2063,96768366002309),(2064,139653412757623),(2065,1062975419295572101),(2066,19608019702233996569353263451574837268),(2067,19608019702233996569393809042360705044),(2068,1040455773166313607),(2069,14610298740171107565634),(2070,9187334333253415149718),(2071,77078245480485829779841196),(2072,17614096571487847391846150224063021060),(2073,990909029500002437),(2074,11437373172956055117849),(2075,963883583378350217),(2076,9076766458802244731033),(2077,972865490711109768),(2078,547204560013328044837371559956),(2079,693273020434127527614594883604),(2080,130869466852455905547681800),(2081,1062179152141161841785389129750),(2082,765073542712670575809599315990),(2083,1148555359906750654),(2084,1022566885453503851782761398297),(2085,103367843446410117325971481),(2086,954875284611965077),(2087,1148555358832697527),(2088,6235720159176139391109),(2089,846786653651262990050518294547),(2090,7969961830870668173448),(2091,7969961814378463568008),(2092,231979223474086450316355096172058013672210891461009412),(2093,76169078833186381616939132),(2094,76472749255711228795732020),(2095,32040297616812779986280454),(2096,5030567484122175330022912754393238),(2097,119989097627488584571437060),(2098,108203214755541699262930991),(2099,7969952790685863182469),(2100,7933005268139679883414),(2101,9076798001593164652694),(2102,13960085615),(2103,138004548853956),(2104,135805525598404),(2105,106115154387103),(2106,76473302878739515617616004),(2107,129757876101316),(2108,549699783753729509376062291998),(2110,8043708269823003770934),(2111,1148522920018280607),(2112,1035947774888738918),(2114,138550545686580),(2115,125907236135081),(2116,113944468511401592092008479),(2118,345756795504816896705242700447662262100050),(2119,933443362874238885030605004807),(2121,99135754559057272326660164),(2122,140200685994156),(2123,9408744807231992963225),(2124,140200685936800),(2125,103064726547790922779271190),(2126,106115154387104),(2127,1148524019194257565),(2128,1148548212476879039),(2129,125909249401001),(2131,9408663730893022814361),(2132,140202632208556),(2133,684616420914888728),(2134,139103590187077),(2135,846786653429897554816993255431),(2136,107598678058758090038738980),(2137,788222854529351815),(2138,810733705034899477),(2139,8412526029114077519893),(2140,140202632265839),(2141,16980590685),(2142,12483698857),(2143,693273021577830175329086578713),(2144,9408969987213093093545),(2146,125906363785385),(2147,7261830582517546880699940540432390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721343,get4 s2721343 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721343 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27dc4fc8d65133d 0x2c420acc1590307 0x12ec61c42298dd6 0x22a43418347084a) (w 0x6940d183ed14a2 0x1e342a0857902da 0x8a431441a58d16 0x225638887cc9047)) (q (w 0x12e444a8bfb182d 0x302c2f18347084a 0x20dc56f88df034a 0x1dc43cb85410ab2) (w 0x1e340b688a90b56 0x294434185790f62 0x4f449b807f07da 0x28b44d282e91046))) (q (q (w 0x187c0c1815914b2 0x54c091860d0c3a 0x147400680bc8247 0x230459e82150bda) (w 0xc446fc8431038e 0x27942078d1b065a 0x30cc56b899f1786 0x349c7e789f5140e)) (q (w 0x20243fc8a0f0f62 0x157c2ad80f3003e 0x29cc2d5875b0a82 0x26f412183e915e2) (w 0x2cd4507401f93f2 0x2d6c00f860d0c3a 0x4f40ad815502ba 0x279c41b892d1256)))) (q (q (q (w 0x90403681230752 0x16c35a8480803f 0x300425c80bd8e42 0x14bc50d808914ca) (w 0x93433f89630a46 0x229c84c83210432 0x2d6c476855b084a 0xe2c46f8af101e6)) (q (w 0x15e441b8adf13c2 0x16ac3b8875b0a82 0x1fe47878cae82a7 0x54e1b1815308ca) (w 0x13ec34683a11241 0x60e124909882b3 0x187430f8b35136e 0x1b409181530c1a))) (q (q (w 0x29920a9c01f0482 0x2f0c19b8d8f217a 0x6964d28ed51aa6 0x294480486f31655) (w 0x199432e8fcf1b1e 0x2f2106ce59041a 0x94c1918f2b14ca 0x148c1cc84b9041a)) (q (w 0x3aac52782190cfe 0x6940ea8089084a 0x59c56d88c8817b 0x6241ad420d82c2) (w 0x19fc29184b900b2 0x6b410689c30442 0x30e404481a5017a 0x23b42ad84251d56))))) (q (q (q (q (w 0x3cc50a8b5b121a 0xe2c46f88e315e2 0x15e441b8adf13c2 0x16ac3b8875b0a82) (w 0x2dec83040bd9bda 0x1ba43e34189934a 0x19743328d8e834b 0x109c5788ad6841b)) (q (w 0x29442af85ed11a2 0x2cd45a280f30c7a 0x1d6c2a0820d1faa 0x37b46d089c30b56) (w 0x4f40ad818903aa 0x54c1208123017a 0x15e43cb806d003e 0xfbc1d641898ab2))) (q (q (w 0x37b46368188865b 0x2dec7e1418982a6 0x157c61980f3134a 0x28547e2892d16b6) (w 0x15042bc85590312 0x4f42d5875b0f2e 0x7c0a980bd02b6 0x7e120806d0246)) (q (w 0xd441a78e2f02b1 0x2cd452c406d8ac2 0x54c00f860d0c3a 0xa2405c805c803f) (w 0x3c00680108173 0x1ffc00f40118012 0x106c860840a803f 0xf8c68b82872132)))) (q (q (q (w 0x1eac2fe40bd866a 0x3dec1478cc48247 0x56682d8a4082a7 0xd44036802109b9) (w 0xd320c4c5610abe 0x21ba1a3c3b504be 0xcf47bd4399875e 0x1bf418b871a8837)) (q (w 0x17f600687f4884f 0xaf23d5c00d20f9 0x102c6fe87f587b2 0x24de69a8321117f) (w 0x28443fd899d9486 0x2a3c15084ba93cf 0x10942298d47047e 0x15fc4ea8d770bde))) (q (q (w 0x4f40a481430ac2 0x24ac41b8b5b15e2 0x3e9c1ca89b9125a 0x28ac307861f0216) (w 0x15642f389e7211a 0x1d6c3cb85410af2 0x290c53e85ab0ee2 0x284412089990ff6)) (q (w 0xa8600f8a5b003e 0x6ec087852d2015 0x19fc05580a7037e 0x187c103820313c2) (w 0x26e44b989d50786 0x92412682430816 0x23b45c583210432 0x2b7c4738af110b2)))))) (q (q (q (q (q (w 0x29f412085ab0ee2 0x7c52d8a110542 0x28ac4ce8a108bdf 0x56c5da89d48ff7) (w 0x296c15085ef0ff6 0x3acc33845ef803e 0x20dc56f838b11be 0x19c62d587710a82)) (q (w 0x12e437186e91bc1 0x2a3c0448723055a 0xc8422985230a5e 0x2bc4477857f0cfe) (w 0x187c61988d116b6 0x92412689b912e6 0x1dc42a085590432 0x296c3fc8ad10b56))) (q (q (w 0x17bc67c87fb9422 0xa8400f8a5b0482 0x15fc03682b0906f 0x2d6c578855f0312) (w 0x24d4496892b1036 0xca47e2908f02aa 0x3cc41b8a430716 0x19c409e87fb1f86)) (q (w 0x15042bc85590ff2 0x16ac3b8875b0f2e 0xa840c58a7d0482 0x17bc00f8a5b1422) (w 0x1b63a88984803f 0x1ffc00f41899ef6 0x90619a8f7a803f 0xa12150c41b11d1)))) (q (q (q (w 0x1fcc00f42b185c6 0x17be0928d26803f 0x367a338c6db0d25 0x7c60f881c7838e) (w 0x102427c831f0145 0x71c59381f103da 0x183436d8cb68147 0x7c613e8376838f)) (q (w 0x9b47c78b830559 0x104c1898b268813 0xf7c3fa47fb9f92 0x20de69a8bb30feb) (w 0x279e14480750545 0x13ea56dc42d2061 0x373259ec0f90212 0x2d4e5718b5b0d06))) (q (q (w 0x15fa5aac32118a9 0x41ba5bdc45919e6 0x26a25d5ce850dc6 0x2efa5d8ca491e1a) (w 0x2ecc7b38fed07d6 0x2ed67868a2c87d7 0x98a605c5330e1d 0x11945294c15858a)) (q (w 0x28243fc8ac50ffe 0x7e00f87f31592 0x29da60dc2492139 0x34da61fc17902e6) (w 0x265262fcf771696 0x12e265bc9b5020a 0x4144cc4d65884a 0x2f9c53b4d9f9372))))) (q (q (q (q (w 0x2f9e0948119127e 0x3e0a6ddd0370555 0x187c6704dcd8bc2 0x2f9e19a8be69bc3) (w 0x29da743c0871e55 0x28a759c16102ce 0x1ae25d3cadd174e 0x17c24f4f1f8e02)) (q (w 0xaf436c8d6e9f07 0x3f2618f896e9adf 0x3f560ad864f15bd 0xaaa762cec51739) (w 0x40de18690318512 0x24ea82dc14f032d 0x41863e687b30dd2 0x3122837c29d06b1))) (q (q (w 0x26544da8cb7045e 0x41f603a8a76a0f7 0x2e32841c65d1275 0x29da845c5412136) (w 0x23f4219508d809a 0x222c4488b5b1082 0x2c603880b0a11f 0x41ee4da861f20f5)) (q (w 0x1132848cc830579 0x34ac848509b89e2 0xaa415682ef1f1e 0x2b6e0aa8adaa123) (w 0x107415e8c9b2165 0x1a7c64183390062 0x3e3c1b08d2b06b2 0x1d44744c8384da)))) (q (q (q (w 0x1fc03a88cea14b 0xaf419b8d52a167 0x126c3238ada9aa7 0x116456a8ad71eee) (w 0x2b6e2a0877f215e 0x2e3484980170229 0x22ec46c8c3d093e 0x57447d890315e2)) (q (w 0x2f4435f869502aa 0x1d942a0868308b2 0x9b484841158856 0x424613e82a897a3) (w 0x277a76bc7651dad 0x1bcc6304b4b9696 0x318622c89df0936 0xdc27f3c0471fcd))) (q (q (w 0x410447350939116 0x1a740188e38a083 0x1d1c1ae8e398d3e 0xa0447250c18e86) (w 0xb6415e48e588c2 0xcdc13282bca187 0x40c2864c35b06c2 0xce418588cf00f2)) (q (w 0x26dc1ad8add2192 0x2af2865c0f3020a 0x3074631827d1ca2 0x433655a83211802) (w 0x71a058c3150161 0x25ca0e3c25d01e6 0x17c0438c95046e 0x2b4452d87610812))))))) (q (q (q (q (q (q (w 0x297c6798f76862b 0x424252fca1b1446 0x1afc62f909184ba 0x2f3c2ad4c5f8a82) (w 0x2e348078de4979f 0x238c27d8b5b1172 0x2b545bd801911be 0x4563bf8541022a)) (q (w 0x3cf434d826f2135 0x2c84592879f0e86 0x156a590c68b0f7a 0x84a5bdc7651bb2) (w 0x2cdc857421380b2 0x24ea59bc541171a 0x116c6794dd98e06 0x3532679c77f215e))) (q (q (w 0x2f9c5fe4e359c6a 0x426e6a88a4297cf 0x19c2857c28d14ed 0x2aec3e389010d06) (w 0x157c120884911ae 0x99409c876501ca 0x31ac6ad8ab304ba 0xcd42ac90c517fa)) (q (w 0x43043cf4241996e 0x46453b467184da 0x1fdc52b8bfd106e 0x20de5358be7159e) (w 0x1fbc52b80bd159d 0xcc205ec8370ffa 0x9042ff8bd51ade 0x2fac6d090bb0f92)))) (q (q (q (w 0x2b3c3c683f30f62 0xcd42d385410fee 0x15e405e8acd106e 0x24dc52b40bd803e) (w 0x2f600f8a3f017a 0x1fbc7ff42419aa2 0x20de3fb8ffe87e7 0x1d944e0814919c1)) (q (w 0x99451c897f164e 0x183468d80f30352 0x102c3a08b811596 0x1e943cf8b8b1cfa) (w 0x1dec2d3864d0642 0x20dc5168c1d1476 0x9047ff83f31482 0x1efc72040bd817a))) (q (q (w 0x318436d8bce8483 0x2344483842b0d06 0x15045c688d71172 0x1fc03a84228f7f) (w 0x9b435d8bd11e7a 0x21267818aba906f 0x10f43514a6b8c8a 0x425c5454be78dca)) (q (w 0x2bc4476867f0a5e 0x25bc0ad864f15be 0x1dfc121824d13a2 0x2fae84c82190b4e) (w 0x2b8467082651a3d 0x8fc4e8840b0c9e 0x2b8284bd0990b4e 0x17c867cba317e6))))) (q (q (q (q (w 0x53c84b8cb7192a 0xc8410c8beb132a 0x187452b8acf2132 0x15043b087fd0fde) (w 0x2fae2d3801f0efe 0x2b7a84bc6451e05 0x2344578908b14d6 0x420a535c541171a)) (q (w 0x19d456d50838cca 0x420c5a28abb022a 0x29ac0ad815513a2 0x234446b8af11172) (w 0x15042158b8d166e 0x7c1b189690efe 0xc343904b378b4e 0x354c711870521a3))) (q (q (w 0x13ea6a9cda11daa 0x10c441a84c5014e 0x156c33f81bf0a0a 0x2d6c4768203040e) (w 0x237c57883c910b2 0x420c56f89d111ce 0x3f408788af0c8a 0x25a43bf854101e6)) (q (w 0x31b41ff85a706c6 0x8d43b287b12176 0x38b41f7821481fb 0x180c64b80b90352) (w 0x3acc53b863d08a6 0x4a408c8b350b0a 0x234445789d115e2 0x33842af86450c9e)))) (q (q (q (w 0x1dfc2a0855901fa 0x42ec63683ff0b4e 0x22455987650f62 0x42f205cc9b51516) (w 0x1f9c15580fd87de 0x2cac35986f304fa 0x388425c410f8d06 0x23bc08784530afa)) (q (w 0x157c4688b5b120e 0x2cd40798abb09aa 0x27448418e59168a 0x26d411a80b902b6) (w 0x2cdc54580891aa6 0x62c41b8ab30eca 0x31b42d3877f0a82 0x2b3c3d890bb1b42))) (q (q (w 0x2f45f58acd0fee 0x2e04609410f803e 0x24ec7c387030a2a 0x3b540798b771c46) (w 0x29ac83d8c491516 0xe347838ab30eca 0x26542f3814f0472 0x31b43d890bb021e)) (q (w 0x15e42ac87f7159e 0x2b342d3877f0a82 0x43e00f80bd17d6 0x22419381f11801) (w 0x239c545835b1126 0x3b1c56f81d701e6 0x27443b2861f02b6 0x90c55989b50786)))))) (q (q (q (q (q (w 0x20dc601840b0432 0x1dfc32683211716 0x17fc31e41f18b4e 0x2cde2328ace906b) (w 0x10ac68441f183e2 0x34ac71c4b458eca 0x2acc72cc26d1e02 0x2d162ac8a8b168a)) (q (w 0x2e7c7118c9b097d 0x3782759ced515ba 0x109475989b5196e 0x320c55987651a12) (w 0x3f8c46f8b5b168a 0x26542d385410c9a 0x320e2ac85790bce 0x7c44ca814f166e))) (q (q (w 0x2fac566810f14ae 0x43e05e877f003e 0x2ad46a78f8318bd 0x3ddc47188b908b2) (w 0x237a5f5c541151a 0x15642f242418482 0x1f1a6f0c7a50af2 0x1f245c08acb038e)) (q (w 0x71e34187650e82 0x4527c3c5e517ad 0x353c08ac15502ba 0x19c45468beb156a) (w 0x25a42ac818b1966 0x19342d380bd06c6 0x43c3f78c1d157a 0x17c5f990cc97d7)))) (q (q (q (w 0x1d94763867b032a 0x296486585a7156a 0x239c42187f70fde 0x19347f188e3121a) (w 0x1a7c25884089a9f 0x17940a78d4f04da 0x1e943a18beb132e 0x1fdc3f78a590f3e)) (q (w 0x2f43bf85790ab2 0x2f6456844b1821e 0x1efa6a7c7fd17d7 0x2a3c55b861f0ec2) (w 0x1e048028e1b15a2 0x19c40c585a70f3e 0x1efe3bf85591966 0x386e7ce80f319c1))) (q (q (w 0x169c2bc8c551702 0x2adc7288c62a197 0x30045f9827d062a 0x3254468805f120e) (w 0x26e4082823119aa 0x18740a783212196 0x2b4452d89990ec2 0x37843cf8781200a)) (q (w 0x15042588d4f0f7e 0x169c08780bd0efe 0x2e2c0d48b80817b 0xc563d2879f19ce) (w 0x93c24080871bad 0x135431e8b2709a2 0x7a427b86eb1bba 0x102c3e38b811a36))))) (q (q (q (q (w 0x39f42f287410826 0x1e943cf8ce70642 0x1fdc18a84b1983a 0x2ada3dfc5790ab2) (w 0x169c2a081c71e76 0x1e7c5ec90050e86 0x2f608780bd0f7e 0x288c52f805f18bd)) (q (w 0x319c5108a1b0a82 0x71e5ec8a2a821f 0x2f45138a290fde 0x9047bb47bf803e) (w 0x28aa120c6832116 0x289c5ec8a5f8fee 0x45262fc0bd003e 0x17940878c670316))) (q (q (w 0x285c2bc85591436 0x16943268a211446 0x35445098c1d0f4a 0x7c5138bd91456) (w 0x307c14d410f817a 0xa94156804d022b 0x1b6c3498a1784ba 0x3f8c46f8ae30f8e)) (q (w 0x43c2f0897d029e 0x28843b286830c9a 0xc846a88a130efe 0x1e7c3a08c1d1446) (w 0x28545ec8a2b0f4a 0x7c51387bf18be 0x12bc34d410f817a 0x2c843718c678e46)))) (q (q (q (w 0x1e7c3d28743021e 0x156462f8a150642 0x7c05e8a270f7e 0x10343778b26817b) (w 0x2d6c702410f8f8e 0x15047bb86bf11be 0x1a0c21585a90ed2 0x15841a186948d7f)) (q (w 0x1da45ad8ae310e6 0x145c85e8dba8687 0x3dec0c4833b15fe 0x9845e547bf851e) (w 0x2c86031819895ff 0x12ec25f850f0901 0x36ee384847a98bf 0x2bc442088d90865))) (q (q (w 0x2bb4219c87f110a 0xfc61f8902c9bbb 0x1a7a6eec14f1bb9 0x5844744de18e86) (w 0x141c7f3416182ce 0x15042c28adf06e6 0x2b52283c3870652 0x33bc20f4b4b9696)) (q (w 0x31662a08c589c0b 0x394664b84531015 0x116c679803b1921 0x403c5798ade99e7) (w 0x9544048de52056 0x2bce30d80ff0226 0xdc480783c51b01 0x235c12f88931172)))))))) (q (q (q (q (q (q (q (w 0x2bcc2b08bcb11b6 0x33cc3b4861b0c1e 0x15041c383290856 0x30cc5e38f049797) (w 0x2b52679c329070e 0x2b562a0842b1682 0x233a5a0c2ef0535 0x35026c0c17302f2)) (q (w 0x2b6a6a0c64f0792 0x234446b8af11172 0x35061c38d4095b7 0x10cc1b9909118e1) (w 0x42c53a8769211e 0x40d27f3c3290712 0x1a342b0500f9126 0x40b6171889c8d1b))) (q (q (w 0xcf453b508b86e6 0x3bde3b48ef6a123 0x2b34865c7fd14ad 0x14bc5ae50cd803e) (w 0x9344da896f1866 0x104c5aec2190492 0x2b3c5d489d10c9e 0x26542a0861d0fde)) (q (w 0x366a869c321003e 0x224c4da83770492 0x2b7c67088e70222 0x28fc7ee832902b6) (w 0x2ea44e8864f186e 0x9f430e87ef159e 0x434c54580891802 0x26543b485790642)))) (q (q (q (w 0x7c56680bd003e 0xc842b250d3a19a 0x308c1c284a08acb 0x2440468b7f032a) (w 0x784035852f14e2 0x26d44b783bf03c6 0x159410c823f048a 0x22e446d88531086)) (q (w 0x23bc3f78acf11ae 0x1504085855f16b6 0x7c05e87690c3a 0x3254247867e870b) (w 0x524327822715d6 0x2bc4477838513a2 0x18742af88d116b6 0x42c3b4801f0a82))) (q (q (w 0x14dc3914385817a 0x308e1f4840a8acb 0xc8456687ef159e 0x114c02f8dfaa1ab) (w 0x89c5758c950cfe 0x43544e881490c9e 0x23445ad8af111de 0x2a2c2f3861d0abe)) (q (w 0x15042bc8559070a 0x433400f8acd0ed2 0x2f4869810b0316 0x7e44498c46870b) (w 0x157c6708c4911b6 0x52408587690a82 0xe162d38384988f 0x28ea112c225032d))))) (q (q (q (q (w 0x25026fdc77b0efe 0x3772866cb191856 0x32fa6eec10b0ed2 0xe1465fc79f0f02) (w 0xef481650d38ffa 0x353e3fb8d4ea1ab 0x434c1c290d794b2 0x409e3279026a1a7)) (q (w 0x1e7a86cc7a50709 0x2f644cc50dba00a 0x227286fc7ef21bb 0xdcc17181f9077a) (w 0x40d45d78aed1fc6 0x1dfc194814f0712 0x236c40d88431126 0x104a870c8d115e2))) (q (q (w 0x20ec5d790e38432 0xca43b485411242 0x1fbc8708ffea1cb 0x439e6598a84a1c3) (w 0x25cc12e80850559 0x2b6c40d852f06a6 0x44461983bf11b6 0x2afc1948f0d1372)) (q (w 0x1da42a08bd91ffe 0x120c2f28321017a 0x434c3d285590af2 0x439c4c64adb870a) (w 0x43a66598998a1cf 0x307456d8bd9151e 0x2b6e53983850fde 0x42c30e90e10abd)))) (q (q (q (w 0x2f43b4854115b6 0x2b6e1c290d307fe 0x11644918c03136d 0x2a341908c1d157a) (w 0x434c05e89971966 0x3c6a870cadb070a 0x20144e950eb8906 0x8dc11389b712e2)) (q (w 0xe246708b070c3e 0x43b60858769029e 0x19348768d511481 0x434c05e877721c2) (w 0x2272869cadb070a 0x43861b982e3058a 0xe1456d90d317d5 0x118422f900a870b))) (q (q (w 0xe142d290d895b7 0x41448488f7a870b 0x45c1f58a76a123 0x5a411d8fc320a2) (w 0x156c7118d6487d7 0x15826b2c60d0c66 0x2d6c1a884dd0042 0xd3a26ec7691782)) (q (w 0xf141d788e504aa 0x21cc262886910fa 0x1da42a08bc116a6 0xe1c19483850f7a) (w 0x2b7a472c683017a 0x30ae32789411856 0xe1c19488e52125 0x9fc65e48e5817a)))))) (q (q (q (q (q (w 0x21c422f8155078e 0xebc1d08fb509f6 0xd1c1a78e2f0abe 0x2f045ad887316a6) (w 0xe143de87690a82 0x1a0c05e83870652 0x30ae0ad8c2a997b 0x13ec57fc43515fd)) (q (w 0x269c56f4fb584aa 0x3e845788fba934f 0x65c51f82e11076 0xe4411c9007160e) (w 0x11846484fa18216 0x41464248fbb8502 0x29d42a08de504aa 0x36ac51f83290f62))) (q (q (w 0xf141e38ff8a127 0xdc41a3850714aa 0x224c40d8af1120e 0x424c2ad88db11a2) (w 0x15e47ee8a750ed2 0x36ac51f83870652 0x3fc00f8541070a 0x29aa283c0bd0226)) (q (w 0x1ec453a80bd1796 0x2b3c6d58fdd147e 0x193c4e883850c9a 0x2f2e2bc8645003e) (w 0x10c481590511011 0x3fc0898bcb0a0e 0xca43d8864b14ea 0x2b3c6d58a3f070e)))) (q (q (q (w 0x193c4e883850c9a 0x7c2a080bd0c8a 0x224c20183708a0f 0x15042b08ef711b6) (w 0x3f741c383290ed2 0x27446d58a3f0af2 0x2b3c1c286450c9e 0x100e00f80bd0c9a)) (q (w 0x1ebc0e080e310e9 0x23947dd83c51012 0x1ef43b485410d06 0x2f41c38329070a) (w 0x21b443488471092 0x100c21884352056 0x29d42a08cf30a0e 0x3f743d886470c96))) (q (q (w 0x2b3c6d58a3f0af2 0x193c4e883850c9a 0x38e05e801f0c8a 0x7064ca8f0f14ad) (w 0x2aec5958e6b0df5 0x224c4838acf1e06 0x10c42ad88db11a2 0x1da448e8de5098a)) (q (w 0x3ed41c3832914ea 0x38c2be815d02aa 0x36ac51f8fdd0382 0x191c4e88acf0f62) (w 0x1914327864d0c96 0xe1405e85410af2 0x3b5a071c01f14ea 0x2bc456f872d17ba))))) (q (q (q (q (w 0x1504215856111a2 0x141e78689b48807 0x28fa2bec6eb0579 0x1fdc56747af82b6) (w 0x2caa434c01f1093 0x305c55d86f315b6 0x21d653a825b07da 0x21d45ea85ed0661)) (q (w 0x24345a98d6504b6 0x2b7c46f88e316b6 0xe143b485410af2 0x26d408980ff0f1a) (w 0xfb455d80bd0222 0x22a417085ed803e 0x400c03f85e307da 0x3d040b18169127e))) (q (q (w 0x1ec42bc85591f86 0x3cc434878d070a 0x7c05e8111136a 0x128c01e849a90eb) (w 0x10ac5c6852f15e6 0x22a42f644a38a82 0x22e42518a8b07da 0x2b7c46f88e316b6)) (q (w 0xe143d88a750af2 0x25bc11d88690f1a 0x2f408889b5048e 0x5b443a81a3003e) (w 0x95612a8de491cb 0x68c47283ed05c1 0x2fd2472c87510d2 0x6cc1c285ed0952)))) (q (q (q (w 0x22e42518a8b0112 0x2b7c46f88e316b6 0x91c4b780f314ea 0x4444da88750476) (w 0x21a44728629017a 0x33147bd4247803e 0x91c0a982e08947 0x12e20a9c86911ca)) (q (w 0x96c4548c17112a 0x1ec42bc816d07da 0x33820b6c0890f1a 0x17b63b48247a176) (w 0x1fc1f648758f62 0x178c8014895927e 0x3f0c84881171252 0x156443a82e1112a))) (q (q (w 0x1a2c1a0801f0af2 0x10940b68822822f 0x2d6c20185611516 0x2b7c67088df0c1a) (w 0x5b600f87690a82 0xa3c25181a307d9 0x2f408b816d05c2 0x45e0a9838510d2)) (q (w 0x160414784531f31 0x23446708af105c2 0x45c4da8c330c3e 0x1da400f854102a6) (w 0x2aea08bc869017a 0x44c4078fbb1f9e 0xca453a854101fe 0x15841d08d7481ff))))))) (q (q (q (q (q (q (w 0x3fc670834f06a2 0x2d6c1a3886f10e2 0xf0c1e283c71036 0x2b7c4d388e711be) (w 0x28fc7ee8329070e 0x15e443487cf022e 0x2f43b4801f0a82 0x141a07fc3850f7a)) (q (w 0x2b7c46f8b5b1866 0x1b208bc541176e 0x3f742c08fdf08a6 0x23446708af105c2) (w 0x26d40888c330c3e 0x3fc52b81170306 0x2f43b485410af2 0x3fe071801f132a))) (q (q (w 0x1bf40a9d0092105 0x30b20b6c7b11e06 0xfdc64f43a1878a 0x3f0a201c7890e16) (w 0x3cc09e85790ab2 0x28fc6d086288947 0x128c11d89d102b6 0xe1405e8111136a)) (q (w 0x128e434813d003e 0x3c0c283cbc32105 0x1ec43b48ad51576 0x157c46988e08bc7) (w 0xaac30686f304fa 0x2a2c044825b17f6 0x109c1708abb15aa 0x28fc31486eb062e)))) (q (q (q (w 0xe62411c01f0a82 0x236c40d834f0782 0x39ac56b8de50abe 0x2aec65e888b11be) (w 0x13ec2f18a8b02da 0x2bfc4e889b5101e 0xe1c679815d02aa 0x208c3bf832902b6)) (q (w 0xe1405e87690a82 0x1f3c09e801f14ea 0x26d21ccc4a310d2 0x3cc0888fc30492) (w 0x238455d44a38ab2 0x9f41478bb70de6 0xc8460088230e42 0x2a2c33f80890a46))) (q (q (w 0x2d6c5ae890711de 0x864619861f11a2 0x28fc60d909d136a 0x7c25187690a82) (w 0x90c3fd44a38af2 0x128c0ad89d11047 0x3fc09e839914ae 0x26541c280bd01c6)) (q (w 0xc2c5dc40e3803e 0x3c1c56740ff9806 0x2acc1c2864d0733 0x3cf2251c01f01c6) (w 0x429c5ac82690ea2 0x2f54198486982d2 0x1f24377863310eb 0x21a43c687b116ee))))) (q (q (q (q (w 0x2b7c09e86289153 0x355429182e117ea 0x2d6c57888ef0cfe 0x26d4619861f11a2) (w 0x21a44e8822b1152 0x15e451f87f7159e 0x26541c280bd0a82 0x128c00f80e31566)) (q (w 0x389c85e8a6c8947 0x18cc49d88698dc6 0x2b3c454cb350c76 0x26d4472c7f711a7) (w 0x2f42a084a319e6 0x7c0718ab3070a 0x148c19090188947 0x2d6c32788ef0cfe))) (q (q (w 0x90c619861f13a2 0x306c84e89b50432 0x56c08b49298a82 0x1fec3268ad593a2) (w 0x1fee1248183159e 0x2744579c64f1d81 0x26d4088861f1046 0x24a451f8fdd0ff6)) (q (w 0x38c55984a314ae 0x2f43b48579132a 0xb82071c01f070a 0x128e11c8b071f9e) (w 0x1fdc56785071b55 0x1fee00f8a3f070a 0x19fc27f848f0a61 0x191400a87310afe)))) (q (q (q (w 0x6741e08f0503c6 0x214c57888ef1b56 0x2d6c56788431036 0x187c3fb88db11a2) (w 0x1fec4da83b71866 0xe4408583850a82 0x7c51f8239017a 0x96c5ea44ff81c6)) (q (w 0x31245db860d0946 0x27440a4864f204e 0x1da42a0823909fe 0x38c1c8810b070a) (w 0x128e00f8a3f017a 0x19143268dab159d 0x14c64728ab289ff 0x15fe0a4864f1f41))) (q (q (w 0x2cec12e84f10d45 0x36ac1a590830dc6 0x1fdc46d8acf1036 0x14c44da83b71866) (w 0x128c559857f13a2 0xe1400f8541147e 0x2f407183910216 0x239c40d8aec8947)) (q (w 0x401c7f189a70802 0xca43bf83910216 0xed45764401829e 0xf141e38bc110e2) (w 0x2be4624883d1bca 0x14c611c8ef30c96 0x128c3bf814f0802 0x29d43b485410722)))))) (q (q (q (q (q (w 0x2f4071810b003e 0xb1616283328947 0xcce32784ff13a1 0x13fe19086eb117d) (w 0x2edc670860d0f9a 0xccc0c5857917be 0x1da483989d10292 0x8c462443338216)) (q (w 0x427c567457f8c3e 0x1fee327864d13a2 0x8dc1e18fc9081d 0x1fec80389a70432) (w 0x53c1c4857f136a 0xccc51f8fdd0652 0x38c08584a314ae 0x1da400f85410af2))) (q (q (w 0x23a2071c385017a 0x33b46e6903b02ce 0x59e11d85e10112 0xed41d78e6b10dd) (w 0xed66a88a3a875f 0x23965198cb312fd 0x32cc54349299aa2 0x20ec0cb4b53931e)) (q (w 0x2d6c5718b7a9797 0x3ddc35f88df0f4e 0x1a0c215877b0a82 0xd0c3d38b7a8d7f) (w 0x8921a1cb5b15c6 0x3ffc07142258292 0x4444dc4b7b8fee 0x19143798c12985b)))) (q (q (q (w 0x237c4848c3d13be 0x1504341842b0686 0x30f622c87810efe 0x436a65ecc1d157d) (w 0x6b2662c0e30fee 0xd0c09e88b51f06 0x1504341842b0d7e 0x1d0468d41ad88b2)) (q (w 0x18cc31d8d9099db 0x2adc31dce8510d2 0x8ec07981ad1aab 0x30ac4ea8cf31372) (w 0x1e7c3a08329070e 0x33144cc8cb3151e 0x38c3fb8b7b0efe 0x6b62a080bd070a))) (q (q (w 0x22d448486db18c1 0x1a0c21583431dae 0x1d040d68d550a82 0x26e46598a8f0f3e) (w 0x1fdc679877f1332 0x2f45bd838501c6 0x38c5ec8cc50a82 0x1da42a08530835b)) (q (w 0xd8c4b483870efe 0x8ee0a784010216 0x6b605e8b7b035a 0xe164bf85e5171d) (w 0xd0e341842b0685 0x248c6a88bb51345 0x3ffc60e83b508b2 0x15e42ac8483070a))))) (q (q (q (q (w 0x26ba1c2c929017a 0x1e7a200ca4f1e1a 0xd0c200853199da 0x248c3bf8c2111be) (w 0x15041c28459017a 0x30cc31d89b89253 0x275458c88df16b6 0x1d043c08a5b1046)) (q (w 0x293a4bfc5410f3e 0x275258ccab70306 0x30f40ad8a5b1046 0x44457946bf8d7e) (w 0x208c4d789cd0c3e 0x25fc35f8a4f1632 0x2f43b484591252 0x26c235fc3850efe))) (q (q (w 0x237c5ad8c331e1a 0x1fa44e7864f0b06 0x150435f8a511046 0x1dfc1b18c1d017a) (w 0x15642418f1b070a 0x30cc5d846bf8af2 0x193c2c188df16b6 0x292441189c702b6)) (q (w 0x24a63bf85411966 0x9f41b38c350549 0x1da419087d10d62 0x206c48389210652) (w 0x30cc67088db11a2 0x15044ba90b50c3e 0xca43bf87690682 0xd9e341864d017a)))) (q (q (q (w 0x3c425c80792039 0xbf40f381e917de 0x102c2098721030a 0x1094190853318aa) (w 0x403436d8bcf030b 0xd9c3e487c70c1a 0x1d1c67690e70d06 0x1e7c4cc87410e8a)) (q (w 0x24a44c0898717b2 0x15042bc86bf16a6 0xd8c60e80bd0ed2 0x9741544367870a) (w 0x664638827d00be 0x224c421881b06e6 0x42c2a0858311ce 0xe161c4814f0652))) (q (q (w 0x3e7235fcbd91371 0x2bce5ec897f96aa 0x2bcc58ccbd914b5 0x15fc1c2864d0d7e) (w 0x15042bc814f0712 0x2d4e3bd810b0ed2 0xc845bdcb270815 0x354429189c117ea)) (q (w 0x2d6c0a488ef0cfe 0x187c619823119c2 0x193408587690a82 0x2ec66a889a2971f) (w 0x5245aa8d511381 0x2ed47448ce0976b 0x42c3b48b8f1762 0x35445164b8f8c9a))))))))) (q (q (q (q (q (q (q (q (w 0x2e3e5a9877b171e 0x26c25d8cb531ffe 0xe241c2857f15e6 0x15042bc877f029e) (w 0x3074528810b0ed2 0x354460e8bb11476 0x25ea1b3c367017a 0x160a1c2c9ff1966)) (q (w 0x5747dd4af39896 0xe161b383849763 0xd0c5dac5311409 0x1ddc2a08c2111be) (w 0xbc45dc4bcf88b2 0xd9c5e78384986b 0xe141b38ed8870b 0x2f265e4855e870b))) (q (q (w 0x2b825e7c5e113fd 0xd9c3e54c4b9e32 0x35a21c2c38518c3 0x33163d887e30a36) (w 0xd9c3cf87411d01 0x19ec7634385870a 0x1da4326814f200e 0x89c5834ced8216)) (q (w 0x15fc4d04d558292 0x33b61c48cec9acb 0xe14676836713ed 0x37368208ade9aeb) (w 0x35d63cf87871ae9 0x355410c810f1379 0x53c6ef80f3160e 0x27d41d489f706b6)))) (q (q (q (w 0xe141b3864d1aea 0x1e1c3a387410eee 0x307c758410f8f3e 0x15fc4dc438586fe) (w 0x35d63b28ce09aab 0xb42087c10f18c1 0x206c1a542d1838a 0xd9c08789f898c3)) (q (w 0x1ac41b587da821f 0x237c484894f0b06 0x24263b48f5a86cf 0x1d94557826d1411) (w 0x2e0456580f30abe 0x242451287c90c1a 0x1504326836716b6 0x1d0436786cd0da2))) (q (q (w 0x2ae43c08ac90ed6 0x1e7c3c38a3d0f06 0x1bfc336410f821e 0x242622884b886cf) (w 0x15824a7c6eb15c1 0x2d6c6388e818d1e 0x2b7c47388df1036 0x42c3b48541029e)) (q (w 0x26c411081d69d13 0x273c3f48c0307aa 0x2a1c50388230642 0x263c32687a50bc2) (w 0x1e0c3b590051476 0x2f3c4bd41d78f0e 0x3ac61e1840a979f 0x6142ad4ec1934e))))) (q (q (q (q (w 0x25d43e4860d201a 0x6162a085791866 0x1f1c20586eb164d 0x56c4bbc97712eb) (w 0x234457885831daf 0x17943268321030a 0x15e42ac89291332 0x1d1c3a287410a82)) (q (w 0x1d943c187810ed6 0x1b143d28bcf11ca 0x1e7c3c3810f03ae 0x2396258897c830b) (w 0x61447283151709 0x75c36287a5179e 0x43c3cb85790ab2 0x32cc73841858f3e))) (q (q (w 0x15644c78aad03af 0x39c2472c7830e86 0x24a64bd8a050bc2 0x2e16371832118cd) (w 0x15e42ac85e5131a 0x2882633c7a50e86 0x100422c83151246 0x17843c08a85156e)) (q (w 0x319c2f08e710f4a 0x156447287a51252 0x6160c2879f0e86 0x33b451184b11bbd) (w 0x40140c585790ab2 0x1e7c3c387831476 0x27d2200c68b030a 0x28444fb8ddf19da)))) (q (q (q (w 0x290a472c7870f02 0x1e1c3c08b8f16a6 0x321435487da9247 0x315420589bf0786) (w 0x1aa485a8d648d53 0x62c2a08ec10e6e 0x23f44a988e71126 0x1aa60a7864d15be)) (q (w 0x1bcc26287ad0fb5 0x149c0538721167a 0x81c4b184310a46 0xf0c125855b0cfe) (w 0x102c20989bf0c1a 0x63c62d8c550f92 0xc8435482470eca 0x239c42c87650a82))) (q (q (w 0x2bc447688df16b6 0x193456f88fd12a6 0x12c45158a13029e 0x15e42ac88e51246) (w 0x25a43c0876b0e82 0x1004345818b0f0e 0x63e087879f030a 0x288c1ac826d140d)) (q (w 0x28ec802874719da 0x1e0c55687830f0e 0x103410c8c8e848f 0x40d41b983c30d56) (w 0x53c1948389211e 0x39c2200c10b0ed2 0x28e4354c7a5170a 0x1d0c2ac840113ee)))))) (q (q (q (q (q (w 0x91c3c389690ed6 0x43c3cf8185031e 0x1d0468d8a04848f 0x1aa42588a208e6f) (w 0x1d0c2bc85590e6e 0x6140c782470316 0x32cc52441858f3e 0x293a0c7c9810d8a)) (q (w 0x15644c0818f03ae 0x1e0c5288743021e 0x28520c7c79f030a 0x1e0c5288ce716a6) (w 0x63c3cf8787145a 0x2aba0c2c18513f2 0x178454486c51ce2 0x30743d287431572))) (q (q (w 0x4394512418f8f3e 0x15e450484b10642 0x63c4c886cf0da2 0x1e1c51e877b0ab2) (w 0x307455c8a530f3e 0x1c82087c10f030a 0x17fc49d41858dfe 0x2ddc59a84f7031f)) (q (w 0x3c645708d69198a 0x91e76d844c83af 0x1b8c34d869d0066 0xbf4390444d8d0e) (w 0x148c6fc8e2d0816 0x23b41ad867f0e9a 0x2b7c6708af101e6 0x1aa6327877f02b6)))) (q (q (q (w 0x924367c61f1369 0x1e240eb46d196ba 0x17be12485ee83af 0x1cde34d843d2035) (w 0x43c00f80e31419 0x1a6c83a869e91cb 0x28344118ad49247 0x19343e7810f132a)) (q (w 0x22414782aa9253 0x24a451f8a0d0642 0x43c5458abb132a 0x254e84e8a3e9253) (w 0x1bf47e7894f0e35 0x264656789638e66 0x24a60878abb1252 0x45c4e8815b12a5))) (q (q (w 0x19343688a0d1046 0x43c4ca87cf0a82 0x43c55d89291322 0x6a40d38e509253) (w 0x1aa451f8bfd01e6 0x15645598ceb0eca 0x8642f789b50c3e 0x1cda354c24313a2)) (q (w 0x357239bc6870dc6 0x15642f787370d52 0x1fd40f88a3e8d53 0xc845f9840b03e3) (w 0x2a2c4ca86a90112 0x9d434f46a99322 0x1aa455d4737888a 0x1aa60878929144e))))) (q (q (q (q (w 0x23bc4b7852f0cfd 0x2d145c58b5b049a 0x27447ce861f0442 0x17bc4da8a0d1046) (w 0x258c24185410af2 0x2aec4948a270d52 0x2fd22f7c10f132a 0x1fcc2f746a98a46)) (q (w 0x24a44b189989253 0x14cc3914953931e 0x1ecc6fc843d0202 0x1efa512c69d0d36) (w 0xa3c15580890346 0x2a2619d8f92947b 0x289256acb830555 0x1b8c68d8e270e92))) (q (q (w 0x2b7e4b18a10944b 0x193c1c583291d81 0x28f44ea8a4302b6 0xc8420989631046) (w 0x269a5a2c7710af2 0x2d4e1c5832902b6 0x2b7a5aec70b0d71 0x1aa43144b45968a)) (q (w 0x23bc09e87e90cfe 0x30cc3278b5b13c2 0x8644e781110c3e 0x60c84c88231362) (w 0x24a45a28abf140e 0x1aa62f7854112a6 0x338a3f4cadf140d 0x56c15e89e1066e)))) (q (q (q (w 0x2fcc7c8864f0c3e 0x275451e80891486 0x104c5478a2b1372 0x15e419089631806) (w 0x119455f49539046 0x24a485587e912a6 0x1aa62f787bd0d52 0x113675b844d1409)) (q (w 0x1b8c13782470d35 0x3b84123c6871e7a 0x29ba494c7cf0ab2 0x24a44a9c963048e) (w 0x144c29e49298ab2 0x1c8c38d824d09d6 0xc843718b930826 0x1134494898f155a))) (q (q (w 0x1aa42ac84830d92 0x2b222f7c5ef11ca 0x2b0455c89630fe6 0x3e8a2f7c5ef021e) (w 0x23bc51f867f09fe 0x30cc08b8b5b02b6 0x208c4e8864f0a82 0x26d430f84130432)) (q (w 0x7c208bc3211806 0x1eba0f8ca2717e6 0x44408b8ce107c6 0x26d43b2861f03e2) (w 0x193c601840b1566 0x2a2c0448321144a 0x28344ca882313a2 0x45e08785ef0ef6))))))) (q (q (q (q (q (q (w 0x7c64c38a251319 0x1aa64ff8a251409 0x1ebe4e38a251399 0x406c472c4eb0e45) (w 0x3b84494c6e31726 0x1f3c2ac83211806 0x24a46d18ab6939b 0x15641908c030816)) (q (w 0x1b0c0f886a9139a 0x45e2f78117003e 0x2460f180911021 0x90c4e8864f0da1) (w 0x2e2c50641f18a82 0x43c4ca811703e2 0x1b1441b8ab283e3 0x7c45138a0d017a))) (q (q (w 0x265456081170bde 0x1b1c00f41f1821e 0x45e2f7811703e2 0x3a246e6805f1fcd) (w 0x42c0a783890c9a 0x7c63bb8ac101c6 0x7c4199c333147d 0x26d22f7c117021e)) (q (w 0x53c1c487fb0afe 0x2acc51f8fdd1d12 0x17bc56781d717be 0x1da40858a0d01c6) (w 0x45c0c585410af2 0x75e0878abb1582 0x62c2f7c14f1905 0x1b463bb810f022e)))) (q (q (q (w 0xa3c69a87f51f25 0x1b4451f47fb866a 0x264408786d18ff6 0x2aec0eb8a27141a) (w 0x344c1b941d7821e 0x1f22408c72b0e4e 0x183446f86a71e86 0xca47638e9515e6)) (q (w 0x1da43bd8541029e 0x2b0407183330216 0x1a9e3268117021e 0x28fa4c8cd350fe9) (w 0xc8420589910bde 0x62c35385ef944e 0x43c506877b022e 0x45c1c483328d4f))) (q (q (w 0x62c35385ef021e 0x43c506877b022e 0x75c0878a0d166e 0x28cc5128a3883af) (w 0x1e246258d688bdf 0x2400688c48d4f 0x1b0c50349cd801e 0x2b7e3548adf166f)) (q (w 0x2d1651189631455 0x2e3e52189631475 0x102c10c90251aed 0x42c7448b8f213a) (w 0x1dc43618b45072a 0x2a3a5a2c321003e 0x366a625cab7144a 0x401c4d38c558432))))) (q (q (q (q (w 0x42dc1c7814f0652 0x2f7c68d85ef1442 0x15e45a28c4b0f62 0x2d1619087710316) (w 0x53c8038a5d134d 0xf0c4c88a43071e 0x2e2c232840b0432 0x2b7c1908771168a)) (q (w 0x30545764a5d803e 0x1fcc52e4b4598e2 0x100260ac64d14bb 0x1fa44fa8ab10d86) (w 0x1ef450489fb1422 0x2974322801f0ee2 0x100608b81d7182a 0x42c33786771891))) (q (q (w 0x1d6c2a0864f20f2 0x1ef40a7838f0c8a 0x1b0c08b8c1514ba 0x3e7233bc1d7003e) (w 0x2e3c5d18bdf07c2 0x62c2bc86c30cee 0x75c60a8a5d003e 0x26ba33bc401022e)) (q (w 0x427c4948c5b0afe 0x156462583210f5e 0x29743ad85410c9e 0xe3c33b8401182a) (w 0x15fe08b814f03ae 0x377463890e12069 0x1d6c3b88433211e 0xd8c4b4814f071e)))) (q (q (q (w 0x1a9c56444338652 0x41e2353cab9155e 0x3d5c62344338866 0x17bc5ef8c4a8fd3) (w 0x62c2bc86770afe 0x100408b81d7182a 0x25fc6f98d548803 0x11942a085791f3a)) (q (w 0x15fe3ad838f029e 0x15fc5d18991171d 0x15fe00f86c315be 0x15fc35484651895) (w 0x75c52e8c150802 0x318449a4401822e 0x45c08781f08aff 0x43c5138a0d0666))) (q (q (w 0x124c5a141f1822e 0xe3c00f8dcd0932 0x91c5114333829e 0x91c51d449398d2) (w 0x1fcc0f844999472 0x17be7138df883e3 0x2acc36286d11575 0x156450680e31cb2)) (q (w 0x2b040f884010906 0x28320f8c7f3021e 0x1fa455f467788ca 0x1914353843312a6) (w 0x42c1ca87710666 0x1b2422686c70926 0x1ef40f881d7003e 0x45c2ac84010906)))))) (q (q (q (q (q (w 0x12645ef8abe8667 0x62c2bc833312a6 0x1b2422686c7022e 0x7c200848303e2) (w 0x2ada08bc55903ae 0x113408b8e5908ca 0x7c40eb801f0d92 0x45e2ac84010906)) (q (w 0x45c08787f314ad 0x7c6235836683af 0x1b1c527824714a1 0x91e4fc84830d92) (w 0x28b2199c77116a5 0x8344e1833307da 0x3f3c32290090786 0x1ec450a8f030dfa))) (q (q (w 0x260404481d714b6 0x7c1238a4913f2 0x45c2ac810f14ae 0xcce1c58f5c848f) (w 0x1b0c1b3cd1b149d 0x1ec41238a5107db 0x295c00f81d714b6 0x109a123c117021e)) (q (w 0x3a245168c170dd6 0x294478186fd0c8a 0x27e450a87710d86 0x7c0eb8a5b0f62) (w 0x91c08b810f14ae 0x75c52d87b106ce 0x31bc5ae4247822e 0x12e21b3c789057a)))) (q (q (q (w 0x19b438a8bb909aa 0x2324239829117da 0x3e4486481290232 0x10064fc89810112) (w 0x7c4390829d1a3d 0x2f0c6c785330dfe 0x7c608289a51daa 0x1c8a0c2c5330309)) (q (w 0x363c29b829d8dd2 0x1ecc3da90bd030a 0x7c430689e0884f 0x27e421384010f92) (w 0x305c4e18a2d02b6 0x3c0c37e8645041a 0x6940eb8a5b1b42 0x27e45248a51084e))) (q (q (w 0x7c34586c90d86 0x91c087811714ae 0x1a743a48d1a821f 0x293c37189f904da) (w 0x43e1238117021e 0x1f0c49d846b1c3d 0x364208bc7410f66 0x41fa0d2c6fd0dfe)) (q (w 0x3f3c20181d78dd6 0x1bfc77e41f196ee 0xbe4177871a848f 0x1c0c0c787e485df) (w 0x1bac3748c1717aa 0x1e343d88b770f92 0x10068418daa831f 0x3a42201c7f7021d))))) (q (q (q (q (w 0x35444fb823b179e 0x283450489f5021e 0x26f40f88ca2884f 0x35444fb810f1a82) (w 0x237c6108a108867 0x1b1422c8343187a 0x281a1a1c77f0a82 0x35444fb83430866)) (q (w 0x28342138bb513ea 0x109e3bd8d448687 0x3e22219c3291e09 0xcd47df444d8cb2) (w 0x12662e98cba8927 0x3f1234ec77f1f15 0x175c5a346a78eba 0x1b462e990548d53))) (q (q (w 0xa4a199c75d0665 0x10646af42938f22 0x1fa63318e288833 0x38ba494c5471fc9) (w 0x1dec4ef49538ece 0x105620a843892ff 0x412a21cc78d205d 0x1d9c1a349df8b66)) (q (w 0x27862e28be0868f 0x282a52ec5ad200d 0x1dfc30b4a0b8ef6 0x29563bf8a548c2f) (w 0x316230ac3350c29 0x105c56d4ab18b4e 0x20463be881095b7 0x2c1a56fc77b1d79)))) (q (q (q (w 0x9fc16e4b078b5a 0x2d0e0818ecc85bb 0x2bca5a3c5a71855 0x1dfc4d34af38efe) (w 0x2d4e3b28db8934f 0x25fa051c23f0145 0x8f4058497f8d8a 0x2d7611f8ba68163)) (q (w 0x2d0a16ec77d05b9 0x1dfc5a34b438b72 0x229e45388ae968f 0x39c25c7c42b19c9) (w 0x3e925d3c79f0e86 0x3382332c6650cba 0x100c3e54bb58e56 0x2ee616987c68f97))) (q (q (w 0x2f3e564823b1455 0x27525efc10f17b2 0x59e547899902ce 0x1afa5e7cbcf021d) (w 0x2f7c6798b4702ce 0x2f645158329070e 0x43c3e585411ffe 0x1f343da857c82cf)) (q (w 0x1c1c39046bf8f92 0x100c0b34bdf8a66 0x1374740835082cf 0x239c46f881b16b6) (w 0x100c7ff44dd8ed2 0x1cac85d8c4897c3 0x2afc3a086ab06e6 0x2bd45ec8c1d0f3e)))))))) (q (q (q (q (q (w 0x8e47798c8f1076 0x1dfc2a0814f071a 0xd0456480bd17c2 0x1f2c087816717b2) (w 0x100c5ec8a8f21d2 0x32f436281ac82cf 0x43c5ec8be19592 0x2ada3e5c7cb02ce)) (q (w 0x120c2ac8bd9174e 0x288a0b3c7cb02ce 0x100c0b347cb983a 0x2adc5f0810e82cf) (w 0x59e60481669447 0x8ec5f0c18f147d 0x59c2d6810f1582 0x16b408781671092))) (q (q (w 0x59c5138167132a 0x97403f8bf08477 0xc9c19e835314ee 0x429c5ac881b1766) (w 0xedc56788db07ea 0xfac4da87f71866 0x1da42a085790ab2 0xd0c0b3810f144e)) (q (w 0x2b3a0b4c23b02d2 0x43c0b387f702da 0x1ec484b85e28477 0x8ec54587f7159e) (w 0x5a451f8cf3136a 0x59c2a08a27021e 0x224c1d78ef68477 0x157c5e488db0d1e)))) (q (q (q (w 0x203c26e8ad71bca 0x1b1457f876909f6 0x15041c383291762 0x299407e87e6875f) (w 0x36c435f43eb8e06 0x17b432283eb1c16 0xebc0aa87b102ce 0x1b1454587f7159e)) (q (w 0x128c53a823b1576 0x15e47ee8ac10686 0x5a451f8cf3136a 0x59c2a08a27021e) (w 0xd0c20188d28477 0x33cc4da823b1566 0x289c0b48a3f0a82 0x2b3a0b4c167021e))) (q (q (w 0x2f8211dc1670806 0x269a1a1c23b02ce 0xca41e4815b070e 0x5a44e8864f0686) (w 0x5a60b3810f144e 0x12f21a1c1671419 0x434486443af80ee 0x178e71986b289bb)) (q (w 0x43c85d8bb5168d 0x56c2bc8fdd0f62 0x59c11d818f147e 0x40dc1968e2c8bdb) (w 0x24ec3a38a770c06 0x2cd431381190252 0x420c04488af07d6 0x56c0a789d1132a))))) (q (q (q (q (w 0x63c51f8da10f62 0x35d2196ca0d18da 0x1ec47838ab32176 0xcb42bc818f1fba) (w 0xffc0b4823b1516 0x2742457c167021e 0x2e483d45ed8bda 0x2cd45598e0b0eca)) (q (w 0x28fc2a08f0707d6 0x2834545832d031e 0xffc0b4823b1582 0x22bc3228167021e) (w 0x234c32789d091a7 0x2aca457c167115e 0x7c441b8abb0d8a 0x56c0a789d1132a))) (q (q (w 0x2aca469c18f147e 0x2aec3a186c51e76 0x1ec40f890830c4e 0x17b40f8cc6d1b42) (w 0x2b0408784a3115e 0x59c0b4823b141a 0x1cac81e8b3a8bdb 0x116436290cd1566)) (q (w 0x17b43228f031576 0x22bc46981f113a2 0x63c51f8a0d0946 0x5a408781671582) (w 0x65a0f8c23b0f62 0x207441d45ed845e 0x43c1ff832c8c4f 0x59c545823b02d2)))) (q (q (q (w 0x354c41b80b8903b 0x63c51f838d132a 0x5a440e8a8b1582 0x43c1a181f10476) (w 0x42ec535481d82ce 0xe344ca88371566 0x63c4698a3f1fba 0x7c41a184a3103a)) (q (w 0x43c0b4823b0f62 0x169c0b38ac10af2 0x5a6082899e82cf 0x1dfc762873b1921) (w 0x328c08741f1829e 0x8ee5068bd90b4e 0x26620b4c16912f5 0x35445228bd9179e))) (w 0x302408787f702ce 0x3439966 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(15,66527433515093),(17,124521868339641412000743429),(21,53198824209243672341971077),(34,13208413748962577801223),(36,130868802688602808906743815),(54,1040440377856123049),(55,7969714099905612619911),(57,5030552625516973389041000359534712),(62,614083549412826601206813065336),(72,3166850113202627106908418604445470220431294481),(81,58337017237562972502655108),(82,1067447680156934276),(87,9961593115210722435078),(88,6383334645262242160775),(89,4422080338314117699579800034803847),(92,12806838611272645356257860649059975752742731943330293832146966),(94,6235476935654773530676),(104,62870636653085369849487502),(108,86441664369572614550757395),(109,1121515609998917656),(113,74959636293042663672438869),(115,896324638145159302),(122,14942159953224739758086),(126,1148522920219582623),(127,9335043399329269391513),(128,981897982156251301),(135,1139459090075525184),(138,1035934029382475910),(139,626473529124235777758578942072),(145,126035128804232467466305562),(169,631425893744291605374141980792),(172,76167972019532010070442038),(175,212945636025492529259076435972),(176,9371662145907978174590),(179,1139476682261569556),(180,756690509506453525),(182,77078356169953621591711864),(193,1148524019194241177),(194,127007486189744),(195,954848893111279751),(196,1040440377856041110),(198,8701411239907704825711267949256729),(199,1148557009844887672),(210,1076487319165960318),(214,51081027056884454653599809),(224,77078171346688926078730264),(227,136901278285876),(228,75566055071195379098968221),(229,9224371956933029240979),(235,9408979018602543169695),(248,17282053251296826546188015769621938201),(262,9408843892471847182400),(265,8191250673024489439367),(267,164716274055689075976741786635465931300884),(271,26296534901074886576562205),(274,693273021577870709375000322068),(276,140204712886445),(285,1139503072755245141),(288,1393954483208468545276599381456186535232176150),(291,1108012517094449353),(298,262471398990104467995925585926),(299,93393799624234754296659988),(300,995412079304810661),(301,16980345005),(305,1315106069726666756),(321,1324087980348203014),(322,1324114368627269638),(329,127008761110703),(332,1035925232349929606),(334,139102181236912),(336,628943362175325446270681645182),(344,1324114369768120326),(345,1806001728584532012),(348,1071976571437711533),(350,12483674284),(354,307041168638452088749129244700),(355,37480722203628425615786021),(356,107598678058756990325727277),(360,52292129844540398049067155),(365,108203214755541699464142895),(366,886458763716739079472035536943),(367,86441664311034065799340054),(368,136354877857879),(370,93696104703966975552249871),(372,9408830375071331418176),(374,126941269622481847775969294),(375,15839125671),(377,9408965512751396298927),(379,113260906135695),(391,9150454357554480742416),(394,9335173997121393336384),(396,14647012062339038109700),(398,139102180974737),(405,3434472669205577010997255577311419462680887300),(406,5172640921551871632540930417549335),(408,77078356160939276384059550),(409,11363739317949035880468),(417,76473745474496491858616405),(419,93091014645394101443641389),(421,11363464596172608667668),(426,136905774579798),(435,9408879933363091505321),(438,11437260579666835849238),(442,6715326459403781218327),(446,104465886920854),(450,74357424277872794607698088),(460,1139547060535541880),(464,14905446628856175190060),(468,1376313),(471,7969930299079226761351),(474,136904633532470),(480,93091014645394101443600404),(501,9408839390522091315359),(502,76473782327419806031863872),(504,9187302802008508194966),(505,16711131190),(508,631425893670432554441829171358),(512,77078356169938776976777336),(513,1139480530619392085),(516,1031430429688012936),(522,30225949719762040749342724),(524,32039670540121858879045636),(525,1040432130579153043),(526,108311694327940),(527,109411205955716),(528,116008275722372),(529,124804368744580),(531,103366958029716727928602697),(537,93090424349583742872231965),(539,25390246441303524251942918),(540,9408965508355497320620),(550,1148538315932745878),(551,1026932878649892996),(552,1026937276964839556),(561,12027664488512367419398),(562,140204712665257),(563,15053002578593220976646),(573,963883583378350214),(574,1035941177416278150),(575,1035945575462789254),(576,1035945575865442438),(585,959367338091946117),(588,999917329071923353),(600,626472923406834755950917910592),(610,15053020595190753755202),(612,112709740839044),(614,140203236368577),(615,113809252466820),(617,120406322233476),(618,125359158239381),(622,1071971072671555732),(627,126035128835749417312296977),(637,1842008532686258180),(639,1139541010806137001),(641,108203214755541699263078479),(643,77078356169949220726612088),(661,9371972920119111884869),(664,16980582629),(677,14757800630218742456338),(686,12544200349672429617172),(689,63140865368410444705342629295335899156),(690,129756131041456),(702,139104127238318),(703,13909115278344526790676),(704,12617996333166656798742),(707,10367493556174091501590),(717,999917878962077846),(720,9408812373322373521543),(737,1117009261793714201),(753,93998336375069806460190758),(758,693273020766173422891324063764),(759,139103590424753),(760,1143995677668720692),(765,1270082716897075218),(766,119860593524904),(778,77078356052838589461323934),(779,933433389199257004003780124697),(787,84931392511760914035556374),(788,1148518521837527190),(790,65289410733093407115231364),(797,76776124724056061893648510),(799,138553297895580),(801,3088737),(804,14610393321811133169730),(816,7969961827575153287318),(818,9408843892469632532504),(819,9335047910077265846336),(820,139652943757470),(822,130857387475110),(824,9187509989583680348329),(827,1148557009844969592),(834,1040435979809554582),(836,15436906723),(838,6896306497859711949325325142630420),(843,107598678058756989990314020),(846,11437373169657520111635),(848,1130533264211607716),(851,13872496536165005320245),(852,8191322753158112985223),(861,1031423831812808851),(863,16980345006),(869,37480722203628425615786028),(871,1116978477548675157),(872,968391028141875336),(873,1328598175166021636),(874,7969952812676565639318),(875,972891882211819653),(876,140204578291884),(880,1639378441399271468),(888,1135037413527748780),(890,314470321470415540720478142508),(893,1648386740299874350),(903,1144045712428351662),(914,11437508280944943357974),(919,102763085514801162939441172),(921,140203236270257),(923,1031448572972146821),(927,1040449724912705683),(939,138553766912117),(980,102763306875727848363696148),(981,981897982156128310),(983,9334921782893245693982),(989,9076816018191502762162),(991,8523359642337515217046),(997,136901278089268),(1011,140203706269886),(1012,140204712845471),(1018,106115691372716),(1021,1040437629077069993),(1025,1751936540138848260),(1026,106113543676049),(1027,1769950938648330244),(1028,1787965337157812228),(1029,38387674831768577091616788),(1030,869278299422949400),(1031,1823994134176776196),(1032,289711218490205055511922262038),(1033,9924825742699498405954),(1034,1751958533056086060),(1035,1032474637598514425730978979908),(1036,3514653),(1037,3547445),(1039,1769972931565568044),(1040,21763099804354644795244548),(1041,106114214781081),(1044,767558489734897463723427094553),(1045,3318031),(1046,3350799),(1047,3481873),(1048,3547409),(1049,128452426897000134244352014),(1050,1004424227167240348),(1051,1139536611954204825),(1052,76169447754543311553478708),(1056,3514649),(1057,3547417),(1060,139654620708929),(1062,3416349),(1064,9371635122109512581172),(1065,3547421),(1066,7859258841835083341957),(1067,3514655),(1068,3547423),(1070,3219749),(1072,3252519),(1074,3350823),(1075,14499618272979467206722),(1076,139103590539433),(1077,1783483730447679532),(1078,14942340130748496445506),(1079,1819512527466643500),(1080,1842030525603495980),(1081,126035018231867610875183154),(1082,631425893670414552137746186398),(1085,143615855595693014157250052100),(1086,14757962780698666025018),(1088,2531609),(1089,3449141),(1091,8449581680390435315848),(1092,84931318742799567664070676),(1094,3449143),(1097,3547447),(1098,631424381959580060912008224888),(1099,9076667379610442629270),(1100,3187007),(1102,311992928795602618697247981598),(1103,1144044063160664238),(1106,14499708363666732302394),(1107,9408979010355534831764),(1108,77078356169952519932584056),(1109,9076798001594171465878),(1112,9372085538152712339582),(1115,3449161),(1116,3481929),(1117,3514697),(1118,1134993975838236759),(1119,106115154444460),(1120,14610298737421724516418),(1121,1026900988382969956),(1122,900800198816596040),(1123,954843394345042004),(1124,864771401797632064),(1125,1040453574143418569),(1126,623987674226953477861527462021),(1127,1134987379439861884),(1129,42374274429346886935852273620444848151),(1130,3449173),(1132,3514709),(1134,15237542093418975084594),(1136,108203214782563847118823462),(1138,129757204816048),(1140,1143994578694602878),(1141,963850593599782998),(1145,3514721),(1146,819735405523927094),(1148,1035908187637710950),(1150,3514711),(1151,3449189),(1152,3481957),(1155,3383655),(1156,564564738657337360201624387716),(1157,3449191),(1158,3481959),(1165,684627416702812184),(1167,981897982156111924),(1168,124826092412252981700476978),(1169,76473007717332334281031812),(1170,1139531116745236680),(1171,569517707998579924663146971289),(1172,103367511418528140332621849),(1175,102763306749625409194074141),(1176,3088743),(1179,106115154485417),(1180,36573991003988746660413476),(1181,1117012568181407864),(1182,887309742174822532),(1183,9150409303414520447096),(1184,93694961046367352297766943),(1186,3416445),(1187,1040455772025577638),(1188,125908041703600),(1189,3383679),(1190,1040435979809603759),(1191,1148557009106772159),(1193,93091014604860055328292869),(1201,140204712976577),(1204,1491011),(1210,1139548157631660191),(1211,76473782331953645382516760),(1212,8523364151435908554902),(1215,13208364209366677250121),(1217,62871706577752443885592712),(1218,1040455772025577641),(1224,869299743725363369),(1225,140203236565190),(1230,9371815283689679470646),(1245,1121518367436087446),(1250,711649014467035166),(1254,981897982156275784),(1259,2576121061911433025961610363322393),(1260,1031445275377049801),(1261,1031441426146336915),(1262,13208413748962578186278),(1263,12618144951403463237657),(1264,299617156656046268773577433113),(1265,13208413752811003355174),(1266,140200685854865),(1267,6494042136800291659911),(1268,1139529467276435661),(1269,7969961830873688367239),(1270,968374537145360519),(1271,1031442526463713481),(1272,3136252768093556908040),(1273,93696104744499372198453273),(1278,2454463747326441678224943078383636),(1285,124825428261900238379884582),(1291,8486371568701846921253),(1292,1031423831812767891),(1297,42208120932363857408717542432426336329),(1298,139103590490305),(1303,7563957791726800871560),(1304,1148518522240204950),(1310,69823362113463882702135449),(1315,125358553636981),(1322,886468435123296014099766763527),(1326,232759024658426834214059188244),(1327,139650056855604),(1329,140203572125872),(1330,140201625723056),(1331,869295345141883030),(1332,129756399526064),(1333,2843685336388077439678475757731278826150371350),(1334,15839387824),(1335,9371972920119112179817),(1336,12101532526851450413073),(1337,67),(1339,1116972980930379896),(1341,1144052852139696193),(1343,139654889152577),(1348,1040435980078080166),(1356,981901280825409620),(1362,981902380337037398),(1368,31133566520768538924982345),(1377,968378385771577497),(1379,1135013219707879545),(1381,16577372324),(1385,116561655308377),(1386,869296994006646920),(1388,9335169515514951041052),(1389,262474421489161483201370275844),(1390,99517144998021),(1391,2231322579063310946033274303594518),(1392,140200686117036),(1393,3416421),(1394,1906764406486890619787100750528520),(1395,3210048751587784073224),(1396,108313439240333),(1397,1540278906014392345),(1398,11363577188362450542617),(1399,9408812373322977894598),(1400,3383639),(1401,1906764406487333341657515841339414),(1402,3383607),(1403,19607897943394122334570776875350802452),(1404,2393542236369772647757286555721750),(1405,30225580658762184805892100),(1406,16711680168),(1408,1148524020133937302),(1409,140203706269907),(1410,12618117933655130808342),(1411,2393557092255555536847344857432084),(1412,84931392682915844300881942),(1413,56830784658964547859598668365763633174),(1414,93696104730989123407880214),(1415,93694961032856553415680031),(1416,140204713017564),(1417,287233222348656069942127542292),(1418,9408839395470833500310),(1419,1148536116774953113),(1420,136902083592256),(1421,7969952822025367494789),(1422,762606125262424593148619759641),(1423,11363568183911840456729),(1424,693273021061321325871452291079),(1425,1067469668241670228),(1426,139104932896988),(1427,106115691282591),(1428,7969862721992052097160),(1429,108203214782563847118823494),(1430,8006751685094735937600),(1431,1121515614495211592),(1432,977365239832674376),(1433,977347095474798616),(1434,17114833116),(1435,1035920281392980069),(1436,2531613),(1437,140204712960220),(1438,15089819494548301324294),(1439,12654889823513166348320),(1440,1035927981732978822),(1441,299616552193145460409961259033),(1442,762659319474357768217977626628),(1443,26297272815875480969691167),(1444,9408965514402811355295),(1445,2393596711475411687861041419141193),(1446,1130524467044843668),(1447,36572293687334791633207316),(1448,139104999874717),(1449,56494340006368608151984496294695583748),(1450,106114214781085),(1451,881448370657337257603008897060),(1453,3416405),(1454,7121258456903845126292),(1455,8449581680389965529224),(1456,139103590695108),(1457,8006751703236677795904),(1458,11363739315200122454036),(1459,19275672069133640936976286897315938316),(1460,968378385771675798),(1461,77078245336345900074999960),(1462,8523368657784919367830),(1463,2793757),(1464,19275672131039408277628379748389519372),(1465,9335025395928628043977),(1466,990910129817165977),(1467,17114833132),(1468,8006706667240404090934),(1469,106114684649631),(1470,65289927250955013417255044),(1471,12986917703841495646235),(1472,16577372308),(1473,106115355779241),(1474,76473007717343880562614441),(1475,7822288786995836600404),(1476,7969952819276588228756),(1477,12953395360),(1478,102762421323925919114084425),(1479,102762421305909871135760404),(1480,9150274193224595308596),(1481,16980418780),(1482,16980476083),(1483,262470492037476332793191841836),(1484,140203773083820),(1485,972887478728573000),(1486,103366404595866019574505497),(1487,12147990675),(1488,14295670931),(1489,12953567401),(1490,968384434159108228),(1491,1139547610292060360),(1492,1148524019664019609),(1493,139103590645956),(1494,3088693),(1495,84628017489329076144701465),(1499,139654620700759),(1500,139104999547045),(1501,9335025395928627650708),(1502,972890232944377992),(1503,105015844151461),(1504,3416373),(1505,16980222109),(1506,99437395542479395497361416),(1507,2793781),(1509,124522606299482950872514580),(1510,977365239832690760),(1512,1139536611954204808),(1513,855784546259771542),(1514,140200551833772),(1515,17114800344),(1516,2089209),(1517,106114214822024),(1518,16980344941),(1519,113812943798447),(1520,1148557009844371510),(1521,139104194699472),(1522,7969961814377993674887),(1523,125907840344228),(1524,1107986124788383795),(1525,138555176239228),(1526,1040442026653720711),(1527,1144045712428294318),(1528,95119098544264),(1529,869294245496037512),(1530,139102180974761),(1531,36572293687334791498874900),(1532,130853696282789),(1533,130853494923400),(1534,12282405012),(1535,12618117933655130685462),(1536,106114214838408),(1537,106114684526745),(1538,3121509),(1539,9408974511706863960236),(1540,2039897),(1541,9372022476213258363054),(1542,1031448573777617060),(1543,93091568128783305247465492),(1544,136905708183753),(1545,1148557009711120606),(1547,1148557009173799084),(1548,93091568025198314727579684),(1549,869295344739131545),(1550,2040039),(1551,12953444519),(1553,140200685994143),(1554,1139531116677685405),(1555,93696104730989123407880230),(1556,107598678076773038304157764),(1558,9371648620261259255829),(1559,100617461932165),(1560,9335160511064878760114),(1561,12544182333624451244061),(1562,139102986428593),(1563,140200686051497),(1564,8412616123095850721344),(1565,105565331103798),(1567,9150409306713055330424),(1568,693273020434010430175254290440),(1569,16711868629),(1570,11474298200596664598550),(1572,19275672138467955724196192034754838548),(1573,9372085506261505572936),(1574,232759326963731764562383650841),(1575,16711483446),(1576,990878240020201493),(1577,15973351533),(1578,106114683756577),(1579,139650191564854),(1582,139650862661757),(1583,69521204585161854402232454),(1585,1135037963283333292),(1586,15973351505),(1589,12282405028),(1590,17114833101),(1591,1040433780048076967),(1592,11363577185613537116185),(1593,139103590449316),(1594,9408830389920510238877),(1595,864791196093325337),(1596,93090424309049696622772249),(1597,314463369482712331315556114457),(1598,8449599696438547423365),(1599,99437395542479395497345032),(1600,756683907134595081),(1603,12886278271),(1604,105563585519641),(1605,3136252768093556908054),(1606,102762974708232082421948436),(1608,1785067471473744751977227037753366),(1609,9076798003793396162710),(1610,19275672138467955724088101795205906440),(1611,68916741666347340694462600),(1612,869299193499607185),(1613,9150490364358582894712),(1614,1126004372998119578),(1615,1148557009711120574),(1616,1540300897388240966),(1618,1031448573777313925),(1619,103367511405016790554009622),(1620,693273020434118520414937350149),(1621,139652339400799),(1622,9224480046622218576019),(1623,9297978755151536250903),(1624,9298185943824139755625),(1625,16711753881),(1626,16711868569),(1627,9150287705672744869909),(1628,129757876101284),(1630,139654687866982),(1631,136902083584064),(1632,93998262389909286474366996),(1633,972895731307806868),(1634,1148557009710866622),(1635,107598678076773038303895588),(1636,77078171553884201188122744),(1637,15973589168),(1638,1022571721747150195846537592854),(1639,841837009925958029095454613524),(1640,7822122132367738052740),(1641,9076770979996407218326),(1642,102763306749625409193877524),(1643,2150128559605231334346751075393563),(1644,1866199586675050474065357273464840),(1645,77077544414117043620905126),(1646,972895730301067411),(1647,9150553435095270719608),(1648,2393611563733162676467502080507924),(1649,12148162581),(1652,12953313425),(1653,125356876406952),(1655,1107994922022486151),(1656,9076770979996205637767),(1658,287228385649131817761157406740),(1659,21103725755664602793293956060455157782),(1660,12953510048),(1661,12953321631),(1662,389300641935207681905832873525591345864708),(1663,972894623742074901),(1664,9408879935012627415209),(1665,16845807764),(1666,139102986346644),(1667,139102986346517),(1668,841875697950393032850553847876),(1669,963870386419851397),(1670,1035941177416278183),(1671,959372835650085017),(1672,13909268418326325411862),(1674,9224227823600260079773),(1675,1148524020133937318),(1676,12147826821),(1677,16980590821),(1678,86871888756769),(1680,139104060088484),(1681,56497220306621171344277607955120693330),(1682,77078356079876674463203382),(1683,1139516820744831124),(1684,7969952822025031950489),(1685,15235195044),(1686,99139185693987379016704008),(1687,124806717800596),(1688,968391031027835033),(1689,53199119357155448965939336),(1691,13208332683068834390054),(1692,1148524020133961878),(1693,71939277558301698171330705),(1694,130870499888153826834022420),(1695,9150485846462082768921),(1696,26297272851909225791004703),(1697,7969952822021810364549),(1699,869295344537821334),(1700,1148553159809417388),(1701,12953428128),(1702,9408947485157673500831),(1703,16913473601),(1704,2039991),(1705,5172640921551871582994739930275960),(1707,106115154313361),(1708,1117009263874220057),(1709,12148162693),(1712,102762421323924269040902169),(1713,1866199586675050582155596822380552),(1715,1032496700494722392713417367620),(1716,1148557009710989502),(1717,1139536064815734952),(1718,9261373529272213880982),(1719,9408654724793481027741),(1720,12544308437712955416644),(1721,1148557008100319422),(1723,869299739899117598),(1724,693273021504043187489376247827),(1725,77078171589914098054824056),(1726,77078356169944825700270200),(1727,157906306158329487247986210662206088093716),(1728,9297983259302731743356),(1729,16980345019),(1730,1148557007630377119),(1731,725166955476254736),(1732,9408812373322977894601),(1733,9408979024651333779576),(1734,9150589481488032718968),(1735,981897982156210240),(1736,1144034165945630846),(1737,869295345208918175),(1738,869283249304879120),(1739,76774722469722402436710526),(1740,767558489956262898957153460249),(1742,990910129817329812),(1743,9371648634557662142485),(1744,17114833069),(1745,140204712665279),(1746,1148524019664019613),(1747,76773910781469505353924624),(1748,129757741736132),(1750,9371761233895671971940),(1751,9298127387684947132540),(1752,140202632143007),(1753,8376892688969619483514553105850423),(1754,20106967047813608386982015733418360868),(1755,1022566885453503851782761398294),(1757,77077839584549018143350918),(1758,113944505377854945593819144),(1759,20106967047813607907177487843408920584),(1760,1148557007630295199),(1761,9298163434072474353694),(1762,140203236393136),(1763,107598678076773038438522948),(1764,1139521219596640401),(1765,16980345011),(1767,140203236507838),(1768,1071983720075550921),(1769,1148544913740849353),(1770,990910129817288852),(1771,905332389907144840),(1772,9408956501705730130040),(1773,108312969494662),(1775,1139546510713069736),(1776,135805055565988),(1777,1040449725718405270),(1778,15053020596840490975298),(1779,968378385771700374),(1780,76170185763930494244798588),(1781,65893578449967793822720146),(1782,16913006713),(1783,623997346740324037168890609694),(1784,1144020420103487504),(1786,8043748802220925706372),(1787,9408947485158948462749),(1788,12953534641),(1789,126456051982423),(1790,106115154444463),(1791,106115154444447),(1792,7969961829224622252167),(1793,139102516584605),(1794,9076694401208206639236),(1795,9076798001594171441302),(1796,140204511649982),(1797,9335169515514481582200),(1798,129660762420795607546511374),(1799,1148553159809441964),(1800,1148548761762930847),(1801,812120101569158100485777981445),(1802,117110270763165),(1803,9335183041156771053688),(1804,106115624067217),(1805,345762444845550384554651485931335982948374),(1806,12987503175092125958176),(1807,1139545961158901958),(1808,12987449131896866013216),(1809,1117012568382709880),(1810,68916741670855888258367620),(1811,16980418747),(1813,16980590765),(1814,139104999653550),(1816,1148553160413659334),(1818,1148553159809269919),(1819,84930285846742924660236313),(1820,8449626715836416032917),(1821,106114684526737),(1822,74357461274957479163379847),(1823,15348114458274760884256),(1824,126034796825896133218549828),(1825,12953321617),(1826,881448370804924729788667142221),(1827,959376134184804486),(1828,968391031363379333),(1829,7969930301278451204229),(1830,68916741666347340694356100),(1831,7969952822025031950483),(1833,8117490718327281189009),(1834,1148555360443285679),(1835,140204712829133),(1837,117110136520861),(1838,7895918079571503816727),(1839,102763306749625409193877529),(1840,886400735277397600364078424137),(1841,107599010100150317097787465),(1842,136352864346137),(1843,12618036865012607426579),(1844,1067478469435760772),(1845,93695551342177711003418671),(1846,767558491468895913001336619015),(1847,28317776302989068642133190450579977017154502541316),(1849,1765480330611507246),(1850,1148547662855405744),(1851,1148538315999994054),(1852,1148553160413692102),(1853,102762421323925919113617413),(1854,16980582620),(1855,16711852233),(1857,140203236565158),(1858,139105000005852),(1859,110512261349521),(1861,17047027833),(1862,136900472676377),(1863,16912810105),(1865,136903493222486),(1867,74357129233564152391721113),(1868,1148557007630377150),(1869,1148557009710751927),(1870,2109620692288900960889202582781972),(1871,1107986124788383891),(1872,140204713099457),(1873,17114341536),(1874,7785431306752970793092),(1875,16644374653),(1876,103366958029716727928528918),(1877,1031432078955454612),(1878,1035950523265114246),(1879,4990042280206309504225034221305990),(1880,12953452607),(1881,5132063713272768898987655324475512),(1882,103367622112502831582208031),(1883,1035937876733272169),(1884,140204712665271),(1885,140204712829085),(1887,125909249466541),(1889,2393611563733015098010211117670422),(1891,2576153250166027710283027342082068),(1892,16711868617),(1893,12953264273),(1895,814619253580495464331171504196),(1896,1148557009912316094),(1897,2040023),(1898,16980336797),(1899,5132068658080680042310883386523671),(1902,12544240884268099248148),(1903,2353014557480190524965911041089556),(1904,139653278539876),(1905,3088695),(1906,9224480049372071608498),(1907,990910679573217413),(1908,8449626707038980866180),(1909,8449559153044570308740),(1910,108314043252870),(1911,693273020434118520415205924886),(1912,84628054252211733247762454),(1913,84628054292745229137264660),(1914,1531270607113789465),(1916,140202632265903),(1917,8117540287063193264261),(1919,1148544913740783817),(1920,125906229469332),(1921,140204511650014),(1923,17114833125),(1924,8523368657784919343254),(1925,9408965501757622247602),(1926,106114214764697),(1928,7933005268139210096788),(1929,8449581680390569533588),(1930,8523368657784315347080),(1931,140201625632927),(1933,1121513969188143256),(1934,1135026966690889852),(1935,1108012517094187174),(1936,9076770979996205965462),(1937,846786653651262990050518048787),(1938,628947896938632791211470209174),(1939,767558489956258394258014412822),(1940,93696104730988573517668377),(1941,92919873806472),(1942,972890232944361608),(1943,93696437024583479422345241),(1944,9076798002144061571207),(1945,8191327264457945718919),(1946,1648386740299874343),(1947,1121518367436087431),(1948,19608019637851744244579809760379093014),(1950,139103590695076),(1951,1035941177416278159),(1954,693273021061321329719944331281),(1955,2039875),(1956,130855843733649),(1957,792726454291079303),(1958,1139528917520589001),(1959,9335025395928627650713),(1960,972891332455989384),(1961,869287647956377735),(1962,8449599694789079015572),(1964,1130525566757953671),(1967,129756332302505),(1968,117112149426308),(1969,8486322021958314688646),(1970,990910679572709523),(1971,824251651548455047),(1972,108205022599511867673821254),(1973,140201759989950),(1974,7969930299079226892441),(1975,9371914347487110922366),(1976,9076798003793396162695),(1977,139654889193593),(1978,16711590036),(1979,103366958002694580072947734),(1980,1148524020133838998),(1981,1040432131183288470),(1982,1144036914724708510),(1983,117110270763161),(1984,2089338279360887753966861708214294),(1986,8449626718586067517589),(1987,9408960991561059467416),(1990,12550840484),(1991,125906632220841),(1992,127005338443912),(1993,1040435979809603750),(1994,139651399524424),(1995,1148548762367180998),(1996,140203236311206),(1997,2576128490155799620174094440783916),(1998,139652339318879),(1999,7261830582517546880698291272990726),(2002,981897982155882520),(2003,113643491687322916674248729),(2004,1022566885453503855081363529753),(2005,8154330174825319137437),(2006,693273020434118519865450110998),(2007,7859218291844841676948),(2008,16980476131),(2009,139650191532151),(2011,20106967047813607907177487843408920596),(2012,255046176938117856474140295190),(2014,74356907868128918665355417),(2016,881448370657337264749968695332),(2017,614082944839078682571887001748),(2019,139654620749944),(2021,1031442526463664276),(2022,103367511535625029246705686),(2023,140204712976574),(2024,140204444393673),(2025,16711852185),(2026,103367511405016791560675359),(2027,139654889177209),(2028,17047715961),(2029,139654890193016),(2030,136353804632183),(2032,999917878961823879),(2033,103367511432038389324652566),(2036,1022438075987951764),(2037,977398225181523992),(2038,824255500174696583),(2039,266401423530833523479219857332663364526229284976967724),(2040,1135017066924834897),(2041,1121515618521497624),(2042,30830043577577798159613956),(2043,1144036915731349662),(2045,76775497444674020832575662),(2046,130855843766437),(2047,16711139382),(2048,32038674285319895036256262),(2050,136905774579814),(2053,262470492037476332790507159556),(2055,15975272215088604815385),(2056,869299193499590801),(2057,7646760607675248525644175455338518),(2058,93998447118591790729068600),(2059,999917878961954963),(2061,1139540462325563548),(2063,96768366002309),(2064,139653412757623),(2065,1062975419295572101),(2068,1040455773166313607),(2069,14610298740171107565634),(2070,311992928795602618697113722910),(2072,792729753027149959),(2073,990909029500002437),(2074,11437373172956055117849),(2076,9076766458802244731033),(2079,693273020434127527614594883604),(2081,1062179152141161841785389129750),(2082,765073542712670575809599315990),(2083,1148555359906750654),(2084,1022566885453503851782761398297),(2086,954875284611965077),(2087,1148555358832697527),(2089,846786653651262990050518294547),(2091,7969961814378463568008),(2092,231979223474086450316355096172058013672210891461009412),(2093,693273021577830176428665282580),(2094,76472749255711228795732020),(2095,32040297616812779986280454),(2096,9335183041157710594168),(2097,119989097627488584571437060),(2098,108203214755541699262930991),(2099,7969952790685863182469),(2100,7933005268139679883414),(2101,9076798001593164652694),(2102,13960085615),(2103,815249400968585383),(2104,135805525598404),(2107,129757876101316),(2110,74959636504734939191738488),(2112,1035947774888738918),(2113,9408956492908697215096),(2114,138550545686580),(2115,125907236135081),(2116,113944468511401592092008479),(2117,28317999330864642225311628790999847736033885274134),(2118,9150337241971252297848),(2122,140200685994156),(2124,140200685936800),(2125,139654687866934),(2126,106115154387104),(2128,1148548212476879039),(2129,125909249401001),(2130,76773025234156882953797758),(2132,140202632208556),(2133,684616420914888728),(2134,139103590187077),(2135,74960153085638142573183096),(2136,107598678058758090038738980),(2137,9297920205609078169724),(2138,810733705034899477),(2140,140202632265839),(2141,16980590685),(2142,12483698857),(2143,693273021577830175329086578713),(2144,9113723013288842141860),(2145,12483657775),(2146,125906363785385),(2147,7261830582517546880699940540432390),(2148,99517480640660),(2149,136352327770232),(2151,1148524019999645832),(2154,2555893127108827505275501581492254),(2155,138555176779900),(2158,136899399237656),(2159,136899399229464),(2161,12953452577),(2165,1121513969187749961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721343 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288a251cbd9151d 0x2f642518559174e 0x302420183430476 0x59c0798f748687) (w 0x1e420e43438686 0x3aac50c8bd1088a 0xfae84183ea903b 0x22be35f8bc31c16)) (q (w 0x1c141fb81530fcd 0x2d1c4e888af02a7 0x63c51f83870652 0x4444da823b021e) (w 0x43c424834302ce 0x22be1a18a271516 0x179c7598add08a1 0x179e6368559196e))) (q (q (w 0x28fc2f38d530171 0xffc2bc832d17fa 0x2a2c560881d021e 0x3cc11d88af0686) (w 0xd0c087884902ce 0x15e444a87be8173 0x2aec08589950906 0x21244548ab30d8a)) (q (w 0x59c08889b5021e 0x2e4560823b01c6 0x141c4e8432d8686 0x3c0c1968a3f1a82) (w 0x22a455986c51576 0x4444da88490f62 0x8ec071810f02ce 0xcb605c83431582)))) (q (q (q (w 0x2acc41b88a9196d 0x234c85d8fdd14d6 0x100c56787b117fa 0x3cc2bc832d144e) (w 0x2b0411d80e302ce 0x2e62d380b90686 0x3642071cb371409 0x59e3a087b3048e)) (q (w 0x2e42d587ff021d 0x43e3a08f1e8173 0x8ee3a187510701 0xcb655b86c3157d) (w 0x23a21a1c08917e1 0x360c15e417982f2 0x1b243618a868807 0x2a143638aac8a0f))) (q (q (w 0x2421145078a0e 0x1f222d5c00d001e 0xcec1b345e78e92 0xa3c5ea8f930ea2) (w 0x20765ec818e8f7f 0x212611281491611 0x65a44ac0b91401 0x50e2a481431612)) (q (w 0xcaa2c3c587032d 0x1d9c1e0834b04c2 0x18bc31a85fc8783 0x47c2a88bba9153) (w 0x234e4158862915f 0x15da4d3c6390f99 0x288e2258ca5005e 0x291635f8311081d))))) (q (q (q (q (w 0x104a535c6871819 0x9ea556c40d186a 0x2b5e152901f05a6 0x2b7631786351275) (w 0x1d2c3d98b731275 0xcec5c1901e95ff 0xf846a3837f187e 0x1c8a584c28f0f22)) (q (w 0x4259bc32109fe 0x2612008c62f0c6a 0x21ba4c2c423083e 0x3fd25a3c3b10776) (w 0x47c53b4b598a92 0x160c1e98b589763 0x1dfc5788fa91b6e 0x2d660a7836312d2))) (q (q (w 0x2e5a5d9c5ff1531 0x11c5ff4bb589ae 0x5763bf815d06e6 0x10725e4c5b91a7d) (w 0x112c223800d001e 0xe541c88a568897 0x18c22d8ae4979f 0x2fc629f858297a3)) (q (w 0x2f4260ac4d9093d 0x153c0e44bd1829a 0x277a0e4c6390f66 0x2bc46db8b59008e) (w 0x3a5acc64d029e 0x53c1ba4c218396 0x18bc31a891e86eb 0x1afc1f28a449857)))) (q (q (q (w 0x30d62a49052948b 0x41f220dc1630835 0x144c0064c3d80fe 0xc8451e4c3f89d2) (w 0x1a163fa8684947b 0x2d1c07d810d101d 0x2b7457f87c8988f 0x2834190818515ff)) (q (w 0x1e945458c5994ae 0x16bc2d885a50fee 0x299456e87c898b7 0xf0c3d884050606) (w 0x207451f83871f9e 0x1f22630c96314ae 0x318456cc3b715b2 0xe1c1b88af51142))) (q (q (w 0x3f7451f815b0652 0xf0c40e89d114ae 0x15e47e7816d12c6 0x2b3c0b6c7b11516) (w 0x316c33e85af0b62 0x29da40ec5a50f4a 0x299402b8add1eca 0x342c12e8303054e)) (q (w 0x22840d7834d080a 0x222c57a80f31782 0x7dc1e48b0f19ea 0xe1c19480890af2) (w 0xfac56e41af947e 0x316e59a83eb8c6a 0x1624559845316bd 0x2244394876711fa)))))) (q (q (q (q (q (w 0xf240ad8b0f035e 0xe1c0448c5b13a2 0x9ec15641af947e 0x2b7459d90330452) (w 0x1f9a2c4c08914ca 0x1ba43898b5fa106 0x316c1f58b1098b7 0x42f45a8825307de)) (q (w 0xfae3d885890646 0x6d47d7812b127d 0xfac0d74c5b8112 0x1ec456c83ff0682) (w 0x1694630ca0d035f 0xfae1f58c5a98cf 0x1fdc5678c67141a 0x19cc33e85a507fe))) (q (q (w 0x2a2c2d989950682 0x207417085b10b5e 0x283419085888ce7 0x2b3c2c4ca57132a) (w 0x15c7b0467d8682 0x2b7262dc1b30ae2 0x15c62d829b17be 0x9ea62dc1b31a16)) (q (w 0x289420583fd056e 0x46c0958a770512 0x1f3c1a0857918b6 0x2241558823055a) (w 0x1ecc7114c678642 0x319c27f8b370f8e 0x319e52b8995141a 0x102c39186eb0fe9)))) (q (q (q (w 0x19cc633867c98d3 0x16bc54585b30b4a 0xcc2339c81d0b62 0x3024339467d8e8a) (w 0x215415a82788ce7 0x33ac3a687531c5a 0x343c512836106b6 0x3e4462d82aa903b)) (q (w 0x43240448153061a 0x54e513818f141a 0x1b8c2208da91e25 0x1fdc0a98ace90ab) (w 0x2a2c5c8881d14ae 0x2e42bc8995144e 0x16bc2d885b30b4a 0x54e2d287a50ce6))) (q (q (w 0x15ba339c10d12a5 0x15ba40ec62f0a9e 0x1094306881d0cfa 0x22e4476849b0cfe) (w 0x40b233ec8e315e2 0xccc81a83730776 0x20f441d8bc115ea 0x1dc40a78329032e)) (q (w 0x19f262dc103072a 0x8a45598ae10d8a 0x23b433f860d1676 0x25bc2c0852f15e2) (w 0x4264545824d08b2 0x62c1ff85790b12 0x26d44e882210c9e 0xd040ad8a0d1d76))))) (q (q (q (q (w 0x28322c4c9d11576 0x3ae451f85890382 0xd3a0e0c3ff0316 0xf3439488710776) (w 0x2bc47d4858307a2 0x42fc41e883b1782 0x52408183290712 0x7413145898c9e)) (q (w 0xd3c1a581dd0ece 0xf5c157839d0746 0x40d41b982e30b12 0x20ec4268bc115ea) (w 0xca41c48197107a 0x8c40c78a3f029e 0x22640e089950206 0x25644ab895b10ba))) (q (q (w 0xffc75d8801136a 0x2b043e781530f7a 0x14fc5dd41c185c2 0x7762c180f3136a) (w 0x20ec47e8225217e 0xf244f98fa91122 0x98e194814f0c9e 0x2acc63984411515)) (q (w 0x2c7c3b3825d1eee 0x2f04578834f0696 0x40c2f6883d1076 0x2d7a1d1c329029e) (w 0x2c4438283f70dd2 0xe8c4da86390d7e 0x1ec456c826313a2 0x20f45e08b1e84c7)))) (q (q (q (w 0xe8e08190bf1092 0x2f820e0c9630381 0x2aec52b8bcf04c6 0x3184545426385c2) (w 0x224447e858108b2 0x193c115815b1282 0x16261c3832906c6 0x42f415e86eb0e35)) (q (w 0x1c0c3f383f707de 0xd8c0d789251276 0x395c2c489d12106 0x1f9c07e871a835f) (w 0x2cec3718add0e06 0x24ea07ece572106 0x1d143818add0c16 0x395c3d88d690fce))) (q (q (w 0xe94159887c8cfb 0x10142bd82c31242 0x6e433e83c306e2 0x228c73581e303c2) (w 0x22145e08af51032 0x1f3c3de834f10fe 0x2aec3d88ad91582 0xe961c3832905c2)) (q (w 0x1d143818add0ae1 0x1c6a2bdcd690fce 0x2b74375867d8e06 0xfbc3e490bd057a) (w 0xe94079857b07ee 0x3f455987670d06 0x1ec40d786470cde 0x26542c489d12106))))))) (q (q (q (q (q (q (w 0x54c55d82e104c6 0x70452b82351cae 0x1c1458140fd941a 0x26d431c8f4f0d7e) (w 0x16244e8908301fa 0xb8455d8a571cae 0x54c0e08263132a 0x1bac288871e81fb)) (q (w 0x1c0c5ea8c13062e 0xfac492893b0662 0x283472b84010f1a 0x98c4ca80fd147e) (w 0x7041a081530af2 0x6be288872081fb 0x101449283031276 0x2bd40b688a10906))) (q (q (w 0x1bf456c8387161e 0x27441158fcf0786 0x395c3d88f032106 0x70452b80fd17c2) (w 0x1aac57587ae81fb 0x1b1c57a8af106e6 0x65c7db883b0d86 0x1d743b881030462)) (q (w 0xd8c1ba838b0652 0x24e41a48fb682db 0x2ddc4d786db0d86 0x7063ae87b11a36) (w 0xe2c0cb88810665 0x1b8c33e801084c7 0x97c73743039676 0x3ea41a69065079a)))) (q (q (q (w 0x24ac449881b120e 0x1b0c3418fa7126a 0x41c07b8303135e 0x193c11381c104c6) (w 0x1dc40b689b31336 0x25a41c583290eba 0xc841b183751d76 0x5741e8905e874b)) (q (w 0x3ea46db83bb0762 0x20ec1318af515e2 0x193c11090bf0206 0xca455c89cf1362) (w 0x5761b183750716 0x5740b683a5133d 0x3dac390416d9d76 0x1bac7d28ae10e06))) (q (q (w 0x395c59a8b770c5e 0x1aac35342638642 0x2bc46db892d0b02 0xe961c5887f1782) (w 0x5b60b6826312f5 0x2ae468d86c3155d 0x40c1188fb718b6 0x53c1c5875d0ee2)) (q (w 0x17c12e82a684c7 0x1d740e0819b069a 0xdcc13e881b1086 0x1b0c7d389351126) (w 0x3aec1908303135e 0xca41c5814f0ee2 0xc0e10c840e8383 0x267c1f483210382))))) (q (q (q (q (w 0x1ec43e782631362 0x2cd20e0c1f71d76 0x1c0c7d283eb8c5e 0xfdc33287e687ef) (w 0x395c0b683e90382 0x2ddc4a7840a82db 0x28147228b968383 0x117c35685471412)) (q (w 0x16042c1827f0cfe 0x2b8c5788db711e6 0x1e6c496892b1266 0x2ddc30680e30db6) (w 0xeec1d88b351a36 0xe2c3ae87710f62 0x28121fbc36312d2 0x21bc4ff825f10aa))) (q (q (w 0xf3440784591412 0x2c3c52a858104fe 0x224c57889071b6e 0x1dc43cd89351256) (w 0xd8c4b4838b0eba 0x2154071440182b6 0x3ec08684011d6e 0xfdc199834d01e6)) (q (w 0x8840ad83a508ca 0xe2c194875d0c9e 0x3ec23289bc81f7 0x3ec2328a0681f7) (w 0x3ec232899e81f7 0x22a459a40fb9d76 0x208c1a6c3e91e2e 0x2eea07dc16d01f6)))) (q (q (q (w 0x26940798af117e2 0x3e9c5a18fb71256 0xfb40b6c75d0ee2 0x56c327838b044e) (w 0x1a5431182c6874b 0x148c527867f0d22 0x12f411084250882 0x3d3c04489a50976)) (q (w 0x1ab429f85471492 0x160c229845f08b2 0x2bc46db88f30b02 0x24b4495893315c6) (w 0x25a43b887bd0f36 0x27e40ad864f06c6 0x1d741d2898107da 0x18bc3e443a58716))) (q (q (w 0x1ec472b8f171b1e 0xfbc6d082bc87db 0xfde1068db107da 0x3ec52883a51386) (w 0x27da07dce570f62 0xe9607d8eb908ca 0x1104317908710e9 0x27e452782e91492)) (q (w 0x1e343de86c30d8e 0x524113816c85d3 0x18a20b6c64f072a 0x20741148ee7127a) (w 0x8a64fc862f0a9e 0xcc4200cda117a9 0xba40b689810452 0x1e3452885791386)))))) (q (q (q (q (q (w 0x5b607d83a5145a 0x28b40b683f507d9 0x3db207dc0fb074a 0x42fc33f89810a46) (w 0x29244d2860d0442 0x293c3648b510f92 0x1a9c229899313f2 0x23f4479892b0b02)) (q (w 0x56c4488af51082 0x3f3c1e1838b161e 0x395c10689c30c8a 0x3ec3d88f0312c6) (w 0x5b42008a2c82db 0x1ffc07d8fcf12c6 0x65a07dc15301fa 0x20ec47e90bf03ba))) (q (q (w 0x89c81a8fa91122 0x300207ec15b0712 0x40c453b416d8112 0x3b9c2b8811b034e) (w 0x18343e4874b03bb 0x160457888ed0cfe 0x5b454584590a5e 0x104c126896f183e)) (q (w 0x1f4443942298642 0x160c3628b4b11be 0x1d54633853f1516 0x2acc34487670d06) (w 0xff43da83a71c4e 0x26d41108ba30452 0x265450683211806 0x27441ea815b01fa)))) (q (q (q (w 0x19341ff8bb702a6 0x1e541948abb159e 0x8a607d857906c6 0x2f045788fcd069d) (w 0x40c0cb883d1076 0xca40a783890462 0x14b405780c485d3 0x2e5c4158065011a)) (q (w 0x117c2a38b471cde 0x16042c183d30502 0x2bc47d48db7105e 0x65c41d883f15ea) (w 0x40c1dd83b10286 0x9144da896f05d2 0x2b0453a8219047e 0x53c0fb83290c9a))) (q (q (w 0x20ec77840658712 0xf0c31c8fa9136a 0xe24032840f148a 0x208c1908995029e) (w 0x8a450680658c9a 0x3ec5678bb702a6 0x29a45fa40af9576 0x1f342058add0fea)) (q (w 0x1482062c32109fe 0x1c1c05d846d1c46 0x3b9c49d841d1cd2 0x2e4c3a587b30ade) (w 0x1f3445786bf0f92 0x283205dc6391786 0x2be0578a3f018a 0x2c244ca82e9147d))))) (q (q (q (q (w 0xf5407e42299046 0x32c15540fd8c9a 0xa3c84e8b37049e 0x27444ca80fd147e) (w 0x9f456b40cb8642 0x1c6c44986e306ee 0x2b7433f86ff11ee 0x7741fe40fd8c1a)) (q (w 0x3f43e4874b0f6a 0x25bc194815b0a5e 0x2a2c51e824d147e 0x2e8c62c83c30826) (w 0x2edc1a083210196 0x884567864d07fe 0x15e433480bb136a 0x417a05dca0d13a2))) (q (q (w 0x3ea46db800107a6 0xec40cb883b16b2 0x8a408182310776 0x53c352864d1582) (w 0x26545848a3f0712 0x8fc52240019046 0x450640cb8c72 0x2bc05d80cb136a)) (q (w 0x3ec5db8153159e 0x1b0c3638c4a815f 0xe2c84486a68177 0xc842918c6883bb) (w 0x207c73986b08453 0x2a40de87392002 0x80c5ff85830082 0x2cda020c221040e)))) (q (q (q (w 0x9f45058a8f0a66 0x241c020813d0706 0x23dc476885915e2 0x364427e82290cfe) (w 0x18bc31a87410e9a 0x1f343e382bf0c1a 0x77452184ff0fea 0xf0c209824d12e6)) (q (w 0x8845a189991746 0x15e47ce8ac90eba 0x10605d832113aa 0x89c7db80f31775) (w 0x26643a58375072a 0x1f3407f87c909fe 0x2ec02089b90c72 0x2afc50889d50eba))) (q (q (w 0x319207fc7f302a6 0x18bc31a867f034a 0x1d0470f42298c1a 0xe9622982290f92) (w 0x210c57888f715d6 0x8841ca90bf1076 0x23cc1d28bfe87db 0x56c587889111fa)) (q (w 0x104c51e8a430716 0xfb44cc8ba30786 0xe9619085790442 0x1f242f3828b021d) (w 0xe944dc86390d7e 0x275407f8a11021f 0x1fcc0a985791f3a 0x316c6bb840a81ff)))))))) (q (q (q (q (q (q (q (w 0x266406589b90462 0x2b241ff88230642 0x3fc1d2ca1103ee 0x2edc0a980af0fe6) (w 0x1fdc52b40af81f6 0x1fcc52d40ff959e 0x3fe07f83ed8ffe 0x2242057c0fb015e)) (q (w 0x56c81a83892086 0x1034192824e81f7 0x2ddc3758ae10382 0x11644ff44019d76) (w 0x15ee578815b0b02 0x16264b6852f150d 0x19964af852f138d 0x15ec4b2852f16f1))) (q (q (w 0x191433f85890cca 0xc943898d1d0fce 0x18343758ae10382 0x2e475c8b3516ee) (w 0x24cc479892b1d76 0xea42ee8eb70f36 0x1194200875d0ee2 0x98c7d2440192c6)) (q (w 0x2dac31780110f56 0xffc2bc8823166a 0x7dc75d87b10f9e 0xd341f48f171cae) (w 0x54c33b840112c6 0x34443534011815e 0x1044dc426382b6 0x10061908c030083)))) (q (q (q (w 0x1afc3e48bdf1161 0x17a402086391786 0x15e450883210802 0x54c1d28abf176e) (w 0x10600887f3015e 0x43c3f980111421 0x54c2bc8f9d13aa 0xe9402080110fe6)) (q (w 0x10600881530fe6 0xf540ad8c45161d 0x10bc0338022821f 0x24c12f80ad021a) (w 0x131466b882d09f6 0x2e4c55981bf0376 0xa04055860d0c46 0x80c103867f04fe))) (q (q (w 0x224c42c88ed06ee 0x160429788e715e2 0x934194815b12de 0x31420983c3147e) (w 0x11644da82211746 0x29d405c8b311806 0x2834190864d1582 0x1f245ef8e168047)) (q (w 0x26d431c8bc30d7e 0x31451f83d501f6 0xc8401189950bd2 0x8e4e88579141a) (w 0xca40ad80fd1b05 0x3e4451f852f07fa 0x9340d58a3d12de 0x2e8c20983c30432))))) (q (q (q (q (w 0x15e45988a0d0642 0x274432683410172 0x2edc56780231576 0x1f24374811680cf) (w 0xc840c28add0f9a 0x2aec03385e9141a 0x2b3c5db85790046 0x1940628a3e8047)) (q (w 0x26d450680011576 0x10456780230196 0x2bc0a98011176e 0x11647e78a508003) (w 0x1b240ee82630786 0xf0c7e7815c8023 0x26045a180fb0d86 0x305c516801116c6))) (q (q (w 0x293c4d28d8f0e06 0x346c37586390c5e 0x270c3278b770f92 0x395c3ae87b10172) (w 0x54c3ff8e5707ee 0x4600080ff015e 0xe1c0ad8c451281 0x116c43d40238652)) (q (w 0xb7c086834719fa 0x33d45e088571666 0xe8c10f81bb037a 0x26d43b3888b1122) (w 0xf240118b0f1e72 0x2acc194838702b6 0x346c7ee8a3f0c72 0x193c115818f0f92)))) (q (q (q (w 0x29d405c857913a2 0x1ec452b8ad91582 0x2ddc0eb8f168083 0x1968418db11b16) (w 0x3fc0088e570082 0x60a980af0002 0x377a008c46513e9 0x2b84198801108ca)) (q (w 0x2cd431787b11a36 0x42bc8b770dd6 0x3cc3ac8dac8023 0x20ec49581970f36) (w 0x26641e1838f1f52 0x2ec5088d0f1746 0x341a020c15b0ee2 0x20ec47681970452))) (q (q (w 0x26641e1838f1f52 0x284468783211746 0x8840ad8041157e 0x1065158e031372) (w 0xc9420589911421 0x290c67c8f7f049e 0x3e744ea8e030082 0x54c2bc80111456)) (q (w 0x2c2a008c7f30002 0x24d4495889315e2 0x2b2a020c7710f36 0x42aa033c93904ba) (w 0x19c1c78b81025a 0x42ac09684dc80cf 0x14441e18041071e 0x27e40338c13193e)))))) (q (q (q (q (q (w 0x1b6c0ad87bd0d86 0x346c527875916ee 0x18bc6c787030f62 0x19e72b8a15166a) (w 0x19b4390875120dd 0x145428889f91f2e 0x1c0c0338a511e06 0x1ec459a862f1b1e)) (q (w 0x270c50a864f1cae 0x1c14317840280cf 0x1e345ea8c170662 0x3fc6d08067145a) (w 0x40a985790022 0xd32008c7f30ffe 0x404c3cd406788ca 0x9941ac40939022))) (q (q (w 0x25d4593874d0157 0x2844057c3211746 0x1fcc00080671456 0xfbc78b40678022) (w 0x36c43178e2d1b1e 0x1ec472b820d166a 0x1ffc008806701fe 0x25bc0358a8a8023)) (q (w 0x229c18681ae80cf 0x362c381812d2192 0x148c26e40bb944e 0x23b4112867f01e6) (w 0x26541c68fa91076 0x26d4110864f0176 0x63c51f83c91c06 0x2cd43068d8b0e06)))) (q (q (q (w 0x19dc52b8a0d144e 0x4400089d102a6 0x2b7483087c88177 0x29dc02780b2818b) (w 0xbec19c826b0a42 0xd6c1b082b505fa 0x3ee26884c72192 0x3f615a82b707f9)) (q (w 0x4d453b80710166 0x134429a80fb0242 0x93c4c880c5098e 0x343c1908b8b1746) (w 0x2ec07f8669141a 0x445138e030af2 0x395c03240bb8002 0x2832032c0bb0022))) (q (q (w 0x2ec03280ff015e 0x60008011144e 0x2008c0071cd1 0xba44bd406597b2) (w 0x116408740bb933e 0xea450889bd13fe 0x15e47ce8a071cfe 0x3163c389f70f06)) (q (w 0xe0413e813d1f71 0x3143cf40fb86fe 0xb8c7378b58818b 0x2bd46db8fa912a6) (w 0x65c41e883b1782 0xeec1d8814f0286 0x25ec05d81030462 0x32ac504899f140a))))) (q (q (q (q (w 0xca43bf85791422 0x32c1b189690752 0x14c47e980c5189e 0x194000815313ea) (w 0x3166438a108177 0x43655b87f7149d 0x45e52887f7157d 0x57651687f71485)) (q (w 0x2ee03280bb0189 0x1f1a062ca5f1429 0x53c7c0418f95ae 0x290c4cc8a8f0652) (w 0x11640878976835f 0x3fcc32680b91666 0x1e942ef83210f2e 0x26a20ebc79f0e82))) (q (q (w 0x36dc7dc883b1dde 0x1ac4b2421f829e 0x20ec1ba819d048a 0x1b145058fb90206) (w 0x75c10f8a331346 0x39fc6a881af0c9a 0x1d045a887a50bbe 0x104c10c827d0f3e)) (q (w 0x275c4c641d78642 0x87e51c8a85156e 0x89652183891331 0x3fcc5998ed71f71) (w 0x1e942ef87970172 0xc8413e879f0e82 0x91429789648453 0x3ee44878375031a)))) (q (q (q (w 0x28cc36284591a6e 0x89432682290712 0x9f4209821f03ae 0xc8473f8d51031e) (w 0x1e7c3a087a50bbe 0x75e2b3869a831b 0x2f2a10fc6e3164a 0x193408182299b6e)) (q (w 0x2afc4d8814f0712 0x30740c683b5131e 0x86413e8b510bbe 0x1d0c10f818f0826) (w 0xc843cf87410f4a 0x19340a78fb8831b 0x284c3e58a1b12fa 0x9f40c68a211456))) (q (q (w 0x1d043a1821f031e 0x39fc3d2879f0bbe 0x41620c6cd510642 0x40d47798347078a) (w 0x1a444988431036 0xca42c08ae511ce 0x87e22c814f0472 0x40c1e088811de5)) (q (w 0x2f14250422b876e 0x8f405a802a84c7 0x1ac153897304f6 0xad4186826300be) (w 0x8ac4dc86390d7e 0x9fc10f86751f3a 0x1b1422c827d0502 0x3d1c2bc8a8f035e))))))) (q (q (q (q (q (q (w 0x8e41128ac9021a 0x3f4c4cc814f14b6 0x35440a9818d02ba 0xae03280010176) (w 0x2d444dc83b705d1 0x222477941af8efe 0x87e19483b70206 0x7241868bdf1b21)) (q (w 0x87c4dc86390d7e 0x2dcc0d786451f3a 0x176c60887410e8a 0x2664112814f0056) (w 0x35440ae857914b6 0x63408687671fa6 0x1940a980010176 0x239c3ea900e8057))) (q (q (w 0x1b1422c89df15be 0x6be0a7864d0d06 0x3ea44a983d31cdd 0x20f441d8bc115ea) (w 0x65c0a183bb0762 0x2694644810305d2 0x294c32683290efe 0x1e4153422b829e)) (q (w 0xc34464827b0512 0x1afc4578ee7056a 0x1e743a2822b0c72 0x31dc0d78b2d1492) (w 0x43401587f71302 0x5747a387970172 0x1946a88153031a 0xae00080bb1fa6)))) (q (q (q (w 0x14e428988b10c75 0x40c38d87231372 0x210c4b98ef30646 0x160457288e700d6) (w 0x4360a782390dc6 0x3bcc0d7c7291c6d 0x8ae0a78103043e 0x21a40e4844b1755)) (q (w 0x3e7411589b90c72 0x15e422c810d0c8a 0x11048388c10821b 0x8940868a8e8393) (w 0x3bba086ca5b1332 0x112a115c9a51912 0xb7e7428bab0f66 0x210c115863910d2))) (q (q (w 0x53c22c89df11ce 0x1fdc4c08a4918ee 0xac37181c9021a 0x35440a9818d02ba) (w 0x405d8fd300ca 0xac60e81168057 0x2ec0328153031a 0x2ec0c680c50002)) (q (w 0xae032800102a6 0x32441b987390bc5 0xaac18f897280cb 0x7c439e80648177) (w 0x31631a8d9080cb 0x1d1c73e856906b5 0x401587a50f3e 0xae28d871e8003))))) (q (q (q (q (w 0x3c5a086c5b9042d 0x16d44c3411787d2 0x195c08741538b72 0x1960a78064821f) (w 0x185c66683c32171 0x4da0aec14f1256 0x330481a418d81ca 0x7c66f581f28393)) (q (w 0x119410bc0011129 0x2a7c3ff8a4b0457 0xba600080b90fe6 0x331459a8c6d1765) (w 0x2a6c3c08da31da2 0x9f40ad8fb88663 0xc54411818f1392 0x2a7c3a085e50c9a))) (q (q (w 0xcc43cf87a5152a 0x15e41ff8321183a 0x85c6a88a350b5e 0x2a0454982e91536) (w 0x2a7a18ac0010172 0x292c3fb833197b2 0x41748a9b062a 0x1d040c742e98172)) (q (w 0x2dda0c7c3210f3e 0x1ef43f98a9f1646 0x2e9c54d43158d16 0xba405c8001062a) (w 0x2bc4322858085d3 0x5760a7892b02ba 0x2a6c3f9822b153d 0x1f22115c0b90002)))) (q (q (q (w 0x2b6c410852d1c3a 0x15240cd8197020e 0x118441d88ed0a8e 0x31346db8af30432) (w 0xe24194827d0826 0xc842588a1d031e 0x28d40a78a9f0c9a 0x26245ec85a50e82)) (q (w 0x1e943cf8a951aa2 0x15e41158c1d1966 0xba42418a9714c2 0xffc10b80010172) (w 0x1e943a18b84831f 0x63c18a8a9b0f3e 0x85c00080b905d2 0x85e1988a9a831f))) (q (q (w 0x63c52587ff0fee 0x2382000c0b90002 0x17741d7418fa0da 0xba6118905a8457) (w 0xc5622085dd0add 0xd3a198c5dd1e25 0x5548314347968e 0x1b344bf8ab882ab)) (q (w 0x219c1738e72869b 0xd361a6897f1a6e 0x3bba1d1c12b11d1 0x3dc27d43a5829e) (w 0x4cc5ae43af820e 0x296c4dc8a2b076b 0x110425c43c193aa 0x5ce0b9817887df)))))) (q (q (q (q (q (w 0x1a6a0bcc2ef1801 0x16021fbc4ed09d2 0x10065788db70d56 0x100e52886c3149d) (w 0x2400684230d35 0x27a4289800f0896 0xc847af871b124a 0x24210445b8dc6)) (q (w 0x2afc3638a8e8963 0x2b541ec8a8889bb 0x14c62a78c748a43 0x15ee25f804f0969) (w 0x28aa2c4c8511331 0xe3c0cb45b5933a 0x3eda2efc5b9029e 0x39b22f1c3950206))) (q (q (w 0xe84435880f02aa 0x46c85243a1878a 0x14cc29b80088c77 0x19960348e128caf) (w 0x5360a684610b01 0x3272334c5491e45 0xc7c64c467587b2 0x19f62d78a8a8cef)) (q (w 0xaf2355c17112f1 0x1ee414986b70572 0x1ccc82387490f6e 0x1af2149c3e30dfa) (w 0x36f43cd46cd88de 0x7e40ff81968e27 0x7fe36b841c83f3 0x65a3a2cc0f0abd)))) (q (q (q (w 0x20223cac5bf0216 0xeb46fc47ab820e 0x139404a47af8816 0xedc2bf879a8f97) (w 0x34522bfc75d0726 0x3cba3eac7410e8e 0x314c3e048018ef2 0x20ae0a38fb69023)) (q (w 0x20b61cb838f1459 0x1c7a424c42b1b8d 0x2e4501485d8a2e 0x158436d8c2890d3) (w 0x21c65ad8ae30f9a 0x3ef243ac8691401 0x2e454c487b8f26 0x3b8c613487d954a))) (q (q (w 0x22663c58c12912b 0x28721b6d01506d9 0x3eda450c75b0eba 0x1d046b648a78b8a) (w 0x2b32458c7c5115f 0x24f6000890f8fde 0x4240ce801b0ab9 0x23bc5ad88f71086)) (q (w 0x14c631885309283 0x3e5a4a7c4410d45 0x1072384c70908ea 0x65a4abc17f02ee) (w 0x19200bc19b002e 0x11863bf828108c2 0xbc419d8b8307f5 0x3562178c37d0706))))) (q (q (q (q (w 0xe45a943fb8b96 0x256673d8197033a 0x3a0a4adc3e116d1 0x32924afc99300b6) (w 0x106213ac2751a5e 0x15742af80390036 0x1aca4b2c197033a 0x1140cd803b007a)) (q (w 0xcf40bb80f08077 0x1cc469e403d8aaa 0x1cc619d8df8808b 0x398c7bb85f50699) (w 0x14045718af1120e 0x66c131883d1076 0x1a0c35285b715ca 0x3fea280c4590d8a))) (q (q (w 0x7222fac4c709d2 0x1fc4c241c98652 0x106c14782a91ece 0x2bc458f8f7692eb) (w 0x17b441e883b1782 0x17b61c885b70206 0x18ac4bbc5411891 0x26446f349798b4e)) (q (w 0x261619082a292ff 0x263632f8659123d 0x175c25a8cf103fd 0x7fe237878f0e7e) (w 0x32e24c8c001143d 0x3ab42cf499d8dc6 0x15343c981710932 0x115c24d49af8ba6)))) (q (q (q (w 0x3232281c5031367 0x157a4e3c75b0b7a 0x11f42d149c98a8a 0x1f943f3874b0e06) (w 0x143c23e49d78f16 0x27a63f98a7693bf 0x168a4f9c38b1619 0x331c4a94a098302)) (q (w 0x9843b38bc115c6 0x18345ee86909417 0x203a50dc7391427 0x3c9a07cc0f90212) (w 0x2efc20941098652 0x89c3ca4a21881a 0x28f61f486769473 0x2b32522c3351e15))) (q (q (w 0x2b3252fc0b90ec2 0x4ac2b94a618002 0x34e402b8d1694d3 0x3dc4034a81866a) (w 0x1ac448582ec9513 0x290c1948e9c85db 0x2e430e8ad08d63 0x2b8c5ab855a9217)) (q (w 0x2a7a54bc76516b6 0x33a44b94a999fa6 0x3bcc0ca8a5b00d6 0x2a96118814f1082) (w 0x2abe34a84290699 0x151c7ce8aa51206 0x2e742c0850b0e52 0x29f45788907199a))))))))) (q (q (q (q (q (q (q (q (w 0x116436286830d4a 0x19da552caab029e 0x3ee415e8f9d07b6 0xc7c155827d0512) (w 0x296c02f806b12e6 0x2a9441d8ef3032a 0x176c54785a5156e 0x8c42e88aab029e)) (q (w 0x2a945d088e8954b 0x14341a64aa59332 0x80c103849716fe 0xd940ca8e630d2a) (w 0x2164571890d11da 0x161c7dc8adf1086 0x239c46f88e315e2 0xf041138aeb0c9e))) (q (q (w 0x380c568875f1a9e 0x28ac53e8aa51372 0x1b1434186a50b4a 0x176c5478459156e) (w 0x17445558999029e 0x1bcc7ce8ade86cb 0x14bc4b9872119d2 0x2a9655584590a46)) (q (w 0x644032827d15a9 0x2adc36285a500be 0x174455584590ef6 0x432415d85db151e) (w 0x151c557419181e6 0x2e742c08e610e52 0x22cc5718af1120e 0x2a940c884a1116a)))) (q (q (q (w 0x29f452d90c90616 0x1a0c35285a51456 0x11643bd8ab70d8a 0x2aac0a785db151e) (w 0xd320c8c0f30ba2 0x14a441d8647120e 0x98c0cd8ae50a4a 0xaee22c86c50d4a)) (q (w 0x17c0358f2b12e5 0xe34032827d0576 0x53c1b281910472 0x1b142d2899914fa) (w 0x2aac22c877b156e 0x2a7c2ed8a8f0ba2 0x5ce0b983f08323 0x1ac14188d30159))) (q (q (w 0x36436940ad80c6 0xfc0ca86650506 0x143405688431172 0xf0c1738859040e) (w 0x3ee456f88e711c6 0x89c0a48aeb01f6 0xcd40b989d51f3a 0x11640c88a430f0e)) (q (w 0x266453e86830d8a 0x2a3c2d28ab71456 0x2a7c2e88aab0bb6 0x89c11883c0807f) (w 0xfc65e40ad8472 0x9b413582650f4a 0x2b3c54c8a2b04ba 0xb34169889e807f))))) (q (q (q (q (w 0xfc50840d9856a 0x3640d2871a807f 0x66a07dc2d3059a 0x5ce0a78c191102) (w 0x64600087fd15a1 0x5840da863b0361 0xd4c1df89b882c3 0x2b3a0d8c0f3024e)) (q (w 0x189c0cd42839fa6 0x5ca15dc0630502 0x53c1c4819b035e 0x26e44028972835f) (w 0x8e4118823714b6 0x1ac0d7909a86cb 0x2b441df8ce912e6 0x2aac22c85b70002))) (q (q (w 0x39fc6218abf151e 0x6be1b2825d183a 0xd9662181911555 0x6be4cc81af14b6) (w 0x26e41b28b5514b5 0x47c16841af835e 0xba2058c0b111d2 0x5ec47442d18b66)) (q (w 0x196c6c8417b82ea 0x28440d78ace85d3 0x6be54f803f0506 0x2b3c62180011555) (w 0x1ac13e80ba86cb 0x3e745738c4d00be 0x307455f845913aa 0x2aac73f8a8f0b6e)))) (q (q (q (w 0x1e7c3c38a43044a 0x3fd205dc9991886 0x2ec62e43c187a2 0x2844567836515a2) (w 0x2a7c01f81af0506 0x225c19d82bc807f 0x2d940a390448177 0x3ea0d7c103072a)) (q (w 0xf7c35f86350c5e 0xefc2058ad10fea 0x9bc50840fb8642 0x1a1c8148a108507) (w 0x38f4810436589ba 0x9bc47443f18ed6 0x28421b2c3651422 0x18ee515850d84da))) (q (q (w 0x2b444f7881d0189 0x276422085cf0ff2 0x18ee1ca863a818b 0x31654f80c5007d) (w 0x3c82332cb2713a9 0x18e43a08d91031a 0x2b4468d89250c6a 0x1b4e2a685690ff2)) (q (w 0x20163fc8b9315a1 0x2b42369c02f0da6 0x1b4a44fc7f908b6 0x31401f8a9f0a1a) (w 0x17fc3e48f728a1b 0x2ca4677866b0e9a 0x13c2e3857f14b6 0x1e4c24c89eb08ee)))))) (q (q (q (q (q (w 0xfc62a685d307e2 0x2f0449685c70d4d 0x26e41f88a4316ca 0x2144093836511d2) (w 0xbc286811b1ede 0xfc12e8a9f01e6 0x28421b2c0c5151e 0x31407f85d3113e)) (q (w 0xfc601f8797153e 0x1a64288851b0e31 0x2a7c2a683650ae6 0x1fe43e38ad08a1b) (w 0x15342b98699007e 0x16643a08a9f06ca 0x143654f854d0a1a 0x1c622bfc7f9007d))) (q (q (w 0x112c28685170a1e 0x1a642bf8ad10c5e 0xd942a685730ae2 0xc8c508450d953e) (w 0xfc2b388048da7 0x3dca2b3ca9f0a1a 0x137483b88058dc6 0x2016402803e90a3)) (q (w 0x26e44ea80a314b5 0x28e11882270472 0x19fc07f85231ebd 0x18c021819a913f) (w 0x2d9407b87aa91a7 0x246443288d31f3e 0x1abc17386fb123a 0x39842d184530d66)))) (q (q (q (w 0x23cc051889f0c8a 0x24cc421881b120e 0x28ac7d389351256 0x29f4136826f04d2) (w 0x17342a6879704ba 0x4084508860d0c76 0x41dc3a18681157e 0x214454788050d36)) (q (w 0x26642b383651baa 0x2a7c01f80c507e2 0xa0e141817a8147 0x40421b2c1771b2d) (w 0xf0c1e48a5b063e 0x25cc1b28a431e52 0x24d44dc806b1126 0x1d747d385e31b7e))) (q (q (w 0x2844136826f1456 0x1b1c14189d5044e 0x31454785cd0ede 0xfc1f889990c76) (w 0x3dca062c0a3027a 0x31bc07787550f6a 0x9a481486bd11d2 0x2a7c01f854d04de)) (q (w 0x143405185910b26 0x28440628abf0d0e 0x18dc31880088147 0x172c1c7879a818b) (w 0x1e4c5218f111332 0x2adc3ac84690b3e 0x3be5b6832d2042 0x11c43a380f111d1))))) (q (q (q (q (w 0x17fc301859b0b3a 0x3bc080857101e3 0x1a0c34a8ae3125a 0x2db421d8abf065a) (w 0x2adc3ac854d04ba 0x15347128033084a 0xcc71240ef8066 0xfc63178f728507)) (q (w 0x2b8c49685cb0f35 0x2afc19686830d2a 0x143655b875904ba 0x146c25e829f0cd9) (w 0x40428688cb0a22 0x10ec2b883f11bea 0x3ecc4cc838f0506 0x3bc4ab8f6f1486))) (q (q (w 0x3be01984250a9a 0x20a455f827d0d79 0x1a5439d86810d06 0x24d4496889315c6) (w 0x3ecc4ea838f0f36 0x5ec2c985911486 0x1694212875912ae 0x3fd406b88e88203)) (q (w 0x5c46982e308f2 0x51c4148d990b46 0x29f44ea866b044e 0xaaa141cabf0f1e) (w 0x17c369871d0d6a 0x29c44b98453093e 0x82c06a43f19332 0xa7c35e420b819e)))) (q (q (q (w 0xfc42d183230416 0x25cc55f878f0506 0x29c439d86810d06 0x210c57188bb0d2a) (w 0x24d449689331126 0x9743b9838f0f36 0xcc21287590a9a 0x1a0c6da420b9332)) (q (w 0xa0e3ac8abf2042 0xa0c1478d4701fd 0x109455b879704ba 0xe545fe8a2a87e3) (w 0x143623c82a0893f 0xa0c1f8866b0b46 0x82c5218793093e 0x132c27a84e90202))) (q (q (w 0x29bc2278e69098e 0x174c2e78999151e 0x153412e80ef0b4a 0x3be0198425156e) (w 0x26e40d78f7b1485 0x47c0748a2b1332 0x11e44748e470236 0x153412e878f0b3e)) (q (w 0x2754077856b0066 0x6be19682828203 0x109455b825d0202 0x16245f48e9c8417) (w 0x114c359827d0b96 0x3cc2a687930b3e 0x2a7c50880ef0ad6 0x1a5447d89072042))))))) (q (q (q (q (q (q (w 0x109412e8abf0d06 0xfc0518ab70eb2 0x3bc2e585888507 0x2a7c01f80a31422) (w 0xa0c34186b087e3 0x109455b825d157e 0x28c50880ef01e6 0xa0e1f88a9f007e)) (q (w 0x172c474811b1331 0x15343c7859f08f2 0xcb4141449f8ad6 0xcc1058283893e) (w 0xfc0518a1101de 0x13a438f420b953e 0x2fbc4748e01089e 0xb341698b7d0236))) (q (q (w 0x9ec5218999056a 0x127c1a0838b072a 0x15ac019854d07e2 0xfc0518a1101de) (w 0x6c456843f1953e 0xb4c4f687cd064e 0xe2c13d88e91486 0x26642c48b750236)) (q (w 0xcc55b875904ba 0x28c50880ef0ada 0x28aa0d8ca9f007e 0xe545218a5b12fe) (w 0x6c424fc38f072e 0x1a0c34a89051036 0xfc40808abf065a 0x2adc3ac825d0416)))) (q (q (q (w 0xfc0518a11084a 0x90c52d4101953e 0x26642c481610726 0x2ada0b0ca9f093e) (w 0x13a47af41af835e 0x10940d78de3089e 0x4040b082828363 0x2a7c05180ef0ad6)) (q (w 0x82e01f8a110066 0x378c73481b101fd 0x4040b0820b035e 0xcc212879704ba) (w 0x28c50880ef0ad6 0x3a72080ca9f007e 0x20a414286c30d06 0xafc4358af510c2))) (q (q (w 0x9ec1e683d110fe 0xd045fb8b650652 0x3eda0b0c38f04ba 0x3cc55b87590b96) (w 0x1c5433641b181de 0x29bc19682ab097a 0x4cc4dc821b0362 0x15c02581611456)) (q (w 0x23a41c7803500b2 0x290c7d9899913aa 0x255c7b7817b01ca 0x3cc2b58101027a) (w 0x2b24212803301de 0x28c55b803f153e 0x3947f440ef9422 0x364447486cd0bfe))))) (q (q (q (q (w 0x14dc013804b053e 0x232c25a84bb0a66 0x173c3c78de308de 0x15da080ca6f065a) (w 0x1c4c09e80f301e2 0x36442e582371b7e 0x337429985371f66 0x3ff2078c54d096a)) (q (w 0x9ea0b0c2b517de 0x11bc25581611c9e 0x26644b988e901e2 0x9c044808700f2) (w 0x2adc3ac854d00be 0x20747b940f18202 0x12fc23485371b22 0x284407780f10976))) (q (q (w 0x3c654f803f0146 0x167c0b0c04b0555 0x6c63c784790522 0x2bc7db814713a9) (w 0x3cc51585890b6a 0x2d9407d8a428417 0x2e2c10c820b0696 0x24d440d80f304ba)) (q (w 0x40455b87590f36 0xfc0518a1101de 0x171c4dc80ff153e 0x2b442b9856f0c72) (w 0x2a3c2a687970afe 0x2a7c01f80ef01e2 0xd947908d9081e3 0x15cc2b7802f0c6a)))) (q (q (q (w 0x296a07dc54d103a 0xa82105c0fb14fe 0xc840d8901f06ca 0x3ecc810828f0416) (w 0x3bc2a680f10ed6 0x3c654f803f1422 0x40840c4c50d0311 0x99c34241b19f66)) (q (w 0x3ecc81083ed0362 0x1fd40368f928363 0x16441b2826707da 0x3ecc810828f0362) (w 0xaf43868d9080db 0x375431b86310d82 0x3e4c4dc87510676 0x275451587f51f5a))) (q (q (w 0x5f4135802f04ce 0x169409e859106ca 0xa3c3c985d31332 0x1a1413381888363) (w 0x18e47b941898362 0x3cc0818dd51372 0xc9c19a8a2b06a2 0x1d643cd89351036)) (q (w 0x19fc30886e08363 0x168c46089150c8a 0x121422b880f1012 0xafc35980d708a6) (w 0x27b444b827d11d2 0x2b2401d81b10706 0x24d4421854d14fa 0x24cc479892b120e)))))) (q (q (q (q (q (w 0x1a0c3c987590f36 0xee21784291272 0x25cc4ea80b104f5 0x8dc11389b90682) (w 0xec10c8231015a 0xee0808ab704ba 0x1fd419d8bd30579 0x1e4c01d8267112e)) (q (w 0xdfc2458f688077 0x1fd411381b11b7e 0xd940be826713aa 0x6bc341803b027a) (w 0x266412e8189157e 0x210c2e78a8f0ba6 0x1e6c4958907126a 0x2adc3ac85a500da))) (q (q (w 0x1e5c07f87930202 0x28c50880ef01e2 0x42201dca9f007e 0x864056840f0786) (w 0x2e8405988e8815b 0x14d4515826504d6 0x18d44dc8d910206 0x25cc2ba86390c5e)) (q (w 0x65c02f806b01e6 0x210c44980ad1b7e 0x2b63cd89350642 0x26e4515810316c9) (w 0x51c4ea80cb015e 0x1fe407f8ad1015a 0x24d440d803b1486 0x2664547806d0f36)))) (q (q (q (w 0x3c42d285d30b9e 0x1d642a6879704ba 0x28440778101156e 0xee54f803f0146) (w 0xe2c4cc8d311455 0x3ec7b9406d871e 0x1b452187930ba6 0x9ac1b2897e8147)) (q (w 0xe5c1ca8a5b1456 0x1b452180a31332 0x2a7c50880ef0076 0x3b40f6403b807e) (w 0x180c0e9406d81ca 0x2b62a88e4e8147 0xdc2058c5510ae5 0x47b940d7a116))) (q (q (w 0xee01f803b1556 0x2b3a01fc3210549 0x16ec2de8a8f1966 0x3c62218a6881df) (w 0x1aac493833d11d2 0xe8a07dc54d1c02 0x3ec0448f110da2 0x3ee2a68e0102e2)) (q (w 0x2ef4129853305d1 0x11c47f081270456 0x3dbc47490691e22 0x3d8a080c0890da2) (w 0x40400284431e2a 0xaa415683210646 0x2aac50880fb0112 0x171c2d88999151e))))) (q (q (q (q (w 0xec6048acf0b96 0x266207dc5a5153e 0x3be07d85bf01de 0x15c207dc65b13a9) (w 0x3a420f41018c62 0x1bb42b24189805e 0x131c2688640835f 0x37d423480088363)) (q (w 0x1444275891e83a7 0xbfc060420b8bfe 0xa0e0008a288457 0x287a142c5390539) (w 0x4da141c2831da6 0x92c721429d800a 0x289c3f782828543 0x3b1a0e3ca27038e))) (q (q (w 0xba632687610b4e 0x37da17fc3e71ca9 0x1cc4205434b8cc6 0xe8e11f8cfa8727) (w 0x25221f6c4530899 0x18143aa43f18a6e 0x10be07280e90b3a 0x11f2242c6e520ed)) (q (w 0x8aa245ce771ee2 0x18c404422b8a3e 0x2264514449f80d2 0x13d63f987f91456) (w 0x14362a685d30b31 0x82c4c8851309e9 0x147e375901a8a37 0x2fc354829b02d9)))) (q (q (q (w 0x27d4209824d0a7a 0x1c1437e904f1b0a 0x13d45158a150e2a 0x264410587f30ffe) (w 0x146c275891f0c02 0x13d63c98e96817f 0xe3c1e18d7f137d 0x28543c58d691b0a)) (q (w 0x1fcc3ff8a2b20ba 0x42d411885bd1322 0x22844d080bf12fa 0x247c6158633143a) (w 0x13ac105860d0a36 0x82e2eb84f4817f 0x11ee4c9895f08f5 0x143205fc0bf2109))) (q (q (w 0x2c0c57744f58f1e 0x1662286c5130a1e 0x146e3c285d10a9a 0x12ea2b3c1d30b35) (w 0x204752456b9bb6 0x16262638f7c8aff 0x1ef414187f3144d 0x16d629d8f488b27)) (q (w 0x226231dc3252021 0x28aa340c7030cbe 0x1c7a34ac593166a 0x27d45d183210fbe) (w 0x263437487ff142a 0x289c05f8a2b1322 0x383a05fc7bd0506 0x26443c58a151b42)))))))) (q (q (q (q (q (w 0x1a5405f87ff1456 0x1ef41418a270b26 0x164e3c58e0e817f 0x11e478446959b42) (w 0xcf40bb83828d53 0x11b41f746ab8f26 0x47c2ba43ef80f2 0x350a358c4410aa2)) (q (w 0x39420f46b58256 0x39628d8f371376 0x182a14ec00b0539 0x3d12073c56f01ce) (w 0x2e6421c451b846e 0x30617d80c08873 0x444366cc0f1865 0x23bc5ad88f71036))) (q (q (w 0x1c367f585708da7 0x2a2238ec2431f85 0x11bc2b54731820e 0x2ca22b5c5d70e7e) (w 0x40c4d6473f82d6 0x1a941a647ab9316 0x4fc0a28808869b 0x155e2ab87ba900b)) (q (w 0x2a0a3ddc5531861 0x2f2455381530b9a 0x21463dc8cda82a7 0x21864c480b91315) (w 0x2a9a432c44b0d35 0xa7244cca9b0172 0x153c2b9856f0c62 0x46c09584ce8ae7)))) (q (q (q (w 0x227e19d8bbe8257 0x3102450c43b1e59 0x9644ce48d38206 0x3c0212cc6e320ee) (w 0x2476343826d1c72 0xd9e3a487b906cd 0x1dbc4ee8f351655 0xdc41588372923f)) (q (w 0x24e63ad8a5e8563 0x1f2a33ec5b10cf9 0x1fdc0c847cb8596 0x54e0c581528323) (w 0x9d24abc77f1869 0x5f44ad4275826a 0x143632f850c82fb 0xa4a424c7651091))) (q (q (w 0x1d947e042938f1a 0x146e2e4851a92b7 0x59a428c74910a1 0xe241d241678e92) (w 0x7261c481c8874b 0x2a5a2fac4f30be9 0x1dc4086497d8856 0x24e3be8092821b)) (q (w 0x19210fc391043d 0x1d742f140658ef6 0x8a60a782288bc7 0x25e2453c75b114d) (w 0xe240b94979820a 0xaee0a582ba82e7 0xe82048c21d0121 0x1b1c55e421d8ef6))))) (q (q (q (q (w 0x1b0c55a43a1951a 0x42c514497f957a 0x10f4242498d932e 0xfe136803e890b) (w 0x273212bc25716c9 0x29ba4c8d0810d8e 0x21ec47a49a18fda 0xd3a43dc41f0842)) (q (w 0x26ee19483890ec6 0x26fe3b183bf1639 0xdc2222c4450d3d 0x346a1cfc39f073a) (w 0x47c7b2469f8d42 0x27660008aa28d43 0x2f4c4f5d0a30579 0xcec4f5423b8476))) (q (q (w 0xcec11d49eb8ea2 0x18bc4c8423b8702 0x1c6c28982df0c6a 0xc8428386e31ebe) (w 0x450742df9d6e 0x274c7088dec9323 0x1914326864f15a2 0x1cac0498af30de6)) (q (w 0x8dc4b849f58e52 0x17c043819b142b 0x28a43988b64943b 0x5c11889b7076a) (w 0x226c1c78a79100e 0x287e1ff89d307ae 0x161445286ad10e5 0x287c1eb85491136)))) (q (q (q (w 0x16cc0a7877b06d2 0x2e8a1ebc3ff04fe 0x1043268ad107d2 0xf5a356c38f029e) (w 0x2ad21ebc6470c9e 0x19fc30686971eaa 0x3cc4108adb0a5a 0x2a347db8dbf002e)) (q (w 0x14fc2a38459044e 0x255c2c18bff143e 0x2a7453c8ac507ae 0x283c230814f003e) (w 0x2b8c49a881b04fe 0x23cc4958af1125a 0xe3c3b9879b1266 0xfc51443d78fe6))) (q (q (w 0x1b8234bc75d0eae 0x1a0c34990b109be 0x2454151826d156a 0xb446df80f500be) (w 0x28a41da89b70462 0x2b8c5c189d31832 0xabc1e6839d1036 0xf5c49a892d0736)) (w 0x29e413e86970f36 0x53c00f8a9d0ee6 0x3d6507838f08c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,1067478469435760787),(11,84628054252200188107210757),(15,66527433515093),(17,232759326963731770060076130335),(21,1062972121566273712),(29,139649050722388),(30,968374535534575763),(31,1031430429688012966),(32,20106926453280817346578104861594148886),(34,130870610820823696716103700),(36,130868802688602808906743815),(50,2109625641027444592700574591664153),(51,9150485859658302169097),(54,720662262176702604),(55,7969714099905612619911),(57,5030552625516973389041000359534712),(62,614083549412826601206813065336),(72,386578382959305066761281567924922548912145),(73,2454443940286366640565195148410902),(81,995397782834733202),(82,1067447680156934276),(85,99517749108905),(86,972894630655205523),(87,1139516820744904863),(88,972894630654935187),(89,4422080338314117699579800034803847),(92,16979255381),(93,9076667379610174193814),(94,6235476935654773530676),(95,16980017204),(96,927846537203146886),(98,995412629462950021),(101,1139527816666407069),(104,62870636653085369849487502),(107,3456787027693437771643881289019594200097996822),(108,139653413183653),(109,1121515609998917656),(113,1035953269896061033),(114,9187478466036428349572),(115,41542878107970445643222130851709100166),(119,17046683737),(120,7969952822025367265413),(122,209543895530736915893522946178276284502543725769293849),(124,14942245541958624911366),(125,9371950412572308520990),(126,1144019320927789214),(127,17047683264),(128,8080646798916378140820),(132,93696104730988573517619222),(134,2454458795566247625189201516109844),(135,314463369556566863255616004127),(138,1035934029382475910),(139,140201625657503),(145,126035128804232467466305562),(149,959380530352267398),(161,2393557092557860778727296989298707),(166,103366958029716727928135687),(169,1117010368754556953),(170,14647106643980540108804),(172,76167972019532010070442038),(174,62645041573335752944782996772183531545),(175,212945636025492529259076435972),(176,792726454291062919),(179,76776124728560763381817470),(180,756690509506453525),(182,905329639316308121),(185,19275591006346104256433455683904675848),(188,1062955626676953224),(189,9371914350785645805694),(190,968380035039117471),(193,1148524019194241177),(194,127007486189744),(195,954848893111279751),(196,896314743211597958),(198,6641530511650326749316),(199,886427938764737633428167237670),(200,17046364225),(210,1076487319165960318),(214,51081027056884454653599809),(215,112713432170669),(216,138553297854620),(224,140204712665264),(227,12080578612),(228,287228385538451353318900047892),(229,9224371956933029240979),(233,981902929958609095),(235,8707894651365222981845),(238,299612924825390811113144623135),(248,4462669912998029629435390536597644),(252,693275137234939515924220420116),(255,69823399128566814393819289),(261,8191322758109136871577),(262,9408843892471847182400),(265,8191250673024489439367),(267,116556689244244),(270,231979223474115035364587012282285182493109352191377412),(271,287228687880564202319191941142),(274,9371765728147973546037),(276,1906764406486374106452736260382740),(277,131402243891334),(285,9076829513045654184086),(288,1393954483208468545276599381456186535232176150),(291,1108012517094449353),(298,262471398990104467995925585926),(299,20106926423568442904296570031366766612),(300,9335092958719869878472),(301,16980345005),(305,17281748995341499459411999600389832712),(314,125908377051269),(321,136901278269492),(322,139101979672721),(329,140203236270263),(332,1035925232349929606),(334,810733705035423879),(336,12953297041),(344,6288274921542192701679705044205574),(345,1806001728584532012),(348,1071976571437711533),(349,19608202243916197124102777795615334407),(350,12483674284),(354,307041168638452088749129244700),(355,37480722203628425615786021),(356,107598678058756990325727277),(365,108203214755541699464142895),(366,886458763716739079472035536943),(367,76473044552275886439604329),(368,136354877857879),(370,93696104703966975552249871),(372,38388006873161903863152660),(374,19608344260406572436133050232445648910),(375,15839125671),(376,628947895647185040374613917846),(377,9408965512751396298927),(379,113260906135695),(383,1148555360443310255),(385,106115624206369),(391,9150454357554480742416),(394,8449599694789079015577),(396,14647012062339038109700),(398,139102180974737),(405,3434472669205577010997255577311419462680887300),(406,9371981942711529709673),(408,8449568167941815607444),(409,11363739317949035880468),(417,905318644200013977),(419,67132261056530304010834898273878384660),(421,9408947481310657765533),(422,59485508650031222213458178638443257922),(426,136905774579798),(434,9371914363979785339006),(435,1148555909192319145),(438,20106967047813607907204522637326073878),(442,819741999438700567),(446,104465886920854),(450,74357424277872794607698088),(457,106115624263859),(460,1139547060535541880),(463,93696104726487173115076630),(464,9298194951023394496617),(465,12953313437),(466,693273021577825671729526317081),(468,1376313),(471,15089733919008555704326),(474,7859182269645496508573),(480,2068969206700267029874852973559812),(501,140204712878293),(502,1148538315932352583),(503,69218862422775455957721223),(504,125907840344240),(505,16711131190),(507,125909249695949),(508,631425893670432554441829171358),(509,136353669652505),(512,8376895164849698054275101964558358),(513,8486529200182671515712),(516,1031430429688012936),(522,30225949719762040749342724),(524,32039670540121858879045636),(525,1040432130579177619),(526,108311694327940),(527,109411205955716),(528,116008275722372),(529,124804368744580),(531,103366958029716727928602697),(535,609134811717862121814629720211),(537,93090424349583742872231965),(539,25390246441303524251942918),(540,9408965499556988379308),(546,1031448572972007557),(549,1031444175731146949),(550,1148538315932745878),(551,1026932878649892996),(552,1026937276964839556),(557,76473007672305685198545065),(560,257522661258232974810745610247),(561,12027664488512367419398),(562,140204712665257),(563,15053002578593220976646),(573,9408879935014238273736),(574,1035941177416278150),(575,1035945575462789254),(576,1035945575865442438),(578,127008962617545),(581,5172623584951930333818784113606856),(585,959367338091946117),(588,999917329071923353),(591,14647043593583743614985),(593,136902620463176),(600,8043730788922128744582),(610,15053020595190753755202),(612,112709740839044),(614,140203236368577),(615,113809252466820),(617,120406322233476),(618,125359158239381),(622,9371981927318366920809),(627,126035128835749417312296977),(634,8523395679382884892825),(637,1842008532686258180),(639,1139541010806137001),(640,1405117105806748911672874787916468950015328264),(641,59489605733910268203474826212166672452),(643,1035953272043544681),(646,1148536666665394383),(653,10330505474838150430737),(655,1139527267648905372),(656,8523265057398552051848),(661,9371972920119111884869),(664,1148538315798208669),(677,14757800630218742456338),(683,9076816018189959184531),(686,12544200349672429617172),(689,63140865368410444705342629295335899156),(690,129756131041456),(691,67103426741923787264565398),(693,69823399088010775026008198),(697,66196658576715274691739783),(701,972891882211803271),(702,139104127238318),(703,950370032562618505),(704,12617996333166656798742),(707,1906764406486890619787100750528532),(708,139652943683742),(713,1148539965200146604),(717,999917878962077846),(720,9408812373322373521543),(725,124809201172684),(730,130855373971601),(737,1117009261793714201),(751,84629271876933286239608852),(753,2454463747326441646688199405412374),(755,16980402396),(758,255041944922882352690147565590),(759,139103590424753),(760,1143995677668720692),(762,9371981930071911170222),(765,1270082716897075218),(766,119860593524904),(778,77078356052838589461323934),(779,933433389199257004003780124697),(787,84931392511760914035556374),(788,1148518521837527190),(790,65289410733093407115231364),(797,106115624050833),(799,138553297895580),(801,3088737),(804,14610393321811133169730),(811,119860794826885),(816,7969961827575153287318),(818,9371815289187438936094),(819,9335047910077265846336),(820,103367511432038939214684179),(822,130857387475110),(824,9187509989583680348329),(825,93091014604860055328366597),(826,1126006022265561242),(827,869299193029845137),(830,136352864346199),(832,140204712845519),(834,1040437629076996246),(836,15436906723),(838,6896306497859711949325325142630420),(842,1148557008100319425),(843,76169447840133694706622581),(846,11437373169657520111635),(847,1139540463466348708),(848,990910679572783251),(851,13872496536165005320245),(852,8523368657784918950023),(853,118209782268051),(854,23020803039930680127130228221310248467827173810201),(856,8449599694788474675347),(858,7969952822022145908869),(861,1031423831812808851),(863,16980345006),(869,37480722203628425615786028),(870,56498437090245537931358860731899682836),(871,1116978477548675157),(872,968391028141875336),(873,874020729831257094255163121693),(874,7969952812676565639318),(875,972891882211819653),(876,140204578291884),(880,1639378441399271468),(888,1135037413527748780),(890,314470321470415540720478142508),(893,1648386740299874350),(900,1148544913740849359),(902,66498779337617298539855896),(903,1144045712428351662),(905,20106967047813607907177487843408904200),(910,5030567484122618051880131759358100),(914,11437508280944943357974),(919,102763085514801162939441172),(920,14499438108649850052614),(921,140203236270257),(923,1031448572972146821),(927,7969961819875954598024),(930,56498437090246746967971531993240739860),(939,138553766912117),(970,84627943571747291191779350),(980,102763306875727848363696148),(981,7895909108658213396501),(983,1126006022466846874),(989,9335160511064878801074),(991,1148544910854815913),(997,1207024624592855044),(1002,1112493574115811485),(1011,140203706269886),(1012,140204712845471),(1018,106115691372716),(1021,1040437629077069993),(1024,11437553313092724842521),(1025,1751936540138848260),(1026,14647012049144898576388),(1027,1769950938648330244),(1028,1787965337157812228),(1029,38387674831768577091616788),(1030,869278299422949400),(1031,1823994134176776196),(1032,940906367436973010336407584828),(1033,9924825742699498405954),(1034,1751958533056086060),(1035,1032474637598514425730978979908),(1036,3514653),(1037,3547445),(1038,1139531116745236676),(1039,1769972931565568044),(1040,21763099804354644795244548),(1041,106114214781081),(1044,767558489734897463723427094553),(1045,164716274055689075975598083999846201761812),(1046,864791192133902361),(1047,3481873),(1048,3547409),(1049,128452426897000134244352014),(1050,1004424227167240348),(1051,1139536611954204825),(1052,76169447754543311553478708),(1056,3514649),(1057,3547417),(1060,107598382910852910686052425),(1062,3416349),(1064,9408970008105223291046),(1065,3547421),(1066,9335083944373252595860),(1067,3514655),(1068,3547423),(1070,1062963875161890992),(1072,1139528367697231896),(1074,8707894651365021622478),(1075,14499618272979467206722),(1076,139102583586901),(1077,1783483730447679532),(1078,14942340130748496445506),(1079,1819512527466643500),(1080,69291141274647143719442026151537049620),(1081,126035018231867610875183154),(1082,139102583947432),(1085,65289927048272686871511094),(1086,9335034403677772824780),(1088,2531609),(1089,3449141),(1091,8449581680390435315848),(1092,84931318742799567664070676),(1094,3449143),(1097,3547447),(1098,113945612209534162084208678),(1099,9076667379610442629270),(1100,1139547059529613432),(1102,311992928795602618697247981598),(1103,860288146155643045),(1104,972894631259349128),(1107,2454463747326330979734555761754132),(1108,1139532216055480488),(1109,9076798001594171465878),(1111,1130522268155822230),(1112,76473265944738765915865238),(1115,3449161),(1116,3481929),(1117,3514697),(1118,1134993975838236759),(1119,106115154444460),(1120,14610298737421724516418),(1121,1026900988382969956),(1122,900800198816596040),(1123,954843394345042004),(1124,864771401797632064),(1125,1040453574143418569),(1126,623987674226953477861527462021),(1127,1134987379439861884),(1129,693273020434118518765669982216),(1130,3449173),(1132,3514709),(1134,15237542093418975084594),(1136,108203214782563847118823462),(1138,129757204816048),(1140,1143994578694602878),(1141,963850593599782998),(1145,3514721),(1146,819735405523927094),(1148,1035908187637710950),(1150,3514711),(1151,3449189),(1152,3481957),(1155,3383655),(1156,564564738657337360201624387716),(1157,1143983580826493013),(1158,3481959),(1159,138555109138552),(1165,684627416702812184),(1166,8523427202930136490153),(1167,7424248318090267605799171332358214),(1168,124826092412252981700476978),(1169,76473007717332334281031812),(1170,1139531116745236680),(1171,569517707998579924663146971289),(1172,103367511418528140332621849),(1175,102763306749625409194074141),(1176,3088743),(1179,106115154485417),(1180,136347294294101),(1181,1117012568181407864),(1182,136347965653079),(1183,9150409303414520447096),(1184,874013476276339404279480786949),(1186,3416445),(1187,1040455772025577638),(1188,125908041703600),(1189,3383679),(1190,1040435979809603759),(1191,1062975420436652196),(1193,93091014604860055328292869),(1195,12617996333166656675859),(1196,3791507817615477080467821953438103770822287380),(1197,107598235323386772274618404),(1199,140203236565127),(1201,140204712976577),(1202,31060032055518113687527301553520585352446738636820),(1204,1491011),(1210,1040432130579267737),(1211,19275672138468560297786463791599501332),(1212,2535588428842845786547071446360086),(1214,1032473428561973812063675949092),(1215,9298194966416557285481),(1217,62871706577752443885592712),(1218,869287647956467848),(1222,9297969744653746610197),(1224,11275305047),(1225,140203236565190),(1230,139103724937380),(1232,9371972920119045070953),(1235,139104060350621),(1239,69521167687169556727668870),(1241,812120101642945080629511397444),(1245,93091900066591091609247764),(1247,93091900048575593386844185),(1250,711649014467035166),(1251,12544330952412154273812),(1252,102762974726248130400124947),(1254,981897982156275784),(1259,631418941461494533986939224198),(1260,139103657705574),(1261,1031441426146336915),(1262,13208413748962578186278),(1263,1035942826683719814),(1264,299617156656046268773577433113),(1265,13208413752811003355174),(1266,140200685854865),(1267,6494042136800291659911),(1268,1116972980930379903),(1269,1031424931995697321),(1270,968374537145360519),(1271,1031442526463713481),(1272,3136252768093556908040),(1273,93696215663658443332821014),(1274,2810062695175798037004519417501638132672806934),(1278,2454463747326441678224943078383636),(1284,40878264097695866566599864824485789830),(1285,1032474637598514405937420337157),(1289,881489776809394436017253752900),(1290,1134986279256334361),(1291,8486371568701846921253),(1292,1031423831812767891),(1293,881489776809394436016918126660),(1294,46528091517395153736148041341696417814),(1295,69663909487057382066737496067992351912686057427471806332021414739206524256262),(1296,106115355680928),(1297,8449626720235536687237),(1298,139103590490305),(1303,7563957791726800871560),(1304,1148518522240204950),(1308,84627943571747291124670486),(1310,1148524019194257553),(1314,9408965501757622247605),(1315,125358553636981),(1322,886468435123296014099766763527),(1326,232759024658426834214059188244),(1328,136347764326487),(1329,140203572125872),(1330,140201625723056),(1331,869295345141883030),(1333,1040457422299799716),(1334,15839387824),(1335,9371972920119112179817),(1336,12101532526851450413073),(1337,67),(1339,1116972980930379896),(1341,1144052852139696193),(1344,1148524020133961863),(1366,139102986444960),(1368,31133566520768538924982345),(1377,968378385771577497),(1379,1135013219707879545),(1381,16577372324),(1385,116561655308377),(1387,8744783610621226983590),(1389,262474421489161483201370275844),(1390,9335169515514951745656),(1391,2231322579063310946033274303594518),(1392,140200686117036),(1393,3416421),(1394,1906764406486890619787100750528520),(1395,3210048751587784073224),(1396,108313439240333),(1397,1540278906014392345),(1398,11363577188362450542617),(1399,9408812373322977894598),(1400,3383639),(1401,1906764406487333341657515841339414),(1402,3383607),(1403,19607897943394122334570776875350802452),(1404,2393542236369772647757286555721750),(1405,30225580658762184805892100),(1406,16711680168),(1407,76473708648580486564225144),(1408,1148524020133937302),(1409,140203706269907),(1410,12618117933655130808342),(1411,2393557092255555536847344857432084),(1415,93694961032856553415680031),(1416,140204713017564),(1417,287233222348656069942127542292),(1418,9408839395470833500310),(1419,1148536116774953113),(1420,136902083592256),(1421,7969952822025367494789),(1424,693273021061321325871452291079),(1426,139104932896988),(1427,106115691282591),(1429,108203214782563847118823494),(1430,8006751685094735937600),(1431,1121515614495211592),(1433,977347095474798616),(1434,17114833116),(1435,1139525067887534249),(1436,2531613),(1437,140204712960220),(1438,15089819494548301324294),(1439,12654889823513166348320),(1440,1035927981732978822),(1442,762659319474357768217977626628),(1443,14905446626656480772125),(1444,9408965514402811355295),(1446,1130524467044843668),(1447,36572293687334791633207316),(1448,139104999874717),(1449,56494340006368608151984496294695583748),(1453,3416405),(1456,139103590695108),(1458,11363739315200122454036),(1459,19275672069133640936976286897315938316),(1463,2793757),(1464,19275672131039408277628379748389519372),(1467,17114833132),(1469,106114684649631),(1471,12986917703841495646235),(1472,16577372308),(1473,106115355779241),(1475,7822288786995836600404),(1476,7969952819276588228756),(1477,12953395360),(1478,102762421323925919114084425),(1479,102762421305909871135760404),(1480,9150274193224595308596),(1481,16980418780),(1482,16980476083),(1483,262470492037476332793191841836),(1485,972887478728573000),(1487,12147990675),(1488,14295670931),(1489,12953567401),(1490,968384434159108228),(1491,1139547610292060360),(1492,1148524019664019609),(1493,139103590645956),(1494,3088693),(1495,84628017489329076144701465),(1496,74961259836229473207877752),(1498,507587455961990950708201242668),(1500,139104999547045),(1504,3416373),(1505,16980222109),(1507,2793781),(1510,977365239832690760),(1511,1116998264529788953),(1512,232759326963745275909612183559),(1514,140200551833772),(1515,17114800344),(1516,2089209),(1517,106114214822024),(1519,113812943798447),(1521,139104194699472),(1522,7969961814377993674887),(1523,125907840344228),(1525,138555176239228),(1526,1040442026653720711),(1527,1144045712428294318),(1529,869294245496037512),(1532,130853696282789),(1533,130853494923400),(1534,12282405012),(1535,12618117933655130685462),(1536,106114214838408),(1537,106114684526745),(1538,3121509),(1539,9408974511706863960236),(1541,9372022476213258363054),(1542,1031448573777617060),(1544,136905708183753),(1545,1148557009711120606),(1546,812120101089511231571163136008),(1548,93091568025198314727579684),(1549,869295344739131545),(1550,2040039),(1551,12953444519),(1552,75566055071188231870718099),(1553,140200685994143),(1554,1139531116677685405),(1555,93696104730989123407880230),(1558,9371648620261259255829),(1559,100617461932165),(1561,12544182333624451244061),(1563,140200686051497),(1564,8412616123095850721344),(1565,105565331103798),(1566,9150346253019401756792),(1567,1076480171736342663),(1569,16711868629),(1571,262463237855265752723526688774),(1572,19275672138467955724196192034754838548),(1574,232759326963731764562383650841),(1576,990878240020201493),(1578,106114683756577),(1579,139650191564854),(1583,69521204585161854402232454),(1585,1135037963283333292),(1589,12282405028),(1590,17114833101),(1592,11363577185613537116185),(1593,139103590449316),(1595,864791196093325337),(1596,93090424309049696622772249),(1597,314463369482712331315556114457),(1598,8449599696438547423365),(1599,99437395542479395497345032),(1600,756683907134595081),(1604,105563585519641),(1605,3136252768093556908054),(1609,9076798003793396162710),(1610,19275672138467955724088101795205906440),(1611,68916741666347340694462600),(1613,9150490364358582894712),(1614,1126004372998119578),(1615,1148557009711120574),(1616,1540300897388240966),(1619,103367511405016790554009622),(1620,693273020434118520414937350149),(1622,9224480046622218576019),(1623,9297978755151536250903),(1624,9298185943824139755625),(1625,16711753881),(1626,16711868569),(1627,9150287705672744869909),(1631,136902083584064),(1633,972895731307806868),(1636,77078171553884201188122744),(1637,15973589168),(1638,1022571721747150195846537592854),(1639,841837009925958029095454613524),(1640,7822122132367738052740),(1641,9076770979996407218326),(1642,102763306749625409193877524),(1643,2150128559605231334346751075393563),(1644,1866199586675050474065357273464840),(1646,972895730301067411),(1647,9150553435095270719608),(1648,2393611563733162676467502080507924),(1649,12148162581),(1652,12953313425),(1653,125356876406952),(1656,9076770979996205637767),(1659,21103725755664602793293956060455157782),(1660,12953510048),(1661,12953321631),(1662,389300641935207681905832873525591345864708),(1663,972894623742074901),(1664,9408879935012627415209),(1665,16845807764),(1666,139102986346644),(1668,841875697950393032850553847876),(1670,1035941177416278183),(1671,959372835650085017),(1675,1148524020133937318),(1676,12147826821),(1677,16980590821),(1678,86871888756769),(1680,139104060088484),(1681,56497220306621171344277607955120693330),(1682,77078356079876674463203382),(1683,1139516820744831124),(1684,7969952822025031950489),(1685,15235195044),(1686,99139185693987379016704008),(1687,124806717800596),(1689,53199119357155448965939336),(1692,1148524020133961878),(1693,71939277558301698171330705),(1700,1148553159809417388),(1701,12953428128),(1702,9408947485157673500831),(1703,16913473601),(1704,2039991),(1707,106115154313361),(1709,12148162693),(1712,102762421323924269040902169),(1713,1866199586675050582155596822380552),(1715,1032496700494722392713417367620),(1717,1139536064815734952),(1719,9408654724793481027741),(1720,12544308437712955416644),(1721,1148557008100319422),(1723,869299739899117598),(1724,693273021504043187489376247827),(1725,77078171589914098054824056),(1726,77078356169944825700270200),(1727,157906306158329487247986210662206088093716),(1728,9297983259302731743356),(1730,1148557007630377119),(1731,725166955476254736),(1732,9408812373322977894601),(1733,9408979024651333779576),(1734,9150589481488032718968),(1735,981897982156210240),(1736,1144034165945630846),(1737,869295345208918175),(1738,869283249304879120),(1742,990910129817329812),(1743,9371648634557662142485),(1744,17114833069),(1746,1148524019664019613),(1747,76773910781469505353924624),(1751,9298127387684947132540),(1752,140202632143007),(1753,8376892688969619483514553105850423),(1755,1022566885453503851782761398294),(1757,77077839584549018143350918),(1759,20106967047813607907177487843408920584),(1760,1148557007630295199),(1761,9298163434072474353694),(1762,140203236393136),(1763,107598678076773038438522948),(1764,1139521219596640401),(1765,16980345011),(1767,140203236507838),(1768,1071983720075550921),(1769,1148544913740849353),(1770,990910129817288852),(1771,905332389907144840),(1772,9408956501705730130040),(1776,135805055565988),(1777,1040449725718405270),(1778,15053020596840490975298),(1780,76170185763930494244798588),(1782,16913006713),(1783,623997346740324037168890609694),(1784,1144020420103487504),(1787,9408947485158948462749),(1788,12953534641),(1789,126456051982423),(1790,106115154444463),(1791,106115154444447),(1793,139102516584605),(1794,9076694401208206639236),(1795,9076798001594171441302),(1796,140204511649982),(1798,129660762420795607546511374),(1799,1148553159809441964),(1802,117110270763165),(1804,106115624067217),(1805,345762444845550384554651485931335982948374),(1807,1139545961158901958),(1808,12987449131896866013216),(1809,1117012568382709880),(1810,68916741670855888258367620),(1813,16980590765),(1814,139104999653550),(1816,1148553160413659334),(1818,1148553159809269919),(1820,8449626715836416032917),(1821,106114684526737),(1823,15348114458274760884256),(1824,126034796825896133218549828),(1827,959376134184804486),(1828,968391031363379333),(1829,7969930301278451204229),(1830,68916741666347340694356100),(1833,8117490718327281189009),(1835,140204712829133),(1837,117110136520861),(1838,7895918079571503816727),(1839,102763306749625409193877529),(1841,107599010100150317097787465),(1842,136352864346137),(1843,12618036865012607426579),(1844,1067478469435760772),(1845,93695551342177711003418671),(1847,28317776302989068642133190450579977017154502541316),(1850,1148547662855405744),(1851,1148538315999994054),(1852,1148553160413692102),(1853,102762421323925919113617413),(1854,16980582620),(1855,16711852233),(1858,139105000005852),(1859,110512261349521),(1861,17047027833),(1862,136900472676377),(1863,16912810105),(1865,136903493222486),(1868,1148557007630377150),(1869,1148557009710751927),(1870,2109620692288900960889202582781972),(1871,1107986124788383891),(1872,140204713099457),(1873,17114341536),(1875,16644374653),(1876,103366958029716727928528918),(1877,1031432078955454612),(1879,4990042280206309504225034221305990),(1880,12953452607),(1882,103367622112502831582208031),(1883,1035937876733272169),(1884,140204712665271),(1885,140204712829085),(1887,125909249466541),(1889,2393611563733015098010211117670422),(1892,16711868617),(1893,12953264273),(1895,814619253580495464331171504196),(1896,1148557009912316094),(1897,2040023),(1898,16980336797),(1902,12544240884268099248148),(1903,2353014557480190524965911041089556),(1904,139653278539876),(1906,9224480049372071608498),(1907,990910679573217413),(1908,8449626707038980866180),(1909,8449559153044570308740),(1910,108314043252870),(1914,1531270607113789465),(1916,140202632265903),(1917,8117540287063193264261),(1919,1148544913740783817),(1920,125906229469332),(1921,140204511650014),(1923,17114833125),(1926,106114214764697),(1928,7933005268139210096788),(1929,8449581680390569533588),(1931,140201625632927),(1933,1121513969188143256),(1934,1135026966690889852),(1935,1108012517094187174),(1936,9076770979996205965462),(1938,628947896938632791211470209174),(1940,93696104730988573517668377),(1944,9076798002144061571207),(1945,8191327264457945718919),(1948,19608019637851744244579809760379093014),(1950,139103590695076),(1951,1035941177416278159),(1957,792726454291079303),(1958,1139528917520589001),(1960,972891332455989384),(1961,869287647956377735),(1962,8449599694789079015572),(1964,1130525566757953671),(1969,8486322021958314688646),(1971,824251651548455047),(1975,9371914347487110922366),(1976,9076798003793396162695),(1977,139654889193593),(1979,103366958002694580072947734),(1980,1148524020133838998),(1983,117110270763161),(1986,8449626718586067517589),(1987,9408960991561059467416),(1990,12550840484),(1991,125906632220841),(1992,127005338443912),(1993,1040435979809603750),(1994,139651399524424),(1996,140203236311206),(1997,2576128490155799620174094440783916),(1998,139652339318879),(2002,981897982155882520),(2003,113643491687322916674248729),(2005,8154330174825319137437),(2006,693273020434118519865450110998),(2008,16980476131),(2009,139650191532151),(2011,20106967047813607907177487843408920596),(2012,255046176938117856474140295190),(2017,614082944839078682571887001748),(2019,139654620749944),(2021,1031442526463664276),(2023,140204712976574),(2024,140204444393673),(2025,16711852185),(2026,103367511405016791560675359),(2027,139654889177209),(2028,17047715961),(2029,139654890193016),(2030,136353804632183),(2032,999917878961823879),(2033,103367511432038389324652566),(2036,1022438075987951764),(2037,977398225181523992),(2038,824255500174696583),(2039,266401423530833523479219857332663364526229284976967724),(2040,1135017066924834897),(2042,30830043577577798159613956),(2043,1144036915731349662),(2047,16711139382),(2050,136905774579814),(2053,262470492037476332790507159556),(2059,999917878961954963),(2061,1139540462325563548),(2063,96768366002309),(2064,139653412757623),(2065,1062975419295572101),(2068,1040455773166313607),(2069,14610298740171107565634),(2070,311992928795602618697113722910),(2074,11437373172956055117849),(2076,9076766458802244731033),(2079,693273020434127527614594883604),(2083,1148555359906750654),(2084,1022566885453503851782761398297),(2086,954875284611965077),(2087,1148555358832697527),(2091,7969961814378463568008),(2098,108203214755541699262930991),(2099,7969952790685863182469),(2101,9076798001593164652694),(2107,129757876101316),(2115,125907236135081),(2118,9150337241971252297848),(2122,140200685994156),(2128,1148548212476879039),(2132,140202632208556),(2134,139103590187077),(2135,74960153085638142573183096),(2136,107598678058758090038738980),(2137,9297920205609078169724),(2144,9113723013288842141860),(2145,12483657775),(2146,125906363785385),(2147,7261830582517546880699940540432390),(2148,99517480640660),(2149,136352327770232),(2151,1148524019999645832),(2154,2555893127108827505275501581492254),(2155,138555176779900),(2158,136899399237656),(2159,136899399229464),(2161,12953452577),(2165,1121513969187749961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721343 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1934327832f143d 0x206c82483730d3a 0x1e6c49a892b1126 0x3d404989f505d6) (w 0x53c00f8a9d0ee6 0x24e507838f08c2 0xe3c3b989f506d9 0x22f402040f5829e)) (q (w 0x3d413e86970d5a 0x283c0a7838f0126 0x3d63fd897e8127 0x102a168c2310bc5) (w 0x584467432f863e 0x58619e901f06fa 0x5841bf878d14f5 0x2b34197832314b2))) (q (q (w 0x2b320b0c37f0f0e 0x431407a432f8fe6 0xea45208a591452 0x3d61c78397072a) (w 0x36c46d2831b1add 0xdb6322864f13a6 0xe5e09e814f1071 0x66c02f90cf141d)) (q (w 0xe5c58288e71086 0x4144c689b706da 0x3d40c585a70216 0x31221b6c01f15a2) (w 0x169c2a08b070cde 0x25fc11d8a0e872f 0x29046bb878d0526 0xe5c09e814f0292)))) (q (q (q (w 0x2b4407a8ded06da 0x7c3b88939065e 0x27944b840f5959a 0x274c11c8a59046e) (w 0x2b347eb80f5044e 0x8ee7eb8acc81eb 0x32ba197cc031bd9 0xe2c19483731046)) (q (w 0x25fa1b6ca410ee2 0x233c156829104da 0x28a409481192166 0x28a21b6c27d06da) (w 0x233c12e811904ae 0xdb47a5901f054a 0x236c44987ff14b2 0xcbc4db861f138e))) (q (q (w 0x7c49c85a70a82 0x3cc07a8997159a 0xc846f642579482 0x95e12b8acd065f) (w 0x3d9c7f682cd0c51 0x5661b188cf02b2 0x317c18b81a10c51 0xc44ba82ad0742)) (q (w 0x42cc0ac8005005e 0xcf45808dec8063 0x15e412b803102c6 0x3d44cb8acd003e) (w 0xd0c1d040318476 0x106c4bf41a192ea 0x684133826902b2 0x95e6f68acc8343))))) (q (q (q (q (w 0xc841a1c26f0559 0x58c4bf90b302b2 0x5660d086290f7e 0xe840b680570229) (w 0x428468041a182b2 0x95c0d0832114c6 0x7c07a89970476 0x2fec603436d959a)) (q (w 0x32c419086fd0112 0x2b3400f81a106da 0x95c11d80f5132e 0x1c8437e897e8343) (w 0x19fc21285231d56 0x23b41908a290ab6 0x237c578811116b6 0x193c30f8eb519c2))) (q (q (w 0x9244e98caf136e 0x6847e1871d0432 0xc412b81591482 0x169c2a085590af2) (w 0x2b3400f87711272 0x283c11d80f5132e 0x3d6735821c8063 0x5663db865d0fc9)) (q (w 0x6860858149160d 0x296210ecd510061 0x123433f423b9716 0x2d6c57888ef1942) (w 0x95e32685a711a2 0x122424a8b3f1941 0x169c2a082570ab6 0x1fdc11d42578c9a)))) (q (q (q (w 0x8ee0188beb141e 0x3b0a1b6cbd90061 0x92412189b7195e 0x2b140d68a59043a) (w 0x283c4cb87690b4e 0x2b4432687770476 0x1fdc52c41ad86da 0x187c4db8249072f)) (q (w 0x32cc3b48a8d04ae 0x8ec1b68ad1035a 0x25c20d6c9970062 0x8cc52c89d319d2) (w 0x6b60d682350442 0x2962119cd4f0061 0x283c4cb82331e1a 0x2faa0d6c1ad136e))) (q (q (w 0x25c2119c0310c9a 0x2bcc11b827d1d0e 0x53c1c4823314ba 0x179410e8a410652) (w 0x6b40c5810b0f4a 0x169c2a085590af2 0x12e20d6ca0f0062 0x1c3c5f784250a66)) (q (w 0x318c3b282f90ac2 0x17c6008409156a 0x438c6718321032a 0x239c46f884316b6) (w 0x62c0a785e51fc6 0x169c2a085590af2 0x19343bb8d511482 0x1e0c1908bd915a2)))))) (q (q (q (q (q (w 0x1e7c3a380ab0f4a 0xc40d68283141e 0x19c43628ab4843b 0x8744cb8cb3151a) (w 0x15643cf8783157a 0x6b405e80310506 0xc486b8ac5141e 0x30646238b648063)) (q (w 0x233a05ec38b0eba 0x37b20d6c16f02ca 0x2b3210eca0f1a1e 0x343c52c821d1a9e) (w 0x24741d0421d941e 0x325a119c21d1962 0x233c238808904da 0xc455485d70232))) (q (q (w 0x8ee094821d153a 0x1b5c15687151ba1 0x11bc7b142579ec6 0x6b41358d2f04ae) (w 0x175c788817102de 0x87454e80311552 0xcbc15642578112 0x2aa47648acd0112)) (q (w 0x8ec10e8a9d0062 0x2b1c6f6423b84ae 0xa0e5708ba284af 0x9946f687f315a2) (w 0x25f471f42f986c2 0x164c55a8645065f 0x2aa412e826504da 0x32d4566436d8062)))) (q (q (q (w 0x2a740188aa905f2 0x32d455442f9843a 0xe7610e8a9d0062 0x2b447f8836d0559) (w 0x37b43f9824d0642 0x42cc09289b70c3e 0x170411982f90232 0x2a3410c839d159a)) (q (w 0x8ce10e8a9d0476 0x6d42ec82571599 0x4640d690b30466 0xc455482f90252) (w 0x283c10ec21d153a 0x2e3c27184188467 0x119a11dc42b0aba 0xa3c2904257967a))) (q (q (w 0x127c60a84a085f3 0x1bec48b891910ce 0x2bc4653837086db 0x71a1cec77f15ea) (w 0x9c60641c78f2e 0x2b6a1ebc74f1dd6 0x2bac0a48669002e 0xe0220dc64f044e)) (q (w 0xd0a1c0ca6713d6 0x5242c043438106 0x1fe405f8a2888c3 0x29205fc1c7144e) (w 0x13414d40a585aa 0x119e0a58b20838f 0x88e03582231b7d 0x37e2244c5191e7d))))) (q (q (q (q (w 0x123619085ef19d6 0x293224acb931ad5 0x225435345198ffe 0x156e5a68b508a43) (w 0x15865708ba31405 0x17063f98b771555 0x2aac2e086eb0ac1 0x1fe455445618fe6)) (q (w 0x2a7228cc5190ac2 0x28622e0c0010ff2 0xab402688cf0242 0x3e3c5c18275007e) (w 0x37a22ecc00104da 0x197686486299742 0x391c25684a70161 0x1c04041866d119e))) (q (q (w 0x2fb432e8f910516 0x2c64bf8cb10642 0x9741518f8d1705 0x24d44218093143a) (w 0xe3c2ec80b10f36 0x265c2dc8771029e 0x1042049c001043a 0x58470a8321049e)) (q (w 0x1fd41be8d81043a 0x290424983350156 0x24e0008abd0126 0x4049803f0ead) (w 0x2ae00086968127 0x142c3ec854706d9 0x22ec2c085851cce 0x24cc30b8af1199a)))) (q (q (q (w 0x1943cd827f1256 0x24dc520814f071e 0x2a341d084590156 0x2b143b88abd0126) (w 0x8744cb85b914f2 0x193456840658002 0x2c43cd40938002 0x24cc2ec80ab8eae)) (q (w 0x25c411685df1082 0x1dc48648a3d01e6 0x8cc4cb838f0b72 0x58600083b5136e) (w 0x876148828b0cb9 0x274c82481610125 0xe3c055810d1256 0x8cc4cb85b90ee2))) (q (q (w 0x26dc07980b10eae 0xdb600090c90266 0x19dc04983c30081 0x8b44e9897102c2) (w 0x4cc4db8fb7021a 0x16e43b890c901e6 0x87401f80b10eae 0x1fec520838f029e)) (q (w 0x4360008233132e 0x11c7fa8303002d 0x160482489570786 0x1a942dc8a790082) (w 0x8cc4cb838f029e 0xd9c3f5404195e2 0x24c3c483e70e16 0xb6418580410c8a))))))) (q (q (q (q (q (q (w 0x24ac421810d056a 0x29041c780ab126a 0xfc3ab80b10ff6 0x265c2dc8771043a) (w 0x2e8a01fc0010466 0x10601f806505ea 0x19741b6804d0811 0x19413e80010082)) (q (w 0xa3432e4041807e 0x1940208a41050e 0x3afa01fc001007e 0x3e141b040418d0e) (w 0x15a455640479a56 0x187c54e40659a4e 0x2ae0008a828127 0x1aa2058c65f1af5))) (q (q (w 0x340c05f410d82de 0x8766598a8e82c3 0x8b605c87ef0061 0x1e7c3c087ef0439) (w 0x1e5c5e680b90062 0x179210ec7a5165e 0x1fbc54643039da6 0x2a3c181806506cf)) (q (w 0x2a72032c7a51d46 0x1fbc1b6caa90062 0x10462468412876b 0x193c3b08ce319c1) (w 0x2a7c48589d502b6 0x2c9c75183b51556 0x1dac3a38d4b081a 0x315c208836d0f3e)))) (q (q (q (w 0x1694208836d1d46 0x1943d285d50bb6 0x19610e80bf19f2 0x31ea249c61d0abd) (w 0x2a4451b8aab046e 0x25da253c96b1396 0x42c05c80310c3a 0x37c45c382370ed2)) (q (w 0x28d411381a0895b 0x3f8c50041a19382 0x68481a889111fa 0xdd47ce84ad0eee) (w 0xf641ee83db094e 0xc6c20683a90786 0x2e2c2098df9064a 0x6863d285d51cfe))) (q (q (w 0x160c46e81f92059 0x40d41de82e906e6 0xca44dd814f0efe 0x210c44985410c3a) (w 0x234457888db1036 0xba63b4810b0f52 0x1921edc52d0cfd 0x2f647ca40658342)) (q (w 0x1945c589fe8343 0x1945c58e8c80cb 0x1945c5897a80cb 0x35445194065843a) (w 0x129e17a829a881b 0xe241948a1706a1 0xc846a88c1d1466 0x3b4c54144ad8206))))) (q (q (q (q (w 0x16944428841074a 0x12b420683a58f4a 0x75a206c2190ece 0x2a347428ba70dc6) (w 0xe2419483a5137e 0x1e7c51987410e86 0x8642068a851aa2 0x2d442f241d78f4a)) (q (w 0x1e943cf87410f0a 0xe940d08a8c874b 0x8744ff81d71352 0x3b2443441a180ca) (w 0x75c73f8a0083af 0x27dc1748a0083af 0x280c2d683a91406 0x283c7648a0107fe))) (q (q (w 0x39fc6a881a103ae 0x302c38d41d78342 0x2fec37843a58e46 0x103629b84b30e22) (w 0x1403c827b17b5 0xd0456b86eb022a 0x4566a88c1d0642 0x1c8c1d284b302f1)) (q (w 0x1b8c08a41798642 0x1fbc1b68c1d02f2 0x1e947648e7f0f9e 0x2a7a08ac1a103ae) (w 0x1e7c5ec83550172 0x210c5d78ffe83af 0x2a7c08587a911b6 0x1d8c3d285a51556)))) (q (q (q (w 0x3b2473f81d706da 0x12b627984b883af 0x68408a8bd903ad 0xc208ac0650432) (w 0x26244c5886121be 0x6864c38e7f1d92 0xed208ac21d022a 0x12b20ebc5791cfe)) (q (w 0x1614378840d08a6 0x2bc42048bf302f2 0x3254468805f0752 0x26e46cf897919aa) (w 0x18743b085410b4a 0x386c1ad440d829e 0x18740a7840d047e 0x75c54f8a430ec2))) (q (q (w 0x15e410c81a106da 0x1e942d28bd91cfe 0x1d1c60e8d511bf6 0x68605f80010f3e) (w 0x684251800106cd 0x68610e8065022a 0x2a0c5cd8c430605 0x2bc1da41d78f2e)) (q (w 0x134417e870e8607 0x7a4127863d0b6a 0x39f43748ba306b6 0x5e418187ef06da) (w 0x1e7c55587471406 0x3b2473f87a517b2 0x2fc60e81a103ae 0x196032821d022a)))))) (q (q (q (q (q (w 0x1bdc13f82dd1065 0x2e9208ac3d305ca 0x5e63db86590396 0xdc41cf82e30589) (w 0x196464941a186e6 0x11b425a41cb8f16 0xb767768cc283af 0xb8e08c81651e21)) (q (w 0xe120f2c1e50759 0xc6c0d742fd8726 0x134025837c8607 0x2a3c61b89fe86cf) (w 0x24dc24a43858fe6 0x15d400881f08727 0x7cc3a586090756 0xdb401f8a0e8023))) (q (q (w 0x8cc4cb403f9552 0x187431289aa83e7 0x2e8c3998298873f 0xf8c5408d170816) (w 0x2fc19a87f31ee6 0x93c29d831c8533 0x1bac0d7901b1efe 0x28946ff81e904f2)) (q (w 0x104424683931ab6 0xa6449b8c6b17fa 0x9e61c280bf066a 0x262214cc0010ac1) (w 0x251a18ec5cb0b7a 0xbe414784ab1f62 0x1bac7458b37074a 0xf641c287f51bf2)))) (q (q (q (w 0x2e8c74542f987be 0x3b40e742f985f2 0xe1626f843681db 0x1ea21d5c557001d) (w 0xeb62d987630216 0x21c21dac7f1153d 0x6746b1883d0c1a 0x2d244e043d98eca)) (q (w 0x1914326864f1486 0x10de1ef894c881b 0x318a051c0a303d9 0x2ac54641ed97f2) (w 0x1bfc23a866c8157 0x15042d3849288db 0x123605c80310ec2 0xd7e19c812106bd))) (q (q (w 0x40d41b990d5069d 0x53c3bf8891110a 0x12f2249c7630652 0x125625d866d187e) (w 0x2fa164c2c91fdd 0x5ac33042dd85ba 0x12b63bf8fd48947 0x4020f8c1f103e9)) (q (w 0xd6c05f41018a9e 0x137e12e8c1886b7 0x142e4ff842b1401 0x155e2f085d510c1) (w 0x12522b0c14f1cb9 0x12c224ac04b00ae 0x174405544b1801a 0x89c63d40ab8bb6))))) (q (q (q (q (w 0x32a444089528b03 0x21040cc458580d2 0x41c2c245b59122 0x17461c48af68b0b) (w 0xba219fc33f0755 0x361c4cd42e98ffa 0x6740a3806b1b2a 0xeae1ff8219032e)) (q (w 0xe240cb88811375 0x40c1df81c88bab 0x15540ba859c8393 0x2e4667803082eb) (w 0x17862218c5e8bb3 0x1ecc31780e70ae1 0x182645487c881cf 0x267c4f88ce91901))) (q (q (w 0x185e03283a90746 0x218c33f848f218d 0x1a4407890711de 0x4fc0a288d116b6) (w 0x322c30f8d6113e2 0x29c209fc2270d8a 0x92c4b08c8118fe 0x27dc09f899f19f2)) (q (w 0x26f42c082270ca6 0x1dd41d489fb0c2e 0x281c3628bd91422 0x4fe0858065183a) (w 0x172409f8d21017d 0x256c36d825d00ca 0x358446b89011092 0x120c500850b0c3e)))) (q (q (q (w 0x307450386c50d06 0x3a4a0a2c97b00ca 0x3b3a247ca0f0002 0x25846b58a710c1a) (w 0x267c09f82a1017e 0x16ec65a897b028a 0x123c50088750a16 0x3074503868b0d8a)) (q (w 0x4fe50780650906 0x1c6c28988a9174d 0x2c9437185ef0e46 0x120c507813f140a) (w 0x2f6450887ef00ca 0x51637a87da827f 0x3a72109c2130901 0x304a21ac43504c2))) (q (q (w 0x1e2c32f8aef0a2e 0x4501854d0c12 0x4fc5068e8f0f62 0x2e4747448f9422) (w 0x3a9a285c13f141a 0x20d434a45ef827e 0x283c5bb8b3509ee 0x28042858a030bde)) (q (w 0x123e0ea8a11091e 0x258c75b8a2501c5 0xea43cd87f9141e 0x4fc506875b0b4a) (w 0x5a4110903e89ef 0x198c2eb89bd12f6 0x5a62d281d50752 0x5a4285c8751d1d)))))))) (q (q (q (q (q (q (q (w 0x24d442185591d6e 0x4fc506877309ee 0x258419287228bdf 0x283c291852f0dd2) (w 0x27fc11087f90cfe 0x19640b489bd0bfa 0x7c50186630cbe 0x191430f85a50bde)) (q (w 0x24cc47989351086 0x4fc506877309ee 0x1fe47508a0e82d3 0x5a43c4813f141a) (w 0x4fc2858a0c82d3 0x368450744f78ab2 0x4fc50685930ff2 0x18220b4c16909ee))) (q (q (w 0x1fe450787b10d02 0x264227bc13f141a 0x283427b8a030ff2 0x123c0b48a01027e) (w 0x1bac2c941699422 0x17f431986590f9a 0x3aec43a86811786 0x92c1928982891f)) (q (w 0x267c2478e8e89ef 0x4fc5068a1102d2 0x283c7e782fc82d3 0x1e3409f8a0d0ff2) (w 0x2fa247c9f707c6 0x37e46d2450b9ab6 0x28440b4848e8bdf 0x1a4083819882d3)))) (q (q (q (w 0x17f63b9882a891f 0x88e3b981470445 0x31e2234c4690945 0x206c39d87390d1a) (w 0x42c4968b5b126a 0x33402789de8947 0x336244809901a2 0x2fa068c10b12c9)) (q (w 0x5a44fc41338266 0x2bf20b4c7ff0fe6 0x4fe0b48a0d027e 0x2fa0b4c6631c69) (w 0x19642454125824a 0xce405f448b89a2 0xfd61fa81588673 0x2fa132c265017d))) (q (q (w 0xd7405f435986b2 0x4b609680be86bb 0x4da1b0c361017d 0xd0409d41378682) (w 0x4be09780be8277 0x2fa08ec11d017d 0x48405f41198232 0x4a609480be8243)) (q (w 0x2fa09ac135017d 0xcd405f426b84d6 0xd5e1ab80be866b 0x2fa19bc337017d) (w 0x9c405f426d84da 0x9de1a0827684e3 0x2fa13dc34104f5 0xd0463b460998d6))))) (q (q (q (q (w 0x197661780be8c2f 0x2fa330cd39017d 0x34a405f46779a32 0x1a3668480be8d17) (w 0x2fa34bcd23017d 0x359c05f469d9a56 0x1ab65fe80be8d53 0x2fa378cb1b017d)) (q (w 0x3c0405f46f59cb6 0x1c561a08eea8e17 0x2fa38ece49017d 0x3eac05f46bb8d76) (w 0x1dc668780be8e77 0x2fa3bbce03017d 0x185405f477f9596 0x102620480be8c2b))) (q (q (w 0x2fa3c1d0c5017d 0x2e0405f47a99a0a 0x1f6686080be8f7f 0x2fa3f5cb9f017d) (w 0x20dc05f46718ce2 0x208e1a089228ff7 0x2fa39bc737017d 0x9d405f40af815e)) (q (w 0x20ae86480be84eb 0x632419c3411dd1 0x291405f418d8682 0x2b605680be906f) (w 0x2fa41ccba1017d 0xd044c648619502 0x15ce1a0857290c7 0x2fa14ec3410539)))) (q (q (q (w 0xd041eb42338466 0x7ce0f980be8683 0x2fa1ebc411017d 0x11c05f403f807e) (w 0xd7e1af80be808f 0x2fa208c629017d 0xb8c05f43938726 0x10602080be85c7)) (q (w 0x30205fc53901a9 0x1a1c22240c1841e 0x83e03588d281ab 0x1b9439184e90d45) (w 0x13a62da8372888b 0x21041078ce912d5 0x1e942d28389110a 0x346c13d45b59506))) (q (q (w 0x18a6152901f01b2 0x20ec57a8eb1184d 0x104c122896b041e 0x26fc554862904fa) (w 0x3074551877d0b6a 0x1e043a083890652 0x280c3d285a50642 0x17422dac9ad1506)) (q (w 0x272c2b083d50436 0x62c4d687ab0b6a 0x169460e8aa30efa 0x104a10dc3550f4a) (w 0x2aa21d5c1d50756 0x42c5488b510fde 0x169444888410756 0xc844e587a51002)))))) (q (q (q (q (q (w 0x120c10d8a030746 0xd543a0838900ca 0x1ae466585aa8437 0x1ee419b87548757) (w 0x16b42a08e5e8b6b 0x74630181d08c53 0x106a3d5c78b1c0d 0x33f4410441b8b66)) (q (w 0x64c10383bb006e 0x210442b8673069e 0x222c44881bb1782 0x13ac49d48679e72) (w 0x3bec5d848698bfe 0x371c602856290e3 0x173c6c445638ebe 0x47c264475f8a9a))) (q (q (w 0x11c472648759df6 0x22561268ea29103 0x1e2c3db86590fc1 0xca41c583729137) (w 0x1d34826835c914b 0x346c5128c7309e2 0x2e401844f19726 0x22a63a3835c8063)) (q (w 0x2b3a45ec7f90061 0x2aec14988dd927a 0x265460d89b49217 0x2d6c3c183ad125e) (w 0x109c55888df1566 0x16a4018861d0a82 0x28fc3278a0d1216 0x352c44b490b917a)))) (q (q (q (w 0x5c453b833d0f26 0x41dc0d48926922b 0x1094559803d210e 0x1bac2ae8edd03a2) (w 0x2b344778b5b04b6 0x4443f7861f0cfe 0x9244b789b50a5e 0x194c48a8219049a)) (q (w 0x225c58082b7159e 0x1e4c53b8555067a 0x7460b881f70b76 0x1fbc16987c71599) (w 0x2ec1788acf0546 0xa3461e8f790e9a 0x1e4c50689ed14ce 0xbc6005817103ee))) (q (q (w 0xadc4b7830f1a65 0x74617881d0861f 0x28e15b80a303e9 0xbc605d8a671419) (w 0x2acc13986ef0d3d 0x2d6c2ae8edd084a 0x1fbc33f8acd11de 0x187c08882190ca6)) (q (w 0xf8c18d840a84e7 0x9244da8273159e 0xbc4126896f0a5e 0x1e4c0b881d119f2) (w 0x22240cb41d18b76 0x2f045ad874484e7 0x74455342f18ed2 0x309a0e8c90b147e))))) (q (q (q (q (w 0x7ee194837303f6 0x10f621e86e50d35 0x102a34fc26d0d45 0x195c25f43118622) (w 0x1e7c3fb83548ddf 0x22265268aa70e8b 0x42c2228c5f508a1 0x92455645f59202)) (q (w 0x242e306861f135a 0x222248ac79f154d 0x1b1419749179716 0xab4550890b04ba) (w 0x14bc2d280db0356 0x1e947e98321174e 0x1fbc5548cb300ca 0x934121896b1f3a))) (q (q (w 0xd543c089170432 0x2a8c0c58889122a 0x36e5018aa7183a 0x36a197cb5b1db9) (w 0xbac29043558a32 0xbae1c5877305ce 0xbf2444c33906b5 0x2b843f3490b9746)) (q (w 0x42c407b8384922b 0xe3c63c869316ca 0xca434186c30eb2 0x14645ec8aa6870b) (w 0x49e0938330922f 0x276c2bf85dd110d 0x13b428784b08663 0x1774220869b0976)))) (q (q (q (w 0x276c2bf854f0e9e 0x1dc20f43318662 0x20ca276c4bf096a 0x107c21184bb0112) (w 0x3c4220868b13b6 0x432a2bfc5dd0662 0x32cc5668a0d02da 0x3425d862f00b6)) (q (w 0xc54275857f00ee 0xcc407884ed0a66 0x15fe22089db0bba 0x34317816d1bd9) (w 0x3c4276853309d6 0x16c198831513b6 0x11042ee80770976 0x84c68e40778afe))) (q (q (w 0x1dc09f42138432 0x1904044882280ef 0x107c26984230976 0x3c427684eb00ee) (w 0xcc43458127062a 0x1de22089db0bba 0x19042d586e310c9 0x37b448a803a824f)) (q (w 0x1e3456743158fe6 0xefc0b987ef147e 0x2a9c2d982310ec6 0xc544ca8acd136a) (w 0x1d54388825d1cfe 0x1dc2ac869b181a 0xc56220908700be 0x1c443f08c111fb5))))))) (q (q (q (q (q (q (w 0x1d8c1df81728663 0x2b344da8a3f0462 0xa7c3d18383132a 0x1dc198894f04ba) (w 0x1fc4077417380be 0x26540328bd71302 0x120c0b985b3132e 0x1e8c553417380ee)) (q (w 0x383c568417382e6 0x421c3fc87f31bda 0xc543a181730882 0x22c0c680e90b36) (w 0x18047898025026e 0x49c2a785ff0c5e 0x12d4275853b0a66 0x22e03b84410976))) (q (q (w 0x3b943c487f30075 0x153c3008f130312 0x120453584850c82 0x15642bc80010362) (w 0x6341c041738116 0x421c03b87f50686 0x49a14fc3210882 0x27bc2208f4d103a)) (q (w 0xbc1908276862b 0x9de5f383f10606 0x164c0c686e72045 0x9dc32085ff0396) (w 0xc543f98ded15a2 0x1dc2208fcb0ff2 0x3c4a0b9c1730a32 0x110404180250682)))) (q (q (q (w 0x310c44d8fda8607 0x1bbc25f86a30e22 0x3f2c2208025005e 0x39458a8fda8663) (w 0x3f2c03b8331031a 0x9dc86540e58a9a 0x15643f7803b17ae 0x17fc3208be71f96)) (q (w 0x16543d18acd062a 0x5cc045831501ca 0x131c242848081cb 0xc560d8848084ef) (w 0x3b92198c0e50116 0x1fbc0c4803b0f12 0x49c2a786011e26 0x1564566833108d6))) (q (q (w 0x3940b9808b04ee 0x3940b98aa70002 0x29ac639831482e7 0x394045844102e6) (w 0x145c5f181b082e7 0x307462f84810956 0x110404580e502e6 0x1d3c21e86408117)) (q (w 0xa742b98f1310aa 0x22e03b84410116 0x1d3c2a88a23026d 0x1104045856f0aee) (w 0x3d44006408b80ee 0x1c54210843d00f2 0x31f4350874f0a9e 0x39604584410ade))))) (q (q (q (q (w 0x1c54210853307dd 0x5ce22085510962 0x626006853303ad 0x39fc2098ded14ed) (w 0x108c25a869b0e2e 0x3c4c08f81e9083e 0x18c40c4863902e6 0x110404580e50c6e)) (q (w 0x47c18186ee823f 0x110404580e50c62 0x62439b84ce8117 0x3c4c080874f0962) (w 0x22c05681331712 0x49c2b740e58882 0x2b426484cf0842 0x40607284410116))) (q (q (w 0x47e0c485370af5 0x49e39b874f0de1 0x49c220811f0201 0xf0c6a441018116) (w 0x20ec326839d0076 0x16e40a785df0b0e 0xea4229821313ee 0x38145068a0312f6)) (q (w 0x1dc2ac86a304e2 0x3c4c07984d101ca 0x1d442bd853b0c06 0x134c3a18f310d0e) (w 0x15bc2ff80ad024e 0x4042a784410116 0x6267ec8fda81cb 0x207407287110fc2)))) (q (q (q (w 0x134c3a1857b0c02 0x15bc2ff80ad024e 0x4042a784410116 0xdd42b08a3681cb) (w 0x1a7c38b82aa8363 0x1e74027805b01ca 0x49c269857b0e86 0x11040458101015a)) (q (w 0x1e7440e818881cb 0x62622081010e86 0x1a8c1388e0f1bd9 0x62464d87e10e22) (w 0x1d0c3ce80e50976 0x15bc30085ff103a 0x404269857b0a9e 0x110404580ad024e))) (q (q (w 0x8642098c88815b 0x39fc7478a0c81cb 0x20740568c0d04da 0x22e220808b0202) (w 0x37b2056ca15132d 0x4fc8438fd90506 0x428c41018882 0x40604585cf0202)) (q (w 0x49e2a8854f0961 0xfc20c4c14f0ba9 0x153c0b941d78642 0x180c64e843882e7) (w 0x84e5ea87b70bfe 0x176c50680790811 0x2cb213bc1010116 0x120c13b829d8ffa)))))) (q (q (q (q (q (w 0x9de04581010ab2 0x4042ac84830539 0x4841ae43038116 0x9d453b43158ea2) (w 0x176c0808277062a 0x283213bcc0d0116 0x22c2ed827704da 0x29406742778202)) (q (w 0x1b8c34f8a0c862b 0x4042208277159a 0x2a9a13bc08b0bb6 0x176c08083318002) (w 0x37621a0c08b0b9e 0x2b8470787e30bfe 0x1b9c3fe8a5711ba 0x2f9c60686a30e92))) (q (q (w 0x173c55384411bc2 0x176c0808341159a 0x72451f43758116 0x1f9482789b50786) (w 0x1d2471188690c62 0x1a6c3918a650e86 0x1d8c22086e7059a 0xd04566837511ba)) (q (w 0x2ccc2e78aa704ee 0x176c08085590906 0x40c0c441c98116 0x28fc166c231077e) (w 0x2b343188213136a 0x19040eb8a0c8427 0x29941908a0c83af 0x84c0eb86371276)))) (q (q (q (w 0x2ccc2d288dd0392 0x173c55385590906 0x176c080834104ee 0xd04566829d0116) (w 0x176c08085590906 0xc0c53041c98116 0x173c2ed8101154e 0x31540cb41d78116)) (q (w 0x221457a8841206a 0x53c194835110fe 0x3cc3b188bf147e 0xa7645f8a3e8427) (w 0x5cc7aa82130712 0x120c59985a507e2 0x9742e78aa70ab2 0x4040e48bab159a))) (q (q (w 0x421c13b808b0bb6 0x75c190826f0882 0x22c2ed8101141a 0xc94358807282e7) (w 0x25bc4e889b50a76 0x2ccc11b82270462 0x176c08085590906 0x2832039c1c90116)) (q (w 0x84e04585db0202 0xdfc1a186b1215d 0x22c2ed87f5053e 0x1d446f082770202) (w 0x1b9c0e48c0d1fd2 0xc8422081730d46 0x9f4313429f8426 0x326c1538389032e))))) (q (q (q (q (w 0xefc4da86b10262 0x28fc0a783290312 0x16940eb8321053e 0x9dc2ac84831666) (w 0x173c5538a6b05c2 0x176c0808c73159a 0x30347f480f30116 0x84c0e4844102e6)) (q (w 0x8e40398a5682e7 0x176c0808b3302e6 0x1ce2ac84830116 0x22e2d989290835) (w 0x38e07181011d6d 0x842080c6371ca5 0x19ac02a8243164e 0x5bc798859f1e42))) (q (q (w 0x309c02189f282e7 0x157426c89648087 0x1a9c5d68b648313 0x75e185813e8393) (w 0x8465458ea9154d 0x3902109c00101b5 0x19c409f42778e5a 0x1aa450d868c853f)) (q (w 0xa9e5718b5b0856 0x3dda181c14f0b0d 0x25a407a836b0a92 0xf3458740f586c6) (w 0x1b142fa88d6864b 0xd063b28edd0856 0x17421a1d029027d 0x1de4113814707aa)))) (q (q (q (w 0x9a6134813e86d7 0x4fa012c0251985 0xa3c09f43758f06 0xe063628848851f) (w 0xea60a0814b1005 0x24e1cf8093136d 0xfbe54f80b91555 0x106e35c8dbb0d79)) (q (w 0x3122042c085027d 0x18f221cc72b0e7a 0xd6a21ec4c709a2 0x1d1c2f285690436) (w 0x35443cf87a5146e 0x120c3cb80db1316 0x39f43a28a4d00ca 0x1da408582728437))) (q (q (w 0x13c3df8cd28883 0x174c096816f0366 0x1206135813e88d7 0xd82255c657096d) (w 0xab409f44b18902 0x136608c8888896f 0x4fa132c265027d 0xa4409f44ed80ea)) (q (w 0x162441a87c88a2f 0x4fa2a4c59b115e 0x9b409f454f9746 0x15ce3a8835a8ac3) (w 0x3a8a2bbc75306b5 0xce41ae457b8492 0x174c23582dc8aff 0x19640e742dd825a))))))))) (q (q (q (q (q (q (q (q (w 0x2e94726446b8cc6 0x2245ed840904d6 0x8ca171c2e30bae 0x4fc23285958ff2) (w 0xd6c3df906a88cb 0x191422985490352 0x22d4477867f0936 0x14ac4b982a70a5e)) (q (w 0x2a7c5478a6f1ede 0xb8c56987f31dc2 0x291c05783211806 0x93410c87710ff6) (w 0x9ae135823307ae 0x1d043a587b31e49 0x1ea43e481a9033e 0x1d3419b8e2c833f))) (q (q (w 0x9ac151835905ea 0xf5c205819f0c1a 0xd543fc8233015e 0x9ae09f832108ca) (w 0x3f6426c841f0a91 0x92412181a30356 0x68e03f80750ee2 0x68c1eb84651fb1)) (q (w 0x9ac232813f06aa 0x2bc0cf83d68347 0x9b461e82ac833f 0xa2c41542498d76) (w 0x1b1407982ab1576 0x23bc5ad82a71dba 0x25bc329852f0cfe 0x86412689d10eca)))) (q (q (q (w 0x2acc2dd8c3d0c1a 0x13640cf83d7015e 0xb8c11982491516 0x2a6c56787ef0642) (w 0x68c1aa8771196a 0x5940b78a76833f 0x67e0cf813e84d7 0x4fa136c2a3027d)) (q (w 0xd0c55d428b8516 0xaf2151c97d0d8a 0x9c42da8ae10622 0x136453b82a31566) (w 0x19142c5867f11de 0x14bc2b982190b4a 0x1874258836104ba 0x25bc3c58ea10466))) (q (q (w 0x2a6c75181a9112a 0x164a151ccb505ba 0x6a41b082a304ca 0x1c2c09f42a39d46) (w 0x67c1518bcc855b 0x8ca151c3550346 0xb8e306861d166a 0xbd63c58ea10465)) (q (w 0x1a5a037c24d00dd 0x29da1a1c8ef16b6 0x11962588cb509b2 0x1194094811914ed) (w 0x388c25e4465996a 0x140058a8b174a 0x19fa24dc16f0396 0x167c322853f0686))))) (q (q (q (q (w 0x1b643d743438b36 0x2acc1388ae10622 0xd0c23c8abb0682 0xd5c24d85bb0a5e) (w 0x86417a878b04ba 0x72c0e7889512de 0x1194005857b02de 0xb7454d82e30546)) (q (w 0x3a8c0d380f30486 0x68c1aa819f196a 0xd5e4c2813e84e3 0x16ec297834300b6) (w 0x69c138849b02de 0x25bc10c82f50f16 0xb8c1518465112a 0x32d475182dd1536))) (q (q (w 0x9c60d18355033e 0x6cc02785770b3d 0xa8c232816f04e2 0xd540d1819f0f16) (w 0x68e18589e6833f 0x2b8415e82f30815 0x5843df826504e3 0xa8e1ad833706c2)) (q (w 0x2b8216ec5110a79 0x40cf42e384ca 0xbd64d0801e85e7 0xbd617a87ed0075) (w 0xbd2185c0010465 0xd840cf82a3055a 0x67c18582a31f8e 0x2b3a156c7bf0f3e)))) (q (q (q (w 0xab465987ef1fb2 0x67c18587bd0546 0x19847e382328547 0x15e413c893f1132) (w 0xa8c0968129033e 0x3a8c7e34279843a 0x2bc425689d10486 0x28fc2d3848d11a2)) (q (w 0x9e410e82a301e6 0x9e60cf80310906 0x67c156c5c11721 0x120c151821d025a) (w 0x2e42ca827885eb 0xab205cc19f05ea 0x9e60cf82a3025a 0xab617987ef0465))) (q (q (w 0x2f5c179c1a91d45 0x4b413c82ad153e 0xe7c40542f58546 0x49407980310ec2) (w 0x116417a82a3025a 0x3e72096c19f043a 0x15e412181a917ae 0x3a8c0d4c2a3033e)) (q (w 0x12344688af1084e 0x150410e82a301e6 0xc2e0cf82f50b4e 0x6a41858cfb13a9) (w 0x234457884270c9e 0xa8c079812d091a 0x67c17a85a70a82 0x137400f412d843a)))))) (q (q (q (q (q (w 0x1d420441a9959e 0x231400f85071d6e 0x464094819f1516 0xbd405c86a50546) (w 0xc841244075825a 0x1b1c362813f1566 0x3a8a124c075025a 0x92400f89d10486)) (q (w 0x8b40d484270c9e 0x3cc24688d115e2 0x169c2a086a50546 0x4b40cf80b905ea) (w 0x22f40cf401f80ea 0x29dc148816c80eb 0x2aec15181190252 0x2e603a813f003e))) (q (q (w 0x28fc5d484ad13a1 0x8b456782930e66 0x16a42ec88d115e2 0x26d455d80b91516) (w 0xa8c09280f300ea 0x67c0188761003e 0x120c032407584f2 0x2afc17987a08173)) (q (w 0x1d460e82ad200a 0x30b200fc2a3003e 0x4fc58983211806 0x7c3b489d502b6) (w 0x1d660e822d157e 0x1d408cc24319f5 0xfcc5ec861d043a 0x49665a80da80eb)))) (q (q (q (w 0x49203ac79700ea 0x1d63cb80750062 0x49665a8fd306d9 0x4943cb8cb50425) (w 0x4943f78216824b 0x1d67e9879700ea 0x1fe43fa825b15a1 0x33c4790837d1fee)) (q (w 0x2b3c52187930932 0x2902092c16f00ea 0x3de451f87f91cae 0x72c6788f21001a) (w 0x21ec0b780750f16 0x1fe44928a408253 0x2fbc373871e825b 0xdf43fa83df080e))) (q (q (w 0x2b32096c1b5025a 0x113c09687ef0f92 0x3fdc29e86050ade 0x3c842c48ba50cd6) (w 0x1d47988cf119a6 0x5bc0378129024a 0x4b639f86d110f6 0x1afc31784d5023d)) (q (w 0xad413d81a2823f 0x1fcc51f416d803e 0x4a4092812d0f26 0x1cfc368807510f6) (w 0x496368887b021a 0x171c0e4825d06ad 0x4a600f87f9151a 0x16c096cc01027d))))) (q (q (q (q (w 0x68e492866a833f 0x2b3439f805d0a3a 0x334c3c58acf0fde 0x113a0d4c07502de) (w 0x322109c56f1d0a 0x19fc2488809011a 0x23cc1bb86b301be 0x224c41889071242)) (q (w 0x1df448288fb1206 0x54479c40c98a5e 0x841a281bf101e 0x32434886930592) (w 0x21ac40a8877060e 0x1df419483bb168e 0x32636286830ece 0x1acc34884870cfd))) (q (q (w 0x213448388ff11de 0x1b14341884b109e 0x2e5c3d680c881bf 0x14bc06f83d50122) (w 0x97c34884290efa 0x1a0c3b386c50d26 0x8140df88c0842f 0x24440a888591012)) (q (w 0x1bdc05488e119ee 0x1a4c0108429042e 0x1d9c1ea877d0d22 0x242102c6c50d06) (w 0x238437b87d10192 0x37c10288fb120e 0xff43b386c50736 0xa5c22d8ba31566)))) (q (q (q (w 0x29cc1ff86db183e 0x2aec3be8ac106c6 0x1fbc56689d107aa 0x7c545852f159e) (w 0x1f1c306827d00ea 0x6a40d184fd0426 0x162456787ef159a 0x67c66988af0f16)) (q (w 0x86401a81250c8a 0x1b544da81b301e6 0x25bc0da873f021a 0x2460b7806f00ea) (w 0x1a64064c2a9027d 0x15bc06fc7c51cd2 0x2b3c3f78acd15ba 0x2c547ac8fe11e66))) (q (q (w 0x2460b780750122 0x3f62071cf5301c5 0x2c547ac8fe101be 0x37e2b7809102de) (w 0x3a140e7874102e5 0x3f64227825b124a 0x2c4409441738b12 0x72c32f800d09e6)) (q (w 0x1cfc36880e302e6 0x3cc36a810d024a 0x15bc048816f0366 0x1e2c0b9412981be) (w 0x1cfc368812919e2 0x15bc048816f0daa 0x1fcc077412981be 0x1dcc3d783c30a42))))))) (q (q (q (q (q (q (w 0x1d1c02e827d0716 0x11dc28e82df0e82 0x16247fb86411e42 0x17fc0e7801f021a) (w 0x1b440b786d50e7e 0x1e6c321867e80bb 0x1fe47f88a8d0b8e 0x33c400680e30c6a)) (q (w 0x17fc02e878b0cbe 0x43432281290c1a 0x5bc0da821900de 0x2441c5875d0ee6) (w 0x3202ec01f024a 0x3f64037c6350c5e 0x17458a8f3301be 0x47a02ec16f0122))) (q (q (w 0x3f6409f809182da 0x2440d940df80ee 0x1e2c06f407780ee 0x6cc3688ba519a6) (w 0x1dc566409182de 0x334c3c58acf0fde 0x1d40b786d1174a 0x17602e8091027e)) (q (w 0x17403bc41d0c59 0x1c82048c5d70da2 0x1bf423d87330a1e 0x1d2478140df9326) (w 0x36da071c65f0e12 0x13ac38c410d82b6 0x1f1c3da8df8823f 0x39c0e941258e46)))) (q (q (q (w 0x39e238854d1e9a 0x2c3c0ad8e0d1121 0xc6c16b41298c9e 0x5ce570840e82db) (w 0x13fc3fa843705f9 0x3b20cfc25b0d7e 0x225c3fa87af0412 0x3b667c87c30dd6)) (q (w 0x68e19a89ed027d 0x26520d4c28d027d 0xe0a0dac9b5045e 0x99430442058352) (w 0x2242eb80768413 0x84e11d838080ef 0x23aa10bc6390ab5 0x38ac57080011d32))) (q (q (w 0x4fa10ec8cf0f62 0x1fcc47440af815e 0x4475421d843a 0x133c10e893b1886) (w 0x87646784c909a6 0x233a117c7ff14ed 0x310c117423b8002 0x8ec475821d1192)) (q (w 0x21f403b813e843b 0x133c26484d3043a 0x3b244f44077919e 0x2734467821d10fa) (w 0x8be26984c9099e 0x271447a82270bf9 0x232409f8d85186e 0x230c361810b0ffe))))) (q (q (q (q (w 0xe542e2841d16c2 0x374c47c80771236 0x29dc211822f11d2 0x134c43e89cd1d92) (w 0x1da446784cf0992 0x60203bc21d118e 0x1e2c6c2859f1d72 0x1ffc3f988c911d2)) (q (w 0x134c43e8421083e 0x17ac26784c9119e 0x1dc241821d0316 0x18f412d40778f2e) (w 0x23a409f81830506 0x3e943ff87f31192 0x233c269821d00ee 0x24ea03bc4cf0992))) (q (q (w 0x87443e80771da6 0x133c26488cf09a6 0x134c769887c80ef 0x87426784c9119e) (w 0x14602880c08307 0x2032060c0010435 0x1fcc49e422f803e 0x9262ed85568477)) (q (w 0xc213cc5d708d1 0x144443442838c52 0xa463c683f4851b 0xc214bc77313e5) (w 0x1e2c24542a3875a 0xab629c84f68553 0x3c2164c3870865 0x1dcc45240f18bba)))) (q (q (q (w 0xbce1f3831085bf 0x2f420b3c7b102cd 0x92c6ab42f58b6e 0xc2e2df858085fb) (w 0x10a0b4c78b02d1 0x3ac21740438ee6 0xc463b486d281d7 0x95a168c5cb05a1)) (q (w 0x16b41744257882e 0xd0e3b9852085d3 0x10d21abc7270945 0x1e2420d41138226) (w 0xaee3be82ba8737 0x17f21cfc6c3123d 0x173411143ad871e 0x4563ba81148447))) (q (q (w 0x124a045c77b0115 0x440fa43e78712 0x15042d482408023 0x10ac01887610d8a) (w 0x906189813e83eb 0x4fa189c317027d 0xc7c09f426784ce 0xc7e190813e862f)) (q (w 0x4fa190c323027d 0x21c09f430d861a 0x226044813e810f 0x4fa03fc07f027d) (w 0x1c409f407b80f6 0x1e603c813e80e3 0x4fa143c287027d 0x9bc09f42898512)))))) (q (q (q (q (q (w 0x20e041813e84df 0x4fa152c2a5027d 0x1d94153413f8556 0x3463b480d0854f) (w 0x2322155c18313d1 0x16d471682ff0ffe 0xaac474878b0f62 0x21f421080770846)) (q (w 0x132410e84cf09a6 0x1de0c18a77119e 0xa3c35e41838ff2 0xaae04484ba843b) (w 0x12da191c0871bad 0x1e2473c41a7834e 0xaae2ee82aa87e7 0x8721fac3e31215))) (q (q (w 0x107c35b421d8f22 0xff647484230dfa 0x1da1cfc463073d 0x2f6447440778fde) (w 0x60c03bca7700ee 0xff63c483fc8307 0x1c6c63182d30549 0x275a203c6f304fa)) (q (w 0x23a2204c3e91b9e 0x1d6c4e443fd87fa 0x1e6c49889e2882f 0x106e3b78757156a) (w 0xd4220ec31f096d 0x107e08381990032 0x1086189826904d9 0x9c211c6ab0305)))) (q (q (q (w 0x108e03f8422804f 0x40e2213c2d314c5 0x115c10944298f26 0x6840ed84168427) (w 0x119c1d48803032e 0x6a40c141db8b8a 0x2fe19080be885f 0x3e607c89c9101d)) (q (w 0x2dfc5a984970829 0xc42381c30986 0x3fa20ac0dd0072 0x27442ac88990fd2) (w 0x19fc29380948867 0x106420a8649055e 0x236477a8c3309c2 0x20245768825110a))) (q (q (w 0x67401c815f1006 0x42c18882f1107a 0x2ce457642af81ba 0xe4157815f03c6) (w 0x42c178883d033a 0x1cf45b840dd81ba 0x6400d801516ce 0x220c36640198ed2)) (q (w 0x3740f0884f11aa 0xbc441e819d0032 0x1f6a00dc10b0ed2 0x2d1417389590ca2) (w 0x252c46a8883184e 0x42c425884f15ea 0x9f413640dd87a6 0x22340afcc27063e))))) (q (q (q (q (w 0x295c4078b4707a6 0x1f6a157c25d076e 0x138406886490df2 0x224c0af44159dea) (w 0xabc4a8841511b6 0x42c0ce805f04ba 0x203c5a383d31012 0x10520afc3b714ae)) (q (w 0x21fc442894b11b2 0xabc0af8350855f 0x20244078b4707a6 0x10520afc7690216) (w 0x222c4498b5b12aa 0x25b40358a86855f 0x273c5518ce91d92 0x9fc0af8c1d14a2))) (q (q (w 0xc41db82af184e 0x1fcc1948779077e 0xec41dd886b07a6 0x1f6a0afc10b033a) (w 0x224c4a58c2705ce 0x17dc06888db11a2 0x77c0e184c30982 0x1de408580dd02be)) (q (w 0xeec43583d3108a 0x30c33f40d18762 0x2564138649012a 0x25426d87d30cfd) (w 0x2d6c42988ef03be 0x1cd42fd855f11b6 0x42c3b4819d01a2 0x1f6a04ac8450776)))) (q (q (q (w 0x10c439a82e70c92 0x3bd46198c2715f6 0x2d6c57a894b06a2 0x25441e883b1782) (w 0xea4435885b07a6 0x52c3bc83290632 0xec408587690282 0x17e40e140958776)) (q (w 0x19cc5e38e7a81a3 0x6a06ec3290712 0x51c1c48231012a 0x263c03a8a508037) (w 0xc4c25b4095983a 0xc4c18682bc8297 0x2a2c5e6856682bf 0x70e26884c70af2))) (q (q (w 0x77e00285dd0bc1 0x2a9c0a9845908c1 0x4c42ba41539516 0x345a157c54d0892) (w 0x1cbc1b842e7851e 0x1de41b8430d8e4a 0xb2c15943a98796 0x151406887c1108e)) (q (w 0x33540f081e30e6a 0x1fa456683b90ec2 0xf1c1e483c513a2 0x10e41d48acf061a) (w 0x2bd44a2884d1582 0x2d6c1418aa71076 0x6d41c68197107a 0x3464da818b196e)))))))) (q (q (q (q (q (q (w 0x6d637284470d45 0x265a141c13306c1 0x99c13642b38002 0xc36276805c8597) (w 0x5fe0d4817f06f9 0x3bea1d4c11b0305 0x18c40bc40c5818a 0x3163af80c51cee)) (q (w 0x19b20bcc089096d 0x419a1dcc4730a2e 0x14e406743cb80fe 0x1066678829a882b) (w 0x39ba21aceaf19a5 0x2f9402e44378a8a 0xc3202ec54d000a 0x57a186c0050a9a))) (q (q (w 0x10a6214813f0676 0x9b221cc5151a19 0x153421a444784ba 0x11260278cd2886b) (w 0x1122012c0290049 0xa3c21140298096 0x12dc5a080c88893 0xe0c44f813e8193)) (q (w 0xa1c15e445b86fa 0x28c45ea833b06fa 0x1186147813e8677 0xfd219ec33d1601) (w 0x58c19e43f58f1a 0x3d61b480f482c7 0x1d8c36f825f0d25 0x1a4c1a487c0867b)))) (q (q (q (w 0x1cd43948ae3128a 0x12bc2cc43498e72 0x163425c4369894a 0xda43914463897e) (w 0x164c13486e70d46 0xeb21b4c5530cb2 0xf5c1ad821901e6 0x24d44498371064e)) (q (w 0x51c1c787730f36 0x119e287885c88cb 0x168a092c4eb0249 0xae23385350056) (w 0x6a414789af2035 0x5b45ca84f90706 0x102c3fa825b0dd6 0x11a60b88793063e))) (q (q (w 0xa92239c31f1805 0x137c136447b84ba 0xd2e3c5834a890f 0x2cd2245c3e30a9d) (w 0x594226448d8c66 0x1246154847d0bd6 0x4f40bb882d114d 0x3e9c41b882c82ef)) (q (w 0x1abc483892b0f36 0x4140bb844d08a6 0x1dbc2aa87b11912 0x59458a41778b7a) (w 0x12440bb89810bae 0x226c31786f31496 0x26942aa87970cb2 0x363a0bbc6a50cce))))) (q (q (q (q (w 0x1a0c344817718da 0x293c3ac86a50d86 0x47a0bbc6811e0e 0x1bf444d8d8f0dd2) (w 0x60c340817714a2 0x140c365411f966a 0x241c45d8d7104be 0x24cc5ad897d102e)) (q (w 0x10ac341892d1256 0x72c254844c82ef 0x5941278a208927 0x14ec050816d0926) (w 0x18cc31784910e46 0xf7412d831b0dd6 0x19646b98f030b26 0x47c6c28c6d001e))) (q (q (w 0x1a043d887970306 0xc7c13384b68143 0x20c201811f8b26 0xa5c57a892b0d4e) (w 0x59609e8d730786 0x20621f80810955 0x165c2c780090302 0x1a040b286590cc6)) (q (w 0x11ac3d74165800e 0x35cc3d88bc3172a 0x954109416d8dd2 0x2cac14081770a06) (w 0x292c5248c390d06 0x5b45298a4f14a2 0x1bcc00484d71cae 0xf0c6b98c9f0cb2)))) (q (q (q (w 0x241c45d837105be 0x24cc4498b5b15c6 0x1e6c49a892d1256 0x1a043c581650a0e) (w 0x25a43ae8013000e 0x4f41c583290ee6 0x395c0408ad282cb 0x1a0432c85970012)) (q (w 0xc6c39140818b4a 0x2b4c52586570b26 0x1a040048e570dd2 0x2cac549416d8b7a) (w 0x39dc22980e7152a 0x223c486816d0552 0x304c1e186f3052e 0x16943b9878b1ae6))) (q (q (w 0x2040c0416d8b7a 0x5943cc816d0cc6 0x14643fc87ff027a 0x118a040c0070002) (w 0x31b400441658106 0x1a040bbc65902db 0x20c16585928303 0x141c2018213863e)) (q (w 0xe1412e80c884ab 0x84c5278a511302 0x224c40d8ae30086 0xc743cd8935125a) (w 0x1e2c24180831156 0x9541c587730eba 0x1eac2f5859a8087 0xf0c253804308fa)))))) (q (q (q (q (q (w 0x1a043cb81811ae6 0x11340b640439e0e 0x392a064c68108fa 0x175c64980090cae) (w 0x1a043c5807f0192 0x42c428182c68193 0x3220c0c6830702 0x1a04040804302ee)) (q (w 0x428c80a11e0e 0x196434a40438ffe 0x28b463680090103 0x146405086810086) (w 0x2caa021c7ff0002 0x3edc483813d07da 0x2f3c113810b1256 0x1dbc3ae87971f4e))) (q (q (w 0x11f422640c98b7a 0x19642a9820b02e2 0x3241f58a4a82ef 0x100c4e181771302) (w 0x413c69286f314a2 0x1ec432c889b0522 0x10c0b683630d02 0x14640508f070d02)) (q (w 0x1852021c7ff0002 0x2432c87bb0b26 0x10c3f48da118da 0x3c1c340878b0d12) (w 0x1ffc00085190142 0x1bf444d816c8087 0x146434080a10086 0x32021c7ff0002)))) (q (q (q (w 0x1a0437e889b18da 0x31b4040800c8143 0x428c80430d02 0x42a41d383f88103) (w 0x3441a87bb1ae6 0x1e2c37586e902d2 0x419417640c98d02 0xb9417582db04fe)) (q (w 0x105c1d8880910d6 0x224c5ad82f1120e 0x24d4496892b04be 0xe2c35381c90226) (w 0x444341876f0652 0x1a040378b348227 0x2ddc33380c880df 0x1a24040806f166a))) (q (q (w 0x1a0478380430142 0x10e3ff80010a32 0xc7c20582e30e75 0x20f45e08b6480df) (w 0x1e541e683d1058a 0x89c0a38d7f04e6 0xca4601899710c6 0x2b14245831f1482)) (q (w 0x274c0ea875b0b7a 0x2062ac836d0696 0xe2c050c48b1481 0x18fc03780818102) (w 0x282037c5590c1a 0x16f44cb8863075a 0xdb41a589d30eb6 0x20433d8c030ab2))))) (q (q (w 0x2063fc8ded0ffe 0x2184520838f0445 0x1d6c1d0808103e6 0x15641b6834b13a6) (w 0x2863fc8a8d1bda 0x14dc29c897114c6 0x17aa064c7f90e46 0x14cc58185a302de)) (q (w 0x34287865f0a1a 0x5b63c5889b0e3e 0xe842f58081003d 0x19647b886fd1bda) (w 0x5b4381800d0f16 0x15641b680c90f2e 0x40c7f90086 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,41709335863394957651673433412612554892),(11,84628054252200188107210757),(12,1866192151478474986872263139205125),(13,11601851311048098315624934051905319546643309322244),(15,12953264180),(17,232759326963731770060076130335),(18,972895731307323525),(19,7932924201697455186054),(20,9076770979996406718599),(21,609137833884810179799797645457),(24,8322211925),(29,139649050722388),(30,968374535534575763),(31,9298122889581065871412),(32,127008962355252),(33,17114833017),(34,130870610820823696716103700),(35,1031443625974988852),(36,130868802688602808906743815),(40,113262516691087),(46,65289927318514506325500039),(50,16711688264),(51,9150485859658302169097),(54,720662262176702604),(55,631425590516509805322105954368),(56,9731907719),(57,15369674953),(58,16711688345),(59,80273342496888),(60,13490004103),(61,9731907717),(62,614083549412826601206813065336),(63,10268778629),(64,631420754038391552658822340693),(65,13490004101),(66,10268844169),(67,13490069641),(68,13490135177),(69,6937277362911205738865713528168473),(72,532378599941145837806430519428),(73,138552693456989),(74,136896043286552),(80,42374254102377184525972395978507591697),(81,52291945368091361583186060),(82,130302598029444),(85,1121515618522071112),(86,1134990678645768225),(87,139101174226996),(88,9408956492909435781240),(89,4422080338314117699579800034803847),(92,16711753921),(93,9076667379610174193814),(94,51177732271744540592822693277680771078),(95,923325894273106056),(96,16980582614),(98,77077101647232625978974365),(100,5172638442045163104818295601045589),(101,1139527816666407069),(102,569512871704852527901645709457),(104,41209232222363979689956355765726027798),(106,1040457421494190213),(107,3456787027693437771643881289019594200097996822),(108,139653413183653),(109,117658012811350),(110,2048751177535551448530744795930629),(111,9408879935014238224577),(113,140203236450511),(114,96767492497433),(115,76472749417889753648931015),(117,74357276821028091041325203),(118,5132058767860210279292097088864412),(119,17046683737),(120,959382182840967301),(122,255943100479493417313745382518411280690967333384282116),(124,67299063593106505288768533966513815556),(125,9371950412572308520990),(126,1144019320927789214),(127,17047683264),(128,7859236301295347466385),(132,93696104730988573517619222),(134,1022566885453503851782761398303),(135,314463369556566863255616004127),(137,11053788213385055940249177068664311978266311499782),(138,70622499146272974635121726990330511407),(139,140201625657503),(140,12953313433),(142,86321663205428),(143,9408839394919600685189),(144,117107988783156),(145,126035128804232467466305562),(146,1139540462929551553),(147,117112150016204),(148,215420307252143257958836592654),(149,959380530352267398),(150,12953370760),(151,86321663090740),(153,117108525670452),(154,117107988668468),(155,5756068780064155664437),(157,7822104116319625445429),(159,11812520072),(161,2393557092557860778727296989298707),(162,4259615216634865371870020713575019373090258988),(165,11611177096),(166,103366958029716727928135687),(169,6937198167393267421107041014636569),(170,14647106643980540108804),(172,1148553159608090783),(174,62645041573335752944782996772183531545),(175,1523889),(176,16845537332),(177,1148524020133732499),(178,8228216245157044453509),(179,9335183031810787975294),(180,140202162356383),(182,5172628539130455605386607655780487),(185,1148524019664126112),(186,9076798002144061153427),(187,631418941350814072842747060358),(188,110512731095193),(189,9371914350785645805694),(190,968380035039117471),(191,118210252169351),(192,17979801889247713653753705176914877562318742765005438741676098),(193,9798992004),(194,127007486189744),(195,954848893111279751),(196,31060032055518113687527301553631274824088250687508),(198,5756068781163868618805),(199,886427938764737633428167237670),(200,17046364225),(207,76473634956183631318933682),(208,3456784305434502404136173582022734745482526742),(209,118209782014004),(210,1076487319165960318),(211,792723705176465557),(212,12282290311),(214,9298127371192272715900),(215,112713432170669),(216,963870386418819095),(218,125908377247908),(224,140204712665264),(225,614085362801569509209841533000),(227,1035927981531652233),(228,36573843362456871457030164),(229,1148538315999994006),(232,5030515472806618623608389731000351),(233,981902929958609095),(235,12953460911),(237,87984236469290072604088974544394503104227956771877240995429926935495878803460),(238,299612924825390811113144623135),(239,69521130793681957050974341),(242,75564874330933330707718293),(246,1135037963283333285),(248,544759510864017286549810069644),(249,138546787024920),(250,3800484190580992712726),(252,693275137234939515924220420116),(253,767558489734897465372694536219),(255,69823399128566814393819289),(258,1107986125593690247),(260,12282339380),(262,9408843892471847182400),(263,693273021061321341265084882961),(264,6937198167393267421107041015103510),(267,1139527816867717268),(269,139104932773974),(270,127008761233591),(271,287228687880564202319191941142),(273,2454458795565731116368331922415633),(274,9371765728147973546037),(276,1906764406486374106452736260382740),(277,131402243891334),(278,8523538517),(279,869264005636980760),(281,138548733771828),(285,16644038743),(288,12953460909),(291,1108012517094449353),(292,1139547609486663704),(299,252565763055637102942576877574),(300,9335092958719869878472),(301,16980345005),(305,17281748995341499459411999600389832712),(306,11611185204),(307,11611185285),(308,15369347237),(309,9150553418602596302968),(310,96768164659336),(311,15369281669),(312,9408965512751597699244),(313,19275590939496133135402816916963901460),(314,125908376657972),(315,126034907542391571719430212),(316,968387732828315801),(317,1026915284114505781),(321,117108995498036),(322,139101979672721),(323,12282355879),(324,11745419399),(325,15503581351),(326,1117015317967151224),(327,15503646887),(329,140203236270263),(332,139102583791737),(334,9150454352056587059254),(335,1121522215525351476),(336,12953297041),(337,1531271707766464537),(338,11812520100),(339,1032518461159475453839337398324),(340,9408875425917187055816),(341,959377234837667993),(342,923344037020311688),(343,8117535783463834329221),(344,6288274921542192701679705044205574),(345,83571205922840),(348,1071976571437711533),(349,2089306088687998771623656480251911),(350,12483674284),(356,11363577191111229612061),(357,792728653314195589),(358,37782178881757542298656793),(360,36574359943347428240072726),(366,1004417629560570000),(367,11437526291494960676886),(368,136354877857879),(369,1148524020670701620),(371,1148544911525994674),(372,37782141979262745515040793),(373,36574101688949639504896047),(375,15839125671),(376,1032469801304868081667202785300),(377,17114341551),(378,28412966823206172338888711),(379,113260906135695),(380,9372085506265330950216),(382,106115154288785),(383,1148555360443310255),(385,1906764406486890619799745604034580),(389,4685855830930679390233),(390,7969961830873352577159),(391,5030515478852723785504544193970192),(392,106690950590786954982760477),(393,1450157),(394,586846449257846766231025156228),(395,12953460881),(396,14647012062339038109700),(399,1581233),(400,1450129),(401,110514207752337),(402,93694961019345754533568543),(405,3434472669205577010997255577311419462680887300),(406,9371981942711529709673),(407,15385039471619370197012),(408,139104865665144),(409,11363739317949035880468),(410,12282388532),(411,12550823988),(412,12013690932),(413,140200014872726),(414,107599010100150317097590829),(415,9076816011044274528403),(416,31133566511757490439618580),(417,299612924825278217823925477414),(419,67132261056530304010834898273878384660),(420,8458074322377402419131193340895253),(421,1148536115432775837),(422,59485508650031222213458178638443257922),(426,14362550358),(427,933437318650973686755303530521),(428,11946721332),(429,11946590260),(430,97867541938228),(431,117108995416116),(432,11007066164),(434,9371914363979785339006),(435,104465886683271),(436,631423777423045432181157011632),(437,38386641647448567822098452),(438,138552828133500),(442,15369429044),(446,104465886920854),(448,13134568225872584286281),(457,1139531664957300788),(459,138551351042172),(460,1139547060535541880),(461,77077544414125840653402246),(462,1022565072027804383796517068822),(463,498232874737442813749843872214698007527430),(464,9298194951023394496617),(465,12953313437),(466,9372008965413839175854),(468,959350843269759108),(469,74357719596930154506879142),(470,2454458795566284514174299197874196),(471,15089733919008555704326),(474,1144030861973946433),(476,130857387499655),(480,2068969206700267029874852973559812),(485,972894627769270405),(491,139101174235188),(492,344383037336676202039198468183855158427656),(493,106388940528352774167199761),(499,582584350045143931915580874082809567977492),(503,1144053407936053374),(504,125907840344240),(505,140203236540614),(506,140203169161399),(507,125909249695949),(509,136353669652505),(510,1040411787265081470),(512,8376895164849698054275101964558358),(515,1135032462235000871),(516,631416523351533329851874459782),(518,75567051073757820792528950),(520,9298118361792853803060),(522,7563957783479456989320),(523,102763159193688867495641107),(524,609136020532996765651261833383),(525,41875306563660186384896360287744491558),(526,12953354376),(527,51180957199636971123029077194782720005),(528,125905692573832),(529,7932924201696649879686),(531,1148544910385062053),(532,968374536339923080),(535,100616522317956),(537,9335169499565791027230),(538,609136020532996767301737037958),(539,231979223474112315930281405847726964233461099401519108),(540,1035950523265114279),(542,121510263644316),(544,1785062513063979080228054243680278),(546,125907840139428),(547,96768164429861),(548,8523364136589280223366),(549,1031444175731146949),(550,1148538315932745878),(551,1026932878649892996),(552,628943061604271189872566714500),(557,9076622334267447492744),(560,127005875372168),(562,344397825403846831686653452778421075828761),(563,129756265242800),(564,626462647020773630245321539737),(566,127008023109798),(569,12953297049),(573,11812519973),(574,1035941177416278150),(575,1035945575462789254),(576,11074052148),(578,127008962617545),(579,6247417962993982495278223518523445),(580,126457260597391),(581,17114341559),(582,140204712878237),(583,693273021061321341264816422917),(585,9408825884121792848022),(586,69823509836049005923197063),(588,999917329071923353),(591,14647043593583743614985),(595,1035932929870848134),(603,11812503688),(610,15053020595190753755202),(614,140203236368577),(622,9371981927318366920809),(627,126035128835749417312296977),(628,19607897928538539447156311339269521416),(630,10268778631),(632,9335083942172886859828),(634,8523395679382884892825),(637,1842008532686258180),(640,1405117105806748911672874787916468950015328264),(641,59489605733910268203474826212166672452),(645,11946467380),(646,1148536666665394383),(651,15503515783),(652,14362288214),(653,10330505474838150430737),(655,1139527267648905372),(664,1148538315798208669),(677,14757800630218742456338),(679,1581246),(686,12544200349672429617172),(688,15369281588),(689,20771378191899166632398626289141383188),(690,129756131041456),(693,69823399088010775026008198),(701,140200685838489),(702,139104127238318),(703,90169886793780),(706,2048741269480695421768562722938885),(707,1906764406486890619787100750528532),(713,1148539965200146604),(720,9408812373322373521543),(730,9408947487359112798260),(737,1117009261793714201),(744,2393542229418190921537392270819348),(746,2535519096039289704697708442468372),(753,2454463747326441646688199405412374),(755,16980402396),(758,255041944922882352690147565590),(759,1148524020335108253),(760,1143995677668720692),(772,12282265652),(778,77078356052838589326934068),(779,864791187838902297),(797,106115624050833),(814,100615851122740),(818,9371815289187438936094),(820,103367511432038939214684179),(825,93091014604860055328366597),(826,1126006022265561242),(827,9195003956),(830,136352864346199),(832,140204712845519),(834,1040437629076996246),(836,15436906723),(846,15235055668),(851,13872496536165005320245),(852,1032473428561973812063675908148),(853,118209782268051),(854,12282134580),(858,7969952822022145908869),(863,16980345006),(869,37480722203628425615786028),(871,1116978477548675157),(872,968391028141875336),(875,972891882211819653),(876,140204578291884),(880,1639378441399271468),(890,117109935022132),(893,1648386740299874350),(902,66498779337617298539855896),(903,1144045712428351662),(905,20106967047813607907177487843408904200),(910,968391031362986036),(920,14499438108649850052614),(939,138553766912117),(943,1148536116775346377),(955,139102516387892),(959,16577232948),(970,84627943571747291191779350),(981,9408839394920943370390),(989,9335160511064878801074),(997,1207024624592855044),(1002,1112493574115811485),(1004,9113723013288842002484),(1011,140203706269886),(1012,140204712845471),(1013,10537295924),(1018,106115691372716),(1024,11437553313092724842521),(1026,14647012049144898576388),(1027,1769950938648330244),(1028,1787965337157812228),(1031,1823994134176776196),(1032,940906367436973010336407584828),(1033,9924825742699498405954),(1034,1751958533056086060),(1036,3514653),(1037,3547445),(1039,1769972931565568044),(1040,21763099804354644795244548),(1044,767558489734897463723427094553),(1047,3481873),(1052,14295392308),(1056,3514649),(1057,3547417),(1064,9408970008105223291046),(1065,3547421),(1067,3514655),(1068,3547423),(1072,1148524020133584948),(1074,8707894651365021622478),(1075,8586170162345757587290934997040929698362516874485001413097938269778395156),(1077,1783483730447679532),(1078,14942340130748496445506),(1079,1819512527466643500),(1080,5030582340612753309935096401281144),(1081,126035018231867610875183154),(1082,544758907139062834766384636038),(1088,564565947841447420655591022724),(1089,3449141),(1097,3547447),(1098,140200685805713),(1099,9076667379610442629270),(1100,1139547059529613432),(1101,140203706245335),(1102,311992928795602618697247981598),(1104,972894631259349128),(1107,2454463747326330979734555761754132),(1108,135800693096500),(1109,9076798001594171465878),(1112,76473265944738765915865238),(1115,3449161),(1116,3481929),(1117,3514697),(1125,1040453574143418569),(1126,623987674226953477861527462021),(1129,693273020434118518765669982216),(1132,3514709),(1134,139654620708951),(1138,129757204816048),(1145,3514721),(1150,3514711),(1152,3481957),(1155,3383655),(1156,564564738657337360201624387716),(1158,3481959),(1159,138555109138552),(1163,17114513494),(1172,103367511418528140332621849),(1181,1117012568181407864),(1184,874013476276339404279480786949),(1186,3416445),(1188,125908041703600),(1189,3383679),(1199,140203236565127),(1204,1491011),(1215,9298194966416557285481),(1230,139103724937380),(1235,139104060350621),(1239,69521167687169556727668870),(1241,812120101642945080629511397444),(1247,93091900048575593386844185),(1260,139103657705574),(1262,13208413748962578186278),(1264,299617156656046268773577433113),(1272,3136252768093556908040),(1278,2454463747326441678224943078383636),(1284,40878264097695866566599864824485789830),(1285,1032474637598514405937420337157),(1289,881489776809394436017253752900),(1298,139103590490305),(1303,7563957791726800871560),(1308,84627943571747291124670486),(1322,886468435123296014099766763527),(1328,136347764326487),(1330,140201625723056),(1334,15839387824),(1335,9371972920119112179817),(1336,12101532526851450413073),(1339,1116972980930379896),(1377,968378385771577497),(1390,9335169515514951745656),(1391,2231322579063310946033274303594518),(1392,140200686117036),(1393,3416421),(1394,1906764406486890619787100750528520),(1395,3210048751587784073224),(1396,108313439240333),(1397,1540278906014392345),(1400,3383639),(1402,3383607),(1404,2393542236369772647757286555721750),(1405,30225580658762184805892100),(1407,76473708648580486564225144),(1409,140203706269907),(1415,93694961032856553415680031),(1418,9408839395470833500310),(1419,1148536116774953113),(1420,136902083592256),(1427,106115691282591),(1434,17114833116),(1437,140204712960220),(1438,15089819494548301324294),(1447,36572293687334791633207316),(1448,139104999874717),(1453,3416405),(1458,11363739315200122454036),(1463,2793757),(1469,106114684649631),(1476,7969952819276588228756),(1478,102762421323925919114084425),(1479,102762421305909871135760404),(1481,16980418780),(1482,16980476083),(1483,262470492037476332793191841836),(1490,968384434159108228),(1491,1139547610292060360),(1492,1148524019664019609),(1498,507587455961990950708201242668),(1500,139104999547045),(1504,3416373),(1505,16980222109),(1511,1116998264529788953),(1514,140200551833772),(1515,17114800344),(1516,2089209),(1519,113812943798447),(1535,12618117933655130685462),(1537,106114684526745),(1539,9408974511706863960236),(1544,136905708183753),(1548,93091568025198314727579684),(1550,2040039),(1551,12953444519),(1552,75566055071188231870718099),(1553,140200685994143),(1554,1139531116677685405),(1558,9371648620261259255829),(1561,12544182333624451244061),(1565,105565331103798),(1569,16711868629),(1572,19275672138467955724196192034754838548),(1574,232759326963731764562383650841),(1576,990878240020201493),(1590,17114833101),(1592,11363577185613537116185),(1605,3136252768093556908054),(1613,9150490364358582894712),(1622,9224480046622218576019),(1623,9297978755151536250903),(1626,16711868569),(1627,9150287705672744869909),(1631,136902083584064),(1633,972895731307806868),(1636,77078171553884201188122744),(1637,15973589168),(1640,7822122132367738052740),(1641,9076770979996407218326),(1643,2150128559605231334346751075393563),(1644,1866199586675050474065357273464840),(1646,972895730301067411),(1647,9150553435095270719608),(1648,2393611563733162676467502080507924),(1652,12953313425),(1660,12953510048),(1662,389300641935207681905832873525591345864708),(1663,972894623742074901),(1677,16980590821),(1678,86871888756769),(1686,99139185693987379016704008),(1693,71939277558301698171330705),(1700,1148553159809417388),(1702,9408947485157673500831),(1703,16913473601),(1704,2039991),(1712,102762421323924269040902169),(1713,1866199586675050582155596822380552),(1721,1148557008100319422),(1724,693273021504043187489376247827),(1726,77078356169944825700270200),(1727,157906306158329487247986210662206088093716),(1730,1148557007630377119),(1732,9408812373322977894601),(1733,9408979024651333779576),(1734,9150589481488032718968),(1736,1144034165945630846),(1737,869295345208918175),(1742,990910129817329812),(1743,9371648634557662142485),(1746,1148524019664019613),(1747,76773910781469505353924624),(1751,9298127387684947132540),(1752,140202632143007),(1753,8376892688969619483514553105850423),(1760,1148557007630295199),(1761,9298163434072474353694),(1762,140203236393136),(1763,107598678076773038438522948),(1764,1139521219596640401),(1765,16980345011),(1770,990910129817288852),(1777,1040449725718405270),(1778,15053020596840490975298),(1782,16913006713),(1783,623997346740324037168890609694),(1787,9408947485158948462749),(1789,126456051982423),(1790,106115154444463),(1791,106115154444447),(1796,140204511649982),(1804,106115624067217),(1807,1139545961158901958),(1808,12987449131896866013216),(1809,1117012568382709880),(1810,68916741670855888258367620),(1814,139104999653550),(1816,1148553160413659334),(1820,8449626715836416032917),(1821,106114684526737),(1823,15348114458274760884256),(1829,7969930301278451204229),(1835,140204712829133),(1841,107599010100150317097787465),(1842,136352864346137),(1844,1067478469435760772),(1845,93695551342177711003418671),(1847,28317776302989068642133190450579977017154502541316),(1850,1148547662855405744),(1851,1148538315999994054),(1854,16980582620),(1858,139105000005852),(1869,1148557009710751927),(1871,1107986124788383891),(1873,17114341536),(1880,12953452607),(1885,140204712829085),(1892,16711868617),(1893,12953264273),(1896,1148557009912316094),(1897,2040023),(1898,16980336797),(1902,12544240884268099248148),(1903,2353014557480190524965911041089556),(1904,139653278539876),(1907,990910679573217413),(1914,1531270607113789465),(1916,140202632265903),(1919,1148544913740783817),(1921,140204511650014),(1923,17114833125),(1931,140201625632927),(1933,1121513969188143256),(1934,1135026966690889852),(1935,1108012517094187174),(1936,9076770979996205965462),(1940,93696104730988573517668377),(1948,19608019637851744244579809760379093014),(1950,139103590695076),(1958,1139528917520589001),(1976,9076798003793396162695),(1987,9408960991561059467416),(1993,1040435979809603750),(1996,140203236311206),(1997,2576128490155799620174094440783916),(2003,113643491687322916674248729),(2006,693273020434118519865450110998),(2009,139650191532151),(2011,20106967047813607907177487843408920596),(2012,255046176938117856474140295190),(2019,139654620749944),(2024,140204444393673),(2028,17047715961),(2030,136353804632183),(2033,103367511432038389324652566),(2037,977398225181523992),(2050,136905774579814),(2053,262470492037476332790507159556),(2059,999917878961954963),(2061,1139540462325563548),(2064,139653412757623),(2069,14610298740171107565634),(2074,11437373172956055117849),(2083,1148555359906750654),(2087,1148555358832697527),(2091,7969961814378463568008),(2098,108203214755541699262930991),(2118,9150337241971252297848),(2122,140200685994156),(2132,140202632208556),(2134,139103590187077),(2136,107598678058758090038738980),(2145,12483657775),(2158,136899399237656),(2165,1121513969187749961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721343 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c2598057027d 0x3432c8f710102 0x3240b687030e46 0x15641b6878b0f2e) (w 0x2422040c7f90086 0x11342c9804b0dce 0x145d2800d0cb2 0x12e2064c7110016)) (q (w 0x1c4406484f300f2 0x15641b68005174a 0x332c00640c98016 0xdb4064816d9136) (w 0x1fe46f680c98ab2 0x133444d800c83ab 0xa844b8420b8dfa 0x2863fc8ded0142))) (q (q (w 0x1bb457086d9208d 0x28437e889b001a 0x15641b68ded03aa 0x4ec1ac42138ff2) (w 0xb4c16a81f102de 0x164c3a687b90b46 0x197c23b87e11606 0x1400584d10e06)) (q (w 0x11e4428413b8f16 0x28415a82ff052a 0x20409d81d50426 0x1bc2ac836d0f16) (w 0x1ffc3fc80431bda 0x1be0218ded063e 0x37ba040c3e302fd 0x4140c38161075a)))) (q (q (q (w 0x16f40f9823301ca 0x26dc2ac836d0eb6 0x3962168afa8143 0xbc42ae84170776) (w 0xe2c0e4892d16b6 0x28408881130d4e 0x2b1453c8abd0742 0x24c3c585bd006a)) (q (w 0x290418f8a8d136e 0x2862ac836d0102 0x145c44d846d0755 0x1e2c18f80a10dfa) (w 0x106a050c55906da 0x158413e86f312fe 0x32425b813f0e36 0x1e42de81f3071e))) (q (q (w 0x82c55e80811482 0x15641b6831f14ca 0x3402b844c8193 0x2ad412e83f104da) (w 0x2b1453c81130392 0xdb40028ba5006a 0x299403c800b0ab2 0x15c21041058222)) (q (w 0x3432c844d0b26 0x324082897f07e2 0x2994520820b157a 0x2e9418f80790102) (w 0x1bc04989b70142 0x1fcc2ac85bd06da 0x2c0218ded0ff2 0x55448c406f800a))))) (q (q (q (q (w 0x14240b686fb122e 0xb7c4ee86f305d6 0x19cc09f827d0836 0x24ac449881b120e) (w 0xca41c586a7126a 0xc7c532807914f2 0x4b2049cab50d86 0x1462050c0790352)) (q (w 0x172c2d88997061a 0x3266f687f90b4a 0x4fc4e9827d1051 0x300c44989971b4a) (w 0x24c35389b7126a 0x2ad403c831f0d86 0x29041c583290ee6 0x1bf41dc40938142))) (q (q (w 0x173c02b8cd28143 0xfc09f878b174a 0x1e40508abd0126 0xc7c002800b00e6) (w 0xaf413284b68127 0x370a082c289009a 0x12c0cd87ab028e 0x41409f805f009e)) (q (w 0x1e6c2da89351086 0x15343c587570d12 0xa92089c1f3071e 0x44c2b084b7009a) (w 0xfc5208ea30432 0xfe18f8a9d10c2 0x174c6e18147132d 0x16c20c82df0f56)))) (q (q (q (w 0x1e2c13e80570512 0x370a089ca410a9a 0x265c4b887ab0446 0x13b402780710096) (w 0x24d44498113027e 0x204520838b0d4e 0x12e3ae86c70d4a 0x274c13e864f0219)) (q (w 0xacc2768ba9027e 0xe2c353892b02ba 0x6a41b3813e8103 0x11640408a4107c6) (w 0x1b1c54e804b122e 0x1dbc352831f007e 0x3240498a8d0d8e 0x1fe43f98ded153a))) (q (q (w 0xb4c027826c807f 0x145c603871b1f32 0xfc55e86fd12be 0x1bc6f687f9063e) (w 0x226c78e403f8086 0x1022025c6fd099a 0x1432027c9d31b86 0x332c78e8a650bd6)) (q (w 0xc7c37e8dc51136 0x1434390406f86da 0x1bb484a40818e06 0x9941524093863e) (w 0x122c205829b15c2 0xe5438940c9863e 0x2b403580c90216 0x24c391853912e2)))))) (q (q (q (q (q (w 0x20478e8ccb0e0a 0x2a341d085eb0552 0xdb43ad85cb063e 0x15640378abd0ede) (w 0x2ea040c7970316 0xeb40b28a411b5e 0x1c8c4e984f3044e 0x14dc4bf81690b26)) (q (w 0x172c18f83f1035e 0x51c57c40938f16 0x37bc52083c3044e 0x19643db904f0fca) (w 0x2b62ac836d0f16 0x3c7466587050125 0x1d6c2e5810b015a 0x2af43b7855906da))) (q (q (w 0x3c72049c31f14ca 0x324382889b1996 0xc7c0408a650126 0x62c2ac806f06da) (w 0x1cc1d0406f8f2e 0x22ac027408192fe 0x51c28c878b1b86 0x1fe43f9813d029e)) (q (w 0x109c253404f9bda 0x66c02f813f096e 0x274c44882271082 0xf0c57083e90212) (w 0xe542e5831f0816 0x13c2458a410ee6 0x1bc54e848b1482 0x10c3f98ded007e)))) (q (q (q (w 0xb8c1b0404f8ff2 0x2a7402784110816 0xfc3fc87f300de 0x13e0218ded063e) (w 0xc7c20587df0e35 0x174c0d68b1480df 0x29c5e080bc8127 0x2c3c094888b0152)) (q (w 0x15440378093122e 0x97416982670306 0x274c1108ac514f2 0xf0c60189b71752) (w 0x104c126897115c2 0x102c1f18a410716 0x114c5ff406f863e 0x20447e87891c62))) (q (q (w 0x193c58781dd1122 0xe2c4e985b1195e 0x1fc08f40819482 0x20428c854d0126) (w 0xf0c3fc831f1752 0x1c7a040cded07c6 0x24e37682d709de 0x12dc390808905b9)) (q (w 0x1bc04087df0126 0x104c205824d15c2 0x265c3f9822f007e 0x1fe46f6831f009e) (w 0xc7c84a406f8086 0x3c740bb829a8103 0x299402581af027e 0x722025c31f0112))))) (q (q (q (q (w 0x129c520826d04ba 0x4442de840b07c6 0xbcc02583a1136e 0x722049c31f1806) (w 0x58c520829b08f6 0xe84049807f0306 0x12c4db81110b7a 0x12e18f8c0305e6)) (q (w 0xae478e865f1c61 0x12c37e8ccb1136 0x2a741b6878b0102 0x13c117899700de) (w 0x10c6f6803f063e 0x3f201fc7f90fe6 0x10e209840b0486 0x2d3c537825d02f1))) (q (q (w 0x9ea025c38b0686 0x9f409f82a500fe 0x289412c404b8096 0x3ac4025404f9726) (w 0x3bc2ac8c2d009e 0x10c00f8a4308e6 0x69c712404b863e 0x174c044807f0826)) (q (w 0x2a7c4ce84b70a9a 0x1122037c31f0076 0x1bc025846109da 0x10e480b404b863e) (w 0x6ac211818319ba 0x11a2037c4ed00fe 0x11cc14380bb01b2 0x1fd2040c79302e2)))) (q (q (q (w 0x2b0c136874d1772 0x120c03780810706 0xbe467c81710f26 0x42b455b406f863e) (w 0x24b45ad8edd0aba 0x2a3c0e486a704ba 0xe92040c0ef09ba 0x72419686e305de)) (q (w 0x22409f84b704ba 0x3bc616861f0102 0x11cc4dc831f003e 0x22407880908103) (w 0x4f416f40918a9a 0x9b40c1827d0796 0x330a049c5d30da2 0x25cc08d852f1a5a))) (q (q (w 0x17c03f80850306 0x24cc44988bb0126 0x137454786a7126a 0x2a7c2e9830d0122) (w 0x1bc52180810076 0x7c077831f0096 0x1fcc3ff8a5b0532 0x42025c03f1fb2)) (q (w 0x85c3718e69005a 0x26e45a889a70c72 0x2752016c0f30206 0x8c411389b90196) (w 0x15a4014826c80df 0x60c3e48e2d0512 0xd6409a874d066e 0xc7c1af877f06c2))))))) (q (q (q (q (q (q (w 0xde416f8a428103 0x20ec57a826d04fa 0x94790813d032e 0x153407481370ad2) (w 0x26644dc8103072a 0x9dc2f140258e8e 0x110c0cb8a6f107a 0x3c84661813d084a)) (q (w 0x40c1ca875d0a9a 0x3ecc10e90208123 0x24e09e85910bc6 0x29e7d986852041) (w 0x290c43586752185 0x7dc1d68805039e 0x1ac1d883bb1b4e 0x29c168871313fa))) (q (q (w 0x173c5478a6f0126 0x3bc00380130122 0x1d7418f8ac914fa 0x2464dc8103072a) (w 0x2cc5218cad0305 0x25cc6d38535075a 0x29c389805f00d6 0x173c5478a6f0126)) (q (w 0x40c1ca875d063e 0xeb2049cd911372 0x91c52189d5065a 0x3c84712836502f6) (w 0x1d4401280910126 0x15340778747064e 0x26e4081875d063e 0x3eca012cd911332)))) (q (q (q (w 0xcb2048c76b01da 0xe7a049ca6f030a 0x201c48c820f115a 0xeb40a083191b4e) (w 0x1e3c3c98abf1486 0x40c1ca875d14fa 0x1c8428885a2814f 0x1d5434481a508ea)) (q (w 0x210c5058907014e 0x4f449a892d1256 0x1c4c2f1879b0072 0x13f401280910126) (w 0x1bac374862f1b22 0x1f1c3e48ee10db6 0x153400080ef1a36 0xe543ae831f00de))) (q (q (w 0x26645a889b90206 0xec54f80810096 0xfc52d8fd90532 0x59a012c7f30ffe) (w 0x3cf4537832d1e9a 0x11d435b40918e92 0x1afa049cd91034a 0x24c31a8ccb0e02)) (q (w 0x26e410789728127 0x3d345e18285151e 0x9f429a818e814f 0x17c035826d12e6) (w 0xc7c547802d0e26 0xe543cd892b120e 0x15f439140ad8eba 0x3644056853317be))))) (q (q (q (q (w 0x1e6c49a8843014e 0x3b840498abf2042 0xc7c03780ef1e7a 0x266404083950eba) (w 0x1ecc3a487410096 0x2a7c01280910f6a 0x1ffc52d82990076 0x963f9803f1fb2)) (q (w 0x19aa037c28b1e3d 0x1e5c2f5859d16f6 0xc7c26584c70ab2 0x290a048c7410e96) (w 0x13747db8dfd071e 0xaf409e806f2042 0x1d043a487b50122 0x8c46cf875b01de))) (q (q (w 0x15944cc8bc31372 0xa643e386e9063e 0x3f6401286e90096 0x1fcc01f87ff14b6) (w 0x244472825a8123 0x1fcc3ff8a5b063e 0x24601f8fd90dd2 0x144c6c887b30f8d)) (q (w 0xc7c371871b0e46 0xd0c832889c8127 0x1c4c02f826d04fa 0x27546e48973046e) (w 0xe5452d831f1592 0x206c199892b120e 0x72412e8fa7126a 0x89c1d640a781de)))) (q (q (q (w 0x290c0e4825f014e 0x1d6c52d8a8f05f2 0x29e077810b0d06 0xe042a184e30301) (w 0x29c5c7842b1dba 0x2d6c57189071176 0x3e9c496892b1266 0x1d6c53e80ef0216)) (q (w 0xbc0758138814f 0xcd4304879301da 0x290c2f8901b0726 0x1e6c4b9838f0542) (w 0x17ac45a892d14e2 0x1e5c24182a70856 0x1d6c2ac899901de 0xe8c28f8b26805f))) (q (q (w 0xbe4521846513aa 0x29c20583c3005e 0x24c770832d0d12 0x3bc3fc8abf2042) (w 0x12c4cc8fd90532 0x244012875b0ab2 0x1ffc01f8a5b063e 0x35fc332402f8fe6)) (q (w 0x3b5430686eb1b3e 0x364470f87c7071e 0x61423781671486 0x1d6c4cc8a8f05f2) (w 0x290a049c3c30f1e 0x406c1d686eb0fea 0x29c44b982a11b3e 0xa9c05788b513aa)))))) (q (q (q (q (q (w 0x864049842b0d92 0x2664077840b07ae 0x24e2ac831f0eb6 0x33e402f821907b1) (w 0x1b82053c31f08c2 0x3b74348891309c6 0x210c5ad8ae303b6 0xd5c12f82611126)) (q (w 0x7244f08935125a 0x290c7d983290d4e 0x3bc21586c9014e 0x1d6c5648a7d14b6) (w 0x1572053c10b072a 0x168a056c0ef1426 0x229c4ea813d0cb6 0xc8c4b98237075a))) (q (q (w 0x2d6c57180ad084a 0x3bc353892d06ae 0x154c08583950eb6 0x51c07d85a2815b) (w 0x682057c553027a 0x2bd45b2868f1dea 0x20f441d8bc116b6 0x42c1ca87950882)) (q (w 0x30944ea40bd8652 0x2f411882271372 0x3ecc6c880ad015e 0xbe40c2846f1486) (w 0x3b8404980a7151e 0xc7c017878f009e 0x266401285590122 0x3f6456482990096)))) (q (q (q (w 0x1fcc01f80ef14b6 0x1c8a012c7f90ffe 0x1f2a017c6e70626 0x78c0df801d1026) (w 0x414152401d83c2 0x340048182807f 0x1fc0c14009801e 0xb4c25b400d89da)) (q (w 0x99c217400f859e 0x3084504404b88b6 0x132c3db855308fa 0x2203fc78b09a2) (w 0x12c25b4091816e 0x72c004404b8676 0x24e2eb827902d6 0x22053c2650295))) (q (q (w 0x21c25b40ad8cb2 0xda400440af862e 0x1e2c18f8a6507e2 0x2f60a38a38816f) (w 0x5a40ac81af0011 0x3263c58a6507d2 0x2240b181710095 0x1d4410e404b8f1a)) (q (w 0x1641cd40e985ce 0xa3c1f1837d01d2 0x2202cc2e70ea2 0x38e37e889b01c6) (w 0x1a04636889b0011 0xaf419b835c81d3 0x1042b0806f1c72 0xcdc1ac40eb8d0e))))) (q (q (q (q (w 0xaf419f83fc81db 0x121406a806f1dfe 0x1f3c34380410ac2 0x38a020c0a10f12) (w 0x28618f86fd1996 0x35cc3408c6d0159 0x3563178008815b 0x38e72b8681166a)) (q (w 0x1ec0f781c50305 0x28bc31b809b00e2 0x9bc25b409b8642 0x112c6ea40ef8106) (w 0x3ee04488a081e3 0x13ac2b888750319 0x12ec25a84950106 0x173c2a6846f1bc6))) (q (q (w 0x1aac00641058876 0x34a084c28f0852 0x24611e8a2f0122 0x28bc04885350011) (w 0x17c048c23d0642 0x12345e1893a8227 0xfdc004411b8d02 0x1c8c38d87490e0e)) (q (w 0x183459a80fe823f 0x3fa094ced307fe 0x39c03e413787fe 0x173c7a68ee71b1a) (w 0x21c45c4893a8273 0x173c6648d89018a 0x1ff4566413b8a9a 0x4a46a781290297)))) (q (q (q (w 0x3a14371811e8253 0x5560eb8dfc823f 0x57611f83e5081d 0x1d343a0819f134d) (w 0xdc001416596a2 0x107c103819b0a96 0x215c2f9867901c2 0x3ce44398bc11082)) (q (w 0xf54341888b1122 0x194c1138801028e 0x32c03789d11576 0x179c2ac8a750d7e) (w 0x2d443d387410c1a 0x28fc3bc83290ece 0x15e45c98ab302ca 0xe0948a570c1a))) (q (q (w 0xc1c4819f147d 0x269c5a887410e9a 0xe0948a570c1a 0xc7c74287b3023d) (w 0x372c0be40378d7e 0x295c306803680df 0x153409c40e18252 0x2f040ec834e823f)) (q (w 0x51c1ea888b1e72 0x40c19487791002 0x21b45e083468273 0x24ec46984fd107a) (w 0x1ecc374896f00ce 0x2b043e487cd1c32 0x1afc16c810314ea 0x47c732825b164e)))))))) (q (q (q (q (q (q (q (w 0x2744329813882cb 0x295c306832902ca 0x4a411886130c46 0x4e40aa8a3e8273) (w 0x2acc3b38003136a 0x183435f899501c2 0x3860948ed314ae 0x1aac03b807b0259)) (q (w 0x1fd4143824f02fe 0xe2451f8cf900de 0xc12d86bf01c2 0x26540948a570c1a) (w 0x2cd456740039da6 0xe769860d0006 0xa72037c15d0d7d 0xc7c03789d10616))) (q (q (w 0x26d44ca860d04b6 0x295c0018a9b0c3e 0x164a037c1291da6 0x2b3c12d8bc30162) (w 0x2a6c30f89b500de 0x4a452b860d0006 0x3b4c48780039da6 0x144c04c853c80df)) (q (w 0xbc38d82d7036a 0x1de18f86e704d2 0x1d4415e81e502e5 0x3c443287050fba) (w 0x196432f86e51996 0x1dc2c98ae10162 0x7c203bc31f0276 0xadc04f848b00fe)))) (q (q (q (w 0x1c050834b0b26 0xabc0584007800a 0x26d409d8131000e 0x2b3430e8a9b0c4a) (w 0x1bc567860d0006 0x1e769812914ae 0x17441d983d1172d 0x51c26283af0baa)) (q (w 0x24ec028844c80ff 0xab4066863b061e 0x17c03580670496 0x13f4292845704c6) (w 0x51c3be82bb00fe 0xafc2458a3f0652 0x2a2c18f8a751582 0x89c0508abb1cca))) (q (q (w 0x1752028c34b13a2 0x131403f83af077a 0xab4033407f828e 0x1494131409f80be) (w 0x1df415d807f08ae 0x3861138329028e 0x38451f8cdf0675 0x1442c980b1013e)) (q (w 0x188453a8ac1000e 0x27444ca8e650c22 0x1dc55986c50696 0x18944da813b1516) (w 0xc566861d1536 0x2b3c0508abb0c1a 0x3b4c0948a5700de 0xe242458a3e8007))))) (q (q (q (q (w 0x26540948a570006 0xe769806f159e 0x1c34773830d0751 0x15e454d854d1fd6) (w 0x11cc36780078316 0x4a452b80030c1a 0x65a001c003196a 0x23dc4a088430036)) (q (w 0x16fc1c481030462 0x39bc0108c7080a3 0x15141dd8bc115ea 0x363432d810480df) (w 0x38644b740779196 0x23dc33f852f013f 0x65c2e888430fae 0xdac4e883890462))) (q (q (w 0x29b456e40e18206 0xde18f80370dc6 0x2bd44838115068d 0x20f441d883f1782) (w 0x83c04f40f18652 0x3840a0880f01e2 0x1df453a8ac10006 0xaec081836b13a2)) (q (w 0x27e19482310712 0x363423387410b45 0x4f431a8add0f8e 0x2c9c2e886bf0dd6) (w 0x3c62a683c307ca 0x2a2c2c286c5013d 0x2acc3b383890652 0xdac4e880f1006e)))) (q (q (q (w 0x26d411881030efa 0x1b5c03e409f863e 0x363431780e71c46 0x173c03ecf4d023e) (w 0x40c1b589d1013e 0x1a44f8409f936a 0xf0c07040e7885a 0x15e4073801b0ba2)) (q (w 0x8c453a8ac10006 0x1ba070c3890206 0x20f441d83cf07a6 0x65c2e882731892) (w 0xca408182311916 0x1be3b4877d0712 0x6c06e8a251565 0x2a6c0708a8b00de))) (q (q (w 0x2b040018579013e 0x1be3be89b514ea 0xeec57a84371891 0x1d9c06e83d1079a) (w 0x2a6c2e884411076 0x362c0a38fad1566 0x1ec434089d11a36 0xc0378acf1b0a)) (q (w 0x40c1188a751582 0x1df41c48329136a 0x9142b2806680df 0x6e449d82150dda) (w 0xfa408b816902b2 0x27440ce81e10cc6 0x51c3c588411032 0x9cc5678885027a)))))) (q (q (q (q (q (w 0x1d8c1df87ef137e 0xc7c001806f159a 0xca44da81030462 0xf54433406f8712) (w 0x40c11888010ca6 0x51c3b383890652 0x27c0718ace813f 0x29d4560807d13a2)) (q (w 0x208203ec0731566 0x64c00a8e6f011e 0x9fc14083cd0376 0x3ca40f081e3028e) (w 0x210440c89d11052 0x21fc44280c915ea 0xefc3f789bf159e 0x17241fd807d159a))) (q (q (w 0x1df403785a51cca 0x2b0400183290712 0x40c118831f14ea 0xac56e4015936a) (w 0x102c3fa825b0dd6 0xae2a68793063e 0x102c3fa837b0595 0xc7c0158cdf00f6)) (q (w 0x1c7c29c901a8057 0x96c375843d0e1e 0xac20587f507be 0x33e418f8dff049e) (w 0x2b3a015c7931d36 0x2b34037c7ef0916 0x2aec00a8a3f0056 0x2d429e4015932a)))) (q (q (q (w 0x11b466587210602 0x13a2015c28b0e02 0x11b42d1827d027a 0x2b740338d8d08ea) (w 0xac35f8e190c6a 0xca43c7854d01e2 0x37fc51f87790712 0x39940508acf063e)) (q (w 0xac0708a9a8057 0x40c1188a8b1cca 0xc7c6ff8a3f0ef2 0x25ba015c0a1159e) (w 0xc8c33f8f9b0a4e 0x10c43eb83bb0a86 0x17442208c49084a 0x2acc06e801b1916))) (q (q (w 0xfec027876900a2 0xac23780771536 0x28fc19483890ef2 0x2b0400185791bfe) (w 0x40c118831f14ea 0x2845678995136a 0x1c4013401b802a 0x118467c82a5049e)) (q (w 0xfea013c31f051e 0x169473285c900fa 0x9c51f877906d6 0x26d4081801b13a2) (w 0x540508acf132a 0x540508acf121e 0x35f200dc3a3002b 0xdac2e88acf0786))))) (q (q (q (q (w 0x2ba2013c147044e 0x3674008844f012e 0x269c01b821704b6 0x42c54d863916a2) (w 0x2aea008cbc301e6 0x9c567877d0142 0x2f7c35f402786d6 0x39941fd863915fe)) (q (w 0x9c4e8402b8b4a 0xac0088bc30036 0x464ca831f002a 0x99c66f82050305) (w 0x79c5ca82d7007a 0x96c37581e903d6 0x1e4c67c840b0fea 0x5418f8011147e))) (q (q (w 0x18dc31880088023 0xecc1de886a804f 0x31c100867e8057 0x89c54580670a5e) (w 0x18dc004403d92de 0x173c09d875f018a 0x358c01080f880a3 0x9b4028805f1536)) (q (w 0x9f41408307007a 0xd44414887704ba 0x23dc31d886f102a 0x2f045ad8af5105e) (w 0x20fc42183c307a2 0xecc1de883d1076 0xc2ea81970ba2 0xc7c1ff8a751582)))) (q (q (q (w 0x89c1c483290ec6 0x28455d877d028e 0x3062010c7ef159e 0xf4418382c10056) (w 0x20bc47b8f29007a 0x20fc4218bc115ea 0x25bc28d883d1076 0x51c1c487631582)) (q (w 0x1b43d5403d9516 0x33408080a30162 0x92c31d8ae10132 0x1cc44048879007a) (w 0x2a6c0288a8b0576 0x3cc085810701ee 0xffc53a80030042 0x89c1c48329063e))) (q (q (w 0x2b3c0508abb0efa 0xfea010c9d10fde 0x2b3c0108e6500a2 0x544ca801b0fde) (w 0x28fa00ac011159a 0x44566801500de 0x563408d8a8023 0x6e3fe80ff159a)) (q (w 0x51c219402194ae 0x2a6c3fe80d1159a 0x265452b80030042 0x13e424488b0807b) (w 0x14e405f8e7501a6 0x72c128893b0dd2 0xc8407f8dc10d02 0x6744b7813d00be))))))) (q (q (q (q (q (q (w 0x2b3441e820f0f2a 0x2a6c2f587fd05e2 0x40c01e8a3f0042 0x2f3c00189b5076e) (w 0x26540088a570472 0x46c56640219516 0x1463fe80ff007b 0x86008802114ae)) (q (w 0x1b65e780bd0865 0xc1442788830655 0x42a420281e1057e 0xedc32281f903fa) (w 0x1be081819d0072 0x30c0c48b6f03c5 0x2084037867f0a4e 0x28fc6e089d11af2))) (q (q (w 0x67401c801900da 0xbc4451883d0f2a 0x5454d87690622 0x40c3fe80ff159a) (w 0x29d45608003076e 0x120c52b8239179e 0x6402889b48033 0x4452b89950042)) (q (w 0x6400d83fa8033 0x464ca801114ae 0x364c12081d70175 0x5c40e889d10486) (w 0x6600883630f26 0x10d415488cd04d5 0x15e40c58feb0a9a 0x197c0e1401b8f16)))) (q (q (q (w 0x42c412f8cfc8043 0x222c4488ae310ae 0x93413e896f06ee 0xcc0db813d04da) (w 0x4c35a83cb084a 0x1d9c3628e251986 0x2acc32983d50256 0x1c01b89d115ba)) (q (w 0x2b0418f830d0232 0x295c54589b514ea 0x3fac2a6877d0652 0x15e4008818b1536) (w 0x4e4878abb147e 0x138404787350289 0x157461981bf037a 0x2d6c4a581e103c6))) (q (q (w 0x23dc47788ed10a6 0x16ec088852f0cfe 0x406a019c6530442 0x2acc3718b93024a) (w 0x156452b83450682 0x39201bc9b50222 0x157476e828102a2 0x2d6c1b7837106a2)) (q (w 0x23dc47788931036 0xcc33f83bb006e 0xf54765896f0a5e 0x4644e882210ca6) (w 0xca452b8a750006 0x26d408887690efa 0x4c48780110b76 0x4e55d8a3f1516))))) (q (q (q (q (w 0x3fac52b830d0035 0x4400a85790316 0x70200dc013159e 0x13b414d4033863e) (w 0x252201bc2a5096e 0x191405888f31c42 0x9a41a98593110a 0x44001803704ba)) (q (w 0xde18f8a3f0652 0x55c22e80610091 0x7427d80a904fe 0x6fc0dd84c519ae) (w 0x22e436e81e10a06 0x235c2b18853120e 0x98412f88db11a2 0x1a0c76e842b0d8a))) (q (q (w 0xefc01b8ab30682 0x8840198acd05e6 0xc18f8ba913a2 0x1df40088a751582) (w 0x1da452b8a3f1576 0x2a6c2dd89b50222 0x2a2c0098acf0036 0x1c8414684f48027)) (q (w 0x1c56e86ff08ea 0x23ba003c31f1536 0x13c33f8ab3065e 0x1c2ac81110b76) (w 0x25bc68e86530a5e 0xc08c8ecb13a2 0x2845678011136a 0x284567890f14ae)))) (q (q (q (w 0x1e545801314ae 0x15e47f5805d135d 0x6454d40138316 0x4240088a8b0026) (w 0x1e52b8011000e 0x4e1ff801501fd 0xe6200ac7fd159a 0x236476e8ab30fee)) (q (w 0xc54582c9110a 0x1c00a8a9b0222 0x66003814b136a 0x4e4878013000d) (w 0x94c189809d0829 0x6e0b890570676 0x4c5678b170162 0x1264669802900aa))) (q (q (w 0x62c2bc8feb135e 0x5c43c9800707fe 0x4e0088019147e 0x12dc27580850a79) (w 0xc4c59d802f04d2 0x1b2c29289b2803b 0x78c6e381bf09ca 0x214c45c890103c2)) (q (w 0x10ac36288db11ae 0x274400e8ab31dba 0x29d43de86811b82 0xcec15f8a8b0b76) (w 0x2aec1db814b02e2 0x2a6c0888769046a 0x6451f8013026e 0xc00889b5000e)))))) (q (q (q (q (q (w 0x640848a3e800f 0x129a003c0070022 0x2894205827b000a 0x4fc3f78acd0086) (w 0x224567831f096e 0x2ea009c011000e 0x5c43c9828701b2 0xc7c09f84b70026)) (q (w 0x4e00880070112 0xa6c0028cc91101 0x4c05b804b05e6 0x175c18f8089027e) (w 0x4e52b8011000e 0x21e4404808d0611 0x1014161881f10d6 0xf240de81bb0502))) (q (q (w 0x39ac3be83b703f6 0x29da00cc329070e 0x24c0ba85371c96 0x1e2c2eb86630b42) (w 0x640f1401d8112 0x2bd440c88a303c2 0xb2443f88851782 0xc00a8a9b0222)) (q (w 0x8d41db8ac114ea 0x6c49d4003936a 0x10a401081cb05ee 0x27440018a3f02e2) (w 0x175c2418089003a 0xffc55d8011000e 0x15aa001c013026e 0x22425b813f0a2e)))) (q (q (q (w 0x1c0018a57063e 0x4e56787f70022 0x39dc3a78e2303fd 0x11bc00983f31f32) (w 0x4400385d70006 0x295c00884730007 0xf2008c137000f 0x4400380030ffa)) (q (w 0x71c25b40039da6 0x23745534007854a 0x298455340118006 0x153a00ac0030027) (w 0xb34530401987c2 0xc55385b3147e 0x103c1f48fc68037 0x26d4065823f159a))) (q (q (w 0x295c18f89950036 0xe2417480308037 0x7400d8a9a803b 0xc5538995147e) (w 0x6c00c8a568037 0x136c292900a8033 0x78c33f81bf0376 0x2b341df862503c2)) (q (w 0x65403180690002 0x5245608a750206 0x193c4ca82270b66 0xc553801913a2) (w 0xef43b184868037 0x3dc75d8e6f159a 0x2b3c13e827f00be 0x31345738197091e))))) (q (q (q (q (w 0xca41c4810f064a 0x16cc0a48ac114ea 0x27443278995044e 0xc55384590032) (w 0x1272010ca57063e 0x14bc0ca867f19fe 0xa6545896f00ce 0x26d401082fd147d)) (q (w 0xa454d8a570036 0x22e447682a31536 0x210c40d885316b6 0x237c4718af11126) (w 0x2aec22c815311ce 0x265411385b30292 0x2a9c00c89d10c9e 0x6e00185e91516))) (q (q (w 0x174411481430781 0x193c11385b30292 0x188403f40218712 0x2bac494867f08aa) (w 0xac444888fd11e6 0x1614010873110be 0x37c6e28ab30a46 0xe243f782f5159e)) (q (w 0x29d451f8fdd0652 0x89c2d981491582 0x644e8864f132a 0x456686a51516) (w 0x295c18f8003154e 0x16446e40218036 0x2a9c00d8a570042 0x41c505401b8006)))) (q (q (q (w 0x117c03f8e6f0dba 0x24a4334827f067a 0x10041928aeb14aa 0x2bd45788907021a) (w 0x52441e883b15c6 0xca432782270b66 0x38fa010c6830712 0x1b7441083490a5a)) (q (w 0x22c52a85830c42 0x193c57889070802 0x65c07b80170336 0x5241c485b30042) (w 0xf6c4104029844e 0x193c045814d0c42 0x16cc0a480170336 0x97c60c402f844e))) (q (q (w 0x40d41e88e6f077a 0xbc4738893064a 0x3dc014887f11da 0x540108197002e) (w 0x2a6c0398ab30ece 0x29d41948389003a 0x89c2d981491582 0x120c00c89d1132a)) (q (w 0x2a9c1708abb0036 0xf8c56740178006 0x2a9c18f823b0816 0xc00b8a3f14ae) (w 0x181c62885d0802f 0x1edc7048f030786 0x24ec38d802705aa 0x133437e8a65180e))))))))) (q (q (q (q (q (q (q (w 0x2a6c56789b500e6 0x3f7400e87ef059a 0x89c2d98149147e 0x6c00c89d1132a) (w 0x45668a57063e 0x660018aa7002e 0x2b3400c82931f8d 0x2a9c52b80170002)) (q (w 0x1ff400940178006 0x2982009c003002e 0x8ec55340178ffa 0x2ea400840198006) (w 0x12da00dc013063e 0xc7c37e80df03da 0x14bc44a896e803b 0x84457888ed0cfe))) (q (q (w 0x19f4545801d1576 0x1bf4408401d954e 0x8442c18abb0e6a 0x23bc476894515e2) (w 0x25bc7ee852f0cfe 0x74006808502c6 0x4c31282210022 0x2a2c18f87630f7a)) (q (w 0x6c4e8864f0cfa 0x237200ec003154e 0x2a9c00e89b50af6 0x237200ec0130006) (w 0x3c38d40219752 0x9e18f86fd180e 0x6cc155856d0c15 0x2c02b805b039a)))) (q (q (q (w 0x102c1f187df0536 0x9ec15b800f0e36 0x49c3db802703be 0x177403980fb1276) (w 0x22425b813f0006 0x15ec179831f14ca 0x114670400b8026 0x169c619811111b6)) (q (w 0x18940058a9b0a82 0x193c008857b136a 0x12dc12e802113a2 0x2a9c18f801d0112) (w 0x1ef452b80130006 0x295a005c0150ec6 0xfd4567400f8036 0x2a9c0ad8a3f0032))) (q (q (w 0x3a7c00640198006 0x64230828f0f22 0x27440ad8a3f063e 0x295c0018aa7001e) (w 0x2e009800b027a 0xfa42f787d51bed 0x36322864f13a2 0x541df857b1369)) (q (w 0x2c52b80130022 0x2e0018aa7002e 0x3e32a81bf0245 0x307404a814f1475) (w 0x2c00180c08023 0x561c483028027 0xb340a785ed14b1 0x1d44cc40198b5e))))) (q (q (q (q (w 0x1d452c401b94b6 0x1d4525401d932e 0x36c4c540219312 0xbe10d8aa88053) (w 0x60a01bc0c114b1 0x28d201cc08300f2 0x1fbc555403d9aa2 0x2c001802f122e)) (q (w 0x11687580648087 0x2af2024cb511361 0x2c60e800313b2 0x13e0608a408097) (w 0x2b92028c00b0006 0x257403582370c9a 0xc01b40558b6e 0x2d444e940598016))) (q (q (w 0x1643cf83a30e82 0x53c081800b00aa 0x10c22c85b7021e 0xc674803680ab) (w 0x38ec4e1405d8016 0x154190805d1336 0x10c22c85b7021e 0x442e840558206)) (q (w 0x4660e8dfb1476 0x6c202ec14f0ba1 0x1f1c2c386eb164e 0x116402e8a41081a) (w 0x37ec2db80030022 0xf0c0058c1d0086 0x1260248abc8023 0x1545208b511345)))) (q (q (q (w 0x86400881030092 0x1e7c209840b0e82 0x2c6a88c1d063e 0x46001800b006e) (w 0x35440088389009d 0x13a2008c00b0006 0xca40a7805f04fa 0x290c01684b7054a)) (q (w 0xc7c5ec8ad10076 0x2c60e80431bf6 0x10c6a885b700b2 0x62c2418f1b0022) (w 0x892016c0030016 0x3c6c008802d17b2 0x62c00184831aa2 0x19401b40118016))) (q (q (w 0x4600580030022 0xe8c4ea402d8fde 0xb3402f89b915ce 0x290c1128459096e) (w 0x1e7c5ec90050076 0x16dc005818b063e 0x44c4b340378086 0xf9c420851b0332)) (q (w 0x294c2db81f70a62 0x52024c14f14b6 0x1244e1864f044e 0x250c3e040158b6e) (w 0x1f841ce86db0f4e 0x3c5c38183c30e36 0x40ac33784d70012 0x259a024c7810c8a)))))) (q (q (q (q (q (w 0x13e02f806b0122 0x36c402483131a99 0xaec57288090c8a 0x1e0422c85b70ec6) (w 0x10c0a783290016 0x34ea024c0f7020e 0x2423f87030a6a 0x24404d8071041a)) (q (w 0xc10c823712ce 0x156298800b183a 0x20ec1de8af501ad 0x13c02a819b0092) (w 0x16dc24181f70a62 0x53c1948a5b14a6 0x644d2801501e6 0x307452884590f7a))) (q (q (w 0x111a024c0430016 0x259c0158c190642 0x127c13e827f1036 0x3134473805f00d6) (w 0x270c3278aeb15ce 0x269400a80f70092 0x28b430b84590032 0x37ec01b8a5114a6)) (q (w 0x16dc6a88f1b12d2 0x62c60e80030906 0x1d8c3de800b0086 0x296a008c02d0022) (w 0x1945248a4b1fa2 0x46005802d0022 0x2c0c580030089 0x32fc01840158ab2)))) (q (q (q (w 0x2c00880150086 0x2b4200ac7f70023 0x6600580030182 0x2b143db8bb50011) (w 0x3b443f28703057e 0x191c32587e71a92 0xf0c1e283c70c8a 0xe4411c805d0b0e)) (q (w 0x2c60e8dfb12d2 0x116400c8043029e 0xae00880430096 0x17c035809112e1) (w 0xdcc15f80f4805b 0x2bd4578839d1a9a 0x66c322883b1b62 0x53c298802d15ca))) (q (q (w 0x8a016cac508b2 0x8e401689d30c9e 0x41c00c8013136e 0x116419483910056) (w 0x37ec00a804b0bda 0x10c0a7800b183a 0x3e1c54f40138022 0x4c3c080188047)) (q (w 0x62c00184830046 0x26e2009c00b002a 0x1d043b3821f16a2 0x2a3c0398c11156e) (w 0x2c021814f15a2 0x640558bd68033 0x2a7200cc00b0022 0xc00980190182))))) (q (q (q (q (w 0x42009c00b002a 0x16cc02880130ffa 0x354400887fd0086 0x1ff401840138016) (w 0x4600980430022 0x72009c5390011 0x2c00d87ef0182 0xa40c880030022)) (q (w 0x2c5ec80030022 0x191c325834c8007 0xe01280028017 0x60a008c63501a9) (w 0x12dc02684110afe 0x158418f8275054a 0xc04040158006 0x946218acc8033))) (q (q (w 0x8e78380fe803b 0x62014c01d1886 0x7401480030ac2 0x9456683310033) (w 0x353c00a8a58803b 0x640604015803a 0x3a00ac015003a 0xa0a007c5470c32)) (q (w 0x1ff400a40198006 0x76001835e802b 0x9d425b908d0549 0xc2b0801d063e) (w 0x1e94012801514ae 0x560018561008e 0x7ca00ec3ff0045 0x76001801d0ffa)))) (q (q (q (w 0x944ca801f14ad 0x60a00ec003003a 0xa600187eb0cee 0x38e2015c56109e1) (w 0x1a7425b802900f2 0x158400a831f06c2 0x8c56640298006 0xa452b80238ffa)) (q (w 0x3c1c5664029804a 0x8e1ff8022805b 0xae00180150055 0x10418f82f3000d) (w 0x2a9a01bc0030ac2 0x129c76f8ef90162 0x1340758abb000e 0x111425b82a50fb2))) (q (q (w 0x1d8451f8561063e 0x2a2c00a8a9b005a 0xdc567402d8006 0x295c5128acd0fde) (w 0x2b3a01bc0250046 0xac56687ef005a 0x187c0118a57006e 0x62c01489b5196e)) (q (w 0x9400a8a9b003a 0x7cc12487a4803b 0x7cc00a8ba70006 0x82011c01d0006) (w 0x6a010c0150ffa 0x845ec822d0ffa 0x7465a83550046 0x43743f780228037))))))) (q (q (q (q (q (q (w 0xfba00dc01d0036 0x2a747648f070fee 0x120c03280151496 0xc4764802e8043) (w 0x2a72010c01d0042 0x3b2011c015174e 0x3b4c01740298006 0x84011802b8062)) (q (w 0x2f641da4021803a 0x8e00a8a4b002a 0x3bc01f83390305 0xa4079815f06ba) (w 0x2aac0a785411892 0x15845ec8ec90fde 0x8c30e87610b7e 0xe3411c848300ca))) (q (q (w 0x120c0328cbf0006 0x6c24180651876 0x3c6a00dc021003a 0x72010c79f0f0a) (w 0x6c0018015053e 0x6e018802e802b 0xd6200ec0251535 0xc1ae40238006)) (q (w 0xb6001835a8053 0x4ca018c00306c1 0xc09040378006 0x10e00181348083) (w 0xcda022c0030669 0xc30440478006 0x12e001865c8093 0x582026c0030d51)))) (q (q (q (w 0xc356404f8006 0x15600186f480a3 0x1c7202cc0030a15 0xc3bb405d8006) (w 0x1ae001877e80c3 0x1faa036c0030c29 0xc41c406f8006 0x1d600181f280e7)) (q (w 0x47203bc00307ad 0xc097407b8006 0x1fe00185b480fb 0x7a040c0031151) (w 0xc240401f8006 0x21600182648107 0x822044c00306e9 0xc053408b8006))) (q (q (w 0xfe001803e811b 0x60a001c0030345 0x6c44c407d80fa 0x22400a408f86da) (w 0x33c29a8012802b 0x1db43bc8a3e8027 0x2463e780fe8113 0x326c25e853315fd)) (q (w 0x1694732805d174a 0x1cc02c818280bb 0x10402181828127 0x10c04180288083) (w 0x1bc02581828053 0x904042826c8097 0x25e0418030812b 0xa2409640998306))))) (q (q (q (q (w 0xc049409b80f2 0x10c04b4093808a 0x12c66840438306 0x1440458059112e) (w 0x7c02287930006 0x12e03980988007 0x4b2021c0730085 0x8a028c0790a2e)) (q (w 0x2c9c04286eb172a 0x1ec03e40238a9e 0x20c299890880b3 0x3b5425b81d30012) (w 0x1bc01c831f1786 0x26c15e407d802a 0x1540258085008e 0x243a023c0370032))) (q (q (w 0x114425c404b804a 0x1e423880510136 0x14600a831f000a 0x26541fd807300b9) (w 0x12c0128aa7003e 0x1b140c0405d8122 0x2aec57189071172 0x1b0441e883b107e)) (q (w 0x307c3838741032a 0x1afc3e485e7167a 0x183430d860f1bca 0x7c4ca8ac114ea) (w 0x1dc10c87650f7a 0x3b545e1800909fa 0x1ce00a8ab30856 0x65436282570939)))) (q (q (q (w 0x23c4421804d116e 0x1cc33f88f711de 0x7c4ca803508ee 0x2427e80770432) (w 0x25bc2978ed51786 0x2a6c559842b0542 0xd600a8aa700c2 0x51c01a80590131)) (q (w 0x27440338a8b0ca6 0x28fc1d182a100fa 0x18403780030112 0x7c0128995154e) (w 0xd6048805d0096 0x18d431785350165 0x29400940118022 0x1f243e682fb0f66))) (q (q (w 0x1403880110d7e 0xc7c049804301fa 0xc52002c0230a9e 0x14439180830456) (w 0x21c29d80af0e42 0x14a48054011863e 0x1a428281bf0376 0x81c101867f00c6)) (q (w 0x210c42c88ef032a 0x2a2c6b088db16b6 0x32dc51f81470022 0x1454d80030c3e) (w 0xf0c4e8824f0ca6 0x8c42a7802300ee 0x29d43e78035136a 0x26545538ab31582)))))) (q (q (q (q (q (w 0x12c048801f004a 0x3b4c001c01500ba 0x143f7802e800b 0x1611d80038006) (w 0xc008c5790181 0x8e3f78005072e 0x15404187531c49 0xbe00a8019006e)) (q (w 0x4600887ef00e9 0xb673e85690059 0x3ee418f840715bd 0x2af422c86830d8a) (w 0x30742bc80c1156a 0x193400a814f0b5e 0x1403280030022 0x2902008c7ef0046))) (q (q (w 0x1e943a38787005a 0x15e400d803d0f3e 0x1fbc0088003000a 0x18ac2158cd88007) (w 0x62c54d85c3196e 0x7c4ca4005936a 0x1b43dd401194ae 0x1a0463687df0012)) (q (w 0xffc3c580e9015a 0x2b3456786a50d12 0x1fa400a8003154e 0x945538acd159e) (w 0x9456680010006 0x13c65640018ffa 0x263c680410306 0xdfc00dc08b17a9)))) (q (q (q (w 0x11401480090352 0x3a40a540098f1a 0x2b3c0008abb0dfa 0x5c0018025154e) (w 0x1ac3cf4001804a 0x2f64001803b0002 0x1ff4000802b0002 0x5e01c841c8003)) (q (w 0x8e0018025159d 0x7c02385e9005d 0x1e40468ae08053 0x2a2c18f80430816) (w 0x8c000802514ae 0x214138402b803a 0x6602a80190e9a 0x2c2016c31f1845))) (q (q (w 0x11343d58013013a 0x25402d805700a6 0x10c1798071057a 0x284344807f063e) (w 0x8c3c5800114ae 0xb412780150a9a 0x1e2c344807f0032 0x440c5854d0142)) (q (w 0x452b80231d46 0x2c6d94013802a 0x22d445984e7120e 0x19c29785010942) (w 0x53c2e4848312de 0xc22c8ab30d8a 0x14941a6400b802a 0x24344768e630cfe))))) (q (q (q (q (w 0x238c5788ae3001e 0x27443278aeb11be 0x1b1422c800b048a 0x8642e48ab30d06) (w 0x2e00a80030c4a 0xadc042803f0085 0x2b340058abb180e 0x2a9c01489b50066)) (q (w 0x28fc751831f0026 0x4012801114ae 0xac00a89690046 0x6c7c9400b803a) (w 0x22007c045051e 0x74005800f0d12 0x2b82004c0150046 0xbcc2058007010a))) (q (q (w 0x9452b831f0142 0x93a005c0010046 0x5c057803100f6 0x102c57083e9010a) (w 0xc7c75180110316 0x8c000802514ae 0x3f8c0068004801f 0x23440138af100be)) (q (w 0x2a2c0fa8b8d1576 0x2acc7518219001e 0x400885bf14ae 0x1564012861d0a82) (w 0x53c00a80090046 0x3f74553808f1132 0x28fc00080110016 0x122c0048559004a)))) (q (q (w 0x4011802514ae 0xc0008b19000b 0x405c80048003 0xa9414480408013) (w 0x1e7c18f8081000e 0xec0008005183a 0xec0248003153e 0x8400240038006)) (w 0x15640048001003e 0x28bd90006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h48 h64 h81 h92 h94 h112 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R Z3286 u56 56) 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z744,(R Z4023 u20 20),Z744,Z744⟩,Z1609,(R u101 Z2310 101)⟩,⟨⟨Z182,Z3564,Z182,Z182⟩,⟨Z956,Z4103,Z956,Z956⟩,Z1817,Z2488⟩,⟨⟨Z470,Z3780,Z470,Z470⟩,Z1180,(R u37 Z1960 37),(R u120 Z2839 120)⟩,⟨⟨Z559,Z3925,Z559,Z559⟩,(R Z1390 u92 92),Z2192,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u48 Z781 48),Z4042,(R u48 Z781 48),(R u48 Z781 48)⟩,(R u101 (R u65 Z1703 65) 101),(R u48 Z2343 48)⟩,⟨⟨(R Z295 u69 69),Z3614,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1021,Z4125,Z1021,Z1021⟩,Z1843,(R Z2592 u122 122)⟩,⟨⟨Z495,Z3833,Z495,Z495⟩,(R u120 Z1226 120),Z2009,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z595,Z3944,Z595,Z595⟩,(R u21 Z1456 21),Z2221,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z808,Z4063,Z808,Z808⟩,Z1752,(R Z2379 u112 112)⟩,⟨⟨(R Z352 u69 69),Z3665,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1077 21),Z4156,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1875 37),Z2646⟩,⟨⟨Z515,Z3872,Z515,Z515⟩,Z1288,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨(R Z642 u5 5),Z3965,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1524,Z2237,Z3183⟩⟩,⟨⟨⟨Z148,Z3501,Z148,Z148⟩,⟨Z903,Z4081,Z903,Z903⟩,Z1785,Z2426⟩,⟨⟨(R u1 Z424 1),Z3719,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u21 Z1133 21),(R u37 Z1912 37),(R Z2777 u56 56)⟩,⟨⟨Z539,(R Z3900 u20 20),Z539,Z539⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2141,(R u57 Z2952 57)⟩,⟨⟨Z694,Z3990,Z694,Z694⟩,Z1585,Z2269,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z751,(R Z4028 u20 20),Z751,Z751⟩,(R (R Z1653 u92 92) u94 94),(R u101 Z2322 101)⟩,⟨⟨Z187,Z3572,Z187,Z187⟩,⟨Z968,Z4108,Z968,Z968⟩,Z1821,(R Z2537 u81 81)⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,(R (R Z1205 u20 20) u56 56),(R u37 Z1970 37),Z2849⟩,⟨⟨Z564,Z3929,Z564,Z564⟩,Z1397,Z2196,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u48 Z786 48),Z4048,(R u48 Z786 48),(R u48 Z786 48)⟩,Z1724,Z2347⟩,⟨⟨Z308,Z3635,Z308,Z308⟩,⟨(R (R Z1039 u92 92) u116 116),Z4131,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,Z1849,Z2601⟩,⟨⟨Z499,Z3854,Z499,Z499⟩,(R u57 Z1239 57),(R u48 Z2022 48),(R u57 Z2917 57)⟩,⟨⟨Z604,Z3949,Z604,Z604⟩,(R u85 Z1488 85),Z2225,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z113,Z3449,Z113,Z113⟩,⟨Z815,Z4067,Z815,Z815⟩,Z1756,(R u48 Z2385 48)⟩,⟨⟨Z379,Z3672,Z379,Z379⟩,⟨(R u21 Z1085 21),Z4160,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1890 101),Z2661⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,Z1305,(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z648,Z3970,Z648,Z648⟩,Z1559,(R u48 Z2241 48),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨Z156,Z3519,Z156,Z156⟩,⟨Z922,Z4087,Z922,Z922⟩,Z1796,(R Z2431 u112 112)⟩,⟨⟨(R u65 Z440 65),Z3735,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1143 21),(R u101 Z1932 101),(R u120 Z2793 120)⟩,⟨⟨Z544,Z3904,Z544,Z544⟩,Z1352,Z2156,(R u57 Z2956 57)⟩,⟨⟨Z710,Z4001,Z710,Z710⟩,Z1589,(R Z2274 u112 112),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3327,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z771,(R Z4033 u20 20),Z771,Z771⟩,(R (R Z1657 u92 92) u128 128),(R u48 Z2332 48)⟩,⟨⟨Z262,Z3578,Z262,Z262⟩,⟨Z972,Z4114,Z972,Z972⟩,Z1827,Z2562⟩,⟨⟨Z478,Z3792,Z478,Z478⟩,(R u120 Z1217 120),(R u101 Z1986 101),(R u120 Z2888 120)⟩,⟨⟨Z579,Z3934,Z579,Z579⟩,Z1406,Z2205,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u48 Z790 48),Z4052,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1729,Z2362⟩,⟨⟨Z331,Z3651,Z331,Z331⟩,⟨(R u21 Z1057 21),Z4143,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1859,Z2616⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,(R u57 Z1251 57),(R Z2034 u56 56),(R u57 Z2922 57)⟩,⟨⟨(R Z614 u92 92),Z3954,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1506,(R u48 Z2229 48),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z826 u112 112),Z4072,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1763,(R u48 Z2390 48)⟩,⟨⟨Z403,Z3707,Z403,Z403⟩,⟨(R u85 Z1108 85),Z4167,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z524,Z3883,Z524,Z524⟩,Z1312,(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨(R Z668 u69 69),Z3978,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1570,Z2252,(R u64 Z3213 64)⟩⟩,⟨⟨⟨Z173,Z3525,Z173,Z173⟩,⟨Z927,Z4091,Z927,Z927⟩,Z1800,(R u48 Z2439 48)⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,(R u85 Z1157 85),(R u101 Z1936 101),Z2804⟩,⟨⟨Z548,Z3916,Z548,Z548⟩,Z1364,(R Z2166 u122 122),(R u57 Z3002 57)⟩,⟨⟨(R Z720 u94 94),Z4013,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1596,(R u37 Z2284 37),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z777,Z4037,Z777,Z777⟩,(R u37 (R u1 Z1677 1) 37),Z2339⟩,⟨⟨Z287,Z3606,Z287,Z287⟩,⟨(R Z985 u81 81),Z4119,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1834,Z2586⟩,⟨⟨Z488,Z3821,Z488,Z488⟩,Z1222,(R u101 Z1997 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z589,Z3939,Z589,Z589⟩,(R Z1415 u20 20),Z2217,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3427,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u48 Z796 48),Z4057,(R u48 Z796 48),(R u48 Z796 48)⟩,Z1735,Z2374⟩,⟨⟨Z343,Z3656,Z343,Z343⟩,⟨(R u85 Z1064 85),Z4148,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R Z1867 u116 116),(R Z2642 u116 116)⟩,⟨⟨Z507,Z3867,Z507,Z507⟩,(R u121 Z1271 121),(R u120 Z2053 120),(R u57 Z2926 57)⟩,⟨⟨Z618,Z3960,Z618,Z618⟩,Z1516,Z2233,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4077,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1773,Z2420⟩,⟨⟨(R u1 Z408 1),Z3713,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z530,Z3888,Z530,Z530⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2117,(R u57 Z2948 57)⟩,⟨⟨Z681,Z3983,Z681,Z681⟩,Z1580,Z2259,Z3231⟩⟩,⟨⟨⟨Z177,Z3546,Z177,Z177⟩,⟨(R Z932 u81 81),Z4099,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1811,(R u64 (R u48 Z2447 48) 64)⟩,⟨⟨Z463,Z3773,Z463,Z463⟩,(R u85 Z1168 85),(R u101 Z1940 101),Z2826⟩,⟨⟨Z555,Z3920,Z555,Z555⟩,Z1381,Z2170,(R u57 Z3012 57)⟩,⟨⟨Z734,(R Z4019 u20 20),Z734,Z734⟩,Z1600,(R u37 Z2294 37),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z747,(R Z4024 u20 20),Z747,Z747⟩,(R u64 Z1610 64),(R u101 Z2311 101)⟩,⟨⟨Z183,Z3566,Z183,Z183⟩,⟨(R Z957 u20 20),Z4104,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1818,(R u57 Z2490 57)⟩,⟨⟨Z471,Z3782,Z471,Z471⟩,Z1182,(R u37 Z1961 37),(R u120 Z2840 120)⟩,⟨⟨Z560,Z3926,Z560,Z560⟩,(R Z1391 u92 92),Z2193,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z61,Z3359,Z61,Z61⟩,⟨Z782,Z4043,Z782,Z782⟩,(R u101 (R u65 Z1704 65) 101),(R u48 Z2344 48)⟩,⟨⟨(R Z296 u69 69),Z3615,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1036 u92 92),Z4126,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1844,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z496,Z3835,Z496,Z496⟩,(R u120 Z1227 120),Z2011,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z596,Z3945,Z596,Z596⟩,(R u21 Z1461 21),Z2222,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3439,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z809,Z4064,Z809,Z809⟩,Z1753,(R Z2381 u112 112)⟩,⟨⟨Z366,Z3666,Z366,Z366⟩,⟨(R u21 Z1079 21),Z4157,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u37 Z1879 37),Z2649⟩,⟨⟨Z516,Z3873,Z516,Z516⟩,Z1296,(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨(R Z644 u5 5),Z3966,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1553,Z2238,Z3192⟩⟩,⟨⟨⟨Z150,Z3505,Z150,Z150⟩,⟨(R Z906 u20 20),Z4082,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1787,Z2427⟩,⟨⟨Z429,Z3721,Z429,Z429⟩,(R u21 Z1140 21),(R u37 Z1913 37),(R u120 Z2790 120)⟩,⟨⟨Z541,Z3901,Z541,Z541⟩,Z1341,Z2142,(R u57 Z2953 57)⟩,⟨⟨Z697,Z3993,Z697,Z697⟩,Z1586,(R Z2270 u112 112),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z759,(R Z4029 u20 20),Z759,Z759⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2325⟩,⟨⟨Z188,Z3574,Z188,Z188⟩,⟨Z969,Z4111,Z969,Z969⟩,Z1822,Z2541⟩,⟨⟨Z475,Z3787,Z475,Z475⟩,Z1213,(R u37 Z1972 37),Z2850⟩,⟨⟨Z565,Z3930,Z565,Z565⟩,Z1398,Z2197,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u48 Z787 48),Z4049,(R u48 Z787 48),(R u48 Z787 48)⟩,Z1726,Z2348⟩,⟨⟨Z309,Z3641,Z309,Z309⟩,⟨(R (R Z1040 u92 92) u116 116),Z4132,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,Z1851,Z2604⟩,⟨⟨Z500,Z3858,Z500,Z500⟩,(R u57 Z1242 57),Z2024,(R u57 Z2918 57)⟩,⟨⟨Z609,Z3950,Z609,Z609⟩,(R u85 Z1493 85),Z2226,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z817,Z4068,Z817,Z817⟩,Z1758,(R u48 Z2387 48)⟩,⟨⟨Z397,Z3689,Z397,Z397⟩,⟨(R u21 Z1086 21),Z4161,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z520,Z3880,Z520,Z520⟩,Z1309,Z2086,(R u121 Z2940 121)⟩,⟨⟨Z651,Z3971,Z651,Z651⟩,Z1560,(R u48 Z2242 48),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z159,Z3521,Z159,Z159⟩,⟨Z923,Z4088,Z923,Z923⟩,Z1797,(R Z2432 u112 112)⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R u120 Z2794 120)⟩,⟨⟨Z545,Z3908,Z545,Z545⟩,Z1358,Z2158,Z2999⟩,⟨⟨Z712,Z4003,Z712,Z712⟩,Z1591,(R Z2275 u112 112),Z3263⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z772,Z4034,Z772,Z772⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u48 Z2333 48)⟩,⟨⟨Z264,Z3579,Z264,Z264⟩,⟨Z980,Z4116,Z980,Z980⟩,Z1828,Z2563⟩,⟨⟨Z479,Z3810,Z479,Z479⟩,Z1219,(R u101 Z1987 101),(R u120 Z2889 120)⟩,⟨⟨Z586,Z3935,Z586,Z586⟩,Z1407,Z2206,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3408,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u48 Z792 48),Z4053,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1730,Z2365⟩,⟨⟨Z333,Z3652,Z333,Z333⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4145,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1862,Z2618⟩,⟨⟨Z504,Z3863,Z504,Z504⟩,Z1256,(R u120 Z2043 120),(R u57 Z2923 57)⟩,⟨⟨(R Z615 u92 92),Z3955,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1507,(R u48 Z2230 48),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z827 u112 112),Z4073,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1765,(R u48 Z2392 48)⟩,⟨⟨Z404,Z3708,Z404,Z404⟩,(R u85 Z1109 85),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z525,Z3885,Z525,Z525⟩,Z1313,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨(R Z670 u69 69),Z3979,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1571,Z2253,(R u64 Z3214 64)⟩⟩,⟨⟨⟨Z174,Z3539,Z174,Z174⟩,⟨Z928,Z4092,Z928,Z928⟩,Z1801,(R u64 (R u48 Z2441 48) 64)⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,(R u85 Z1159 85),(R u101 Z1937 101),Z2806⟩,⟨⟨Z550,Z3917,Z550,Z550⟩,Z1365,(R Z2167 u122 122),(R u57 Z3003 57)⟩,⟨⟨(R Z722 u94 94),Z4015,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1597,(R u37 Z2285 37),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z778,Z4038,Z778,Z778⟩,(R u37 (R u1 Z1678 1) 37),(R u48 Z2340 48)⟩,⟨⟨Z288,Z3608,Z288,Z288⟩,⟨(R Z988 u81 81),Z4121,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1839,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z489,Z3823,Z489,Z489⟩,(R u120 Z1223 120),(R u101 Z1998 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z590,Z3940,Z590,Z590⟩,Z1447,Z2218,Z3076⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z804,Z4058,Z804,Z804⟩,Z1749,Z2375⟩,⟨⟨Z345,Z3658,Z345,Z345⟩,⟨(R u85 Z1066 85),Z4151,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R Z1868 u116 116),(R Z2643 u116 116)⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,(R u121 Z1274 121),(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨⟨Z619,Z3961,Z619,Z619⟩,Z1517,(R u48 Z2234 48),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4078,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1774,Z2421⟩,⟨⟨(R u1 Z411 1),Z3715,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1130 21),(R u37 Z1909 37),Z2753⟩,⟨⟨Z531,Z3892,Z531,Z531⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2138,(R u57 Z2949 57)⟩,⟨⟨Z687,Z3985,Z687,Z687⟩,Z1582,Z2263,Z3237⟩⟩,⟨⟨⟨Z179,Z3547,Z179,Z179⟩,⟨(R Z934 u81 81),Z4100,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1813,(R u64 (R u48 Z2451 48) 64)⟩,⟨⟨Z465,Z3775,Z465,Z465⟩,(R u85 Z1169 85),(R u101 Z1941 101),(R Z2830 u56 56)⟩,⟨⟨Z556,(R Z3922 u20 20),Z556,Z556⟩,Z1384,Z2183,(R u57 Z3013 57)⟩,⟨⟨Z736,(R Z4020 u20 20),Z736,Z736⟩,Z1603,(R u37 Z2296 37),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z748,(R Z4026 u20 20),Z748,Z748⟩,Z1627,(R u101 Z2316 101)⟩,⟨⟨Z184,Z3569,Z184,Z184⟩,⟨(R Z959 u20 20),Z4106,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1819,Z2511⟩,⟨⟨Z472,Z3783,Z472,Z472⟩,Z1190,(R u37 Z1962 37),(R u120 Z2841 120)⟩,⟨⟨Z561,Z3927,Z561,Z561⟩,(R Z1392 u92 92),Z2194,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z783,Z4044,Z783,Z783⟩,Z1712,(R u48 Z2345 48)⟩,⟨⟨(R Z298 u69 69),Z3620,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1037 u92 92) u116 116),Z4128,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,Z1845,Z2594⟩,⟨⟨Z497,Z3840,Z497,Z497⟩,(R u120 Z1228 120),(R u48 Z2016 48),(R u57 Z2914 57)⟩,⟨⟨Z598,Z3946,Z598,Z598⟩,(R u21 Z1467 21),Z2223,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3445,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z811,Z4065,Z811,Z811⟩,Z1754,Z2382⟩,⟨⟨Z375,Z3668,Z375,Z375⟩,⟨(R u21 Z1081 21),Z4158,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2650⟩,⟨⟨Z517,Z3874,Z517,Z517⟩,Z1299,(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z645,Z3968,Z645,Z645⟩,Z1554,Z2239,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z152,Z3506,Z152,Z152⟩,⟨Z920,Z4083,Z920,Z920⟩,Z1788,Z2428⟩,⟨⟨(R u65 Z434 65),Z3722,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1141 21),(R u37 Z1915 37),(R u120 Z2791 120)⟩,⟨⟨Z542,Z3902,Z542,Z542⟩,Z1346,Z2143,(R u57 Z2954 57)⟩,⟨⟨Z698,Z3995,Z698,Z698⟩,Z1587,(R Z2271 u112 112),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z760,(R Z4031 u20 20),Z760,Z760⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2329⟩,⟨⟨Z258,Z3575,Z258,Z258⟩,⟨Z970,Z4112,Z970,Z970⟩,Z1824,Z2551⟩,⟨⟨Z476,Z3789,Z476,Z476⟩,(R u120 Z1215 120),(R u37 Z1974 37),Z2851⟩,⟨⟨Z573,Z3932,Z573,Z573⟩,Z1400,Z2201,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z788,Z4050,Z788,Z788⟩,Z1727,Z2349⟩,⟨⟨(R Z323 u5 5),Z3644,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R (R Z1041 u92 92) u116 116),Z4141,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,Z1853,Z2610⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,(R u57 Z1245 57),(R u48 Z2026 48),(R u57 Z2920 57)⟩,⟨⟨(R Z612 u92 92),Z3951,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1496 u94 94),Z2227,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z820,Z4069,Z820,Z820⟩,Z1760,(R u48 Z2388 48)⟩,⟨⟨Z400,Z3696,Z400,Z400⟩,⟨(R u85 Z1103 85),Z4165,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z521,Z3881,Z521,Z521⟩,Z1310,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨(R Z665 u69 69),Z3973,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1565,Z2243,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3522,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z924,Z4089,Z924,Z924⟩,Z1798,(R Z2433 u112 112)⟩,⟨⟨(R u65 Z443 65),Z3758,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1154,(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨⟨Z546,Z3911,Z546,Z546⟩,Z1362,Z2161,(R u57 Z3000 57)⟩,⟨⟨(R Z718 u94 94),Z4006,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1592,Z2276,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3329,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z773,Z4035,Z773,Z773⟩,(R u37 (R u1 Z1666 1) 37),Z2335⟩,⟨⟨(R Z270 u5 5),Z3582,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z981,Z4117,Z981,Z981⟩,Z1830,Z2565⟩,⟨⟨Z480,Z3816,Z480,Z480⟩,Z1220,(R u101 Z1995 101),(R u120 Z2895 120)⟩,⟨⟨Z587,Z3937,Z587,Z587⟩,Z1410,Z2213,Z3050⟩⟩,⟨⟨⟨Z88,Z3410,Z88,Z88⟩,⟨(R u48 Z793 48),Z4054,(R u48 Z793 48),(R u48 Z793 48)⟩,Z1732,Z2372⟩,⟨⟨Z334,Z3653,Z334,Z334⟩,⟨(R u85 Z1060 85),Z4146,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z1865 u116 116),Z2639⟩,⟨⟨Z505,Z3864,Z505,Z505⟩,(R u121 Z1265 121),(R u120 Z2047 120),(R u57 Z2924 57)⟩,⟨⟨(R Z616 u92 92),Z3958,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1511,Z2231,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4074,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1770,Z2395⟩,⟨⟨Z405,Z3710,Z405,Z405⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z528,Z3886,Z528,Z528⟩,Z1314,(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z671,Z3980,Z671,Z671⟩,Z1572,Z2257,(R u64 Z3220 64)⟩⟩,⟨⟨⟨Z175,Z3540,Z175,Z175⟩,⟨Z929,Z4097,Z929,Z929⟩,Z1808,(R u64 (R u48 Z2443 48) 64)⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,(R u85 Z1166 85),(R u101 Z1938 101),Z2823⟩,⟨⟨Z551,Z3918,Z551,Z551⟩,Z1366,(R Z2168 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R Z723 u94 94),(R Z4017 u20 20),(R Z723 u94 94),(R Z723 u94 94)⟩,Z1598,(R u37 Z2287 37),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3341,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z779,Z4039,Z779,Z779⟩,(R u101 (R u65 Z1692 65) 101),(R u48 Z2341 48)⟩,⟨⟨Z289,Z3610,Z289,Z289⟩,⟨Z1016,Z4122,Z1016,Z1016⟩,Z1840,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z491,Z3825,Z491,Z491⟩,(R u120 Z1224 120),(R u101 Z1999 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z591,Z3941,Z591,Z591⟩,(R u21 Z1449 21),Z2219,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z805,Z4059,Z805,Z805⟩,Z1750,(R Z2377 u112 112)⟩,⟨⟨(R Z349 u69 69),Z3661,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z4152,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R Z1869 u116 116),(R Z2644 u116 116)⟩,⟨⟨Z512,Z3870,Z512,Z512⟩,(R u121 Z1277 121),(R Z2059 u112 112),(R u57 Z2928 57)⟩,⟨⟨Z621,(R Z3963 u20 20),Z621,Z621⟩,Z1518,(R u48 Z2235 48),Z3158⟩⟩,⟨⟨⟨Z139,Z3489,Z139,Z139⟩,⟨Z883,Z4079,Z883,Z883⟩,Z1775,Z2424⟩,⟨⟨(R u1 Z417 1),Z3716,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1131 21),(R u37 Z1910 37),Z2770⟩,⟨⟨Z532,Z3896,Z532,Z532⟩,(R (R Z1338 u92 92) u122 122),Z2139,(R u57 Z2950 57)⟩,⟨⟨Z692,Z3987,Z692,Z692⟩,Z1583,Z2264,Z3251⟩⟩,⟨⟨⟨Z180,Z3559,Z180,Z180⟩,⟨Z936,Z4101,Z936,Z936⟩,Z1814,(R u64 (R u48 Z2454 48) 64)⟩,⟨⟨Z466,Z3776,Z466,Z466⟩,(R u85 Z1170 85),Z1958,(R u120 Z2837 120)⟩,⟨⟨Z557,Z3923,Z557,Z557⟩,(R Z1388 u92 92),Z2188,(R u57 Z3014 57)⟩,⟨⟨Z737,(R Z4021 u20 20),Z737,Z737⟩,Z1605,Z2299,(R u64 (R u48 Z3280 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z749,(R Z4027 u20 20),Z749,Z749⟩,Z1640,(R u101 Z2317 101)⟩,⟨⟨Z186,Z3570,Z186,Z186⟩,⟨Z967,Z4107,Z967,Z967⟩,Z1820,(R u121 Z2516 121)⟩,⟨⟨Z473,Z3784,Z473,Z473⟩,(R (R Z1204 u20 20) u56 56),(R u37 Z1969 37),(R u120 Z2842 120)⟩,⟨⟨Z563,Z3928,Z563,Z563⟩,Z1395,Z2195,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u48 Z784 48),Z4047,(R u48 Z784 48),(R u48 Z784 48)⟩,Z1723,Z2346⟩,⟨⟨Z305,Z3632,Z305,Z305⟩,⟨(R Z1038 u116 116),Z4130,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1848,Z2598⟩,⟨⟨Z498,Z3841,Z498,Z498⟩,Z1235,(R u48 Z2020 48),(R u57 Z2916 57)⟩,⟨⟨Z602,Z3948,Z602,Z602⟩,(R u85 Z1484 85),(R u48 Z2224 48),Z3105⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3446,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z814,Z4066,Z814,Z814⟩,Z1755,(R u48 Z2383 48)⟩,⟨⟨Z378,Z3670,Z378,Z378⟩,⟨(R u21 Z1083 21),Z4159,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1889 101),Z2655⟩,⟨⟨Z518,Z3875,Z518,Z518⟩,Z1302,(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z647,Z3969,Z647,Z647⟩,Z1558,(R u48 Z2240 48),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨Z154,Z3517,Z154,Z154⟩,⟨Z921,Z4084,Z921,Z921⟩,Z1791,(R Z2430 u112 112)⟩,⟨⟨(R u65 Z437 65),Z3724,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),Z1931,(R u120 Z2792 120)⟩,⟨⟨Z543,Z3903,Z543,Z543⟩,Z1349,Z2154,(R u57 Z2955 57)⟩,⟨⟨Z701,Z3997,Z701,Z701⟩,Z1588,(R Z2272 u112 112),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3325,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z767,(R Z4032 u20 20),Z767,Z767⟩,(R (R Z1656 u94 94) u128 128),(R u48 Z2330 48)⟩,⟨⟨Z261,Z3577,Z261,Z261⟩,⟨Z971,Z4113,Z971,Z971⟩,Z1825,Z2557⟩,⟨⟨Z477,Z3791,Z477,Z477⟩,Z1216,(R u101 Z1985 101),Z2858⟩,⟨⟨Z577,Z3933,Z577,Z577⟩,Z1404,Z2203,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z789,Z4051,Z789,Z789⟩,Z1728,Z2361⟩,⟨⟨(R Z326 u5 5),Z3645,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1046 21),Z4142,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1855,Z2615⟩,⟨⟨Z502,Z3861,Z502,Z502⟩,(R u57 Z1248 57),(R u48 Z2029 48),(R u57 Z2921 57)⟩,⟨⟨Z613,Z3953,Z613,Z613⟩,Z1501,(R u48 Z2228 48),Z3129⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z825 u112 112),Z4071,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1761,(R u48 Z2389 48)⟩,⟨⟨Z402,Z3703,Z402,Z402⟩,⟨(R u85 Z1106 85),Z4166,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,Z1311,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨(R Z666 u69 69),Z3974,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1566,Z2251,Z3211⟩⟩,⟨⟨⟨Z172,Z3524,Z172,Z172⟩,⟨Z925,Z4090,Z925,Z925⟩,Z1799,(R u64 (R u48 Z2438 48) 64)⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1156 85),(R u101 Z1935 101),Z2797⟩,⟨⟨Z547,Z3915,Z547,Z547⟩,Z1363,(R Z2164 u122 122),(R u57 Z3001 57)⟩,⟨⟨Z719,Z4011,Z719,Z719⟩,Z1595,(R u37 Z2278 37),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3331,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z775,Z4036,Z775,Z775⟩,(R u37 (R u1 Z1672 1) 37),Z2336⟩,⟨⟨Z284,Z3602,Z284,Z284⟩,⟨(R Z984 u81 81),Z4118,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1831,Z2567⟩,⟨⟨Z486,Z3820,Z486,Z486⟩,(R u120 Z1221 120),(R u101 Z1996 101),(R u120 Z2901 120)⟩,⟨⟨Z588,Z3938,Z588,Z588⟩,Z1413,Z2214,Z3052⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u48 Z795 48),Z4055,(R u48 Z795 48),(R u48 Z795 48)⟩,Z1734,Z2373⟩,⟨⟨Z335,Z3654,Z335,Z335⟩,⟨(R u85 Z1062 85),Z4147,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1866,(R Z2641 u116 116)⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,(R u121 Z1268 121),(R u120 Z2049 120),(R u57 Z2925 57)⟩,⟨⟨(R Z617 u92 92),Z3959,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1512,Z2232,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4076,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1771,Z2401⟩,⟨⟨Z406,Z3712,Z406,Z406⟩,(R Z1128 u94 94),Z1905,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z529,Z3887,Z529,Z529⟩,Z1322,(R u121 Z2109 121),(R u57 Z2947 57)⟩,⟨⟨Z678,(R Z3981 u20 20),Z678,Z678⟩,Z1577,Z2258,(R u64 Z3221 64)⟩⟩,⟨⟨⟨Z176,Z3545,Z176,Z176⟩,⟨(R Z930 u81 81),Z4098,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1809,(R u64 (R u48 Z2445 48) 64)⟩,⟨⟨Z462,Z3764,Z462,Z462⟩,(R u85 Z1167 85),(R u101 Z1939 101),Z2824⟩,⟨⟨Z554,Z3919,Z554,Z554⟩,Z1367,(R Z2169 u122 122),(R u57 Z3011 57)⟩,⟨⟨Z724,(R Z4018 u20 20),Z724,Z724⟩,Z1599,(R u37 Z2291 37),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3349,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z780,Z4040,Z780,Z780⟩,(R u101 (R u65 Z1698 65) 101),(R u48 Z2342 48)⟩,⟨⟨Z290,Z3613,Z290,Z290⟩,⟨Z1018,Z4123,Z1018,Z1018⟩,Z1842,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z492,Z3830,Z492,Z492⟩,Z1225,(R u101 Z2000 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z592,(R Z3943 u20 20),Z592,Z592⟩,(R u21 Z1452 21),Z2220,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z806,Z4062,Z806,Z806⟩,Z1751,(R Z2378 u112 112)⟩,⟨⟨(R Z350 u69 69),Z3663,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1076,Z4153,Z1076,Z1076⟩,(R Z1870 u116 116),(R Z2645 u116 116)⟩,⟨⟨Z513,Z3871,Z513,Z513⟩,(R u121 Z1280 121),Z2064,(R u57 Z2929 57)⟩,⟨⟨Z622,Z3964,Z622,Z622⟩,Z1519,(R u48 Z2236 48),(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z901,Z4080,Z901,Z901⟩,Z1782,Z2425⟩,⟨⟨(R u1 Z421 1),Z3718,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1132 21),(R u37 Z1911 37),Z2771⟩,⟨⟨Z538,Z3897,Z538,Z538⟩,(R (R Z1339 u94 94) u122 122),Z2140,(R u57 Z2951 57)⟩,⟨⟨Z693,Z3989,Z693,Z693⟩,Z1584,Z2265,Z3257⟩⟩,⟨⟨⟨Z181,Z3563,Z181,Z181⟩,⟨Z954,Z4102,Z954,Z954⟩,Z1815,(R u48 Z2457 48)⟩,⟨⟨Z469,Z3778,Z469,Z469⟩,(R u85 Z1171 85),(R u37 Z1959 37),(R u120 Z2838 120)⟩,⟨⟨Z558,Z3924,Z558,Z558⟩,(R Z1389 u92 92),Z2191,(R u57 Z3015 57)⟩,⟨⟨Z743,(R Z4022 u20 20),Z743,Z743⟩,Z1606,(R u101 Z2304 101),(R u64 (R u48 Z3283 48) 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
