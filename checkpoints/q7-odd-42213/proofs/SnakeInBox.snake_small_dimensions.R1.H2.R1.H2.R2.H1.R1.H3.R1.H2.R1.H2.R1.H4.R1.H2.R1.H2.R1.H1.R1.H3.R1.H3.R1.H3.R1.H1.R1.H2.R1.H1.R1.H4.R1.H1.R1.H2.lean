import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3522861) (lf 548871) (lf 548871)) (node (lf 99517145063557) (lf 12885778496) (lf 99517145063557) (lf 99517145063557)) (lf 869299194305052832) (lf 1013431976714698912)) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (lf 4228259887) (lf 1679437) (lf 69826438291535)) (node (node (lf 47830433718279) (lf 86871619387416) (lf 47830433718279) (lf 47830433718279)) (lf 103915996995749) (lf 15101206673) (lf 8523800679)) (node (node (lf 8191075032088930599054) (lf 15033172003) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905971885) (lf 139103053766813) (lf 141304359002305))) (node (node (node (lf 1122437) (lf 3277117) (lf 1122437) (lf 1122437)) (node (lf 127004935774343) (lf 16107724912) (lf 127004935774343) (lf 127004935774343)) (lf 1459208065340948484) (lf 129757741613220)) (node (node (lf 927828394321764486) (lf 3441009) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040452239) (lf 13758931085) (lf 1974385)) (node (node (lf 118208171532435) (lf 16644243480) (lf 118208171532435) (lf 118208171532435)) (lf 135802505322663) (lf 1761367) (lf 17181909238)) (node (node (lf 18143888220177) (lf 12080971828) (lf 18143888220177) (lf 18143888220177)) (lf 34638576148511) (lf 69825498701911) (lf 141303419248833))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 385069) (lf 125359358771296) (lf 385069) (lf 385069)) (lf 15503843527) (lf 909419)) (node (node (lf 10109185075051814371347) (lf 3416479) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 106114751766697) (lf 16040730831) (lf 9445818464107209818288)) (node (node (lf 1269787) (lf 16644276252) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 9076798001593970114710) (lf 9372081034554964132026)) (node (node (lf 123705863954585) (lf 105565196386356) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117023) (lf 140202833862871) (lf 3522821))) (node (node (node (lf 92919001325703) (lf 3178841) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094009381) (lf 16644882534) (lf 4094009381) (lf 4094009381)) (lf 13960249480) (lf 132507057823949)) (node (node (lf 12147957893) (lf 11275468816) (lf 12147957893) (lf 12147957893)) (lf 12282405043) (lf 62128917192721) (lf 111830139851395718072385586)) (node (node (lf 51131384602653) (lf 138549069316126) (lf 51131384602653) (lf 51131384602653)) (lf 33538661785629) (lf 53332555816989) (lf 2089087)) (node (node (lf 303139) (lf 117659958689846) (lf 303139) (lf 303139)) (lf 35738222010417) (lf 9371950412022486253726) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 138551351017536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1153027620096835744) (lf 1153045214430625952)) (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 6241755205) (lf 132507192058031)) (node (node (lf 47832447049751) (lf 98966247473176) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 1728595) (lf 7986798647)) (node (node (lf 8191210140077751713934) (lf 15435874339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298023808194401632412) (lf 139103322218701) (lf 141304358904033))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 16913031292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1876165) (lf 108203214782563847118798918)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 8707854109071898083468) (lf 13577312605488510992432)) (node (node (lf 118209782210711) (lf 10469269532) (lf 118209782210711) (lf 118209782210711)) (lf 1107986125593821334) (lf 6376054807) (lf 2097401)) (node (node (lf 53328528777233) (lf 1597608) (lf 53328528777233) (lf 53328528777233)) (lf 69823216672799) (lf 69825498701855) (lf 9482761497348356702400))) (node (node (node (lf 13355835527) (lf 3244363) (lf 13355835527) (lf 13355835527)) (node (lf 1532077) (lf 131956428636256) (lf 1532077) (lf 1532077)) (lf 15503777927) (lf 1958123)) (node (node (lf 1728659) (lf 3539325) (lf 1728659) (lf 1728659)) (lf 132504104607917) (lf 13893165199) (lf 1007733)) (node (node (lf 10404224882845128286226) (lf 10940039198) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222026805) (lf 6376104027) (lf 14020088513050675216444)) (node (node (lf 123705863938201) (lf 123157382692916) (lf 123705863938201) (lf 123705863938201)) (lf 105015642808479) (lf 140202833862815) (lf 3227913))) (node (node (node (lf 9731907717) (lf 3490139) (lf 9731907717) (lf 9731907717)) (node (lf 12685025453) (lf 2031723) (lf 12685025453) (lf 12685025453)) (lf 745539) (lf 132507057627309)) (node (node (lf 1286277) (lf 9664225296) (lf 1286277) (lf 1286277)) (lf 12282388627) (lf 16174948559) (lf 2023603)) (node (node (lf 12684894365) (lf 12080021539) (lf 12684894365) (lf 12684894365)) (lf 95509714830349899919622172) (lf 68725987057693) (lf 14093884496544365527102)) (node (node (lf 1351843) (lf 12214689846) (lf 1351843) (lf 1351843)) (lf 11806208975238779568176) (lf 6510321745) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 15033172035) (lf 56628540203047) (lf 56628540203047)) (lf 680003) (lf 1876069)) (node (node (lf 17043571204103) (lf 3408231) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 7315496973) (lf 140203773452495)) (node (node (lf 118207768879251) (lf 13087473688) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 1794259) (lf 16712130775)) (node (node (lf 35736342749213) (lf 16107044899) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244511) (lf 14832738461) (lf 141304224751841))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 125358687682646) (lf 97318121824393) (lf 97318121824393)) (lf 15369543813) (lf 1108016365720846534)) (node (node (lf 97317584773257) (lf 3506547) (lf 97317584773257) (lf 97317584773257)) (lf 62126769446929) (lf 7449747535) (lf 132507192107217)) (node (node (lf 7896026205551489900690) (lf 105563585773596) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 31339772813337) (lf 135804653068487) (lf 8389615675)) (node (node (lf 53330676293657) (lf 15436415078) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 52232641437727) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1925295) (lf 126459138850916) (lf 1925295) (lf 1925295)) (lf 8486466157489704943750) (lf 68727060930661)) (node (node (lf 12147957907) (lf 3441023) (lf 12147957907) (lf 12147957907)) (lf 8855234388183685070992) (lf 8781650092566125265038) (lf 974931)) (node (node (lf 102815008792731) (lf 105563719991326) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 104576584825608357357961242) (lf 141304224653533)) (node (node (lf 123705863905425) (lf 15772057652) (lf 123705863905425) (lf 123705863905425)) (lf 7084410014100092207262) (lf 140202699579599) (lf 3408153))) (node (node (node (lf 92919001391241) (lf 3293533) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611185293) (lf 17047576702) (lf 11611185293) (lf 11611185293)) (lf 1794253) (lf 9298240007368015970476)) (node (node (lf 1237015) (lf 125353990062096) (lf 1237015) (lf 1237015)) (lf 31339638579237) (lf 132505178595473) (lf 1859795)) (node (node (lf 34636696870935) (lf 12885426211) (lf 34636696870935) (lf 34636696870935)) (lf 139100906021045) (lf 12839492374438441861148) (lf 9445881521099734106302)) (node (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 141302345490653) (lf 3227943)))) (node (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 15436636262) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 130307497435301)) (node (node (lf 87420906365063) (lf 3539303) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 15906513101) (lf 9372026984762366017710)) (node (node (lf 100615582834823) (lf 126454038577176) (lf 100615582834823) (lf 100615582834823)) (lf 93696104703966975552176150) (lf 14698569875) (lf 17114783927)) (node (node (lf 53328528793625) (lf 16912449571) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956087) (lf 1826911) (lf 141304224555201))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 792726454291169416) (lf 131955757547606) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630687883271) (lf 1108016365720617126)) (node (node (lf 7674638247921714299016) (lf 3187075) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 7449862223) (lf 141303419117745)) (node (node (lf 2214797335) (lf 125354795368476) (lf 2214797335) (lf 2214797335)) (lf 4094124083) (lf 999917328870719638) (lf 16980599003)) (node (node (lf 106113677910173) (lf 2031784) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 1188959098322862084) (lf 3408215) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288703013) (lf 138553766936676) (lf 3288703013) (lf 3288703013)) (lf 13960265924) (lf 68727060930605)) (node (node (lf 1482899) (lf 83572547584016) (lf 1482899) (lf 1482899)) (lf 3959857203) (lf 62127843434513) (lf 1007667)) (node (node (lf 981871590655615122) (lf 123155906297886) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311925) (lf 14698569883) (lf 1153060609606910140)) (node (node (lf 8264866511433774596240) (lf 139650057355316) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1581121) (lf 8265145767599913156766) (lf 3277083))) (node (node (node (lf 6198790635083801870468) (lf 3375457) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218125) (lf 16913465468) (lf 15906218125) (lf 15906218125)) (lf 1925327) (lf 62129856897103)) (node (node (lf 17044108140551) (lf 16644177936) (lf 17044108140551) (lf 17044108140551)) (lf 11363716799950966136882) (lf 132506252353741) (lf 8389566565)) (node (node (lf 88521357582479) (lf 1335363) (lf 88521357582479) (lf 88521357582479)) (lf 139101174472885) (lf 139103322218715) (lf 9408965512754617893054)) (node (node (lf 10773132750418740527108) (lf 117660629778496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115557105825) (lf 123709890896033) (lf 3244331))))) (node (node (node (node (node (lf 548883) (lf 3457327) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 15772155968) (lf 125906229469349) (lf 125906229469349)) (lf 1153027620231151792) (lf 1153045214564941984)) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 5436448837) (lf 69826438291503)) (node (node (lf 47832447000599) (lf 10200834072) (lf 47832447000599) (lf 47832447000599)) (lf 12685058227) (lf 16174948497) (lf 8523800663)) (node (node (lf 8191210140627843104918) (lf 15033720928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 15101305037) (lf 141304358969585))) (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 2031683) (lf 100617059360903) (lf 100617059360903)) (lf 1679557) (lf 1892455)) (node (node (lf 927837190414786694) (lf 3457393) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 15906611405) (lf 62129856946225)) (node (node (lf 118209782145171) (lf 138548666662936) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 6376054867) (lf 17181909238)) (node (node (lf 35736342732825) (lf 12215189558) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705591) (lf 53332690001951) (lf 9482770506747171700928))) (node (node (node (lf 13355786375) (lf 3293511) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380318609442) (lf 126458870415456) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 13893165191) (lf 876643)) (node (node (lf 1237139) (lf 3441021) (lf 1237139) (lf 1237139)) (lf 97318390276241) (lf 14027448463) (lf 1153054011731607728)) (node (node (lf 17044376608787) (lf 138548935098396) (lf 17044376608787) (lf 17044376608787)) (lf 12819325083) (lf 6510272537) (lf 2072701)) (node (node (lf 123705863954577) (lf 12080144436) (lf 123705863954577) (lf 123705863954577)) (lf 105015911309471) (lf 123710025162911) (lf 3547567))) (node (node (node (lf 10268778631) (lf 3293529) (lf 10268778631) (lf 10268778631)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 647245) (lf 132507057823917)) (node (node (lf 1253509) (lf 98965710602256) (lf 1253509) (lf 1253509)) (lf 12550840499) (lf 12396644407632502292496) (lf 2056439)) (node (node (lf 10478020867438799962124) (lf 139648580960286) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 68723570810925) (lf 68725718605853) (lf 14093884496544902529118)) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (lf 35738221944865) (lf 1843297) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 139650862661696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 6913040483)) (node (node (lf 918820095555379332) (lf 3457381) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243471) (lf 7315497029) (lf 140203907735759)) (node (node (lf 47832446984199) (lf 100065759117336) (lf 47832446984199) (lf 47832446984199)) (lf 34638441930791) (lf 6107619411) (lf 7986667575)) (node (node (lf 1318945) (lf 15436374118) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 123709890863261) (lf 141304358904001))) (node (node (node (lf 1351813) (lf 3408193) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 17046683715) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613957) (lf 108203214782563847118798886)) (node (node (lf 26939175854089) (lf 3391859) (lf 26939175854089) (lf 26939175854089)) (lf 35737416605713) (lf 1695823) (lf 13577312605488510795824)) (node (node (lf 118209782145159) (lf 11275567132) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220062870) (lf 5839052823) (lf 2056315)) (node (node (lf 53330676293661) (lf 14362673238) (lf 53330676293661) (lf 53330676293661)) (lf 69823216607263) (lf 69825364451415) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3260747) (lf 11208417415) (lf 11208417415)) (node (lf 1925293) (lf 16644833376) (lf 1925293) (lf 1925293)) (lf 127008023109831) (lf 1925347)) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 16040845519) (lf 958547)) (node (node (lf 10404369013426366930962) (lf 11275583518) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738222026781) (lf 6241869907) (lf 14020088513050138345532)) (node (node (lf 123705863938193) (lf 125356405981236) (lf 123705863938193) (lf 123705863938193)) (lf 140200551833775) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 92919001325701) (lf 3178845) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686285) (lf 2031851) (lf 11879686285) (lf 11879686285)) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 1482909) (lf 13087408144) (lf 1482909) (lf 1482909)) (lf 6863008549520194945170) (lf 14027448465) (lf 2056419)) (node (node (lf 14832345229) (lf 12080930868) (lf 14832345229) (lf 14832345229)) (lf 106115557187765) (lf 68725718491165) (lf 14093884494345342271550)) (node (node (lf 1368227) (lf 15772074038) (lf 1368227) (lf 1368227)) (lf 11806208975238779568160) (lf 6510321697) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 56628540137479) (lf 15033983072) (lf 56628540137479) (lf 56628540137479)) (lf 811075) (lf 107598678076773038304280644)) (node (node (lf 25840603766799) (lf 3424615) (lf 25840603766799) (lf 25840603766799)) (lf 12819243183) (lf 100344827939109294114897932) (lf 140203773452463)) (node (node (lf 87421443301511) (lf 117657945423896) (lf 87421443301511) (lf 87421443301511)) (lf 93694038668630720082395158) (lf 1728659) (lf 16712130743)) (node (node (lf 53328528793629) (lf 16107462768) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956091) (lf 16980353181) (lf 141304224751809))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 126458199326806) (lf 97318121808009) (lf 97318121808009)) (lf 1630279) (lf 1108016365720846502)) (node (node (lf 114910844690577) (lf 3539315) (lf 114910844690577) (lf 114910844690577)) (lf 11215908654132681342992) (lf 5436465167) (lf 141303419347153)) (node (node (lf 7896026205551489900678) (lf 10469531676) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558553) (lf 122609976533143) (lf 8523833435)) (node (node (lf 53330676293649) (lf 1376363) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405471) (lf 69825364418591) (lf 3252619))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 1532067) (lf 15772450916) (lf 1532067) (lf 1532067)) (lf 14027382981) (lf 62129722662989)) (node (node (lf 1253523) (lf 3473791) (lf 1253523) (lf 1253523)) (lf 8855301943827497320592) (lf 1712209) (lf 974899)) (node (node (lf 120407194837147) (lf 10603749406) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860061) (lf 14967087323) (lf 141304224653501)) (node (node (lf 123708011454617) (lf 131953475846196) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751548590) (lf 122609976598687) (lf 3424537))) (node (node (node (lf 10268844169) (lf 3342685) (lf 10268844169) (lf 10268844169)) (node (lf 15906218149) (lf 16644964464) (lf 15906218149) (lf 15906218149)) (lf 1925325) (lf 9298226494919463764140)) (node (node (lf 17044108140563) (lf 126453501706256) (lf 17044108140563) (lf 17044108140563)) (lf 33538661834789) (lf 15101206733) (lf 1859763)) (node (node (lf 86441664369572614550798358) (lf 12886237248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 12839492372788972978204) (lf 9445881521099733975230)) (node (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 141302345490641) (lf 3309863)))) (node (node (node (node (lf 872488965) (lf 3473719) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 876611) (lf 96218610196615) (lf 96218610196615)) (lf 1859779) (lf 129757741859012)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 14027432077) (lf 8855513644349823500462)) (node (node (lf 118207768879239) (lf 10201423896) (lf 118207768879239) (lf 118207768879239)) (lf 93696104730989123407757334) (lf 1728709) (lf 16577781975)) (node (node (lf 35736342749201) (lf 16912769148) (lf 35736342749201) (lf 35736342749201)) (lf 35738356146207) (lf 53332690034775) (lf 141303956250849))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 92919873962120) (lf 16644751446) (lf 92919873962120) (lf 92919873962120)) (lf 12027664488512300269574) (lf 9076870067985174806694)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 7449731087) (lf 1153054011731837136)) (node (node (lf 10330428900450345598984) (lf 126454307012636) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4228341787) (lf 1108007568553951382) (lf 16980598971)) (node (node (lf 123705863954589) (lf 16912810108) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117047) (lf 140202833862875) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094042157) (lf 139653278580836) (lf 4094042157) (lf 4094042157)) (lf 114362498449544) (lf 68726792429645)) (node (node (lf 10537345157) (lf 85771570872336) (lf 10537345157) (lf 10537345157)) (lf 3557187603) (lf 62128917192781) (lf 811091)) (node (node (lf 981886983818403986) (lf 126454441230366) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221912093) (lf 9224371956933029675162) (lf 1153060609606779068)) (node (node (lf 8265006124671624773784) (lf 105565330604086) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356260921) (lf 9371954918371161194654) (lf 3293467))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 17047683198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1794243) (lf 62129856897071)) (node (node (lf 30238650343447) (lf 138548129792016) (lf 30238650343447) (lf 30238650343447)) (lf 11363716797751741530148) (lf 123709085556881) (lf 8389566517)) (node (node (lf 122606352326807) (lf 1597603) (lf 122606352326807) (lf 122606352326807)) (lf 106115557073053) (lf 123709890977949) (lf 141304359002361)) (node (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728433) (lf 141302345474209) (lf 3260715))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130181) (lf 131954281152576) (lf 125905424130181) (lf 125905424130181)) (lf 1153027620231151776) (lf 9445746397716005126304)) (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 6241787981) (lf 140203907735783)) (node (node (lf 47830836371475) (lf 10939990040) (lf 47830836371475) (lf 47830836371475)) (lf 12685058213) (lf 132506252353681) (lf 8523800631)) (node (node (lf 8191210140627843104910) (lf 15301640227) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100905906333) (lf 16980386013) (lf 141304358969569))) (node (node (node (lf 13221568645) (lf 3309887) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 2031811) (lf 127005875364007) (lf 127005875364007)) (lf 15369609413) (lf 57731273252903)) (node (node (lf 927837191354318991) (lf 3482023) (lf 927837191354318991) (lf 927837191354318991)) (lf 1450033) (lf 14832738445) (lf 62129722499121)) (node (node (lf 100615985488007) (lf 139648178307096) (lf 100615985488007) (lf 100615985488007)) (lf 1107989974220161190) (lf 5839151175) (lf 17181909238)) (node (node (lf 53328528777241) (lf 12886278208) (lf 53328528777241) (lf 53328528777241)) (lf 34638307647519) (lf 69825498701903) (lf 9482770506746634698944))) (node (node (node (lf 10134610055) (lf 3162443) (lf 10134610055) (lf 10134610055)) (node (lf 1433773) (lf 15033262176) (lf 1433773) (lf 1433773)) (lf 15503909063) (lf 1007723)) (node (node (lf 1269907) (lf 3473789) (lf 1269907) (lf 1269907)) (lf 132503030833321) (lf 14966972615) (lf 1153054011597390000)) (node (node (lf 32437673631771) (lf 139648446742556) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029082) (lf 23086235734) (lf 14020088513050675347548)) (node (node (lf 123708011454623) (lf 13087703092) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866551) (lf 140202833862863) (lf 3383707))) (node (node (node (lf 11342520455) (lf 3359067) (lf 11342520455) (lf 11342520455)) (node (lf 90673421238059478307602444) (lf 139653412798566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 745549) (lf 139104396091597)) (node (node (lf 1482905) (lf 100065222246416) (lf 1482905) (lf 1482905)) (lf 12148170899) (lf 12396716465226540220432) (lf 2023651)) (node (node (lf 10478164998020239958042) (lf 1376291) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 68723570810909) (lf 68725987057741) (lf 14093884496544902529086)) (node (node (lf 417827) (lf 125356540198966) (lf 417827) (lf 417827)) (lf 35737953509409) (lf 6510338141) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 14362001475) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 565315) (lf 15504023779)) (node (node (lf 918828892453707908) (lf 3539301) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 5167947789) (lf 140203907735727)) (node (node (lf 87421443301523) (lf 105563317338136) (lf 87421443301523) (lf 87421443301523)) (lf 31339772698647) (lf 5839151123) (lf 17114800375)) (node (node (lf 18144022470681) (lf 1335403) (lf 18144022470681) (lf 18144022470681)) (lf 1564735) (lf 139103322218653) (lf 141304358772929))) (node (node (node (lf 1613957) (lf 3440961) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 17047249022) (lf 97318121824421) (lf 97318121824421)) (lf 15369543813) (lf 108203214755541699262988326)) (node (node (lf 44533509398543) (lf 3424627) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446957) (lf 5436465223) (lf 13577312605488242360368)) (node (node (lf 6715326495144419672198) (lf 98966515908636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 52232641470535) (lf 8523849851)) (node (node (lf 35736342700049) (lf 15033761888) (lf 35736342700049) (lf 35736342700049)) (lf 96111964126363120197550110) (lf 52232909938719) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3293515) (lf 13355901063) (lf 13355901063)) (node (lf 1433763) (lf 138553498501216) (lf 1433763) (lf 1433763)) (lf 127007486173319) (lf 2056427)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (lf 132504104607913) (lf 14966972559) (lf 958515)) (node (node (lf 10404369013426501148690) (lf 98966650126366) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311931) (lf 6376087579) (lf 14020088509751603462204)) (node (node (lf 123708011454621) (lf 126455917625396) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833759) (lf 122610245099679) (lf 3490067))) (node (node (node (lf 10268778629) (lf 3195229) (lf 10268778629) (lf 10268778629)) (node (lf 15906250925) (lf 16913358972) (lf 15906250925) (lf 15906250925)) (lf 1695949) (lf 139104127590573)) (node (node (lf 1482885) (lf 117657408552976) (lf 1482885) (lf 1482885)) (lf 1482805) (lf 132506252353743) (lf 2056403)) (node (node (lf 8117414157133615939724) (lf 12214255651) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 12839492374438441861196) (lf 140203773386943)) (node (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (lf 11806208975238779502624) (lf 6510223393) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 15301640259) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1614019) (lf 107598678076773038304280612)) (node (node (lf 43432789811215) (lf 3457383) (lf 43432789811215) (lf 43432789811215)) (lf 16040468655) (lf 14027432133) (lf 140203773255855)) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730989123407855654) (lf 14698602707) (lf 17114783975)) (node (node (lf 18144022437905) (lf 2031651) (lf 18144022437905) (lf 18144022437905)) (lf 35738356211759) (lf 139103053652125) (lf 141304224686305))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 792726454291169416) (lf 14362173526) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630687948871) (lf 1071983720075411622)) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11216124826914795126800) (lf 7449731143) (lf 141303419347121)) (node (node (lf 7896026205551422750854) (lf 117658213859356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953542169) (lf 135804653068439) (lf 8523833403)) (node (node (lf 88521357631641) (lf 1925288) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117051) (lf 69825364353055) (lf 3293443))) (node (node (node (lf 13745036271623) (lf 3211601) (lf 13745036271623) (lf 13745036271623)) (node (lf 1925307) (lf 131956697071716) (lf 1925307) (lf 1925307)) (lf 13356277897) (lf 62129722662957)) (node (node (lf 12147990675) (lf 3506559) (lf 12147990675) (lf 12147990675)) (lf 1466419) (lf 62128917192783) (lf 1007715)) (node (node (lf 120407060603027) (lf 13087522846) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977645) (lf 14832853147) (lf 139104127525053)) (node (node (lf 123708011454609) (lf 16644472884) (lf 123708011454609) (lf 123708011454609)) (lf 9371810785588751483038) (lf 140202699579551) (lf 3490073))) (node (node (node (lf 11342585993) (lf 3211615) (lf 11342585993) (lf 11342585993)) (node (lf 12684992653) (lf 138554572243056) (lf 12684992653) (lf 12684992653)) (lf 1695939) (lf 1957999)) (node (node (lf 30238247673875) (lf 15771762704) (lf 30238247673875) (lf 30238247673875)) (lf 11363464596172608782372) (lf 16174948557) (lf 1728691)) (node (node (lf 86441664369572614550765582) (lf 548899) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557138605) (lf 12839492374438441746460) (lf 9445881521099197104318)) (node (node (lf 55528357404677) (lf 12885450816) (lf 55528357404677) (lf 55528357404677)) (lf 106115691323553) (lf 141302345490593) (lf 3162411)))) (node (node (node (node (lf 4630814725) (lf 3506487) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 1925187) (lf 100616656707719) (lf 100616656707719)) (lf 1613893) (lf 129757741858980)) (node (node (lf 96217938911367) (lf 3375473) (lf 96217938911367) (lf 96217938911367)) (lf 12819226767) (lf 14832738501) (lf 9372026984762365821102)) (node (node (lf 118209782161559) (lf 15771828248) (lf 118209782161559) (lf 118209782161559)) (lf 93696104730988573316399126) (lf 1810629) (lf 16577781943)) (node (node (lf 53328528793617) (lf 17046683683) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956079) (lf 69825498701915) (lf 141303956250817))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 96768366002312) (lf 138552827412566) (lf 96768366002312) (lf 96768366002312)) (lf 12027736546106338197510) (lf 62129454243941)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 14027448519) (lf 1153054011731837104)) (node (node (lf 10805780631) (lf 15771861020) (lf 10805780631) (lf 10805780631)) (lf 8254873627) (lf 1108003719927611542) (lf 17114816731)) (node (node (lf 88521357598865) (lf 17047027838) (lf 88521357598865) (lf 88521357598865)) (lf 106115691307167) (lf 123710025195679) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288702989) (lf 15772467302) (lf 3288702989) (lf 3288702989)) (lf 13289160840) (lf 68726792429613)) (node (node (lf 12147990681) (lf 86871082516496) (lf 12147990681) (lf 12147990681)) (lf 3959873587) (lf 53331750395921) (lf 811059)) (node (node (lf 1286173) (lf 131951999451166) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 1810525) (lf 1139548160517701820)) (node (node (lf 8265006124671624773776) (lf 12214362166) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356260913) (lf 9371954918371161129118) (lf 3326235))) (node (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (lf 1925339) (lf 69826572574799)) (node (node (lf 47830836387863) (lf 139647641436176) (lf 47830836387863) (lf 47830836387863)) (lf 11363716799950764785700) (lf 132505178579089) (lf 7852564533)) (node (node (lf 122608365609119) (lf 14362001443) (lf 122608365609119) (lf 122608365609119)) (lf 139101174472877) (lf 16980353243) (lf 141304359002353)) (node (node (lf 95119098552453) (lf 125357211287616) (lf 95119098552453) (lf 95119098552453)) (lf 141300197728417) (lf 141302345375905) (lf 3309867))))) (node (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 16644571200) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620231053472) (lf 1153045214564843680)) (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 5436448781) (lf 132507192058063)) (node (node (lf 47832446984211) (lf 11275534360) (lf 47832446984211) (lf 47832446984211)) (lf 103366241173668) (lf 8855446076609906966672) (lf 7986798679)) (node (node (lf 8191210140627843072142) (lf 15302156388) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7084401006900703232156) (lf 15101304989) (lf 141304358969537))) (node (node (node (lf 1155205) (lf 3350935) (lf 1155205) (lf 1155205)) (node (lf 127005875298439) (lf 16912449603) (lf 127005875298439) (lf 127005875298439)) (lf 13758931077) (lf 56631493189671)) (node (node (lf 927837191354310790) (lf 3539313) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416622097) (lf 15906480269) (lf 13577312605488510992464)) (node (node (lf 118208171532423) (lf 86871887822876) (lf 118208171532423) (lf 118208171532423)) (lf 1107989974220161174) (lf 6376054855) (lf 2040054)) (node (node (lf 35736342732817) (lf 1376323) (lf 35736342732817) (lf 35736342732817)) (lf 69823216672815) (lf 53332689936415) (lf 9482770504547611443392))) (node (node (node (lf 11208351879) (lf 3195211) (lf 11208351879) (lf 11208351879)) (node (lf 1417379) (lf 15772418144) (lf 1417379) (lf 1417379)) (lf 14430036103) (lf 1941739)) (node (node (lf 1466515) (lf 3506557) (lf 1466515) (lf 1466515)) (lf 106114751766673) (lf 16040714439) (lf 974965)) (node (node (lf 50029859676187) (lf 10603487262) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 1794139) (lf 14020088513050675347516)) (node (node (lf 106113677893785) (lf 117659824472116) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 123710025097375) (lf 3178761))) (node (node (node (lf 92918464454789) (lf 3391835) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686309) (lf 16108052592) (lf 11879686309) (lf 11879686309)) (lf 745551) (lf 139104396091565)) (node (node (lf 12147990661) (lf 105562780467216) (lf 12147990661) (lf 12147990661)) (lf 12550856883) (lf 15101206735) (lf 2023635)) (node (node (lf 10478164998020239958028) (lf 1376419) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 68723570745373) (lf 53332555702301) (lf 14093884496544902398014)) (node (node (lf 811043) (lf 126456051843126) (lf 811043) (lf 811043)) (lf 96716463925156082222497824) (lf 53332690051153) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (lf 581699) (lf 8634112179769926238370)) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (lf 91277957943850287122137102) (lf 7315628109) (lf 132507191861423)) (node (node (lf 100615582834835) (lf 10201096216) (lf 100615582834835) (lf 100615582834835)) (lf 34638307680295) (lf 1761491) (lf 16712130791)) (node (node (lf 18144022470673) (lf 1925283) (lf 18144022470673) (lf 18144022470673)) (lf 35738356244535) (lf 16980353229) (lf 141304224751857))) (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 123159664394326) (lf 92919941079177) (lf 92919941079177)) (lf 15369609413) (lf 108203214782563297027211302)) (node (node (lf 26939175837705) (lf 3473779) (lf 26939175837705) (lf 26939175837705)) (lf 62125695672337) (lf 6376005711) (lf 13577312604388730732592)) (node (node (lf 7895918115861830975622) (lf 100066027552796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558581) (lf 103367511432038389123694614) (lf 8389615707)) (node (node (lf 53328528744465) (lf 15302197348) (lf 53328528744465) (lf 53328528744465)) (lf 96114251522628260181950494) (lf 69825364418639) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 1532079) (lf 139653010145376) (lf 1532079) (lf 1532079)) (lf 127008023044231) (lf 1941613)) (node (node (lf 10537345171) (lf 3408255) (lf 10537345171) (lf 10537345171)) (lf 132503030800529) (lf 16040714383) (lf 1007735)) (node (node (lf 87421711769747) (lf 100066161770526) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504349) (lf 8255135771) (lf 141304224768189)) (node (node (lf 106113677861009) (lf 12080472116) (lf 106113677861009) (lf 106113677861009)) (lf 140200551768223) (lf 140202699612319) (lf 3375385))) (node (node (node (lf 11342520453) (lf 3277149) (lf 11342520453) (lf 11342520453)) (node (lf 12684992677) (lf 17046683755) (lf 12684992677) (lf 12684992677)) (lf 1679555) (lf 8855504637150434525356)) (node (node (lf 810733705035399300) (lf 123154966773776) (lf 810733705035399300) (lf 810733705035399300)) (lf 33538930286643) (lf 123709085573265) (lf 2056371)) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 12839366271999406604316) (lf 9445881521099734106334)) (node (node (lf 1859747) (lf 16644489270) (lf 1859747) (lf 1859747)) (lf 11806208975238511067168) (lf 12986944728738600452128) (lf 3211559)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 15435874371) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1630403) (lf 107598678058756990325784612)) (node (node (lf 9961593105863934074886) (lf 3506535) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 14832771277) (lf 9372026984762366017742)) (node (node (lf 118208171548823) (lf 125354526933016) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730989123407855638) (lf 14430134419) (lf 17114783959)) (node (node (lf 35736342749209) (lf 2031779) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211743) (lf 9298167940976811278492) (lf 141304224686273))) (node (node (node (lf 4764803079) (lf 3178821) (lf 4764803079) (lf 4764803079)) (node (lf 96768366002340) (lf 15772336214) (lf 96768366002340) (lf 96768366002340)) (lf 47834057990151) (lf 1108012517094375590)) (node (node (lf 7674566190327676371080) (lf 3449251) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 5302181903) (lf 132507057660081)) (node (node (lf 1253401) (lf 123155772080156) (lf 1253401) (lf 1253401)) (lf 4228358203) (lf 1108007568553951430) (lf 17114833147)) (node (node (lf 88521357631633) (lf 16107503728) (lf 88521357631633) (lf 88521357631633)) (lf 106115691372719) (lf 105784551419033653416149022) (lf 3326211))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944579064430754) (lf 16644866148) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14027382921) (lf 68727060930637)) (node (node (lf 1286291) (lf 3539327) (lf 1286291) (lf 1286291)) (lf 3691421747) (lf 53331750412305) (lf 1007699)) (node (node (lf 837756402579759250) (lf 117658348077086) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977629) (lf 16846151899) (lf 1153060609606910172)) (node (node (lf 7084274890716363292816) (lf 138550545711156) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371806279240076607646) (lf 140202699514015) (lf 3522841))) (node (node (node (lf 11342651529) (lf 3318163) (lf 11342651529) (lf 11342651529)) (node (lf 15906349229) (lf 139654083887216) (lf 15906349229) (lf 15906349229)) (lf 1794255) (lf 69826572574823)) (node (node (lf 47830433718291) (lf 131951059927056) (lf 47830433718291) (lf 47830433718291)) (lf 93091568025198314593337380) (lf 14027432081) (lf 1126035161941164210)) (node (node (lf 105014166282395) (lf 1597475) (lf 105014166282395) (lf 105014166282395)) (lf 106115557138589) (lf 15101305051) (lf 9445881518900173848766)) (node (node (lf 55528894275589) (lf 13087801408) (lf 55528894275589) (lf 55528894275589)) (lf 141300197744817) (lf 141302345474257) (lf 3195179)))) (node (node (node (node (lf 9592613182895642705925) (lf 3522871) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 127005875314855) (lf 16107044931) (lf 127005875314855) (lf 127005875314855)) (lf 55530505150469) (lf 125909249589412)) (node (node (lf 113810124955783) (lf 3408241) (lf 113810124955783) (lf 113810124955783)) (lf 16040583343) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 100615985488019) (lf 131951596797976) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 14765670596) (lf 16577650871)) (node (node (lf 53330676293663) (lf 17046986878) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 53332690001999) (lf 141303956119745))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 96768365985928) (lf 139652339056726) (lf 96768365985928) (lf 96768365985928)) (lf 14430101703) (lf 893035)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 14966989007) (lf 1085498367919390896)) (node (node (lf 87971199107208) (lf 131951865233436) (lf 87971199107208) (lf 87971199107208)) (lf 12819341499) (lf 1108007568553853078) (lf 17114816699)) (node (node (lf 106113677910169) (lf 100067638165556) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 123710025162959) (lf 3514795))) (node (node (node (lf 9731907719) (lf 3539287) (lf 9731907719) (lf 9731907719)) (node (lf 7315267629) (lf 131956831289446) (lf 7315267629) (lf 7315267629)) (lf 13960265864) (lf 139104396091621)) (node (node (lf 1286297) (lf 10939924496) (lf 1286297) (lf 1286297)) (lf 3691405331) (lf 62127843418129) (lf 679987)) (node (node (lf 51131384569883) (lf 16644292638) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311901) (lf 68725987057755) (lf 1153060608667254972)) (node (node (lf 1335331) (lf 13087719478) (lf 1335331) (lf 1335331)) (lf 35738356228145) (lf 9371954918370892693662) (lf 3391773))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 1053962173398220994) (lf 69826572574767)) (node (node (lf 30238247673863) (lf 85772107743256) (lf 30238247673863) (lf 30238247673863)) (lf 11363716799950966136868) (lf 16175079633) (lf 2023543)) (node (node (lf 122606218076311) (lf 14362632278) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472861) (lf 14832853149) (lf 141304359002337)) (node (node (lf 125905692598437) (lf 126456722931776) (lf 125905692598437) (lf 125905692598437)) (lf 141300197630113) (lf 1153045214564942032) (lf 3326251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x64453fc39707d5 0x1d742c989409503 0xcaa541c34706ae 0xc9a191c3230dd2) (w 0x1cb43b3432b85c2 0x2a1e38283a9150b 0x2a261da83bf04ad 0x2a2e36886d70ecd)) (q (w 0x227c443c8c1110d 0x1c5c2e88536951b 0x2a464668856951f 0x2a1a549c8cd1029) (w 0x230445f4a958b52 0x28a54cc87b152f 0x1bcc31940a38542 0x19dc3b24a9b8dd2))) (q (q (w 0x1b9c376876e953b 0x2a8636c8316953f 0x234440e8aa38ece 0x216c42e87bd0f7e) (w 0x171c2de847e8f7b 0x42416b8316954b 0x2aa639b8756954f 0x45c555c7170a75)) (q (w 0x2abe46688ca955b 0x1d243b38ab1917a 0x2ace39687030b66 0x2ad608681130031) (w 0x14e629c86e70a7d 0x227a55bc5bf087e 0x1a9c3a28ab9952e 0xcd41ab82f89577)))) (q (q (q (w 0x27ea365c6df0d96 0x282255ec7930f22 0x2afe55e8a4d0f3e 0x95a560c1c1027d) (w 0x4fa1d9c3b3077a 0x182c31443bd837e 0x1f7e46087de9587 0x2b1639b87810eb5)) (q (w 0x281a563c7910e51 0x2b26525895f038a 0x2b2e40688b70fc1 0x2822566c8c11055) (w 0x282a567c7870ef6 0x2b3e5678a7d0f26 0x2562568c8bb108d 0x4fc569c1d3037e))) (q (q (w 0x2b5e27f85fe95ab 0x2b1256cc7370eb5 0x233443c4adb86f2 0x22a43704add9196) (w 0x1e3430147c58f8a 0x2b7e3bd87289153 0x1dfc39b83810eb5 0x2b8e1e7825695c3)) (q (w 0x17ba406c8b71019 0x2b544fd4ae590f6 0x74c0e0895095ab 0x14256ac13f15aa) (w 0x1e045034ae7888e 0x2b3e5678a7914f6 0x1dc2574ca931011 0xf341914aeb8d0a))))) (q (q (q (q (w 0x1c641e6832695db 0x21fe440887e95df 0xf9c578cacd1015 0x21fc2f74af385ea) (w 0x153c19e814c95eb 0x153e38f8326867b 0x1d8a57bc4450a79 0x108c28f4af98e5a)) (q (w 0x2bf6396876495f7 0x14fa57fc7370eb1 0x14fe38b85d5088e 0x7ec1018a5304ad) (w 0x111c29c4b0183d2 0x2c161cc87669607 0x20a2583c5850bfd 0x1dfc56c4b09919a))) (q (q (w 0x2c3646688bc9617 0xbfa587ca931051 0xf9c366882d101a 0x3944964af395e6) (w 0x2c4e16082569623 0xa2e14582870629 0xbd258ac4ff0c11 0x28fa17ac2ff0d9a)) (q (w 0x268217fc70d0e22 0x233444e4b1781ca 0x26fa58dc88f1633 0x1c4c3934b1d81ca) (w 0x2c8658783ee963f 0x275a3dfc7bf0fc5 0x3944ec47e381ca 0x2c96460889e9647)))) (q (q (q (w 0x274a593ca8d0d5d 0x21dc4264b2981ca 0x2cae121846b0ffa 0x1c92596c7110e49) (w 0xb342014b2f8e26 0x2cce22380189663 0x101a59ac3790eb5 0x1ffa59bc1bf0782)) (q (w 0xc9a3ffc2430f72 0x13c11d4b398e32 0x2cf610e83229677 0x1d6a59fc2e9064d) (w 0x1c0c53d4b418706 0x2d1639d82569687 0x2a1a556c5d51559 0x2c4256ec5ef15ba))) (q (q (w 0x125422f4b1181be 0x99c12b4b4788ba 0x2d2e460880a9693 0x28964cb8a250031) (w 0xc8a5a6c4470a79 0xf1412b4b4f8432 0x2d4e58488ca96a3 0x18f455d4b5587de)) (q (w 0x2d5e39686510cee 0x2d664e481d31381 0x27ea599c4171665 0x8ea5adc1c9038e) (w 0x223a5aec1e903d6 0x1ccc3b34b5f919a 0x1b9c37a832896c3 0x2d9639c855a96c7)))))) (q (q (q (q (q (w 0x1c923fec7fd0485 0x16145854b678e1a 0x7042e4860696d3 0x2c6658c88ca96d7) (w 0x88411e4b6d8eca 0x2d062c68b4096df 0x11fa5b8c49f0d75 0x18242628553093a)) (q (w 0x5542ad4b738c0e 0x255400c41558a32 0x46c08885199292 0x2ad44ab4955822e) (w 0x25564aa897f141e 0xca255ac56902cd 0xb3411e4b758e3e 0x2de658783ea96ef))) (q (q (w 0xbe45bdc80d1185 0x15a41b2874916fb 0x22dc4614b7f8df6 0x2e0e5bd87489703) (w 0x1c9a5c2c5690e91 0x2bc417c4b878e1e 0x2e2e0d485ee9713 0x22f25c6c073027d)) (q (w 0x17ac3a44b8f9526 0x233441488bd07d6 0xe643828315102a 0xe6418a48158e5a) (w 0x2e4e41483ea9723 0x1c141cc8b790629 0x2b3656688be972b 0x127c3384b9787d6)))) (q (q (q (w 0x14bc3e1885e9733 0x1bec40a4b9b903e 0x10a430f481586b2 0x2e7e3e188c8973b) (w 0xd942b48b8305ed 0x67c4804ba18df6 0x216e45b885a9747 0x2e7e40f8b9f0e8d)) (q (w 0x20625d2c7370edd 0xc5440cc8d1116e 0x22d43d84ba78ece 0x19c25d4c0050ff2) (w 0x2eae30d861f04e6 0xdc61b8838104ad 0x2eb63dd88bf0e91 0x1d1a5d7c2d705ed))) (q (q (w 0x1b5430a4bb1917e 0x54c2c0855a9767 0x2ede335861a976b 0xcbc5dcc2d70629) (w 0xe1412b4bbb8e0a 0xd0c1e9437386e6 0x1eda1c2c1870302 0x1ad45cc43d38f72)) (q (w 0x187411f861f04da 0x220442e47b78406 0x21761cc8bba8f73 0x1d225ccc72d0e91) (w 0x19444f64bbb917a 0x2e5c3a44bbd93ca 0x2f0657883ea977f 0x19a423f4bc385f2))))) (q (q (q (q (w 0x105c36186bd097a 0x1b0c13686ba978b 0x2a9e3858aa6978f 0x2f2635d8bc70ce5) (w 0x1d1a5e5c73f04ad 0x1bec1f88bcd959a 0x19643a34bcf86b2 0x2ec63dd8bb097a3)) (q (w 0x1f5a5e9c6a30e8d 0xdec1d947d78f86 0x2f560dc8409080e 0x1ec63d987b10009) (w 0x1ece14b82910805 0x1af436184990ce5 0x2f660a8818297af 0x1d125edc64f0d7d))) (q (q (w 0xb841834bdd8916 0x207e3e1881e97bf 0x204a5f0c3331721 0x2ea412148138f86) (w 0x1fe63fc82429753 0x184a5f1c6dd0629 0x21242354be58daa 0x2f9e1b582569093)) (q (w 0x228a5f4cacd0e99 0x2fae43e88a3914a 0x2fb63bd878314e9 0x2fb453e878f14ed) (w 0x2fbe0a9855a97db 0x20cc35787c3114d 0xcd419989be8f87 0x276c19889c097e3)))) (q (q (q (w 0x2c845f04bf397e2 0x1d9a590c7050732 0x1eac0024be18db2 0x53c0c147ab8f5a) (w 0x1eb63268bca829f 0x2f2e4d183331349 0x1f4a5fac15308fd 0x1cdc3b847d3916e)) (q (w 0xc6c369831297ef 0xc6e07e894e8627 0x187a42bcb0910ad 0x1b643a44b098862) (w 0x202c45f8bf985f2 0x16844de47bb8f76 0xba437b480b9356 0xf1c3bc4bfb8a26))) (q (q (w 0x231c4088bf897fb 0x3140c04bf98df6 0x2f065e082f697ff 0x14ea600c6510e89) (w 0xd8c3a34c038a1e 0x2b4443a4c058cb2 0x1cfc5fe487588d6 0x2ff615883ec95a3)) (q (w 0x2f9a603c3651261 0x2ba417c4be786ea 0x60c2648bf495d3 0x2fd620b8aa5030e) (w 0x1872604c5c30c01 0xfc2605c61f093e 0x2212606c35f0346 0xe7c3b34c0f919a))))))) (q (q (q (q (q (q (w 0x1b7430a4c118b66 0x1b0c24c86bc9827 0xa6614c80a6982b 0x2f9a5b6cb6d0d51) (w 0x305e2038405057a 0x101420482c71511 0x306e33b87629833 0x30760a281471655)) (q (w 0x1ab2465cc0f1195 0x307e3b18c0f9632 0x1c92610c8b711a1 0x1e6c3914c238f3e) (w 0x91412483d4984b 0x1c3c306863687ab 0x24003812e984f 0x2e065c088889853))) (q (q (w 0x2f7a615c5bf0a6d 0x16e429b4c2d8056 0x145c29e4c2f8a2a 0x30ce38f81231863) (w 0x95a61ac1231449 0x1dca1b6c36d06f6 0x2c34447437b8b92 0x182c328862b0e8e)) (q (w 0x131c34e488f8df2 0x1a043418b2a961b 0x30e63068632986f 0x224c35488b71141) (w 0x30ee107862a9143 0x4fa450c8a10c55 0x19dc4474c3d8082 0x1944450488f8e5a)))) (q (q (q (w 0x2a1a61fc60b0cee 0x2a343544c418b66 0x311615f84069887 0x101c20483b706d9) (w 0x312636a8628988f 0x1624625c4f30c11 0x222645b8888989b 0x307a610cc211125)) (q (w 0x2a944a64c1f8e5a 0xeca552c9c513a2 0x313e20284090592 0x181a44ac8a51129) (w 0x24c60e4c5189da 0x2440498ba898a7 0x5cc0ba81450286 0x19443a34091831e))) (q (q (w 0x222e452888a8127 0x95a62ac021027d 0x10241d883b70592 0x8941924c57880a) (w 0x1e642c2875a98b3 0x31761d8825698b7 0xc9262fc1510689 0x2d22630c7190776)) (q (w 0x9430f4b498526 0x319624c860898c7 0x232633c4ff0d85 0xf4c0024c69894e) (w 0x59c03f8c1c87a7 0x18ca635c18f02ca 0x16e429c4c6d8e2a 0xd1c1c6840498df))))) (q (q (q (q (w 0x31ce113832898e3 0x2ea63acab312bd 0x1c0c6084c778132 0x2ace1cf8ab298f3) (w 0xe221e5c3cb16a1 0xa6c1924b51849e 0xcac14b832898f7 0x2d4c3b5429785c2)) (q (w 0x95a63ec67707da 0x31fe371873b052e 0x3162640c60b0c55 0x17045554c598e3a) (w 0x2400381349907 0x23543dc852e8013 0x16cc1cf8c7c990b 0x83c1c68322990f))) (q (q (w 0x22fc59286a89913 0x20ce41a8832917f 0x1342592c8d707da 0x1eb43b844d18136) (w 0x323627f845e9917 0x4c6099800f0261 0x4ce0e283b3080d 0x224a647c04b0649)) (q (w 0x16643014893916e 0xdf41b782569923 0x914127838a9927 0x1cb45928c10992b) (w 0x1fa264bc703073e 0x112464647e9906a 0x30463968c109933 0x326e4f8835f125d)))) (q (q (q (w 0x1ddc3b9868d0f59 0x298c1af893a993b 0x30441cf8b54993f 0x2b445718c9c96ab) (w 0x1022571c7150d0a 0x1dca650c3750592 0x328e3d68257078e 0x1dd63ba86e30eed)) (q (w 0xa62051c4cf0145 0x7b41754299808e 0x1d06326874085d7 0x1a5a34fc6490d3d) (w 0x105c22846978c92 0x1a6e324869a88a3 0x183a34cc6490d31 0x7ac115460f8836))) (q (q (w 0x8a60f582288457 0x19ba34ec6490d39 0x191c338466f8c8e 0x19ce32386728ce3) (w 0x822105c1e90415 0x7a4106420983d2 0xcae389832a841b 0x2d223bbc7110e4d)) (q (w 0x19245864b4983d2 0x32963cd8728961b 0x85a10ac1e30429 0x103c21d421783c6) (w 0x10f6207843c8877 0x10820fcc1e103f1 0x49c29f4421881a 0x2dbe0328b6e8a7f)))))) (q (q (q (q (q (w 0x2c12653c7011539 0x1c145c84b058e0a 0x30463818c109723 0x2dca3dec7050f79) (w 0x92c5e24b73882a 0x2f160dd8bf48497 0x223a5fac63d187d 0xccc590488f8c7a)) (q (w 0x2e9e3828ba69643 0x31f261fc707190d 0x1c0c5aa4c7d8e02 0x30de3208c3696ab) (w 0x123dac7b50009 0x1f0400f40058f5e 0x3063e680c0803f 0x90a3d7c7f50485))) (q (q (w 0x1fec12147c18fee 0x99640082648487 0x11aa147c803051d 0x211c23547cd908a) (w 0x1fde425846a8feb 0x11aa3fdc84d08d5 0x2144249446b909e 0x200643285508927)) (q (w 0x1542401c8670aa1 0x22ac370455190d2 0x211e45686e0908b 0x1b82425c8b30dc1) (w 0x22bc370484d9162 0x200646688008dc3 0x2112401c8c11005 0x229414748459182)))) (q (q (q (w 0x211e45b8846851f 0x1f9a3eac8810fa9 0x220406047e79102 0x154644085508183) (w 0x7a3f2c8350fc9 0x20d4132401f906a 0x20d645c883c84cb 0x1f323d7c8b90f5d)) (q (w 0x22ec43647cd9172 0x1645d8004907b 0x1fd23e0c8bb0f81 0x22d43e447f59176) (w 0x1fb645a87ec8f93 0x21023f8c8b50fe1 0x226c1214841916a 0x1fde44d87f68487))) (q (q (w 0x1f6a3e5c8770f95 0x21dc41c47db90ee 0x210e43b88429073 0x21c2427c87710c5) (w 0x21dc3da485190ee 0x1fee43b87fa8f6b 0x623eec8270fb9 0x106400c447588ea)) (q (w 0x105620a80188833 0x62413c9770031 0x105c00c440b8816 0x106e20d8018882f) (w 0x62237c46f0031 0x26a400c447b88f6 0x21964fb801890c7 0x62433ca290031))))) (q (q (q (q (w 0x288400c4869945a 0x21c6507801890db 0x6243bc9df0031 0x244400c48819432) (w 0x229650980189137 0x62455c9c50031 0x5c23f401991d6 0x22b64bd847e802f)) (q (w 0x11fa006c00d08fd 0x263c45640138026 0x183e0f7860e88ff 0x102a0efc1df104d) (w 0x7bc20d440b92f2 0x209e4b388628837 0x219a431c97310c9 0x267c43448659336))) (q (q (w 0x21a64c9886c90cf 0x21da436c97f10e1 0x262c440487192de 0x2206482889a90ef) (w 0x22aa44dc9831149 0x237c00c48a592d6 0x22ae3808bf48033 0xf9a447c701111d)) (q (w 0xf9e1cb8aa7161e 0x22b61ab83591285 0x22be16d82d91751 0x13fc458c42908c1) (w 0x4c00b8a249167 0x105245aca6b001a 0x289245bc119021e 0x24a45cc119021e)))) (q (q (q (w 0x1c7431b40938df2 0x207c18b48bb843e 0x16ec2e280129183 0x237e13b875a919b) (w 0x57c3a248eb8cde 0x1fa454b81730126 0xea462088d7119e 0x2446328872d0b66)) (q (w 0x25be11d82670419 0x209a4bbc3cb1671 0x25ee069897981c6 0x2e943b9829f07a1) (w 0x19dc4e643d18e6e 0xe5c4f9498f93a6 0x105c22e49a9873e 0x22de0878119116e))) (q (q (w 0x27161ac835f1259 0x127c475c8eb0ead 0x2aa439b89df8a3e 0x1be448849f78b0a) (w 0x5cc62981749223 0xf9a04ac175012a 0x2a9a1f3c357065e 0xcbc507c2d715d2)) (q (w 0x43c4134a13872e 0x43c4524a198232 0x87c3194a218232 0x28b61df84069453) (w 0x101415e82c718b9 0xedc2034ba98812 0x2ea464982bd17eb 0x314e01583069753)))))))) (q (q (q (q (q (q (q (w 0x1d1262ec8370841 0x221c54b86150daa 0x9b45a24c878df2 0x1dca5a2c75f0eb6) (w 0x9cc1054ca98e6e 0x1d6c37783070056 0xaf412b420b8ebe 0x3d43d842bd858e)) (q (w 0x32b61c684009957 0x11aa5b0c59d16c1 0x1a9a657c4d509b6 0x1bb429e4cb18ca6) (w 0x32d6395875a9967 0x1ce42e685151769 0x32de16f8316976b 0x1c5c65440f581ea))) (q (q (w 0x32ee251866e9973 0x1d6a65ec5cb1169 0xb1c0464cbf8e76 0x1286250808c9983) (w 0x330e1d485a90ed5 0x331606c80ed0815 0x2a3a663c44308b5 0x163c57d4cc9887e)) (q (w 0x3140768b329997 0x15f42e5855b0a6e 0x265c6648ccb116a 0x333638b87370a1e) (w 0x333e2e985cd1169 0x332c38f81290a76 0x5c4314cd18a1e 0x219a669c00d0026)))) (q (q (q (w 0x3356538800d0026 0x20e04180690179 0x31da66bc7811951 0x19dc3144c7780be) (w 0x21405a4cd98c16 0x3fc65540858132 0x2c0e0938b0281ff 0x21e440f8aaf1545)) (q (w 0x19443094aa39106 0x336e39680929957 0x14e25a6c1271699 0x1cc43a44cdd8ba6) (w 0x31dc5124cdf86a6 0x49c5124c778106 0x4ac61a41278242 0xa041418764986b))) (q (q (w 0xa04141876a99c3 0x33963c08afe99c7 0x214a673c1290a79 0x14da272c4e50f9a) (w 0x2e92429c71b088a 0x190c30a4ce98efa 0xa0413f83128c87 0xee01d862c99d7)) (q (w 0x33b6141827f1901 0x108201cc0390075 0x1a14361403b8906 0x33c6305861299df) (w 0x2f7a679c09702e9 0x19043b14cf586f2 0x11143184cf78c8a 0x18fc3214cf98d0a))))) (q (q (q (q (w 0x33ee5f287468c87 0xfaa67ec02f0829 0x2bda1c8c34d0722 0xe343b34cff8a1e) (w 0x33f60f48cfc9a03 0x14e2681c1290659 0x280c6694d058b32 0x34162198d0499a7)) (q (w 0xc62683c7350ec9 0x199c57f4d0981f6 0x1df456c4d0b8702 0x343600b841695b3) (w 0x343e34482250c65 0x5c006801310d9 0x6dc63b4d11946e 0xebe41183ae98ef))) (q (q (w 0x1c7c223812b0a79 0x13d4211845a9047 0x14f42e5803f116a 0x143c38b8cc90a6e) (w 0x143c2a04d13888e 0x1dac36787689a2b 0xfbc3b5cb530ed3 0x346639d875c9a2f)) (q (w 0x1da268dc12912bd 0x333c29c4d1d9842 0x1b645824d1f824e 0x34865498aaf062e) (w 0x348e3c58a891939 0xb2415f8a891915 0x2abc3b34c8b8f16 0x1d145c086129a4b)))) (q (q (q (w 0x120e37c865b0906 0x2e2429c50f10a5 0x117a0bcc0bd02f2 0x13d445a4b81888a) (w 0x206454a4d2789d2 0x2e5e5cb8b989a53 0x1cec3ac4d2b8732 0x34be3c187249a5b)) (q (w 0x34c63b786eb0c61 0xc54699c81f1131 0x32761e78c9c9a6b 0x2efe2b4835f177d) (w 0x21225e6cbcd07d5 0x335269bc5a50b3a 0x1d9266aca71002e 0x1f5409d4d398e0a))) (q (q (w 0x2bfa69ec81d1a77 0xafc12b4d3f8ef6 0x7a41834d418592 0x342c5444d4383da) (w 0x10fc2238d0c9a17 0x5c00988689a1b 0x2a4c18b4d4594ce 0x34826a4c8291a8f)) (q (w 0x36420b4d218e0a 0x1abc5f585ee9a97 0x2a8e3828aa297d7 0x11826a6c2450cdd) (w 0x353e27b8427884e 0xfc26a8c72f0e89 0x2fa61ae865917d2 0x354e21f85d30a6d)))))) (q (q (q (q (q (w 0x34826aac05f08bd 0x1a46a74d218732 0x17c281845e9a9f 0x117c5a385069aaf) (w 0x356e25f845e9ab3 0x1162307c64b0c1d 0x1a6a012c45f004a 0x32e45d28d5d853e)) (q (w 0x357e28b84189973 0x2aa26b0c68b1791 0x345a6b1c6650b1e 0x34ba6b2c5a9073e) (w 0x10cc22f4d2f8e1a 0x35a607d89569acf 0xfba6b5c4c10d39 0x1fc410b4ced99da))) (q (q (w 0xe5c18b4d6d8ff2 0xf421d4d6f81f6 0x20a436c8d469ae3 0x3ec1cb8a81177e) (w 0x3ec1cb81749a8f 0xe5410883149ae7 0x84c18c43158e12 0x1fe43da80ff1aeb)) (q (w 0x12b43144d778ffa 0x83c11e44b18962 0x35ee10c83249af3 0x18c26bec5cb0a6d) (w 0x1c5c67c4d7f8d0a 0x3ec1cb831299f3 0x35de3848d769b03 0x1ca26c1c3590e8d)))) (q (q (q (w 0x3744954d858f3a 0xd641af89a11b0f 0x4fc031897a9b13 0x43408989789b17) (w 0x139c30349799b16 0x233a6c6c5c71b17 0x1e7c3944d8f908a 0x364e3c887249b23)) (q (w 0x36564678a970125 0x26941978b1f1345 0x2ea6cccd911b2f 0x5d42808073011e) (w 0xa9415883e511c2 0x268c08488d70fd2 0x1c444d585b30e26 0x26c41cf8ca70e4e))) (q (q (w 0x1e7c4d2872d170e 0x32944db87911376 0x252c3948785137a 0x6446c343e592f2) (w 0x26ac2d983e518fa 0xe7c39387111b12 0x1e7c4dd89bd134a 0x26c439487910f0a)) (q (w 0x26dc6cc89a1170e 0xf964bc894b194a 0x24424bcc78516cd 0x5ac04649118212) (w 0x2ec1358027094a 0x1314228416b816e 0x361e28e845a894b 0x2db6328872d16d9))))) (q (q (q (q (w 0x26e26c4c5850ebd 0x1c645fb43e587ca 0x1e4439689ba9b33 0x26ac5578b2d194e) (w 0x366e1f68c3f1052 0x366c1af8ac71375 0xac44d88979137a 0x26e465289b7170e)) (q (w 0x366a6cec9a3072e 0x25e44d889bd073e 0xd7c65289b7170e 0x26dc6c982b11376) (w 0x1d5a6cdcca50e26 0x366c4dc4d9f8f2a 0x24ac47089a51b3a 0x7240e881d31296))) (q (q (w 0xf961f2818b0382 0x1d5a6cdc7131b25 0x35045fa4d9d8cbe 0x315e62b836f1926) (w 0x322a639c71d18e5 0x1b12645c7150d0a 0x18c09f4da18cc2 0x252c6d2c1131b47)) (q (w 0x1d2445e8aaf152a 0x2d9a6d3c5690e5a 0xd946d34da98f0e 0x28646d14da78df6) (w 0x26ea6d5c97b01c6 0x369e4de87931b4e 0x369a6d5cdab1345 0x26944dc87291b52)))) (q (q (q (w 0x25ec1f289ad065e 0x369e6d580df1256 0x1d2454cca990bdd 0x1bec396836509c2) (w 0x24ac47089bb136e 0x73c3c9879d137a 0x36ae0c58da9038e 0xcbc4de8da91349)) (q (w 0x4744a589a30b52 0x143c388853b022e 0x36b62cc83e5135a 0xf944d68dab1b2d) (w 0x56a6cbc7291b4e 0x1de40c4869b08ee 0xb9c0238223044e 0x2bbc1e68aed0dde))) (q (q (w 0x26943c1832f1346 0x1c346d4894b0e4a 0x36b44d5880b0b46 0x4f41f289ad0b32) (w 0x37c069897b1b4e 0x369e28788228447 0x26946d5c7930e51 0x26ec58f89a3065e)) (q (w 0xf944d68d970ad2 0x88e11180df1256 0xf963968bad119d 0x2eb62b48365150a) (w 0x2fda111c2231371 0x1e5c62b4d978f02 0x36b63c9872498af 0x209a392c78f0e49))))))) (q (q (q (q (q (q (w 0x18c20c4daf8086 0x6f4089813e9b63 0x19dc3b44db380b6 0x36de1cf85a91b6b) (w 0x36e66508a890809 0x26e2111c223162d 0x1c3c3914dbb8e4e 0x36fe3818a849b7b)) (q (w 0x31ea5e5cb1f1795 0x150c4d54c7b853e 0x370e2a189069b83 0x209a6e2c50f0a79) (w 0xcaa6e3c0ed01b2 0x323e1708713191e 0x37261bf85931589 0x306a6e5c26d0805))) (q (q (w 0x1be46554c1b8e02 0x1ddc4d54cab8c16 0x373e4838dcd8a86 0x1a9a6e8c9b90446) (w 0x19dc60d8b199632 0x3756287851e9ba7 0x26e26ebc70d1951 0x10a428f4bcb9796)) (q (w 0x26b46c889b89bb3 0x1ca44dc4dd19ba2 0x377627f86c49bb7 0x1d926efc15f02e5) (w 0x7545d44de19842 0x241c6e88bca9753 0x18f430a42238446 0x1f6c0a54bcb8c16)))) (q (q (q (w 0x10ac28f4dd18ffa 0x37961cc8a2a9bc7 0x74c6f3c79f0c05 0x1fa41d481729bd3) (w 0x37ae54a85a911ae 0x379c3c28de513e9 0xccc1f74de58c06 0x37b6062840a9bcf)) (q (w 0x15662aa85591bc6 0x22f41f48bd30ec9 0x21143e2882b119e 0x104416b832f06b2) (w 0x2f4e1cc872d0826 0x42460885b31909 0x32163858411081e 0x37b26f7c68d0ee9))) (q (q (w 0x3842054ded81c6 0x37ce3ca8ad69be3 0x72c6fac5010c01 0xe643e28b929bef) (w 0x62c3c48a2b0e5a 0x104c20886010bfe 0x18c25c9c35905ae 0x37e638a86910882)) (q (w 0x37ee38a86850edd 0x2eea556c50f1559 0x104416b83590f8a 0x17143ba4bbb8826) (w 0x5c006840a9bfb 0xd7c5cc4dff89da 0x380e38d853c9c03 0x2bda702c2730411))))) (q (q (q (q (w 0xdfc3ad4af78e36 0x37fe27c8dfe9c0f 0x1dd26f8c0c51be1 0x1d72704c68b0bae) (w 0xdf43ac4e0b8b26 0x102a706c66d0e6e 0x217a707c0c501d2 0x16146f1485f9182)) (q (w 0x562709c50f1c23 0x332c074800d1aa6 0x150c50687110a1e 0x56a70ac40b143a) (w 0x1bb43ad83411c1e 0x102c3c885851bc6 0x3854071890e9c2f 0x15642058e171422))) (q (q (w 0x204c446440b9446 0x385e21f853c9c2b 0x2b2e17c8acb02c9 0x38663e2880905f1) (w 0x3ec70dc331062d 0x1dec6eb4e1d85ae 0x102e062840a9baf 0xb5c37d83651595)) (q (w 0x387e66289c29597 0x28442b481a51596 0x2b2e0a08a271266 0x2b2e56583311c3d) (w 0x2b2e5658ded121d 0x83c0f882a50471 0x27747078aca9bdb 0x35241f54acb8816)))) (q (q (q (w 0x37fe50e8dfe9c1f 0x2e4a710c72d1609 0x2eec50f855d1bfe 0x1c1437d832f17a6) (w 0x37c44e14b938e5a 0x28aa5ddca271726 0x27d45dd8df192f2 0x1c2c5cd4bbb9b22)) (q (w 0x28341cb8109154e 0x103c2e485c112a6 0x38825cdc5990822 0x1c146ffc72d1b1e) (w 0x10442cc8b9b1456 0x388e37d82d70826 0x19dc6538c210c51 0x285a712c413081e))) (q (q (w 0x38a67128e27970e 0x288c2058bbb1595 0x38a25ddc9dd0ab2 0x4d2714ca270e5a) (w 0x1c4409f80c502fe 0x17d44d3872700ee 0x2eec5118acb0e52 0x17d66c889f482ff)) (q (w 0x387a5ddc1030a5d 0x1e7c4fa83331c46 0x103c5dd4e1f8e52 0xea470e4bbb8822) (w 0x28342e189531c47 0x212c3dc881f1776 0x104416b86fb109a 0x166439687050826)))))) (q (q (q (q (q (w 0x270c5c985f49097 0x15644ee8e1f198a 0x2b2c2058a271446 0x2b2c6f8817f121e) (w 0x2cb4506417f9446 0x14dc026853a8817 0x17d624f866e8ab3 0x21361cb819f07dd)) (q (w 0x2b2e388850f0ab1 0x30925c9c7e71039 0x197c30e4c258e22 0x38ae025853c9c3f) (w 0x2a363098a8d0d4d 0x180a5e9c6fb17a5 0x38844fa4e2d8376 0x38be3c7879d144e))) (q (q (w 0x38c63b78d5d0ee5 0x285439386e50f6d 0x38944d3863d00ca 0x1cb45e983991386) (w 0x28ac5138a1f13ea 0x1e143c8879b0f3e 0x285c5088729143a 0x1ddc506870b170e)) (q (w 0x388250ec9dd02fe 0x1e4c4fa4e338b42 0x1da43968399144e 0x38d62d086771836) (w 0x6fc1528d1713e9 0x4fc4a9823d0316 0x4241078311061a 0x224c297862f01e2)))) (q (q (q (w 0x19dc71a88d110b6 0x1c2c2098411081e 0xcbc17c430d8b42 0x2714188c2d70df6) (w 0x204c07280df1386 0x38bc51389f511ae 0xc3450f878f0f3a 0x1c9c3868a2b0b42)) (q (w 0x269c2a1890f00c6 0x2e1c50b8a1d0e52 0x5fc4ee8777141a 0x103e2878cca82ff) (w 0x2e72317c4e908c1 0x112422e4a1d8dca 0x1b8c37685589c5f 0x5cc5c983169c6b))) (q (q (w 0x38de0d183ea9727 0xbe271cc5c31605 0x13cc3004e3b85ae 0x5fe0bf8a229c7b) (w 0xe5c71fc19707d5 0x390e2878dd89c83 0x8ea696c65f1a59 0x187a722c13f0096)) (q (w 0x171c3004e478c1a 0x392e3cc8b349c93 0x1dd2726cb4b05f1 0x117a3bac4bf0982) (w 0x44c5604e4f80ee 0x394e37687569ca3 0x395624a84990a3e 0x395e38d84450c71))))) (q (q (q (q (w 0x1164388806308a1 0x39665c3872708c2 0x321472dc7771419 0x27d45158a2712a6) (w 0x37a43c287910382 0x32162c185ff0c02 0x182459681c10bc1 0x37a64bc847108da)) (q (w 0x18f450a84251cb1 0x11b47148b87142e 0xe643cd8a1f0e0a 0x160c6f4879f13ea) (w 0x1e444bc8a2b190a 0x32162c18c851bd2 0x287c4fa870517a5 0x1e6c3cf8a2b144e))) (q (q (w 0x217a5e9c7850f22 0xcc416b8bbb0206 0x1c141cc840b10bf 0x243c1988b9b1456) (w 0x16644ee8a2317a6 0x2e6e5e98b2c8817 0x2e6c506870b10bd 0xea46f8485f8b32)) (q (w 0x27d40e2895310be 0x16242ff86090816 0x288c5e98c85121e 0x2d9c515440b93ba) (w 0x27745118bd31096 0x102c2c185ff144e 0x288c642890f17a6 0xa1c6e8440b93ba)))) (q (q (q (w 0x35cc0b9835f06ba 0x65c72083911b02 0x28342e1895301f6 0x207c3f4885b1776) (w 0xccc46b88d11066 0x27d438283991c42 0x1e443cf8a2b144e 0x25d42cc87290f0a)) (q (w 0x243c23480031436 0x21c0b64003990a 0x23a42c581cb02db 0xd1c1af82b11266) (w 0x289c0bf8e4107de 0xe643cd8a1f0f22 0x277419987851456 0x288c3cf89f5032e))) (q (q (w 0x286c4ba8d6c82ff 0xd745e840018002 0x1b3416e82890002 0x35bc6c08ca70eca) (w 0x20ac5498aaf152e 0x1e6c50f817f1052 0x289c39683990e0a 0xccc3c28a2b0f22)) (q (w 0x2774511879f13ea 0x162c0dd86008003 0x11a65658cc482ff 0xc4c23481031419) (w 0x1c3c3068633041e 0x24c50b8675142a 0x2a4c54b8ca70eca 0xfac414882b155e))))))))) (q (q (q (q (q (q (q (q (w 0x5fc499835f0346 0x1cb4199800112a6 0x287c4fa87050732 0x1e6c3cf8a2b144e) (w 0x321448787850f22 0x288c20589c30006 0x160c2ff400193ba 0x288c4ee80030002)) (q (w 0xe1cc83168003 0x19c20bfc7291445 0x1874183840b84ee 0x80c39386e50dd2) (w 0x389431e89a7142a 0x11a6513872d143e 0x270c38283991c4e 0x1e7c5e98a2b13ea))) (q (q (w 0x5fc3c287910f36 0x651189dd0002 0x270a425c7271445 0x17f45e98de508d2) (w 0x5fc3c8879b0bee 0x28ac37f800113ba 0x212c3878a170e1a 0x17cc394417f9446)) (q (w 0x13cc0008a2302fe 0x1dc18640018002 0x285c4d38543121e 0x1ca40008a110e1e) (w 0x1c9a0bfc72713ba 0x5fc515830d8e1a 0x11a628b8af682ff 0x396a425c0f1062d)))) (q (q (q (w 0x16846ff417f82fe 0x450884130822 0x1bec4ee82d70e16 0x10446978a2a8823) (w 0x1ddc506817f143e 0x150c072890e8823 0x450884111386 0x1ca2000c777141a)) (q (w 0x5fc50f84118f1e 0x27d2000c001144e 0x5fc50f80011b0a 0x5fe04380bc8003) (w 0x1af2209c4e90d85 0x8da42fc6c50982 0x451148e9841e 0x243e21484588003))) (q (q (w 0x117a499c43f09d2 0x6ac1f549538882 0x277625f845a92eb 0x27d608d853900c6) (w 0x186a50ac5150a75 0x381430d4a178de2 0x2d9e3788a1b8c3e 0x8ea5cdc4ff08c1)) (q (w 0x4646d14bbb843e 0x2f4e2c2851e97a3 0x32160008b1f1445 0x4fa662cdcb15fd) (w 0x1a422d4d6d80ee 0x11b42768d609adf 0x113c6af4d618f12 0x357e38d85390a76))))) (q (q (q (q (w 0x360610182e3060d 0xc92589c2b71625 0x10c2284da38e3a 0x372e22c8461098e) (w 0x33fa6e8c7150c61 0x1c5431c4cff8e36 0xe9c5954de58d0a 0x183445d4de98746)) (q (w 0x134627584d09be3 0x37fe19a832f1215 0xc5a5d1c1b11745 0x3462363c6cd0d8e) (w 0x2ffa68cc25706e6 0xd0c0ad4bff8186 0x1b9c3bf837a82b7 0x13cc00943438dda))) (q (q (w 0xf2c6cc4e0589ce 0x9dc19f82569b33 0x3512712c75b0eae 0xbe26a2ca67001a) (w 0x14546be48af915e 0x56c0c04d7d8e2e 0x1cb41b28b8482b7 0x2bee2c18afa970b)) (q (w 0x98c3a64e278de2 0xa84267869a9c53 0xd8c71482f69cb3 0x300a714ca971696) (w 0x2e1c4c44e5b8e22 0x10cc215845c9cbb 0x1a942f74e5f8a5e 0x398658f896c8d4b)))) (q (q (q (w 0x1b244148aaf18f1 0x36b63898dac9cc7 0x35ea732c5431301 0x47429e4e67876e) (w 0x39ae58f89949cd3 0x77e06880e103bd 0x30e2736c19107d5 0x74405d4225844a)) (q (w 0x2b044a345058a0a 0x77a4a3c0f10212 0x39ac4b6894700c2 0x251e1018b9c83bf) (w 0x265439487911329 0x1a1438a8bf69873 0x39c639489949cdf 0x2612739c8930c55))) (q (q (w 0x1c3c4c4863d128e 0x1e3c39389910dca 0x251e4b28e71132a 0x16844c2cd1d0c55) (w 0x1c444c4897d0cee 0x79c0f18727170e 0x264461c8981128e 0x1e4c4b883990f1e)) (q (w 0x1dec4ce8e6b12da 0x26720f3ce71132a 0x79c38289950ef6 0x79e735896d1ce2) (w 0x1d924a3c6ff0e4d 0x74c2034c399032 0xc740ef89649a3b 0x78c4bc899d0732)))))) (q (q (q (q (q (w 0x251c735896d03ca 0x36444b8877712fa 0x40c199831883bf 0x7940f181df1206) (w 0x25f44a38e6b12da 0x77e6c889710eee 0x39724b2c7850e45 0x1ca43cd89910cee)) (q (w 0x267439683990eca 0x77c40f88d712f2 0x39ac4b68d9112e2 0x77e4a381e71332) (w 0x262439685a11835 0x79e386870f133a 0x1ddc4be81df1cc9 0x1d8a0efc0e51206))) (q (q (w 0x2f5a4a3c72d0b42 0x36024c4c78b0d0a 0x2a246224bd786d6 0x31166dc8ca117ce) (w 0x24a20efc1df1329 0x79406f82fd06ca 0x77c4b486fb03c2 0x79c4c84d819696)) (q (w 0xbea0f3c79d1302 0x240c735896d0662 0x1bec0f081e51b02 0x240e5a581df12d2) (w 0x186a209c68b0825 0x36440f349918932 0x25b44ce885d12e2 0x1c9c39487130e1a)))) (q (q (q (w 0x240c40b88cf132a 0x79e0ef896903c6 0x240e25382790cdd 0x36060f38ac71331) (w 0x24a63ad85931251 0x36e60f38dab1331 0xbdc1a383571251 0x205c5d38b4b0d92)) (q (w 0x26742d08b910732 0x1b8c389870d12da 0x25a40f081e503c6 0x26040f3899903be) (w 0x1c846dc89711b02 0x2d2c36482fa9253 0x2e441cc8817174e 0x25a40f081e503c6))) (q (q (w 0x26742d08e6103be 0x79c4cc89290ef6 0x36e44b88d811302 0x7841978e6083c3) (w 0x77c4b48db912e2 0x7862c9875a83bf 0xfaa0f1c4bf0c11 0x12142b941e5873e)) (q (w 0x89638e822483cf 0x19ba0efc1df1329 0x1ddc4be492984da 0x44423441df83be) (w 0x1b14260869e88d3 0x308460d49698d7a 0x77e0ef899492db 0x39ba4b8c7811c19))))) (q (q (q (q (w 0x125c72a497d8efa 0x26563828cc29303 0xf9a4ccc63d19b1 0x65c6b943e78322) (w 0x2e9e1998e40933b 0x2e12661c4791ac1 0x1dfc4fb4b858df6 0x2efe0d58bbe93ef)) (q (w 0x32e2241c4850905 0x67c6b24cb98e2e 0x31163c58c4499b3 0x2ea2685c78b1a15) (w 0x1be467d4ba98f32 0x2fa61568be899f7 0x176e2ed84770bbd 0x177e31a86e50c71))) (q (q (w 0x251a31ac7011331 0x1bec5d646398e06 0x26e403a88f8928f 0x26e40328a249333) (w 0x30c60618c30975b 0x26126b0c1fb19e9 0x7dc17d49858e02 0x35ce3bf8ba49acb)) (q (w 0x1d7a6c0c60f0ded 0x14043044db9893e 0xbec70a86169c1b 0x2f8c3154e158dfa) (w 0x3906141828117c7 0x35aa72ac70714c1 0xe043af4e5d852a 0xd410a4e618cce)))) (q (q (q (w 0x161c0e68608806b 0x8ea732c7a109fe 0x352a735c061043a 0xb7c18c4d4b81da) (w 0x168c51f42df820e 0x16844b14e6f8b52 0x177a737ce6f12ae 0x1c2c51d4e718d26)) (q (w 0x2ecc0494e7593de 0x205616b88149767 0x4c00680170031 0x78c30148f591ea) (w 0x39de3bd8ba483c7 0xa2613f82890d59 0xb5c6a4cd4907d1 0x14e273cc3990e0a))) (q (q (w 0x1da273dc03f0086 0x19545954c0f981e 0x77c30b86150916 0x1c6c2228c2e8917) (w 0x35be2158d6e985f 0x39f639985ab0ec5 0x77c2d585af1655 0x3a0638887249cff)) (q (w 0x3072048c1df0121 0x77c6354c1d83be 0x30de0ef8c3698d7 0x123d5c1df0f55) (w 0x77c1e9400583be 0x1ec60ef87b087a7 0x1ff23dac1df0f69 0x77c04a47fd83be))))))) (q (q (q (q (q (q (w 0x1ffe0ef87fe812b 0x1eba3fcc1df0ff1 0x77c3e047af83be 0x90e0ef82428f83) (w 0x3fa595c1df1655 0x77c6bb40ff83be 0x37a60ef8de89aef 0x17620efc1df115d)) (q (w 0xe7c71f48af8aa6 0x3a0e06b88269c7f 0x8325f0c6d317c1 0x118432f8667005e) (w 0x1052742c6bf047e 0x144428f8de301a6 0x8f4693821d0afa 0x29cc03b8b5d1d0a))) (q (q (w 0x18410e823c9d0b 0x1c410f823c9d0f 0xac46db88f914c2 0x248453c89ef1d0a) (w 0x1da41528a850cea 0x279a742c5a9073e 0x3a2658f87270e1e 0x1e3c4f64e8b9b6e)) (q (w 0x3a363948b1f13e2 0x20ac1f68e851d16 0x16a4542819f1696 0x19dc7464e85873e) (w 0x16a454287691d12 0x67c5e1832f073e 0x16a43b386c917c2 0x1dc11f4e8b873e)))) (q (q (q (w 0x2484748c2a51d1f 0x33c06d8a249d27 0x3a5e09f81dd1d2b 0x22da74cca3b023a) (w 0x178c74b80f11cbe 0x5bc03b8b5d1d32 0x248473585a90bc6 0xca245bc0a903e2)) (q (w 0x2eec54d806b1172 0x8fa5ddc71d043e 0x29cc47c8071059e 0x2eec5308677116e) (w 0x3a4c1f688291522 0x7c4745892113de 0xcd41118e8505fa 0xbb41ec8bc3065e))) (q (q (w 0x19d45f08a8b033e 0x16a43b386c90ed2 0x83c11d48b7873e 0x1fde3fb886e9777) (w 0x2c7c49741e783ce 0x397e58f89f090df 0x28a2742ca9b0651 0x87c72b4a298c1a)) (q (w 0x28ec53089ef1372 0x1c0c38087050e4e 0x1da433a88b70dfe 0x24ba45bc39f0b52) (w 0x3a3437f894701be 0x10a41064e8b8e4e 0x2e1c027822b048a 0x1dc230845f005e))))) (q (q (q (q (w 0x279431e8c80805f 0x1bfc33b851f0852 0x1c9c7458e890dce 0xbc26985ef0aba) (w 0xbb403b823d041e 0x224c2d48dff1d22 0xa9446a887f11a2 0xfac111832f07da)) (q (w 0xe7c45b88d71066 0x2502017cb1f033e 0x34c5124dff81be 0x3a1c03b823f0056) (w 0xfb415289ef1242 0xcd4017832f0446 0x22dc46b883307d6 0x1afa017c19f073e))) (q (q (w 0x261245bc27304ce 0x261630586770c7a 0x1eae02c87ab0f8d 0x1f1e3fc87f10429) (w 0x1da273bc70d1ced 0x1c3c5324e8b8b42 0x4c44d4e8d8e1a 0x3a4e5238017001a)) (q (w 0x2d7c18c86dd0c55 0x30e45dc4e97903e 0x2ee61088683074e 0x145c38f81230a75) (w 0x127624e8db89873 0x846dcc49708b5 0x8da74cc4231bc6 0x1d5a74dc23d0046)))) (q (q (q (w 0x21ac2b74e9d8dde 0x93c1c3486b8f9a 0x2c3c540424f848a 0xc5a74fc397062e) (w 0xb5c38583310206 0x29ac1fb87289d43 0x3a9608e83289d47 0x29aa753c0c3027d)) (q (w 0x1cb454e4ea98e52 0x191c214861a953b 0x19dc5b64eab8c96 0x3ab632c8b2a96db) (w 0x29ac3c3870d0ee1 0x192632686491d46 0x3a8e5368dab14d5 0x307c2d087771a21))) (q (q (w 0x29ac3cf8e9309c2 0x11e416588f5054a 0x19dc380847308fa 0xb34533864914e2) (w 0x11ce7548ea3136a 0x11cc31e8eab14a5 0x11ce4da82cd14ce 0x297423ccb8714d5)) (q (w 0x382c49e447388e6 0x7c430e447d94da 0x23d628688448c93 0x230260fc7151b2d) (w 0x12c61e48c181e2 0x117c28082d2987b 0x344608e813e85a7 0x365e01680c5082d)))))) (q (q (q (q (q (w 0x9445298b010c39 0x946325864704aa 0x378a12ac50f17a5 0x4545604b018a1e) (w 0x3a8e08a83229c17 0xd1c1ab835908f9 0xc1a23ec6470c9a 0xc3453542e585ca)) (q (w 0x3aa657883e88c9b 0x29b45b6c63d16d9 0x291c3cd879114ce 0x3abe37d82f89d57) (w 0x299c52386771d15 0xc44536878f0f22 0x20a44158aaf1696 0x2744197847d07d2))) (q (q (w 0x28dc4f5839901ca 0x280c1528777163e 0x1ca4239847914ba 0x29ac3268a711d63) (w 0x24742a18eaa9d67 0x1c441cc8a371d66 0x1ca458f872713d6 0x11cc50182a504a2)) (q (w 0x1934538870114d6 0x39e223cc47914ba 0xcbc152810308fa 0x27aa239c4731406) (w 0x3ac448e4eab963e 0x1c9c3888a3708e6 0x11e44e88b1f13d6 0x26d4535864d14e2)))) (q (q (q (w 0x11e60d883ee88e7 0x1d7206ec0dd1279 0x1fb43fc464d8a3a 0x45c29c47ed83f2) (w 0x3ace37483069d63 0x26d2715c04f1c55 0x19ec595425184a2 0x192c323861c9d6b)) (q (w 0x192e5bc8ea08c8f 0x27445c280df1279 0x18e44678a9701ca 0x1e4c5368777146e) (w 0x291c5c38a5d0cee 0x29c43ce8a670f3e 0x1e1e48e87290f0e 0x1ca43cf8543148d))) (q (q (w 0x1ddc51b47878f0e 0x27423c3c78716f3 0xfac23e8eb781ca 0x24f446b81ab1066) (w 0x27ac1cc80df0ed2 0x19dc3c38a03163e 0x1e3c5338b8714ba 0x29c43bb8a370b42)) (q (w 0x1ca43c88a470ef6 0x27ac1978eb688fb 0x1e1c5018b1f08fa 0x11f42a1891c88fb) (w 0x2de43948791148e 0x24f60f8823688fb 0x83c40989b505ee 0x388416b881511ae))))) (q (q (q (q (w 0x3aac1ac86fb08e6 0x280c3bb8a370b42 0x29c423e8a6d0f0e 0x2de607289d1061a) (w 0x27445bc832f1d55 0x2de63c38a0301ca 0x1bec1ac832f1c75 0x235c75bc8131d57)) (q (w 0x94275cc399153a 0xd7c06e42518126 0x1c4c4f58eb913a2 0x29c437f870f14ba) (w 0x291c3cd8a670f0a 0x280c23e8a6d16f2 0x274412887290f0e 0x2a744678a971d72))) (q (q (w 0x1c4c52e89eb0732 0x1e1c50186ff0e1e 0x29c4396879b14ce 0x1ca45bc8a470f0a) (w 0x376393847d14da 0x18f44da893d0c29 0x11cc37c860b0ca2 0x1cb465388cf110e)) (q (w 0x26d4101864684a3 0x94475c8a5313a2 0x235c40f8313041e 0x291c3cd8a67194e) (w 0xccc1cc81030a86 0x1c4452e89eb146e 0x1c9c37f870f0e26 0x1ca41868a710e5a)))) (q (q (q (w 0x11f453687871406 0x329a06ec0dd123a 0x234c04986a907ba 0x2d7c44a8a97113a) (w 0x1cb433b86511122 0x19543298b2a84a3 0x16e02d813e87bb 0x1d8a239c7011d71)) (q (w 0x302223ec5a50d02 0xd443a346478b0e 0x1cb460d46818e62 0x1e1e15683e88ec7) (w 0x2476356825f0d4d 0x24f602c87c90ff1 0x85e10b87c10fdd 0x1fbe1ce83930ff9))) (q (q (w 0x18824dacc49194d 0x1b5431549d188aa 0x280e33b8c1b13d7 0x18aa085c10b0f61) (w 0x29aa142c285051a 0x12bc35640dd81ba 0x70c30444af8972 0x28de32e87468973)) (q (w 0x82e1bc87990415 0x2992523c7310e8d 0x294e194871d0e32 0xda61b482431041) (w 0x20861aa81f305e9 0x116251bc35d146d 0xd345234a5d89fe 0x29ae1dd832694cf)))))))) (q (q (q (q (q (q (q (w 0x18da536c0dd18fd 0x34041934a71844e 0x95a5bcc6e30e56 0xca41d883b703d6) (w 0x1a9a604c0dd064e 0x1da225ac4ad096a 0x2640284c498cfe 0x1cd419b876698ff)) (q (w 0x29ae38c8a6a9a03 0x188275cc7190659 0x1b643a24ebb8cbe 0x1c641dd8cd69d7b) (w 0x7b40f583249d7f 0x1c641dd87729d83 0x50c08280c09d87 0x1c543498d728183))) (q (q (w 0x32de0838cb6820b 0x95a544c0dd1511 0x3745b9425781ba 0xece06e83b296e7) (w 0x1eda5eac0dd17a9 0x3741b947b781ba 0x2eae06e8baa86e7 0xdb25f3c0dd17cd)) (q (w 0x3745e2436d81ba 0x2f2606e8bc8978b 0x313a623c0dd188d 0x3745714c4f81ba) (w 0x2d2606e8b4895c7 0x4ca1e5c0dd0795 0x374649413381ba 0xdc606e83709927)))) (q (q (q (w 0x305a651c0dd1945 0x3744bb4c1781ba 0x3606e800c92ef 0x2d1260cc0dd1831) (w 0x37415e4b4581ba 0x4e06e8012857b 0x233200bc0dd002d 0x37469148cd81ba)) (q (w 0x350606e8d409a47 0x342a622c0dd1889 0x3746454d0b81ba 0x315e06e8c569917) (w 0x2ea2686c0dd1a19 0x3747124ba981ba 0x366606e8d989ae7 0x3812589c0dd1625))) (q (q (w 0x37468c4e0581ba 0x37606e89889a33 0x24024c4c60d1755 0x2b4e5698915038a) (w 0xc8a712c00d1149 0xe543fe4ec5824a 0x3400b88649d8f 0x3b2627984e71c0a)) (q (w 0x3b2e27984e719a9 0x2922766c07508b5 0x2a22767c78d0f16 0x1dc5cd4ed186ea) (w 0x5c0098e249da7 0x7fc33186209c4b 0x3400b88269dab 0x10141d88b129daf))))) (q (q (q (q (w 0x2c4c5fa4ed98812 0x2fd676c836f1926 0x95a76dc3cf1bdd 0x56c0c34edd879e) (w 0x1d320adc113013e 0x1b6417b4edf86b2 0xd241aa87fc9dc3 0x3b961af892a9dc7)) (q (w 0x236a773c0771919 0x182c30b4ee9835a 0x3bae167823c8c2f 0x95a59ec1191679) (w 0x2542776c2bb058a 0x2382777c1bb039a 0x80c5ef4ef19bea 0xf241e182569de7))) (q (q (w 0x1314263876e9deb 0x2740284ef788a2 0x1cbc401409d8436 0x3be615483e89007) (w 0x95a76bc0131dad 0x1140c143b18762 0xb346e58c668307 0x7a467a899a9df7)) (q (w 0x3b1610e8ec49dfb 0x80c5eb8b13047d 0x3bfe16083b297af 0x8d21d8c3b70761) (w 0x1d92780c21b00c2 0x3bd47514f038cfe 0x2f4138820c9d47 0x28a205ec2390106)))) (q (q (q (w 0x28a638e8df1161a 0x2f603a85010179 0x8da670cce107d1 0x2d22782ce9b041a) (w 0xadc1b643c38786 0x311e76c8c471e0f 0x3b66092811f1449 0x22ea784cb0d0c65)) (q (w 0x64c4af4f0b8866 0x399e7338be69e1b 0x399a787c79b165d 0x2e1c4e64e6785c2) (w 0x2ae40494f119836 0x4340898a249573 0x13bc27d88b49e27 0x3c5e2e388b49e2b))) (q (q (w 0x21278cc5cf1169 0x1e546ce408580ba 0x3c76548852e9e37 0x21c278fc4710bc1) (w 0x1847284f21821a 0x2f965f28c009ca3 0x2192791c06110cd 0x8aa792c06b00c2)) (q (w 0x20cc4534f27809e 0x1d9433a86329e53 0x27ec44d83990442 0xac461f4f2b949e) (w 0x3cbe12c86a89e5b 0x23a615281f111d1 0x1cd416e8d8f1a0d 0x21616180849b1f)))))) (q (q (q (q (q (w 0x187c30e84250815 0x1c9c65286e51d66 0x8443154f318406 0x195c756467b8cf6) (w 0x3cce08688a49d5b 0x8f279ac65d1cfd 0x134c607496f92de 0x3ce627988ea9e6f)) (q (w 0x311a64ecc9d1945 0x10943104c47839a 0x171445a4f3b8cc2 0x175c78c4f3d8b76) (w 0x33861ce8ce09e33 0x117423084bd08a1 0x3d0633a85de9e7f 0x3d0e27384f31169))) (q (q (w 0x36c0678f23027d 0xe743e34f458392 0x187e372861e9e8f 0x219a790c1131e41) (w 0x32027a4c113021a 0x7c45e54de19bc2 0xa46148822a9e97 0x1ab27a6c23f0476)) (q (w 0x28927a7c4d3054a 0x104c2284f5185d2 0x3b9c5b98ed29ea7 0xf1c5ec4b7389fe) (w 0x3b4e27688b497b3 0x3b9e5cc8ab11c65 0x87c51483c90659 0x28a627c86088793)))) (q (q (q (w 0x22d27aac4f50d89 0x1c2c4f34f578b76 0x17247164f598e0e 0x3d6e0f98b2a9c5b) (w 0xdb60e3836d0811 0x1ab27a0c4331e81 0xac41f74f5d89c2 0x1c741e44f5f8366)) (q (w 0xa9e1538d168793 0x16262bc85891169 0xe16b832f0005 0x3b1a7b0cc4d1495) (w 0xdcc5854ec7871e 0xe7c6da4f638b1a 0x31f61588c7c9ecb 0x2bfa6efc1611bbd))) (q (q (w 0x3afc53d4f678cda 0xda27b4c5990b66 0xec4201426184c2 0x3dae03a823e86d3) (w 0x3db6086811310c5 0xe4c1ce82ad0f8d 0x2f5477f84049edf 0xa4c5a24eff8372)) (q (w 0xbe413082fa9ee3 0x25c64b88a8884c3 0x132c6544f738ee6 0x328a7bac7370ee2) (w 0x32a41e783711ece 0x3d9e14d869a9947 0x274a7bbc6671511 0x3ddc57f4f79994a))))) (q (q (q (q (w 0x1a1c361497d92fa 0x2d74589823c8d0f 0x307e3498c1e95ff 0x391a5aec07716b9) (w 0x280a723c42d040a 0x31aa7bbcb5f155e 0x892635c1670102 0x3c2431b4225852a)) (q (w 0x3dee22085de852b 0x324c1be8a89183d 0x3df6029845a983f 0x3c126b0cd610761) (w 0x34b46a04f058432 0x2ede2128bb69a5b 0x95a343c4e90d0d 0x343c3af8f7f8cce))) (q (q (w 0x343e3ad86eb0e76 0x3a127c0c3c704ad 0x2d4c5f04e858e3a 0xe645ca83eb17c3) (w 0x3e160d189369f07 0x160639c85810eb9 0x2c1276ec3c71db9 0x16345854f87955e)) (q (w 0x2fde34d8bf69617 0x31963ab8c6511d5 0x17fa621cc431795 0x1d5a7c4c4e70b8e) (w 0x36d27c5c66b0b2a 0x12644754f8d9032 0x3e460e580ba9f1f 0x1d5a5fbcf7517ed)))) (q (q (q (w 0xaa47714f8f9f1e 0x3ad633c8eb49f27 0x165427b80870951 0x1182254c66b084a) (w 0x3dd42dd88b509e6 0x165638a877f1952 0x2f0a7abcf570c05 0x3aa417c4be197c2)) (q (w 0x1282754c2d70732 0x1c446c944a18052 0x3c8608a8f209f2b 0xb7a73ec7031cf9) (w 0x1c2c65b42df8e16 0x191e0dd8646996f 0xa7cbc1d11be9 0x1bf46b240038e0a))) (q (q (w 0x205619788149acb 0x9425b6c70116d9 0x1c0454e42518c7a 0x301637d8c04953b) (w 0x30223ec70108f9 0x1bec6c140c18a1a 0x360e37d8ede8a1b 0x3cc2600c6f91801)) (q (w 0x1c2433d4edf958e 0x38a637d8e288cf7 0x2ee273cc32f1cf1 0x3c0ad4bb98e0a) (w 0x3ab631f8eac82b7 0x3dda1eec63f07b9 0x190475a463f8e02 0x39061088e409d6b))))))) (q (q (q (q (q (q (w 0x280a325c3310c95 0x1bbc5bc4a038e02 0x363e1d18d8e96f3 0x3aa2621c63d1885) (w 0x72c05e4ea9865e 0x2560c78094817b 0x212245c6430915 0x11dc0ad4085836e)) (q (w 0x190e3848e4082b7 0x36f26c7c7051b1d 0x4146b94e418f22 0x10cc22c41059952) (w 0xf4665183d09953 0x3632648c18b1921 0x1cec7bf4ca38382 0xdcc6c6c75b0ebe))) (q (q (w 0x13a434786c286e7 0x6d4790813e9e63 0x3dde58f89f2836b 0x3d927bfc9791379) (w 0x2a9c40c8f998b66 0x25e46c88a0a9f37 0x1d6449484089f3b 0x2af655e87289253)) (q (w 0x3e6e1cc832f1f35 0xdca78bc5bd1e2d 0x130c34e4f9f9db6 0x14404e845f0bbe) (w 0x3d5a04ec4490442 0x17146c544c383c6 0x1dfc7b084c30b12 0x2f841f544c39496)))) (q (q (q (w 0xc29586348b13 0x235c468881f1126 0x18a469980028a57 0x14ac6da85270a52) (w 0xe6430586770c7a 0x6ac0d888fe8a57 0x1dec38683d097c3 0x3d5e2198f7c87a3)) (q (w 0x29827b0c67f1a2d 0x3c5c3024f7d8c16 0x1e3c6de46058376 0x39262738e489f43) (w 0x3e8e37286f3064d 0x105a7d2c3991345 0x32fc12b4fa78892 0x1a146364cbf86e2))) (q (q (w 0x31b60f581ef133e 0x4c00b800d0835 0x3eae375875a9f53 0x10f279ccf3908c1) (w 0x44c7994fad9086 0x3ebe07880029e67 0x295a7d8c077123d 0x3d843fe4fb38dfa)) (q (w 0x3d861a483550fde 0x208417a81f703bd 0x3e4c7b04fb58dfa 0x3ede3f785889ec3) (w 0x3ee652b8e411481 0xd1c1ab8b0b1281 0x29cc6c98a489617 0x3ef639c88ea9f77))))) (q (q (q (q (w 0x150c4dc8e411359 0x22d27e0c9071f7f 0x13bc3004fc38a22 0x15f42c78ed689df) (w 0x3f1e1dd8f749f8b 0x1b0a7e4cc1f1589 0xac58446898d12 0x324c1fc86889613)) (q (w 0x1c7427f8b151a1e 0x180a344c7990b0a 0x2b244af8c4d1e2e 0x343e5038a4b0f32) (w 0x237e39b88df1551 0xfba25cc5010971 0x3e4e3f783eb1f26 0x3ba7e5c60d1739))) (q (q (w 0x1ce42888bfb1bc6 0x10147b884089f9b 0x3a6c139820c9ee3 0x90c1d74fcf846e) (w 0x15f42c788b4875f 0xa4e14982569fa3 0x150c7e9cb1f1495 0x3f542a189e29fab)) (q (w 0x1ce466588b49fab 0x2f141c34fd78dda 0x1bd417388bb1996 0x9dc77a832d0de6) (w 0x3e247eb875b0eae 0x366c4cb821f0e3a 0x5ec56b43878b0a 0x1bc79c417b962a)))) (q (q (q (w 0x3b647eb842b1c8e 0x16146cd83871f12 0x5ee2c2838702f6 0x3eac7eb84411175) (w 0x398c2c443878eb6 0xcd42d9839f1c7e 0x840774bc5832e 0x389c2118bfb0b2a)) (q (w 0x1a4c2dd8f63116a 0xf2c6cc8f750ee6 0x2f1453d873711be 0x5ec4af8387068e) (w 0x281c4ea89970e3a 0x2720bdcd9b0b0a 0x35c0748a25175a 0x366c1ab8941013b))) (q (q (w 0x2766cd809c870f 0xba445d8de31f4d 0x3ed22cac6f30dea 0x1b645578b4b1e06) (w 0xfac5e188291056 0xe3437e89410346 0xf241968a57013a 0x1c740788101070e)) (q (w 0xcd45118a69043e 0x16545398b4314f6 0x1a4e6cd89970b0a 0xe1c4a080e91db1) (w 0x23e21c3cd9b06ae 0x14c02a82390586 0xbd409d8fb503e2 0x2abc5a587d31e06)))))) (q (q (q (q (q (w 0x20a4415882d0db2 0x1bf40d183eb1786 0x295c1c68ef51282 0x1c741e4832d013a) (w 0x265c5118a69043e 0x366c5398a7b066a 0x14447a1409d870e 0x10ac0378de308c2)) (q (w 0x2d0c349809c865b 0x14a409d409d9b36 0xcb476c809c870f 0x281c2c289970b2a) (w 0x1e543bf8d9b13aa 0x35ac6a68a82813b 0x177c5a3845f0dd6 0x2eb42248df11176))) (q (q (w 0x161410f832d144a 0x366c1ab894101ae 0x29ec04e895f178a 0x281c0bd877f0f2a) (w 0x27ba04ecd9b13aa 0x3f047ea809d1c82 0x5ee2a18a4a813b 0x31ec58643c99b5a)) (q (w 0x3eac37786331176 0x165610f871d0eb6 0xc9474d803f1ea1 0xfcc1fc8aff169e) (w 0x1a242ca836f1926 0x16147e4821f0e3a 0x36b44cb879917ea 0x1e4c6de43c98792)))) (q (q (q (w 0x2741e489ef0b2b 0xab43f7409d9f82 0x1bd44ef8e9c8793 0xf241f846898dde) (w 0x1bb46cf43c987d6 0x412332c6651996 0x1cdc38a877f0b92 0xf241208ee2820b)) (q (w 0x17463f42419f26 0x1a4e1cf85888793 0x24823e9c2d905f1 0x27604e890b163e) (w 0x10a4416c50108c1 0x144c70380ee9177 0x1e642c28dd90dda 0x5440b6866e93bf))) (q (q (w 0xb0c15c82571a32 0x31ee06b8a2482db 0x5b43068f09184d 0xb3c38782390572) (w 0x35c44d82210472 0xbec1a381f101d2 0x5b62c9898305f2 0x265c4af810514f5)) (q (w 0xfc2082c5851c82 0x34661aa82f504b2 0x180423084231e2d 0x16144af88f90a02) (w 0x235c3b34d4d9c82 0x26646a64d6b903e 0x292c503818b035a 0x25045b78c7a9a9b))))) (q (q (q (q (w 0x192c1f78357054a 0x161419683311a9a 0x20a41cc85431496 0x40c50380031526) (w 0x3eb47714b6f813a 0x338c01984bb0a5e 0x4ec1f787691516 0x65c5e285b302ea)) (q (w 0x1ee441488d716de 0x2a4c40f87d50fce 0x188c0018399103a 0x27419881030e16) (w 0x192a5b7ca0714d2 0x2c2c5e2c397032e 0x292c5b78a7b020a 0x4162a1809d140e))) (q (q (w 0x3ee43068e471e55 0x5b406b86c90dfa 0x68c477893700ea 0xcc416b818b035a) (w 0x1c8455f879115be 0x3ee2585c7430e1e 0x1b2437e8f2b0c1a 0x35c0db816d01d2)) (q (w 0x14c158893711de 0x192c09d83ef06ae 0xcc416b870b1616 0x2d2c1cc8fa11f76) (w 0x20a440e87d5102e 0xc40f88d71526 0x2afc56f8791149e 0x40c3a1870f0e42)))) (q (q (q (w 0x2ac3e5809682db 0x1da467180330976 0x5d409d83ef0482 0x5b44ac81970b66) (w 0x1f543f3882911ae 0xe6440e8a93103e 0x2afc5278a450006 0x2b7c3908fbb0f22)) (q (w 0x1d0c082870f1f42 0x27419881030e16 0x32d43b340978a86 0x207c50788d7068e) (w 0xea452b8ea10dfa 0x343c53d89df0b66 0x1e642c28fc9065a 0xf642ca89971496))) (q (q (w 0x1c2c1988543012e 0x150c4e44097813a 0x27543878d93013b 0x2caa04bcfbf012e) (w 0x25c49040ab8902 0x3bbc4984097970e 0x5b62368f1e820b 0x11fc00980170829)) (q (w 0x281a120c431085e 0x7347b8442f866a 0x1ce42888bee8863 0x1e6421844bb8b26) (w 0x40c18d443186fe 0x11b423885d88637 0x159e2b38b2a8bb3 0x142507c2b111c1)))))))))) (q (q (q (q (q (q (w 0x1136226863b099e 0x3a7a585c099016d 0x13040094b6f86ae 0x10545e94bef892a) (w 0x5c23f8419196b 0x343e0098ce3801a 0x35363ca85851629 0x36664908e8f1371)) (q (w 0x147a6cfc7191f8d 0x36f62be8dad8a22 0x25f26f8c0d310d1 0x1dc5bb497d983e) (w 0x1b9c37a83249c83 0x3a6e03a823c9cc7 0xf5a74ec1fb060d 0x24ba1ebc2450492))) (q (q (w 0x240274fc9db06ae 0x3ba784c1090206 0x3c7e3358017001a 0x3cae37b80c705d5) (w 0xf3e39b83cf1ae5 0x147a703c5931c0d 0x132c3604f398dda 0x3d462dd8dfa9e87)) (q (w 0x36322ebc5d71db5 0x13a422f4d8d9926 0x15f42c78e929ec7 0x3e4e1df8dfc9ee3) (w 0x3c1612282cd1e09 0x3e4a7d0c1d303c5 0x7142f046958d2a 0x132c2ff4f938bfe)))) (q (q (q (w 0x3eae22084e70c62 0x3ba7d6c4e70bfd 0x3eb47e14fb98186 0x144c5d64fbb9bb2) (w 0x26e46658461065a 0x16144758f8f093e 0x3a743378d88865b 0x161447586ef06f2)) (q (w 0x3a7627985fe893f 0x3f5a574cae91d41 0x161437186eb1f56 0x3eac19687569f57) (w 0x161452b863d14c2 0x1bb45e9432d94e6 0x3c7c7298bd29f57 0x1062729c5850482))) (q (q (w 0x3e2c0098f1f88fe 0x2f4c06b80e90dda 0x3d2a376c2411ca6 0x398465f4e53910e) (w 0x3e2e02481869e97 0x3e025b9c1d316e5 0x5aa2ebce090bae 0x1cc2304f818136)) (q (w 0x3ce679c875a9f7f 0x11726a1cd4312d5 0xab47634fc18886 0x15ca7e1c3f107d6) (w 0x10d456145738fee 0x13ac76b4fc78cf2 0x19dc73e4fd589ee 0x37c60718df09fb3))))) (q (q (q (q (w 0x3f6e214807708c1 0x254a083c1070215 0x1bc45db410b89d6 0x2ede3be8f9e92a7) (w 0x18a27cfc2f31795 0x1f1a296c6db0a5a 0x1e5c59846db8552 0x1172598c3791ac2)) (q (w 0x1dc06984291f4e 0x125430d4e479c8e 0x7a472344958932 0x39448c4fa79f96) (w 0x254e4a98cca9fbb 0x117425e84510026 0x10a403b8fdb1b7a 0x3f8600684189fbf))) (q (q (w 0x1992751cea303b9 0x38c5b346658b0a 0x3f9608180029fc7 0xd0e3bf83cf0685) (w 0xf3e230804308b1 0x1b9c64983f31af5 0x137c3534d7b8dea 0x378c6bd8f389fcf)) (q (w 0x3ce26bdcbf5005a 0x161424f83790846 0xd5c7364fe98f32 0x18d42938db49cdb) (w 0x3c8e0698f229fd7 0x3fb65af8aaf1fd5 0x3fbe27484f50019 0x2e727f8c2ad0d51)))) (q (q (q (w 0x281a7f9cdd90de2 0x26e27fac78f0f2e 0x6cc46d4ff7958e 0x3e944de48db8356) (w 0x320e2878c829f4b 0x10527fcc50f0a6d 0x1a7c45b4ffb804a 0x3ff6122846d09ea)) (q (w 0x17ba7ffc6e50e4d 0x1e6c53a45a78b4e 0x1a8c2865001949a 0x204c55788c90eca) (w 0xb5c17c8ea91012 0x400e382872d0df6 0x40162de85770c01 0x13ba7f1cfe30a3d))) (q (q (w 0x8446f044ef8b8e 0x317a6f0c705074e 0x388a62fc6e30dd2 0xdac6a04e238e0a) (w 0x4ce6508c4f0266 0x3e3a1b5c6e51755 0x15e439c84ff1bb2 0x313e2bc85ff0a22)) (q (w 0x55a355cf290d55 0x329451d4ca184a6 0x258c53f89f29a83 0x65c46e4a7f9416) (w 0x65447348dd835a 0x32820cac8dd12a2 0xdf43af4ca1802a 0x16e46274f298cce)))))) (q (q (q (q (q (w 0x3c12804c799200f 0x28415186971e36 0x324c10c823d00ca 0x1c743ad83f307f2) (w 0x15e459a84770e32 0x7540e287990e72 0x8f4032812e8143 0x8645a7832505d2)) (q (w 0x1d6c1f983f91926 0x37643078fcc8d2f 0x74c34b89aa9e37 0x15e43cc9009038a) (w 0x144478d46978e72 0x15e459a8697012e 0x15e60e987990e72 0x366c2bc80a11371))) (q (q (w 0x26e2050cd9b132e 0x1e646cd899717ea 0x1ce470380a10af3 0x2b1c4cb40a18f32) (w 0x2cc47828d8c8d2f 0x3ce2782c5850f32 0x33d41bc8d890c32 0x9230cc5850f32)) (q (w 0x3eec4ef84e7098a 0x1bb423685850f32 0x2b1c05087990c32 0x23441078e728c33) (w 0x1b8c5bc86770652 0x332c4fb88eb14f6 0x35ec07785130186 0x3c14196868914e6)))) (q (q (q (w 0x295c30585850f32 0x395453089b9158e 0x3da430c81cd012e 0x15e42f183d91592) (w 0x100a196cac70d2e 0xde46b0873b1626 0x18641968e4b0416 0xcb634b87990b0a)) (q (w 0x1ecc19286e318b5 0xec42018d2d05a2 0xb841bc8799040e 0x1d0c77e8ba919ea) (w 0x81c2c2820a840f 0x91467f8228840f 0x1c7c0918c090652 0xcb44d582e9001e))) (q (q (w 0x8a621f85368417 0x26ac168ce1301dd 0xcb410585850862 0x78c23f420b840e) (w 0x16141bf81cd093a 0x544bf825505a2 0x81c10584318f32 0x3eb2103c0a1065a)) (q (w 0xcb451d420b8b7e 0x127424f4579958e 0x1d0c77e83791662 0x127400b449f8f32) (w 0x30e419385bf07e6 0x2fd416882e90246 0x95424f8431188e 0x1e6430c85790e3e))))) (q (q (q (w 0x81e103832d0142 0x1b0212ac88719e1 0x16fc11442d1898e 0xcb62df8d8a8453) (w 0x351420a8d0d14b9 0x10c60098017001a 0x338a24ec71f1cd1 0x2f44626858503c6)) (q (w 0x81c0e980a10f32 0xcb48038d0e8143 0x81e0e98799189a 0x32d400985850415) (w 0x4b2105c799200e 0x11fc1968ab7038a 0x143c105432d8022 0x401c10380a1065a))) (w 0x2078f32 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,11437553318590417379350),(2,1769950938648330244),(4,963870386419851397),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,15975186632399147565061),(18,13960265861),(23,4685909879624235917343),(26,1324087980348203017),(28,108203214755541699262603271),(29,178126320082948),(45,720660063086321799),(65,7674638256169058181253),(66,6383334645262242160775),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(74,389300641935232441916208542080267184160785),(75,1139537711398584407),(78,1008905278416388121),(80,139103321989303),(81,131401304367238),(85,507587455961990950708201242668),(94,564568666633107321234807562385),(96,15827698255900247826451),(110,631425591254550762235765325996),(122,93696104730989123407650835),(127,14647012062339038109700),(130,8301899612812734611484),(131,14647106643980540108804),(133,127007485730952),(147,1117010915759415428),(152,963870386419859607),(153,633898146196650609570183643295),(167,67102393472023290916814995),(170,9224371956933029240979),(173,67103020661321796974485639),(181,8154397717272777048200),(182,1144036915261579422),(188,62870636590030026458628232),(189,136354474942489),(191,62871706577752443885592712),(193,67102393472023290715431047),(202,864777999537676313),(218,5866771764702901993526),(239,419247152002633912475250924964772883513348),(240,1153060609606516893),(241,1153045214430617760),(242,96718751334932021088878623),(243,2515281262251981717995589676318748),(252,1315079681447600132),(259,76472860093844547622289540),(260,810742502202318980),(262,1026919682631049348),(266,1324087980348203014),(267,32040297616812779986280454),(273,1376313),(274,1040457420286337199),(276,1108009217821393103),(277,1035927981531652230),(288,125908712800453),(289,1806001728584532012),(293,77380144857956366622785709),(295,864795044384989340),(296,108505778346419773397311553),(298,126034796825896133352792132),(299,102266259734690),(304,419248481433552829839782983538869195358236),(306,130870204740245898366582796),(322,108203214755541699262930991),(324,13577312602188096593959),(325,93696104703966975552249871),(327,128452426897000134244352014),(328,1035927981732978822),(329,860289795288826018),(330,76775866424604137023193254),(331,1107986125795221654),(332,113260906135695),(339,2576138394884560044429112944885777),(350,869296994543485073),(360,77380144848943670346965168),(361,594279228240111296478551834760),(367,11437373169657520111635),(370,103366241058963),(373,837769598330101906),(378,1387141674337476644),(383,136905774579798),(390,2089209),(392,11363757335096659992629),(393,11437260579666835849238),(394,93695551342177711003418671),(397,819741999438700567),(401,104465886920854),(405,1121500773102297238),(414,1270082716897075218),(417,77078356066364783519350943),(436,77378373745326066140283042),(437,9298271534214339461316),(438,77378373691277921869865113),(440,1139514621721690274),(441,77380587593326032367927453),(445,77380661420849020926410911),(450,5152281742740121736583994464714894),(451,84628312646242003098738696),(456,96718677547955176494858271),(471,311992928758686608703401328670),(472,869299743725289634),(473,869299742987010207),(478,869282149525799048),(481,860288146021327007),(484,59848063818106017361830023),(485,1148522920622260386),(487,13960249479),(488,42374274431837276079937585243319869602),(489,1842008532686258180),(490,1144019871287582878),(491,1144019320927789214),(494,279807395833728110513388732462),(498,14130777986341454708796),(499,26296534901074886576562205),(517,1135039063399170237),(519,16980304077),(520,16980582641),(521,1153061708514320560),(522,887298196832829572),(523,896305396087570564),(524,950348591616016516),(525,124804368744580),(528,178125984538628),(531,114362967720069),(535,1116998264529788953),(536,68010121102126211715580016),(541,1468220762757849094),(542,1468229558850871302),(550,609136323133350497794323972231),(552,1035945575865442438),(564,127008022667411),(565,15053020595190753755202),(567,923326993851793540),(569,38388006967746290789048373),(570,932334193106534532),(572,96717644530288698027540505),(573,986377388634980484),(574,14093884496543895789647),(575,119860593524899),(577,37783433336941040001228877),(581,3969690555134157295794631275832246199942234148),(585,126941195970631135958433804),(586,125909249695949),(590,968389381894627481),(592,108313439338637),(594,1035950524204638342),(596,1139536613564719249),(599,13577312602189103489072),(600,108203214755541699263078479),(602,13577312604388730724423),(604,1153045214430224529),(605,1139532766213562525),(609,1148557009844699232),(616,8781650092015765151889),(626,277330608654923736974124138512),(631,8302025738897511932049),(642,72846082459332233862955144),(646,14020088513050138124341),(652,711649014467035166),(661,2576158207668988381890030942478389),(662,886400735498763035596999549011),(668,122060220711062),(671,140202162249863),(679,968378385771675798),(680,129661795582611912733114394),(684,1108007568553951367),(691,17614238568165740544017971682778382365),(697,307041169708493860410606764060),(704,1139540462795194525),(708,2576153250165031468994611361783840),(714,139104932913345),(723,106389051208812818512216095),(747,77380661380295180246335647),(748,1008928926440464542),(749,1144037465621446814),(751,130857387475110),(762,1080994217999245484),(770,633900261816956547207403921565),(775,15436906723),(779,107598678058758090038738980),(783,135805055565988),(791,132505044287624),(794,13208440776058035019846),(796,14093884498193632993367),(799,124826276857169123925016614),(801,886458763716739079472035536943),(803,1013428127618293917),(804,129757741858853),(805,215421214167891416914290016281),(806,1139548160517513404),(818,139104395993293),(823,1080994217999302828),(824,1135039063399170220),(825,1135037413527748780),(829,108203030288100962167349295),(832,14020088509751603191861),(835,1153054011261837488),(841,2576153250165031459985212882288671),(842,9445881507353221144751),(844,1144046262788341934),(845,1080995317645164718),(846,1144046262788145326),(847,1144045712428351662),(850,871543943833138935718927015968),(853,11843318662559812943920),(867,11437508280944943357974),(869,11363568183911840456729),(877,2292174748148151892795913272614918),(880,128150638416193211930918962),(886,633901773121827541579378098328),(914,139104933036273),(928,1144052860663316666),(945,14093884498193834369118),(948,1720444884026638398),(949,1445725306757038142),(954,1153061706366836926),(955,2040023),(963,96718234826099057001693229),(981,2435051291319650533380),(982,1148555905367113890),(983,1751958533056086060),(984,1787965337157812228),(986,1823994134176776196),(987,77682782100701645718757512),(988,3514711),(989,126035128903311657187868725),(990,103670074928321627548999702),(991,3514653),(992,1769972931565568044),(993,11843318661460032880688),(994,124826092412252981700476978),(995,32038674285319895036256262),(996,3252489),(997,3318031),(998,14352044320389790793794),(1001,11363716799951167488053),(1002,3514649),(1003,3547417),(1005,3318043),(1006,3350811),(1007,3416349),(1009,138548733771828),(1010,3547421),(1011,3514655),(1012,3547423),(1014,32038674276312695781498884),(1015,14905541226988472623148),(1016,3252519),(1018,14499618272979467206722),(1019,12876304794493026664514),(1020,1783483730447679532),(1021,14942340130748496445506),(1022,1819512527466643500),(1023,1842030525603495980),(1024,124826092304153396034289690),(1025,126035128804232467466305562),(1029,1144031964371361887),(1030,3449141),(1033,3547445),(1034,38388006895667805359087654),(1036,3137847),(1039,3547447),(1040,11363649248705334648877),(1041,118211594346631),(1043,92368775725188),(1046,123708212650120),(1049,3547457),(1050,3187015),(1052,3318085),(1054,3219805),(1056,3252551),(1057,3318087),(1058,126035018231867610875183154),(1059,127243944051482240049889330),(1060,14610298737421724516418),(1061,93697322468302865973043250),(1062,96717644530285399425548319),(1063,3318105),(1064,3318109),(1065,15503966423),(1067,2810177),(1069,3449175),(1070,11437553318590417379366),(1071,1153054011597381808),(1073,864771401797632064),(1074,1134987379439861884),(1075,1143994578694602878),(1076,1080944183911415920),(1077,262472305979671133941301526556),(1078,963850593599782998),(1079,136899667083292),(1080,819735405523927094),(1082,12950091770787864870978),(1083,1035908187637710950),(1087,3514721),(1088,684627416702812184),(1091,3416421),(1092,3449189),(1093,3481957),(1095,38388006967746293205008422),(1097,3449191),(1098,3481959),(1101,1008886589873487968),(1104,2393604140929220610521119093817382),(1105,3481969),(1106,810728206269186100),(1108,9408852909568585900192),(1109,38388006967746293204910118),(1110,1134992872366907445),(1111,8265145769249180598430),(1112,15369633928),(1113,132506520920200),(1114,136354073264332),(1115,1085498366040055973),(1116,1116993323170717828),(1117,125909182062728),(1119,14056927951404959334448),(1120,130871791421452713095258162),(1125,3137893),(1126,1148541615004549255),(1133,702640713217089569),(1134,711647910324084761),(1135,1153061709319733421),(1140,92912021200933),(1141,77380587633869427754893516),(1146,1032478869355459468289835941907),(1153,131957302001805),(1159,15369633990),(1160,2576175538829464527169595507990557),(1166,13577312605488242360365),(1172,5192923331761425220952177470046368),(1177,132506520838351),(1182,262460819450183652363227676676),(1187,314474553264218049226603929629),(1193,16980418765),(1194,689133764974657566),(1202,140204444664033),(1204,77380624486822979638263982),(1206,13245334269153927553118),(1207,8412526038464355958916),(1208,9408979014204631015586),(1210,96717644530288698296041501),(1211,9408663734191759048854),(1212,17114800353),(1213,11275542662),(1214,77380661434357071432130722),(1216,140754468610253),(1218,38387564200851427920691238),(1220,9298240004069145542852),(1223,8855473082259450224692),(1224,1031448573509214404),(1226,14093884489946423025695),(1228,16644120592),(1230,86441664383096057816621070),(1236,1144014365272825887),(1242,63477898215840277688793395428265082942),(1250,810733703222796349),(1256,1062975419496824969),(1262,1004416529646256264),(1269,108203399286036679835312166),(1274,7933032305682778628231),(1275,9408979020254294057170),(1281,945894393560867997995703713830),(1287,756683909819277361),(1289,35062058795060036347797535),(1290,1108007568822427798),(1291,129757741736132),(1292,824251101054427268),(1293,8449626707038980866180),(1294,16577765540),(1296,6752319063033396625460),(1298,136349240836228),(1300,9445818456959310471328),(1302,9445881489758954578080),(1307,114852565098911131977130029),(1315,14020088509751603200059),(1321,6752310062980900307046),(1331,14020088509751603241019),(1333,1148524020133937302),(1334,76473819180408546650243222),(1336,9076838540037124972679),(1343,6491000004743646176825814213394464),(1344,96716463916146683877253149),(1345,76473782579684604398510133),(1346,14093884498194169839678),(1347,14093884498192558907423),(1348,1148524020670759074),(1349,1720444882952806462),(1350,2353039321721917269672125079879748),(1351,1148536116574019782),(1352,3383639),(1353,3383607),(1354,14093884498192760234015),(1355,3416445),(1356,14056855885013754445856),(1357,130857387319462),(1358,14093884498193834369086),(1359,1153061708313116883),(1360,93696289450634738238152726),(1361,106692389477358200485765142),(1362,8302039248048467902494),(1363,93694961032856553415680031),(1364,1153061709319864540),(1365,1148539965200285846),(1366,140202162249881),(1367,3383679),(1368,3137917),(1369,314474553190408551085539557407),(1370,85838345315539250143535116),(1371,123709488226454),(1372,13614260143428863828028),(1373,2535603292889062664220725840937040),(1374,139104931807296),(1375,1157562001754161216),(1376,1013397337601654920),(1377,108203214782563847118823494),(1378,1148557007965921468),(1379,16980582625),(1380,1116981224716894238),(1381,136904097587335),(1382,3121473),(1383,141295700901952),(1384,9408947493956987871391),(1385,869283245211238424),(1386,5645379301272462032926),(1387,1153054010859307228),(1388,1148557009375428796),(1389,1148557007965921461),(1390,2576175533993503016825790451154975),(1391,17114833145),(1392,9408979012007419617453),(1393,633902378027486230457500319903),(1394,15348127970173423058976),(1395,7932847631706153353351),(1396,2352974934330993490893130210623513),(1397,77380661420849022000488638),(1398,1148518521434792086),(1399,1148518522240098454),(1400,2629941),(1401,160950945671164982053652693024),(1402,15827743316089871400992),(1403,127008023134358),(1404,14093884498194169970782),(1405,15101214925),(1406,14093884498194169970750),(1407,869296994006646920),(1408,14765711493),(1409,122060220391559),(1410,14093884496543291547703),(1411,1153060607929073872),(1412,15369781381),(1413,62870046294216368882516103),(1414,1144046262788087982),(1415,2629943),(1416,10268082204),(1417,869296994543542434),(1418,1153054010859290784),(1419,11275542580),(1420,14130714927699797540944),(1421,3023207),(1422,100065826226228),(1423,2039991),(1424,314456417052422382028715196441),(1425,139648245415988),(1426,14130498728526183006240),(1427,13171484234767120597040),(1428,131951663906868),(1429,262470492037476332793191841836),(1430,17181909207),(1431,17181909175),(1433,968383332164452484),(1434,9445872513898734166197),(1435,9445881489758954447001),(1436,1148522370866495638),(1437,896309245586243719),(1438,855784545856987271),(1439,1107989974219931795),(1440,9445872513899069612189),(1441,139654620700759),(1442,77380587498732848208527522),(1443,13758939272),(1444,105015844151461),(1445,3416373),(1446,1108003719927292039),(1447,855784546259771542),(1448,9298023808193663434908),(1449,3137857),(1450,314474552120375780576875249695),(1451,314474553190503135476223541328),(1452,6641553030194527731764),(1453,725165861937872960),(1454,11342733465),(1455,3383655),(1456,14093884494344469831742),(1457,116010759012502),(1458,9335052421375286984858),(1459,8449559153044570308740),(1460,140204712927420),(1461,9445881507353287975065),(1462,38388006967746293205024816),(1463,2393485282362995064632699156406294),(1464,9445818464105330745541),(1465,9445818456957498237081),(1466,968374537145335958),(1467,1085473624411127944),(1469,3121461),(1470,14056941434712560672818),(1471,37783433305391100577857565),(1472,127008023117960),(1473,11400650854583918886972),(1474,14020097521897922011165),(1475,2040039),(1476,11843332145867414478898),(1477,106389051217826614903808017),(1478,87971199107217),(1479,3121463),(1480,93696436785893249061896230),(1481,19608019637851744244579809760379093014),(1482,314456417236916848212670988320),(1483,2576175539735826751411898984890400),(1484,14020097521899197399100),(1485,132506252247176),(1486,15369781412),(1487,11474437830878757224508),(1488,309521885637763895933809229853),(1489,711652310518341665),(1490,9445881522749001547998),(1491,11806208974138932191257),(1493,9298240002969432588484),(1494,136349240860804),(1495,93091568025198314727579684),(1496,15385147574505182167100),(1497,63145550647122476797166260155119534116),(1498,1139531116677685405),(1499,631425893485965129096285642909),(1500,38387896242220013063675951),(1501,92919739514919),(1502,8855464076159572877366),(1503,309521886338924824917369618461),(1504,2352920464969264934159934936088608),(1505,287221736446443473408195182624),(1506,26296534923593984560586777),(1507,1153054011731607725),(1508,77380550699847784177729740),(1509,107598678099293235598630948),(1510,2535603292888877994092713793224736),(1511,309521886043632799601534566432),(1512,100616052613255),(1513,139103322128580),(1514,9445602257235269116061),(1515,8449478080004202184840),(1516,77077212197062438848536726),(1517,1085498366040080493),(1518,114852565098911131373248581),(1519,103366375415972),(1520,702645111263600673),(1521,59489240650539215899052608955766726694),(1522,63145550647122476797166260155119796292),(1523,869298644079460514),(1524,309520072839492420532810653728),(1525,2292179711696774801765023678332960),(1526,1157562001888608368),(1527,1076480171736342663),(1528,819754092590473241),(1529,864791196093325337),(1531,633902378470275652120437309614),(1532,15790975927630359363637),(1533,1126035161940942995),(1534,96718234826099057001496593),(1535,999887088877985934),(1536,14020088513050473963612),(1537,135254830145686),(1538,14020088513050473570349),(1539,7084252354570109820981),(1540,9076667379610442629270),(1541,125909249663140),(1542,96718677547953526690521113),(1543,314470926191642825358326612016),(1544,14093884498192089227295),(1545,107598678076773038303895588),(1546,1153054011731583152),(1547,77378373754332164943773841),(1548,77380661164111952100982929),(1549,14093884496544566927454),(1550,2150128559605231334346751075393563),(1551,9408979015304142626978),(1552,3137895),(1553,136905708282049),(1554,136905372737751),(1555,1121523316177813670),(1556,963857191877664901),(1557,9076811512392852299974),(1558,103366375415941),(1559,127008694296791),(1560,135254360244371),(1561,118210789040275),(1562,1117010917370028164),(1563,314470321470415540720478142508),(1564,122060220588179),(1565,108205022599515166275854434),(1566,91819959591047),(1567,2576145825245690521095919175467039),(1568,14093884498192089145375),(1569,287236245327382478658266857508),(1570,9408924951217087725728),(1572,14093884491595489198127),(1573,1153045214430601376),(1574,1153060607928934560),(1575,1153060607929073883),(1576,9445818456959444705440),(1577,103366241173637),(1578,87971199107205),(1579,9335137974922383736992),(1580,1040435979809603759),(1582,213310356627460),(1583,9113547359708362563741),(1584,1148524020133937318),(1585,1031448570488758405),(1586,633901773896658352168423358624),(1587,1153054011731746992),(1588,1067447680156934276),(1589,386578382959305066761281567925472439017489),(1590,132506654630014),(1591,1013430327111630998),(1592,1153027618216861757),(1593,1040432131183132807),(1594,5030428809146035426556830275846204),(1595,74961075454362628134158481),(1596,14093884496542821785631),(1597,136349979033732),(1598,2576145825245948775514051426123793),(1599,59847953106111429574983815),(1600,108203214782563847118823462),(1601,140202833797270),(1602,67),(1603,126035128867289459990429732),(1604,100615380787239),(1605,9408924972108614082722),(1606,132506252263560),(1607,1121500773102297223),(1608,1153045214429700129),(1609,1139516821281816738),(1610,1135011022027219100),(1611,314474552120375782775898505247),(1612,1085494518889906311),(1613,9297978754048064987190),(1614,633902378211998707190869541023),(1615,9298194926832661831741),(1616,89620802142363),(1617,1153045213557809305),(1618,16712081633),(1619,14093884496544566927422),(1620,13960249415),(1621,107599010140684363347304516),(1622,869298093987987519),(1623,123314603042287727034376258),(1624,111225344864159682825683021),(1625,1130538760830238870),(1627,11437373172956122243091),(1628,633902378470248625024578281678),(1629,1080994217999442092),(1630,9408956492909435797708),(1631,77380587498728999716487330),(1632,61662338040781445480423556),(1633,9408974517204422500559),(1634,77380661434330680401559725),(1635,936862535100989575),(1636,140202162667727),(1637,16980263117),(1638,1148557009845149877),(1639,1117015317564457119),(1640,1139547059596484767),(1641,981897982156210240),(1642,1144034165945630846),(1643,9408979023552426025150),(1644,38387453493345594139607071),(1645,14020097521898996146236),(1646,968387732626989206),(1647,14020088509750529450013),(1648,7748672788607977055102741042888751),(1650,1148557009039663292),(1651,9076766473646994022559),(1652,9408979023553701462238),(1653,11437233557518913232918),(1654,487337520944197132207103449395312938311712),(1655,9445881516150924902576),(1656,107598678076773038438522948),(1657,389327891109150983242244042177918649106438),(1659,1720444884563615838),(1660,1148550411634622679),(1661,940942028867007175288410374204),(1662,108312969494662),(1663,15503909014),(1664,14093884494344268259387),(1665,74356870862035935812698271),(1666,118207567093831),(1667,14093884494345342009403),(1668,767558489734897463723427094553),(1669,77078356138407532808282274),(1670,8043748802220791185540),(1672,968374535937269896),(1673,1148554260596318343),(1674,1108007568553853078),(1675,314470018906806646048475709472),(1676,96725429056284504722087968),(1677,1117010917370028062),(1678,9445746381771072995481),(1679,9150553446643297149060),(1680,124826276771579287373799446),(1681,77078097884006443927306402),(1682,15237582629114894598206),(1683,136355616866513),(1684,11474446839726003904543),(1685,2576175539735826751410799204818976),(1687,17114800369),(1688,77380661402830224773333190),(1689,2941239),(1690,108505446021268330798006310),(1691,119688342092277903713206338),(1692,14093884496544365264951),(1693,15827558634415791980552),(1694,11474127033020337799176),(1695,1148557009912430780),(1696,132506252394582),(1697,12617801780),(1698,1080983771162443888),(1699,1393957207461124122863912534668262649907879961),(1700,2393485284176568275008928950386710),(1701,109413554995334),(1702,139104395993248),(1703,13758505093),(1704,14020088509751603462235),(1705,1108003719927685279),(1706,114362498031751),(1707,132504439890055),(1708,8855446074960102162568),(1709,122609439654024),(1710,1080995317645164735),(1711,8523395679379461947524),(1713,1153061709319905485),(1714,11363649243757330972677),(1715,13959757895),(1716,7895918079571503816727),(1717,11474446838078146068542),(1718,92919471218838),(1719,114362498031749),(1720,1468220762757849127),(1721,77380587633858430155210914),(1722,767558491468895913001336619015),(1723,28317776302989068642133190450579977017154502541316),(1724,96768365756455),(1726,140202431144134),(1727,9408947495606859612358),(1728,9224480048822248685746),(1729,14020088505352482988085),(1730,16712081601),(1731,121509995135112),(1732,1153060608667295932),(1734,77380587593326033643094178),(1735,38387674912839417496821815),(1736,16711950529),(1737,139104933036257),(1738,14130768977492731273276),(1739,896324638614970502),(1740,136351254347800),(1741,139104932864183),(1742,9445872513900143747292),(1743,9445881522746383933623),(1744,9445818459157528420528),(1745,1040435979809603750),(1746,87971601784967),(1747,14429905031),(1748,17114800321),(1749,16980582593),(1750,14765744324),(1751,896308694622478468),(1752,7785255666367503343748),(1753,87421443252359),(1754,14093884491596093440062),(1755,115457101755155197662339103),(1756,995408230879887496),(1757,2015400),(1758,16980336836),(1759,14093884498192559169598),(1760,117659019255833),(1761,92369178075223),(1762,135254360244374),(1763,12148080774),(1764,140204712665245),(1765,1076486769141743812),(1766,136900472741913),(1767,136900473192545),(1768,1148548762367180998),(1769,314473646385435442613838397520),(1770,14765711556),(1771,1148557009912316094),(1772,15369732306),(1773,2097320),(1774,1153054011597529264),(1775,708130115659372115451963482134),(1776,314473646274736963223181254703),(1777,14765670533),(1778,1148550411634393254),(1779,96716463925153332906426393),(1780,2576128490155799620174094440783916),(1781,314474552489265612859512143894),(1782,761183107104956453),(1783,9445881516150320775343),(1784,131951664087152),(1785,1139543211977195740),(1786,1013431976714305681),(1787,1013431976714281105),(1788,140203236540623),(1789,9445881521099398504670),(1790,9445881514501254799550),(1791,16644251676),(1792,114852638899398225093468189),(1793,1040449725517054102),(1794,123709689569415),(1795,1153060609606557853),(1796,9445881516149314142367),(1797,1013410532143865992),(1798,1153045214430232721),(1799,2393485284176568275008928950255638),(1800,139103322128517),(1802,257522057164172480577295237156),(1803,1108003719927685270),(1804,2474746160557239841457292540551218),(1805,767558489956258394258014412822),(1806,93696104730988573517668377),(1807,1139543212245663908),(1808,14093884498192558989367),(1809,11437553313092724842521),(1810,981897982156111924),(1811,15235555533),(1812,126035128795205474451865645),(1813,1108003719927357575),(1814,9445881507354093281437),(1815,127006747459719),(1816,633902378359595187678180262094),(1817,115457101809195093984813111),(1818,138003609215111),(1819,96716463925156082222342169),(1820,123709487833223),(1821,11363716799950966153269),(1822,1013431976714674336),(1823,96718751334932021088870425),(1824,1085473624411127961),(1825,15369732311),(1826,6235738175223916200071),(1827,1040457419346690201),(1828,1013430876330262687),(1830,15385107008019648389170),(1831,114362498228377),(1832,1013402835562471559),(1833,126036604642849102045700197),(1834,136354877857879),(1835,130857387614374),(1836,131957436235919),(1837,136904097587350),(1838,1144046262788169905),(1839,138555176222774),(1840,9445872508950931742893),(1841,116011228913830),(1842,132506252222621),(1843,74356059200793093166407842),(1845,824251651548455047),(1846,96716463925153882997776413),(1847,1144031963700273247),(1848,1148544911861473446),(1850,136353804632183),(1851,1148557009912447198),(1852,38385793119740276307787798),(1853,122060220211335),(1854,1720444884026613847),(1855,2576128491667288936085707345477676),(1856,139104932995287),(1857,92369513922692),(1858,1071983717189468310),(1859,824255500174696583),(1860,16710942774),(1861,14093884489946423287870),(1862,136905774579814),(1863,96768365985945),(1864,92919739654193),(1865,1008926177124515936),(1866,136349979189382),(1867,71952842199211978329579463414175285270),(1868,115462479855749),(1869,96768366002321),(1870,1153045214564942029),(1871,7084369465202650300469),(1872,11437373172956055117849),(1873,37222278557759589875769309360049823888),(1874,9076766458802244731033),(1875,87971199082632),(1876,38387674710156541732233264),(1877,1387177409069375541),(1878,309519165997544756919495245870),(1879,11363757332347612471346),(1880,999917328065093785),(1881,135802303979684),(1882,279808000370424893023302664236),(1883,1950127362490687541),(1884,9408695262138332397718),(1885,1139543212245418148),(1886,14020088509751603462195),(1887,1148557008100139191),(1888,135252682399907),(1889,9445881521098123124919),(1890,855784545857036423),(1891,14905446628856175190060),(1892,1135030815786934396),(1893,1144038015041675390),(1894,936857587298934929),(1895,1157565304919687264),(1896,9408708777335999340706),(1897,9150670551779823460556),(1898,1085493417432424617),(1899,119860593524904),(1900,1116993323573371012),(1901,9445881516150320652447),(1902,1148522919883980959),(1903,1121522216397611177),(1904,93091826531819124884414500),(1905,14905446628856040955950),(1906,756690507694350397),(1907,2576175539736011340463570250334263),(1908,5756032705080064180249),(1909,1085460430070096008),(1910,1085469776657326242),(1911,1013398437381013534),(1912,8302034753244129132560),(1913,1031427681043259561),(1914,860288145685758111),(1915,633902378359595182179548192902),(1916,96718234826099057001693231),(1917,5192893615155299808382027172421801),(1919,77378373745318368619258013),(1920,6494042136800291659911),(1921,115457101795695841719599151),(1923,7121294490099581730973),(1924,711652309847171095),(1925,1040455771018829895),(1926,1116979575516307485),(1927,136905372737719),(1928,945861452287701431454964367412),(1929,1116980129031184516),(1930,1117016417277452433),(1931,1117016417612955807),(1932,1148554259388268703),(1934,124825944730198056974729238),(1935,65894242622850078675615876),(1936,716156463525953590),(1937,9371707181903312355454),(1938,9297920205609078169724),(1939,1035937327917416615),(1940,9445872508950931841197),(1941,75566940541927565508919476),(1942,2576145825245690521095918101717009),(1943,111225344864161882049978405),(1944,1153054009650970799),(1945,6641544022998964535348),(1946,172884213794315999365151217887529065201710),(1947,517497323985521333182413652016),(1948,1153060607593316540),(1949,132506520756388),(1950,1148554259522642124),(1951,1035945575193837702),(1952,127004733988935),(1953,77380144848951916751347888),(1954,76775091341556780849348734),(1955,2576128482599459764189059174686726),(1956,9371662145907978174590),(1957,77380587593326032837787810),(1958,8486322021958314688646),(1959,13577744987886713684072),(1960,77380661420846272550281435),(1961,633902378027481722461638492294),(1962,1153054011597365424),(1963,114362363207689),(1964,126456051982423),(1965,17614319690372888063741565640496234533),(1966,111225344864159682556985361),(1967,96718234970215894479208465),(1968,67128589932964404224782481017440477216),(1969,132505044304008),(1970,115457101755155197461012511),(1971,1080995317645164711),(1973,96768365985937),(1974,7084265880767993774144),(1975,2576145826151573220057150113767430),(1976,1139533865859792992),(1977,5192928284428645743144262272819362),(1978,9445881522749001294014),(1979,139654687866934),(1980,1121520014353891380),(1981,130857387548838),(1982,136354877710435),(1983,136904298528894),(1984,66800826311576019543400584),(1985,314465182133594509959883964448),(1986,8264843959344669401113),(1987,15237582629113283747895),(1988,1153045214430617759),(1989,67102725648525156399890567),(1990,11474446833129337110590),(1991,77380587633869427754893521),(1992,68009751991577410062631048),(1993,42540448154296152099453737660669501601),(1994,139104932864215),(1995,1013431976714248337),(1996,115457101755155196991250463),(1997,314470925933311831188131192863),(1998,136904298184768),(1999,7220825055145248243908484553678899),(2000,9445746396615620960409),(2001,124807321936022),(2002,1144014372185055295),(2003,127008962322585),(2004,124809201172684),(2005,139105067081924),(2006,1153045214564942031),(2007,11437661439067005837365),(2008,1080956828496298008),(2009,136354743623733),(2010,51177428023221085793878943490201993222),(2011,549917408791691628220373091263114515939360),(2012,810733705035440260),(2014,77380587588826833874542796),(2015,114362363879569),(2016,113812607926407),(2017,8194885795656482901274490455908384),(2018,139103053660328),(2019,886400735609443500039659511887),(2020,9408979015305954599074),(2021,15504023716),(2023,8744783610621226983590),(2024,139104865722574),(2025,15033884768),(2026,119860794556561),(2027,139105067270350),(2028,14093884491596093415511),(2029,125908041408665),(2030,126455984734232),(2031,9335088455119772393625),(2032,65894242622850079749456006),(2033,8449599685441216643225),(2034,93696436884977388666396697),(2035,111225344864161882050240529),(2036,76473413554725098937032873),(2037,945894393560867997445813624894),(2038,124826276857168574034927678),(2039,132505782591621),(2040,111225344864161882050142253),(2041,15369732260),(2042,141304224686144),(2043,16980385960),(2044,135254830145734),(2045,7674737355702160998534),(2046,9372031483412244439205),(2047,2040035),(2048,9482761497890326970464),(2049,2576175538828136249009048125890613),(2050,1013430326641557663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81a105c6e31965 0x10bc4ea4207881e 0x3af2196cbf30e26 0x1b243a6449f8d9a) (w 0x19f43b445798e96 0x10a431045a58b4a 0x1a442258dd08c33 0x4ac09184148d13)) (q (w 0xfac58786c68d2f 0x3522360c399172e 0x2923a5c32f1d8e 0x1cdc3d3474d899a) (w 0x238a3afc75f0eba 0xee42a7407380e6 0x1ba437a85368f67 0x277e26d8cb08deb))) (q (q (w 0x20a252ec35f1621 0xd5c0174b0f9a4a 0x2de61ac802e9663 0x4ba5d4ceb50d4d) (w 0xb5c5744bf58186 0x2cc06f8ea295d3 0x3a1c5e881ff07ea 0x3cfc0278b3d1cd6)) (q (w 0x10a47238fdb08ba 0x7bc31b40b380ee 0x25fc38d844503d6 0x11647158ffa87eb) (w 0x2cf6222871b08d2 0x259a623c8410ff1 0x24164828b5d96ba 0x16da62dc9c51731)))) (q (q (q (w 0x162c71e45b790ea 0x7bc0f48b9c8b17 0x32c65bd8b8490eb 0x2c52625c5831895) (w 0x350a659c5830f42 0x302a65ac96b06f2 0x187433881ef03d2 0x21c468189489817)) (q (w 0x7b400a8399073e 0xe340f580110016 0x7a41238c0a83db 0x201c159494983de) (w 0xe8c68342b38f82 0x302e3bb886c900f 0x2c00a89050a86 0x2c00a8a250022))) (q (q (w 0x35c43144ce38022 0x32d44b94cf58c56 0x1ffc41d842092e7 0x32d62af8d509077) (w 0x2d2c4438c131ac9 0x260a609c1f70dfa 0x2c32681cce31b22 0x1a84319863712ca)) (q (w 0x1c3c12681ef03d6 0xe220f7cce31306 0x94c1238d4301d6 0x91e1768d0312d6) (w 0x19dc3968ab90d51 0x260a126c6510c7a 0xe34683425392f2 0x1c4c76087c7155e))))) (q (q (q (q (w 0x9fc156803d117a 0x934561809310e2 0x1c043968473111e 0x18f44c682510cee) (w 0x218c1ac81ef10ee 0x4400580151a06 0x267c671825283df 0x266c12388a503de)) (q (w 0x7be008800b002a 0x1a840f78949130d 0x7be6718983158e 0xfc2123c5770c05) (w 0x11fa129c2b1035a 0x3762319c5830aee 0x7bc51249498aee 0x7be00a800b0022))) (q (q (w 0x259616b83591c1d 0x1a724c3c5011d99 0x18de31b86310536 0x386a4c6c84119e9) (w 0x1274438499b85ae 0x267e2c3851e893b 0x3b8255cc59f1655 0x1bf4602836303e6)) (q (w 0x117403a85069587 0x17dc28f4b0d88b2 0x1a843948459161a 0x11d420c8417082a) (w 0x209c51281ef08de 0x171c0e0815a99c7 0x340e2df855882b7 0x22a2687c5b90ab1)))) (q (q (q (w 0xefc1c448a983a6 0x313a1c4c33f048a 0x26445d54d258efe 0x1ff2696c4591323) (w 0x106a624c7ef1892 0x14ec2ac811101c6 0x21b26a1c6f10dca 0x21b26a4c0d101c2)) (q (w 0x33b26a8c06100d6 0x38b2142c60b050a 0x346714ced8f0a 0x381400b8d619a8a) (w 0x17c5854d7189e6 0x20ac54b85789617 0x362e37387209af7 0x32946e8c543149d))) (q (q (w 0x18f43938a7705fe 0x2caa709cb8714ca 0x38b62b18e1b8ad6 0x3f1c2bc8a47055a) (w 0x2d7c462828507e2 0x2234442888b1066 0xccc0d1835f0c2a 0x1e7c53b8a0b0ca2)) (q (w 0x1be42a18a4f0f36 0x1bfc3058a2b14de 0x28ae38989f305fe 0x28ac53e8ac71ba1) (w 0xd9c7164a2b85fe 0x28ac3934dd186a6 0x384c5c38a6503e2 0x296c07589450e52)))))) (q (q (q (q (q (w 0x2c8c49289d90406 0x26405c4a2b94f6 0x99c13989689647 0x3a343934969848a) (w 0x28ae51589bc9c27 0x2f02716c5cd1429 0x3d125e0c6fb06b2 0x20244a28a931096)) (q (w 0x26a45e08baf0322 0xb5c37d8359065e 0x3c8c09f484b93e6 0x38f60e080e31e92) (w 0x2c7c39386ff1095 0x38f44b18ac714fa 0x1ca2425c1f11f3a 0x1d0c1ec8e3d8f4a))) (q (q (w 0x4245b789449c8f 0xcbc16b82ff01be 0x29944f987090e4e 0x3dda5b7c963170e) (w 0x2dbe5b78e4b8612 0x37c17e83651289 0x13423b8d589cd3 0x3a9c06f886702b2)) (q (w 0xfec1fb83ff068a 0x39ae11e8aff0596 0x39ac02580d310cd 0x1ddc37186e90012) (w 0x39ae72587290e4e 0x39a42b48af51021 0x1ddc5678e6f0df6 0x23f42708a7b0e52)))) (q (q (q (w 0x4fc4a2818b039e 0x27cc16b8e6b01be 0x212c52781f11c96 0x29ec4de8b6f1416) (w 0x2dbc5058d8514ee 0x2bd64de807714f6 0x15a45d0833d02c9 0xaac7638bed0fb6)) (q (w 0x20443df82d70562 0x2d2c41583eb07e2 0xcf61ab832f05ea 0xcf41528d7905bd) (w 0x36cc47e88db07e2 0x20245a58a931056 0x282c197835705ea 0x37c7a48945077a))) (q (q (w 0xbfc06980e310ce 0x29bc58f872713e6 0x293c03b816f03e2 0x29ec57a87291096) (w 0x3c1c77f42df937a 0x150c17f433d97aa 0x236e492884b8e4e 0x282c57ac79f149e)) (q (w 0x35c4334b6f8e52 0xb7c5b74085810a 0x1b9c6ec4b6f94f6 0xac042820d0e4e) (w 0x293c4a288fd0b0e 0xbb40d881a3035a 0x2f5636c8092810b 0x222c40988c505ee))))) (q (q (q (q (w 0x1bec3288bcb111a 0xa9474d88fc9af3 0xc641f88253041e 0x20245a58a931056) (w 0x1bfc16b8baf0206 0x1ddc39389f3147e 0xd6437d8335163e 0x39a64648d82975f)) (q (w 0x1e4453b8baf14f9 0x2140f88a4f0f36 0x2492042c9250e52 0x236c0424e6b8a86) (w 0x28ac4de82df16de 0x39ac527408594f6 0x18f470a48db8f22 0x27cc52d82d70c16))) (q (q (w 0x147c20e8b1f1c86 0x91434e4b6f8a1e 0x309c2ef820d0996 0x38ac5b78a65089e) (w 0xac06b88671596 0x236c51f82ff0a1e 0xbb40f8878f17da 0x249419a85930e86)) (q (w 0x236e37187208d3b 0x26a432583470eb6 0x2cb451f8b2f13e6 0x164c49281970d3a) (w 0x2b3c46d8e068c97 0x29ec3a1864b1416 0x1ca2325c96305be 0xb5c5e0469d95ea)))) (q (q (q (w 0x2c7c46dc9f31352 0x24940cb833503e2 0x29f434e8a0b12c6 0x3c3c5d78a768d3b) (w 0x293c0cb833511b6 0x29ec325869c91b7 0x2cbc53f464b85be 0x29f45a587911056)) (q (w 0xcd41ab88db05ea 0x7c45278d911416 0x212c4b18925031a 0x2143258945124a) (w 0x29ec51589bd05be 0x30241738256810b 0x1c6c2258c2a85bf 0x1a762c18a288c97))) (q (q (w 0x15e2425c36505e9 0xfc246dc3670cb2 0x28524d4c35f034e 0x2f5417e4a298b72) (w 0x22344458813118a 0x28ae32886fb1796 0x3d3453fc04f08bd 0x3a3c03b86b90476)) (q (w 0x1ddc51f8543124a 0x188c0428b1f0e52 0x2bd653d89bd1c26 0x18025b7c0df1289) (w 0x96417a4baf8b0e 0x31c20b425b84b6 0x68c5e14bd58056 0x2f0a5f6c2d7065e))))))) (q (q (q (q (q (q (w 0xe64613c2d7065e 0x384e1af86fb1857 0x2a9e1cb832f154d 0x385656f89791499) (w 0x38545278ac714f9 0x29d47cd87e29cd7 0x25845c38ca514c6 0x2b1c0e981c11412)) (q (w 0x26ea739c5e31cd6 0x39cc09f80d31e4a 0x36445044e73958e 0x36cc4b04e87958e) (w 0x2f0c158819111f6 0xcbc1cc82d71d52 0x28f40788e7291f7 0x235c40f87770006))) (q (q (w 0x19dc47d86c90eca 0x2e1c6528a6314ea 0x38c06988650e0a 0x178c73583991286) (w 0x37c3f18e87115a 0x1f8e5638e5f158e 0x33ba456c5fb0e51 0x19a47aa48fb8f12)) (q (w 0x11b423b85969cd7 0x3a1e03a88e29ce7 0x2b7c4ec8b87131d 0x2654090894c9d1b) (w 0x26fc4e3851315ee 0x19458f8097114a 0x1ab431e89a1139a 0x275456f89d91d1a)))) (q (q (q (w 0x20a44178aaf1146 0x3d7c15884e10d42 0x26fc5f989c10732 0x18f44e68b1f0b2a) (w 0x9422f890f1396 0x165656f89d91212 0x3434746c543138d 0x22946de85131996)) (q (w 0x24244b5804308aa 0x111404b89c688ab 0x118403784549d47 0x18f44d089cb0852) (w 0x11562ca8ea3139a 0x332c24c8a171395 0x114c4e685070c7a 0x114e3508ea3097a))) (q (q (w 0x2c3425f8e5b1d19 0x22942898ccb0186 0x10a422e806f00ca 0x18f44ea89a11396) (w 0x16562f186a1139a 0x103c42984bf0a0d 0x114c2ca8097138e 0x242405485e30d42)) (q (w 0x2a422a89d48153 0x343421f800c8153 0x10a429b8dbd08a7 0x18f44ea89cb0e22) (w 0x143c2078853139a 0x3a1c230445592d6 0x272c7ed84290152 0x12f44e6863d1342))))) (q (q (q (q (w 0x13ac47145958882 0x272c7ef890f0152 0x16544e6863d1342 0x16565c389d48153) (w 0x10a46de89531c49 0x2734054863d1396 0x2c42054c4550b2a 0x308c4e044558ad2)) (q (w 0x9346388b6c8b2b 0x1d1c5588a9c921f 0x10242038347071a 0x1be4328890f054a) (w 0xf94710490f8e5a 0x10a45d543e5938a 0x254e37386e515f6 0x1e6c3c88b0d8e4e))) (q (q (w 0xac11f4c238e52 0x29a638c06b054a 0x7c46214d0d8542 0x1ac638823b1c4b) (w 0x944640820f1342 0x274c4c786510c7a 0x276438087290f36 0x308c4e586f912f2)) (q (w 0x2e1c4e68d911382 0x1c843738e1098e3 0x31c663889d70f22 0x2e5a6bdcd7b1351) (w 0x2ac46004e11873e 0x2a72743c72d150e 0x1c447fc48cb9196 0x3a8e4bc89d89d1b)))) (q (q (q (w 0x365275ecb1f137d 0x36563968e21138a 0x1e7c487870f1399 0x36544e08b590b2a) (w 0x166461189cb0bc6 0x3de406f8ebd1d46 0x44445245958fc6 0x94431a41118236)) (q (w 0x357c21989cd0e1f 0x4464b581110a72 0x253447189c51e59 0x2b040c581d10392) (w 0x1dc4d0490f827e 0x2684152823c92d7 0x28844df839916da 0x3204107896b121e))) (q (q (w 0x27344c7863d04a2 0x275c08889c70e06 0x274c3cf89c10f22 0x272c63885950f36) (w 0x1ca43c289d91846 0xe644c24111970e 0x243e56f89d68b2b 0x1fd469b87331835)) (q (w 0x1fe24b5c83f1082 0xf747f8498d931a 0x51c0a2867b1656 0x24b430589df1f8e) (w 0x24247ef80df1396 0x27040cf854302e6 0x27242ed87930152 0x224c4518ac70e52)))))) (q (q (q (q (q (w 0x235c46888d30fd2 0x273c4e186771b6a 0x275c5c389cd0e0a 0x2c7c4df81090752) (w 0x271c4a685b31342 0x2a648789d90eee 0x275c054841113a5 0x2a9456b88ea8153)) (q (w 0x1b8c3738ccb1bb2 0x275c3c885850e42 0x2422054c0a902de 0x10444eb498f8a86) (w 0x83c071896e9443 0x1dc7ef89cb0b2a 0x1e4c4e085431212 0x168451089d30e52))) (q (q (w 0x2e1c4e680a91392 0x2c7c4df8777138e 0x243c4ec89d71342 0x243e00380ee8153) (w 0x2f8a4b7c399137d 0x8324ebc81f1126 0x2abc7884a218582 0x2abc60d4ac190f2)) (q (w 0x2b042f74b5990f2 0x24b4471856909c2 0x1cb40c581c7039e 0x34c6714be38152) (w 0x308e09f8c5500c6 0x2b06054872d1581 0x253449680db1e65 0x13842f7819d0352)))) (q (q (q (w 0x64c799894c98e3 0x3302588cb1101c6 0x116c05d80b70846 0x338c269804d008a) (w 0x2c4406f80e30bde 0x31c447180731d4e 0x16845f18c231582 0x36144e98777138e)) (q (w 0x33c2039c0a908aa 0x1cc4c749d38c7a 0x263e6d489d480e7 0x2b064648e971179) (w 0xdb60e38a2d06d9 0x1d9446b89d711a1 0x1cc4e349d78e0a 0x25ae4b58cf480e7))) (q (q (w 0x1ca516cb5f155e 0x27544c789d90eee 0x263e0a9818480e7 0x27540398d911391) (w 0x2c4627a8da080e7 0x1bda592cb251509 0x30c063853b0aae 0x133e2678d0c818f)) (q (w 0x2b722abc78b1bf5 0x2a7c5474add8b52 0x2f8e1cc8d38951f 0x1c4c4ec8e33137d) (w 0x26d2611c0a90e1a 0x26d633b8b5f155e 0x1d725c5c4e11715 0xe46ba4c718d66))))) (q (q (q (q (w 0x330630689cc8073 0x25c638b89711ee9 0x3dca678c1170779 0x25c2686c7810e2e) (w 0x114c29c49718f02 0x2a865508be29a6f 0x117269cc03d0f8d 0x1b46d84d5f99fa)) (q (w 0x174438b8ce880db 0x9d40464ce98d16 0x8f4510823a84eb 0x35d62d98e869443) (w 0x380a691c7171a45 0x48c1944d95889e 0x227a6d0c71f05d2 0x2c6c353425584aa))) (q (q (w 0x396c06184169637 0x2752565ce8d1596 0xd741d64db18eee 0x2be41468d011656) (w 0x1fec412872d0ece 0x1d9e007890e875b 0x209628f8d970ab5 0x243e6da8c891405)) (q (w 0x358a501c73d1c61 0xa7c5d24c898efa 0xa7e39b87731ae6 0x34062878de31595) (w 0x33ea6b1c77d053d 0x379a67dc887152e 0x9543544d978732 0x379e33b82558c7a)))) (q (q (q (w 0x1a5e215869719fd 0x30867b28c210c69 0x16bc3f7848f0ff5 0x2be43b287470e92) (w 0x204c55788c91cfa 0x37ee39687031012 0x3bb2701cb5307d5 0x38c6361876f0e7e)) (q (w 0x357e23484451abd 0xa4e19f82690525 0x13dc5854e7d846a 0x3a1e0388eea9617) (w 0x1ec265ac6f91969 0x3832079c0f301f2 0x15c207cc1cb0b0e 0x29c2232c57508ca))) (q (q (w 0x21a22b8c71d0892 0x113c538457599c6 0x7bc4c9444f8e3a 0x21a62d98d1683df) (w 0x31ca4c9c11918e5 0x39c2ba4a718256 0x90430d4c7381aa 0x147c2bf87668483)) (q (w 0x38c23a4e0d8a22 0x160c76b4e9781a6 0xb9c5a44ea38aee 0x105c20a845c9693) (w 0x108c27a84609d7b 0x186c1018cc09d83 0x2be2660c4290c32 0x22d2146cdbf051a)))))))) (q (q (q (q (q (q (q (w 0x612766c5770b06 0x31b40f7415182a2 0x31b63c08d9e830b 0x1a526cfc5851ee1) (w 0x16ec69246958f1a 0x2f560f48bd49a4b 0x3a725a7c3b7169d 0x1e845b94e9d8b06)) (q (w 0x1a0637d868096e7 0x343a3d9c1290f65 0x1c144034d0f8a2a 0x25f63c0897c900f) (w 0x3f1a6c6c7971b19 0x1b442964ee18e0e 0x1b463bd8b2e8a5b 0x3f7a547c5d1151d))) (q (q (w 0xcc45744eeb9f4e 0x4ce3d0813295d3 0x2cf2218c47f0861 0x1c2456041eb83d6) (w 0x26d638089b49583 0x35ea0f3c48503cd 0x1c2401c4b3d86be 0x14ae383852a8073)) (q (w 0xeb20c7c18f18d5 0x13fc47d43ad99ee 0x35ee33e8af898d7 0x3bb63c4873d1ea1) (w 0x23ea5b8cb711791 0x9145a848fb9916 0x2dae3c48b6a96a3 0x127620b84190939)))) (q (q (q (w 0x3044645cb531c7d 0x38c0898ce29dfb 0x6fc09f8a5f1d4e 0x3bfe4ff895b1b0a) (w 0x2e1c7448e33152a 0xe6477f4e3380ee 0x37c49d4eff8752 0x27345318b851e0b)) (q (w 0x24644ff8fdd0f26 0x39400189cc9e0f 0x3c12787cd6d01e2 0x7c45794f1186ae) (w 0x83c11e823b054a 0x27341978f111f06 0x279c77f85a101ca 0x1c445198077163e))) (q (q (w 0x24445284af38e4e 0x376449d895b14be 0x7240e087e3194a 0x62c5798a430bf6) (w 0x28cc3738b1f13ce 0x2a02579c7270e22 0x20a44ad8357065e 0x2a4c089893b139a)) (q (w 0x3c3c43b80df01ca 0x2bcc6b68ea701c6 0x21de03b8b1f13ce 0x290c7198ab11e0d) (w 0x27fc3c98d9114c6 0x1c9c3888a3310ee 0x3aba43bc9190e52 0x30024e6c2d70662))))) (q (q (q (q (w 0xd9417c4af38e5a 0xcdc18b4e338df6 0x21c58543378672 0xce62c38cec810f) (w 0x2c2e38b85c10ab1 0x68c1cc8e0317c5 0x276c38789e499db 0x3daa757c9f113e6)) (q (w 0xe7c4344eff8596 0x91e2de824690d3 0x2042783c7e31245 0x40043944d3b9a76) (w 0x397a787c5e30c7a 0x28f43f189230206 0x207c4698aa08fc7 0x2a861cc8899112a))) (q (q (w 0x1aa40f882a5046d 0x338a788c3dd0916 0x3b2422f806501b2 0x1b1c6c78f110a8e) (w 0x149410788d7103e 0x19ec7f580ed0866 0x227431a862b1dc2 0x3fb455080a9110a)) (q (w 0xccc295860b1e1e 0x254c4f88a590732 0x1c1c5138727163e 0x298c70a8a7d0cee) (w 0x26ec6528a75170e 0x1f8c78385e3157e 0x1f8e3bb8729147a 0x2f8c29e88c111ad)))) (q (q (q (w 0xe6436f86d70a12 0x6b41588d969183 0x54c2bd855a944f 0x252628889488af7) (w 0x385639e85cf0ee5 0x1c9c394870d0f49 0x33be3c58cee9d93 0x2dd2783c38d12e9)) (q (w 0x110c22f4b7585c2 0x33161be8cc49e1f 0x129e13c84a70ce5 0x3c6e4e58fdb1341) (w 0x26a2791c78915ad 0x3ab45e64f258562 0x19f42b186cd05ba 0x33b43608e0f0cfe))) (q (q (w 0x1c0c39683990206 0x3ba796c1a306be 0x73c5c64f3397fe 0x31763e68c5c971b) (w 0x15d26aac4491aa9 0x4fc06d8ea7009a 0x1ff441c803a9e8b 0xd3416e8e0e8077)) (q (w 0x2a7466089ca85bb 0x2f34557864f0ca2 0x383c1f586cd1052 0x2a439680731382) (w 0x3c0c54e82169073 0x1cb45498aaf0626 0x117c02780bc842f 0xa9447185011176)))))) (q (q (q (q (q (w 0x85c41483ef144e 0xc4032883906ba 0x24b406b80e90aea 0xb744bc89d91e5a) (w 0x2fc435089c3139e 0x1c2c08180731382 0x272405489a1137e 0x2a9430040bd8a86)) (q (w 0x25342c38501010e 0x20e62c38df4842f 0x2a9410b8d4f1149 0x238c49680d71072) (w 0x62c0d681970346 0x27042a189c9017a 0x4444848b1f00e6 0x25e44b789d8817b))) (q (q (w 0x2f403989c1163e 0x131c5e440bd9ef2 0x2f46d889c68223 0x85e0378460817b) (w 0x2f404e442d885a 0x242204ec777138e 0x20e6496809d01be 0x17bc37c84d31e35)) (q (w 0x276443f85a107ca 0x1c4c38688d5137e 0x1ddc4e387271846 0x6ac0ae809d1212) (w 0x20e42b480731382 0x1ce05e89c90152 0x2763d081c51629 0x2eaa054c1c30175)))) (q (q (q (w 0x316a05ec61b0946 0xf965d786010aba 0x1c6409485d51805 0x9e613c8c689073) (w 0x1724452c1bb175d 0x235623b8a029177 0x1a9c356825f0565 0x1ce03989d484bf)) (q (w 0x232159c47f08a5 0x1714628449b8936 0x238e62280728d5b 0x1ca454c5bb1151) (w 0x13fc47d490997ce 0x24b627f8efa91f7 0x2f721bcc37900e5 0x6f4476494d8912))) (q (q (w 0x3c47af8e6f1ada 0x1b643c88317145e 0x2a746538db5147a 0x1c24417881b11a6) (w 0x117a4b7c3990ec2 0x10cc11e89a19e9e 0x228c3158635041e 0x1dc394896f112a)) (q (w 0x18f438486771356 0x13c22e496f8c16 0x343c6818012937f 0x1c5439e87729383) (w 0xb1c1d981509387 0x12442db42bd857a 0x1b040b385790206 0x38844158a970fbe))))) (q (q (q (q (w 0xd7c1f58829155e 0x532163c3330732 0x16dc3ee810305ba 0x1534163856b08d6) (w 0x2a4c55780f51c42 0xccc1af83eb1052 0x32f20a6c7050732 0x1a5c22e42c78ba2)) (q (w 0x124608d8d948767 0x25722a6cd8514ed 0xea44a345b79b0a 0x71c2db893f0b52) (w 0x1e7c5248705037e 0x1534394879314ea 0x3d322dbcd851b52 0x2a540f8895d0226))) (q (q (w 0x22f44098aaf05fa 0xb5c1b28b851192 0x24fa3eec6fb13da 0x2e1c6b687dd01be) (w 0x292409b89b71f62 0x1ca43c98a750f3e 0x27b42db8da90a9a 0x4342ba454d9b0a)) (q (w 0x39403945b79b4a 0x28e22a6c54d0fbb 0x2c7c2a649c78eee 0x27262a18a388a9b) (w 0x272e07480d70ae9 0x36445248543138d 0x273e6c2854d123e 0x2ba24eacd291c45)))) (q (q (q (w 0x32c442549d98752 0x15ee2de857a9407 0xa3a552cb031395 0xa2c34182110c86) (w 0x554599428b874e 0x180a0aac73d0b96 0x2a1a147c1cd0b0e 0x2852321ce231032)) (q (w 0x116258ac7170b96 0xba42ba4bdd8886 0x23d616d88f497cf 0x106027804108b5) (w 0x2fc609581230ae9 0x29ca611c5bf1ff1 0x128c3394c45939e 0x308e21f8c2298a3))) (q (q (w 0x1822164c2c91cd5 0x114a62dc6070aa6 0x1c7c0918c331452 0x32c63408b2a98d3) (w 0x11d265ec0e51245 0xafc2014cc18042 0x1aae35583f0857f 0x2f3c41586d91c99)) (q (w 0x343e36c850c9a07 0x270a694c7e31499 0x2dec28649c38b76 0x3a406b8ce29a9f) (w 0x1a442258a8e9adb 0x365627d8608951f 0x1b7c36b8d4f05f1 0xbe26a7c3590df6))))))) (q (q (q (q (q (q (w 0xeec6624d0f9a1e 0x221c54b8bb2998b 0x1a4a5d9c6510df2 0x9dc3394693832e) (w 0x221c54b8be484ef 0x293a5f2c6510df2 0xe3c16e4db195ea 0x177c5f7845e9c9b)) (q (w 0x1b245824bef88ba 0x204c17c4efb8b32 0x32c66028cb09e07 0x42478dc3971c1d) (w 0x3d261cc90029e5b 0x3c43b488190005 0xe6429b853d0b32 0x37f63488dfc9e9f))) (q (q (w 0x305a66ec11719b9 0x252a60bcc191da2 0x15a47344c1996f2 0x37c17c892b1026) (w 0x164c49a4e6986b2 0x6ac1ab85889da3 0x13cc2738cd29ea3 0x35a60818d6899a7)) (q (w 0x3f827aac35f19d9 0x13ce27984e71c0a 0x3c7a4e4c9c91491 0x3b944dd4f1f801a) (w 0x125c02f85069dcb 0x2fba7b2c45908ba 0x27e25f7c03f0096 0x3d5639689351eaa)))) (q (q (q (w 0x24d2772cee51349 0x2327b4c9f906be 0x23605d80b704d6 0x9ae00b80131ac1) (w 0x2f8a6b0c1cb1b29 0x1b5c18b8d959032 0x1b5e1cc87050dbe 0x2caa36fc56b1cfd)) (q (w 0x37445794f6b8ac6 0x3c7a6e8c72d0126 0xe645df4f1f8026 0x24d44fc872d0df2) (w 0x9aa7b8ca31147a 0xd5c5f64f738aa6 0x15f42c7826a9eeb 0x2a3e5478fc91ef3))) (q (q (w 0x3e0e46b881f1c45 0xe3968d950005 0x19226cac3591e91 0x1bec5e68bc10c9e) (w 0xe5c4b2464986b2 0x1d1c5bd89cc9783 0xa0c3fe4f9d8df6 0x2b0c34086a70d5e)) (q (w 0x206c5a58a971146 0x2e7a141c651102e 0x39e47f280030d46 0x1cb437d810306b2) (w 0x1a8e1b28f9c8007 0x180c0f185bb04d5 0xe345744b9f9ac2 0x3b846f08dd09ac3))))) (q (q (q (q (w 0x39e639686770c7a 0x15742148a171bb1 0x2a5c28687490c9e 0x1bec3968c1b119e) (w 0x27b474f89f313b6 0x3b7c58f807313ce 0x336a50bcd91170e 0x2c7c4ed89e506be)) (q (w 0x1d8c7444fa79eee 0x3e9c45e8aaf1eee 0x16643f18a171b22 0x2c7c4f64a1792f2) (w 0x336a50bca171f4f 0x3f1e3b18fbb9562 0x21da50bca1710dd 0xe644e2893b17da))) (q (q (w 0x1cc37d8b8708e6 0x336c58689fc938b 0x1d8c1b288cf152e 0x1cc4e289ff1262) (w 0x27163f18d91170e 0x2a5c44984b11ba1 0x233c4688de11ba6 0x1d8c31e860b0ca2)) (q (w 0x280449889fd0cee 0x1c14184800113fe 0xccc6764bed8e5a 0x23fc73c891299db) (w 0xc24000891b122e 0x19406c80189cf3 0x10cc22f802500ea 0x3d5408186d70a5e)))) (q (q (q (w 0x19dc73c8333144e 0x2a5c46b88330e0a 0x2344449885b119e 0x294200cc72d160a) (w 0x39400c8c9f19b6 0x2fb458288cf152e 0x1ca476f87770be6 0x16645c3872d138a)) (q (w 0x6650b87e31b22 0x338c0328b3b08bd 0x17cc04280ed01b2 0x2bc4129485b8e52) (w 0x1d449288fd1c66 0x258a578c35f00ee 0x9ac41585bd1502 0x107421184c519f6))) (q (q (w 0x2c161af846108be 0xac417f83e712c5 0x3b2c47e87210b7a 0x2bc458285010be6) (w 0x216c03982d7065e 0x2e1c532863d0ca2 0x3b2a1f3cd911416 0xcbc57888b11292)) (q (w 0x296c76f807305ae 0x64505894507ce 0x285c3f18d9112f2 0xc461af83108033) (w 0x247a1f3c3331c6d 0xc4403983e701ca 0xd7c46b88331026 0x29dc49f83991c42)))))) (q (q (q (q (q (w 0x364450b8019140a 0x663f1859912f2 0x3514280807502fd 0x6b42e385bd11ee) (w 0xfac4ae82a50316 0x5fe1998ba707d2 0x7247a285f31c9d 0xc4648f8fb10e52)) (q (w 0xd6442dc0eb00e5 0x235c419817f142f 0x3e9c2cc83991c42 0x273c5028a770622) (w 0x5fe00c87e312f2 0x1c9c58f895313c9 0x5fc4678a9719b6 0x2c7c4f343118fc6))) (q (q (w 0x16645c383111836 0x3ddc3f1872d02fe 0x2c7c485431192f2 0x117c2198eae95e3) (w 0x19458f8e890be6 0xf644bc87291dbe 0x6407380d519c6 0x1f8c188835900e6)) (q (w 0x2c7c4ed40d582fe 0x35606a8d9101cf 0x274c34081f70075 0x19445e58de11ba6) (w 0x301437d88870cee 0x1d8c4678a970e5a 0x3d142f9845e8077 0x2434394807716b6)))) (q (q (q (w 0x1142188cd910bc6 0x109422c846100ca 0x171c2de8cd304d6 0xc4471189510b86) (w 0x207c06a801913fa 0x25e4505876311ae 0x1f8c6c88b8713fe 0xea188c17f0b32)) (q (w 0x166418885c38c7a 0x27fc06a817f0fc6 0x36445058a01170e 0x7c4759431192f2) (w 0x19447e38bcb068e 0x3b7c39389fd0df2 0x233c443831100e6 0x2e1c4ff8a0b0ec6))) (q (q (w 0x5fc3f1859912f2 0x23a45b643119b22 0x1be432885951796 0x1d8c46788870732) (w 0x23a67dd8e208d03 0x23f402385011f21 0x19415282b10472 0x1abc2428eb48473)) (q (w 0x3c0c45346af8d52 0x299c39782390d5e 0x35b45be850d0af2 0x18f46bc81f103e6) (w 0x2e1c32888e914ca 0xb5c37d83090002 0x3fca11cc359065e 0x254c39085f1010a))))) (q (q (q (q (w 0xc4442d823914b6 0x16643f1817f01aa 0xd647a4801912f2 0x1f8c188885b065e) (w 0x2b1c06a817f0032 0x35666588ea8033 0x8e62c2817f9bb2 0xc461cc8f8d1fc9)) (q (w 0x62357c72d179d 0x10745464019994a 0x393c22e84d311d3 0x363c7884a6780ee) (w 0x182c340852d0b56 0x1c04640820f0df2 0x94431e8ee11bc2 0x234c45188cf110e))) (q (q (w 0x1a06396867717c6 0x3a34533890b1226 0x194431e870f0866 0x2c7c642860b0df2) (w 0x11cc3ee4b058cee 0x2c7c4f289171677 0x645c38877160a 0x21de3508743161a)) (q (w 0x21dc582cac71a51 0x96473f48778bc6 0x1aa43b18807129a 0x227446989d31796) (w 0x2d7c44a8887152e 0x299c21986351122 0x1be4328863d1bc2 0x254c4fc89fd0c16)))) (q (q (q (w 0x2c7c393877713b6 0x19dc5638abf0e5a 0x27fc500890d0e52 0x178c5c386a110ee) (w 0x281212ccc851b22 0x39446f84877994a 0x2a9c3ee494d994a 0x257462088d7103e)) (q (w 0x1ddc4f68a39129a 0x2b1c3f18ca5163e 0x2534652891e929b 0x9666c8825910ee) (w 0x30f402785fd1c9d 0x2c7c042823b1e9a 0x24943948077170e 0x36b212cc97904b2))) (q (q (w 0x118476588778aee 0x44466a494d92f2 0x323456b85770b0a 0x18b2088c79b09fe) (w 0x274c4428b5f1776 0x182c38486f90ca2 0x1e445834a678c7a 0x117c2198a671a52)) (q (w 0x2145c38a650bc6 0x1e446274a6794ee 0x194459389d2954f 0xac455387e30df2) (w 0x134c2808ecb11fa 0x2e1c5328a770c7a 0x34042bb8452960f 0x4445838a66961b))))))))) (q (q (q (q (q (q (q (q (w 0x1074211842914b6 0x36445058019129a 0x396c51f411192f2 0x296a4a6c0f10206) (w 0x34a437e85851bb2 0x1f445a589cd05f2 0x25141ab894d0276 0x36403982d701ae)) (q (w 0x23f443381ad0a26 0x14c037807500ca 0x642f183330222 0x25e46c88a0b04b2) (w 0x2a72088c9791eee 0x25361cf8e3f16a6 0x294452a847313c9 0x145c090853a94cf))) (q (q (w 0x1a8c32889fc8a77 0x207c46b8a9c960f 0x2592593ce230752 0x7bc58649658732) (w 0x143c7468c2515f6 0x253c2168f32961b 0x2e1c4f689e71d5e 0x3dd449a442d963e)) (q (w 0x38fc21683991fca 0xf944648833103e 0x1d0c586813706b2 0x10cc27385871b22) (w 0x160c2bb826b0992 0x37a21f2c0730df6 0x16ac57486590cae 0x24c44e283650d46)))) (q (q (q (w 0x28044fc89db140a 0x25e403986fb07ca 0x2c3458f800104b2 0x44439687430032) (w 0x9ac25585871b22 0x7bc6a585830aee 0x160c2bb826b0886 0x2814583893087cb)) (q (w 0x22b41f2442d93b6 0x27b412988e487cb 0x27160d18ee8915b 0x139c1f2851d08b1) (w 0xf962c1857704d6 0x2c1e16b83991785 0x279c47282b10499 0x299c4e28b0713da))) (q (q (w 0x376437d842d06b2 0x15d406c851300e6 0x1cb4037807500ca 0x2c1e21c8f6e885b) (w 0x1be4447824d179a 0x1d0c4f28bbd1d5e 0x2d6e4f489ed0e5a 0x3764230851309e5)) (q (w 0x2d6a5ddc4291292 0x27844978c9b0346 0x1b025adc74313ce 0x1be451b82dd0dbe) (w 0x28e449f8a550206 0x20ac54b8ca70d06 0x2f8c3208705150a 0xe641f58829155e))))) (q (q (q (q (w 0x24c52842dd8e5a 0x20ac54b82dd14be 0x24e1cc872d07d6 0xb760c58df51389) (w 0x3da449f86811271 0xb740498c9f06be 0x1d0c0008b8716b6 0x201c78840939b22)) (q (w 0x2abc44488a3041e 0x22f446188c51582 0x16bc2d58de11ba2 0x19dc37c860b0c7a) (w 0x24c44fe8bed0206 0x28044fc89db140a 0x10b45dd809313fe 0x2c3458f8001170e))) (q (q (w 0x24e6c881ef0e5a 0x334c546841d10ed 0x2c9c0828baf09a6 0x1be4328860b0c7a) (w 0x276c50289fd0cee 0x4160ae8b8713fe 0xd6437d8ae91471 0xc51942dd8732)) (q (w 0x35e2001c2dd08e6 0x279c447824d1bda 0xd64533800313da 0x2eec0758073020a) (w 0x3a406b857500ca 0x2e1c0f783e50126 0x44412c8d9112f2 0x329400c8b0d163e)))) (q (q (q (w 0x3eb456b826a8007 0x1e442c28aa71d3a 0x642f180031a52 0x9ac7028f0e8007) (w 0x194437c82548127 0x27fc50289fd0cee 0x27b475789e6820b 0x8f415281050666)) (q (w 0x2a32082c433009e 0x19dc12ac6f90c16 0x279c4f28bbd0c7a 0x18f412a42dd93da) (w 0x28144fe86770ca2 0x134c16e833313fe 0x15d4032810508be 0x3b428f80d9083a))) (q (q (w 0x3c440208574820b 0x228c28e80d9100e 0x230c4628aaf1112 0x1be43058de1117a) (w 0x19dc31e8c010b56 0x276c5028bed13fa 0x439689ff13f2 0x32a2020c55d01da)) (q (w 0x27b44f38eaf0a3a 0x9ac25580410666 0x4142c385770bee 0x1b9c4a9832d15f6) (w 0x2e1c5868727163e 0x2b1c3f18ca51b22 0x96408880030e52 0x28b2001c9790032)))))) (q (q (q (q (q (w 0x300455d88bd09b6 0x1c0433b86510c7a 0x25aa00cc72d0c16 0x642b285e71636) (w 0x182c380876308fa 0x19dc328872d0c7a 0x118420e89d28033 0x374c46784d3110e)) (q (w 0x1944396863d0ec6 0x1aa40f88e908083 0x234c44388a31796 0x22aa082c63d119e) (w 0x3a3c11d82a5041e 0x7cc621411180ee 0x62212ac2ad0caa 0x154c2aa89ad1e0e))) (q (q (w 0x2d2c0098ea31056 0x12f402680491296 0x117450982f9092e 0xb5c7f1892b08c2) (w 0x37c03183590df6 0x268c4bd8b1701ca 0xb761118b1f0852 0x19742f7872f1571)) (q (w 0x15a466f87490cb6 0x26cc4d38e690356 0x204443f80df1256 0x1be417c88131192) (w 0x3812196c3590446 0x134c19689ad10ee 0xc544bd806308c2 0x1be417c88091526)))) (q (q (q (w 0x88c5c389b106b2 0xc5658f89a305ae 0x2092196c42b1e7d 0x1ca1f2c7390afa) (w 0x3bdc012437786ee 0x17de3888c22885b 0x3422320c4711f79 0x1c24108867b1a66)) (q (w 0x1b7e31e8caa8d03 0x1be400c8ab115e5 0x36446e689ac8033 0x2c5c5c2892a90ef) (w 0x18e44678a9701be 0x26f433b87771356 0x26b45c389b11b52 0x241c6c289b71b22))) (q (q (w 0x15f4320487790ee 0x22ae7c189948c83 0x254e1d48aa31715 0x26ea4cac9df1bd1) (w 0x53a43bc8771b56 0x6e41e085d50242 0x53e62980728243 0x33724e2c8771371)) (q (w 0x37a41d64a13887e 0x10fc4fa43ad950a 0x1954797861493eb 0x28b60748e828cab) (w 0x11642308b091b5d 0x10a428f85130de2 0x3a646188826946f 0x154c7ea48278a1e))))) (q (q (q (q (w 0x36e2533cde31ade 0x108c413851f007e 0x332438b8ed71b8a 0x10ea413cd7d0a1e) (w 0x1f047e2883f0956 0x26cc57986551376 0xfc6e3443b8aba 0x10ec4d7842908ba)) (q (w 0x189c10886251b1e 0x207c18986c7007a 0x221444e807311ae 0x3d3c4608db5117a) (w 0x269411183991a42 0x3a342cc850f0a42 0x27143888dc501e2 0x209c4de86770e02))) (q (q (w 0x10cc4dc8b871362 0xe7c5078d168877 0x241c4a58a67032e 0x88c08e812917e2) (w 0x1c446e2850f134a 0x1a844e28e8d0b32 0x26c441389bd0cee 0x1a92312c9b9170e)) (q (w 0x26b43098d171bbe 0x1b1c1f381a31296 0x2d344e0860b0c7a 0x207c3f4892b120e) (w 0x371c20e8423135e 0x390c46b80eb01ca 0x20a444280730a3e 0x34847a7843b1b6a)))) (q (q (q (w 0x18944d18fa51546 0x3c441389bd0cee 0x3a344d88dc50b32 0x88c4dc8b870e22) (w 0x143c4e289a50866 0x1d0c50b8ee481cb 0x1bec71d40eb934a 0x184e2ea8c9c8877)) (q (w 0x370a312c6fb0f75 0x1ddc4d58627962e 0x26bc21183148d4b 0x241c43b89a505ba) (w 0x26ec35289ab0a86 0x34bc4db43158eee 0x360c5cc8651137a 0xa047da88131192))) (q (q (w 0x189441583eb07e2 0x24ac4d785690356 0x37c37d82dd0062 0x269c58b80eb12f6) (w 0x26944dd89b30446 0x30644de42dd90ee 0x385c76b85cb0b9a 0x143c4bd85590236)) (q (w 0xb744d58711162e 0x26ec43b89a5062a 0xc56195807285bb 0x3b5a16ec2dd1b9d) (w 0x2ac45c2432b8ba6 0x30b403946a58ec6 0x6ac36c8bc28f77 0x230637d8357177e))))))) (q (q (q (q (q (q (w 0x346250bc7971e51 0x7ec0394a678346 0xbae17682ea83f7 0x1ca183c30700e5) (w 0xbb4077437586ea 0x346068807281df 0x1ca06cc0d900e5 0x3b403940e181c2)) (q (w 0x806100807281db 0xe2a170c2e100e5 0xc04039438b85da 0xc0e18180728603) (w 0x1ca171c2e300e5 0xbb410442038406 0x836176820c8413 0x1ca182c30500e5))) (q (q (w 0xe0403943838706 0x2a1657080728703 0x1ca551cbdf00e5 0xbb45f947b78f6e) (w 0xdc61b880729573 0x325214bc29700e5 0x33340394abb85da 0x2b6e56d80729583)) (q (w 0x1ca570cdc700e5 0x323c0394b0d9682 0x2c6e6858072962f 0x2d9a59acb3500e5) (w 0x39840394b4185da 0x2d9e6a5807296b7 0x93a5deceb300e5 0x29b4039424f85da)))) (q (q (q (w 0x2f7e733807294db 0x1ca5ebcbd700e5 0xf440394bed9de6 0x25e176809687a3) (w 0x1ca5f9c2ed1e55 0xbb47e74c19997e 0x1bb617686ec9847 0x1ca616cf4b00e5)) (q (w 0x4cc0394c319fd2 0x286e1768a1a8267 0x2882627c2ed1f71 0xbb47064a2185da) (w 0x31ce639807298a7 0x1ca176c2ed0ecd 0x32f4039476796ea 0x323e6a4807296eb))) (q (q (w 0x1ca172c2e500e5 0x4245e04073982e 0x27165b989c49783 0x2dce305867719e9) (w 0x496092811f10d9 0x9aa60bc0d31aa1 0x28e264ac57f0b22 0x10a41b54c9d9b0a)) (q (w 0x15742c880191462 0x2e1c5198a0d146a 0x32a63a186a105fe 0x6454685e70075) (w 0x28c4328863d0c16 0x32a428f841d0852 0x19dc3738a0d146a 0xbfc37d8b871466))))) (q (q (q (q (w 0x1e4c3cf8a3d145e 0xee64e897f067a 0x28bc19ec72d16fd 0x1ca43c9879f147a) (w 0x255c4d5803b126a 0x19dc19882d71156 0xbfc5c38a33193a 0xec6c88a2e8077)) (q (w 0x8441548b208077 0x248400189068f3f 0x17c6b78a249643 0x1cfc17186f696ff) (w 0x1cfe41589a885c7 0x94a4d4c4e71ae1 0xd640d682b11a06 0xe7c1588b24993b))) (q (q (w 0x11840218b66964b 0x1b3c4f54ca988b2 0x32ae38b8d1493d7 0x37e231fc5a10c7d) (w 0x111438d85370de2 0x2c2c0618a24997b 0x35e2641c50f1906 0x28ea65fc36303e6)) (q (w 0x2443d54ccd8a86 0x4ec0ba83610066 0x1f543f38d6505f2 0x205c40e81431696) (w 0xb5c19e40339726 0x14c23040918662 0x257c07d813b0fcf 0x23245c28a7b0baa)))) (q (q (q (w 0x38cc40888130faa 0x69451d833105ae 0x111c5d6845a99a7 0x334c06c80ed144a) (w 0x28ec207849714f2 0x34f47114cd38a3a 0x845d680d90662 0x12fc22d80fb00a6)) (q (w 0x22d42298a7b12be 0x147466982c7199e 0x6942a98a3b132e 0x22d266ec94119a7) (w 0x2e12681c553092e 0x31ea685c5691532 0x340c28f4c7b81d2 0x345622e843f0a1e))) (q (q (w 0x3dd268cc50f1991 0x2a5c6874d33872e 0x3c2a687c6fb1696 0x28ec07e852f1c4e) (w 0x34f62cc85c11e7a 0x14bc4cc85011acd 0x351647c85b101fa 0x34f46a288531475)) (q (w 0x94c15689b91656 0x303414088591a9e 0x68c687882b07d6 0x1cc439786450d9e) (w 0x1cb453d8a230ad6 0x23242bc85691496 0x1b641ab8e331026 0x1bec69989ef066a)))))) (q (q (q (q (q (w 0x29cc3c48aea9a7b 0x20ac1f5838d1a7a 0x292c39581a31a1e 0x204c46485790ad2) (w 0xd5c19a86d91c66 0x1bec69989ef0e32 0x3d5a575c72d14f6 0x3f409d852f0846)) (q (w 0x170479e8a3b09f2 0x1cac3c487730b32 0x108c4c344f98d9e 0x1dce2e08f3d094a) (w 0x9c22d8c8308a1 0x1a6c05c82450942 0xbb43b987791cb2 0x2cac25585011332))) (q (q (w 0x26e412982ad11f2 0x1c6457584f914e6 0x57409b8d3313de 0x21643e88d4f0df6) (w 0x303414082a5071a 0x68c687882b07d6 0x1cc439786450e56 0x1cb453d8a230ad6)) (q (w 0x23242bc85691496 0x1b641ab8e331026 0x37d45254027866a 0x29cc12988f90386) (w 0xfac1c6837b0f12 0x1cac0d18d0f1056 0x9c4af85c90aba 0x15a4525872d14f6)))) (q (q (q (w 0x38cc40988c90af2 0xdee1ab83350db2 0x107453989d314ad 0x298428f8f231bb2) (w 0x17241bd86e70e2a 0x29ec525802712be 0x203c445872d0df6 0x23242bc85690aba)) (q (w 0xcd436c8e331026 0x8420b402786ae 0x144c279845905da 0x25246ec84291776) (w 0x85e215821686f7 0x128607480d708dd 0x31a4279c50f15f5 0x10bc34944f9802a))) (q (q (w 0x191653d895f1242 0x1a6e2ba8c251449 0x13e428788231602 0x10c4350826a89f3) (w 0x262c6808a608863 0x29823b9cc2f0b72 0x261e28785f70c96 0x2bec4c387730861)) (q (w 0x378c62744318a1e 0x5a4c3cc030ee7 0x2adc29c8015104a 0x1b8c6f18c4f01de) (w 0x261c412c4f30a1e 0x261e71c85990a1e 0x261c07680d90d35 0x111c6ab49879c72))))) (q (q (q (q (w 0x1e840eb8a251317 0x13fc6128ad70c02 0x36407689870b32 0x20d4430854493a7) (w 0x18f41998aa116e6 0x232c36f48358cee 0x20d4503820714f2 0x29ec4af85b50752)) (q (w 0x295c49089ef14e6 0x14e407885210bc6 0x1bfc2cc8575088e 0x15d46808b0b1382) (w 0x36420e89d303de 0x390c28780ed0a3e 0x1664279843109f2 0x30c09645b5930e))) (q (q (w 0x16d417688251806 0x16d627c8599130e 0x4b451482b30a79 0x156a159c2291382) (w 0x2adc650847f0b72 0xacc371812d082a 0x2adc6378012825b 0x262c0eb447f888e)) (q (w 0x13fc56b86010f42 0x180c28081d6906b 0x102430c7a30bfe 0x295c53d8a790df2) (w 0x17d43ae8861188a 0x21860ab82490682 0x20d4430855b0125 0x4b423f8535007e)))) (q (q (q (w 0x1c4438b8de30a3e 0x390c28782b30dc6 0x16d4279843109f2 0x16e44128a14825b) (w 0x3640618ab7002e 0x1a6a2dac4f3001e 0x3ba2dcce3901da 0x16d409685b91bc6)) (q (w 0x46c23f412d8a1e 0x34c482851f082a 0x13cc287813701c6 0x20a45138a068b6b) (w 0x388c53c8a93040e 0x29ec4af88f9164e 0x35c07489ef14e6 0x11fc49085351bee))) (q (q (w 0x1c4438b8e3909e6 0x10c42da812d10b6 0x11fc01f8c8d09f2 0x1c4451284f3088e) (w 0x16d409680d701d2 0x15d427f8646840f 0x35c10389c10566 0x143c2da812d01d2)) (q (w 0x3772096c4f309f2 0x2ada103c7a1059a 0x160c2bb80170186 0x195462342b3825a) (w 0x22244518b73100e 0x230c4628b5f155e 0x2bcc37c8de1117a 0x1cb433b860b0c7a)))))))) (q (q (q (q (q (q (w 0x295c2148d2c8863 0x29cc53d8a790862 0x12ac2908a6913de 0x39ec66044319a32) (w 0x281223fc51d08b6 0x10c453044f3988a 0x8a437286ff0e3e 0x9ac22985f70c96)) (q (w 0x16142ae850f03de 0x8a609685830aee 0x4b44cb843f08fd 0x8a461284ff0566) (w 0x105422c44318b7e 0x4c319800d082e 0xacc11484ff0862 0x4b609685770b06))) (q (q (w 0x2f9466f801d0fd9 0x8a63288a97190e 0x1c5c39e85cb0edd 0x10c64e885368567) (w 0x2612232c16108c9 0x331223fc5a90752 0x198430d44f98f02 0xd5c7074425884a)) (q (w 0x1b64676453585ae 0xccc1cc87051c1e 0x14c11e89aa8b6b 0xc4c09d82a5041e) (w 0x20cc40f87d708f2 0x19322dcc3330362 0x3dc422e84110bea 0x80c0fd8305009e)))) (q (q (q (w 0x1c9c11f823d0dc6 0x3b406c886d00ca 0xccc1ec8a3b1356 0xccc29a85bf854a) (w 0x1c141cc89350362 0x28f42088a388beb 0x1b645df8a33194e 0x28ec18b86c7170e)) (q (w 0x17d41f788291526 0x1c1449a85b911ae 0x16e619981b10732 0x28cc65386c91855) (w 0xfac4148aaf170e 0x2f0a2fac32f0732 0xe6419782d70362 0x1bf461545f78dfa))) (q (q (w 0x37c49a46339462 0x17dc48986330356 0x17de6978a3f1462 0x186c01582730411) (w 0x28f2319c6e50c3e 0x191e1ac83571da2 0xafa325c2030c41 0x64c56e42bf8f16)) (q (w 0x19867f784608c9b 0x28ec4d5813704b1 0x1b1e7dd8a9c8d37 0x206c4eb889513d5) (w 0x1fb61cc885d0cee 0x3460688d510f6d 0x83c0d98e8711d9 0xcbc16b88150c92))))) (q (q (q (q (w 0x1cb41cc869b145e 0x28ec7ff874301a2 0x19263938a3a81a3 0x3443ee83590bed) (w 0x28ec34d8a2f0f4a 0x1ca43b0874313f2 0xbfc32440d19476 0x1f72068c0d11476)) (q (w 0x3bac518896f065e 0x104456f8a39147e 0x2e1c51980d1147a 0x2782068c9f91476) (w 0x28ec06885f7963e 0x1ede0c98d0a81a3 0x205651d8dab01a1 0xef2412c7291475))) (q (q (w 0x3d3241ac0d1182e 0x25540898d510056 0x2e1c0b78835021a 0x4363248a3b0e26) (w 0x24d2004c00918a9 0x354464780cf128e 0x37aa067c13f00c2 0xd144768141033a)) (q (w 0x2bfc1fb83fb0596 0x3a9c4368c3d047a 0x2406780f100ee 0x4344ab8e6f0752) (w 0x28bc40a8a3d104a 0x1ba437180d10d36 0x278438682ff0dfe 0x33e51d86490e26)))) (q (q (q (w 0x4361d489470fb9 0x39bc08688151479 0x71c0df893512ae 0xbfc38689e1019e) (w 0x34432486ff0e26 0x26ac34d8a2f1476 0x3460e28132819f 0x21d4069806d1161)) (q (w 0x4ce32389f8821b 0x18920a0c4970b2d 0x159a1fdc3650ad2 0x12f478f45618ac2) (w 0x10a430d845d0932 0x21d403685110de2 0x9aa086c10d01a6 0x25242c18e05198e))) (q (q (w 0x15d40318dd90852 0x126608680e301a6 0x5022b3c4eb198d 0x14e422d8f790aa6) (w 0x18c08d844713ea 0x29ec73787b68c8f 0x292c4a08a7912be 0x2b9234dc72111aa)) (q (w 0x257c1fd81930b46 0x1ba6525894114f2 0x2e346d987a90d35 0x9ac1b585530e4e) (w 0x12f40268f790a0e 0x191c0318e2f0fba 0x38c06985750932 0x125c269842901be)))))) (q (q (q (q (q (w 0x18c22e810d1bb2 0x10a407180d30aea 0x34c2ba806308c2 0x105a323c0e30852) (w 0x1a6e230845900c6 0x106c22e80771435 0x1f740698875082e 0x8f23dbc0e30852)) (q (w 0x1c9a35cc7290d72 0x1a6c3ee86b90c66 0x13c43a80d301c6 0x10a4323806308ba) (w 0x1ba41c681888d73 0x27bc503832f1182 0x29e44dc80b31c82 0x33c35c8a4b1282))) (q (q (w 0x111c026804f0092 0x11742a985550afa 0x1f743db80630026 0x125c269855d01be) (w 0x1a6c27484ff1bb2 0x10a4069810d01c6 0x902031c64710ea 0x2ce2cb8fa90cbe)) (q (w 0x1ca44908ccd1495 0x13fc031861b0d66 0x3b9c57a410d8852 0x36146978af1121a) (w 0x248447f86fb06ca 0x62603185431246 0x27ec5278d2b13c5 0x1bec1b281a11572)))) (q (q (q (w 0x24546c28d2f163e 0x292c526893711de 0x13fc03186490312 0x14e408686e50a06) (w 0x154c2be8021189e 0x125c27f84e90166 0x18c214845d08b2 0x36f4059410d8aba)) (q (w 0x6264998429081e 0xb2401582cd0411 0x24b2120cf3b1622 0x8403c42c98f42) (w 0x1294164860703aa 0x22cc27f80630852 0x2c436142c98f42 0x8cc10440b18c0e))) (q (q (w 0x16a468d89ee8aab 0x6943968d0b0d46 0x29e4525894114f6 0x1acc59682b31242) (w 0x134c601864f0d62 0x1984230861f0c42 0x18c21480210056 0x24453d4647825a)) (q (w 0x29e4525894113de 0x2b2c61c8aab1242 0x21d43238417189e 0x246287812d00c6) (w 0x1ddc5038c0913dd 0x280c7fe83350662 0x191e79d81f10ec2 0x19261118ed512ed))))) (q (q (q (q (w 0x4ea120c78b0481 0x1f540b288c102e2 0x90440887e1140e 0x27bc324884b101a) (w 0x34bc2ea8cdd12be 0x21d40d28647010a 0x109437985210aba 0x14c2cb8f3b03e2)) (q (w 0x6242a9814108c2 0x292c1b28429025a 0x1c9c4908a791282 0x62404885330a62) (w 0x434031812d088a 0x23243278d828123 0x212c11988130d7e 0x22dc2178a070412))) (q (q (w 0x8473984c70592 0x10a479f845108ae 0x2484048810d0aba 0x29e40f8894100c6) (w 0x1104766817a82e3 0x18c490810d02e2 0x1afa0b8c0911476 0x131c79f88b70aaa)) (q (w 0x3f4404b8d270056 0x10a40b88dbd0cbe 0x24451d8063021a 0x1abc7188a7a82e3) (w 0x62632782a50d6a 0x6044678c7912bd 0x17ec312802714f6 0x6061b2855d0f12)))) (q (q (w 0x1b0c058818900f1 0x10bc50381a30302 0x105c1648c4f018a 0x842648e73098e) (w 0x114453c864f08ae 0x3aec3108f3f094a 0x28ec0b8861f1f96 0x10a443a89211282)) (w 0x1e6048810d00c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,16711950505),(2,1769950938648330244),(4,7896026206651404198021),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,21104030014092485154350856367713730626),(15,15975186632399147565061),(18,13960265861),(19,614056042955797040141665804313),(23,4685909879624235917343),(25,127943905626919233609600878491002411275116520040804033885882228758),(26,1324087980348203017),(28,7261870192367526728186649626689543),(29,616568798629556285809763983385),(32,336758078692604697362341601374),(45,720660063086321799),(49,1876121),(54,950348592085876873),(57,77380661164097658315481140),(60,74962293178196358008455221),(65,7674638256169058181253),(66,17047003262),(67,7563885733583007129735),(70,515044717463179285298995593348),(72,72846230235980892369633333),(73,8855450585157201887367),(74,389300641935232441916208542080267184160785),(75,1139537709519003701),(78,1085491220019945631),(80,139103321989303),(81,131401304367238),(84,68009751991578509574258824),(85,507587455961990950708201242668),(89,596756318203862990421751333020),(94,9298240002969432727748),(96,15827698255900247826451),(99,9076816018191838494867),(103,14362550358),(104,8892344059557907259444),(106,77380587633869427754893522),(108,1204276),(110,631425591254550762235765325996),(112,10268745780),(114,118208775200839),(115,136902083084342),(117,105564391579709),(118,1089588),(119,702645114552483893),(121,14647012049144898576388),(122,93696104730989123407650835),(124,140752589136017),(127,14647012062339038109700),(130,7768581348177560984756617976012901),(131,14647106643980540108804),(133,127007485730952),(134,8892362089351995424821),(136,418473304882338445146926669925),(144,9408807857625299656851),(146,7896030709700805820502),(147,1117010915759415428),(150,1843415),(152,963870386419859607),(153,8154424756458767228981),(160,9298167940976811319452),(166,11602063187184625969806798658113034208593295138841),(167,103366039478324),(168,67102393593621030745907342),(170,631415919036265032420110344324),(173,8301967165713808564359),(181,8154397717272777048200),(182,1144036915261579422),(188,62870636590030026458628232),(189,136354474942489),(191,9445872513900076564690),(193,67102393472023290715431047),(194,15503483006),(199,47189744013587044282383003897085272081),(202,864777999537676313),(218,5866771764702901993526),(239,419247152002633912475250924964772883513348),(240,1153060609606516893),(241,1153045214430617760),(242,96718751334932021088878623),(243,307041169708493862060008423452),(245,8523364151436378431641),(246,9076766447803705073727),(247,1966243),(252,1315079681447600132),(253,95119098552372),(256,92919806599220),(257,125905424130100),(259,1085497267669442729),(261,138003139313814),(262,1026915284114505781),(266,1324087980348203014),(267,13960028293),(273,1376313),(274,1040457420286337199),(276,4649875534353193507883145869481268954156859421),(277,1035927981531652230),(284,9445872513900076605650),(289,1806001728584532012),(291,1153045214363123871),(293,77380144857956366622785709),(294,38388006967746293205008432),(295,864795044049289269),(296,108505778346419773397311553),(297,96718234826097957221376017),(298,287236245327359959558202499117),(299,102266259734690),(300,136904298536984),(301,1387139475112861741),(303,61146779990770191806619569453269368848),(304,419248481433552829839782983538869195358236),(306,130870204740245898366582796),(309,131956026753228),(314,918838238302544004),(315,1135037413527748797),(316,130302598029444),(321,67132321926044153138071459656651702325),(322,59489443474633438990124932787111059488),(324,13577312602188096593959),(325,578539513006268212442194661313869657817135),(326,115457101809206639326847023),(327,1153045214564720797),(328,1035927981732978822),(329,105016045478050),(330,76775866424604137023193254),(331,1107986125392363572),(332,113260906135695),(335,77380661434359819607441570),(339,2576138394884560044429112944885777),(345,1153061708313092311),(350,4503172830366779974592985813885070),(351,9408924951217691918511),(355,1148554259388358860),(360,77380144848943670346965168),(361,594279228240111296478551834760),(366,138555176583265),(367,74356059173766546995822742),(368,12282388532),(369,9408947487359112798260),(370,103365100068916),(373,837769598262722613),(374,85772108619829),(378,1387141674337476644),(383,136905774579798),(384,103915862663220),(385,12685041716),(386,12684927028),(387,103366039732276),(390,2089209),(392,2576145825245948874594892160344089),(393,11437260579666835849238),(394,1121500773102043188),(397,819741999438700567),(401,104465886920854),(405,8228229759804418359455),(406,1035945571167289477),(411,93696104726487173115076630),(412,1148554809277931677),(414,38388006895662857422520349),(417,77078356066364783519350943),(436,77378373745326066140283042),(437,9298271534214339461316),(438,77380661164105355031191705),(440,1139514621251829812),(441,77380587593326032367927453),(442,106115557072948),(443,106115556941876),(444,139101174472756),(445,69219305198651678483742773),(448,139100905906228),(449,139100905775156),(450,5152281742740121736583994464714894),(451,84628312646242003098738696),(452,9408974489714014150812),(453,9298010295745312423989),(456,96718677547955176494858271),(470,34894767858756205590257700058195897279868710518814),(471,311992928758686608703401328670),(472,869299743725289634),(473,8523364144837630902408),(478,869282149525799048),(481,860288146021327007),(484,59848063818106017361830023),(485,1148522920622260386),(487,13960249479),(488,42374274431837276079937585243319713844),(489,1842008532686258180),(490,1144019871287582878),(491,1144019320927789214),(494,279807395833728110513388732462),(498,76472749431397802812129414),(499,96716463925156082155233305),(506,15503482966),(509,15385147560757259837469),(517,1135039063399170237),(519,16980304077),(520,16980582641),(521,1153061708514320560),(522,887298196832829572),(523,896305396087570564),(524,950348591616016516),(525,124804368744580),(528,178125984538628),(530,132506520928461),(531,114362967720069),(534,5192928283521803732414859400233093),(535,1116998264529788953),(536,609137834401373061459521863817),(541,11363757332347612487733),(542,1468229558850871302),(550,609136323133350497794323972231),(551,1040455773166428295),(552,1035945575865442438),(553,981902929958592674),(554,689119468974743604),(562,12839492374438441623585),(564,127008022667411),(565,15053020595190753755202),(567,923326993851793540),(569,38388006967746290789048373),(570,932334193106534532),(572,96717644530288698027540505),(573,986377388634980484),(574,14093884496543895789647),(575,314470925933374899175100301343),(577,37783433336941040001228877),(581,3969690555134157295794631275832246199942234148),(584,1040449725516685447),(585,126941195970631135958433804),(586,125909249695949),(588,131956765106329),(589,941346890590560388),(590,64985740238497216365363254),(591,1711436585126035507),(592,112710814769286),(594,1035950524204638342),(595,138554371768461),(596,1139536613564719249),(599,13577312602189103489072),(600,108203214755541699263078479),(602,13577312604388730724423),(604,1153045214430224529),(605,1139532766213562525),(609,1148557009844699232),(615,131402243891334),(616,8781650092015765151889),(626,277330608654923736974124138512),(631,8302025738897511932049),(633,16107044928),(636,1148557006153900205),(642,72846082459332233862955144),(646,14020088513050138124341),(652,711649014467035166),(661,314470925933374893678213390389),(662,108202919607636519708975187),(666,2393485284176420696551638926860310),(668,122060220711062),(669,1108007568553533587),(671,140202162249863),(678,136902150922352),(679,968378385771675798),(680,129661795582611912733114394),(683,9408965510005369061569),(684,1108007568553951367),(688,2150175606465101724096830399414301),(691,932352884737114247),(696,127008761110663),(697,307041169708493860410606764060),(698,131951194325124),(700,1711436585126035516),(701,9224385467181551575197),(704,1139540462795194525),(708,2576153250165031468994611361783840),(709,1013431975707672733),(714,314470925933374897526504087590),(722,14093884491595690663998),(723,106389051208812818512216095),(730,2576138386119663353243921593606166),(731,8855157818742407356548),(732,4340821930860688337830562024857622),(735,35560013257610758863507964109445799961),(737,2576175538829649066693219569819701),(747,77380661380295180246335647),(748,1008928926440464542),(749,1144037465621446814),(751,130857387475110),(762,41376562118931613307625170204426149920),(763,136903559659574),(770,633900261816956547207403921565),(775,15436906723),(777,633902378211998703342578843807),(779,107598678058758090038738980),(780,15839568036),(783,135805055565988),(786,15385147558008749228085),(787,92365487005748),(791,132505044287624),(793,1112515015196606517),(794,13208440776058035019846),(795,76775866424604137023455430),(796,14093884498193632993367),(799,1022576860013929463193937829926),(800,1153060608935755995),(801,38388006882151508784439321),(802,42208019379169517842754484141772210229),(805,1062975419295539252),(806,314474552489432272435614572573),(810,7464808182514804135206361469042733),(816,1085487370118168709),(818,139104395993293),(823,1080994217999302828),(824,1135039063399170220),(825,1135037413527748780),(829,108203030288100962167349295),(832,18777455066105985320142322010513727513),(835,1153054011261837488),(836,1148544913740849359),(841,2576153250165031459985212882280473),(842,1148541613930717359),(843,1040449724644516002),(844,1144046262788341934),(846,1153054010859167904),(847,1144045712428351662),(849,37783433354930146722947097),(850,314474553079777631738687561757),(853,2292184664665230442980263334379552),(854,9445881516150522241184),(864,2576175532481275687022846613389334),(867,38388006967746293205024828),(869,11363568183911840456729),(872,140204713124023),(875,38387453430295199356477462),(877,2292174748148151892795913272614918),(879,13134644792563942072388),(880,128150638416193211930918962),(886,633901773121827541579377868853),(890,122060220711091),(903,38388006967746293205090369),(914,139104933036273),(927,125732897218704626883469329),(928,1144052860663316666),(933,549915913207270752794039535923839021449238),(934,1004398385019617423),(943,626472622134718654160500687036),(945,14093884498193834369118),(947,968374536339898420),(948,1720444884026638398),(949,1445725306757038142),(953,8117513234126059266101),(954,1153061706366836926),(955,2040023),(963,96718234826099057001693229),(975,2576145825244878819315182056243225),(981,2435051291319650533380),(982,1148555905367113890),(983,1751958533056086060),(984,1787965337157812228),(985,968380035039117471),(986,1823994134176776196),(988,3514711),(989,103366375022644),(990,103670074928321627548999702),(991,3514653),(992,1769972931565568044),(993,11843318661460032880688),(994,124826092412252981700476978),(995,32038674285319895036256262),(996,3252489),(997,3318031),(998,14352044320389790793794),(1001,11363716799951167488053),(1002,3514649),(1003,3547417),(1005,3318043),(1006,1253428),(1007,3416349),(1009,138555177050236),(1010,3547421),(1011,13960249353),(1012,3547423),(1014,2576145825548512271807736621473830),(1015,14905541226988472623148),(1016,3252519),(1018,14499618272979467206722),(1019,12876304794493026664514),(1020,1783483730447679532),(1021,14942340130748496445506),(1022,1819512527466643500),(1023,1842030525603495980),(1024,124826092304153396034289690),(1025,126035128804232467466305562),(1027,1720444884026351671),(1029,1144031964371361887),(1033,3547445),(1036,3137847),(1039,3547447),(1040,11363649248705334648877),(1041,118211594346631),(1043,140202162569384),(1046,123708212650120),(1049,3547457),(1052,140202162446495),(1053,32039338435667140194697220),(1054,3219805),(1056,3252551),(1057,3318087),(1058,126035018231867610875183154),(1059,127243944051482240049889330),(1060,14610298737421724516418),(1062,96717644530285399425548319),(1063,3318105),(1064,3318109),(1065,15503966423),(1067,2810177),(1069,1286196),(1071,1153054011597381808),(1073,864771401797632064),(1074,1134987379439861884),(1075,1143994578694602878),(1076,314470018648552225717470101535),(1077,262472305979671133941301526556),(1078,963850593599782998),(1079,136899667083292),(1080,819735405523927094),(1082,1876131),(1083,16711688360),(1087,3514721),(1088,684627416702812184),(1091,3416421),(1092,3449189),(1093,3481957),(1095,38388006967746293205008422),(1097,3449191),(1098,3481959),(1101,1008886589873487968),(1104,2393604140929220610521119093817382),(1105,3481969),(1106,1013431975908991133),(1108,9408852908469007163545),(1109,38387453493340096380002329),(1110,6490965339398829265720892677603353),(1111,8265145769249180598430),(1114,136354073264332),(1115,1085498366040055973),(1116,1116993323170717828),(1117,1148541613997547677),(1119,14056927951404959334448),(1120,37782510824075525760655389),(1126,1148541615004549255),(1130,77380661402831324217852123),(1133,14020088508101261893661),(1134,711647910324084761),(1135,1153061709319733421),(1137,9408924951215812640820),(1140,3995921928164706455996816526426192),(1141,77380587633869427754893516),(1146,1032478869355459468289835966483),(1149,9408924972110761697442),(1153,131957302001805),(1154,1335320),(1156,869298643609600052),(1159,7748766888976957276835357435682910),(1160,2576175538829464527169595507990557),(1166,13577312605488242360365),(1172,5192923331761425220952177470046368),(1182,262460819450183652363227676676),(1187,314474553264218049226603929629),(1188,15369773275),(1190,2576175538829538215069448933728281),(1193,172882219708903693465056883652379491352593),(1202,2576175540339293496502987849465878),(1204,9445877012551230136485),(1205,2341921085449179524859513423507037690847414707777910177858),(1206,13245334269153927553118),(1208,77078356084376432981581986),(1209,139099160182836),(1210,96717644530288698296041501),(1211,9408663734191759048854),(1212,17114800353),(1213,11275542662),(1214,9408979020804250935458),(1216,140754468610253),(1218,38387564200851427920691238),(1220,9298240004069145542852),(1222,3991994022093203360272890240274414771796033580),(1223,67103463518288104782012558),(1224,9298240002969432629444),(1225,1040432131183157383),(1226,275381894428727563850984708452245631397117784807104556),(1228,16644120592),(1229,93696104730988573517619222),(1230,86441664383096057816621070),(1231,123709152592029),(1232,111228481112410981474877544),(1236,131956496613585),(1242,124826276857169123924820030),(1247,107763347816583),(1249,9445881510652964200638),(1250,132506252222617),(1251,136905304703062),(1252,1080987070233444377),(1253,16107413638),(1254,11363757332347545362457),(1255,16711688304),(1258,38388006895662307666550809),(1259,2576168110282645202702860428959782),(1260,314471832037259129113675030553),(1262,1004416529646256264),(1263,111225344864159682825822285),(1269,13208422760010325221414),(1275,9408979020254294057170),(1287,756683909819277361),(1289,118211392823449),(1291,1139543211641413805),(1292,824251101054427268),(1294,16577765540),(1296,68915892922445920463781941),(1298,136349240836228),(1299,96718751551107551914565649),(1301,37783101291044111051563044),(1302,11275575430),(1307,125908847034536),(1315,14020088509751603200059),(1321,6752310062980900307046),(1326,689119466826997812),(1331,792374714829082662683344609305),(1333,1148524020133937302),(1334,76473819180403598176731188),(1336,1040449723704950919),(1343,114360417583239),(1344,96716463916146683877253149),(1345,76473782579684604398510133),(1346,9408979012007419551796),(1347,14093884498192558907423),(1348,1148524020670759074),(1349,1720444882952806462),(1350,2353039321721917269672125079879748),(1351,633902378470248625573864153250),(1352,3383639),(1353,3383607),(1354,14093884498192760234015),(1355,3416445),(1356,14056855885013754445856),(1357,130857387319462),(1358,14093884498193834369086),(1359,1153061708313116883),(1360,888879335955602834946219499542),(1361,103366375276596),(1362,1080985970789310621),(1363,1139547610023706843),(1364,1153061709319864540),(1365,1148539965200285846),(1366,140202162249881),(1367,3383679),(1368,3137917),(1369,314474553190408551085539557407),(1370,85838345315539250143535116),(1372,864791187838902297),(1373,1135011021691519029),(1374,139104931807296),(1375,1157562001754161216),(1376,1148557009845149748),(1377,940927521757194316084163289133),(1378,1148557007965921468),(1379,16980582625),(1380,1116981224716894238),(1382,3121473),(1383,141295700901952),(1384,9408947493956987871391),(1385,869283245211238424),(1386,5645379301272462032926),(1387,1153054010859307228),(1388,1148557009375428796),(1389,1148557007965921332),(1390,314474552489432272435614580767),(1391,17114833145),(1392,11275386932),(1393,633902378027486230457500319903),(1395,7932847631706153353351),(1396,35062058781549237465686041),(1398,1148518521434792086),(1399,1148518522240098454),(1400,136899398647832),(1401,14020097521898996146268),(1402,139654150996065),(1403,127008023134358),(1404,14093884498194169970782),(1405,15101214925),(1406,14093884498194169970750),(1409,122060220391559),(1410,136904298168416),(1411,172882219891467661308025227170367893020711),(1412,15369781381),(1413,1148541614467727495),(1414,9445872513899069415476),(1415,11843381719552337100862),(1416,1153054011127603376),(1417,869296994543542434),(1418,140202431144086),(1419,1121500773101920308),(1420,14130714927699797540944),(1421,77078356138407532808126516),(1422,100065826226228),(1423,2039991),(1424,15100739608),(1425,62870636590026727588167815),(1426,21104030026474000835185441459411345425),(1427,314474553079777608646191734809),(1428,131951663906868),(1429,262470492037476332793191841836),(1431,17181909175),(1432,4685909879623765975069),(1433,968383332164452484),(1434,9445872513898734166068),(1435,9445881489758954447001),(1436,1148522370866495638),(1437,46246098636266370899648567),(1438,309517654212968338040381743121),(1439,1107989974219931795),(1440,8449559153043764707381),(1441,139654620700759),(1442,77380587498732848208527522),(1443,13758939272),(1444,860288146155643045),(1445,3416373),(1446,1108003719927292039),(1447,869295345141883030),(1448,1135012671898640540),(1449,3137857),(1450,314474552120375780576875249695),(1451,314474553190503135476223541328),(1452,13023973340269412933726),(1453,9445872508950931677236),(1454,1335449),(1455,3383655),(1456,14093884494344469831742),(1457,116010759012502),(1458,9335052421375286984858),(1459,109412279697460),(1460,140204712927420),(1461,9408924968811085684889),(1462,38388006967746293205024816),(1463,139648245415964),(1464,77380550699847784177729733),(1465,59489565191378213216601385787728773198),(1466,138546787024920),(1467,1085473624411127944),(1468,4686035998006323879967),(1469,3121461),(1470,14056941434712560672818),(1471,9150521918143880896649),(1472,127008023117960),(1473,11400650854583918886972),(1474,14020097521897922011165),(1475,2040039),(1476,11843332145867414478898),(1477,106389641527148872808505361),(1478,106113140965521),(1479,3121463),(1480,93696436785893249061896230),(1481,19608019637851744244579809760379093014),(1482,314456417236916848212670988320),(1483,2576175539735826751411898984890400),(1484,14020097521899197399100),(1485,132506252247176),(1486,15369781412),(1487,633902377990565719612000018577),(1488,309521885637763895933809229853),(1489,711652310518341665),(1490,9445881522749001547998),(1491,11806208974138932191257),(1492,500914421643819640010504582637496452988972),(1493,9298240002969432588484),(1494,136349240860804),(1495,1013431975908999325),(1496,15385147574505182167100),(1497,126035128889807458127020068),(1498,1139531116677685405),(1499,631425893485965129096285642909),(1500,38387896242220013063675951),(1501,1031448024491245704),(1502,135802303840308),(1503,309521886338924824917369618461),(1504,2535593380602265058317868655181855),(1505,287221736446443473408195182624),(1506,26296534923593984560586777),(1507,1153054011731607725),(1508,77380550699847784177729740),(1509,107598678099293235598630948),(1510,2535603292888877994092713793224736),(1511,309521886043632799601534566432),(1512,100616052613255),(1513,139103322128580),(1514,109413420802182),(1515,8449478073406662443060),(1516,77077212197062438848536726),(1517,1085498366040080493),(1518,114363102429319),(1519,74356059200793092361044020),(1520,702645111263600673),(1521,14093884496544365289527),(1522,126035128889807458127282244),(1523,1080964527896445060),(1524,309520072839492420532810653728),(1525,2292179711696774801765023678332960),(1526,1031427681043161140),(1527,1040451373978804359),(1528,1080982120351064196),(1529,75566940541927565508919349),(1530,963857191877664902),(1531,633902378470275652120437309614),(1532,15790975927630359363637),(1533,1126035161940942995),(1534,96718234826099057001496593),(1535,999887088877985934),(1536,14020088513050473963612),(1537,135254830145686),(1538,14020088513050473570349),(1539,7084252354570109820981),(1540,9076667379610442629270),(1541,1121476580557750358),(1542,96718677547953526690521113),(1543,314470926191642825358326612016),(1544,14093884498192089227295),(1545,126034501659974903068532741),(1546,1153054011731583152),(1548,77380587498725151291490356),(1549,14093884496544566927454),(1550,2150128559605231334346751075393563),(1551,9408979015304142626978),(1552,314470925933374897526839713823),(1553,8744783608421733941301),(1555,35061247124809994245414944),(1556,963857191877664901),(1557,38387674710156541732233248),(1558,77380587593326032367927348),(1560,76473413554725098936934452),(1561,118210789040275),(1562,1117010917370028164),(1563,314470321470415540720478142508),(1565,108205022599515166275854434),(1567,2576145825245690521095919175467039),(1568,14093884498192089145375),(1569,287236245327382478658266857508),(1572,8195039304452853096163089016373292),(1573,140752589529248),(1574,1153060607928934560),(1575,702645114888028213),(1576,1135037413527888044),(1577,986396080735313973),(1579,9335137974922383736992),(1580,1040435979809603759),(1581,1153045214363517088),(1582,32039854985043497856811012),(1583,9113547359708362563741),(1584,1148524020133937318),(1585,1031448570488758405),(1586,633901773896658352168423358624),(1587,1153054011731746992),(1589,1148550411634614448),(1590,1148557007093506231),(1592,77682819088773634267422908),(1593,131951932522548),(1594,5030428809146035426556830275846204),(1595,74961075454362628134158481),(1596,14093884496542821785631),(1597,16644284550),(1598,2576145825245948775514051426123793),(1599,59847953106111429574983815),(1600,108203214782563847118823462),(1602,67),(1604,140204713058509),(1605,115759332993862430590492697),(1608,1153045214429700129),(1609,1139516821281816738),(1610,131956228079773),(1611,314474552120375782775898505247),(1612,1085494518889906311),(1613,9297978754048064987190),(1614,2535588436701712204815144117805073),(1615,9298194926832661831741),(1617,1153045213557809305),(1618,16712081633),(1619,14093884496544566927422),(1620,114362363953204),(1621,1148539965200187542),(1622,869298093987987519),(1623,123314603042287727034376258),(1624,4237311749177297981555786200275051154778791982),(1625,1085491219013312672),(1626,14020088505353087230043),(1627,11437373172956122243091),(1628,633902378470248625024578281678),(1629,1080994217999442092),(1630,1148544913472413903),(1631,37783101291044110783127597),(1633,9408974517204422500559),(1635,936862535100989575),(1636,140202162667727),(1637,16980263117),(1638,136353803935769),(1639,1117015317564457119),(1640,1139547059596484767),(1641,614085665253889908952623456281),(1642,1144034165945630846),(1643,9408979023552426025150),(1644,38387453493345594139607071),(1645,14020097521898996146236),(1647,14020088509750529450013),(1648,7748672788607977055102741042888751),(1649,80273342496881),(1650,1148557009039663292),(1651,9076766473646994022559),(1652,1148557009375387855),(1653,11437233557518913232918),(1654,314473646274561299195126587417),(1655,9408924972109620846768),(1656,968380033428299912),(1657,389327891109150983242244042177918649106438),(1658,7261909810680282510471119617310798),(1659,1720444884563615838),(1660,1148550411634622679),(1661,126035128867289459990233148),(1662,108312969494662),(1663,15503909014),(1665,1117015317967151310),(1666,118207567093831),(1667,14093884494345342009403),(1668,767558489734897463723427094553),(1669,314474552489441279634735104029),(1670,631425893818038048723517841570),(1671,126035128867268016761929781),(1672,968374535937269896),(1673,1148554260596318343),(1674,9150589481488368566408),(1675,314470018906806646048475709472),(1676,17114521807),(1677,1117010917370028062),(1678,9445746381771072995481),(1679,9150553446643297149060),(1680,124826276771579287373799446),(1681,77077913330993465621053602),(1682,140204712927451),(1683,136355616866513),(1684,138555176222816),(1685,2576175539735826751410799204818976),(1687,17114800369),(1688,77380661402830224773333190),(1690,108505446021268330798006310),(1691,8191336271656999207062),(1692,32039153918684608174850087),(1693,11400340056725499592712),(1695,1148557009912430780),(1696,132506252394582),(1697,124809469681817),(1699,1393957207461124122863912534668262649907879961),(1702,139104395993248),(1705,1108003719927685279),(1706,127007552839815),(1707,132504439890055),(1708,8855446074960102162568),(1709,122609439654024),(1710,1080995317645164735),(1711,8523364126693675565190),(1712,57730487923069800329682969),(1713,77078356160951921304895650),(1716,963857185367072791),(1717,11474446838078146068542),(1718,10537189489),(1721,77380587633858430155210914),(1722,314474553079768621790184005663),(1723,28317776302989068642133190450579977017154502541316),(1724,309519165776233357734605922340),(1725,115457101809206640601972815),(1726,140202431144134),(1727,9408947495606859612358),(1728,9224480048822248685746),(1729,14020088505352482988085),(1730,16712081601),(1731,121509995135112),(1732,1153060608667295932),(1733,17181909203),(1734,9335137989766461898914),(1735,38387674912839417496821815),(1736,16711950529),(1737,139104933036257),(1738,38388006967725399464140853),(1739,96718751334929271772938265),(1740,136351254347800),(1741,139104932864183),(1742,9445872513900143747292),(1743,139103053660256),(1744,118209782268051),(1745,1040435979809603750),(1746,87971601784967),(1747,14429905031),(1748,17114800321),(1749,16980582593),(1752,139654151798910),(1753,87421443252359),(1754,14093884491596093440062),(1755,115457101755155197662339103),(1757,2015400),(1758,16980336836),(1759,14093884498192559169598),(1760,117659019255833),(1761,92369178075223),(1762,135254360244374),(1764,140204712665245),(1765,1076486769141743812),(1769,314473646385435442613838397520),(1770,14765711556),(1771,1148557009912316094),(1773,2097320),(1774,1153054011597529264),(1776,314473646274736963223181254703),(1777,14765670533),(1778,1148550411634393254),(1779,314471832996706020120186093616),(1780,2576128490155799620174094440783916),(1781,314474552489265612859512143894),(1783,9445881516150320775343),(1785,1139543211977195740),(1787,1013431976714281105),(1789,420610109544301462175157514935315024281644),(1790,9445881510652964102334),(1791,16644251676),(1792,114852638899398225093468189),(1793,14130498728526183071776),(1795,1153060609606557853),(1796,9445881516149314142367),(1797,1013410532143865992),(1799,2393485284176568275008928950255638),(1800,2576175539735826751410799204630559),(1801,38388006751547119590703133),(1802,9445881518898898518175),(1803,1108003719927685270),(1804,2474746160557239841457292540551218),(1805,20771337599841348607198328976205774877),(1806,93696104730988573517668377),(1807,1139543212245663908),(1808,14093884498192558989367),(1809,11437553313092724842521),(1810,408555275982403930960687833136),(1812,126035128795205474451865645),(1813,1108003719927357575),(1814,1108005919286091926),(1817,11363757330148387864605),(1818,138003609215111),(1822,9372081033455855206592),(1825,15369732311),(1826,6235738175223916200071),(1827,9372067517708096217153),(1828,1013430876330262687),(1829,139654688333950),(1830,309520675531366173035708284950),(1833,126036604642849102045700197),(1834,136354877857879),(1835,130857387614374),(1836,131957436235919),(1837,136904097587350),(1838,1144046262788169905),(1839,138555176222774),(1841,116011228913830),(1842,132506252222621),(1845,1153054009516753069),(1846,96716463925153882997776413),(1847,1144031963700273247),(1848,1148544911861473446),(1849,1135030266232430748),(1850,136353804632183),(1851,1148557009912447198),(1854,57733181517058012800630920),(1855,2576128491667288936085707345477676),(1856,139104932995287),(1858,1071983717189468310),(1861,14093884489946423287870),(1863,96768365985945),(1865,1008926177124515936),(1866,136349979189382),(1867,113810326364294),(1869,96768366002321),(1870,140752589668557),(1871,7084369465202650300469),(1872,11437373172956055117849),(1873,123709890871464),(1874,9076766458802244731033),(1875,87971199082632),(1876,38387674710156541732233264),(1877,1387177409069375541),(1878,309519165997544756919495245870),(1879,5152356030023180206816579912515638),(1880,999917328065093785),(1883,1950127362490687541),(1884,9408695262138332397718),(1886,729663413110751364),(1887,1148557008100139191),(1888,16174915720),(1889,9445881521098123124919),(1890,855784545857036423),(1891,14905446628856175190060),(1892,1135044011402985664),(1894,136354543149262),(1895,1157565304919687264),(1897,9150670551779823460556),(1900,1116993323573371012),(1901,9445881516150320652447),(1902,1148522919883980959),(1904,108203030288100962368938063),(1905,14905446628856040955950),(1906,1135012670489198653),(1907,2576175539736011340463570250334263),(1910,1148550411634614491),(1911,1013398437381013534),(1912,8302034753244129132560),(1914,860288145685758111),(1916,96718234826099057001693231),(1917,14094316844857841688631),(1918,314474552120375782776435367961),(1919,106114214822033),(1920,6494042136800291659911),(1921,15975402818378354040882),(1922,126454105686044),(1924,711652309847171095),(1926,1116979575516307485),(1927,114363101937799),(1929,1116980129031184516),(1930,1117016417277452433),(1931,1117016417612955807),(1932,1148554259388268703),(1933,2393485283571957786742675072081942),(1934,124825944730198056974729238),(1935,981900731069595794),(1936,716156463525953590),(1937,1148550411231936732),(1938,96718677764131257143500817),(1939,1035937327917416615),(1942,2393539754444991196451996392751135),(1944,1153054009650970799),(1946,172884213794315999365151217887529065201710),(1947,517497323985521333182413652016),(1948,1153060607593316540),(1950,1148554259522642124),(1951,1035945575193837702),(1952,127004733988935),(1953,77380144848951916751347888),(1955,2576128482599459764189059174686726),(1958,8486322021958314688646),(1960,2576153251072795758373756790546461),(1961,633902378027481722461638492294),(1964,126456051982423),(1965,17614319690372888063741565640496234533),(1966,111225344864159682556985361),(1967,96718234970215894479208465),(1968,67128589932964404224782481017440477216),(1969,132505044304008),(1970,72543814313631552997195911),(1971,1080995317645164711),(1972,7896071240446439505981),(1973,20771337599837721755952508793843449885),(1974,7084265880767993774144),(1977,1080986520948162764),(1979,139654687866934),(1980,139104328851662),(1981,130857387548838),(1982,136354877710435),(1983,136904298528894),(1984,66800826311576019543400584),(1986,8264843959344669401113),(1987,15237582629113283747895),(1988,1153045214430617759),(1989,67102725648525156399890567),(1991,77380587633869427754893521),(1993,42540448154296152099453737660669501601),(1994,139104932864215),(1995,1013431976714248337),(1996,115457101755155196991250463),(1997,314470925933311831188131192863),(1998,37783433354932895636430873),(1999,7220825055145248243908484553678899),(2000,9445746396615620960409),(2001,124807321936022),(2002,1144014372185055295),(2003,136905304703030),(2005,139105067081924),(2006,1153045214564942031),(2007,11437661439067005837365),(2009,136354743623733),(2010,51177428023221085793878943490201993222),(2011,549917408791691628220373091263114515939360),(2013,14130777986341253455932),(2015,114362363879569),(2016,113812607926407),(2017,8194885795656482901274490455908384),(2018,139103053660328),(2019,38388006967746293205286972),(2020,9408979015305954599074),(2024,139104865722574),(2025,15033884768),(2027,139105067270350),(2028,14093884491596093415511),(2034,93696436884977388666396697),(2035,111225344864161882050240529),(2038,124826276857168574034927678),(2039,132505782591621),(2040,111225344864161882050142253),(2042,141304224686144),(2043,16980385960),(2044,135254830145734),(2047,2040035),(2050,1013430326641557663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3cd86330e41 0x1e3c35d40b18852 0x131c0588e730cbe 0x2e1c79f845108ae) (w 0x10a4086809100f2 0x3ba03cc06305da 0x147c37885131612 0x1e6031842900f2)) (q (w 0x1094032862f0025 0x1bc42888b410832 0x21d428f80e901ae 0x2f72048c0790852) (w 0x2892058c01309d2 0x116430d86b30e52 0x21d406b84170836 0x2442c8857f0162))) (q (q (w 0x1982062c42900f2 0x2442bf80c50042 0x216c03cc42900f2 0x147c27f80b28123) (w 0x11bc23a841908b2 0x1e406c8875082e 0xf3a048c0910852 0x244058c0b109ea)) (q (w 0x24603c80ed0852 0x2ce18d8d6913c1 0x26e432586b70479 0x1b943938043009e) (w 0x21d4076847b079e 0x10a403c809101b2 0x3145d6845c818b 0x36407686e50e4e)))) (q (q (q (w 0x376a062c42900f2 0x2e7430d82030d66 0x24423d83cf018a 0x21d403c80d901da) (w 0x144478f40798852 0x1945eb40918a26 0x17c59140c59372 0x9ac25487a2821b)) (q (w 0x26a407c84ef1176 0x23e44af89490b0e 0x6b40cb8a4b1282 0x1e450381b10346) (w 0x5c60c580631242 0x3a406b83cf1449 0x25244d484290303 0x28920c4c0791496))) (q (q (w 0x18c43a80ef018a 0x147c37885131612 0x3160c481710852 0x26a40c5806902d5) (w 0x3b3404d80791292 0x68447c8a4b018a 0x6244a0818d12be 0x15d20b5c0631242)) (q (w 0x5ac046805f17fe 0x160c7668f170136 0x6844af88f9018a 0x26a40c48941031a) (w 0x248403c8a4b1292 0x159a062c18b00c6 0x2dfc22d405f80be 0x26c63b82bd098a))))) (q (q (q (q (w 0x21c048416b89d6 0x5ac64a851f1ada 0x29cc214887501ae 0x23e40b8818b00f2) (w 0x25040cc895f035e 0x18c49080c5034a 0x35c0748bac818b 0x5c62a1892082d7)) (q (w 0x385c7b9418980c6 0x186430f84a31806 0x143c72180790852 0x3f4419e8a78835f) (w 0x14e4555843f14f6 0x28ec28782d719a6 0x8246d089ee8413 0x36406181af045e))) (q (q (w 0x18c49089b9175a 0x84721816b1282 0x2eb20d7c1891476 0x14a43b142098042) (w 0x18943ea88cf0276 0x3032120c36517f2 0x1894503882b0562 0x90453d876f0f1a)) (q (w 0x2eac1b584a50dd6 0x3145398dcb08b2 0x1e44a489a900a6 0x2bec007812d1476) (w 0x147c2ae80631242 0x144c5e98a7906ca 0x82406c816b1282 0x188c0d78a4b0852)))) (q (q (q (w 0x262453040c59332 0x144c57d8bd3018a 0x10a40d78a4b0412 0x31d453d40c580f2) (w 0x3e8c1c683bb0772 0x29e45d586fb06ca 0x27bc2ae85830b0a 0x10bc198837b0186)) (q (w 0x28ec0378ca9175a 0x252409689a90446 0x248403c842910ea 0x3140b5894100c6) (w 0x11442838458835f 0x30c1118c0300ea 0x10c7b24241801e 0x154c0108241144a))) (q (q (w 0x183428f85971ce6 0x1e421486e50de2 0x2eac0d780c502d6 0x27ba0d7c0790852) (w 0x1d543a8823306d2 0x147c21782230662 0x9cc5d6851301b2 0x21d45ce861b0046)) (q (w 0x31403189210852 0x8c4336827a8467 0xca46048c93045e 0x1d44f7808b169e) (w 0x30c21782230662 0x1bcc0108bad01b2 0x21d40d782330dca 0x3140b580631242)))))) (q (q (q (q (q (w 0x1b940ff82de8117 0x27bc30d8621169e 0x10bc11183310946 0x144c06c80c30a3e) (w 0x18c490842910ea 0x2eb403782228187 0x22e062808b0186 0x2f6530860d0179)) (q (w 0x8f407689bf1449 0x19c4205826d05ca 0x3f0451240c38946 0x1d547e882e501da) (w 0x10a4101864b0186 0x30e4dc808b00f2 0x30c72181891475 0x3145dd8a4a818b))) (q (q (w 0x30e04588750186 0x292c4a489a908c1 0x31604580790852 0x5ae22d8d7d0281) (w 0x313c3d482051dfd 0x504601850711aa 0x11142308d15092e 0x1e403184290e2e)) (q (w 0x178c73980c30116 0x150c51d816b018a 0x18c49084291372 0x57406285e30116) (w 0x28ec0c480c48283 0x5044a08c951a32 0x10fc22e414180f2 0x10a42a18a3b02d7)))) (q (q (q (w 0x31404580631242 0x300a0c4c079192a 0x16642d4871f1a36 0x2f42a187631476) (w 0x204c55789cd13de 0xd945c288c9117a 0x50453d81891282 0x248403c8a730852)) (q (w 0x29e406280c300c6 0x30e0b88a3a817b 0x18c06280bd1c86 0x390c0b58fd0817b) (w 0x333405e808b0852 0x22e0318921018a 0x2e4172806919c5 0xf444818273021a))) (q (q (w 0xd1c1ab82a51a7e 0xfac1f784c111c2 0x35741e38edd1ebe 0x39dc6eb8e59071a) (w 0x6ac5c3822312ce 0x1a844dc8877134a 0xd5c3ee890680d3 0x1a47d283eb0a86)) (q (w 0x21dc4d281ab0446 0x2cc431340699372 0x21dc4d286d1137a 0x10e467940c59372) (w 0x235c29787e9086a 0x19dc7cc87bd0dae 0x4361cb81090e0e 0x4340a0cadf1379))))) (q (q (q (q (w 0xac415487fd0f96 0x2a04426834b06b6 0x252c2d180c51346 0x2e1c4d882231366) (w 0x26e443b89a50356 0x4360e18600818b 0xf920b5c5cd0655 0x209c22384530b96)) (q (w 0x14da0b8cccb12ce 0x2d340b5826b07ca 0x259c3928ccb1aa6 0x5ae4dc87110a1e) (w 0x28b45708b311255 0x6264dc8877134a 0x26f20b8c50f02e1 0x4b44d681710312))) (q (q (w 0x3f120c4c16b1296 0x283c721842900be 0x19dc6108cd9135e 0x26dc4d689bd01ca) (w 0x88c392812d02e2 0x21dc4d28b871362 0x15642cc816b1296 0x143c4dc87110312)) (q (w 0xb7409689ac81cb 0x3012072c9b901ca 0x1cb44098dfb1192 0x216c495416b8df6) (w 0x1c4c4d18ced08e6 0x21dc4d289071b76 0x2e1c4d886770e5a 0x2cec4d141719372)))) (q (q (q (w 0x26945c389b1163e 0x5c60b889b910ee 0x26e40c4c79b15ad 0x2cbc0a689a2835f) (w 0x269c4d987df02ca 0x3e920a6c877134a 0x53441583eb165e 0x178c43b89a50446)) (q (w 0x241c4dc879b0ec2 0x24ac303818b0382 0x3a8c2c384ab09da 0x26dc3cd81af0aba) (w 0x3ac0b789b902e2 0x26a20a6c9b910ee 0x26e20b8c5ff11aa 0x5360a682319efe))) (q (q (w 0x6bc119c9a90bfd 0x1f8c3c88585154e 0x8ca0a6c9b9029a 0x6be4dc8791154e) (w 0x17fc4a687851379 0x88c6fb85011dca 0x21dc4d28b871362 0x1e140b842339376)) (q (w 0x283c5aa89bd0e1a 0x26dc0d789bb0466 0x21dc4d28b870446 0x252c4dc80e51356) (w 0x26e40c4818b029a 0xe5c084853482e3 0x26dc2d98b248313 0x26ec3c2879b137a))))))) (q (q (q (q (q (q (w 0x6244d18d9b165e 0x724470892b06ae 0x5c448381d10fba 0x21dc4d282230316) (w 0x26c407289ab0e0e 0x5344a589b9170e 0x88c07583ea82e3 0x304446b8833073e)) (q (w 0x26944dd80e51356 0x3bc20d7c9b910ee 0x1e144de81af0336 0x26940b886030f22) (w 0x5344a589b910ee 0x30441cf8e0282e3 0x88c07289ab0462 0x26e443b89a50322))) (q (q (w 0x161c4958ee51376 0x5344a581710b0a 0x37020a6c9b910ee 0x66e4d6817181ca) (w 0x5344d68adf05b9 0x2c7c4dc41af9372 0x20cc03480c48463 0x2e1c4d88db511ae)) (q (w 0x202c4de82dd1356 0x3e940a689ad01ca 0x21dc4d281af0462 0x10444db40699372) (w 0x26b416e8069018b 0x24aa034c9b9029a 0x26ac6e1806901be 0x1a60a689ad01ca)))) (q (q (q (w 0x241c3898d930335 0x32a20a6c9b900c6 0x150c18889ad1352 0x241c4de814d1346) (w 0x10a40318adf1b7a 0x26945c389b112ce 0x166407289ab10ee 0x5364dc86a100d2)) (q (w 0x24ac4ba83570fb9 0x241c46b80df1066 0x88c1cc85431b6a 0x21dc4d28b871362) (w 0x1a42cc80e51356 0x3fdc4d689a31372 0x20a20a0c9b90282 0x283c10783f10c7e))) (q (q (w 0x176c0be81bd0646 0x1dec50c8bd1137a 0x241c59780e312f6 0x24ac0d5835702e2) (w 0x26ac43b89a50446 0x26bc31e806901ca 0x26e45c389b1029a 0x370a0a0c5e30282)) (q (w 0x3944d5814101be 0x1f740b8890681cb 0x2b1c4d640e581ca 0x26e406289b901ca) (w 0x17c42f98a36818b 0x31416e89ad1bb6 0x3f1a072c0691372 0x1e6c43b89b701d6))))) (q (q (q (q (w 0x26b46ed8785137a 0x26ec034859905ba 0x26e45c389b1018a 0x1a407289ae80d3) (w 0xbdc13186a880d3 0x792062c355055a 0x33d2072c39f161e 0x1d943e086d5107e)) (q (w 0x25d2075c7011a0e 0x27c02841418732 0x277c32a8b2a813f 0x5c66c88a7a829b) (w 0x1b9c289842d0831 0x22d44c08afb05da 0x3f246498d250d2a 0x16145b48dc915b6))) (q (q (w 0x25e439b8799132e 0x5c60968171026e 0x2c840e989790985 0x190466a419b8bc6) (w 0x16140318fa11a9a 0x66c49281d3189a 0x9aa0b8c79902e2 0x18c7d08d4d0c82)) (q (w 0x1e640e98c4d0b0a 0x66c6c889208337 0x6be1eb84028337 0x132c00941e58cde) (w 0xb3420a8ad718ce 0x10a403489731862 0x3ce439c80ed0846 0xf641bc80d9166a)))) (q (q (q (w 0x319a111c5850f32 0x7946c44231859a 0xc247c481710ec2 0x23ac0f7873b1626) (w 0x11b47d684cb0462 0xbe20f2c5850f32 0xc6440b8b4b1f66 0xfcc64982a3041e)) (q (w 0x1cec58981e5068e 0xcc40b8870511d6 0x11b4001822305ae 0x3e2405984cd03c6) (w 0x7bc0cd812d0612 0x16147d684cb0462 0x8c40f7837b0f32 0x3eb40f184cb039a))) (q (q (w 0x16140cd81370f32 0x252437641e38446 0x26a47c9860883cb 0x8ce2c287990c82) (w 0x54649829b1845 0x85c39c80ef0eb6 0x81c16682310bc2 0x2b5c04e84ff1cca)) (q (w 0x1e640f181e50466 0x66c09b81710ec2 0x1a41118585025a 0x5c615b8068813b) (w 0x19ac135419b8546 0x7960e08d4c83c7 0x9d413c87390eb9 0x2ec05a84fb1e2a)))))) (q (q (q (q (q (w 0x1c2c0c88188840f 0x1b247c34189865e 0x93c3ad42179052 0x18d2111c73717ee) (w 0x32ec3ad423192da 0x39f419242338eb2 0x336c5588c108483 0x7fe0ff8068849f)) (q (w 0x98e3ff88730add 0x18ac31482a91a71 0x87e10f806884eb 0x16e2038c07100d1) (w 0xec4f0427990b6 0x9ee58c87648077 0x255c18a87bb0249 0xe341cc839f13c2))) (q (q (w 0x15d408f8bf48547 0x2dca08fcb17062a 0x12dc10a87f31086 0xca40788175050e) (w 0x83c01e87e91126 0x30844c288d711a2 0x3bd44ab8e6f1b6e 0x28c40fd863d023e)) (q (w 0x2fb41708aa30f76 0x1c044bf89e10e26 0x6c45c38a331472 0x28fc15180cf1226) (w 0xf413c8a3e807b 0x1a456f8791145e 0x27e406789130822 0x2caa13cc7290f26)))) (q (q (q (w 0xab444f82bd93be 0xf742458c43110e 0x2d8468385a50d92 0x182c33b87010eca) (w 0x31cc2df42c98c7a 0x23b410784330792 0x365c5138c810c6a 0x235c46888331126)) (q (w 0x18f40d886770e02 0x2ef439342dd9472 0xb7a172c20305bf 0x1b643cf82c903e2) (w 0x283451a82dd0eca 0xa8c0d886770e02 0x2e1c51980cf1226 0x2cc1728a311472))) (q (q (w 0xf4184827901e2 0x28fc20880cf1226 0x1e4c4fc806915be 0xf63948791145e) (w 0xe641f38b530591 0x2ec24d80b48167 0x31f409788ed007e 0x3341c68293053a)) (q (w 0x1bdc1928e6f03b6 0x1c4c10c8297024a 0x28c430780b313c2 0x28d40f882030602) (w 0x2e1c519897f141a 0x244c4fc81b1147e 0x9f41a38a2f019e 0x277c4b540b3926a))))) (q (q (q (q (w 0x2ce10080b2816b 0x2abc45185a50169 0xf9c414882f16be 0x182c33b87010732) (w 0xfc5fa40b58c7a 0x47c14b82411dea 0x33618187130432 0x2d45188fff0c39)) (q (w 0x2e1c5198a0d146a 0xe0405980cf1226 0xdc41c189350e9e 0xf41a3875312fe) (w 0x1e4c4fc8791145e 0x1a456f8a3f0e52 0x90205ac4111472 0x1c4c10c80cd0042))) (q (q (w 0x2cc18180b513c2 0x1d3c1c083710706 0x1ca43c98791007a 0x104451c80cf12fe) (w 0xea01ecadf00d2 0x244c3c98723165e 0x23b201dc03d019e 0x365c7af82a51d36)) (q (w 0x3aa059c3990362 0x1b245af88a7018a 0x2abc5a58be30b4a 0x2cc414882b1066) (w 0x19dc51a87ed041e 0xb5c3cf8399066a 0x4cc28f40b38362 0x6c437385f50852)))) (q (q (q (w 0x28bc059863d1462 0xf401d89f90006 0x244c0348adf147e 0x28e45c38a33019e) (w 0xee2fb87270822 0xf639b877f0ead 0x1a2059c20100d1 0x7ec03440b5847e)) (q (w 0x1860308068818b 0x1a2066c22100d1 0xa84052411f8406 0x496028844d0c76) (w 0x2892097c3f51d79 0x8d403441338132 0x16e0e7805a83b7 0x20ac36686d91761))) (q (q (w 0x3c020fdc3eb1c1e 0x22c52b4201856e 0x8865ef80688407 0x290c11ac25900d1) (w 0x9062d48d0a847f 0x25840df85b70779 0x38c510820f08fe 0x29643ee806900ee)) (q (w 0x298c3ce8a7500c6 0x36a453e8d29170e 0x9666d587291cbe 0x2a741a38ad31959) (w 0x223c11685a10b66 0x4dc0888041020a 0x33c33b82590df6 0x38c510820f0eee)))))))) (q (q (q (q (q (q (q (w 0x1063ee806300ee 0x2e14082c0df1271 0x290431c88cf152e 0x9643ee80410223) (w 0x33c6c880630cee 0x194408840418eee 0x36443bb80cf0082 0x19dc12c87dd00c6)) (q (w 0x4465a5843a8083 0x1a2116c06313c9 0x38c2db40418082 0x256c0df88f3171a) (w 0x15a45c54279970e 0x21fc5438279047e 0x336c45e88c7155e 0x1a843ee813706ca))) (q (q (w 0x294458f89e704b2 0x3c145c3804100c6 0x33a11fcb870082 0x8d452185a10eee) (w 0x1045c38137047e 0x15a42bc40418a9a 0x39147a6423f86ca 0x3a3c394807707fe)) (q (w 0x1040428b870612 0x3dda12cc0691b52 0x10612c8da90082 0x127408d8b331b89) (w 0x9660698137120a 0x36342be851d0161 0x914106820084f3 0x1c7c4f742018fba)))) (q (q (q (w 0x1d7212cc04104b2 0x1a213ec75707fa 0x15f4009423b8476 0x2ddc034429d8b1e) (w 0x2b9c107847e8543 0x80413c874d14e6 0x29e40318a5700b6 0x33c44af83a9128e)) (q (w 0x250409f81d31496 0x14e42cc87dd01be 0x371438b8a7b0dfe 0x46c00880d31666) (w 0x124453080690082 0x3af202dc2590082 0x4dc069805b120a 0x1484234812e8237))) (q (q (w 0x80639787fa825f 0x174434486eb0aad 0x174c2e68e9284b3 0x103c1f2845284f3) (w 0x1d6a151c4470a1e 0x266a15bcfd11fae 0x28ca164c7051ad6 0x1c2473a82dd970e)) (q (w 0x65c48a42df8612 0x249a172cba312b2 0x245217bc1ab033e 0x23ba180cbe11f0a) (w 0x2452181c8d90362 0x24820d9c1ad0366 0x1a20cbc95f032e 0x87403443158006))))) (q (q (q (q (w 0x25040d18920843b 0xc6e10e83288633 0x2a8a195cec500d1 0xc5418c434b818a) (w 0xc563ee885b0602 0x114c13c84d11d25 0x9e65da89830952 0xd6e28782a30a6d)) (q (w 0xda62e585d104d5 0x74c454824707ad 0x1dc75e43838aee 0x1a40018a24878f) (w 0x21b43bb89968793 0x241420a43d1882a 0xf2444d83d10a86 0x15d47408a248793))) (q (q (w 0xc44d43d190ca 0xf4443689970a86 0x1a2001c90500d2 0x367a1e3c003078e) (w 0x10641e4851f0a86 0x11d443283c71102 0xf4443640038006 0x1c2c16f40038006)) (q (w 0xf1e27f89a885bf 0xc0a1e8c4bf1a05 0x18f477041b38366 0x21e0db80868607) (w 0x32f20dbc5871bed 0xefc15f43e58ba2 0xf9e39b8d0c857f 0x184a146c7030519)))) (q (q (q (w 0x2e1c6cc43f58e2e 0x102e1ac8a5c87fb 0x31a20ac6831bc1 0x1c1455040c78192) (w 0x10362068c5c8193 0x2e7a20cc32f12c9 0x1bf412a41cb8396 0x109619787ec84ab)) (q (w 0x3382216c3591a1d 0x1c2c5e0443f8e5a 0x113619785348883 0xa2a22bc3350d25) (w 0xcd464e428b8e02 0x11d616b874a88df 0x1a2160c2c100d1 0xb1403442c38586))) (q (q (w 0x7f60fe8068858b 0x1a2165c2cb00d1 0xb3c03442cd859a 0xaee15d8068859f) (w 0x1a215cc2b900d1 0x1dc034407580ea 0x1ae035806880ef 0x1a2033c06700d1)) (q (w 0x194034405d80ba 0x86610c806880cb 0x1a210dc21b00d1 0x1bc0344205840a) (w 0x8be117806880df 0x1a211bc23700d1 0xf643224069847a 0xeb667b83ac847b)))))) (q (q (q (q (q (w 0x27f2114c6f90451 0x1dc22e447b80c6 0x105c117845c88ff 0x226a0f4c3c903d2) (w 0x1c546bf422f8a86 0x2d7420b847e8917 0x105c31844918792 0x106c2ba8685030a)) (q (w 0x105c673418590ce 0x34ac0f6851910e2 0x7b60018b971c22 0x6c41ac8867066a) (w 0x375443187830aba 0x28944e787110e42 0x15d4671812d1136 0x1bec24888810792))) (q (q (w 0x3ba001c50f0006 0x362c4cf44178922 0xf2420b85750f36 0x1c540c243c9944a) (w 0x22041e4822e830b 0xe001886d0922 0x8be24885431101 0x15d41178ca51135)) (q (w 0x8be5128c0b144a 0x8ba0c2c18510cd 0x8ea011c0231b42 0x7f41d843c980ee) (w 0x3a9220bc23b1b46 0x874117441b8e3e 0x246402089fe892f 0xaec12b449b970e)))) (q (q (q (w 0x265c69b449d858a 0x169a236c47708da 0x87c03444a589aa 0xbc45158a610953) (w 0xcbc5c48fc285e3 0xcb6003832c897f 0x8f2262c07708bd 0x31ea11eca7906b2)) (q (w 0x3182264c50f1046 0x1c1418b44d1843e 0x46411743178732 0x8ba26acea7027e) (w 0x74c26a80d300c2 0x35c11744ef81c6 0x141e0fe81da89f7 0xc8a02dc06100b5))) (q (q (w 0x1e1a095c21d0256 0x34c117451386aa 0x14c641184fa8a33 0xeec20345338a1e) (w 0x35f42bf8154880f 0x43c117415581d2 0xe5c61341198232 0x15363bb8a4a8a6b)) (q (w 0x154e0378065045d 0x177a2aac30d1495 0x292a2abc449019a 0x1a22b3ca43170e) (w 0x13f405c456f843a 0x15d63068b0889fb 0x37121d9c4450765 0x30ea2bcc447007e))))) (q (q (q (q (w 0xa94442806916be 0x7c40328c431796 0xb5406c8307045e 0x15fe31e86dd0d9a) (w 0xd1c447830f0d8d 0x2c7c4f180ed0afe 0x155452786770e02 0x1b944c8457f8ca2)) (q (w 0x165e21487271952 0x1a844c1857f1482 0x260c2cb457f8e86 0x21122cbc7430d42) (w 0x1d8c11888cf0a4a 0x182c37c872d0e02 0x1b8444a86348b4b 0x16942d3c5230a4e))) (q (q (w 0x1be43058777145e 0x293c39687011482 0x15fe2bf85970aaa 0x273c2bf8abf0e51) (w 0x159e2b38a4b13f6 0x2afc39685a70b85 0x1c0c37e860b0e52 0x2eaa2bfc2d7139e)) (q (w 0x147c30d84a3157a 0x278c2bf8a410852 0x291437286e70e26 0x290c2b38555149e) (w 0x292c4e786a1170e 0x1c9c4fd854d145e 0x18456a44a39496 0x1c287805a8acf)))) (q (q (q (w 0x95c173841680b7 0x8ec1608171041a 0x127220bc21f00d2 0x106e20d806905ce) (w 0x2abc6da8d051369 0x165e58f89e28aff 0x1f722d2c0e309a9 0x28bc0318a410a56)) (q (w 0x2c7c39389e30e22 0x293c52684111492 0x2e1c52184a30aaa 0xa9403445a79496) (w 0x14a46df45b7841e 0xb5c40b88cf062e 0xe6420587dd0222 0x1ddc58f8a2f13c6))) (q (q (w 0x169c2aa8a4f0946 0xcbc2cb440b9496 0x1f742058a4b0946 0xfbc7f688288817) (w 0xfbc2db8c8087df 0x2ef408f8a410c7a 0x216c49b85b5068e 0x3241cc87010e4e)) (q (w 0x290c52486770666 0x128c2aa8a4f170e 0x245458f89e30206 0x216c18045978816) (w 0x102c25185970b4f 0x102c2d384a28b2f 0x158c32e8c368b4f 0x2e5c5e685b58ad6))))))) (q (q (q (q (q (q (w 0xe64199835f19da 0x24da2dbc6f90e5a 0x293472685b710b6 0x29042d387290f1e) (w 0x28bc081859700f2 0x2e1c52187011422 0x278c1998555149e 0x102c48a84a3163e)) (q (w 0x2f0a2cbca4b0eee 0x3c45578e5b1df6 0xcd41f58e0f1052 0xe64382840b122a) (w 0xb5c2518555149e 0x213c2a245a78b2e 0x3a04524879f1dc6 0x29142d38359149a))) (q (q (w 0x293c290840b122a 0x165c16b84a30aaa 0x15165258b871486 0xa6c31e82791481) (w 0x293c107822b084a 0x290c18484a30aaa 0x12bc33d80ea8537 0x1a6413c8a410c7a)) (q (w 0x7c414d81db0572 0xbe417d8b0307c6 0x36d436486d50b32 0x292433b8513194e) (w 0x235c7558a4d1d02 0x2d2c44a88a31052 0x205c40d8a93103e 0xb940d983011336)))) (q (q (q (w 0x2e1c52185450272 0x245419a8a451496 0xe6438285210816 0xb5c2518555149e) (w 0x1c7c39340eb8b2e 0x3ae52580eb13c6 0x110c47784f71d25 0x11742308c53144e)) (q (w 0x1e42148a491e7e 0x2a4c4148a4b170e 0x293c7e989e31fca 0x3ac51784a30aaa) (w 0x4e62cb840b122a 0x76c05c82710419 0x355c1678049009e 0x24da024c0070a06))) (q (q (w 0x11341a386e303c2 0x2934392878f07d6 0xe6438183350832 0x3f9454988290206) (w 0x4e4520852b1492 0x293c2518fd313c6 0x292c5c38a430aaa 0x102c48a80eb145e)) (q (w 0x35c44d41e18b2e 0x140c16780490106 0x7840c581b30602 0x4e4520852b1492) (w 0x2e1c5218fd313c6 0x293c0758a2f1496 0x102c25185970aaa 0x362041c0750093))))) (q (q (q (q (w 0x226c06b8937089a 0x6cc081806500de 0x128c1cc840b122a 0x153451787030092) (w 0x1260418555149e 0x1260248fd313c5 0x20e05a82910475 0xc8c1948b4900d1)) (q (w 0xc8c10c825681d7 0x4e64bb83cb05ce 0x125a0d9c2c50169 0x7865778aed05d2) (w 0x8ea0b5c67702d5 0xba4535427183e2 0xa461a887d284f3 0x8ea13cc10f04f1))) (q (q (w 0x874032829b81d6 0x19740f9861485cb 0x12f416841f38df6 0x13c47a1854085a3) (w 0x1bc23042d185a2 0xc060f881da85f7 0xa82095c3bb0255 0x155a1f1c065043a)) (q (w 0x2aec15f440b8d0a 0x100c0df83d6857f 0x46a1bec37d0812 0x78c554411b81c6) (w 0x25c41f38f790b96 0x31b47bc80d483c7 0xf9e0f1850f0e6e 0x2b6c3ad836f17e5)))) (q (q (q (w 0x754039436f8e6e 0x10260e9840880e7 0x10666fe89c304d5 0x3400b80130005) (w 0xcfc1c583830d5a 0xdb42048d1d0d3a 0xb343ee81d316ba 0x4c006822e8707)) (q (w 0x3054276800d802e 0x1a1477682cd19de 0x91c2e3800c8027 0x180c2bb83c6802f) (w 0x16ec00644258c0e 0x128e62584250b8a 0x2f2400b84cb0bc1 0x12be659860718b6))) (q (q (w 0x186030806b0005 0x1ae13682730169 0x3ae07581fd092d 0x76a0fec2e900c1) (w 0xd2a24bc21d00ba 0x44c051434b8702 0x45c58a800c8147 0xac47ae41139426)) (q (w 0x1dc06d84d48703 0x3140d940db8392 0x72639b8b0c8367 0xa4e18f829303b5) (w 0x12f611d804f0105 0x7fc33184310169 0x342e585151a46 0x1e2c16684131622)))))) (q (q (q (q (q (w 0x39ac00641ff8e2e 0x104c1e083f51c2a 0x1b121fac7170f16 0x140c03a80b9094e) (w 0xfd40ff80a703b2 0x29e3c582cd0826 0x7620f9c1f31aed 0x319c00685030b9e)) (q (w 0x1a346f78c150d86 0x104c47189090712 0xddc1bc87dd0f16 0xf945a3826a83ff) (w 0x9ae22280771afa 0x7ac0978d7d1fdd 0x1a1472b840b00ee 0x4be67c86f1088a))) (q (q (w 0xf14030849d0951 0x2a6c7428da3021e 0x32087c685043e 0x1a143c582b304b2) (w 0x194037818484b3 0xace38a8d30830b 0x1e2c3428c1504b1 0x12741254259859a)) (q (w 0x17245688ae30566 0x1e2477686850e2a 0xf6335803c8497 0x2efa0e4c77f0391) (w 0x1f7448b42b38d9e 0x103c1b4835a86ef 0x2cca0f7c1ef0e2e 0x474071853d01a6)))) (q (q (q (w 0x15f4006435b8a1e 0x32246748d6306d3 0x4411743898e2e 0x32e2005c0150016) (w 0x32c17540118f02 0xed426386f70a82 0x1e0466b8ba50c1e 0x143c38b873712e2)) (q (w 0x8340ed40158016 0x1bc10280b48197 0x2c3c08a8e85d7 0x2c2c5b38ff8876b) (w 0xf16005850f0e2e 0x2c07480d71665 0x101e3c584068817 0x1242008c0150021))) (q (q (w 0x183c1b7401581c6 0x163c3c083b503c6 0x2c28787171912 0x2c3c083e686df) (w 0x2fc459f800287cf 0x10c603b8ec08007 0x2542248c359180d 0xbde17b89310326)) (q (w 0x2fbc03784a1189d 0x108c2228cff08ba 0xf9c1b7449d8016 0xf9e10c8c9286df) (w 0x32250c6ef0eb9 0x1af4375868f092a 0x322416344958d8a 0x131e00587171ac6))))) (q (q (q (q (w 0x13a42c086b3056d 0x30ac22f83471a4e 0x2eb459989ef0dfa 0x3a42648a5701ae) (w 0x2c2638a7b0116 0x24840d8855d09ab 0x7bc53d44ed81be 0xb22289c4ed09e3)) (q (w 0x38d41cc80f10b32 0x2ccc4f7872b0416 0x35b426480d701aa 0x2484287808b01d2) (w 0x1e9c0058a7301be 0x13b428987610a2b 0x1ddc2f183d90aba 0x333c1518d1e89db))) (q (q (w 0x257c289c40f1bc6 0x25042638a7b1662 0x13c429ec00b0a1e 0x15062298d1e89e3) (w 0x378c045840f0c82 0x1d8459887a712be 0x178c1ec853d09e2 0x13c6005850f1282)) (q (w 0x14f6530863d0405 0x13b6276855d09e1 0x390c006860f018d 0x313c0778e17081e) (w 0x85c61540c78a1e 0x3be1ab832f0282 0x3c6a10bc77709d9 0x344c63d44ed81f6)))) (q (q (q (w 0x25042a2ca7b09e3 0x153610b8a790ad2 0x6c437d83591855 0x155429889ee8aab) (w 0x153407480df1242 0x29e428785691282 0x14d44f74531842e 0x1c5c2058dc5186a)) (q (w 0x67e017819f14f6 0x33fc53d8fc714c1 0x2a9409385990baa 0x3a452b819f12be) (w 0x25042988a73017a 0x29e42b483590df6 0x1c24276419f842e 0x67a10bc33505ae))) (q (q (w 0xb9c193419f8eee 0xb9e0058ef504ae 0x2462276c5cd0019 0x153649d853181be) (w 0x2492082c105122d 0x3ebc2bf458196de 0xfaa2bfc3991526 0x4b45254597961e)) (q (w 0x76a0cfc777033e 0x8bc112820518c6 0x1c7c306844f052a 0x1bec11e4205843e) (w 0x197c24a422594f2 0x19dc13d423d9b3a 0x96c45f427b8e02 0x1dc212dc659180a))))))))) (q (q (q (q (q (q (q (q (w 0x2ce419186ef1ece 0x378c34b80c6889f 0x2c38f850f0a3e 0x3c41d482c8818f) (w 0x2d342668ae712be 0x38d42bc8e2b056e 0x13244f785e518f6 0x1cac371837f0a1e)) (q (w 0x12560cf8a071c0e 0xcc4266c4c913dd 0x81410f8da08af3 0x1c2078540840b) (w 0x1e0058bb51396 0x19fc5a5873504c1 0xea445588170592 0x27bc16b8e2301f6))) (q (q (w 0x1c4af85a90992 0x29cc0ae874314d2 0x67c52584951fea 0x15e40458a570dfa) (w 0x367439c823c800f 0x2c7fa8d8d059a 0x2c2878512847b 0x2d2c0af82f884c3)) (q (w 0x3ec1d488171726 0x57e16b87051c46 0x57c063c0c713dd 0x1574130895f0b52) (w 0x1bf40038941034a 0x292c490808b14ae 0xcc4063415f8eee 0x2484003855d02be)))) (q (q (q (w 0xdbc47540078eee 0x1cdc263815f83c6 0x15740038a7b159e 0x1d0c3bb819f140e) (w 0x368410440078016 0x78e005821f082e 0x257c530812715ed 0x82653489d50b86)) (q (w 0x78c530853d1ba5 0x295c328820913de 0x17a42f280bd01d2 0x15a44a0819f140e) (w 0x29cc53c872d0a1e 0x1ddc52580071242 0x35c59985388413 0x3b021b7c00b01d2))) (q (q (w 0xdbc66780d7175a 0xa821b7c0e9024e 0x27ba021c21d0086 0xdbc4af89d50a66) (w 0x29e42b4894101d2 0x1c49082091496 0x3a44a042098eee 0x292c0038a790ad2)) (q (w 0x3e2c65542a18eee 0x4840dc8127045e 0xa090c5d50782 0xe38b812b0776) (w 0x2cac14183a11335 0x4ae07d83310ff6 0x204c60982911075 0x1a9c54688a7113e))))) (q (q (q (q (w 0x32fc340812b0cf2 0x298429e860b0e12 0x295c45a8651093a 0x17a466480bd02aa) (w 0xc4f782d70662 0x29cc150812112be 0x288c534819f140e 0x157c2b286fb1242)) (q (w 0x29e428785691282 0x82453d8a4b000e 0x2502095c00b0eee 0x1c53c856909e2) (w 0x82453d812b1496 0x2844f740078eee 0x4b4003409d813a 0x378c02d8518800f))) (q (q (w 0x281c003855d0a1e 0x2bda003c777033e 0x295a02dc50f0ee6 0x8fc32880a19c86) (w 0x78a095c8131192 0x6e63b0819f840a 0x19dc455826112bd 0x2b3c39b815e840b)) (q (w 0x29cc1ec820514f6 0x31c005874314c2 0x31e02d8a4b1242 0x4ae1b2812b1399) (w 0x1c29080190141 0xa050ca2314d2 0x143c0508a7b1bc6 0x29cc09589ef14c2)))) (q (q (q (w 0x292c02d80c714f2 0x4202dc9211282 0x247415e40118ba2 0x2abc451867b100e) (w 0x19dc404880f16be 0x19ec4c640a18c16 0x26544cd40c78e12 0x22645af881f113a)) (q (w 0xbe41b0834f018e 0x1c2419882d70142 0x28630586fd0cee 0x16743998b590bdd) (w 0x3c422d84d30142 0x295c29c806f0856 0x174c04584531a3e 0x29ec33b88ab12be))) (q (q (w 0x1c29083090022 0x29840d28a2314d2 0x2c2558a730a7a 0x30d41e880248023) (w 0x1c7c2298e170a6e 0x3de42c7801113de 0x2c4a0850f0afa 0x4602d8a4b1242)) (q (w 0x117c4af89531331 0x354c2cc83d101e2 0x1c198885319fe 0x286225850f0e36) (w 0x29ec050819f13dd 0x4453983b51ef2 0x16c49089411496 0x12940a387cc8023)))))) (q (q (q (q (q (w 0x108441c883712be 0x59436f89ef091a 0x222443f89cd156a 0x230c46388130fca) (w 0x29ec11f81f71192 0x295c00c86511456 0x1c2908a610116 0xd940d28a2314d2)) (q (w 0x8fc328820280b7 0xd944e688131192 0xc2ba81e28143 0x2844f781b914f6) (w 0x25040088a7900b6 0xe5398a4b1242 0x164c539820514c1 0x465258dc914f6))) (q (q (w 0x12c2ef86751155 0x33fc2228d6d12be 0x164c539801104c2 0x13345258dc914f6) (w 0x295a008c0031242 0x1c290808b0032 0x29845398a2314d2 0x333c2e6849c8257)) (q (w 0x27544af815f90a6 0x4453c812b1242 0x3a4090412b9496 0x2ea2090c19912be) (w 0x18944518337196a 0x21ec43e881f152e 0x116c26985ef1106 0x35c2cc80f1175a)))) (q (q (q (w 0x194465f84810846 0x3a445a85371b8a 0x22c664840b14ae 0x143c29e812102aa) (w 0xcc45398a23000e 0x2c53087090e2e 0x292c0088a790006 0x460958a7b1242)) (q (w 0x5541f2849d0019 0x4ac53d80110016 0x208c4e540118006 0x444f7850f0243) (w 0x217c7e840038006 0x3fd4166823d0cbe 0x9468f401187b2 0x333c2be82a31a4e))) (q (q (w 0x96005840f04c2 0x388c2d483a90065 0x1bf419882d7034a 0xb1c1c4403381f6) (w 0x944af803314f6 0x295c5118a69081e 0x1eaa019c00b00f2 0x4ec00d8d7700fe)) (q (w 0x84410983a10286 0x38740b2816701f6 0x1f543df895f1a12 0x202440883f51526) (w 0xd9419e8e3314f6 0xcc4384803314f2 0x288c534800705ae 0x2c4a081a5059a))))) (q (q (q (q (w 0xc8c1f384028037 0x2c09483b90257 0x4ae005812a82ab 0x285c33382d11fa1) (w 0x1c7c166812b0762 0x2c28783d91fea 0x86401581da8257 0x30d403382cd1926)) (q (w 0x141a015c00b0256 0xac20183b1063e 0xb340958c3500ce 0x76400583d91fea) (w 0xb341ec8ff502aa 0xbea015c00b18ae 0x22d46938b330846 0x354c7168dc505d2))) (q (q (w 0x143c38f81290f66 0x63c272412b8016 0x59c23e8147090e 0x1f9455783ab02ca) (w 0x232445e8d0b128e 0x2e1439687010b52 0xafc053415586ca 0x257c0aa8a7b080e)) (q (w 0xac53c83e30256 0x1c530801b13de 0xb343508a2314d2 0x250452581a50006) (w 0x57c00dc00b1242 0x76402e80228057 0x87c2548c57046e 0xca02ec00b059a)))) (q (q (q (w 0xac02e89ef0e0a 0x29ec49089411496 0xae001801b04b2 0x8c17e82d514e1) (w 0x87c254823703e2 0x232440989cd13de 0x29e437d8365170a 0x6c12c8a7b0056)) (q (w 0xb3452589211282 0x3cc41b9401b8006 0x3fd40058593056e 0xb3400d837f07b2) (w 0x2e0c4e640238006 0xd8c3fc402b8df6 0xdbc001403386a2 0x27542a2405d8036))) (q (q (w 0x292c490805d12be 0x8c53c801b0006 0xf8c07484fa8047 0xc00d802313de) (w 0x7bc28a8a7a8007 0x232200dca070b26 0x29e43288d831d6e 0x1c0458a570036)) (q (w 0x6e0018a0714e6 0x57c668805b14f1 0x3f4426340239242 0x8c4f7405d99d2) (w 0x6c45988c2b12be 0xd5c0458a570dfa 0x30cc0c240239242 0x16c4f784450766))))))) (q (q (q (q (q (q (w 0x29ec0f78a790142 0x2c53989210046 0x6c09089ee8047 0xc50380231282) (w 0x153a00dca4b0a1e 0x230419e838d05aa 0x27bc094802514f2 0x29ec5988c2b12be)) (q (w 0x295c37e81b1085e 0xd5c525801b0116 0x8e4908003140e 0x4ec07f80f3075d) (w 0x201415a80af00fa 0xcec12e87f90f5e 0x30340b281670502 0x2fe441587d10f7e))) (q (q (w 0x17453c88c107f6 0x1c1ab80230ec2 0x6c42178a2314d2 0x24845258003140e) (w 0x1352011c01b0d42 0x35c0f640258b26 0x34ac4f7871f1046 0x29ec0128a7906b2)) (q (w 0x8c4a080e909e2 0x6c421780070036 0x1bf42878003140e 0x2484525808b14ae) (w 0xcc469d843a8007 0x2c544401b86ca 0x9600582568047 0xf2a02dc00b0f59)))) (q (q (q (w 0x2c64940a18016 0x2be0058370814f 0x2c6a079c00b1689 0x2c6b940ff8016) (w 0x4a60058a6c8243 0x25f2095c00b1de9 0x2c60f41558016 0x5960058c1882bf)) (q (w 0x30b20ccc00b0685 0x2c036419f8016 0x6e60058d6280db 0x3a5a0f1c00b053d) (w 0x2c47d41ed8016 0x34600580d0840b 0x2cca104c00b06f5 0x2c5db423d8016))) (q (q (w 0x96600585d684af 0x7fa087c00b021d 0x2c1b641ff8016 0x986005841a84bb) (w 0x105a140c00b0525 0x2c03942838016 0x886005822080e7 0x92a09cc00b0271)) (q (w 0x2c1ad424b8016 0xa4e07d801a8017 0x1bc05a8cfd1735 0x4b4001429f845e) (w 0x18606980608007 0x46a120c1930481 0xc50380770a1e 0x15fc41481408237))))) (q (q (q (q (w 0x360a150c357065e 0x257c3288a81159a 0x29ec0f78aad14f2 0x22c29e8a570542) (w 0xc1ab8a73000e 0x11b2003c32f14c2 0x1c7c00541ef8ba2 0x292c08d800713de)) (q (w 0x3ac2003c0031282 0x29ec598895f199e 0xc03b826b168e 0x292c08d8007088a) (w 0x285a003c12d1282 0x350c70f400b9fa2 0x3bc17a859903e2 0x5044158b4b0356))) (q (q (w 0x3ed452b832f06ae 0x20ac10982111696 0x17453d8141172a 0x1c0018a2314d2) (w 0x6ac19782d706ae 0x14d44af405d9282 0x1bec7098a7b155a 0x84e0d583570006)) (q (w 0x2504109805d14f1 0xb1404484fc80bb 0x474688813903ba 0x19a416286be8113) (w 0x98410c82e70d3e 0x1c7c509811700ee 0x1c7c7168d27116a 0x45c509805d13de)))) (q (q (q (w 0x1c53d802f12be 0x25041ab8a610006 0x13d42138a24805f 0x175429f81130a76) (w 0x22d2089c0770e2e 0x7bc58a82990112 0x1744f7811d04c2 0xc00380770226)) (q (w 0x46c01783d914c2 0x3346af402f9496 0xb3403b80b500d2 0x349c0368b8080bb) (w 0x1c6c08b8e2d15ee 0x174503406d88d2 0x2cc40018007005e 0x257c525894114f6))) (q (q (w 0xc003802f00da 0x1bc469381ea80bb 0x1742458de51afa 0xc003802f088a) (w 0x1e2c12e4007825a 0x1c06f8002805f 0x8f45a38d1e8007 0xae396802a800f)) (q (w 0x160c006405d86b2 0xe3bb800280db 0x336a044c0751059 0x44e1b28e3316f6) (w 0x79c24784891519 0x2740bd41178ae6 0xc51d811b94f2 0x333208eca071242)))))) (q (q (q (q (q (w 0x96c59541e78006 0x32c446488130522 0x1d0c05e41eb8df6 0x223c13f824c83df) (w 0x1cb4435836503d6 0x7ae31e86510cee 0x84e24484851519 0x84c5348a2303d5)) (q (w 0x19dc328863d0c16 0x8c20f5c6fb14f6 0x96e39684350b5e 0x233c4438f9f1089) (w 0x16ac2a58fd91f8e 0x1944305825b03d6 0x28ec5a181ef14ae 0x29ec39686fb0006))) (q (q (w 0x3c40d0813a83d7 0xa0c19480531332 0x232410f871d0fae 0x1a8c66d82d513de) (w 0x194439683650226 0x112431b411394ae 0x15ec63d86e30dd6 0x257c1e384e70a22)) (q (w 0x29ec2cc85b3175e 0x60c63d425d839a 0x3c5c45a8153131e 0xb244af838d1c92) (w 0xc51d81030c86 0x35b20a9c1cd0e5a 0x54c4f7828300ca 0x288c435848104ba)))) (q (q (q (w 0x15740018a3b14d2 0x25045258a7314f6 0x3a8440c8afc8307 0xca41dc8bf484c3) (w 0x2eb417480651b46 0x87c38e828300de 0x2b0c131406f8006 0xe9c1d18813152e)) (q (w 0x2be416488d7119e 0x60c231867d0b5e 0x44c03789ef0206 0x2d0c53481ef14ae) (w 0x29ec39680031476 0x281c0f381eb14c2 0x60e4908a73023a 0x54c0c0c4230301))) (q (q (w 0x2504045806f13de 0x151c2b185ab078e 0x292c0f58a610306 0x24840018a3b03ce) (w 0x29ec08e8a070aba 0x1dcc191418394e6 0x1b1c107838d1cc6 0x21ac0ae8365111e)) (q (w 0x27bc2ae8a691446 0x28ec12d89210662 0x18f430582130006 0x150c37d86770ca2) (w 0x29ec0018a3b1242 0x233c177884483d7 0x16ac2a58fd91f8e 0x7bc52b860b03d6))))) (q (q (q (q (w 0x1bec0018a3b1686 0x2f9a0f5ca7b0e5a 0xedc0b88c5905d6 0x87c3068571052a) (w 0x7ac530806f0e3a 0x24840c1833113de 0x60e539811d140e 0x84a0f5c7f70ad9)) (q (w 0x16840f541ef891e 0xd5c7db42138a92 0x45c3fd81eb0356 0x45e37e81ef066a) (w 0x138c232883d10a9 0xa2423c83e9035a 0x1f1c1ce82a9050a 0x224c45182d91902))) (q (q (w 0x234c21c8833108a 0x8c446b88cf11a2 0x45c399854b1fb2 0x95419a82130622) (w 0x19dc37e860b03de 0x150c428856c822f 0x225439a88d31892 0x10d418185af0462)) (q (w 0x9540f7811708ce 0x22c52b86fd0c16 0x25c530853d0cee 0x2d0c5348a2314f2) (w 0x29ec49080031476 0x150c25c8a4a822f 0x2324419825311f2 0x157405e8a5719b6)))) (q (q (q (w 0xd6477e895f0e86 0xc51d833514f6 0x24841ec87430f46 0x45e5398183022e) (w 0x257c2c285010219 0x16642d085b31496 0x2ebc25d83c68307 0x16cc525895f0376)) (q (w 0x1aaa0f5c5990b42 0x7be0d682b109be 0x345a086cf170219 0x6b415888a11e8e) (w 0x19dc12a860b066a 0x21a436d89848427 0x4344af8197073e 0x98e10988f90a02))) (q (q (w 0xc643f782b107dd 0x60c0f587fb11f2 0x295c5348a230b5e 0xc0c59541838116) (w 0x20a41ce839316be 0x9fe0d6825318fa 0x224c10a84390c69 0x261460788d10552)) (q (w 0x21543f784e31b6a 0x21243fa87fb0fe2 0x1b6478142158cee 0x10d418182311132) (w 0x288c0c1827f042a 0x1bf419a853d14d2 0x24842a1867704aa 0x22c52b8a7b0a56)))))))) (q (q (q (q (q (w 0xc51d809714c2 0x257c6458f988307 0x7bc47c8501021a 0x19dc0c184810ca6) (w 0xcd453d809714c2 0x1242c2808b14ae 0xc51d89210a86 0x2a0c2558fd68307)) (q (w 0x84c7b0864f0ff6 0x2d0c5348a23035a 0xd240458a57066a 0x29ec1ab894103d6) (w 0x4320f7c0031476 0x10d4610895f010e 0x7bc47c82150a02 0x295c12a8a691446))) (q (q (w 0x7ac2c286770116 0x28ec53d83571282 0x98a0f7c0310006 0xc40f784810ca6) (w 0xd5c4a081eb1ada 0x1242c281830692 0x295c12a85430a56 0x14f45a18a690116)) (q (w 0x29e404b8a610cee 0x29ec53980031476 0x60e490811d066a 0x7ae3e3839d1df1) (w 0x10743af8fab1505 0x2f2c30b85930c9e 0xd1c1ab82f31282 0x211421c82d903d6)))) (q (q (q (w 0x182c12a82311902 0x224c0458a570dfa 0x233c4688833110e 0x142c7ec831111ae) (w 0xcd40c187330b56 0x14f433b811d07b2 0x29a453c809714c2 0x2d0c53d8a731242)) (q (w 0x98208ec0031476 0x16bc73f8de90cfe 0x27ba0c1c36306a2 0x248401581eb80de) (w 0xae53d8743017a 0x388c0c18d7b0759 0x2abc01581eb06c6 0x300446488bd103e))) (q (q (w 0x29a451180bd14ae 0xc51d8b431242 0x45c53d872d0e86 0x60e530811d14e6) (w 0x292c2c3825d02a5 0x250403789ef0a86 0x24840018a3b0226 0x1d0c05e8a7314f6)) (q (w 0xcc40f5406f823a 0x2f4240892100de 0x60c530811d0e86 0xac503406f940e) (w 0x3f407b81488057 0x31ec018843d0a5e 0xcc3fe88410fb6 0x2a445578801051a))))) (q (q (q (q (w 0x2f452b8c01117a 0x119c396874314d2 0xc51d850b0b56 0xd944a0836306a2) (w 0x2484530806f0056 0x45c0018a3b1686 0xae5398a7b023a 0x120c019c01d0819)) (q (w 0x182c5ab86df1796 0x2f429e8a570ca2 0x188c396874314d2 0x2abc44487630b5e) (w 0xc51d88bd1186 0x2f452b406f8df6 0x1d0c03780f795e6 0x29ec08b811d0056))) (q (q (w 0x2a5c07b406f94e6 0xac0378fd9119e 0x1d0c08b80031476 0xae5398a7b023a) (w 0x70c6258f170849 0xc51d85431496 0x257c419825311f2 0x2e643d18ab31192)) (q (w 0xac1ec833506b2 0x45c08e87430df6 0x24840018a3b14f6 0xd946b0402b94e6) (w 0xa3c74e89410832 0x25c53c86fb1242 0xac3c680031476 0x1f9c00d406f940e)))) (q (q (q (w 0x108c0c581cd1282 0xc51d81030946 0x16ec79e83c70f1a 0x27bc0f38a4b00de) (w 0x29e4503802b1242 0xc51d8a61012e 0xba40c2828280df 0xac05e876109a2)) (q (w 0x1bc5308097140e 0x30a037c0031476 0x46c50340c38006 0x7ca07bc0031476) (w 0xe84549888b0182 0x15c404880f1022 0xd9400d8e3315d2 0x754340894111f2))) (q (w 0x128c0c58ac9039a 0x182c2a18a4b0f1a 0x288c05e853d14ae 0x188c5038a7314d2) (w 0x1d0c081833105ae 0x28ec03780f70df6 0x2f6490802b0006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,1761333),(2,1769950938648330244),(3,9150553421900795674756),(4,7896026206651404198021),(5,9335169526509598154925),(6,14631420108),(8,1139547061341692097),(9,9445881516150925041857),(10,10268852358),(11,9445746398264686805151),(12,21104030014092485154350856367713730626),(13,309501634506863772821818097672),(15,15975186632399147565061),(17,140200686117036),(18,12483674284),(19,614056042955797040141665804313),(21,1144050660901322805),(23,9408924951216752140441),(25,3911115110478942609445),(26,1324087980348203017),(28,7261870192367526728186649626689543),(29,139104932773974),(30,9408979014206778736845),(32,16711688345),(33,1085476924556763271),(36,1835104),(45,140204578291884),(46,38388006873149807222235161),(47,113812608000135),(48,10268778549),(49,1876121),(50,1122439),(51,9731907717),(52,11812520072),(53,15906218120),(54,123709890969806),(55,9150666008040235860021),(56,10268844169),(57,9445881507352281227316),(58,1187977),(59,1253513),(60,1974501),(65,1035927980860309638),(66,17047003262),(67,923325345322639495),(68,15101100177),(69,2031845),(70,515044717463179285298995593348),(72,14161658060),(73,8855450585157201887367),(74,389300641935232441916208542080267184160785),(75,1139537709519003701),(78,139104865755329),(79,62569216823395208158838919),(80,140200551833772),(81,8818259823696691724431),(83,139101174472878),(84,68009751991578509574258824),(85,507587455961990950708201242668),(87,139100905914420),(88,132505782485127),(89,11074052148),(90,11812503688),(94,9150666008037685649461),(97,136349643186229),(98,11611185204),(99,3991987216445864941503620972782266136431878188),(100,108505778278839387553194006),(101,68915265746658213221138485),(102,15503515783),(103,14362550358),(104,1085491218207727668),(106,77380587633869427754893522),(108,1204276),(109,123707340333209),(110,631425591254550762235765325996),(112,10268745780),(114,2576168112700127735912759235444767),(115,136902083084342),(117,74355690193844127252234376),(118,1089588),(119,314466089897892894655165759517),(121,9445872497403912134830),(122,93696104730989123407650835),(124,140752589136017),(127,9408979020801700782132),(130,125351036682264),(131,14647106643980540108804),(133,127007485730952),(134,74961702841846459052318865),(135,9408924972107942797365),(136,15385147540416294740021),(140,100615582834820),(143,15369281588),(144,9445872513898734149806),(146,40878446666613352337753491002952319111),(147,1117010915759415428),(148,9335183005420361007156),(149,105015642783903),(150,1843415),(151,1148550411634532505),(152,963870386419859607),(153,9150301213174770294916),(156,140200014872726),(160,792320012116377257676275900445),(166,2256099837578174990334812608969062135072627134058098802734),(167,103366039478324),(168,67102393593621030745907342),(170,1148557009375518913),(173,8301967165713808564359),(175,1148557008704118973),(178,9445872497402972569652),(181,420610109544294033325885302574594197520437),(182,1144036915261579422),(184,12953460911),(188,62870636590030026458628232),(189,136354474942489),(191,9445872513900076564690),(192,136353402167453),(196,3210026233041367851037),(199,47189744013587044282383003897085272081),(202,864777999537676313),(203,1116979579207557153),(204,9408979012007419863199),(205,8781519478279179124878),(207,9445872508950931685428),(215,633902074024950218950148726942),(217,132502762094644),(218,5866771764702901993526),(219,123709957578897),(220,9408979023553701331164),(228,1148557008301170740),(229,77380661375801479444799633),(237,96768164659336),(239,419247152002633912475250924964772883513348),(240,1148518520964956292),(241,9445881522749001416924),(242,1139543211976679577),(244,752191857279156356),(246,13892788358),(252,1315079681447600132),(253,20771581025887237229109400102475399190),(254,824257148368265269),(255,9408924951217624711220),(256,122408351476000664844861506),(257,2031716),(258,1148550411634614465),(259,344406965955945965054546257237442011660420),(260,8449622216631882285109),(261,138003139313814),(262,1026915284114505781),(267,255035295351214090317166010393),(268,12282355879),(269,11745419399),(270,12282290311),(271,15503646887),(272,1107991623890296884),(273,348491518001465399547181101263222794846261),(274,628949711433905614157016211509),(276,567611759503734256304188192348828246310941),(277,1035927981531652230),(278,100065826603062),(279,9798992004),(280,38387896287281850947977286),(281,77380587633869427754631340),(282,16711950360),(283,11812520100),(284,9445872513900076605650),(285,11141415048),(286,118210855846020),(287,14020088505352818434077),(288,38388006895676051561898013),(289,1806001728584532012),(291,1153045214363123871),(293,1148550411634614431),(294,38388006967746293205008432),(295,314474553079768619039928582175),(296,108505778346419773397311553),(297,96718234826097957221376017),(298,34156213151735781605679149),(299,77078356138423477672861853),(300,9445881516149313994911),(301,38388006967746293205229647),(303,61146779990770191806619569453269368848),(306,130870204740245898366582796),(309,1148549861878718617),(312,11141185573),(314,32702415033071574984971967466806802440969645334572),(315,1135037413527748797),(316,1148524020133732499),(317,314473646385435442613838282814),(318,9335178530961013350561),(320,7047507517102942773384),(321,8523422688884007436341),(322,59489443474633438990124932787111059488),(325,70622499146272974635121726990330511407),(328,11363757363134139400245),(329,309501634506863773921598185480),(331,1107986125392363572),(333,1107986124788383880),(334,139103053660295),(335,1085491217066770566),(339,2576138394884560044429112944885777),(345,309520979644560113945488588829),(347,1153060609472446652),(348,11879702673),(349,16174686383),(351,77078319244919384315232309),(352,12953460909),(353,11879686289),(354,16174686381),(355,1148554259388358860),(357,12953460881),(358,16174817457),(359,16174686353),(361,594279228240111296478551834760),(366,136903559790678),(367,14362271799),(368,12282388532),(369,9408947487359112798260),(370,135252212367495),(374,85772108619829),(376,337590517646015383422741185222678373900339),(379,864778000343506977),(383,136905774579798),(384,96768164429861),(385,13208377720165559361615),(386,12684927028),(387,103366039732276),(390,2089209),(393,11437260579666835849238),(394,4362502177),(395,93696436785893249061896214),(396,1116978479695929377),(397,1107986125593690247),(401,104465886920854),(405,104465886863495),(406,126458199605381),(411,93696104726487173115076630),(412,1148554809277931677),(414,38388006895662857422520349),(421,139100503253044),(436,139103053660364),(437,9298271534214339461316),(442,106115557072948),(443,125351036878872),(444,139101174472756),(446,633902076238582025793431773337),(448,111225344864159682557124625),(449,633902378433359637726061052057),(450,5152281742740121736583994464714894),(451,84628312646242003098738696),(453,9298010295745312423989),(456,96718677547955176494858271),(478,869282149525799048),(481,860288146021327007),(482,1148541614937530420),(483,15101280465),(484,11141415065),(487,13960249479),(488,136354408931537),(489,1842008532686258180),(490,1144019871287582878),(491,1144019320927789214),(494,279807395833728110513388732462),(497,132504104657031),(510,127005405511704),(516,9445746381770938777753),(518,3911115110478942609412),(519,16980304077),(520,16980582641),(521,1153061708514320560),(522,38387896246749454301323311),(530,140752589668512),(534,15385147566805177794613),(536,16174915737),(543,7748672788608087735567183300198447),(544,309511306356250648310832168991),(550,292173496603562474858977927190),(551,5192928282312656551866946456838294),(552,1035945575865442438),(554,689119468974743604),(555,314471832295536066892524675097),(565,15053020595190753755202),(567,309520072839564478126647091217),(569,38388006967746290789048373),(570,67128407373934418065678654287443755030),(573,105563384741952),(575,13289160857),(577,37783433336941040001228877),(584,864776898751209525),(585,126941195970631135958433804),(587,824255499839086727),(588,131956765106329),(589,136896043286552),(591,1711436585126035507),(592,1139540462862303411),(593,140754602959008),(594,106389641527147772424486943),(595,138554371768461),(596,127005875372168),(599,42540448221151261450401673677150625952),(600,108203214755541699263078479),(602,13577312604388730724423),(606,1035937327917334664),(607,67128366826458762986474140025649250336),(609,1148557009844699232),(610,13960265881),(615,131402243891334),(626,277330608654923736974124138512),(630,1004420928229703839),(631,123708011634841),(633,16107044928),(636,1148557006153900205),(642,72846082459332233862955144),(646,14020088513050138124341),(661,314470925933374893678213390389),(662,108202919607636519708975187),(664,126454374121496),(668,122060220711062),(670,136354877808745),(671,140202162249863),(678,126450682527768),(680,129661795582611912733114394),(681,1196169),(682,38388006895667805359087641),(683,15973802119),(684,1108007568553951367),(688,2150175606465101724096830399414301),(691,5645379300722706219038),(695,100617126215815),(704,139646432673816),(708,2576153250165031468994611361783840),(709,1013431975707672733),(714,314470925933374897526504087590),(715,2576168112700127735913859015704608),(722,100616052613256),(730,21104030009141631691574044039229947933),(737,2576175538829649066693219569819701),(748,1008928926440464542),(763,136903559659574),(770,633900261816956547207403921565),(775,15436906723),(779,107598678058758090038738980),(786,15385147558008749228085),(794,13208440776058035019846),(796,14093884498193632993367),(799,1022576860013929463193937829926),(806,314474552489432272435614572573),(810,7464808182514804135206361469042733),(818,139104395993293),(823,1080994217999302828),(825,1135037413527748780),(829,108203030288100962167349295),(835,1153054011261837488),(846,1153054010859167904),(847,1144045712428351662),(850,314474553079777631738687561757),(853,2292184664665230442980263334379552),(864,2576175532481275687022846613389334),(867,38388006967746293205024828),(869,11363568183911840456729),(879,13134644792563942072388),(890,122060220711091),(903,38388006967746293205090369),(927,125732897218704626883469329),(928,1144052860663316666),(945,14093884498193834369118),(947,968374536339898420),(948,1720444884026638398),(949,1445725306757038142),(954,1153061706366836926),(955,2040023),(983,1751958533056086060),(984,1787965337157812228),(986,1823994134176776196),(988,3514711),(991,3514653),(993,11843318661460032880688),(994,124826092412252981700476978),(995,32038674285319895036256262),(996,3252489),(1002,3514649),(1003,3547417),(1006,1253428),(1009,138555177050236),(1010,3547421),(1012,3547423),(1015,14905541226988472623148),(1016,3252519),(1020,1783483730447679532),(1021,14942340130748496445506),(1023,1842030525603495980),(1024,124826092304153396034289690),(1025,126035128804232467466305562),(1027,1720444884026351671),(1033,3547445),(1036,3137847),(1039,3547447),(1040,11363649248705334648877),(1049,3547457),(1059,127243944051482240049889330),(1060,14610298737421724516418),(1065,15503966423),(1067,2810177),(1069,1286196),(1079,136899667083292),(1087,3514721),(1091,3416421),(1092,3449189),(1093,3481957),(1095,38388006967746293205008422),(1097,3449191),(1105,3481969),(1106,1013431975908991133),(1110,6490965339398829265720892677603353),(1111,8265145769249180598430),(1114,136354073264332),(1115,1085498366040055973),(1116,1116993323170717828),(1120,37782510824075525760655389),(1126,1148541615004549255),(1133,14020088508101261893661),(1134,711647910324084761),(1135,1153061709319733421),(1140,3995921928164706455996816526426192),(1141,77380587633869427754893516),(1146,1032478869355459468289835966483),(1159,7748766888976957276835357435682910),(1160,2576175538829464527169595507990557),(1172,5192923331761425220952177470046368),(1182,262460819450183652363227676676),(1187,314474553264218049226603929629),(1188,15369773275),(1204,9445877012551230136485),(1212,17114800353),(1218,38387564200851427920691238),(1224,9298240002969432629444),(1225,1040432131183157383),(1228,16644120592),(1230,86441664383096057816621070),(1231,123709152592029),(1232,111228481112410981474877544),(1247,107763347816583),(1250,132506252222617),(1251,136905304703062),(1252,1080987070233444377),(1253,16107413638),(1255,16711688304),(1259,2576168110282645202702860428959782),(1260,314471832037259129113675030553),(1262,1004416529646256264),(1263,111225344864159682825822285),(1269,13208422760010325221414),(1275,9408979020254294057170),(1294,16577765540),(1298,136349240836228),(1299,96718751551107551914565649),(1315,14020088509751603200059),(1321,6752310062980900307046),(1331,792374714829082662683344609305),(1343,114360417583239),(1346,9408979012007419551796),(1349,1720444882952806462),(1350,2353039321721917269672125079879748),(1352,3383639),(1353,3383607),(1354,14093884498192760234015),(1355,3416445),(1356,14056855885013754445856),(1358,14093884498193834369086),(1359,1153061708313116883),(1361,103366375276596),(1367,3383679),(1370,85838345315539250143535116),(1372,864791187838902297),(1375,1157562001754161216),(1376,1148557009845149748),(1378,1148557007965921468),(1379,16980582625),(1380,1116981224716894238),(1383,141295700901952),(1387,1153054010859307228),(1388,1148557009375428796),(1390,314474552489432272435614580767),(1396,35062058781549237465686041),(1400,136899398647832),(1402,139654150996065),(1403,127008023134358),(1404,14093884498194169970782),(1405,15101214925),(1409,122060220391559),(1410,136904298168416),(1411,172882219891467661308025227170367893020711),(1422,100065826226228),(1423,2039991),(1427,314474553079777608646191734809),(1428,131951663906868),(1429,262470492037476332793191841836),(1432,4685909879623765975069),(1434,9445872513898734166068),(1435,9445881489758954447001),(1436,1148522370866495638),(1438,309517654212968338040381743121),(1441,139654620700759),(1443,13758939272),(1445,3416373),(1448,1135012671898640540),(1453,9445872508950931677236),(1455,3383655),(1457,116010759012502),(1458,9335052421375286984858),(1460,140204712927420),(1461,9408924968811085684889),(1462,38388006967746293205024816),(1464,77380550699847784177729733),(1466,138546787024920),(1468,4686035998006323879967),(1470,14056941434712560672818),(1474,14020097521897922011165),(1475,2040039),(1476,11843332145867414478898),(1477,106389641527148872808505361),(1478,106113140965521),(1479,3121463),(1480,93696436785893249061896230),(1484,14020097521899197399100),(1485,132506252247176),(1488,309521885637763895933809229853),(1491,11806208974138932191257),(1494,136349240860804),(1495,1013431975908999325),(1497,126035128889807458127020068),(1500,38387896242220013063675951),(1502,135802303840308),(1503,309521886338924824917369618461),(1505,287221736446443473408195182624),(1506,26296534923593984560586777),(1507,1153054011731607725),(1509,107598678099293235598630948),(1510,2535603292888877994092713793224736),(1511,309521886043632799601534566432),(1514,109413420802182),(1516,77077212197062438848536726),(1517,1085498366040080493),(1521,14093884496544365289527),(1522,126035128889807458127282244),(1524,309520072839492420532810653728),(1525,2292179711696774801765023678332960),(1527,1040451373978804359),(1528,1080982120351064196),(1530,963857191877664902),(1532,15790975927630359363637),(1533,1126035161940942995),(1534,96718234826099057001496593),(1536,14020088513050473963612),(1542,96718677547953526690521113),(1549,14093884496544566927454),(1550,2150128559605231334346751075393563),(1552,314470925933374897526839713823),(1556,963857191877664901),(1562,1117010917370028164),(1567,2576145825245690521095919175467039),(1568,14093884498192089145375),(1569,287236245327382478658266857508),(1573,140752589529248),(1576,1135037413527888044),(1583,9113547359708362563741),(1586,633901773896658352168423358624),(1589,1148550411634614448),(1590,1148557007093506231),(1592,77682819088773634267422908),(1596,14093884496542821785631),(1598,2576145825245948775514051426123793),(1599,59847953106111429574983815),(1600,108203214782563847118823462),(1602,67),(1604,140204713058509),(1608,1153045214429700129),(1610,131956228079773),(1611,314474552120375782775898505247),(1612,1085494518889906311),(1613,9297978754048064987190),(1615,9298194926832661831741),(1617,1153045213557809305),(1618,16712081633),(1623,123314603042287727034376258),(1626,14020088505353087230043),(1627,11437373172956122243091),(1631,37783101291044110783127597),(1633,9408974517204422500559),(1635,936862535100989575),(1637,16980263117),(1638,136353803935769),(1643,9408979023552426025150),(1645,14020097521898996146236),(1647,14020088509750529450013),(1650,1148557009039663292),(1653,11437233557518913232918),(1654,314473646274561299195126587417),(1661,126035128867289459990233148),(1663,15503909014),(1669,314474552489441279634735104029),(1673,1148554260596318343),(1675,314470018906806646048475709472),(1677,1117010917370028062),(1678,9445746381771072995481),(1680,124826276771579287373799446),(1683,136355616866513),(1684,138555176222816),(1685,2576175539735826751410799204818976),(1687,17114800369),(1690,108505446021268330798006310),(1692,32039153918684608174850087),(1696,132506252394582),(1699,1393957207461124122863912534668262649907879961),(1706,127007552839815),(1708,8855446074960102162568),(1709,122609439654024),(1718,10537189489),(1722,314474553079768621790184005663),(1724,309519165776233357734605922340),(1726,140202431144134),(1728,9224480048822248685746),(1730,16712081601),(1731,121509995135112),(1735,38387674912839417496821815),(1736,16711950529),(1738,38388006967725399464140853),(1739,96718751334929271772938265),(1744,118209782268051),(1745,1040435979809603750),(1746,87971601784967),(1747,14429905031),(1748,17114800321),(1749,16980582593),(1752,139654151798910),(1753,87421443252359),(1754,14093884491596093440062),(1758,16980336836),(1762,135254360244374),(1764,140204712665245),(1765,1076486769141743812),(1769,314473646385435442613838397520),(1774,1153054011597529264),(1779,314471832996706020120186093616),(1781,314474552489265612859512143894),(1785,1139543211977195740),(1791,16644251676),(1792,114852638899398225093468189),(1796,9445881516149314142367),(1797,1013410532143865992),(1801,38388006751547119590703133),(1804,2474746160557239841457292540551218),(1805,20771337599841348607198328976205774877),(1808,14093884498192558989367),(1810,408555275982403930960687833136),(1812,126035128795205474451865645),(1813,1108003719927357575),(1817,11363757330148387864605),(1818,138003609215111),(1822,9372081033455855206592),(1827,9372067517708096217153),(1828,1013430876330262687),(1829,139654688333950),(1830,309520675531366173035708284950),(1833,126036604642849102045700197),(1834,136354877857879),(1838,1144046262788169905),(1842,132506252222621),(1846,96716463925153882997776413),(1848,1148544911861473446),(1850,136353804632183),(1861,14093884489946423287870),(1866,136349979189382),(1871,7084369465202650300469),(1875,87971199082632),(1876,38387674710156541732233264),(1878,309519165997544756919495245870),(1879,5152356030023180206816579912515638),(1884,9408695262138332397718),(1887,1148557008100139191),(1889,9445881521098123124919),(1891,14905446628856175190060),(1892,1135044011402985664),(1894,136354543149262),(1895,1157565304919687264),(1897,9150670551779823460556),(1900,1116993323573371012),(1901,9445881516150320652447),(1907,2576175539736011340463570250334263),(1911,1013398437381013534),(1918,314474552120375782776435367961),(1924,711652309847171095),(1926,1116979575516307485),(1927,114363101937799),(1929,1116980129031184516),(1931,1117016417612955807),(1932,1148554259388268703),(1934,124825944730198056974729238),(1936,716156463525953590),(1937,1148550411231936732),(1938,96718677764131257143500817),(1939,1035937327917416615),(1942,2393539754444991196451996392751135),(1946,172884213794315999365151217887529065201710),(1947,517497323985521333182413652016),(1950,1148554259522642124),(1951,1035945575193837702),(1952,127004733988935),(1960,2576153251072795758373756790546461),(1961,633902378027481722461638492294),(1964,126456051982423),(1965,17614319690372888063741565640496234533),(1967,96718234970215894479208465),(1969,132505044304008),(1972,7896071240446439505981),(1973,20771337599837721755952508793843449885),(1974,7084265880767993774144),(1981,130857387548838),(1982,136354877710435),(1984,66800826311576019543400584),(1991,77380587633869427754893521),(1994,139104932864215),(1995,1013431976714248337),(1996,115457101755155196991250463),(1997,314470925933311831188131192863),(1998,37783433354932895636430873),(2003,136905304703030),(2006,1153045214564942031),(2010,51177428023221085793878943490201993222),(2013,14130777986341253455932),(2015,114362363879569),(2019,38388006967746293205286972),(2024,139104865722574),(2027,139105067270350),(2028,14093884491596093415511),(2035,111225344864161882050240529),(2038,124826276857168574034927678),(2040,111225344864161882050142253),(2042,141304224686144),(2050,1013430326641557663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce2060c5c5089d 0x1e341dd8ec30dde 0x7341768bf50182 0x292c3c684a3038a) (w 0x1bc31180030186 0x27bc38c8a070776 0x2502037c02b017a 0x11bc01388f9036e)) (q (w 0x22c52b86511f3a 0xd645e2895f0b92 0x8e2013ca790df6 0xd1c5e2895f0332) (w 0x1cdc3bf8b690b0a 0x27bc01380031476 0xac53989211476 0x30c525800300de))) (q (q (w 0xf40b48c64804f 0x78c0508f3d0446 0x1dfc5b4858511be 0xc51d80970e6e) (w 0x30c525806f07b2 0xf601580270e32 0x70c3008f811d99 0x3063e183f0817b)) (q (w 0x3ae205ec5c90179 0x117c0ed8bf517aa 0x16207bc21f1aaa 0x35e431681f70872) (w 0x298472a853d0c16 0x1f243f8803501ee 0xe6c15282ad0ff2 0xfac1f8813b071a)))) (q (q (q (w 0x257c0cb80fd0722 0x1f444488501017a 0x10b447c89991056 0x22c52b865108de) (w 0xf453c86fb06b2 0x28ec53480270612 0x248419a802b14e6 0x30c525800300de)) (q (w 0x1e425184ae804f 0xc01387a109fe 0x30c5258ac9013a 0x117a015c16f140e) (w 0xa4c02981db1e4e 0x2fea01ac18d13de 0xc8434f84770e82 0x100c11b829f0776))) (q (q (w 0x924139803507c6 0x108c3398277048a 0xac4af8dcb0c1e 0x250403c809d14f2) (w 0xb343618ddd1cca 0x30c52587a109fe 0x24840018027140e 0x27bc10f8236806b)) (q (w 0x11c4339827313b2 0x29ec7668ad70bc2 0x377401a82050d0e 0x1e84015895f059a) (w 0x25041b280790df6 0xc51d80271cca 0x292c04e8a791242 0x95a015ca070186))))) (q (q (q (q (w 0x299c70d40359e32 0x16ac2d78b99087e 0x1f3c5578a9706b2 0x1bec14887d51062) (w 0x1f445a58e330da6 0x1efc0b3403d866a 0x16bc424856b17f2 0x37ca02cc3590b56)) (q (w 0x20402c406f8b0a 0x3b3202cc7b108d6 0x70c086808d0136 0xf4c02c408d91f2) (w 0x3df202cc5af0b56 0xb6c5128e191932 0xd5c19a8027017e 0x16204dc9210056))) (q (q (w 0xf41c3805500ae 0x295c04d808d066a 0x2e6c21484230856 0x16cc4af87030a46) (w 0x14c39686fb09fe 0x1bc53c803d070e 0x9c2cc85a11496 0xc644a08a2314d2)) (q (w 0x28ec490802b066a 0x1bc0bd403d8006 0x9c49080031476 0x1e466140598b32) (w 0x13fc3c485ff1d9a 0x29ec02c85431496 0x9c0018a3b007a 0x257a01ec5991242)))) (q (q (q (w 0x13fc2cc85b3114a 0xf451d85a11496 0x3c8a02cc003004e 0x30c525808d8b0e) (w 0x166401e805914f6 0x1bf422b403d804e 0x3c5c52b8a7b12be 0x1bc33280791e7a)) (q (w 0xac1ab803d004e 0x30c52589211282 0x2cac21b852e80b3 0x3ed432d85630202) (w 0x2a4441886cb14ce 0x1f545a5842d0c4a 0xd5c19a87d10f9e 0x19d41528bda8137))) (q (q (w 0x232457c8c0d0a1a 0x2d2c4098aaf1056 0x30c52584ff1012 0xc51d8b43004e) (w 0x29e419a8a7b0e5a 0x24844a0802b00b2 0x215c60640bf807a 0x15401b82b50a5e)) (q (w 0x1ebc08088050276 0x2fc36588211f6a 0x16241ce83930136 0x29a45118a7b1686) (w 0xc6401e83350d42 0x1bec4a0802b06ae 0x1e452b805914f2 0x9c49080031476)))))) (q (q (q (q (q (w 0x1e402c8cc2806f 0x30c5258027006e 0x75c211808880ab 0x3b3456b85c91e7a) (w 0xdc3c484a300aa 0xf6401380c31496 0x1a0c15340378056 0x1ec43da87f90fde)) (q (w 0x1f5c47a813b00ae 0x1cac63c88d7119e 0xd1c1aa83490eb6 0x257c01880fd08ae) (w 0x8bc47c88dd14f6 0x35c07c8f3d0c0a 0x1bc3ca866501d2 0x182c0618a4b09fe))) (q (q (w 0x395403c8a570dfa 0x29e404b859314c2 0xc51d8a691446 0x24840158335004e) (w 0x2c202ac037007a 0x40145128f170846 0x13fc07480d7175e 0xf411281bb004e)) (q (w 0xdc02a87430056 0x3cf2015c0c31496 0x13fc015808d0302 0xdc01380c31496) (w 0xae221809e804f 0xf040b880a70809 0xde3c08b37037e 0x16842d18a7b12be)))) (q (q (q (w 0xdc7868940807b 0x38c78940559b92 0x30746ff4059877a 0x277c32a81730606) (w 0x221444e87e91126 0x3fb446b88d10422 0x182c6da8677130a 0x29a45118a610a7a)) (q (w 0x3d04297406f8752 0xc745458769041e 0x2365498a91155e 0xffc0b883f901e5) (w 0x33406981e8812f 0x38c04b83fd00d2 0x250447c8b8b0aba 0x1dc09b81c7039e))) (q (q (w 0x9c5038a79007a 0xbf204bc0031476 0x2451280cd04e2 0x202443c80971d4e) (w 0x295c37e8a73011a 0xc2451d803d0116 0x257c1d482df05ae 0xc53c807700b2)) (q (w 0x97a04dc027140e 0x14942f6819d1b1e 0x224c451863500de 0x261446888d30422) (w 0x14f43058db50cee 0x29a41d4809b14c2 0x22c52b86fd14e6 0x1644af8a3b007a))))) (q (q (q (q (w 0x281c0018a7900ee 0x1ac119409b804e 0x27e39b815f19ca 0xfcc37385d919ad) (w 0x1cdc56280d511d6 0x220c3f2818e8163 0x1384058855d0bde 0x29a451181cf11f2)) (q (w 0x25044af85e3004e 0x28ec1818a791b92 0x182c5af867b0006 0x116a05fca7314ae) (w 0x30e06a8f8f0a36 0x24a43ba83bf014d 0x30c7e8858f1b0e 0x3a9c0048a25009a))) (q (q (w 0x1cdc02c808b027e 0x21e45c540a794f2 0x2c405f88f90aba 0x298429e80a7039e) (w 0x372402a8941013e 0xc2404d8a7b159e 0xf40458a730bc6 0x29e403b80591476)) (q (w 0x1560138a070006 0x2abc48780e31171 0xc6c0f6409b96be 0x22e437186ef1fae) (w 0x157432780e304fa 0x23e42708b8b0d4e 0x21e40e381cf1282 0x19dc04d809f913a)))) (q (q (q (w 0x1dc4f785a5007a 0x31b445780b08137 0x26c53d8acf1d7e 0xa0c530853d0b4a) (w 0x1dc02c805513de 0x29cc51d8a070bc6 0xc53c808b004e 0x89c379812480ab)) (q (w 0x34c51289930892 0x2c638e80e31172 0x2fe1be80e30419 0x12a419689690419) (w 0x1d8403b80b5017e 0x4401382cd1fea 0x83205fc003140e 0x104c05a832d0016))) (q (q (w 0x2fc53d815500ee 0x281c01382cd0022 0x154005cff50006 0xb04012401194f2) (w 0x8fc2708a9880ab 0x73c4a088f90ad2 0x2fe013818b038e 0x1ec26980b711f1)) (q (w 0x21fc55a85ef1716 0x8fc46488c70fca 0x250402285690326 0x4fc75380df026a) (w 0x19442d180bf0b4a 0x22c02c8a5712be 0x1dc0018a3b004e 0x29ca05bc02700f7))))))) (q (q (q (q (q (q (w 0x9c0088a0700f6 0xbe166802e80f7 0xa0c02181ed08a1 0xea404584c513de) (w 0x2504120894709a6 0x29ec2d1802700ee 0x10e0018a3b1686 0x1dc02c895f01be)) (q (w 0x1ac35e40bf804e 0x1e2c166868501ba 0x11fc28e855a8187 0x8ac007804f02ae) (w 0x1af420183bb0eda 0x834124806b04de 0x24439e80c3065a 0xc0458431116a))) (q (q (w 0x104c03b80b500d2 0xbc15f878b059a 0x1dc02c80bf004e 0x1d0c503802700f6) (w 0x13e409c400f8022 0xdc4af810913de 0x27a008ca7901e2 0xe3433b8db5155e)) (q (w 0xc8c5398a610a7a 0x27bc10e83e30506 0x257c0698109144a 0x29ec04580e3027e) (w 0x29e4008803d00b2 0x1dc07880031476 0xbe05b8011804e 0x3aa01ec059004d)))) (q (q (q (w 0x10c13c81390e32 0x4244f783e31d2a 0xb3405a803d12be 0x1dc008802f14e6) (w 0x281c01380031476 0x542007c00f01e2 0x317c5ec87790146 0xd9402d80251282)) (q (w 0x29e416581710582 0x6fc1a380370802 0x257c50383c1004e 0x16642d085a314f6) (w 0xbe00780031476 0x61c06980e30265 0x9c03b8058806f 0x23443c403d940e))) (q (q (w 0xb5c1d4806f012e 0xf44af802f14e6 0x29ec0458a570dfa 0x440018a3b1686) (w 0x26a021ca07004e 0x27bc1418a610a7a 0xc53c808b1476 0x13e503802700ee)) (q (w 0x155c6ac84c108bd 0x4fc7538135009a 0x23e40ce804300de 0xf44af802f0bc6) (w 0x22c52b86fd1476 0x9c00880770006 0x29ec0278309140e 0x12c065401194e6))))) (q (q (q (q (w 0x3a9c200813507ae 0x73c1658b8d0012 0x1dc02783090022 0x29cc0078347140e) (w 0xc0458027007a 0x21fc5c5400994f6 0xe3418e88f9103a 0x29c201820f039e)) (q (w 0x2504539807703b6 0x9cc562855d1b92 0x22c39b823304da 0x31b473a89ef19ca) (w 0x281c53c8781056e 0x31b44f782d70212 0x29e40048781056e 0x3c1a38a07004e))) (q (q (w 0x257c01780031476 0xd946ff4009807a 0x9c00780090023 0x3a004ca790016) (w 0x2600480270022 0x1bf41cc832f1ea1 0x9c0458a571bfe 0x28ec53d85a10012)) (q (w 0x6ac077400b8006 0x3b9c2f58596801f 0x1bec008c3590e5a 0xca40fe829a805f) (w 0x5201ec71d043e 0x10e04c801581a6 0xa746658b651169 0x5f40bb894714f2)))) (q (q (q (w 0xac1918b63071a 0x4fc0698a25043a 0x16845a1807701c6 0x257c08a80031476) (w 0x9c53d80091662 0x9c6ff800b13de 0x22d41a08b648017 0x237c3738e09004a)) (q (w 0x1cdc56c81b90242 0xae3be8edb1912 0xd1c01a8f2d12bd 0x28ec2c98c8915b2) (w 0xb5c3fd84be806b 0x167c2cd83570dfa 0x13e5c483f0809b 0x1bf419782d70562))) (q (q (w 0x13dc78c405986ae 0x2641c680bb030e 0x38c78980151786 0x2419782d70016) (w 0x6f40458a570dfa 0xa94027405b804e 0x2419782d700b6 0x1dc0458a570dfa)) (q (w 0xd5c02c802711f2 0x22c52b800913de 0x13e0138dff14e6 0x13c4af81891bfd) (w 0x27bc0018a3b004e 0x2f1c12c404f8012 0xac7e8868b09d2 0x1cc45df402b8efa)))))) (q (q (q (q (q (w 0x16e3fd8b2b1d8e 0x16c32d8b7d047d 0xd5c37e832f05ae 0xaac39f405b872a) (w 0xb5c02d806b9c52 0x3c4a02dc569065e 0xdc0bc8fbf0052 0x23e40de82cf0a06)) (q (w 0x11341c6805b0053 0x288c2cd859f0a52 0xc73a8a3b14d2 0x22c52b800913de) (w 0x3c640158a7900ee 0x2c02780270862 0x27bc19788c0806f 0xac53c80091282))) (q (q (w 0x13c01384311e32 0x41c78e406f8016 0x13140fb88bd0866 0x142c6938ba10e92) (w 0x28ec51185470e5e 0xcbc16b80031cea 0x295c37e802713de 0x15a400483570116)) (q (w 0x17bc312887a80f7 0x1fe403d805b09ae 0x295c1978a691446 0x15a402783570116) (w 0x27bc1c7839514f2 0xcbc16b806b0012 0x29e42b4800913de 0xdc037838d0052)))) (q (q (q (w 0x1dc2188f190056 0x250402780270016 0xae6d980148053 0xa601380df0051) (w 0x11044a0803514f1 0x13c014895f0312 0xc73a8a3b0016 0x244f7832f05ae)) (q (w 0xa40d58dfe8053 0x782014c009004e 0x9c01ac11501c6 0x168c4af80290016) (w 0x128201bc0031476 0x125c194827304de 0x4e400a82c3043a 0x13e38c80e31172))) (q (q (w 0x3f4400a851d00bd 0x37c0ee404f809e 0x1dc2d28035009e 0x1cbc2858800809f) (w 0x1ffc26d8caf183a 0xe4425285ef0736 0x231c419887f1cda 0x8fc5f488c9117a)) (q (w 0x29a45118dff0ad2 0x1bf401b80031476 0x16940c5803512be 0x13c53c865100ee) (w 0x241ec800b0052 0x295c53980270bc6 0x7c424b405b8116 0x5416182f105fa))))) (q (q (q (q (w 0x7741ac86fd0272 0x204c03b85a5006a 0x19444a0823f1192 0x2c014804f14f2) (w 0x9c2f1800907b2 0x3efa035c08b14ae 0x134c03588b90856 0x8fc463887f0bde)) (q (w 0xdc4a081dd0ad2 0x1dc2d2818b006a 0xa40278a790ca2 0x178c00483d90016) (w 0x22c52b8a73004e 0x2601380df00b6 0x22e401ac2e50029 0xc03b810f065a))) (q (q (w 0x2400580290e32 0x159c00a4009804e 0x2e071816f1e26 0x128a014cfbb1881) (w 0xa453d80378f1a 0x2c4af849914ae 0x74c4f780031476 0x29e41b28a73004e)) (q (w 0x245258a07013a 0x397403440299282 0x37c014404f88be 0x51c4014029804e) (w 0x2c1eb405b8b5a 0x27468e833f0716 0xa43d082cd0812 0x281c0048a4b004e)))) (q (q (q (w 0xa43d0809d0706 0x281c0048a4b004e 0x22d2005c02701be 0x7041238ca31896) (w 0x23e404c82068053 0x5475482a50562 0xa43d1858501c6 0x29cc24c8a570dfa)) (q (w 0x6244af81c106ae 0xc1ec8a3b1282 0x29ec0048a4b004e 0x27bc005802700ee) (w 0x3c94216882a8053 0x27bc1978f9711f2 0x292c24c8a570ca2 0x1ae53980270012))) (q (q (w 0x1ac766815b0029 0x7042618a790b92 0x27bc4a0818912be 0x292c001800b1476) (w 0xa601380090052 0x3652035c0df004d 0x2e3c18b406f865e 0x1a447bd407b99b6)) (q (w 0xa60358028811b 0xb3c03880430a09 0x1a741238ed28087 0x1ae0e0878916d6) (w 0x384c0d3804311f1 0x79453c806b14f6 0x292c014800b13de 0x257a014c0270012)))))))) (q (q (q (q (q (q (q (w 0xc51d80290312 0x9c6ff89ef0016 0x70403085a48017 0x30fc0588a608053) (w 0x23e4158818b12be 0xd2021c5a503a2 0x10c53d8719027a 0xa42d28a0706ae)) (q (w 0x29cc0018a3b09de 0x292c06d894100ee 0xa6013800b0012 0xf2419183d50419) (w 0x382c03c8015043a 0x2e6c005802d138a 0x24525802700ee 0xb147a9402d8052))) (q (q (w 0x1e2438c813905ca 0x2c001803d005a 0x9c01484ff098a 0x22e2016c0091496) (w 0x1dc5cd802d0856 0x292c013800b0052 0x27450340098012 0x69c709400b94f2)) (q (w 0xcf417f8726804f 0x244c4f082d70662 0xc01d8a3d019e 0x2c7c00440298012) (w 0x302014c029005b 0x136c32980b5054a 0xcbc31e804d00ee 0x18c5058a5b06ae)))) (q (q (q (w 0x2142a189250082 0x29945378a7713e6 0xd65c380010b42 0x1c8437186e702fd) (w 0x2994007849a807b 0x23f2021c009170e 0x13649289630056 0x18648d80411401)) (q (w 0x1ae50580411249 0xc0c7ec88070299 0x2abc44588a30516 0x20244078a9316be) (w 0x1bf433b82d705f2 0x3fb2038c60b0c7a 0x25e31e863f0616 0x26e25e89a10169))) (q (q (w 0x202444e82fd03e2 0xb5c0008071012e 0x1c631e86fd0cee 0x1a465782a517d5) (w 0x83c2b087ff07ba 0x18fc33d83031fb2 0x182c31e8b5f155e 0x10744df8068812f)) (q (w 0x7c4106861704ce 0x25c442889d0136 0x54038834f06c2 0x11ec07186fd0c7a) (w 0x1e4c486806300ee 0x18403587290cee 0x245c380290002 0xe643b5814080e3))))) (q (q (q (q (w 0x16452d40978cee 0x25c492804d00c6 0x1c41ab8189065e 0x10471e404d8052) (w 0x150c021804d1246 0x10e0148009006a 0xe7444e87c70c7d 0x239463e83810726)) (q (w 0x4fc00a81bd0062 0x253c03b832d1e42 0x3a7c31e82551662 0x19dc020822d13b6) (w 0x27a44f989e71216 0x2e1c00185430086 0x10e0048029006a 0x13cc53b80ef13d9))) (q (q (w 0x2401480350086 0xbdc01588e6806b 0x2822021c793121a 0x1ca2026c9230082) (w 0x6ac0d4804d0086 0xd60048035034a 0x10e48b804113f9 0x242a02cc30d0011)) (q (w 0x16401a40718082 0x16843524035805a 0xc342a1849b00d6 0x391a04bc00909e6) (w 0xa401a809700b2 0x14ac4a240298012 0x24e40208931061a 0x23fc001893500c6)))) (q (q (q (w 0x21bc0048b871276 0xc49a80090a86 0xa60248029127e 0x2401485e31609) (w 0x1660678912806b 0x201c3a385af1d59 0x2abc46487631fb2 0x2ee417c88091026)) (q (w 0x1cb433b82d70df6 0x2814020891e80c7 0xd9455c8062812f 0x25e450582350002) (w 0x27e44ed8b8713fe 0x13cc00480031b22 0xb601a8029005a 0xc4f0806f147d))) (q (q (w 0x279c7098a6480c7 0x4ec08188ac80df 0x189402987d51056 0x1574044846117f2) (w 0x25241048429078e 0x296a029c335026e 0x6a04dc9e508e6 0xe3c01c8a6f127a)) (q (w 0x68c16b84730206 0x10e40ef401b866a 0x27a44f98eaf02d6 0x22441f582850036) (w 0x10b40fb882b102e 0x19446bc8cbf08de 0x14c04d860b0c7a 0x1d0c0d1833500de)))))) (q (q (q (q (q (w 0x41ec83650df6 0x25e403182351eb2 0xd40048029170e 0xac48f401b805a) (w 0x384c4ae88f70346 0x25e453b8189004e 0xc00d8a3913da 0x2401680350052)) (q (w 0x2200dc009163e 0x11cc4a240279b22 0x24ec58f8979125e 0x9c4988009170e) (w 0x6c49f8029006a 0x9e01d8a3c8037 0x2afc3c985430099 0x17c00640298e52))) (q (q (w 0x37c486402b9b7a 0x6c01489fb0a86 0xa60018009004e 0x2e1c52185430a61) (w 0xd62a18048805b 0x240018543004d 0x1bc44c840398092 0xee21484610a3e)) (q (w 0xe6418b88191d15 0x242a026c2d7065e 0x19dc026405381be 0x10cc31a8916809b) (w 0x21c0158c7f0852 0x3d7c5c888d9041e 0x2344419881f1126 0x240474580f111ae)))) (q (q (q (w 0x19dc7cd8399009a 0xb5c19780df124a 0x2c7c6b6806500a6 0x6c013802d061a) (w 0xc01c80490012 0xf640048ec90052 0x150c52440298052 0x240148003004e)) (q (w 0xb406f891e805b 0xf2014c01b0052 0x1f8c00d87910b1a 0x2a32014c0290012) (w 0x6430586510bce 0x283420e84291462 0x28c2016c677146a 0x15742c8801906d6))) (q (q (w 0x28d450687430a3e 0xb42e140398dce 0xe42148a310c7a 0x2c7c39389e105fe) (w 0xc5178a351466 0xa437d801b170e 0x3252016c0350012 0xec22e8f3f0886)) (q (w 0x2e1c21480d70aa6 0x342758f0e8073 0xb44e4400d810e 0x2e1c2a6402d8006) (w 0x5742c0403b82ba 0x1360ae8104807b 0xf6393870d0079 0xb402c80490b42))))) (q (q (q (q (w 0x14e00480030036 0x1ac3d285c300e1 0x10c39387290e1a 0x2c7c01680610936) (w 0x6c01487430072 0x10e02980030012 0x6c03a800d1ad9 0x1347e3803c801b)) (q (w 0x14c1ac87430072 0xb400180430076 0xee01480090036 0x3b2201ec22d1215) (w 0xb401d809707b2 0xb601487430012 0x72c4ab8195042d 0x11cc51f87850672))) (q (q (w 0x245c380031466 0xd6400d802d0b0e 0xe4c69c403b8052 0x1044804043873a) (w 0x23a44cf404d92a2 0x2ebc724809109a6 0x166477789510b16 0x194433b85c3164e)) (q (w 0x2804505860b0c7a 0x2e1c4ed89fd13fe 0x2992029c5870df6 0x80202fca5100f6) (w 0x2f3c23a84df09b2 0xd640d682b10182 0x1404802800c80c7 0x32fc0dd806311fa)))) (q (q (q (w 0x29bc4b1863d0ca2 0x2f1402f84730136 0xb5c16f803b0206 0xd6455c8001170e) (w 0xe46c8897900a6 0xb458f80030e86 0x3601480090036 0x1b1c4478cbf0085)) (q (w 0x27a44f289f31d5e 0x14c1ac800d13ce 0xe46c889791572 0x6c5c38003163e) (w 0x2401680290e86 0x3411a802c801b 0xe64574400d8012 0x25e44f6891f14ee))) (q (q (w 0xd6437d8b1f01be 0xb40068a3909e6 0xa400d80090006 0xc6c289f8801b) (w 0x17da00dc009001a 0x6c00480270aaa 0x324471040298006 0x157441588cf07d6)) (q (w 0x27841cc805d0222 0x28bc3cd87210e26 0x9c1ac800d0052 0xc00d83350012) (w 0x6c6978a3e8037 0x6e0048003001a 0xd2014c7290011 0x3400480290f36))))))) (q (q (q (q (q (q (w 0x1e448b401b8036 0x24208800c8053 0x1a844e780e6805b 0xee58f803c8073) (w 0x240068d851219 0x142c7ad403d8036 0x1f1426e84d705fa 0xe9c68588e71026)) (q (w 0x6f446488bd0746 0x4fc5c289470316 0x37c7b689310922 0x16843838061190a) (w 0x1044504872d0df6 0x126c020847b0c16 0xb5c5c38077065a 0xf465280490072))) (q (q (w 0x3400d800300b2 0x37c49840438012 0x10c02683a9128e 0x10442d08a090072) (w 0x1c1c0068ca50092 0x10400180590936 0x2400d806b007a 0xe600680091a5e)) (q (w 0xcbc1cc80111245 0xa457886fd005a 0xe400680490b42 0x2e1c48c8707124a) (w 0xc00d80590012 0x46004800d194a 0x104400780df1285 0x2465280490b42)))) (q (q (q (w 0xc00d8059001a 0xcbc1cc802f0072 0x329402485a10072 0x164381800d0012) (w 0x832007c0030036 0x18e425e8675116e 0x22f42698aaf098a 0x24bc0d58b851a16)) (q (w 0x2de4071894f036a 0xec4f8861100ee 0x2bd42d0800f163e 0x4465280490822) (w 0x1640068009170e 0xe01c80030036 0x3e22c83cf08a1 0x240068d2f0005))) (q (q (w 0x260b880548007 0x3f9a006c58f06d1 0x5a008cb2b07ba 0x13b200bc4251896) (w 0x71400b401b8ba6 0xa60e68036802f 0x3c8c661857700d9 0x10ac117402d80f2)) (q (w 0xbe2a98b9b1932 0x128c16780d703ad 0x92c1028c6b005e 0xf0c03440398f12) (w 0x257a01dc3230476 0x2874393403d824e 0x27ba020c003023e 0x10404540438666))))) (q (q (q (q (w 0x142c2b1805a8083 0x14e00180d8809b 0x156001878d00e5 0x216a02dc5a901c9) (w 0x15a4326405d8006 0x186001830680bf 0x3b2031c00306e9 0xc0fc406d8006)) (q (w 0x1c600182e080df 0xde2039c0030609 0xc3ee40778006 0x1ee0018b1c80f3) (w 0x2ca2043c0031509 0xc551408b8006 0x26e00180ae812f 0x2b0204ec003052d))) (q (q (w 0xc0a7409f8006 0x29e00180fe8147 0x2d6a057c0031669 0xc5de40b18006) (w 0x2ee0018128816f 0x67a05fc00302c9 0xc22a40c38006 0x34e00187668197)) (q (w 0x34206ac00316e9 0xc11440d18006 0x36600182e281af 0xc52059c0030165) (w 0xc06240db8006 0x37600180e0818b 0xd2a070c00303fd 0xc0d940e38006)))) (q (q (q (w 0x39e001822081cb 0xf12074c00306ed 0xc0e440eb8006 0x3b6032845e8007) (w 0x29e200acda50029 0x34d44f540ef9a52 0x3ce38289d70db2 0x5207bc2dd1475)) (q (w 0x8414040158382 0xe7c68d83268043 0x845f840f9871a 0x1c410c809d064a) (w 0x1c144f740218e3e 0x40637c8e0081ff 0x2b72082c0791241 0xad40a580ad0abe))) (q (q (w 0x1ebc12188050fb2 0x365c07a8ceb02ea 0xd74414881f0fd2 0x37ac7268d2111ae) (w 0x16a454a805b177e 0x257c1cc80fb0df2 0x1cb44f78a6914ae 0x16e02081b101fe)) (q (w 0x13a439c8c71056d 0x8f45d6845f1a4e 0x3f42056c06d00a6 0x2b411e8bad1ec6) (w 0xd1c02980ad80da 0x348453c8829174e 0xccc07d85a900b6 0x28ec4f78a7312be)))))) (q (q (q (q (q (w 0x16e0248105140e 0x6c0368b03045d 0x2efa00dc40f00a6 0x250453c872d0df2) (w 0x10452b805d0036 0x27bc1cc833301eb 0x281c51d805b020a 0x28c117405b8092)) (q (w 0x1b4117410780a6 0x4366d3810980a6 0x26c083405b80b6 0x4ac1918219043a) (w 0x28ea087c07101c6 0x12dc063405b80b6 0x207c3f4833702ea 0x36d461080c911ae))) (q (q (w 0x298429e86770c16 0x1041cc8a5714d2 0x1be45df89408223 0xadc53c805d0e5a) (w 0x3fc4cc81110216 0x289c47c839914ae 0xd1c0d88d97055a 0x16a46908829174e)) (q (w 0x257c4f780fb0666 0x41419980f50082 0x1a843d389ef0732 0x12451d805b0ec2) (w 0x16e51d810d140e 0x3d638f807101f1 0x2bc3ae87970cdd 0x32057c04100ee)))) (q (q (q (w 0x314057851d13ba 0x371429c820b016e 0x1dc029823d0aa6 0x132c0cd40f980da) (w 0x1cec71a85dd004a 0x76a057c0af0e72 0x100207fc2c1018a 0x94015817103b2)) (q (w 0x1bd471a83450a3a 0x12c07f823d00f2 0x154c036822f01f2 0x1dc029857d02b2) (w 0x2bc0068d5b0036 0x3fc022823d0036 0x1b411780f90096 0x100a006c0530aa6))) (q (q (w 0xae03b82cd0f2e 0x1c7c6d380e7020d 0x254272404580e2 0x1d14259865d0cb6) (w 0x51c3f48a9702ea 0x17c6f588d7119e 0x16a407d83a9152a 0x15a40d286f90e5a)) (q (w 0x1b45d6800680bf 0x250402f895f00a6 0x295c5348a2300ba 0x248402289ef14f2) (w 0x1e0208a4b00f2 0x2abc67f8a950079 0x300400c88bd14c2 0x1c02e89410ad2))))) (q (q (q (q (w 0x29a4511804513de 0x1b453c872d14ae 0x10451d8a4b00b6 0x8cc1fb8068800f) (w 0x1a201ec04100ee 0x2b401e873b0012 0x14c032804b07ae 0x11408480f9001a)) (q (w 0x17420780770ec2 0x16c0038a3b0036 0x502006c777000f 0x232441985f70666) (w 0x3da437c85691732 0x33c5188913126a 0x17400689f9004e 0x273c0248041000e))) (q (q (w 0x17449a401b800e 0x283401380190ad2 0x10451a8a3101ee 0x1c0068a2f0036) (w 0x362a18104800f 0x1d7403286b500d1 0x1cec04d80c30212 0x14c2a94019804a)) (q (w 0x6600c82bb00d2 0x6e00380350209 0x354208808b123d 0x9600385430036) (w 0xf62b480cb11fd 0x10448b810111fd 0x38844678a9700f2 0x17401e80070b42)))) (q (q (q (w 0x11603c890c807b 0x1c01a8025007a 0xd403c8af0804b 0x9400d8007007b) (w 0x944e7801a804b 0x16e02080e8804b 0x1a422f82a51e6d 0x236431a80750866)) (q (w 0x227446883811126 0x16547f68db5041e 0x168403c89190cee 0x246202fc399170e) (w 0x11203bcb8700f2 0x16c03b863d00be 0x1c012801b006a 0xf6003801b007a))) (q (q (w 0x6c01a8dab01a9 0x422022c03d000e 0x374c21984d301da 0x126c328863d0462) (w 0x10439685a101d2 0x1c022801b006a 0x1e01e83d9004a 0x12200dc56b1e69)) (q (w 0x960968007800e 0x295452b8ca5000d 0x9402c403d8082 0x12603181ae808b) (w 0x368405d821f1b01 0x28c11785170246 0x1c438f8da701c6 0x946a040598082))))))))) (q (q (q (q (q (q (q (w 0x9451d405b800e 0x16c4e38a7280bf 0x18e02e894080b7 0x34ac5e6801b0b2d) (w 0x250418c835f1c9a 0x288c534805b0e06 0xf437c872d0732 0x1c029802e8037)) (q (w 0x1a0c676402f94c2 0x1744a0801b06be 0x1cb402d8103026e 0x42410d80188037) (w 0x663ca80b10186 0x6203bced9021d 0x178c07780198b0a 0x6c017408b800e))) (q (q (w 0x18a00dc1050116 0x19401d402f86be 0xee76c8109043a 0x1b40178efd12be) (w 0x414045801b13de 0x5b456b401b80b6 0x13fc3628c510ce6 0x12402080070ec2)) (q (w 0x14843b083090093 0xb343d0808b0e86 0x422031c00701a2 0x18c4f7808b87c6) (w 0x329402d801b140e 0x10c082401b800e 0x6e0038ca50036 0x15ba01dc06d0075)))) (q (q (q (w 0xa94029829f0aa6 0xbc01d895f192e 0x6c06d801914f2 0x1c652800700b6) (w 0x34416680488037 0x281c00387610f42 0x1c290800b0e86 0x281a024c05b0036)) (q (w 0x3294024801b0116 0x126539801b800e 0x24fa031c007158e 0x16d4676408b80ba) (w 0xd7c7268bcd0d82 0x297c50f87030346 0x1be43968049170e 0x40c199801b007a))) (q (q (w 0x247c045839900b6 0x1c03187e300f2 0x6c7d3801b0092 0x6e00d84f30092) (w 0x6c5b683e10d8d 0x9e0138a3a807b 0x12b40634049804a 0x1b1c13d82ad069a)) (q (w 0x182c387825116da 0x2e1c51986770c7a 0x124396865100be 0x9451a8a310036) (w 0x944f080410732 0xd341ae827480b7 0xc941c68bcd16da 0x182c1288c81041e))))) (q (q (q (q (w 0x1c4c38086770c7a 0x1be43288a3b01ee 0x28c400d80490e5a 0x1c41848025146a) (w 0x126020805b01b6 0x27461a80b30041 0x10c38f80590136 0x3bc00d86a11f2a)) (q (w 0x12401380070bc6 0x272c4a04021808a 0x19c0ed402786be 0xfb45fe82a511f2) (w 0x9c66d88c91066 0x87c0698c350166 0x36c6d3803d14c2 0x1a8402180f514ae))) (q (q (w 0x932013c0410036 0xf41ed805987be 0x10400d89e513ce 0x6c02c803c80b7) (w 0x2e1c086805a80b3 0x162013c333004e 0x3dc01ec03d07b6 0x12401080271462)) (q (w 0x1ba010c041008a 0x28ea013c7af0fd6 0x7401340459b22 0x9402289f8804f) (w 0x35d2010c0070042 0x8400d891102c2 0xa946068938804b 0x83c03a806900ba)))) (q (q (q (w 0x40c513831311e2 0x207c03c89170666 0x1f8c54e88d71066 0x2e1c1cc8a51158e) (w 0x6c0038a5713ca 0x412022c0410042 0x2672024c007158e 0x14446b808f0fd2)) (q (w 0x257c09885b31f32 0x4dc01085210036 0x1404054405993de 0x289c15288f90132) (w 0x3fb429388291a2e 0x19dc1cc8021000e 0x83c21980590036 0x182c07980c90c52))) (q (q (w 0xe6402287030cee 0x6c02e83190206 0x844f78109026e 0x13c2ab40598086) (w 0x1a843b080cd0892 0x162027c0650036 0x1940278a610a7a 0x1c0248ac70212)) (q (w 0x7400240498036 0x32dc36f861510aa 0x120c40f888709c6 0x9ec46b88cf0562) (w 0x178c1cc8be316da 0x194437c872d000e 0x182c01e867704b6 0x8400d870f0872)))))) (q (q (q (q (q (w 0x1403d890a800b 0x12407780450002 0x256a01ec0070bc6 0x37c00a8c9f049e) (w 0x8400d8b871232 0x16600385e301de 0x25040c8891113dd 0x248400a80df12be)) (q (w 0x3bc02280210036 0x5600385e30092 0x5402c863d0079 0x5602480450036) (w 0x250418c835f1799 0x27bc021839900ba 0x3bc32886f90e5a 0x6c00385e30092))) (q (q (w 0xf600a8137008a 0x24ec64f81a303f5 0x18f400240598666 0x1c0c1cc810300b2) (w 0x178c07786510042 0x1b1a002c01b000e 0x223c126870f160e 0x1464d89e913ce)) (q (w 0x5401e8b8700ba 0x1c2f1804901de 0x11400080210036 0x3bc563800a800b) (w 0x310a00ac0070bc6 0x6c33b8de7004e 0x120c7b580d6804f 0xe3454e827b119e)))) (q (q (q (w 0x2b2401382a50802 0xd1c012835306ce 0x29a400080070bc6 0x96c32886f9140e) (w 0x18f420a860b0042 0x54396801b14ae 0xf602089ef000a 0xc3c5af852d108d)) (q (w 0x3f1c44788bd1186 0xf4022ccdb0d8e 0x6c33b863d0c16 0x27bc39680210e06) (w 0x1400a8a570df2 0x13c084403d8082 0x250401e8a610093 0x947e3403d80ba))) (q (q (w 0x96010801b0b66 0x86c04985bd0709 0x1a457d804b008e 0x1d8439380650dce) (w 0x1c01e801b0d42 0x2dc1528e24808f 0x1be433b8109008e 0x5400d89fd0ca2)) (q (w 0x10401e8727000a 0x843818044808f 0x18f437c86770e5a 0x29fa022c60b0036) (w 0x19439480690bfa 0x42401382a5008e 0x1141a3835306ce 0x24c420a802512a2))))) (q (q (q (q (w 0x1be4328805d0c7a 0x5439689fd1402 0x1401e80070036 0xf40038d910082) (w 0x546c889fe802b 0x1c01e8b87000a 0x546c889da802b 0x1601e8005000e)) (q (w 0xa1c1ee8ff11a71 0x5cc0ba8147028a 0x234c21a87e91146 0x3e64610898511ae) (w 0x6c530853d0cee 0x295c5118a690612 0x16cc02e894101b6 0x248407e800b073e))) (q (q (w 0x1b403b895f00f2 0x1c2f180ef000a 0x1e02480410042 0x257a007c423001d) (w 0x6c017824f0076 0x140038a570042 0x394c04b40158082 0x3f1c60d8347119e)) (q (w 0x194437c872d000a 0x10452b801b000e 0xee41958108800f 0x298400385b312be) (w 0x8400a8a070092 0x160028b1f000a 0x29ec51d809f14f1 0x645254007800a)))) (q (q (q (w 0x3400340158a86 0x76c15c81d68033 0x1944fb821b0332 0x128c04380bf00e6) (w 0x2da43bf81090006 0x5400c8a4b0b0a 0x29ec082813707b2 0x140208a79000e)) (q (w 0x3c41cb81fa8007 0x29cc6e2895f0ca2 0x42468984470a7e 0x6c402e894106be) (w 0x28ec38b812d1496 0x2e200ac00514f6 0x2dc436284cf094e 0x75c03a8089059e))) (q (q (w 0xa00cc04109fe 0x4140218203002a 0x351a00ac9ef0e12 0x7ea00dc35f0362) (w 0xf3a010ca730ca2 0x128c00c8f3d0846 0x843c484ff005a 0xf644af8197072e)) (q (w 0x29ec02e894106be 0xca00cc0050e86 0x33ec26f84b10ac6 0x30459e8b5f1766) (w 0x94c15888291056 0x194431e835f0c16 0x23e428080bc8043 0x29cc08480650042))))))) (q (q (q (q (q (q (w 0x6418c85c9005a 0x80c01a805d1282 0x188c72a80030e86 0x10c09b8a7b14d2) (w 0x544f781050206 0xa0404b4003800a 0xc9401f80a1018a 0x1c4084821d0652)) (q (w 0xc53d80158e32 0x4bc53d4003800a 0xc53080051242 0x9ac53040199476) (w 0x248453d8a3b0006 0x6a00cc0050032 0x214a00dc3970566 0x29ec00d895f0baa))) (q (q (w 0x1044a08a570df2 0x1704075401b800a 0x174003801b1496 0x29ec51d80190086) (w 0x140018a6113de 0xe45304007801a 0x1c5258a7b0006 0x360028105026e)) (q (w 0xac4328835f0d55 0x14044fb88f914f2 0x117c33a809109a6 0x1942ab808d168e) (w 0xc6408480cd0892 0x29ec52b805d1282 0x1c525800314c2 0x29cc0828043026e)))) (q (q (q (w 0x1e0028041001a 0xa02006c0dd0231 0x14c030822f007e 0x340868c2900e2) (w 0x368c05083cd018a 0x29ec530821f14a6 0x14001800700e2 0xc6528db08007)) (q (w 0x86c04d4007800a 0x154c041823b016e 0x29f40298b870e4e 0xb4a006c0050006) (w 0x1e9402e826916a2 0x1ca405b84bd016a 0x2e1c1ec87270aa6 0x343a1800300a6))) (q (q (w 0xc340028085000e 0xc72580078006 0xe0038015000a 0x2f2a003c00514f5) (w 0x194436f83030066 0x1940728022801b 0xb3407081090806 0xc2798a070f16)) (q (w 0xf4422d4019800e 0x4242a9823d0ab2 0x2f9420e80530a3e 0x29e403687170a1e) (w 0x10452b8007013e 0x19471583008037 0x3640848bcb0012 0xc503860f14c2))))) (q (q (q (q (w 0x194437c87170a1e 0x295c003809f14f2 0x2fbc08440098082 0x143c57b84451afa) (w 0x236c25280aa8043 0xb1c33d8cb519be 0x21ec44888c512be 0x6c445853f0ab2)) (q (w 0x14f400481090c16 0x6942b4802114c2 0x29e44a086f90ca2 0x143c04f805d0e2e) (w 0x41452b8a69000e 0x4144f78ccd0082 0xaa004c0010032 0x17140074019814e))) (q (q (w 0x4b401684ff1e7a 0x1c0018a070032 0x29cc5258ecf0026 0x240038003140e) (w 0x2a5c46d80d6801f 0x20426f84928027 0x4a00cc6570ad6 0x221c006867b0ad6)) (q (w 0x12d4297401b8c16 0x147c20685090b62 0x8620e855d0ad6 0x127c10883a50639) (w 0x1ee444e80210026 0x226444b8b5f103e 0x1b7c5e5801d0036 0x13454b88870ca2)))) (q (q (q (w 0x14473880a48027 0x6e0668449011a 0x147c4668fad0121 0x1b7c006841d0902) (w 0x107454f851e8047 0x19d42408019119a 0x236c66f80111656 0x8c4458889118a)) (q (w 0x154446340118606 0x1cbc0a385ad1802 0x4411740238a16 0x291a008c06d00a6) (w 0x158c010402586a6 0x3b32010c89f10b2 0x8c00885f9198e 0x1be4534841d0042))) (q (q (w 0x4b451d8a570ca2 0x46020889f1122 0x1fc1e9814302c5 0x86595846b06ce) (w 0x82011c5630045 0x1f944628019004a 0x1b7c446888b1112 0x194437c8a690022)) (q (w 0x224418180230062 0x10452b812d1476 0x1b7c20f800c8023 0x7d4595400d8df2) (w 0x6603e801f0032 0x2cac1b382af04c9 0x9400c841f003a 0x22344458889118a)))))) (q (q (q (w 0x4403e8057001a 0x4c44883030cf6 0x1be453480010c16 0x15447c81a10ca2) (w 0x1e3400b8f091cea 0x4dc084806513de 0x4b451d8023020a 0xa44a080371592)) (q (w 0x292c0058007140e 0x3c52b80030012 0x19400d40018082 0x298429e80008017) (w 0x5c09881090016 0x1e3409b800f025a 0x24525810500aa 0x540038003140e))) (q (w 0xc345054001800e 0x1e00280030002 0x36a40358035147d 0x1c00080030eee) (w 0x40038d91000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  intro h20 h44 h60 h64 h74 h92 h100 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3534,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z923,Z4073,Z923,Z923⟩,(R Z1653 u92 92),(R Z2483 u108 108)⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,(R u21 Z1131 21),Z1905,Z2823⟩,⟨⟨Z521,Z3919,Z521,Z521⟩,Z1319,(R u100 Z2055 100),(R u57 Z3010 57)⟩,⟨⟨Z772,Z3999,Z772,Z772⟩,Z1544,Z2365,Z3294⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3602,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z972,Z4096,Z972,Z972⟩,(R (R Z1734 u36 36) u42 42),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z348 u69 69),Z3828,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1171 85),(R u101 Z1938 101),Z2859⟩,⟨⟨Z551,(R Z3937 u60 60),Z551,Z551⟩,Z1385,Z2170,(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨Z788,(R Z4017 u20 20),Z788,Z788⟩,Z1565,Z2388,Z3310⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1044 21),Z4133,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1797 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z429 u10 10),Z3875,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1219,(R u101 Z1987 101),Z2909⟩,⟨⟨Z618,(R Z3958 u60 60),Z618,Z618⟩,(R u85 Z1481 85),Z2222,Z3155⟩,⟨⟨Z810,Z4035,Z810,Z810⟩,Z1589,Z2414,Z3338⟩⟩,⟨⟨⟨Z175,Z3725,Z175,Z175⟩,⟨(R u21 Z1081 21),(R Z4151 u60 60),(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2791⟩,⟨⟨(R u74 Z499 74),(R Z3900 u20 20),(R u74 Z499 74),(R u74 Z499 74)⟩,(R u121 Z1265 121),Z2031,(R u57 Z2929 57)⟩,⟨⟨Z687,Z3979,Z687,Z687⟩,Z1517,Z2333,Z3211⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4055,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1617,Z2434,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,Z4077,Z930,Z930⟩,(R Z1658 u92 92),(R Z2487 u108 108)⟩,⟨⟨Z289,Z3778,Z289,Z289⟩,(R u21 Z1142 21),(R u37 Z1910 37),Z2839⟩,⟨⟨Z531,Z3923,Z531,Z531⟩,Z1341,Z2064,(R u57 Z3014 57)⟩,⟨⟨Z776,Z4003,Z776,Z776⟩,Z1550,Z2369,Z3298⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,Z4100,Z985,Z985⟩,(R u106 (R u100 Z1752 100) 106),Z2615⟩,⟨⟨Z353,Z3833,Z353,Z353⟩,Z1191,Z1957,(R Z2881 u64 64)⟩,⟨⟨Z557,Z3941,Z557,Z557⟩,(R Z1391 u92 92),(R u44 Z2177 44),(R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨Z792,(R Z4021 u20 20),Z792,Z792⟩,Z1572,Z2392,Z3316⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1062 85),Z4137,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3879,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1223,(R u101 Z1997 101),(R u57 Z2915 57)⟩,⟨⟨(R Z639 u5 5),Z3962,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1501,(R u37 Z2278 37),(R Z3181 u64 64)⟩,⟨⟨Z816,Z4041,Z816,Z816⟩,Z1596,Z2418,Z3353⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3739,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u85 Z1104 85),(R Z4156 u60 60),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1882 37),Z2795⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z3904,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R u121 Z1277 121),(R u100 Z2043 100),(R u121 Z2938 121)⟩,⟨⟨(R u74 Z709 74),Z3983,(R u74 Z709 74),(R u74 Z709 74)⟩,Z1524,Z2345,(R Z3235 u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4059,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1628 u64 64),(R u44 Z2446 44),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z4085,Z954,Z954⟩,(R u37 (R u1 Z1677 1) 37),Z2541⟩,⟨⟨Z305,Z3786,Z305,Z305⟩,(R u85 Z1156 85),(R u37 Z1915 37),Z2849⟩,⟨⟨Z542,Z3927,Z542,Z542⟩,Z1358,(R u121 (R u106 Z2096 106) 121),(R u121 Z3028 121)⟩,⟨⟨Z780,Z4009,Z780,Z780⟩,Z1556,(R u106 Z2373 106),Z3302⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,⟨Z1021,Z4125,Z1021,Z1021⟩,(R u106 Z1758 106),(R Z2641 u116 116)⟩,⟨⟨Z396,Z3840,Z396,Z396⟩,Z1202,(R u37 Z1961 37),Z2888⟩,⟨⟨Z561,Z3946,Z561,Z561⟩,Z1397,Z2213,(R u57 Z3112 57)⟩,⟨⟨Z796,(R Z4027 u20 20),Z796,Z796⟩,Z1580,Z2400,Z3321⟩⟩,⟨⟨⟨Z139,Z3674,Z139,Z139⟩,⟨(R u85 Z1068 85),Z4141,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1817,Z2764⟩,⟨⟨(R u74 Z488 74),Z3883,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1231,Z2009,(R u57 Z2921 57)⟩,⟨⟨Z647,Z3966,Z647,Z647⟩,Z1507,Z2299,Z3198⟩,⟨⟨Z821,Z4045,Z821,Z821⟩,Z1600,Z2425,Z3433⟩⟩,⟨⟨⟨Z184,Z3747,Z184,Z184⟩,⟨(R u85 Z1108 85),Z4161,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1891 101),Z2803⟩,⟨⟨Z512,Z3910,Z512,Z512⟩,Z1290,Z2047,(R u121 Z2942 121)⟩,⟨⟨Z736,Z3987,Z736,Z736⟩,Z1533,(R Z2352 u42 42),Z3259⟩,⟨⟨Z883,Z4063,Z883,Z883⟩,(R Z1632 u64 64),Z2464,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z967,Z4090,Z967,Z967⟩,(R u101 (R u65 Z1703 65) 101),Z2586⟩,⟨⟨Z331,Z3792,Z331,Z331⟩,(R u85 Z1167 85),(R u101 Z1934 101),Z2854⟩,⟨⟨Z546,Z3933,Z546,Z546⟩,Z1365,(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨⟨Z784,Z4013,Z784,Z784⟩,Z1560,Z2382,Z3306⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1038 u116 116),Z4129,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1785,(R Z2645 u116 116)⟩,⟨⟨Z402,Z3866,Z402,Z402⟩,Z1214,(R u37 Z1972 37),Z2905⟩,⟨⟨(R u44 Z572 44),Z3953,(R u44 Z572 44),(R u44 Z572 44)⟩,(R u21 Z1452 21),(R Z2218 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z806,(R (R Z4031 u20 20) u60 60),Z806,Z806⟩,Z1585,Z2409,Z3328⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3718,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u21 Z1077 21),Z4146,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2768⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z3895,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R u57 Z1242 57),Z2021,(R u57 Z2925 57)⟩,⟨⟨(R Z666 u69 69),Z3972,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1513,(R u101 Z2320 101),(R Z3206 u122 122)⟩,⟨⟨Z825,Z4049,Z825,Z825⟩,Z1606,Z2430,Z3446⟩⟩,⟨⟨⟨Z188,Z3758,Z188,Z188⟩,⟨(R u85 Z1112 85),(R Z4165 u60 60),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1896 101),Z2812⟩,⟨⟨Z517,(R Z3915 u60 60),Z517,Z517⟩,(R Z1311 u10 10),Z2051,(R u57 Z2951 57)⟩,⟨⟨Z755,Z3991,Z755,Z755⟩,Z1539,Z2358,Z3263⟩,⟨⟨(R Z904 u20 20),Z4069,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1646,Z2476,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z4074,Z924,Z924⟩,(R Z1654 u92 92),(R Z2484 u108 108)⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,(R u21 Z1133 21),(R u37 Z1906 37),Z2824⟩,⟨⟨Z522,Z3920,Z522,Z522⟩,(R u74 Z1320 74),(R u100 Z2056 100),(R u57 Z3011 57)⟩,⟨⟨Z773,Z4000,Z773,Z773⟩,Z1545,(R u106 Z2366 106),Z3295⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,(R Z4097 u60 60),Z979,Z979⟩,(R u106 (R u100 Z1749 100) 106),Z2594⟩,⟨⟨(R Z349 u69 69),Z3829,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,(R u101 Z1939 101),Z2863⟩,⟨⟨Z554,Z3938,Z554,Z554⟩,(R Z1388 u92 92),(R u44 Z2171 44),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z789,(R Z4018 u20 20),Z789,Z789⟩,Z1566,Z2389,Z3312⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4134,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u100 Z1798 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3876,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1220,(R u101 Z1988 101),(R Z2910 u116 116)⟩,⟨⟨Z619,Z3959,Z619,Z619⟩,(R u85 Z1487 85),(R u44 Z2230 44),Z3158⟩,⟨⟨Z812,Z4036,Z812,Z812⟩,Z1591,Z2415,Z3339⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3730,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u21 Z1083 21),Z4152,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1873 37),Z2792⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z3901,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,(R u121 Z1268 121),(R Z2033 u36 36),(R u121 Z2935 121)⟩,⟨⟨(R Z692 u10 10),Z3980,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1518,Z2339,(R Z3232 u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4056,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1620,Z2435,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z4078,Z932,Z932⟩,Z1659,(R u57 Z2490 57)⟩,⟨⟨(R Z295 u69 69),Z3780,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1143 21),(R u37 Z1911 37),Z2840⟩,⟨⟨Z532,Z3924,Z532,Z532⟩,Z1346,(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨⟨Z777,Z4004,Z777,Z777⟩,Z1551,Z2370,Z3299⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3615,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z988,Z4101,Z988,Z988⟩,(R u106 (R u100 Z1753 100) 106),Z2616⟩,⟨⟨Z359,Z3835,Z359,Z359⟩,Z1196,Z1958,(R Z2883 u64 64)⟩,⟨⟨Z558,(R Z3943 u20 20),Z558,Z558⟩,(R Z1392 u92 92),(R u44 Z2179 44),Z3105⟩,⟨⟨Z793,(R Z4024 u20 20),Z793,Z793⟩,Z1573,Z2394,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1064 85),(R Z4138 u60 60),(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1808,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R u101 Z1998 101),(R u57 Z2917 57)⟩,⟨⟨(R Z643 u5 5),(R Z3963 u20 20),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1503,(R u37 Z2281 37),(R Z3182 u64 64)⟩,⟨⟨Z818,Z4042,Z818,Z818⟩,Z1597,Z2420,Z3388⟩⟩,⟨⟨⟨Z181,Z3742,Z181,Z181⟩,⟨(R u85 Z1105 85),(R Z4157 u60 60),(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z3905,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,Z1282,(R u100 Z2044 100),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z715 74),Z3984,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1527,Z2349,(R Z3236 u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4060,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1629 u64 64),(R u44 Z2448 44),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z4086,Z956,Z956⟩,(R u37 (R u1 Z1678 1) 37),Z2562⟩,⟨⟨Z308,Z3787,Z308,Z308⟩,(R u85 Z1157 85),Z1931,Z2850⟩,⟨⟨Z543,Z3930,Z543,Z543⟩,Z1362,(R u121 (R u106 Z2100 106) 121),(R u121 Z3029 121)⟩,⟨⟨Z781,Z4010,Z781,Z781⟩,Z1557,(R u106 Z2374 106),Z3303⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z4126,Z1027,Z1027⟩,Z1765,(R Z2642 u116 116)⟩,⟨⟨Z399,Z3841,Z399,Z399⟩,(R Z1203 u20 20),(R u37 Z1962 37),Z2899⟩,⟨⟨Z563,Z3947,Z563,Z563⟩,Z1400,Z2214,(R u57 Z3117 57)⟩,⟨⟨Z797,(R Z4028 u20 20),Z797,Z797⟩,Z1582,Z2401,Z3322⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨(R u85 Z1069 85),Z4143,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u100 Z1845 100),Z2765⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z3884,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,Z1232,Z2011,(R u57 Z2922 57)⟩,⟨⟨Z648,Z3967,Z648,Z648⟩,Z1510,(R u101 Z2304 101),Z3199⟩,⟨⟨Z822,Z4046,Z822,Z822⟩,Z1601,Z2426,Z3434⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3749,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u85 Z1109 85),(R Z4162 u60 60),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1892 101),Z2804⟩,⟨⟨Z513,Z3911,Z513,Z513⟩,Z1293,(R u100 Z2048 100),(R u121 Z2943 121)⟩,⟨⟨Z747,Z3988,Z747,Z747⟩,Z1536,(R Z2354 u42 42),Z3260⟩,⟨⟨Z901,Z4064,Z901,Z901⟩,Z1635,Z2469,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3577,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z968,Z4091,Z968,Z968⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,(R u85 Z1168 85),(R u101 Z1935 101),Z2855⟩,⟨⟨Z547,Z3934,Z547,Z547⟩,Z1366,(R u106 (R u74 Z2152 74) 106),(R u121 Z3039 121)⟩,⟨⟨Z785,Z4014,Z785,Z785⟩,Z1561,Z2383,Z3307⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z4130 u60 60),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R Z1787 u36 36),Z2646⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,Z1215,(R u37 Z1974 37),(R Z2906 u116 116)⟩,⟨⟨(R Z586 u10 10),Z3954,(R Z586 u10 10),(R Z586 u10 10)⟩,(R u21 Z1461 21),(R Z2219 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z807,(R Z4032 u20 20),Z807,Z807⟩,Z1586,Z2411,Z3331⟩⟩,⟨⟨⟨Z172,Z3719,Z172,Z172⟩,⟨(R u21 Z1078 21),Z4147,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R (R u100 Z1866 100) u108 108),Z2770⟩,⟨⟨(R u74 Z496 74),Z3896,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u57 Z1245 57),Z2025,(R u57 Z2926 57)⟩,⟨⟨(R Z669 u69 69),Z3974,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1514,Z2325,(R Z3207 u122 122)⟩,⟨⟨Z826,Z4050,Z826,Z826⟩,Z1607,Z2431,Z3447⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1128,(R Z4166 u60 60),Z1128,Z1128⟩,(R u101 Z1898 101),Z2813⟩,⟨⟨Z518,Z3916,Z518,Z518⟩,(R Z1312 u10 10),Z2052,(R u57 Z2953 57)⟩,⟨⟨Z757,Z3992,Z757,Z757⟩,Z1540,Z2359,Z3291⟩,⟨⟨Z920,Z4070,Z920,Z920⟩,Z1647,Z2477,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4075,Z925,Z925⟩,(R Z1655 u92 92),Z2485⟩,⟨⟨Z287,Z3775,Z287,Z287⟩,(R u21 Z1140 21),(R u37 Z1907 37),Z2837⟩,⟨⟨Z525,Z3921,Z525,Z525⟩,(R u74 Z1331 74),Z2057,(R u57 Z3012 57)⟩,⟨⟨Z774,Z4001,Z774,Z774⟩,Z1546,(R u106 Z2367 106),Z3296⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3611,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z4098 u60 60),Z980,Z980⟩,(R u100 Z1750 100),Z2604⟩,⟨⟨(R Z350 u69 69),Z3830,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1182,(R u101 Z1940 101),Z2875⟩,⟨⟨Z555,Z3939,Z555,Z555⟩,(R Z1389 u92 92),(R u44 Z2172 44),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z790,(R Z4019 u20 20),Z790,Z790⟩,Z1570,Z2390,Z3314⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3661,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1060 85),Z4135,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u100 Z1799 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3877,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1221,(R u101 Z1995 101),(R Z2911 u116 116)⟩,⟨⟨Z621,Z3960,Z621,Z621⟩,Z1496,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u60 60),(R Z3179 u64 64)⟩,⟨⟨Z813,Z4037,Z813,Z813⟩,Z1592,Z2416,Z3341⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3733,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1102,Z4153,Z1102,Z1102⟩,(R u37 Z1875 37),Z2793⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z3902,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,(R u121 Z1271 121),(R Z2034 u36 36),(R u121 Z2936 121)⟩,⟨⟨(R Z694 u10 10),(R Z3981 u20 20),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1519,Z2343,(R Z3233 u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4057,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1623,(R u44 Z2436 44),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z4083,Z934,Z934⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121)⟩,⟨⟨(R Z298 u69 69),Z3783,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),(R u37 Z1912 37),Z2841⟩,⟨⟨Z539,Z3925,Z539,Z539⟩,Z1349,(R u57 Z2080 57),(R u121 Z3026 121)⟩,⟨⟨Z778,Z4007,Z778,Z778⟩,Z1553,Z2371,Z3300⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3616,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1016,Z4102,Z1016,Z1016⟩,(R u100 Z1754 100),Z2618⟩,⟨⟨Z363,Z3837,Z363,Z363⟩,Z1197,(R u37 Z1959 37),(R Z2884 u64 64)⟩,⟨⟨Z559,Z3944,Z559,Z559⟩,Z1393,Z2181,(R u57 Z3106 57)⟩,⟨⟨Z794,(R Z4025 u20 20),Z794,Z794⟩,Z1574,Z2395,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1065 85),Z4139,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1226,(R u101 Z1999 101),(R u57 Z2918 57)⟩,⟨⟨(R Z644 u5 5),Z3964,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1504,(R u37 Z2291 37),(R Z3184 u64 64)⟩,⟨⟨Z819,Z4043,Z819,Z819⟩,Z1598,Z2421,Z3408⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3743,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u85 Z1106 85),Z4159,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1889 101),Z2797⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z3908,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,Z1288,Z2045,(R u121 Z2940 121)⟩,⟨⟨Z721,Z3985,Z721,Z721⟩,Z1529,(R Z2350 u42 42),Z3257⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4061,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1630 u64 64),(R u44 Z2453 44),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z4087,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u101 (R u65 Z1692 65) 101),Z2563⟩,⟨⟨Z309,Z3789,Z309,Z309⟩,(R u85 Z1159 85),(R u101 Z1932 101),Z2852⟩,⟨⟨Z544,Z3931,Z544,Z544⟩,Z1363,(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨Z782,(R Z4011 u60 60),Z782,Z782⟩,Z1558,Z2375,Z3304⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u92 92),Z4127,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1782,(R Z2643 u116 116)⟩,⟨⟨Z400,Z3854,Z400,Z400⟩,(R Z1205 u20 20),(R u37 Z1970 37),Z2900⟩,⟨⟨Z564,Z3951,Z564,Z564⟩,Z1406,Z2215,(R u57 Z3118 57)⟩,⟨⟨Z804,(R Z4029 u20 20),Z804,Z804⟩,Z1583,Z2402,Z3325⟩⟩,⟨⟨⟨Z146,Z3690,Z146,Z146⟩,⟨(R u85 Z1073 85),Z4144,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u100 Z1848 100),Z2766⟩,⟨⟨(R u74 Z491 74),Z3885,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1235,Z2019,(R u57 Z2923 57)⟩,⟨⟨Z651,Z3968,Z651,Z651⟩,Z1511,(R u101 Z2311 101),Z3204⟩,⟨⟨Z823,(R Z4047 u60 60),Z823,Z823⟩,Z1603,Z2427,Z3437⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3752,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u85 Z1110 85),Z4163,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1894 101),Z2806⟩,⟨⟨Z515,Z3913,Z515,Z515⟩,(R Z1309 u10 10),(R u100 Z2049 100),(R u121 Z2944 121)⟩,⟨⟨Z749,Z3989,Z749,Z749⟩,Z1537,(R Z2355 u42 42),Z3261⟩,⟨⟨Z902,Z4065,Z902,Z902⟩,Z1640,Z2471,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3578,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z4092,Z970,Z970⟩,Z1712,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z343,Z3826,Z343,Z343⟩,(R u85 Z1169 85),(R u101 Z1936 101),Z2856⟩,⟨⟨Z548,Z3935,Z548,Z548⟩,Z1367,(R u106 (R u74 Z2161 74) 106),(R u121 Z3040 121)⟩,⟨⟨Z786,Z4015,Z786,Z786⟩,Z1562,Z2385,Z3308⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1040 u92 92) u116 116),Z4131,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,(R Z1788 u36 36),Z2648⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,Z1216,(R u101 Z1985 101),(R Z2907 u116 116)⟩,⟨⟨(R u74 Z592 74),Z3956,(R u74 Z592 74),(R u74 Z592 74)⟩,(R u21 Z1467 21),(R Z2220 u108 108),(R u121 Z3143 121)⟩,⟨⟨Z808,(R Z4033 u20 20),Z808,Z808⟩,Z1587,Z2412,Z3333⟩⟩,⟨⟨⟨Z173,Z3722,Z173,Z173⟩,⟨(R u21 Z1079 21),Z4149,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2771⟩,⟨⟨(R u74 Z497 74),Z3897,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u57 Z1248 57),Z2026,(R u57 Z2927 57)⟩,⟨⟨Z671,Z3977,Z671,Z671⟩,Z1515,Z2329,(R Z3209 u122 122)⟩,⟨⟨Z827,Z4051,Z827,Z827⟩,Z1608,Z2432,Z3449⟩⟩,⟨⟨⟨Z258,Z3761,Z258,Z258⟩,⟨Z1129,Z4167,Z1129,Z1129⟩,(R u101 Z1901 101),Z2814⟩,⟨⟨Z519,Z3917,Z519,Z519⟩,(R Z1313 u10 10),Z2053,(R u57 Z2955 57)⟩,⟨⟨Z760,Z3997,Z760,Z760⟩,Z1541,(R u106 Z2361 106),Z3292⟩,⟨⟨Z921,Z4071,Z921,Z921⟩,Z1648,Z2481,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R Z4076 u60 60),Z927,Z927⟩,(R Z1657 u92 92),(R Z2486 u108 108)⟩,⟨⟨Z288,Z3776,Z288,Z288⟩,(R u21 Z1141 21),(R u37 Z1909 37),Z2838⟩,⟨⟨Z528,(R Z3922 u20 20),Z528,Z528⟩,(R (R Z1336 u92 92) u122 122),Z2061,(R u57 Z3013 57)⟩,⟨⟨Z775,Z4002,Z775,Z775⟩,Z1547,(R u106 Z2368 106),Z3297⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3613,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z982,Z4099,Z982,Z982⟩,(R u100 Z1751 100),Z2610⟩,⟨⟨(R Z352 u69 69),Z3832,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1190,(R u101 Z1941 101),(R Z2880 u64 64)⟩,⟨⟨Z556,Z3940,Z556,Z556⟩,(R Z1390 u92 92),(R u44 Z2175 44),(R (R (R (R Z3102 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨Z791,(R Z4020 u20 20),Z791,Z791⟩,Z1571,Z2391,Z3315⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1061 85),Z4136,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3878,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1222,(R u101 Z1996 101),(R u57 Z2914 57)⟩,⟨⟨Z622,Z3961,Z622,Z622⟩,Z1500,Z2276,(R Z3180 u64 64)⟩,⟨⟨Z815,Z4040,Z815,Z815⟩,Z1595,Z2417,Z3351⟩⟩,⟨⟨⟨Z179,Z3735,Z179,Z179⟩,⟨(R u85 Z1103 85),Z4155,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1879 37),Z2794⟩,⟨⟨(R u74 Z502 74),Z3903,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u121 Z1274 121),(R u100 Z2042 100),(R u121 Z2937 121)⟩,⟨⟨(R Z697 u10 10),(R Z3982 u20 20),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1520,Z2344,(R Z3234 u64 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4058,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1627,Z2437,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z4084,Z936,Z936⟩,(R u37 (R u1 Z1672 1) 37),Z2537⟩,⟨⟨Z300,Z3784,Z300,Z300⟩,Z1154,(R u37 Z1913 37),Z2842⟩,⟨⟨Z541,Z3926,Z541,Z541⟩,Z1352,(R u121 (R u106 Z2093 106) 121),(R u121 Z3027 121)⟩,⟨⟨Z779,Z4008,Z779,Z779⟩,Z1554,(R u106 Z2372 106),Z3301⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z4124,Z1018,Z1018⟩,(R u106 Z1755 106),Z2620⟩,⟨⟨Z365,Z3839,Z365,Z365⟩,Z1198,(R u37 Z1960 37),(R Z2885 u64 64)⟩,⟨⟨Z560,Z3945,Z560,Z560⟩,Z1395,Z2196,(R u57 Z3111 57)⟩,⟨⟨Z795,(R Z4026 u20 20),Z795,Z795⟩,Z1579,Z2399,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1066 85),Z4140,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1811,Z2753⟩,⟨⟨(R u74 Z486 74),Z3882,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1227,(R u101 Z2000 101),(R u57 Z2919 57)⟩,⟨⟨Z645,Z3965,Z645,Z645⟩,Z1506,(R u37 Z2296 37),Z3188⟩,⟨⟨Z820,Z4044,Z820,Z820⟩,Z1599,Z2424,Z3432⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3746,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u85 Z1107 85),Z4160,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1890 101),Z2802⟩,⟨⟨(R u74 Z506 74),Z3909,(R u74 Z506 74),(R u74 Z506 74)⟩,Z1289,Z2046,(R u121 Z2941 121)⟩,⟨⟨Z724,Z3986,Z724,Z724⟩,Z1530,(R Z2351 u42 42),Z3258⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4062 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1631 u64 64),(R Z2459 u64 64),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z959 u20 20),Z4089,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u101 (R u65 Z1698 65) 101),Z2565⟩,⟨⟨(R Z323 u5 5),Z3791,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),(R u101 Z1933 101),Z2853⟩,⟨⟨Z545,Z3932,Z545,Z545⟩,Z1364,(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨Z783,(R Z4012 u60 60),Z783,Z783⟩,Z1559,Z2379,Z3305⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1037 u92 92) u116 116),Z4128,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,Z1783,(R Z2644 u116 116)⟩,⟨⟨Z401,Z3861,Z401,Z401⟩,Z1213,(R u37 Z1971 37),Z2901⟩,⟨⟨Z565,Z3952,Z565,Z565⟩,(R u21 Z1449 21),(R Z2217 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z805,(R Z4030 u20 20),Z805,Z805⟩,Z1584,Z2404,Z3327⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4145 u60 60),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u100 Z1851 100),Z2767⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3886,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R u57 Z1239 57),Z2020,(R u57 Z2924 57)⟩,⟨⟨(R Z665 u69 69),Z3971,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1512,(R u101 Z2316 101),(R Z3205 u122 122)⟩,⟨⟨Z824,Z4048,Z824,Z824⟩,Z1605,Z2428,Z3439⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3756,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u85 Z1111 85),Z4164,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1895 101),Z2811⟩,⟨⟨Z516,Z3914,Z516,Z516⟩,Z1310,(R u100 Z2050 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z753,Z3990,Z753,Z753⟩,Z1538,(R u106 Z2356 106),Z3262⟩,⟨⟨Z903,Z4066,Z903,Z903⟩,Z1641,Z2475,Z3519⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3579,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z971,Z4095,Z971,Z971⟩,Z1731,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z344,Z3827,Z344,Z344⟩,(R u85 Z1170 85),(R u101 Z1937 101),Z2858⟩,⟨⟨Z550,Z3936,Z550,Z550⟩,Z1384,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3041 121)⟩,⟨⟨Z787,Z4016,Z787,Z787⟩,Z1563,Z2387,Z3309⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1041 u92 92) u116 116),Z4132,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,(R u100 Z1796 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,Z1217,(R u101 Z1986 101),(R Z2908 u116 116)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3957,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u85 Z1475 85),(R Z2221 u108 108),(R u121 Z3144 121)⟩,⟨⟨Z809,Z4034,Z809,Z809⟩,Z1588,Z2413,Z3337⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3724,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u21 Z1080 21),Z4150,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2790⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z3899,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,(R u57 Z1251 57),Z2027,(R u57 Z2928 57)⟩,⟨⟨Z681,(R Z3978 u60 60),Z681,Z681⟩,Z1516,Z2332,(R Z3210 u122 122)⟩,⟨⟨Z830,Z4052,Z830,Z830⟩,Z1611,Z2433,Z3452⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),Z2815⟩,⟨⟨Z520,Z3918,Z520,Z520⟩,(R Z1314 u10 10),(R u100 Z2054 100),Z2999⟩,⟨⟨Z763,Z3998,Z763,Z763⟩,Z1542,(R u106 Z2362 106),Z3293⟩,⟨⟨Z922,Z4072,Z922,Z922⟩,Z1652,(R Z2482 u108 108),Z3525⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
