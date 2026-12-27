import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2722820 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 14027448465) (lf 15301640227) (lf 9518817198302440767492)) (node (lf 100615985488007) (lf 140202699579551) (lf 138552827412566) (lf 100615985488007)) (node (lf 1433647) (lf 16040960177) (lf 1433647) (lf 1433647)) (node (lf 7084401006900703232156) (lf 8389599297) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 2617368583) (lf 188022797295686) (lf 13087703092) (lf 2617368583)) (node (lf 18144022470681) (lf 1044961022799544484) (lf 18144022470681) (lf 18144022470681)) (node (lf 12148170899) (lf 1126035161941164210) (lf 12148170899) (lf 12148170899)) (node (lf 140200551866527) (lf 3457353) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 936845489248256136) (lf 16711885013) (lf 13087801408) (lf 936845489248256136)) (node (lf 1026919682631049348) (lf 16712016103) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1107989974220161190) (lf 17114783959) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 55531042054213) (lf 3506559) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 117110136348821) (lf 139103053717709) (lf 15301640264) (lf 117110136348821)) (node (lf 1044928033423917192) (lf 16980484301) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115557187765) (lf 139105000063196) (lf 106115557187765) (lf 106115557187765)) (node (lf 1695939) (lf 136349911810076) (lf 1695939) (lf 1695939)))) (node (node (node (lf 1204359) (lf 14698586323) (lf 16912449571) (lf 1204359)) (node (lf 10330428900450345598996) (lf 122060556402896) (lf 136354743648356) (lf 10330428900450345598996)) (node (lf 16040452263) (lf 130857723101360) (lf 16040452263) (lf 16040452263)) (node (lf 69823350956087) (lf 3375385) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 11208417415) (lf 1540282755446259734) (lf 15772057652) (lf 11208417415)) (node (lf 35736342732825) (lf 1612349146718330950) (lf 35736342732825) (lf 35736342732825)) (node (lf 103366241173652) (lf 991285) (lf 103366241173652) (lf 103366241173652)) (node (lf 140200551768223) (lf 3473751) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 15944596496403) (lf 9224371956933029675162) (lf 15772155968) (lf 15944596496403)) (node (lf 96218610196615) (lf 15638241449) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076653868811560468630) (lf 136905708339416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1026932878448541828) (lf 100065759117336) (lf 1026932878448541828) (lf 1026932878448541828))) (node (node (lf 7822230220957683957892) (lf 69825364418591) (lf 17046683720) (lf 7822230220957683957892)) (node (lf 1532077) (lf 9298226494919463764140) (lf 1532077) (lf 1532077)) (node (lf 139100906021045) (lf 8523735135) (lf 139100906021045) (lf 139100906021045)) (node (lf 14027432133) (lf 117658348077086) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 9463472261) (lf 1744981) (lf 1597608) (lf 9463472261)) (node (lf 118757524684948) (lf 14765719760) (lf 136354877866086) (lf 118757524684948)) (node (lf 12953460911) (lf 2023651) (lf 12953460911) (lf 12953460911)) (node (lf 106115691405471) (lf 3522847) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 40133852209159) (lf 9076798002144061571222) (lf 13087719478) (lf 40133852209159)) (node (lf 99517413531813) (lf 9076870068535266394278) (lf 99517413531813) (lf 99517413531813)) (node (lf 1396149973103861798) (lf 827477) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 12953567420) (lf 3514795) (lf 12953567420) (lf 12953567420))) (node (node (lf 46731190542357) (lf 16980353243) (lf 14228676692) (lf 46731190542357)) (node (lf 127004935774343) (lf 1941739) (lf 127004935774343) (lf 127004935774343)) (node (lf 66524816023607) (lf 17114833147) (lf 66524816023607) (lf 66524816023607)) (node (lf 127008023109831) (lf 15771828248) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 47832447000599) (lf 14967038159) (lf 15772319828) (lf 47832447000599)) (node (lf 1925307) (lf 16040911023) (lf 1925307) (lf 1925307)) (node (lf 139101174472885) (lf 1148555360443678910) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906480325) (lf 1376291) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 13221601413) (lf 972894631594852500) (lf 1925288) (lf 13221601413)) (node (lf 120409073901723) (lf 13134568226422339960868) (lf 17047576702) (lf 120409073901723)) (node (lf 12953460905) (lf 2056403) (lf 12953460905) (lf 12953460905)) (node (lf 106115691307167) (lf 3473719) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 92919001325701) (lf 136903762043093) (lf 15772074038) (lf 92919001325701)) (node (lf 125905424130181) (lf 57731273498697) (lf 125905424130181) (lf 125905424130181)) (node (lf 1396149973036613654) (lf 16712130791) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1630403) (lf 3539303) (lf 1630403) (lf 1630403))) (node (node (lf 99516339658901) (lf 14832803997) (lf 16644595832) (lf 99516339658901)) (node (lf 128104447385737) (lf 1941613) (lf 128104447385737) (lf 128104447385737)) (node (lf 12819341499) (lf 17114816699) (lf 12819341499) (lf 12819341499)) (node (lf 12101532530700077023240) (lf 10469269532) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 100615985504407) (lf 17114587295) (lf 125358687682646) (lf 100615985504407)) (node (lf 15906250925) (lf 140203773452463) (lf 15906250925) (lf 15906250925)) (node (lf 103915996946589) (lf 9408965512754617893054) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040714439) (lf 1597475) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 1106053) (lf 1712333) (lf 15435874339) (lf 1106053)) (node (lf 7896026205551422750854) (lf 140202699514015) (lf 139652339056726) (lf 7896026205551422750854)) (node (lf 11879702695) (lf 15906709713) (lf 11879702695) (lf 11879702695)) (node (lf 9298023808194401632412) (lf 3293443) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 10134560903) (lf 188022797295638) (lf 116560312827956) (lf 10134560903)) (node (lf 18144022437905) (lf 1062975421309026468) (lf 18144022437905) (lf 18144022437905)) (node (lf 1482805) (lf 1024121) (lf 1482805) (lf 1482805)) (node (lf 105015642808479) (lf 3375445) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 10134659219) (lf 14564368537) (lf 116561118134336) (lf 10134659219)) (node (lf 1368103) (lf 15638257833) (lf 1368103) (lf 1368103)) (node (lf 1107989974220161174) (lf 17114783927) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 125908377247941) (lf 136349106503696) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 117110136283269) (lf 139103053717661) (lf 1925192) (lf 117110136283269)) (node (lf 1044931881915957384) (lf 16980484269) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 106115557187741) (lf 139105000063164) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925327) (lf 138548935098396) (lf 1925327) (lf 1925327)))) (node (node (node (lf 1597575) (lf 14295916691) (lf 17046683683) (lf 1597575)) (node (lf 10330428896601853558792) (lf 14899970264) (lf 138553766936676) (lf 10330428896601853558792)) (node (lf 16040583343) (lf 130857454665904) (lf 16040583343) (lf 16040583343)) (node (lf 69823350956063) (lf 3473689) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 13355901063) (lf 122610110881991) (lf 136351522422836) (lf 13355901063)) (node (lf 35736342700049) (lf 1612345848116068390) (lf 35736342700049) (lf 35736342700049)) (node (lf 99517749035156) (lf 1024101) (lf 99517749035156) (lf 99517749035156)) (node (lf 7084410014100092207262) (lf 3490135) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 29138736029715) (lf 1810525) (lf 136352327729216) (lf 29138736029715)) (node (lf 127005338443943) (lf 136904835899561) (lf 127005338443943) (lf 127005338443943)) (node (lf 35737953558581) (lf 16712122600) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630279) (lf 116558433779736) (lf 1630279) (lf 1630279))) (node (node (lf 1237015) (lf 14967070935) (lf 117661971955796) (lf 1237015)) (node (lf 1925293) (lf 1957999) (lf 1925293) (lf 1925293)) (node (lf 139100906021021) (lf 1720444884026638398) (lf 139100906021021) (lf 139100906021021)) (node (lf 14832771277) (lf 125354929586206) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 10000343173) (lf 1531274456545656852) (lf 14228455508) (lf 10000343173)) (node (lf 118757524684936) (lf 15504023779) (lf 138553901154406) (lf 118757524684936)) (node (lf 106114751766697) (lf 2023635) (lf 106114751766697) (lf 106114751766697)) (node (lf 140200686117051) (lf 3309863) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 40133852209157) (lf 9076770979996205891734) (lf 116560447045686) (lf 40133852209157)) (node (lf 125905692598437) (lf 8781695141208057757862) (lf 125905692598437) (lf 125905692598437)) (node (lf 1396149973103861782) (lf 827445) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 12953567408) (lf 3391845) (lf 12953567408) (lf 12953567408))) (node (node (lf 46732801155093) (lf 139103053766869) (lf 14362894422) (lf 46732801155093)) (node (lf 128104984289447) (lf 1958123) (lf 128104984289447) (lf 128104984289447)) (node (lf 66524279136281) (lf 16980599003) (lf 66524279136281) (lf 66524279136281)) (node (lf 963883583311200390) (lf 136349643374616) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 47832447049751) (lf 17114587351) (lf 136353669906516) (lf 47832447049751)) (node (lf 128655344124076) (lf 17114718415) (lf 128655344124076) (lf 128655344124076)) (node (lf 106115557073053) (lf 1148555360443547838) (lf 106115557073053) (lf 106115557073053)) (node (lf 14027448519) (lf 12080021539) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 11074183301) (lf 990909030104334484) (lf 16644374648) (lf 11074183301)) (node (lf 837756402579759250) (lf 130307766132933) (lf 138555109113976) (lf 837756402579759250)) (node (lf 11879653521) (lf 2056371) (lf 11879653521) (lf 11879653521)) (node (lf 140200686117039) (lf 3506487) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 918828892453707908) (lf 16711885015) (lf 136351656640566) (lf 918828892453707908)) (node (lf 125906229502117) (lf 66527500755017) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015642742935) (lf 16712130775) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728707) (lf 3482023) (lf 1728707) (lf 1728707))) (node (node (lf 117108525703317) (lf 16980353229) (lf 16913031292) (lf 117108525703317)) (node (lf 128104984289417) (lf 16980484325) (lf 128104984289417) (lf 128104984289417)) (node (lf 12685107355) (lf 16846119099) (lf 12685107355) (lf 12685107355)) (node (lf 1695949) (lf 116558702215196) (lf 1695949) (lf 1695949))) (node (node (lf 100615582834823) (lf 140202699612375) (lf 126458199326806) (lf 100615582834823)) (node (lf 12684992677) (lf 9372022478413690945710) (lf 12684992677) (lf 12684992677)) (node (lf 139100905971885) (lf 8523849849) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040845519) (lf 589859) (lf 16040845519) (lf 16040845519))))) (node (node (node (node (lf 1204357) (lf 1712273) (lf 1925155) (lf 1204357)) (node (lf 1253401) (lf 9371950412022486253726) (lf 126459138850916) (lf 1253401)) (node (lf 12819243183) (lf 130857723298000) (lf 12819243183) (lf 12819243183)) (node (lf 1564735) (lf 3547567) (lf 1564735) (lf 1564735))) (node (node (lf 11208302727) (lf 188022327394326) (lf 117659824472116) (lf 11208302727)) (node (lf 35736342749209) (lf 1062977070777794724) (lf 35736342749209) (lf 35736342749209)) (node (lf 103915996881045) (lf 991333) (lf 103915996881045) (lf 103915996881045)) (node (lf 140200551833775) (lf 3391829) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 14161191059) (lf 16711884953) (lf 117660629778496) (lf 14161191059)) (node (lf 10846928735012479320070) (lf 136904835915945) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1107986125593821334) (lf 16577781975) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 125908377182341) (lf 138548129792016) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 6641530511650192507012) (lf 139103053652125) (lf 16643981384) (lf 6641530511650192507012)) (node (lf 1044931881915941000) (lf 15906480301) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 139101174472891) (lf 139104999932092) (lf 139101174472891) (lf 139101174472891)) (node (lf 1794243) (lf 10603487262) (lf 1794243) (lf 1794243)))) (node (node (node (lf 1597587) (lf 14698602707) (lf 12080971828) (lf 1597587)) (node (lf 10330428900450345598984) (lf 14899970256) (lf 139653278580836) (lf 10330428900450345598984)) (node (lf 106114751783081) (lf 129757943038128) (lf 106114751783081) (lf 106114751783081)) (node (lf 69823216672799) (lf 3490073) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 13356032135) (lf 9076798002144061571270) (lf 138550545711156) (lf 13356032135)) (node (lf 303139) (lf 131407277777095) (lf 303139) (lf 303139)) (node (lf 846776247694688404) (lf 1024085) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1581121) (lf 3539287) (lf 1581121) (lf 1581121))) (node (node (lf 15944596496389) (lf 68725718556701) (lf 138551351017536) (lf 15944596496389)) (node (lf 100616656707719) (lf 16712016041) (lf 100616656707719) (lf 100616656707719)) (node (lf 31339772813337) (lf 16712122584) (lf 31339772813337) (lf 31339772813337)) (node (lf 56630687899719) (lf 117657945423896) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 30238650343447) (lf 17114587355) (lf 125358553464916) (lf 30238650343447)) (node (lf 1532079) (lf 17114718439) (lf 1532079) (lf 1532079)) (node (lf 106115557138605) (lf 140203773386943) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906513101) (lf 136350046027806) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 11074084997) (lf 990910679573217476) (lf 14362673238) (lf 11074084997)) (node (lf 118757524668552) (lf 1053968771944571074) (lf 16644923512) (lf 118757524668552)) (node (lf 11879686313) (lf 2023603) (lf 11879686313) (lf 11879686313)) (node (lf 106115691372719) (lf 3359031) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 40133852274697) (lf 9076798002144061472918) (lf 117659958689846) (lf 40133852274697)) (node (lf 99517145063557) (lf 9076870068535266164902) (lf 99517145063557) (lf 99517145063557)) (node (lf 1396146674501730326) (lf 696373) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 12953551024) (lf 3457383) (lf 12953551024) (lf 12953551024))) (node (node (lf 99516071190675) (lf 14832804045) (lf 15302418532) (lf 99516071190675)) (node (lf 97318121808009) (lf 1925347) (lf 97318121808009) (lf 97318121808009)) (node (lf 35737953542169) (lf 16980598971) (lf 35737953542169) (lf 35737953542169)) (node (lf 1035941177349128326) (lf 138548666662936) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 100615582834835) (lf 17114587343) (lf 138552693194836) (lf 100615582834835)) (node (lf 11879686309) (lf 17114718383) (lf 11879686309) (lf 11879686309)) (node (lf 139101174472877) (lf 1148555359906676926) (lf 139101174472877) (lf 139101174472877)) (node (lf 14966989007) (lf 12214255651) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 13221666949) (lf 990910679573102740) (lf 16912810108) (lf 13221666949)) (node (lf 990878240020267148) (lf 1062977070778040516) (lf 139654620758136) (lf 990878240020267148)) (node (lf 12282405043) (lf 1859763) (lf 12282405043) (lf 12282405043)) (node (lf 105015911309471) (lf 3522871) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1171471) (lf 14564384921) (lf 138550679928886) (lf 1171471)) (node (lf 125906229436549) (lf 66527500738633) (lf 125906229436549) (lf 125906229436549)) (node (lf 135801968320663) (lf 16712130743) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859779) (lf 3416479) (lf 1859779) (lf 1859779))) (node (node (lf 99516071190661) (lf 14832738461) (lf 17047249022) (lf 99516071190661)) (node (lf 792726454291169416) (lf 15906676941) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16845873339) (lf 2072701) (lf 16845873339) (lf 16845873339)) (node (lf 1679555) (lf 117658213859356) (lf 1679555) (lf 1679555))) (node (node (lf 118207768879239) (lf 140202699612319) (lf 15772336214) (lf 118207768879239)) (node (lf 15906218149) (lf 16040960233) (lf 15906218149) (lf 15906218149)) (node (lf 139100905971869) (lf 8523849793) (lf 139100905971869) (lf 139100905971869)) (node (lf 1712209) (lf 14227767331) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1597573) (lf 14430150867) (lf 16643981347) (lf 1597573)) (node (lf 10330320810210796666888) (lf 14967054545) (lf 15772450916) (lf 10330320810210796666888)) (node (lf 12819226791) (lf 130857723297968) (lf 12819226791) (lf 12819226791)) (node (lf 35738356211743) (lf 3383707) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 13355786375) (lf 1540282755446259734) (lf 125356405981236) (lf 13355786375)) (node (lf 18143888220177) (lf 1892455) (lf 18143888220177) (lf 18143888220177)) (node (lf 103366241173668) (lf 991317) (lf 103366241173668) (lf 103366241173668)) (node (lf 140200551833759) (lf 3359063) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 1220629) (lf 14967070875) (lf 125357211287616) (lf 1220629)) (node (lf 100617059377319) (lf 16712016101) (lf 100617059377319) (lf 100617059377319)) (node (lf 1107989974220062870) (lf 16577781943) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 954875284410613892) (lf 10200834072) (lf 954875284410613892) (lf 954875284410613892))) (node (node (lf 7822122132367603810436) (lf 1826911) (lf 16912449608) (lf 7822122132367603810436)) (node (lf 1433773) (lf 139104127590573) (lf 1433773) (lf 1433773)) (node (lf 103916399665309) (lf 139104060407996) (lf 103916399665309) (lf 103916399665309)) (node (lf 1053962173398220994) (lf 116558836432926) (lf 1053962173398220994) (lf 1053962173398220994)))) (node (node (node (lf 106662426886276) (lf 14698569875) (lf 12886278208) (lf 106662426886276)) (node (lf 84122774184073) (lf 14899937488) (lf 15772467302) (lf 84122774184073)) (node (lf 11879702697) (lf 2056439) (lf 11879702697) (lf 11879702697)) (node (lf 106115691405495) (lf 3522841) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1122313) (lf 8191327264458147414166) (lf 139650057355316) (lf 1122313)) (node (lf 319523) (lf 9076870068535266394310) (lf 319523) (lf 319523)) (node (lf 103366241058964) (lf 1024053) (lf 103366241058964) (lf 103366241058964)) (node (lf 106115624304816) (lf 3318163) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 29139004497941) (lf 14832853205) (lf 139650862661696) (lf 29139004497941)) (node (lf 127005875314855) (lf 1117020816129425576) (lf 127005875314855) (lf 127005875314855)) (node (lf 35737953558553) (lf 16712007896) (lf 35737953558553) (lf 35737953558553)) (node (lf 47833655336967) (lf 125354526933016) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 47830836387863) (lf 14967070879) (lf 126458065109076) (lf 47830836387863)) (node (lf 1925295) (lf 16040911055) (lf 1925295) (lf 1925295)) (node (lf 106115557138589) (lf 1148555360443678942) (lf 106115557138589) (lf 106115557138589)) (node (lf 14832738501) (lf 138549069316126) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 13221568645) (lf 990910679573217428) (lf 15302197348) (lf 13221568645)) (node (lf 120407194837147) (lf 1876069) (lf 16913358972) (lf 120407194837147)) (node (lf 12953460909) (lf 2056419) (lf 12953460909) (lf 12953460909)) (node (lf 140200686117047) (lf 3408183) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 92919001325703) (lf 14564384981) (lf 125356540198966) (lf 92919001325703)) (node (lf 125906229469349) (lf 1908841) (lf 125906229469349) (lf 125906229469349)) (node (lf 11437260579666835849238) (lf 17114800375) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1614019) (lf 3506535) (lf 1614019) (lf 1614019))) (node (node (lf 117110136283283) (lf 16980353237) (lf 16643981379) (lf 117110136283283)) (node (lf 128104984289445) (lf 2056427) (lf 128104984289445) (lf 128104984289445)) (node (lf 66524816023577) (lf 17114816731) (lf 66524816023577) (lf 66524816023577)) (node (lf 12101532530700077023300) (lf 139648178307096) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 118207768879251) (lf 14966972575) (lf 139652204838996) (lf 118207768879251)) (node (lf 12685025453) (lf 16040714415) (lf 12685025453) (lf 12685025453)) (node (lf 139101174472861) (lf 1148553160883421374) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040730831) (lf 12885426211) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 13221798021) (lf 1761367) (lf 17047027838) (lf 13221798021)) (node (lf 86441664369572614550765582) (lf 1062977070778040484) (lf 139654889193596) (lf 86441664369572614550765582)) (node (lf 12550840499) (lf 1728691) (lf 12550840499) (lf 12550840499)) (node (lf 140200551866551) (lf 3547567) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 936845489248256140) (lf 136903762043033) (lf 139650191573046) (lf 936845489248256140)) (node (lf 1026915284316102788) (lf 15638257893) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 855784546461073558) (lf 17114783975) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1613893) (lf 3383707) (lf 1613893) (lf 1613893))) (node (node (lf 117110136316053) (lf 16980353181) (lf 14227767368) (lf 117110136316053)) (node (lf 1044931881915957412) (lf 15906676909) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16845889723) (lf 139104127525053) (lf 16845889723) (lf 16845889723)) (node (lf 1794253) (lf 125354795368476) (lf 1794253) (lf 1794253))) (node (node (lf 100615985488019) (lf 140202699579599) (lf 136353804124246) (lf 100615985488019)) (node (lf 15906349229) (lf 16040960209) (lf 15906349229) (lf 15906349229)) (node (lf 139100905906333) (lf 8523817025) (lf 139100905906333) (lf 139100905906333)) (node (lf 1712335) (lf 14362001443) (lf 1712335) (lf 1712335))))))
set_option maxRecDepth 65536 in
private def p2722820 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe09f8315028d 0x3ca0a1c11d0285 0xeca0a3c1930336 0xe9c1134193877a) (w 0x2340cdc389070e 0xd0413f822c870f 0x12861df83a68767 0xe241cac3bf0729)) (q (w 0x224252c1330947 0x222254c053094f 0xc641b744ab80e2 0x740e444ad8626) (w 0xd8410a821705b6 0xe22257c20906a6 0x88e11184b18942 0x12ce1b08319042d))) (q (q (w 0xd8225ac0730265 0xc4c11a44b786a2 0xb6c213422f845e 0xb6c2364235885a) (w 0xc3c1b044b988ea 0x6440cc80f28977 0x6661a883648323 0xe8a25ec05f042d)) (q (w 0x88410983a7077e 0xe8e16d84b68443 0xe9e1a8817b06c9 0xea21dfc1a901e5) (w 0xe9225fc3b50776 0xd441b143a5877a 0x2dc24380f2877b 0x44c07944c18162)))) (q (q (q (w 0x131608c81b48987 0x131e19b833b0905 0x1326215805f08e5 0xd32265c2db06cd) (w 0x48409444cd8676 0x2c409744cf80ae 0x134e0b8836489a3 0x4fa26ac207042d)) (q (w 0x5f41b244d7819a 0x136e1aa80f289b3 0x3a26ec0f501e5 0xb841b3445988b2) (w 0x31c09f426584ca 0x13860cf80f289bf 0xa22271c3370695 0xd0c0a244e584b6))) (q (q (w 0x13a612f84d889cf 0xc32275c1190365 0x6d2276c2e3022a 0x62409844ef82ee) (w 0x8a41c283ac89e3 0xd6c1904229873a 0x13ce1a8836e86b7 0x13d60b4817b01e5)) (q (w 0x3ca27bc11d0255 0xeaa0b5c16b02fe 0xeae1cd817f8762 0xd2a27cc3530641) (w 0xb940f344fb8672 0x6e4185830703e6 0xc2c07c830485cb 0x13fe18282e909fb))))) (q (q (q (q (w 0x4d2280c35901e5 0xe141c745038756 0x6cc0b98190871f 0x7f41824505836a) (w 0xc2c0f682e88a0f 0x8341ad42e9860e 0x142e08e81268a13 0xe72286c15f0641)) (q (w 0x32c0794385870a 0x143e0b080f2873b 0x5e60bc816701e5 0x4a204bc0970491) (w 0x63425440fb81f6 0xeec1d044a980da 0xa7a1c5c38b0743 0x12c4112451185ce))) (q (q (w 0x144e03884ab0963 0x1402281c5030449 0xd441b8450185ae 0x145e0e282a08a2b) (w 0xde21c5c38b0119 0x8921bcc3590342 0x143a09cc1390756 0x9141a743ab82da)) (q (w 0x14405485128a1f 0xc2c0f683068a27 0x73413482268a33 0x133611d84cc8a37) (w 0xd8c18d80f5024d 0x9041a640f581f2 0xce4160834a8a3b 0x58c0b980f28583)))) (q (q (q (w 0x5ce13c837282c7 0x49a28fc331088d 0x3a6074811f017e 0x6ca290c01f017d) (w 0x6540b145238222 0x642292c1b3036a 0x149e0d881b5022e 0xa3a1dac3bb0769)) (q (w 0x9c414743bb83fe 0x40c0d9452983fe 0x14b618d81288a57 0x63c0ca811701e5) (w 0x3ca297c1b1036a 0x65c0a04531831e 0xc9c23a45338686 0xd8a29bc3230a6b))) (q (q (w 0x41426e453985b6 0x4a4097811f09bb 0xc74093453b836a 0xc7618e812a8a7b) (w 0xeaa117c26b045d 0xdec21f453f8222 0x6cc0ca83aa8a83 0x6942704543836a)) (q (w 0x151605e812a89c3 0x6941b881090281 0x5122a3c34306a2 0x152608e8143020e) (w 0x152e187835501e6 0x50a07dc0fb0255 0x734155454d89c2 0x15361a1854c8557)))))) (q (q (q (q (q (w 0x151e08e854709e9 0x4e22a7c1910365 0x95c10b4139839a 0x5d40b280f28aa3) (w 0x155614982ae8aa7 0x14021c8c39f0721 0xe7e1bb837305ea 0xb8c16d85210255)) (q (w 0x12f410e84b3063e 0x148602f824304ae 0xbb41bc83bf073d 0x14fc29743bf867e) (w 0x45c0da453f8a86 0xc5c151454382da 0x3cc0d083728547 0xb441b141a18a02))) (q (q (w 0x6c4094853b0636 0xc3c1bb453b82e2 0xb4c17d437586ea 0x7560dc81d485f7) (w 0x74a14ac1bd0529 0x6dc0e341b98372 0x7260db81c8838f 0x3120e9c33d0695)) (q (w 0xae415540c5815e 0xdde037851a8557 0x12a207ac17b01e9 0x3ac17244a9829a) (w 0xb960f284ae81d7 0xe32000c3830001 0xebc00043838762 0x7860f0800e8003)))) (q (q (q (w 0x3a0ddc1bb001d 0xfe400741b7836e 0x6f60de800e871b 0x3a0eec1dd001d) (w 0x104400741e583ca 0xec622a800e875f 0x3a1fcc451001d 0x116c00744118882)) (q (w 0x114622e800e8883 0x3a229c453001d 0x108400744318862 0x3600681e6801f) (w 0x79a003c00703cd 0x77c172400b8016 0x2c006845883cf 0x1162172c495000e))) (q (q (w 0x12d203ac07b00ea 0xe140994421830e 0xb74101830488ab 0x117607f836488b7) (w 0xd6407d81830251 0x48409540fb8636 0xc9423644af816e 0x42c0d5451b864e)) (q (w 0x6ae1a884f306e6 0x4742abc0b50255 0xe041bf849e8ab3 0xc8c192848a8ab7) (w 0x157e0ff82888abb 0x109a2b0c20b036d 0x6ca2b1c3250652 0x6c0934565832a))))) (q (q (q (q (w 0x3cc074811f0acf 0x6d40d880f5020a 0x3e426d40e98a76 0xdca07cc36706ca) (w 0x5c407444db86a2 0x6c07e80be81d3 0xd9418d81270252 0xc6411940bf86ce)) (q (w 0x15a61a084da8467 0x22b5c35506c9 0x2c22840498092 0x4ca2b6c499000e) (w 0x640e4456f80da 0x15c617183bc8033 0x142a2b9c11d0251 0x2c1d8457582e2))) (q (q (w 0x11021d8c007001a 0xbcc279457780c6 0x15ee0bd85708af3 0x34003800b08a5) (w 0x6540d7457d88fa 0x15ec27083728aff 0x7bc0e4458186a2 0x15c2c1c2170432)) (q (w 0xd541b14585800a 0x13cc08581a08b0f 0xad20d0c57b0ad2 0xc5c157457b85e2) (w 0xe141dc458986de 0x23425181368773 0x1264006856c826f 0x45c08880f28947)))) (q (q (q (w 0xb5c1b78498822f 0xb5414a456d85a6 0x159e2b38128852b 0x12da2c5c2f309fd) (w 0xd222c6c2e104c2 0x1b41f4458f866e 0x1b40c381328b23 0x16560f881c88b27)) (q (w 0x7e615681f903a9 0x8fe19d823f0699 0xfc02080110075 0xb6c0af83628023) (w 0x6d408280f501e6 0x145201dc41902e2 0xcc420b403f8686 0x3d612b821c8083))) (q (q (w 0x15920afc2db06c1 0x14bc0b28553022e 0x3a401d81b0855b 0x105a01dc41902e2) (w 0x107220bc2c70656 0xc041de452f865a 0x145417a8553035e 0x150c0a381b08603)) (q (w 0x24401180948acb 0xb7c05d829e8b2f 0x166e149829e8b33 0xaa22cec2c70695) (w 0x16722cfc227097e 0x13522d0c2db0976 0x105c1a744d5846e 0x137220bc41d0482))))))) (q (q (q (q (q (q (w 0xd9a2d1c50b031e 0x2bc09845a584ae 0x169e03882248263 0x14c60d7857f0a61) (w 0x15fe10a801d042d 0xeb22d4c04f0111 0xbd41ba445588aa 0x12f612184bc8b57)) (q (w 0xdba2d6c2050519 0x157a2d7c33f05da 0x9d41ba455f84e2 0xa0c1ba45b185e6) (w 0x5d41b1428385e6 0xa42173c2e706a2 0x80414745b38406 0x1b40a681328b6b))) (q (q (w 0x85c0f782188b6f 0x1cc11484b48433 0x6342db4229830e 0x16de120834e896b) (w 0xae116802b0461 0xa7a118c33b0695 0xb1c1a745b985b6 0xb6c17081c88b77)) (q (w 0x16fe01a808c8b7b 0x13122e0c3410341 0x41c0d945c382e2 0x161a2e2c10f01be) (w 0x414184458785b6 0x9b41ab82488b8f 0x85418c83608b93 0x4ca0f4c1e903da)))) (q (q (q (w 0xb341a741ed8312 0x172e0be84ca8633 0xc1a2e6c2cd0695 0xbcc18245cf85ee) (w 0x8b60ea822c8ba3 0x12da2e9c2570429 0x33c0a245d584ae 0x176602f812a8baf)) (q (w 0x13da2bcc2750af1 0x7fc2c545db816e 0x341fc458b83b6 0x1776238800b000e) (w 0x177e05b811f024d 0x38a261c10d0985 0x5022f0c0cb021e 0xcfc15745e3868e))) (q (q (w 0xfe270803e8bcb 0xe542f3c0710265 0x3fc0ac80f28bd3 0x16a22f5c36506c2) (w 0x4c06e45a98142 0x5fc2d3401b8036 0x9141cd83c70bdb 0x102c20184f1039a)) (q (w 0x17be05783370672 0x89a2f8c0b70801 0x12fe0e682ab097e 0x17322f9c0f701b9) (w 0x17d61f8833d867a 0x101a2abc0630aad 0x101a2fbc5f506f6 0x17ee2fa85f98702))))) (q (q (q (q (w 0x31c06983ab035d 0xfdc0cb853307e2 0x10142fb840b0bf6 0x35c2984197823a) (w 0x10140b885750162 0x35e1f881970812 0xe9c25b82fd007d 0x101412b837f0816)) (q (w 0x65c20485f5080e 0xff201fc0d707ee 0x101c01f80d7864e 0xc94200403f8bea) (w 0x6be02e8558832f 0xfda17ec37f0815 0xe041fb43a786fe 0xe32299c3ab0812))) (q (q (w 0x14322acc05500ba 0x2c405b80f3052a 0x564093450d880a 0x5ec29945f7823a) (w 0x14342fb80f3024e 0x50c2a48405008a 0x101c08e8145019e 0x3dc2b340458bea)) (q (w 0x4c07285f701e6 0x334022838d016a 0x10140a285490286 0x382022c03f023a) (w 0xfda009c0b50026 0x2c42d184e105fa 0x8c07080e3024a 0x101409d8013071a)))) (q (q (q (w 0x10c01f85f5080e 0x50e08c83f68277 0xa41c6855701ad 0x114021813b0282) (w 0xa62fa8407023a 0x8c071837f0285 0x10c09e8013071a 0xa41a1840b007e)) (q (w 0x14c2009c5f5080e 0x101409280b10232 0xeac0ca84de807f 0x474202803f024e) (w 0xd0c20583a70026 0x4e2fa84070052 0x17d420385db032d 0x1002009c3f10026))) (q (q (w 0xc8c192840905b6 0xfe17083bc8053 0x100c05b82db0b35 0xadc15e82bb0802) (w 0x9cc26d404587f6 0x102c0c280d78682 0x54405784f10262 0x100419883fc8263)) (q (w 0xd3c16682c70a42 0x4f603580928277 0x4f401b85590121 0xa642f8413d80d6) (w 0xc7c0df82d90bb2 0x95c2a880f50966 0x64c19383fd00be 0x2b40578135072e)))))) (q (q (q (q (q (w 0x4ec203801307ea 0xfda056c3f1027a 0xfc405681510b86 0x4ec203801307ea) (w 0x4ec0228406815b 0x101a022c3f1015a 0x90c1fe8245064e 0x1c41ff4045808a)) (q (w 0x54c0578131026a 0xd0413981a0815b 0x12ac03683ff07ca 0xf6405480510112) (w 0xdfc205835109d2 0xe6c1c18153080a 0xfd402283c7015a 0xa425b40ad8026))) (q (q (w 0xff412b837f0816 0x13141f84029815a 0xa601483f702e2 0x6c41fd81850271) (w 0xce41ff840300e2 0x2bc0b8834b0676 0x1141e3801307ea 0xfea056c029080e)) (q (w 0xd3c1a583ff0bde 0x2b41fb814f099a 0x1141e3801307ea 0xeda056c029080e) (w 0xffc15581cd0bda 0x13341fd84010806 0x2b41f882cb058a 0x1141e38029080e)))) (q (q (q (w 0x4e00983f5015e 0x71a014c0b70b71 0xb341f8404583e2 0x90419683fc815b) (w 0x2b40098409069e 0x4c20485f9015f 0x4e6065857a8263 0x150c1d581470a45)) (q (w 0xdec205813b8aca 0x101c0098409080a 0x4e09883f7015e 0xfca057c2cd0a1d) (w 0xff2098c013066a 0x2b605681310b6e 0x101a098c2f50aa5 0x4c1f980ad0652))) (q (q (w 0xa2c0fa82908027 0x4f61668230815b 0x71a0a1c0390129 0xb8c1b3401f803e) (w 0xb84101830c82a3 0x6560bb82648327 0x7a20cbc25b0b65 0xcdc1b941a183d6)) (q (w 0x7a616185e0837f 0x79a09cc2c30271 0xd4407d41e784a6 0x7d60a7859281f7) (w 0x1602132c1e30b15 0xc4415a42998686 0x82c2c242b38566 0xaee0588574856b))))) (q (q (q (q (w 0x126009804d0091 0x1362026c25f0b95 0x98c030817d0a5a 0xaf6166840e82fb) (w 0xa428f42d98b6e 0x110c15e834b0622 0x7a014c40f05b2 0x168414e829f03de)) (q (w 0x88c04442bd85b6 0xaa60e682a88447 0xc8216cc4870761 0xd9a17ec3510686) (w 0x1a21c6c2e302f6 0x8921d3c0090006 0xee409a43b1839a 0x15404841358556))) (q (q (w 0x72410d42ab80ee 0x80c12e828c876f 0xee611b85d284bb 0xad602b84af0569) (w 0xef603780a50119 0xf22000c0130001 0xe4c0624013867a 0xcdc27940018002)) (q (w 0x4c60988514878f 0x56071801501bd 0xa421e4c0a10951 0xe7415943d9847a) (w 0x294037822287cb 0x39c076818087e3 0xfd61a385d687e7 0x10621fbc14d0bcd)))) (q (q (q (w 0xcfc2b643fb8232 0x9c0dc43fd8932 0xffe15f82b0804f 0x1262200c3830b51) (w 0xb5c1b0440386fe 0x130414f42d785a2 0xb4407880ef090e 0xdfc1fe40ef85aa)) (q (w 0x13ea078c3fb0892 0x3c424a82c5858a 0x81c1dc40f18832 0x95c103857e8773) (w 0x1016161841887fb 0xce424c837f0929 0x1014158833f0673 0x112416a82d3005a))) (q (q (w 0x9cc078440787f6 0x100e1fd84490806 0x1014201834f0929 0x101c0dc80f10456) (w 0x101415940f183c6 0x179419c41e385a6 0xb4c0f180d3055e 0x10641fd844905aa)) (q (w 0x1e409f40d381e2 0x95c193847080f3 0x11241c0849705ae 0x138c24a40f187f6) (w 0x74c24a41e381e2 0x141c0eb422b81e2 0x10a407782b90382 0xea41c283a107ee)))))))) (q (q (q (q (q (q (q (w 0x10e40c485a7075a 0x11f423181cd0456 0x91411d847107a2 0x112416882d30482) (w 0x1264078849507f6 0xd3c069848f03c6 0x34e20c80f1092a 0x3be1a181a702e5)) (q (w 0x10620b9c325090d 0x34c0788495059a 0x3c618a812681a7 0xc1a093c1cd0a25) (w 0x75e06982d105a6 0x75a0f1c4a10761 0x5ca0ebc419059a 0xb4c20c83070592))) (q (q (w 0x75c24a80d305a2 0x5ce13c85ac81a7 0x152a05fc171017d 0xdec22641d781a6) (w 0xa4c2f2422b86fe 0x1382168c2bf05da 0xbb41ff42d381a6 0xa72149c33f0526)) (q (w 0x34c0a342d5862e 0x3ce06980f2828f 0x14120c8c0d30321 0x34c17442d781a6) (w 0x5ae069816a85d3 0xeaa0bcc0d302f1 0x34c0b1433981a6 0xe8606984fe82c7)))) (q (q (q (w 0x149a1d4c0d30a49 0x34c1df43ab81a6 0xf46069853e877f 0x153a1fdc0d309b9) (w 0x34c2a943ff81a6 0x101606984f48807 0x1532203c0d30a8d 0x34c003440981a6)) (q (w 0x3a606980e8800f 0x2a07cc0d301f1 0x34c006400b81a6 0xa660698298801b) (w 0xc02205c0d30b81 0x34c08b430181a6 0x4ee069813a822f 0x17aa156c0d30559))) (q (q (w 0x34c261441981a6 0xf9606983e48853 0x4c21cec0d30739 0x1c00740d381a6) (w 0x10e600684408263 0xbfc1ba81a90809 0xd441b08199051a 0x118e08681628893)) (q (w 0x6cc0da816d028d 0xce40a381b088e3 0x11c6238810d0226 0x4c6006800b0261) (w 0xe7e1a182d3073d 0x11f6003800d075d 0x6d40d8818f0851 0x6a60d485aa831f))))) (q (q (q (q (w 0x6aa203c4070ae5 0xe82243c315023e 0x2c21c43a185da 0xb6c1524439800e) (w 0x5e4268448f8592 0x139a0d2c1a505a6 0x1ec26b4495819a 0x43c08a80f280f7)) (q (w 0x126605b850a892f 0x6760d1819d01e5 0x11220d1c177031d 0x2c23e444984f2) (w 0xfd608e83f488fb 0x5ec202819d09bd 0x6d4089819082f7 0x10a41ff41138362))) (q (q (w 0x44e089817502ca 0x3020b2c37b0859 0x10a606e80e30592 0x37203cc19d00f1) (w 0xa320cec405020a 0xb6c16a44ab83fe 0xea216ac15f0592 0x2520c7c18f08c6)) (q (w 0x1fc22c40d981b2 0x1441e9407f8102 0x5e42b9408187c2 0xd0c0d28141018e) (w 0x10220a0c11d093a 0x17cc07841a580ea 0x4940ce40f18162 0x2c405a81a4824b)))) (q (q (q (w 0x1d424a8458833b 0x69608e805d00aa 0x1402059c0b30a21 0x9dc17243a989fa) (w 0x43c17b83088813 0x1162231c40506be 0xb2414f4495804a 0x144407944af85b6)) (q (w 0x7be0f781c68967 0x10142ef853d0965 0x40e07080e50206 0x12ce01c80370881) (w 0x5e602c8179025d 0x1732081c0b70205 0x130605b812b062a 0xa8414f801d0089))) (q (q (w 0xc4418a812b003b 0x47c05880f2808b 0x7ba14fc129025e 0xc44257829d0172) (w 0xd7411a85a10b3a 0x112a05cc2cb052e 0x1640a0818f06fa 0x101a0a0c24d07c2)) (q (w 0xcc4244418f834a 0xe340eb815f03df 0x50424d81af00ea 0x4aa0a0c3270496) (w 0xdf424e81a5033a 0x112a0cec11d064e 0x676193819d07a2 0x8820d2c5db03dd)))))) (q (q (q (q (q (w 0x126413484890382 0x3c403c812507da 0x1ec0668037028a 0x694023805508b2) (w 0xfd4248811d039a 0x119419381af00ea 0x67424d818f093a 0xc9c21d83d30282)) (q (w 0x1d4057801280eb 0x13602681ee8027 0x124403ac1e30711 0x37c01782c3010e) (w 0x10c0eb407981ba 0x15cc2b3836500ce 0x5ec1f64067823a 0x122203dc06b00de))) (q (q (w 0x125c03c8331016e 0x1ec20280c702d2 0x2a40338465064e 0xe3402683e10102) (w 0xc9c24d80850422 0xaec0d18066809b 0x134225406782e2 0x126c042821100ce)) (q (w 0x12640f7404d864e 0x19c0ff846280cf 0x134128825b05ca 0xc9c21d832d0936) (w 0x2dc022834a809b 0xcc421b80678596 0x844009804d067a 0xc5c12d815e8027)))) (q (q (q (w 0x123c2578017038e 0x122405b82c90206 0xc9c24d82110662 0x9d4172404d865a) (w 0xcc4245407984da 0x2dc00e84c08103 0x173416683110102 0x127a00ec21106fa)) (q (w 0xb341a58337065a 0x2bc026401d803a 0xf7c0a781268103 0xcc423083cf090a) (w 0x173418782c509d2 0x37405b84ae81bb 0x7404085cd0622 0x122a009c013009a))) (q (q (w 0x8440338331065a 0x170c014401d809a 0x4e0268013003a 0x109a00ec3370b99) (w 0xcb421640298662 0x2e4014404d8026 0x134193842b0422 0xb2c1a440138026)) (q (w 0x13619a80128053 0x206128825b05c9 0x3ca05cc14b03d9 0x41407c40dd85c6) (w 0x3e6173814681e3 0xd441b881fb09b5 0x9a405082228207 0x5d4060412580de))))) (q (q (q (q (w 0x506026841a824f 0xbe41584145864e 0x6762c38116831f 0xcfc079839d031d) (w 0x68e17b8304831f 0x102a0d2c23707f9 0x47424341af8502 0x75e16382bc838f)) (q (w 0xd3c14d857f0391 0x904189821503e2 0x1474187825706c2 0x7be15c82a883c7) (w 0x75a028c0510249 0x104092c59d0622 0x3720ebc04d0422 0x3761b2836706aa))) (q (q (w 0xc6c0a4416b82d6 0x9bc2044149861e 0x43c00a807e83e3 0x1fe202817b018e) (w 0x4ca0bdc1d70281 0x2a40444133872a 0x806100828c83af 0x84620c81050615)) (q (w 0x96c04081f10775 0xa2c10181f08443 0x5ea110c2210522 0x3ac0c7417b864e) (w 0x15ac079418f892e 0x9c1f2424d880a 0x9e07682f103d2 0x2220f4c17b0825)))) (q (q (q (w 0xd4c1b0419b8336 0xd4422e84b684df 0x94412d85dc8503 0x6c407881b48537) (w 0x5407e80c081e3 0x98417240c181be 0x41407940fd84a6 0x95c12f83da820b)) (q (w 0x2c00681b684a7 0xe1a0e2c1c50386 0x25a018c031039e 0x25e13183530412) (w 0x16fa078c17701e1 0x6dc2e940ab8156 0x2c003800d0376 0xa4405681e70406))) (q (q (w 0x174a0e7c24304ae 0x13c1f842618392 0x3f412482e484c7 0x136c1ba831305e6) (w 0x30207ec58d06a2 0xb0c1ce830705b6 0x534200839a8543 0x8a2039c07307ee)) (q (w 0x56c07e414b8296 0xd44140841901e6 0xf0c01a846481fb 0x5d40a380d28453) (w 0x34c2b8814681a7 0x165410d40d3866e 0xb8c07b83088503 0xaee0c680728553))))))) (q (q (q (q (q (q (w 0xd8a15ec3170a71 0x30406f8015024e 0x49e1c581d8802b 0x57c16a83530389) (w 0xcc025800083b3 0x601883870336 0x842018c26d0b5d 0xbcc19f8375059e)) (q (w 0x7fc12b857904ea 0x12e1bf840e8067 0x84620d83290819 0x12c12b83a3083d) (w 0x84412b80be8597 0x1402b8280817f 0x11f410485c90136 0x16342ea84490066))) (q (q (w 0x95c0be841f06a2 0x107c12b819902d2 0x106c05f82110096 0x132c0b882ca8067) (w 0x106c12b82110066 0x12e20180dc8067 0x2cc24b85cf01e5 0xb2416d831706aa)) (q (w 0x2fe192848c8167 0xb62053c0a70b7d 0x170c2b140dd864a 0xccc24442118066) (w 0x80c14642818856 0xb3e17f828c8597 0xcc10885c30501 0xa0610182888423)))) (q (q (q (w 0x26c0028057076d 0xb6610485c905ab 0x5f42c6844901ba 0x95c1c6824d01da) (w 0x4e206ec563017e 0xc942234139868e 0x37606e82e786fe 0x72217cc2750955)) (q (w 0x17c07a831f0aae 0x3d612b8243097a 0x2fe12b82f9017d 0x72612b857f04c1) (w 0x2fe06e82e7017d 0x30606083030519 0x41c060817d05b1 0x43c17a81a906ea))) (q (q (w 0x9b42e480fd02b6 0x17540cc82e50412 0xb92060c2570b1a 0x8840f382850502) (w 0x27206ec2570486 0x88c023821b0032 0x77c104824707c2 0xa14052806f04c6)) (q (w 0xf4c0aa825707da 0x66133821f01ba 0x1ac03881490875 0x73408581090b3e) (w 0xadc161849105f6 0x125c184830d05d6 0xb84101836106aa 0x95c133801903e2))))) (q (q (q (q (w 0x87c06e83d308ca 0x124409c843a8033 0xe240e581cd0bd2 0xf0c01a83bd070e) (w 0x98c1f0816b0b5a 0x294134818b00de 0xb8c0c0406b82aa 0x9241b0836502b6)) (q (w 0x27612b83530412 0x13b415482c305f5 0xd841f9835501e6 0xb9417082030b4a) (w 0xb9204ec257013a 0xfb404e809704ba 0x95c215801900d6 0xf4c24e84650896))) (q (q (w 0x6610f80c101ba 0xe4c01a8049010d 0x7d400880c50786 0xe4404f803d0042) (w 0x12fc1d68385071e 0x115c161849106ee 0x1bc0c583e10152 0x860e6859e8023)) (q (w 0xbac17884910572 0x79c14380110616 0xfb4142806f03be 0x1274232844b0912) (w 0x87c06080dd07a6 0x934087810102fa 0x84405f8019071a 0xf6133803304ae)))) (q (q (q (w 0x167c038807b0875 0xb0c1758491039a 0x64c2d28309056e 0xf40f882e10406) (w 0x3741e9846504ce 0x934087821f0182 0x84405f8019071a 0x92201ec03304ae)) (q (w 0xb941a9820905aa 0xbac01084908093 0x64c18482b70586 0x1bc02482e10406) (w 0x5f423283ed04d2 0xe34126810f01da 0x1c4093402184ae 0x1fc01a843b029e))) (q (q (w 0x7f410283030786 0x7341f284908093 0x9c248406b8396 0xc0c03580490572) (w 0x3b4232821f051a 0xd94167838d049a 0x2a412b835306c2 0xb92013c17d07c2)) (q (w 0xf401080270596 0x127406e83d30032 0x122412b821f0182 0x84401980bf0896) (w 0x12fc0a580008033 0xc2c1618491039a 0xf840b58101021e 0x1bc0aa80a504c6)))))) (q (q (q (q (q (w 0x7ec1f681cf07a6 0x115c12b826704ee 0x11940ff844b0912 0x6412b84ab0856) (w 0x60198211017e 0x99c13b801107d9 0xf4c22581ff03b6 0xc2c17c849d0956)) (q (w 0x934080810f05ee 0x40be838d01ea 0x2fc244825708ca 0x7fc0ed82110066) (w 0x2cc0ec40018032 0x95c000801182be 0x10c03240018066 0x7bc1b482268033))) (q (q (w 0x5fc1cc83b5039a 0x78c00040218736 0x108a013c1e90003 0x146c23940338b86) (w 0x169a01ec17b0002 0xe2415984a10396 0x1c409b808d0186 0x173418780148087)) (q (w 0x106200ac2cd0232 0x9b41e384db05ea 0xa6c1b082e10bba 0x1261a883370af2) (w 0x5422180210171 0x48c23681350186 0x40bd833d0866 0x1ae160846e802b)))) (q (q (q (w 0x1c40248477002a 0xcf405784330796 0x110a00ac17b0002 0x1c401085c303da) (w 0x12421983cb08ee 0xb14237833d015e 0x54211800102f6 0x560bd800108da)) (q (w 0x53c0a680330885 0xcf405784330796 0x117c01e8027002a 0x11ca00ac17b0002) (w 0x9bc2ee4021824a 0x64c18681ff0536 0x5ec16d82c90232 0xce0008027002a))) (q (q (w 0xb2414d81ff0ba1 0xdfc23b84b90746 0x5ec1ae80330886 0x9c00a82970002) (w 0x40bd80150042 0x5608884028003 0x42010c0070375 0xb40dc401184ae)) (q (w 0xc02013c2af0562 0x18c2a2403381a6 0x1261778554807b 0xeac1ff8161022d) (w 0x41c295407b8a86 0x21e128828a80ff 0x23623f80af0829 0x111204bc00108d5))))) (q (q (q (q (w 0xca4211409d8002 0xd4c12884d9013f 0x2ce19484248153 0x13640548001046e) (w 0x2a6043825106a6 0x2e610d815f0b29 0x120a059c0010165 0xd94202837f0352)) (q (w 0x2e205fc35304a2 0x2fc04d800500ae 0x423582090492 0x2741b2836102d2) (w 0x9441a980b309a6 0x57c28d40058152 0x9441a98005046e 0x5d40a84005810e))) (q (q (w 0x104c0bd84148137 0x15f40bd85dc813b 0x2ce1a084f28153 0x103411f83290835) (w 0x2fe0db83b88173 0x672060c2710b69 0x2e2062c0e902e2 0x8bc006403b8076)) (q (w 0xe9c034808f03aa 0x8f40e784290542 0x1fc07680e70b86 0x4340d9810b09de) (w 0x80c1ec40698076 0x3a034c06904b6 0x165c03b84590652 0x8fc11e80690122)))) (q (q (q (w 0x50a034c03b0b86 0x43403f80690036 0x21a00dc03b047a 0x100c262406984d6) (w 0x8f4294803b0036 0xee193809e8037 0x1de1b0830f0465 0xa4a043c1750321)) (q (w 0x145a016c2d1005a 0x1352047c0bd063a 0xdfc228406180c2 0x13c03a81d6813f) (w 0xce414f407582aa 0x2f600084248173 0x872069c2730165 0x93c14540dd84b2))) (q (q (w 0x96403040e784d6 0x3a608e82fc80c3 0x3b60d883fb0369 0x3e0078471075d) (w 0x179206ec24301b9 0xc5c1ab8359031e 0x3d62d782ed0586 0x11da07ec05f0251)) (q (w 0x40624e83190482 0x107a024c1d10091 0x90418c41018202 0x43612a85b28213) (w 0x14a408680e70945 0x156c227411788ee 0x11dc11b8116824b 0x4191849e822f))))))))) (q (q (q (q (q (q (q (q (w 0x40608081170906 0x37208bc11901bd 0x5c2b040dd80b6 0x3742cb8095042e) (w 0x93c098401784b2 0x4e009842281bb 0x192093c10b01e5 0x80c09840038006)) (q (w 0xa2c148826b03fe 0x4c609e840c80cb 0x4a09ac2cd0819 0x4c4212834f0482) (w 0x49a009c40d026a 0x564186830b01fe 0x2f605e816481ff 0x194294810d01b9))) (q (q (w 0x4440b14065846e 0x12206ec2d70756 0xc9c2114049868a 0xb4401681b8824f) (w 0x7cc25683b28263 0x3e4081413583ee 0x9fc05940f98682 0xafc02440b385e6)) (q (w 0xe00480028093 0xdcc20c810b09e5 0xb2c2ee400986a2 0x2cc139829b000a) (w 0x11d423b800108d6 0x412002c38106fe 0xf7207bc15901ee 0xd6a027c3cd009e)))) (q (q (q (w 0xdec23b4103841e 0x42e10684f8820b 0x4de1e5817b0799 0x4e6239817b08fd) (w 0x4f6127825508f9 0x526127825505c9 0x16b20a5c2570535 0x18c047415184be)) (q (w 0x23e13f813480c7 0x3fa078c25f01e1 0xdec1eb40ff81ee 0xd5c018413587aa) (w 0x45e05b81168063 0x11b20aac18508a9 0xaa0acc47902f6 0x8c2015c34104e6))) (q (q (w 0x423d415b858e 0x596000841c82c3 0xa3a0b4c2430a69 0x13423a408f811e) (w 0x10740848481083a 0xb2408b404d899a 0x426194855d085a 0x5a425982b50a69)) (q (w 0x134193849a822f 0xd5c13e837282d3 0x6d403f816282d7 0x93c25e407f81c6) (w 0x45c04a40e38412 0x134121849b083a 0x5a423a411780be 0x175208bc11702c7))))) (q (q (q (q (w 0xc9401d842d046a 0x10bc009842b0646 0x10ac03281268077 0x10ac01d80bd0026) (w 0x46406240138026 0x19619284788077 0x7fc1ba80f70611 0x96c2be827505e6)) (q (w 0x57c16d853904a2 0x4a032c06506a2 0xc8c24040bd8276 0x9b4145406580ca) (w 0x49e19c8012818b 0xca400985c30829 0xdfc1bd84450902 0x4a032c0650906))) (q (q (w 0x133c2bb413b82e2 0x42205cc3390172 0x32c05c41098002 0x140c0e6849301a2) (w 0x54c03881090186 0x119c000811707aa 0x33405c40c38002 0x424061843d018e)) (q (w 0x8dc07340b98002 0x31e07d80128187 0xee0b8803b0369 0xdec065c32708ed) (w 0x39e1e8801281a3 0x8e0128023027d 0x12040b180b90839 0x3ee00080648173)))) (q (q (q (w 0x32084c00108f1 0x5ec1ee41038206 0xdf4026413f87b6 0x5ec196816882e3) (w 0x4a6094801282d3 0x1642084c1090915 0x2c010417580e2 0x129a081c1030043)) (q (w 0xcbc026417d829a 0x5be0b780128303 0x1020c5c1e3082d 0x1060c584130b76) (w 0x10411d809d0a5d 0x852020c18b0826 0x9d409e409d838a 0x5920c5c28f0522))) (q (q (w 0x106c11b84150646 0x31423e41658082 0x4340c581ff027a 0x104a062c41f02ca) (w 0x10420d813d864e 0x540d840c5818a 0x18400940158366 0x14a40cb847c80c3)) (q (w 0x62e10184e482cb 0xdec20e806902c9 0x596020841b018a 0x4f20c7c24b0955) (w 0x10420d8165046e 0x3161bd80c4827b 0x1074000813d0829 0x106020841b018a)))))) (q (q (q (q (q (w 0x31617a85c706e1 0x4a02cc0590025 0x69c0b541218242 0x2c60588012827b) (w 0x4a095c12b0025 0x17c009416582da 0x4b6096801280bf 0x4a097c12f0025)) (q (w 0x15c009405580aa 0x17602e801280af 0x4a05ac0b50025 0x47c009411d823a) (w 0x59e0b38012823f 0x4a05bc0b70025 0x13dc00940bb8176 0x65e2a1801282db))) (q (q (w 0x4a0ccc4050025 0xa64009419d863a 0x6be0d780128363 0x4a0dac5d90025) (w 0xad400941cb8556 0x71e0e38012839f 0x4a0e8c4990025 0x14ec00941d588e2)) (q (w 0x5e60bc801283af 0x4a022c0450025 0x18c009406780ce 0x1ee03d801280c7) (w 0x4a00cc1230031 0x3a400940fd81fa 0x7662cc801281d3 0x4a001c1230005)))) (q (q (q (w 0x38c009403d807a 0x45e08b801281c7 0x4a01dc03b0025 0x19423f40138172) (w 0x1ae03584728173 0xfa2091c14108fd 0x12020a0c1130792 0x44e20a832f0226)) (q (w 0x5d40c680a102f9 0xf74027811307d2 0x1fa027c4c7010a 0x11aa017c08b005e) (w 0xe0c01780530482 0x5d41a784b50736 0x374166811907d2 0x131c0a6804f082a))) (q (q (w 0xf740a08414805f 0xcc241404f81e2 0xce28e846b009e 0x13e017859d08f1) (w 0x1fe1ac811f0641 0x22e08f81670259 0x27611b82070139 0x110200bc243002d)) (q (w 0x150421e40bf817e 0xd5c13d836e81bb 0x16f41dc41138682 0x4aa096c5a5034a) (w 0x9cc0474141862a 0x5404383aa811f 0x21e0a0834c802b 0x4920a0c0650119))))) (q (q (q (q (w 0x82401041258456 0x15c09540218416 0x59e0d1819880af 0x40a0bac00108fd) (w 0xa5403f850904b6 0x71c17681ab0012 0x15e406981b1035e 0x19203fc2730682)) (q (w 0x34e0bd808d02f6 0x5d2019c02f0065 0x95c056410381f6 0x90411b8174815b) (w 0x2b411b80fb015a 0x4dc26683d2815b 0x23207dc329015a 0xca407d801b0002))) (q (q (w 0x3ec000804e81f7 0x802027c0ad0272 0x28c1f083c304be 0xfb209bc4a90142) (w 0x127409b817d802a 0x9c4266847301f2 0x13e07d80ad009e 0x56407cc4cd0911)) (q (w 0x84a027c0ad009e 0x14c1cb83a5031e 0x15a40c2856f0382 0x9c40be8137093a) (w 0x2b409c847308ca 0x13e02780fb029a 0xce0bd84cd0065 0x6141a88275037d)))) (q (q (q (w 0x2b415d807308ee 0x3c4235813f01f6 0x13c0568033099a 0x541f3405381f6) (w 0x2b4027803300a6 0x173200ac32901f6 0x11fc04683cd005e 0xb92017c0010082)) (q (w 0xf0c0ca815104d6 0x12a405080a307c2 0x6c1e98473002a 0x51c2b44033805e) (w 0xcc0be404f84e6 0x20404d804f093a 0x1da019c02f002a 0xb840c9830903f2))) (q (q (w 0xb9400180190342 0x1a42a881770222 0x81c11b812d0096 0x540408033034a) (w 0xbc266802f0036 0x17c04b40038652 0xc00d80d303ae 0xe001803a802b)) (q (w 0x11aa00cc0b5025d 0x5640f180010662 0x102017c10303c6 0x74402040338592) (w 0x12e06780408077 0x13e13980f50081 0x19a029c23d0285 0xbc008846b066a))))))) (q (q (q (q (q (q (w 0xab421a40118082 0x4405c40678006 0x1de161804080e7 0x102040c0e50081) (w 0x14c02040198032 0x45a029c14100ba 0x116400d808d86f6 0x6e11e81cb099a)) (q (w 0x3e11e81cb001d 0x72c007801b08a1 0x2c4020400f847a 0x504029800e8037) (w 0x24c01b8040801f 0x14e05b8040806f 0xda049c4c50081 0x504007807d047a))) (q (q (w 0x154090812a801f 0x7600e8040806f 0x11ca014c0290081 0x15610f80d10246) (w 0x4bc076811f0251 0x25e082847280fb 0x21a04dc145001d 0x21e287824501b2)) (q (w 0xffc04181cf012d 0x25e0b2821f01aa 0x152051c5c5024d 0x3c10f8083039e) (w 0x6cc0c8813b022e 0x24404b80a301b6 0x5940078597012a 0x21c04d813b022e)))) (q (q (q (w 0x152041c07d0082 0x45c00780830486 0x104043807d0276 0x156073804103aa) (w 0x39c21980150119 0x5602a805f064e 0x17c00a80bd0195 0x2bc020401580aa)) (q (w 0x20e18c804080fb 0x3c03e81450991 0x102007c01500aa 0x13ac0204015859a) (w 0x5e02d801680ab 0xf4a02dc0e10081 0x102043c3ed014a 0x4220408d819a))) (q (q (w 0x24405f84528123 0x25604f84108123 0x25e048833507f1 0x11040f284cd0151) (w 0x26e04881e103ba 0x4f2051c0010021 0xd7c0b340ad8686 0x2c608a8040815f)) (q (w 0x10205ac1190081 0x43c02040b78236 0xe601c80408173 0x10205fc0c90081) (w 0x1fc04a404181be 0x79405480970006 0x24422081dd03c2 0x27a03fc09b08b2))))) (q (q (q (q (w 0x6f403f843101d2 0x116422080970376 0x39c20840918136 0x25c03f84310122) (w 0xb6c019829c80ff 0x11040db81bd00fe 0x20a048c32f00ff 0x5a41fc80838482)) (q (w 0x1334229409588b2 0x114204ac459012a 0xe041bd8411017a 0x1fe04a809100fe) (w 0x3ca048c0ad0249 0xa9204ac0b10172 0xf5204bc2dd0386 0x17400c409b8002))) (q (q (w 0x176029816c8033 0xd840cc81eb0189 0xfe1a882e1007e 0x94079801b0101) (w 0x6c0204025817e 0x2c006807e8037 0x96c1288007800e 0xd0405980090017)) (q (w 0x26000806504e6 0xa742dc8193003d 0x57c0ae8317012a 0x3601982db0996) (w 0x261bf80090195 0x110c00182ad0865 0x2600483270007 0x14c05782bd0b71)))) (q (q (q (w 0x4340e4401f8066 0x95c103855f038a 0x2411b80690772 0xc32004c00100ca) (w 0x27e01982df0162 0x1132002c3270009 0x240028443065a 0x9cc015822c8153)) (q (w 0x81c11b808f0682 0xae0548009024a 0x241c08329022d 0x2b6191844c811f) (w 0xf12047c08f0012 0x108405583ef02e6 0x8941d68385071e 0x1940e6812500e2))) (q (q (w 0x241c084930056 0x1bc25840af82ae 0x712058c157077a 0x69c07782a30506) (w 0x24600481250122 0xd404f82050789 0xb7c04883ef0162 0x2a4092839f0176)) (q (w 0x124c0158065039a 0xd619480090702 0x10e411281550b61 0x1c4057824f04aa) (w 0x1940e680a9024a 0x241c084930056 0xd42ae409182ae 0xe040048091087a)))))) (q (q (q (q (q (w 0xca402e855c806b 0x294037819b008e 0xd4133827907de 0x7340ab8091087a) (w 0xe0424984670136 0x1940478009024a 0xae00480ad0056 0xafc024845b0871)) (q (w 0x7cc08383a8806b 0xb4414980350372 0x16bc01882bf005a 0x9a016c2ed06ea) (w 0x80c144823700ee 0xbb4018843904aa 0x16bc18b8005067e 0x24092802b0702))) (q (q (w 0x1403b8264800b 0x4940158381005a 0x4c42ae40058012 0xac002827504e6) (w 0x240568009024a 0x14da013c055000b 0x94020402b8012 0x9c0cb8146804b)) (q (w 0x1a016c0050652 0xdec233403583fe 0x126016800908d2 0x1a02ac0090269) (w 0x93c003405d821a 0x1be00480dc80cb 0x86410b80c100c9 0x2240538047078a)))) (q (q (q (w 0xf8c03680a1094a 0x81c11b806107de 0x124004801300f6 0xb4007805502a6) (w 0xc8c0138185000a 0xb403783290056 0x14a4061805c8013 0x39c0044027846e)) (q (w 0x1fa002c0050652 0x2e401280810072 0xcc02c81790116 0x1a004c053006e) (w 0x1a012c5b102d6 0xae059803f0226 0x3aa016c33f0b11 0xde41df802d012a))) (q (q (w 0x1dc176833f04f2 0x25400d402d8062 0x12c2f1819f05a6 0x11ca00dc077023a) (w 0xde19a84cd004e 0x62c034855f000d 0x9ac138809c8073 0x126197849a808f)) (q (w 0x8dc12b80470071 0xa619d80288073 0x11e024803702e9 0x12602380370145) (w 0xa025c07d0795 0x28c026400383c6 0x11a02ac037008e 0xdc23580598106))))) (q (q (q (q (w 0xc026405d866a 0xe19a832f008e 0x1860af83170b71 0x1961a582570975) (w 0x584006807504a5 0xdc01782db00ca 0xc02380150582 0x11c0c0805d00e2)) (q (w 0x163c1be8468801b 0xc02380150482 0x36006805508be 0x10fc001804902e1) (w 0x11c12080150b1e 0x540e9800d0866 0x12a001c335008e 0xcd4001804700b2))) (q (q (w 0x19c2224003800a 0x80c01a400d8902 0x36000800c806b 0x1424d82390051) (w 0xcc03040298072 0x5d201bc00300a6 0xe6002849b0052 0xa40514047809a)) (q (w 0x10ea014c0470072 0x7640c14039829e 0x2600180330012 0x22023c00507a5) (w 0xd7400781b5023e 0x14c0ce812f0052 0x26023800300be 0x11fa007c12100ad)))) (q (q (q (w 0x3a023c005004e 0x1254020400f8006 0xcc05a80630102 0x112c0018053001e) (w 0x2640ec80f28093 0x8417283110b92 0x16c401281a90292 0x61c24e83ed00f2)) (q (w 0x8600181850312 0xbcc03c81490b59 0x8141be830b093a 0xe2405583c3016e) (w 0x1c423280290266 0x25c0108009008e 0xc002803300a6 0x122010c0050092))) (q (q (w 0x240108153029e 0x16c07b80228013 0x1164019808d0082 0x14c01d800f007a) (w 0x14004843b023a 0x9042dd80098006 0x7fc00f40098012 0x2e00180370016)) (q (w 0x31a007c003032d 0xc0d740218006 0x9600180bc8047 0x112014c003038d) (w 0xc07e403b8006 0x4e0018012807b 0x17a020c00301c5 0xc0b740458006)))))))) (q (q (q (q (q (w 0x126001807a808f 0xfa025c00300a5 0xc00c403f8006 0x7e001801e8033) (w 0x6a015c0030055 0xec2ce40038006 0x52c0ff801e8037 0x7e0048475006e)) (q (w 0x56c00580050935 0xde19684728017 0x2c0ad8009000a 0x1cc0bd801e8017) (w 0x6a00fc00902c6 0xdc019804b0012 0x2c002801f0012 0x2e026849a8013))) (q (q (w 0x126a00dc0010899 0xc7c2c140138026 0xce0048108803f 0x2423c800501f1) (w 0xee0028488806f 0xce01b821f0065 0x1f41e7404b86fa 0x11c04940538012)) (q (w 0x20c236805107be 0x12c223804907d6 0x14244803700a6 0x3c17440478012) (w 0x9a40c6836b05d6 0x2d40bf83eb0782 0x1c422383b10092 0xf3c0e98437029e)))) (q (q (q (w 0x11c03e801508c2 0x1424482c1090a 0x24019835d006e 0x9c1988472801f) (w 0x56002800f099a 0x2c00a801108fd 0xcac0074011800a 0x6a008c011002b)) (q (w 0x3610f800d0026 0x141be80010015 0xbc026400b8022 0xe2009c009043e) (w 0x54006401b82ae 0x4a005c0110016 0x44007800b0656 0x36004803a8017))) (q (q (w 0x2401e8019003d 0x1c014810a801f 0x35c059803f06da 0xa540d683410056) (w 0x11fc24d849d054e 0x127401180090016 0x2c002847f0936 0xcac002849b0002)) (q (w 0x14641d04007801a 0x1dc1768031006a 0x13c248400d8012 0x1423f849d000e) (w 0x3fc00740118016 0x1dc176803506e2 0x1041218045067e 0xf4c00b80450042))))) (q (q (q (w 0x1c248849d035a 0x10a007c00b000a 0xfb40438229030e 0x1dc176802d016e) (w 0x21400d8001001a 0x124421d849d001e 0x2c0028011000e 0x4198806a8003)) (q (w 0x2400380050912 0x127400184908003 0x2c0038001000a 0xe00581008003) (w 0x120a003c001003a 0x7400584cd02d2 0x600080070013 0x1e00580050939))) (w 0x400280250895 0xc00e8001800e 0xc00480008007 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2722820 : (runProg 5 (evenMask 217) (s2722820,get4 s2722820 0) p2722820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h64 h80 h81 h92 h100 h112 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z2046 112),Z4001,(R (R u1 Z18 1) u5 5)⟩,⟨Z555,Z2427,Z4131,Z555⟩,⟨Z1129,(R u120 Z2889 120),Z1129,Z1129⟩,⟨Z1547,(R u64 Z3277 64),Z1547,Z1547⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R Z2191 u41 41) u44 44) u59 59),Z4037,(R u1 Z100 1)⟩,⟨Z778,(R Z2591 u122 122),Z778,Z778⟩,⟨(R u121 Z1271 121),(R (R u121 Z2945 121) u122 122),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1595,Z3656,Z1595,Z1595⟩⟩,⟨⟨(R Z404 u80 80),(R u112 Z2261 112),Z4066,(R Z404 u80 80)⟩,⟨(R Z934 u81 81),(R u120 Z2678 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1389 u92 92),(R u121 Z3037 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z1726,Z3885,Z1726,Z1726⟩⟩,⟨⟨Z504,Z2372,(R Z4106 u100 100),Z504⟩,⟨(R Z1039 u92 92),(R u120 Z2793 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1527,(R (R Z3205 u122 122) u128 128),Z1527,Z1527⟩,⟨(R u101 Z1894 101),Z3958,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2096 121),Z4013,(R u65 Z25 65)⟩,⟨(R Z588 u44 44),(R (R u112 Z2482 112) u128 128),Z4145,(R Z588 u44 44)⟩,⟨(R u85 Z1168 85),(R (R u120 Z2909 120) u128 128),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1560,Z3432,Z1560,Z1560⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z2196 u41 41) u59 59),Z4045,(R u65 Z128 65)⟩,⟨Z789,(R (R Z2615 u49 49) u59 59),Z789,Z789⟩,⟨(R (R Z1337 u92 92) u122 122),(R u58 (R u57 Z2950 57) 58),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1599,Z3721,Z1599,Z1599⟩⟩,⟨⟨Z460,Z2325,Z4074,Z460⟩,⟨Z968,(R u120 Z2686 120),Z968,Z968⟩,⟨Z1393,(R (R Z3099 u122 122) u128 128),Z1393,Z1393⟩,⟨(R Z1761 u100 100),Z3924,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩,⟨⟨Z510,Z2401,(R Z4113 u100 100),Z510⟩,⟨(R u85 Z1062 85),Z2804,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1533,(R u64 Z3219 64),Z1533,Z1533⟩,⟨(R u101 Z1932 101),Z3971,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2117,(R Z4021 u20 20),(R u65 Z62 65)⟩,⟨(R (R Z614 u80 80) u92 92),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4151,(R (R Z614 u80 80) u92 92)⟩,⟨(R u120 Z1217 120),(R u121 Z2936 121),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1582,Z3467,Z1582,Z1582⟩⟩,⟨⟨Z150,Z2219,Z4052,Z150⟩,⟨Z920,Z2642,Z920,Z920⟩,⟨(R (R Z1363 u25 25) u59 59),(R u58 (R u57 Z2954 57) 58),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z3763,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩⟩,⟨⟨Z472,(R u112 Z2358 112),Z4082,Z472⟩,⟨Z972,(R u101 (R u85 Z2736 85) 101),Z972,Z972⟩,⟨Z1401,(R u121 Z3132 121),Z1401,Z1401⟩,⟨Z1808,Z3935,Z1808,Z1808⟩⟩,⟨⟨Z522,(R u112 Z2413 112),Z4119,Z522⟩,⟨(R u85 Z1073 85),(R u120 Z2839 120),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1539,(R Z3259 u128 128),Z1539,Z1539⟩,⟨(R u101 Z1937 101),(R Z3981 u20 20),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2167 u122 122),(R Z4029 u20 20),(R u65 Z68 65)⟩,⟨Z660,(R Z2564 u49 49),Z4161,Z660⟩,⟨(R u120 Z1226 120),(R u121 Z2940 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1587,Z3577,Z1587,Z1587⟩⟩,⟨⟨Z181,Z2252,Z4060,Z181⟩,⟨Z925,Z2650,Z925,Z925⟩,⟨(R (R Z1367 u25 25) u59 59),(R u121 Z3027 121),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3792,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z497,(R u112 Z2368 112),Z4098,Z497⟩,⟨Z1031,Z2753,Z1031,Z1031⟩,⟨(R u85 Z1475 85),(R u121 Z3144 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z1843 u44 44),Z3941,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨Z544,(R u112 Z2418 112),Z4125,Z544⟩,⟨(R u85 Z1106 85),Z2850,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1543,Z3263,Z1543,Z1543⟩,⟨(R u101 Z1996 101),Z3990,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 (R u112 Z2051 112) 120),Z4003,(R u65 Z19 65)⟩,⟨Z564,Z2428,Z4132,Z564⟩,⟨(R u85 Z1156 85),(R u120 Z2897 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1550,Z3325,Z1550,Z1550⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z2193 u41 41) u44 44) u59 59),Z4039,(R u65 Z116 65)⟩,⟨Z782,(R Z2592 u122 122),Z782,Z782⟩,⟨Z1288,(R u58 (R u57 Z2947 57) 58),Z1288,Z1288⟩,⟨Z1596,Z3707,Z1596,Z1596⟩⟩,⟨⟨(R u65 Z434 65),(R u112 Z2262 112),Z4068,(R u65 Z434 65)⟩,⟨Z936,(R u120 Z2680 120),Z936,Z936⟩,⟨(R Z1390 u92 92),(R u121 Z3038 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z1755,Z3915,Z1755,Z1755⟩⟩,⟨⟨Z505,Z2374,(R Z4109 u100 100),Z505⟩,⟨(R Z1040 u92 92),(R u120 Z2794 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1529,(R (R Z3206 u122 122) u128 128),Z1529,Z1529⟩,⟨(R u101 Z1896 101),Z3959,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2100 121),Z4015,(R u65 Z27 65)⟩,⟨(R Z589 u44 44),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z4146,(R Z589 u44 44)⟩,⟨(R u85 Z1170 85),(R (R u120 Z2910 120) u128 128),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1563,Z3436,Z1563,Z1563⟩⟩,⟨⟨(R u65 Z129 65),Z2201,Z4047,(R u65 Z129 65)⟩,⟨Z794,(R (R Z2618 u49 49) u59 59),Z794,Z794⟩,⟨(R (R Z1338 u92 92) u122 122),(R u58 (R u57 Z2951 57) 58),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z1600,Z3722,Z1600,Z1600⟩⟩,⟨⟨Z462,Z2329,Z4076,Z462⟩,⟨Z969,Z2688,Z969,Z969⟩,⟨Z1395,(R (R (R Z3100 u92 92) u122 122) u128 128),Z1395,Z1395⟩,⟨Z1765,Z3929,Z1765,Z1765⟩⟩,⟨⟨Z512,(R u112 Z2409 112),Z4114,Z512⟩,⟨(R u85 Z1064 85),Z2806,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1536,(R (R Z3237 u59 59) u61 61),Z1536,Z1536⟩,⟨(R u101 Z1933 101),Z3973,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2139 u41 41) u44 44),(R Z4023 u20 20),(R u65 Z63 65)⟩,⟨(R (R Z616 u80 80) u92 92),(R u121 Z2516 121),Z4152,(R (R Z616 u80 80) u92 92)⟩,⟨Z1219,(R u121 Z2937 121),Z1219,Z1219⟩,⟨Z1583,Z3505,Z1583,Z1583⟩⟩,⟨⟨Z156,Z2220,Z4054,Z156⟩,⟨Z922,Z2643,Z922,Z922⟩,⟨(R (R Z1364 u25 25) u59 59),(R u58 (R u57 Z2955 57) 58),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z3776,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩⟩,⟨⟨Z475,Z2361,Z4084,Z475⟩,⟨Z1022,(R u101 (R u85 Z2742 85) 101),Z1022,Z1022⟩,⟨Z1404,(R u121 Z3137 121),Z1404,Z1404⟩,⟨(R Z1813 u100 100),Z3937,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨Z531,(R u112 Z2414 112),Z4121,Z531⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2840 120),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1540,(R Z3260 u128 128),Z1540,Z1540⟩,⟨(R u101 Z1985 101),Z3983,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2168 u122 122),(R Z4031 u20 20),(R u65 Z69 65)⟩,⟨(R Z665 u69 69),Z2579,Z4165,(R Z665 u69 69)⟩,⟨(R u120 Z1227 120),(R u121 Z2941 121),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1588,Z3578,Z1588,Z1588⟩⟩,⟨⟨(R Z298 u69 69),(R u112 Z2255 112),Z4062,(R Z298 u69 69)⟩,⟨Z927,Z2655,Z927,Z927⟩,⟨Z1384,(R u121 Z3028 121),Z1384,Z1384⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3830,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z498,(R u112 Z2369 112),Z4100,Z498⟩,⟨Z1034,(R u120 Z2790 120),Z1034,Z1034⟩,⟨(R u85 Z1481 85),(R u121 Z3150 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1889 101),Z3950,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z546,Z2420,Z4126,Z546⟩,⟨(R u85 Z1107 85),Z2858,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1544,(R u64 Z3265 64),Z1544,Z1544⟩,⟨(R u101 Z1998 101),(R Z3993 u100 100),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R u112 Z2057 112) 120),Z4006,(R u65 Z21 65)⟩,⟨Z565,Z2434,Z4141,Z565⟩,⟨(R u85 Z1157 85),(R (R u120 Z2906 120) u128 128),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1553,Z3339,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z2194 u41 41) u44 44) u59 59),Z4040,(R u65 Z117 65)⟩,⟨Z783,(R Z2593 u122 122),Z783,Z783⟩,⟨Z1331,(R u58 (R u57 Z2948 57) 58),Z1331,Z1331⟩,⟨Z1597,Z3708,Z1597,Z1597⟩⟩,⟨⟨(R u65 Z441 65),(R u112 Z2268 112),Z4069,(R u65 Z441 65)⟩,⟨(R Z957 u20 20),Z2682,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1391 u92 92),(R u121 Z3039 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1758,Z3916,Z1758,Z1758⟩⟩,⟨⟨Z506,Z2375,(R Z4111 u100 100),Z506⟩,⟨(R Z1041 u92 92),(R u120 Z2795 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1530,(R (R Z3207 u122 122) u128 128),Z1530,Z1530⟩,⟨(R u101 Z1898 101),Z3961,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2102 121),(R Z4017 u20 20),(R u65 Z32 65)⟩,⟨(R Z590 u44 44),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z4147,(R Z590 u44 44)⟩,⟨Z1213,(R (R u120 Z2911 120) u128 128),Z1213,Z1213⟩,⟨Z1572,Z3437,Z1572,Z1572⟩⟩,⟨⟨(R u65 Z130 65),Z2217,Z4048,(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2626,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1339 u122 122),(R u58 (R u57 Z2952 57) 58),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1606,Z3724,Z1606,Z1606⟩⟩,⟨⟨Z470,Z2348,Z4077,Z470⟩,⟨Z970,(R u120 Z2691 120),Z970,Z970⟩,⟨Z1397,(R (R (R Z3101 u92 92) u122 122) u128 128),Z1397,Z1397⟩,⟨Z1773,Z3930,Z1773,Z1773⟩⟩,⟨⟨Z518,(R u112 Z2411 112),Z4116,Z518⟩,⟨(R u85 Z1066 85),(R u120 Z2837 120),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1537,Z3257,Z1537,Z1537⟩,⟨(R u101 Z1934 101),Z3978,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2164 u122 122),(R Z4024 u20 20),(R u65 Z64 65)⟩,⟨(R (R Z617 u80 80) u92 92),(R Z2537 u81 81),Z4157,(R (R Z617 u80 80) u92 92)⟩,⟨(R u120 Z1221 120),(R u121 Z2938 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1584,Z3572,Z1584,Z1584⟩⟩,⟨⟨Z159,Z2221,Z4055,Z159⟩,⟨Z923,Z2645,Z923,Z923⟩,⟨(R (R Z1365 u25 25) u59 59),(R u58 (R u57 Z2956 57) 58),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z3789,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩⟩,⟨⟨Z488,(R u112 Z2366 112),Z4088,Z488⟩,⟨Z1027,(R u101 (R u85 Z2745 85) 101),Z1027,Z1027⟩,⟨Z1406,(R u121 Z3138 121),Z1406,Z1406⟩,⟨(R Z1814 u100 100),Z3938,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z541,(R u112 Z2416 112),Z4122,Z541⟩,⟨(R u85 Z1103 85),(R u120 Z2841 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1541,(R Z3261 u128 128),Z1541,Z1541⟩,⟨(R u101 Z1986 101),Z3985,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2169 u122 122),(R Z4032 u20 20),(R u65 Z70 65)⟩,⟨(R Z719 u80 80),(R Z2588 u122 122),Z4166,(R Z719 u80 80)⟩,⟨(R u121 Z1265 121),(R u121 Z2943 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1591,Z3579,Z1591,Z1591⟩⟩,⟨⟨Z300,(R u112 Z2256 112),Z4063,Z300⟩,⟨Z929,Z2661,Z929,Z929⟩,⟨Z1387,(R u121 Z3029 121),Z1387,Z1387⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3875,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z499,(R u112 Z2370 112),Z4102,Z499⟩,⟨(R Z1036 u92 92),(R u120 Z2791 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u85 Z1482 85),Z3158,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z1890 101),Z3951,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z547,Z2424,Z4128,Z547⟩,⟨(R u85 Z1109 85),(R u120 Z2886 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1545,(R u64 Z3268 64),Z1545,Z1545⟩,⟨Z2011,Z3995,Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2093 121),Z4011,(R u65 Z23 65)⟩,⟨(R Z587 u44 44),(R u112 Z2466 112),Z4143,(R Z587 u44 44)⟩,⟨(R u85 Z1166 85),(R (R u120 Z2907 120) u128 128),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1559,Z3341,Z1559,Z1559⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z2195 u44 44) u59 59),Z4042,(R u65 Z118 65)⟩,⟨Z788,Z2594,Z788,Z788⟩,⟨(R (R Z1336 u92 92) u122 122),(R u58 (R u57 Z2949 57) 58),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1598,Z3716,Z1598,Z1598⟩⟩,⟨⟨Z459,(R u101 Z2317 101),Z4071,Z459⟩,⟨Z967,(R u120 Z2684 120),Z967,Z967⟩,⟨(R Z1392 u92 92),(R u121 Z3040 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z1760 u100 100),Z3920,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩,⟨⟨Z507,Z2382,(R Z4112 u100 100),Z507⟩,⟨(R u85 Z1060 85),Z2797,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1532,(R (R Z3210 u122 122) u128 128),Z1532,Z1532⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3970,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u121 Z2109 121),(R Z4019 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z593,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z4149,Z593⟩,⟨(R u120 Z1215 120),(R u121 Z2935 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1580,Z3439,Z1580,Z1580⟩⟩,⟨⟨Z141,Z2218,Z4049,Z141⟩,⟨(R u21 (R u1 Z842 1) 21),Z2641,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u58 (R u57 Z2953 57) 58),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z1654 u92 92) u128 128),Z3756,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨Z471,(R u112 Z2356 112),Z4078,Z471⟩,⟨Z971,(R Z2697 u100 100),Z971,Z971⟩,⟨Z1400,(R (R (R Z3104 u92 92) u122 122) u128 128),Z1400,Z1400⟩,⟨Z1774,Z3932,Z1774,Z1774⟩⟩,⟨⟨Z519,(R u112 Z2412 112),Z4117,Z519⟩,⟨(R u85 Z1068 85),(R u120 Z2838 120),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1538,(R Z3258 u128 128),Z1538,Z1538⟩,⟨(R u101 Z1936 101),Z3979,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2166 u122 122),(R Z4026 u20 20),(R u65 Z65 65)⟩,⟨Z648,Z2541,Z4159,Z648⟩,⟨(R u120 Z1223 120),(R u121 Z2939 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1586,Z3574,Z1586,Z1586⟩⟩,⟨⟨Z175,(R u112 Z2250 112),Z4057,Z175⟩,⟨Z924,Z2647,Z924,Z924⟩,⟨(R Z1366 u59 59),(R u121 Z3026 121),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3791,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z495,(R u112 Z2367 112),Z4097,Z495⟩,⟨Z1028,(R u101 (R u85 Z2746 85) 101),Z1028,Z1028⟩,⟨Z1413,(R u121 Z3143 121),Z1413,Z1413⟩,⟨(R Z1839 u44 44),Z3939,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z542,(R u112 Z2417 112),Z4123,Z542⟩,⟨(R u85 Z1104 85),(R u120 Z2842 120),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1542,(R Z3262 u128 128),Z1542,Z1542⟩,⟨(R u101 Z1987 101),Z3987,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2170,(R Z4033 u20 20),(R u65 Z71 65)⟩,⟨Z749,(R Z2589 u122 122),Z4167,Z749⟩,⟨(R u121 Z1268 121),(R u121 Z2944 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1592,Z3620,Z1592,Z1592⟩⟩,⟨⟨(R Z403 u80 80),Z2259,Z4064,(R Z403 u80 80)⟩,⟨(R Z932 u81 81),(R u120 Z2674 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1388 u92 92),(R u121 Z3036 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1712,Z3881,Z1712,Z1712⟩⟩,⟨⟨Z501,(R u112 Z2371 112),(R Z4103 u100 100),Z501⟩,⟨(R Z1037 u92 92),(R u120 Z2792 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u85 Z1488 85),Z3204,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z1891 101),Z3953,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z550,Z2425,Z4130,Z550⟩,⟨(R u85 Z1111 85),(R u120 Z2888 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1546,(R u64 Z3271 64),Z1546,Z1546⟩,⟨(R u120 (R u112 Z2045 112) 120),Z3997,(R u120 (R u112 Z2045 112) 120),(R u120 (R u112 Z2045 112) 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2722820 ok2722820)
