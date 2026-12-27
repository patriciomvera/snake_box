import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2298295 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 126457663250566) (lf 3539325) (lf 9518817198302440767492)) (node (lf 47830433718279) (lf 53332690034775) (lf 136350717116456) (lf 47830433718279)) (node (lf 1368103) (lf 16175194343) (lf 1368103) (lf 1368103)) (node (lf 136901614280873) (lf 3383707) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 13355786375) (lf 14832771277) (lf 10200989720) (lf 13355786375)) (node (lf 88521223348365) (lf 59930162274341) (lf 15435874358) (lf 88521223348365)) (node (lf 101716705222821) (lf 843831) (lf 101716705222821) (lf 101716705222821)) (node (lf 68723570745373) (lf 3244331) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 110512261111941) (lf 16040714383) (lf 123155772080156) (lf 110512261111941)) (node (lf 53330676293663) (lf 127558852591782) (lf 13422477384) (lf 53330676293663)) (node (lf 3288719399) (lf 140754468700348) (lf 3288719399) (lf 3288719399)) (node (lf 12953575611) (lf 3424585) (lf 12953575611) (lf 12953575611))) (node (node (lf 29139004497941) (lf 1810581) (lf 1335382) (lf 29139004497941)) (node (lf 8265006124671490523280) (lf 136904835899561) (lf 131956697071716) (lf 8265006124671490523280)) (node (lf 8855234388183685070992) (lf 141304224751857) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 125907840344261) (lf 3424613) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 10872733828) (lf 12101532530700077006856) (lf 86871082516496) (lf 10872733828)) (node (lf 1261025489527685140) (lf 14966972575) (lf 12080300084) (lf 1261025489527685140)) (node (lf 88859811120685952352403462) (lf 16040911055) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 136901614182553) (lf 3424537) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 22541666164743) (lf 13758931085) (lf 123155503644696) (lf 22541666164743)) (node (lf 8117414155484147122316) (lf 130307766132933) (lf 16643981366) (lf 8117414155484147122316)) (node (lf 1433773) (lf 140754200363192) (lf 1433773) (lf 1433773)) (node (lf 139101174472885) (lf 3424565) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 112711552966797) (lf 62128917192777) (lf 105563719991326) (lf 112711552966797)) (node (lf 53330676293661) (lf 62129454227497) (lf 136352864600136) (lf 53330676293661)) (node (lf 16040583343) (lf 17181819070) (lf 16040583343) (lf 16040583343)) (node (lf 864796144299262110) (lf 3244363) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 99516071190661) (lf 1810525) (lf 15436374118) (lf 99516071190661)) (node (lf 1368227) (lf 1941739) (lf 1368227) (lf 1368227)) (node (lf 169328817643540) (lf 141303956250849) (lf 169328817643540) (lf 169328817643540)) (node (lf 125907571875973) (lf 3285391) (lf 125907571875973) (lf 125907571875973)))) (node (node (node (lf 11074117765) (lf 1044945627757707400) (lf 109960827043856) (lf 11074117765)) (node (lf 101715631349909) (lf 1585320401457250336) (lf 136351522422836) (lf 101715631349909)) (node (lf 783718705347707014) (lf 13577312605488510795824) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 68723839311931) (lf 3359007) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 22541666230281) (lf 7449731087) (lf 136349643374616) (lf 22541666230281)) (node (lf 105014166282395) (lf 129757943210148) (lf 12885606464) (lf 105014166282395)) (node (lf 1925295) (lf 208915598770268) (lf 1925295) (lf 1925295)) (node (lf 139100905971869) (lf 3375425) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 7674566190327676371080) (lf 123709085573265) (lf 131951999451166) (lf 7674566190327676371080)) (node (lf 88521357631641) (lf 136904835916005) (lf 876630) (lf 88521357631641)) (node (lf 62125695688745) (lf 17249050865) (lf 62125695688745) (lf 62125695688745)) (node (lf 1441187619047604256) (lf 3318163) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 12147990677) (lf 15101305037) (lf 16912769148) (lf 12147990677)) (node (lf 55528088969221) (lf 139104396091597) (lf 55528088969221) (lf 55528088969221)) (node (lf 101716973625493) (lf 3252619) (lf 101716973625493) (lf 101716973625493)) (node (lf 1026932878649892996) (lf 3457393) (lf 1026932878649892996) (lf 1026932878649892996)))) (node (node (node (lf 2617434119) (lf 1695949) (lf 85772107743256) (lf 2617434119)) (node (lf 32437673631771) (lf 1153045214564941984) (lf 13422362678) (lf 32437673631771)) (node (lf 10920940892388331929608) (lf 141303419347153) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 68723839311925) (lf 3424553) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 110510650499207) (lf 14966972615) (lf 105563585773596) (lf 110510650499207)) (node (lf 18144022437905) (lf 128108608413863) (lf 131954281152576) (lf 18144022437905)) (node (lf 12684992677) (lf 1711436585126035516) (lf 12684992677) (lf 12684992677)) (node (lf 1564735) (lf 3506497) (lf 1564735) (lf 1564735))) (node (node (lf 7674638256168252833928) (lf 132506252353741) (lf 1335350) (lf 7674638256168252833928)) (node (lf 123705863938193) (lf 136904835915977) (lf 16912449622) (lf 123705863938193)) (node (lf 62126769446953) (lf 17249018081) (lf 62126769446953) (lf 62126769446953)) (node (lf 1613893) (lf 3490145) (lf 1613893) (lf 1613893))) (node (node (lf 47830433718291) (lf 14832738461) (lf 11274993704) (lf 47830433718291)) (node (lf 125905424130181) (lf 8855504637150434525356) (lf 125905424130181) (lf 125905424130181)) (node (lf 34638307581975) (lf 3416479) (lf 34638307581975) (lf 34638307581975)) (node (lf 127007083520135) (lf 3449251) (lf 127007083520135) (lf 127007083520135))))) (node (node (node (node (lf 1106053) (lf 1646665) (lf 3383707) (lf 1106053)) (node (lf 47832447000599) (lf 53332690001951) (lf 138549740404776) (lf 47832447000599)) (node (lf 30239724216359) (lf 132507192058063) (lf 30239724216359) (lf 30239724216359)) (node (lf 136901614280857) (lf 3277077) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 13355835527) (lf 15906513101) (lf 105563317338136) (lf 13355835527)) (node (lf 121508719763613) (lf 1603340847951945796) (lf 876598) (lf 121508719763613)) (node (lf 101716168319113) (lf 712759) (lf 101716168319113) (lf 101716168319113)) (node (lf 103916399665309) (lf 3309867) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 110512261177481) (lf 8781650092566125265038) (lf 125354795368476) (lf 110512261177481)) (node (lf 35736342732825) (lf 130857387475110) (lf 123158724870216) (lf 35736342732825)) (node (lf 11879702695) (lf 17248936159) (lf 11879702695) (lf 11879702695)) (node (lf 12953575583) (lf 3457353) (lf 12953575583) (lf 12953575583))) (node (node (lf 29138736029701) (lf 14765555860) (lf 15033720928) (lf 29138736029701)) (node (lf 303139) (lf 8855486620552901755048) (lf 136354743648356) (lf 303139)) (node (lf 1482805) (lf 141304224751841) (lf 1482805) (lf 1482805)) (node (lf 112713432342661) (lf 3457381) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 4630683653) (lf 114912455614661) (lf 92368640737296) (lf 4630683653)) (node (lf 1261021641035644936) (lf 123160269275294) (lf 125356405981236) (lf 1261021641035644936)) (node (lf 127005338443943) (lf 16040911023) (lf 127005338443943) (lf 127005338443943)) (node (lf 864792845361676440) (lf 3473689) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 40133852209159) (lf 15906611405) (lf 125354526933016) (lf 40133852209159)) (node (lf 8117414157133615890572) (lf 128108474179749) (lf 16912449590) (lf 8117414157133615890572)) (node (lf 1417379) (lf 17181909176) (lf 1417379) (lf 1417379)) (node (lf 139101174472861) (lf 3473717) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 87420906365063) (lf 62127843385361) (lf 10603905054) (lf 87420906365063)) (node (lf 35736342700049) (lf 57731139051561) (lf 15033172054) (lf 35736342700049)) (node (lf 16040452239) (lf 17181687998) (lf 16040452239) (lf 16040452239)) (node (lf 1581121) (lf 3293515) (lf 1581121) (lf 1581121))) (node (node (lf 10268876933) (lf 68725987057755) (lf 1925283) (lf 10268876933)) (node (lf 1351717) (lf 1958123) (lf 1351717) (lf 1351717)) (node (lf 169328347742228) (lf 141303956250817) (lf 169328347742228) (lf 169328347742228)) (node (lf 15369609413) (lf 3342703) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 11074183301) (lf 1044949476249747592) (lf 9664380944) (lf 11074183301)) (node (lf 101715094446217) (lf 1585320401323032608) (lf 138550545711156) (lf 101715094446217)) (node (lf 1384489) (lf 13577312605488242360368) (lf 1384489) (lf 1384489)) (node (lf 68723570860085) (lf 3227943) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 40133852274697) (lf 14027448519) (lf 138548666662936) (lf 40133852274697)) (node (lf 122606352326811) (lf 127558718357668) (lf 123158187999296) (lf 122606352326811)) (node (lf 1532067) (lf 208915598770236) (lf 1532067) (lf 1532067)) (node (lf 139100905906333) (lf 3408193) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7674638247921714299016) (lf 123709085556937) (lf 11275624488) (lf 7674638247921714299016)) (node (lf 88521357631633) (lf 128108608659657) (lf 1925206) (lf 88521357631633)) (node (lf 35737416605737) (lf 17249050849) (lf 35737416605737) (lf 35737416605737)) (node (lf 1441187618913386528) (lf 3408225) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 12147925125) (lf 16980386013) (lf 11274731560) (lf 12147925125)) (node (lf 55528894341157) (lf 139104127590605) (lf 55528894341157) (lf 55528894341157)) (node (lf 103366442524820) (lf 3260675) (lf 103366442524820) (lf 103366442524820)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4765048839) (lf 15705161932) (lf 86871619387416) (lf 4765048839)) (node (lf 50029859676187) (lf 1153045214564843680) (lf 704566) (lf 50029859676187)) (node (lf 10920940892388331913224) (lf 991319) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 68723839311917) (lf 3457321) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 110511187370119) (lf 16040714439) (lf 10469531676) (lf 110511187370119)) (node (lf 35736342749209) (lf 131407143297191) (lf 136352327729216) (lf 35736342749209)) (node (lf 11611185293) (lf 141304224653533) (lf 11611185293) (lf 11611185293)) (node (lf 35738356244535) (lf 3522881) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1543675923) (lf 123709085556881) (lf 12886237248) (lf 1543675923)) (node (lf 123708011454621) (lf 136904835915945) (lf 125359358771296) (lf 123708011454621)) (node (lf 62125695639569) (lf 17249018049) (lf 62125695639569) (lf 62125695639569)) (node (lf 55530505183301) (lf 3514795) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 30238650343447) (lf 16980353181) (lf 123156577386536) (lf 30238650343447)) (node (lf 125906229436549) (lf 9298240007368015970476) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309015) (lf 3449251) (lf 4228309015) (lf 4228309015)) (node (lf 127007486173319) (lf 3391869) (lf 127007486173319) (lf 127007486173319))))) (node (node (node (node (lf 1335429) (lf 12101532526851584983048) (lf 83572547584016) (lf 1335429)) (node (lf 10201784454) (lf 15101321423) (lf 12080037940) (lf 10201784454)) (node (lf 30239321546759) (lf 132507192058031) (lf 30239321546759) (lf 30239321546759)) (node (lf 136902151184553) (lf 3375385) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 13356032135) (lf 14027432077) (lf 109961363914776) (lf 13356032135)) (node (lf 8117288054694580748428) (lf 1603340847951945764) (lf 1925174) (lf 8117288054694580748428)) (node (lf 8560118005452542083208) (lf 141303956185273) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 139100906021045) (lf 3326251) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 110512261243017) (lf 1712209) (lf 136349911810076) (lf 110512261243017)) (node (lf 53328528777241) (lf 1908841) (lf 125357748158536) (lf 53328528777241)) (node (lf 12819226791) (lf 17248936127) (lf 12819226791) (lf 12819226791)) (node (lf 12819325087) (lf 3490121) (lf 12819325087) (lf 12819325087))) (node (node (lf 10182836931262867980292) (lf 52232641372183) (lf 15301640227) (lf 10182836931262867980292)) (node (lf 319523) (lf 893035) (lf 138553766936676) (lf 319523)) (node (lf 33538661720085) (lf 141304224751809) (lf 33538661720085) (lf 33538661720085)) (node (lf 15369576645) (lf 3506533) (lf 15369576645) (lf 15369576645)))) (node (node (node (lf 11074084997) (lf 110514274869385) (lf 9664118800) (lf 11074084997)) (node (lf 1261025489527685128) (lf 1843297) (lf 126455917625396) (lf 1261025489527685128)) (node (lf 127004935774343) (lf 13577312605488510992464) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819341499) (lf 3490073) (lf 12819341499) (lf 12819341499))) (node (node (lf 22541666164741) (lf 15906480269) (lf 15771828248) (lf 22541666164741)) (node (lf 86441664369572614550798358) (lf 130307497435301) (lf 12885450816) (lf 86441664369572614550798358)) (node (lf 1532077) (lf 16712007864) (lf 1532077) (lf 1532077)) (node (lf 103915996946589) (lf 3522869) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 113810124972175) (lf 62128917192721) (lf 123155906297886) (lf 113810124972175)) (node (lf 53330676293657) (lf 62129453998121) (lf 15301640278) (lf 53330676293657)) (node (lf 1450033) (lf 15973728446) (lf 1450033) (lf 1450033)) (node (lf 1441187619047702576) (lf 3342667) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 12147957909) (lf 68725987057741) (lf 16107462768) (lf 12147957909)) (node (lf 55528357437477) (lf 1941613) (lf 55528357437477) (lf 55528357437477)) (node (lf 1387141674136010772) (lf 141303956119745) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 13758931077) (lf 3408241) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 13221798021) (lf 1044949476249731208) (lf 123154966773776) (lf 13221798021)) (node (lf 828750302635278484) (lf 141302345474209) (lf 12885426230) (lf 828750302635278484)) (node (lf 10920940892388331929636) (lf 13577312604388730732592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 68723570860061) (lf 3309863) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 40134926016521) (lf 14966989007) (lf 92369446043676) (lf 40134926016521)) (node (lf 8191210140627843072142) (lf 1892455) (lf 125357211287616) (lf 8191210140627843072142)) (node (lf 1053944579064430754) (lf 208915598639164) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 7084401006900703232156) (lf 3440961) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 7674638256168252850316) (lf 132505178579145) (lf 12080930868) (lf 7674638256168252850316)) (node (lf 123705863954589) (lf 128108608659625) (lf 16107044950) (lf 123705863954589)) (node (lf 62125695672361) (lf 17249050817) (lf 62125695672361) (lf 62125695672361)) (node (lf 106115557171361) (lf 3440993) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 810733705035423876) (lf 15101304989) (lf 105564391079976) (lf 810733705035423876)) (node (lf 55528894275589) (lf 139104127590573) (lf 55528894275589) (lf 55528894275589)) (node (lf 101167217803412) (lf 3293443) (lf 101167217803412) (lf 101167217803412)) (node (lf 47834058006599) (lf 3539313) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 10134560903) (lf 1679437) (lf 10939990040) (lf 10134560903)) (node (lf 102815008792731) (lf 1153045214430625952) (lf 15033172022) (lf 102815008792731)) (node (lf 101716168335525) (lf 991287) (lf 101716168335525) (lf 101716168335525)) (node (lf 68723839311901) (lf 3506473) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 110510650499205) (lf 13893165199) (lf 109961632350236) (lf 110510650499205)) (node (lf 53328528793625) (lf 130857454854342) (lf 138551351017536) (lf 53328528793625)) (node (lf 15906218149) (lf 140754468831452) (lf 15906218149) (lf 15906218149)) (node (lf 35738356211759) (lf 3547567) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1220629) (lf 8855446076609906966728) (lf 13423108168) (lf 1220629)) (node (lf 123708011454617) (lf 128108608430249) (lf 131956428636256) (lf 123708011454617)) (node (lf 62126769446929) (lf 17248952545) (lf 62126769446929) (lf 62126769446929)) (node (lf 55530236715013) (lf 3539297) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 47830836387863) (lf 1135030266232406172) (lf 125355600674856) (lf 47830836387863)) (node (lf 6641602578041397330052) (lf 1957999) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1396149973036613654) (lf 3514795) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 113263121064070) (lf 3416479) (lf 113263121064070) (lf 113263121064070))))) (node (node (node (node (lf 1335431) (lf 12101532530700077023240) (lf 85771570872336) (lf 1335431)) (node (lf 1253401) (lf 15101321375) (lf 109963242962996) (lf 1253401)) (node (lf 56628540153895) (lf 16175194319) (lf 56628540153895) (lf 56628540153895)) (node (lf 136902151184537) (lf 3408153) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 1122313) (lf 15906480325) (lf 10201251864) (lf 1122313)) (node (lf 8117414157133615939724) (lf 13134568226422339960868) (lf 16107044918) (lf 8117414157133615939724)) (node (lf 10994736881380318609442) (lf 17181909224) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 139100906021021) (lf 3391797) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 95118293082253) (lf 62128917192783) (lf 10603642910) (lf 95118293082253)) (node (lf 35736342732817) (lf 62129454227529) (lf 131954818023496) (lf 35736342732817)) (node (lf 16040452263) (lf 17181819102) (lf 16040452263) (lf 16040452263)) (node (lf 12819226783) (lf 3539273) (lf 12819226783) (lf 12819226783))) (node (node (lf 10537345173) (lf 1540282755446259734) (lf 15302156388) (lf 10537345173)) (node (lf 1351843) (lf 909419) (lf 136355548954736) (lf 1351843)) (node (lf 169328817643556) (lf 141304224555201) (lf 169328817643556) (lf 169328817643556)) (node (lf 13490495621) (lf 3539301) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 13221568645) (lf 1044949476249747652) (lf 105562780467216) (lf 13221568645)) (node (lf 1261025489527668744) (lf 1585320401457348640) (lf 131953475846196) (lf 1261025489527668744)) (node (lf 127005338427527) (lf 13577312605488510992432) (lf 127005338427527) (lf 127005338427527)) (node (lf 1548349) (lf 3522841) (lf 1548349) (lf 1548349))) (node (node (lf 40133852209157) (lf 1695823) (lf 131951596797976) (lf 40133852209157)) (node (lf 86441664369572614550765582) (lf 129757943210180) (lf 109964048269376) (lf 86441664369572614550765582)) (node (lf 1532079) (lf 2072701) (lf 1532079) (lf 1532079)) (node (lf 139100905971885) (lf 3359031) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 927837190414786694) (lf 123709085573321) (lf 125354929586206) (lf 927837190414786694)) (node (lf 53330676293649) (lf 132506789404901) (lf 15435874390) (lf 53330676293649)) (node (lf 35737416622121) (lf 17249050873) (lf 35737416622121) (lf 35737416622121)) (node (lf 1441187619047702560) (lf 3359063) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 10537312389) (lf 68725987057693) (lf 16644333688) (lf 10537312389)) (node (lf 55528894308389) (lf 68727060930661) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916265447573) (lf 3227907) (lf 103916265447573) (lf 103916265447573)) (node (lf 15369543813) (lf 3441009) (lf 15369543813) (lf 15369543813)))) (node (node (node (lf 1105927) (lf 12175328519692063703106) (lf 131951059927056) (lf 1105927)) (node (lf 828750302635262088) (lf 1153045214564942032) (lf 548918) (lf 828750302635262088)) (node (lf 10920940888539839889416) (lf 141303419363537) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 35738221977629) (lf 3408169) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 40134926082057) (lf 16040730831) (lf 10469425180) (lf 40134926082057)) (node (lf 1318945) (lf 131407277777095) (lf 12885778496) (lf 1318945)) (node (lf 12685025453) (lf 1711436585126035516) (lf 12685025453) (lf 12685025453)) (node (lf 9298023808194401632412) (lf 3473729) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 7674638256168252850312) (lf 114912724066449) (lf 442403) (lf 7674638256168252850312)) (node (lf 106113677893777) (lf 136905372803303) (lf 16643981398) (lf 106113677893777)) (node (lf 35737416572945) (lf 17249018097) (lf 35737416572945) (lf 35737416572945)) (node (lf 9445602264933595480224) (lf 3473761) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 1237015) (lf 16980353229) (lf 109962437656616) (lf 1237015)) (node (lf 125905692598437) (lf 130307497500845) (lf 125905692598437) (lf 125905692598437)) (node (lf 103366241058964) (lf 3350935) (lf 103366241058964) (lf 103366241058964)) (node (lf 127007486189767) (lf 3252619) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 11208302727) (lf 14027432133) (lf 92369177608216) (lf 11208302727)) (node (lf 12483543195) (lf 1876069) (lf 15301640246) (lf 12483543195)) (node (lf 101716168335497) (lf 843863) (lf 101716168335497) (lf 101716168335497)) (node (lf 68723570810909) (lf 3522857) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 110511187370117) (lf 16040845519) (lf 10469687324) (lf 110511187370117)) (node (lf 35736342749201) (lf 130857454854310) (lf 704579) (lf 35736342749201)) (node (lf 15906349229) (lf 140754468831420) (lf 15906349229) (lf 15906349229)) (node (lf 35738356211743) (lf 3408201) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 29138736029715) (lf 1810629) (lf 704547) (lf 29138736029715)) (node (lf 123708011454609) (lf 136904835899593) (lf 138553498501216) (lf 123708011454609)) (node (lf 97318390276241) (lf 17248821441) (lf 97318390276241) (lf 97318390276241)) (node (lf 13758963909) (lf 3391845) (lf 13758963909) (lf 13758963909))) (node (node (lf 30238247673863) (lf 1826911) (lf 131952670539816) (lf 30238247673863)) (node (lf 8412490009117514285188) (lf 13503516619794991923246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 136902151184565) (lf 3547567) (lf 136902151184565) (lf 136902151184565)) (node (lf 1035941177416278150) (lf 3441021) (lf 1035941177416278150) (lf 1035941177416278150))))))
set_option maxRecDepth 65536 in
private def p2298295 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf52274c27b0889 0x22275c38907f2 0xa7201dc03b007e 0xff41ef435f86be) (w 0x99a276c3ed07bf 0x2341c28381079e 0xa0c13343858506 0xebe20183ae89df)) (q (w 0xf4c278c3fd07f5 0x13d6147833109e7 0x5a2027c14b009d 0x1f4277414b80c2) (w 0x13de0c0832c89df 0x13e61b283630965 0x13e426f836d0979 0xd561aa834089bf))) (q (q (w 0x12f227cc3fd0765 0xc9a27dc35b069e 0x13fe16c84fd869e 0xf621d4c3f90751) (w 0x140e1dc850187b6 0x13e41d345058522 0xf4e1fe83d28a0f 0x1212284c1df04c5)) (q (w 0xf441e5450b80da 0xe8e09382170746 0xe920d4c1a90681 0xd021bbc12706ee) (w 0x6e40e841b18362 0xf2e1fe83a6874b 0x74a0d8c27b0361 0xd3c19443fd8a0e)))) (q (q (q (w 0x39c07481248a1b 0x143e0fb84c0824b 0x5a41d4c3a907fd 0x9bc0cf83350a23) (w 0xfe41ff433580c2 0x144e039800887ff 0x3bc0ac83fd02d9 0x85400681768a2b)) (q (w 0x98c13b8221036e 0x144c10d800903be 0x77c0378262836f 0x144e10d800904f2) (w 0x142610d82790a11 0x77c10a822104c5 0x2201dc21b0076 0x133201dc03b00d6))) (q (q (w 0x60c24245178562 0x13e41fd45198842 0x146e1d4816689f3 0x14761cc83f90769) (w 0x9407481f70075 0x794159403b8572 0x6dc03885088a3f 0x6040888129025e)) (q (w 0x6de19680e902fe 0x109c284c3230841 0x148e1fc83c08a43 0x149610383d587aa) (w 0xbea01ac0350809 0x149e15782b3027a 0xe620d7c1af0269 0x14a61f7839987f2))))) (q (q (q (q (w 0x149a0d2c1a5035d 0xfec19941af83de 0x6cc09a452b86f2 0xf4c1d341b3834e) (w 0xa4a0b4c1690526 0xbbc25343d389e6 0x141c0e744f3893e 0x14b612482928a0f)) (q (w 0x145e17682ef0a2d 0x1252297c3230909 0xae419345318646 0x14d627c83328a67) (w 0xe1229bc19903a6 0xf6c1e2438580fa 0x464103839d078b 0xe760ac82cd0492))) (q (q (w 0x21c7c37f071d 0x133229cc37106de 0x50c0eb453b85de 0xdc1ce4143828a) (w 0x6441bb83ea873b 0xdfc1cf43eb8336 0x14f60858134873f 0x81e12482cd040d)) (q (w 0xdfc1d6453f806e 0xf561ea8292875b 0x1382093c3a1024d 0x68c09a43a18596) (w 0x13e419c4541835a 0xfc61f983f08a87 0xa4c18a83d787ae 0x151e1a784e48a8b)))) (q (q (q (w 0xfd22a4c3df072d 0xdfe1dd831506fe 0xf0a09cc13902e5 0x23c1c583c387e6) (w 0x12541ce84728a97 0xdc2a58206873b 0x152e1cb8114840f 0xe2c1cdc3f30735)) (q (w 0xe1605e83848a9b 0xed42a7c3f90711 0x18c017808e8aa3 0x15561a785328aa7) (w 0xae401281f7036d 0x13de15c84f6836f 0xcb22abc32308e5 0xc8c23c45598572))) (q (q (w 0x15760f782b28ab7 0x8e40a282bb0699 0x9409881b703fa 0x157e2a8808c836f) (w 0x3a427b81b70221 0xb2c08b41b7804a 0x144c0fe44f781de 0x134c289c02501d2)) (q (w 0xccc07585168ac3 0x34c206451782ce 0x74c0dc815d016a 0x1dc1be83b9039e) (w 0x99e148826707b2 0x6bc0ae84f30a6d 0x2d40698009081a 0x6be25384a50956)))))) (q (q (q (q (q (w 0xdc41b785530001 0xa4c13682170792 0xdec1be838907b2 0x6e40e783b50772) (w 0x1dc03c8081035e 0x3342518457092e 0x129c12484ab0332 0x11c0af805880ef)) (q (w 0x9c019840d01a6 0xed41bd8389011a 0x6e40e281cf026a 0x2140d74047894a) (w 0x99c1408077008e 0x3340f984ef088e 0x92424d84ab0332 0x6e41a64047894e))) (q (q (w 0xe041d881cf00b3 0x6640668047079e 0x9bc0b440478956 0x42c023843700c2) (w 0x8e424c8249073a 0x8bc11e823303ee 0x40407481f30432 0x129c15d82b9004a)) (q (w 0x12ac24a8199019a 0xcd42898436808f 0x12941ad8357008e 0x11e2aa85210956) (w 0x135203bc3230ac1 0xe9c1fd83230a2e 0x6640e783b306f2 0xaec15c835700b2)))) (q (q (q (w 0x1dc11c8521019a 0xc8c21f4059808e 0x148419a8059008e 0x1de19184d880b3) (w 0x166023855500b2 0x164085c3230961 0x1222023c35b008e 0x6dc02380598a5e)) (q (w 0x136419184aa808f 0x11e023853282bf 0xcb20b4c1890659 0x141c0b341af830e) (w 0x7161778330836f 0xd32119c15703a5 0x15640c48111028a 0x11c15d802501d2))) (q (q (w 0x444098803a847b 0x8e40fe80e90312 0xcb40238025047a 0x60c19640258572) (w 0x11e19184ca8077 0x89c1584131893a 0x99e191849c847b 0x9429983590261)) (q (w 0xae60c5832c8263 0xaee0ce80c303a5 0xb3408c854d011d 0x26c1d1434d806e) (w 0xdb419540998132 0xdbe16882c08137 0xf821b8c30b0269 0xc4208437987fe))))) (q (q (q (q (w 0xb64196437b806e 0xe061fc83ee86fb 0x25c1c4c00d02e9 0x1b40ba406980d2) (w 0xe9e1bc82a4873b 0xf8a1e4c2ef0665 0xb4419643cf87e6 0xe061c083c087b3)) (q (w 0xa72010c0210581 0x7e410943c18446 0x4e609c817487c3 0xf8e0ac8157082d) (w 0x25a1f9c2ef0a69 0xef41dd43f9852a 0xef612583148777 0xfee202815b085d))) (q (q (w 0xffe255819d086d 0x3fa208c3bb03a1 0x13a008c0110276 0x39c008404f8482) (w 0x44607481108023 0xbea09dc2e905f1 0x39c07f424185d2 0x3f607380fc81ff)) (q (w 0xbfa084c0e50211 0xdd400042f985ce 0x61b9800085f7 0xe4210bc3cd042d) (w 0xf6c1c642ff8806 0xdd61fb839286e7 0xbea000c3e90001 0x11ac10d42fb87a2)))) (q (q (q (w 0xe462298008871b 0x221c9c45b0011 0x116400443cd88c2 0xf6e231800887a3) (w 0x5aa1f4c4550011 0xc1c10d43f781de 0x3bc1534307868e 0x105e07781668807)) (q (w 0xc1c22ac2850435 0x9cc19e82e905e2 0xbc61ef82a485d3 0x3bc177851b0665) (w 0x11ae09f8340860f 0x98c11384ef8276 0x141e13984f3867a 0xef60ae82ef0779))) (q (q (w 0xd1c1a581490391 0x13be277833c8293 0xc52289c4f10791 0xc4126811b0a52) (w 0xf3c152451782b6 0xff40b3451b8756 0x1486066852c87fb 0xfce0ac83f303a5)) (q (w 0x822296c2490411 0xe7c08d43d587aa 0xf542a283dd0542 0xdc0ac80cd0a42) (w 0x3341f945218492 0x2ac00881768a67 0x2340bc81188023 0x14de0ac81d282f3))))))) (q (q (q (q (q (q (w 0xb9617282e7061d 0x39607280e30229 0x4561cf838f02f1 0x35e20680d7086d) (w 0x420bcc1c3088d 0x41c1401180e2 0xb9e18e849a8003 0x8221c1c22b0681)) (q (w 0xb9c26b43818702 0x46c15083148aa7 0x155601b82490412 0x38e07182a508c9) (w 0x602d800100c9 0x16e078802d0235 0x23404780190001 0x46a00cc0e50232))) (q (q (w 0x62032c08f0a9a 0x661c7839f00b6 0x86a02dc301057d 0x147408c40e589a6) (w 0x40c0de80f183a2 0x1476292829288cb 0xa8a292c551011d 0xd5c193437986f2)) (q (w 0x8160ec82048ab3 0x11920e7c535039d 0xb5c193414f829e 0xcfa2b0c35708cb) (w 0xb341d0433f869e 0x15362a6808c8743 0xe6429183f10aa9 0x7422aac3b5076e)))) (q (q (q (w 0xd6c1954563822a 0xa422b3c17f0acb 0x14ca2b4c08f09d6 0xfac17c4533833a) (w 0x41c08183f3048e 0x38c1728315061e 0xebc1ef83f102fa 0x7441d883b3076e)) (q (w 0x38e164815905de 0x852083c2f10a95 0x78e12b817d83c6 0x442123c0390425) (w 0x51e16082bd028e 0xcfa01ec03d03c5 0x6fc07141e38706 0xc8424d40e380f6))) (q (q (w 0xc5408a83f485cb 0x5642aa82ef03a2 0x135426c849b0492 0xc9c08ac357069e) (w 0xb2c01b84b1019a 0xbe62a984cd0982 0xb2c01b80cd0229 0xe0e19084ce822b)) (q (w 0xb5c172c2e5099d 0xfd217cc2f90aa6 0xbbc29983150032 0x5641248037019a) (w 0xd0426c40198596 0x9a40e9818f0032 0x13540ac85210aaa 0x154c0b1811505f2))))) (q (q (q (q (w 0xb2c25880cd097e 0x154a00cc4cd0982 0x33407141158ab2 0x143c184824281c7) (w 0x914144804d0706 0x9a413c854501ca 0xc420980d30022 0xb2410180cd0226)) (q (w 0x135417784b102b2 0x8bc072404d899a 0x9ac131821703be 0x134425f826904da) (w 0x10041d985628227 0xddc089833109e2 0x117c038804d029e 0x564164849b0032))) (q (q (w 0x63c299843f05de 0x13541f9819b0322 0x134406684cd022a 0x1354071844b0962) (w 0x1364258849b022a 0xb641c1404d899a 0x642a9804d01c7 0x13f42a9404d8936)) (q (w 0x6424d80e3009a 0x1ec22540198aa6 0x38e0bf832a809b 0x62089c3650655) (w 0x5fc195855306b6 0x2ba00cc5530032 0xafa03dc07b037e 0x45615e80af8262)))) (q (q (q (w 0x7fa098c1990665 0x3fa0a7c2b70476 0xd8c195419183ca 0x7fe1ac832a8337) (w 0x98a101c29504c5 0xaa4277421784e6 0x92c1c083bc845f 0x53e0a783468487)) (q (w 0x3fa010c01f0041 0x25a125c0150556 0x64200ec095003a 0xf4c19c409583ce) (w 0x3fe09c80fe8323 0x9415f426b82ea 0xb441574025857a 0x25604a826284db))) (q (q (w 0xa560d5827b06a9 0xc1a155c2d10049 0xc8c25f42b78332 0x1bc0f3826285f3) (w 0xc240fb82bc8663 0xd560d583408673 0xd2a14dc2510535 0xb641934377869e)) (q (w 0xe0e1cb811a8703 0x26a0abc15703a1 0xd64193409b830e 0xf4e1688326875f) (w 0xa621efc2f701f9 0xaa419343eb81aa 0x125a10bc33d042e 0xd9c0d442a985f2)))))) (q (q (q (q (q (w 0xbe6111833c8353 0xbe224bc2db0659 0xc8c00c42f98442 0x133e0c1832a897f) (w 0xc4a287c1890655 0x794107452182b2 0xa3e141828e8a67 0xcf22a5c3610651)) (q (w 0x10422a9c27306a6 0xb5c2a541b98372 0x152e00a80fc8823 0x86a216c42d0435) (w 0x4d2127c24f04a6 0xd0419e813f031a 0x4fe1918456826b 0x14a129c2490a39))) (q (q (w 0xa92029c0570142 0xd4c193405785de 0x115e18083488143 0x7f228ec181092d) (w 0x156615f85558476 0xb02147c0bd051d 0x852086c10d03f2 0x88c15745638446)) (q (w 0x8d611a829c8ad7 0x59a2b6c1870225 0x15922b7c39b0756 0x4fc22f4571830e) (w 0xd461a88456827f 0x1ea1dec2c70779 0xd74174407b8176 0x90e163824285d3)))) (q (q (q (w 0x10920f1c34f03c5 0x4ea01ac37b006a 0x3d40b5422d845a 0x924177819081eb) (w 0x1b407f839c82d7 0xb9e18d82e681ff 0xb9c254832309ad 0x5ce036817285cf)) (q (w 0xbae16182eb06e1 0xd1a11ac2350531 0x94410d435d869e 0x2ec046425184b6) (w 0x4fc04c437180fa 0xdee09f85388133 0x49a17dc13f05f5 0x4fc1d14127827e))) (q (q (w 0x609f80008747 0x11e209fc2490981 0xc4a22bc4cd01de 0x2cc055445f8492) (w 0x3a429e40b38152 0x79c035826289af 0x14f6077811a8a73 0x15be077856f0235)) (q (w 0x152e158854b055d 0x46a1fec0ef07f9 0x5940e94573806e 0x134e19184d282cb) (w 0x129217dc2fb0729 0x15441b8439589a6 0x14940e944a583a2 0x6005800089a7))))) (q (q (q (q (w 0x2e07681530235 0xdea0a9c0370411 0x22a104c127020a 0x422292c0290102) (w 0x42608b811b0282 0x125208bc0310235 0x49a0a0c4370356 0x59a0d5c15502a2)) (q (w 0xbd407e45518326 0x6ce1ca81b285eb 0x149a2a0c3950a81 0xe540d24527872a) (w 0x86e1ca821a834b 0x4d222ac39508a9 0xe541274135872a 0x9461ca8250849f))) (q (q (w 0xc521cac39509ad 0x1c1e844d782b2 0xb541594575800a 0x15de17782a685ab) (w 0xd2c1a4823f0515 0xb6c2ac82c08af3 0x15ee18f848c8ab3 0xca2189c3d70625)) (q (w 0xc1415f43d785b6 0x2661188098857f 0xacc15882270481 0xc161dd83f48463) (w 0x4ee0f1813b067d 0xa4e149850303a5 0x32c019815d09a5 0xc7c19184a08067)))) (q (q (q (w 0xfae14383ea867f 0xd221bfc37f0399 0xd02250c30b038e 0x8fc1a541b38366) (w 0x15540a3423f8692 0x7cc080836e8a07 0x46c1ba81aa8aab 0x50c15f43758212)) (q (w 0xafe0bf84848287 0xbd615782f50565 0x15f60f480fb0565 0xb52022c0450249) (w 0x3f207cc1e901f2 0xe0426341258006 0xcf41e084ee83d3 0xa6014808c85ab))) (q (q (w 0x13ba103c0cd040d 0x6340da43c18446 0xf061e0833c831b 0x131e01b80c309a5) (w 0xd1a269c50503a5 0x6e41ee43478612 0x14160c484208373 0x4522bfc33b0561)) (q (w 0x11922c0c2d10612 0x3a402d436186c2 0x160e1e583f680b7 0x161601b808f070e) (w 0x72c254818b0821 0x161e2c183b28823 0xdc28682d90931 0x66c24e80cd00ca)))))))) (q (q (q (q (q (q (q (w 0x62c16480ef02b2 0x127c24284a70842 0x72c20884a908e6 0xcec009809480cb) (w 0xc9c15782f5027a 0xb4404ac1e50a3e 0x81c2aa834c85eb 0x129c24c8159019a)) (q (w 0x812103c2f506c2 0x28424e420583e6 0x12a403282d1040e 0x28613b821a80cb) (w 0x196210806508e5 0x13ea103c3130521 0xb6419382f5865e 0x161424c431380ca))) (q (q (w 0x50c0d9434d893e 0x116421b814104f6 0x31424a8365094e 0xbea0a1c34d016e) (w 0x14b4084807903ba 0xe5c1df85250116 0x1e62c18037070e 0xb2403c408b81de)) (q (w 0xaa424f849901de 0x1e624282b50286 0xaa424f808b0931 0xb5c24282c5094e) (w 0x19415a831300f2 0xcbc26f832680f3 0x8d417c821a8117 0x2dc24e8273053a)))) (q (q (q (w 0x121419784df069a 0xcbc03c84df0702 0x13ac044407980ca 0x1f6141807d0522) (w 0x15a413f817906ed 0x9ec1a0407d80fa 0x1f406284370282 0x129c24c80370492)) (q (w 0x2541b0849506ca 0x11cc03c82d10116 0x196254842100ca 0x1574009c01304c5) (w 0x11ac19e407983de 0x22613b842c80fb 0x192045c2d30a3d 0xb6c19340658636))) (q (q (w 0x1942548095869e 0x42610f81f080cb 0x196191831b00c9 0x4d20a0c18507ad) (w 0x106c0e383090112 0x9fc141837706ba 0x6ca044c34f083a 0x7ac10d414384f6)) (q (w 0xa6040802882f3 0x2061b183d30a0d 0xee40b2c1650235 0x2341c583730736) (w 0xe3400441b382b2 0x7dc0fc81e703be 0x71e16c8213042a 0xb0401080e90011))))) (q (q (q (q (w 0x71c131800f041a 0xd84040400f85b2 0x71e25081428103 0x6ce01b82cd0365) (w 0x5961dd839f02c9 0xf7429f82650521 0x5640d98165078e 0xb3401b8249019a)) (q (w 0x110423181c682cb 0xc24144835c8367 0x996191843683df 0x594229428380c2) (w 0x116c236845d0ab2 0xa540e3800701d2 0xd3c0d983810506 0x596030805d0102))) (q (q (w 0xd4402d80a10269 0x12840f7816505ae 0x864145405b869e 0xe540038558826b) (w 0xca4185818b0286 0xa541c082d10556 0x9ec1a081a700fa 0xd842774143869e)) (q (w 0x52413381350286 0x9ec14a8341034e 0x2041a7805b04ca 0xb9c032806100ba) (w 0x134a032c52f00b7 0x142209ac24902b2 0x574205406580ca 0x12c028414382b2)))) (q (q (q (w 0x87c11b821a8293 0x8d412c821a82cb 0x62424b41a7853a 0x65c27483408367) (w 0x4b40e441c7831e 0x63409d41298252 0x63613d83548277 0x69a0e4c56108d1)) (q (w 0xd7a0d3c27303aa 0xbcc10d423781ba 0x37411a42598aa6 0x8dc12c83c081bb) (w 0x7bc094423784e6 0x143c193813b05c6 0xb52094c23f099e 0x141c0cd82730122))) (q (q (w 0x9cc0d3834083df 0xf040ea829c834f 0x69e13981a70682 0x46a0b7c16f0681) (w 0x5ba0eac3e3006a 0x9cc1e0423f84e6 0x85e139821684b3 0xc60ad80310705)) (q (w 0xaba132c2d30429 0x97612e8223043e 0x8da141c06d0a0d 0x376139836701ba) (w 0x6d208bc15b022d 0xb7408641338266 0x56e1918498821b 0xd2c17e827f040d)))))) (q (q (q (q (q (w 0xd8417341b58692 0xa8408d4207867e 0x9240ac852d09ae 0x8de1f883c30736) (w 0x8dc0da83b70749 0x129c24f824902b2 0x33401b83a10646 0xa440dc81b48513)) (q (w 0x9240ac80890192 0xe84144842f0832 0x56c2ab80650362 0x99c19f820705ce) (w 0x32406784068113 0x13842c3848e82b7 0x4d61f1813503a6 0x11fc12481430369))) (q (q (w 0x14540f44135826a 0x4d42628477090e 0x15e413f814902b6 0x24c004813b0696) (w 0x17403580670122 0xd04279822d031e 0x72c19e807d0782 0xc9c16284cf040e)) (q (w 0x99c19f82e70656 0x9ec09480a08123 0x19c09940938396 0x1f41a084f30122) (w 0x133c10381cb0126 0x65c1fe407d85ce 0x1f404440918192 0xb9a03ec2e7069e)))) (q (q (q (w 0x14c2044c07d05ea 0x22403e806501c6 0x14c2044c33f05ce 0x1f417380890ada) (w 0x8fc0f7806480fb 0xd8c0cd808108ca 0x12a2040c07d067e 0xed42a7808d0106)) (q (w 0x63c0ac80c303a6 0x11140d483410976 0x19421881b1006e 0x132403e8273067e) (w 0x20418d84e70902 0x71c05b85148113 0x12ec248805d053a 0x374141850704b2))) (q (q (w 0x1f413984e70112 0xc6c040848109c6 0x224174807c8113 0xaf203ec07d06a6) (w 0xc8c26a40898606 0x28608182088127 0x117a06ec3590939 0x56404840e3859a)) (q (w 0x4a6137816a8123 0x4ce0df80bb0949 0x4d617782c9061d 0xc4209dc2c9054d) (w 0x2ec204415b860a 0x2e420740cb8196 0x52a05cc0cb0892 0xb4415e40cb833e))))) (q (q (q (q (w 0x4b409781608297 0x58618e83d0825f 0x11e20b5c2d10565 0xda423241978032) (w 0x6c616882308353 0x4ac19782b708ce 0xe72095c46d01ce 0xf42073c0e70306)) (q (w 0x6d600280070642 0x7320dcc46f0392 0xb6c02241c78332 0x3a400385590312) (w 0x20416884fc808b 0xe44095847109fe 0x6e40da8469008a 0x11bc23080e707d2))) (q (q (w 0x1c0028393083a 0x1c0028160808b 0xc8c2ba4045808a 0x160038005079a) (w 0x3d2040c0ef05e1 0xdb419340e78796 0xf4419183cc81d3 0x4ae16883ae81eb)) (q (w 0x149a0b0c2d9028d 0x6cc03241b585c2 0x234000808e80cb 0x83c2b585268003) (w 0x6ce1ac83ea811f 0x6e619b84f90a6d 0x8ca0e4c19d0186 0x85c28340cf819e)))) (q (q (q (w 0x89c1178326839b 0x46a0f4c263067a 0x54009411b8a9a 0x560cc81b68027) (w 0x1ac00683f90025 0xdc2a684f680d7 0x81e13c821a836f 0x5b6030819f02d9)) (q (w 0x31e0ce80c703a5 0x8520d3c367034d 0x2bc0a542098632 0xfc1328200815f) (w 0x92c101403f8006 0x2409c839d003a 0x740358174803b 0x1ae05f8156803b))) (q (q (w 0x14ca05fc21904f9 0xc14035413985be 0x150c063406b877a 0x55e1ac8346818f) (w 0x194100c38100f9 0xd3c14f831f091a 0xf4c2bd40658926 0x124c1a780650916)) (q (w 0xc03a40658912 0xb340aa831480eb 0xbc015837a8407 0xa400081528057) (w 0x14ac1f64001806e 0xa617782c7061a 0x48c160820d02d5 0x10fa08fc2df023e))))))) (q (q (q (q (q (q (w 0x186244842700c2 0x3d20a9c55d0011 0x14da07dc15301f6 0xc2410d41538abe) (w 0x83e0bc82ae841b 0xf7c0b5421785ee 0x8b61688179041e 0x2ba01fc03f01f9)) (q (w 0xb3c04440af85a2 0x3f61b181cc8113 0x31a0abc28502ad 0xb2c11b40c7833a) (w 0x149c0fd8088839b 0x98c11580090436 0x6ce13a81b28113 0x14f2032c4cf00c9))) (q (q (w 0x1e4116422f8596 0x7f40a3407985a2 0x8ce18080248463 0xe2207fc3d901fd) (w 0x7e4123423780da 0x91e0f68262847f 0x96612d83590539 0x3ac1b7820502d5)) (q (w 0xe6408c85730202 0xeba080c0370a46 0x1040be411985b6 0x53e192814e82fb) (w 0x4a2028c22900a1 0xa4a094c0c9033a 0x326064819d04de 0x23c09e8223007d)))) (q (q (q (w 0xfe0b5826d0a4e 0xbf4290810107dd 0xb340ac82490556 0x64147844e811f) (w 0x4f613882468203 0x86a057c301015d 0x5ac15882270b02 0x103207bc2d101ee)) (q (w 0xcc03a802300a6 0x98c24c805d03fa 0x904111822b042a 0x12ac0cc84a7055a) (w 0x4841b7820f00b2 0x16040d8811d0246 0x14140c482d109fa 0xf640c284950302))) (q (q (w 0x8e1e9835701ee 0x90410c822b00f1 0x85c10d40338a96 0xb4401185810066) (w 0x9b2019c3d306ae 0x7942be81710112 0x14e1ec82d10116 0x14641e9808f01b9)) (q (w 0xf640bf849502c6 0x14c24c802308e6 0xd5c0198459094e 0x13e4098402387a6) (w 0x13f40114033838e 0x56c0e9402385a2 0x1d61d4813080a7 0x14b203cc35b0281))))) (q (q (q (q (w 0x77403180e7077e 0xa2017c2c7005e 0x12ac0cc802505fa 0x60402c8079092a) (w 0x8c24f82db092e 0x13f424e84a70492 0x10c206402985b6 0x10e122824d0426)) (q (w 0x10dc198810d01e9 0x10c0c8826904de 0x10340ae80528087 0x5f401e82fd048a) (w 0x7dc00480250436 0xbbc0cc804303f2 0xa424c80950956 0x10840c080cd00b2))) (q (q (w 0x1424e8169092e 0x129c011849f05b6 0xa608c8079092a 0xdb413a82510539) (w 0xdd400d853f093a 0x154420680d7086e 0xf1427b811702da 0xf9c1f2839f075a)) (q (w 0x1640c580ef054a 0xbbc04382c90946 0xf2200dc473006e 0x98c0c781d906f2) (w 0x111c06a80710022 0xe3c15d8371086e 0x127c17782c90776 0x10e2398159006e)))) (q (q (q (w 0x1c41ff84c7086d 0xa8c0ec826300ba 0xcbc164804307ce 0x11cc0ac849f05de) (w 0x72421b40438936 0x11cc021826904ea 0x2021c49f05de 0x135c1c583ef0a46)) (q (w 0x3341248129039a 0xdc17782c90032 0x10c24e400182c6 0x6c0bf84950002) (w 0x6e239849f0552 0x10dc1e484f90575 0xad400d406387fe 0x6e01184a70052))) (q (q (w 0x712044c33101e9 0xb240448269074e 0x8c24f82ef08e6 0xeb402f83f68113) (w 0x100c0d583e706f6 0x91401681d9062a 0xe411f83750422 0xfb4044801703f2)) (q (w 0x2042068437072e 0xc1c28b819f0326 0x128c15482b501de 0x127c17784730592) (w 0x4ea00bc2d90046 0x9140ec84d709da 0x103401c823f0422 0x2240fc82c90a2e)))))) (q (q (q (q (q (w 0xffc038817701d6 0x125406683f3031e 0x11cc00b8059057e 0x129c177832f0052) (w 0x126416c8023093e 0x93c00740178036 0x564031807104ea 0x12741b684950316)) (q (w 0x6c24c8381002e 0x129c011849f065e 0x3e043802908e6 0x5e00784ff0955) (w 0xa400b807d0935 0x3e00784ab0046 0xadc25584ff00f9 0xa423984a7092a))) (q (q (w 0x61c24d8023093e 0x3e00784210a32 0x13d200bc25b0539 0x28c009401b8502) (w 0x3fc1ce817300d2 0xadc0948059086e 0x1f42558565092a 0x11cc011849f0936)) (q (w 0x1264253849d0052 0x162016c00f06fa 0xaa424a82b70002 0x12ac2b28473093e) (w 0x8c24d849900fa 0xb42108029094e 0xb624e800f06fa 0x6840ca81510745)))) (q (q (q (w 0x6c2a281db03ea 0x3141ea82530322 0xdc12482c904de 0x10c24c401b85de) (w 0x125415b805906fa 0x11cc253832b06da 0xb40cd84ab0052 0xe6011849f001e)) (q (w 0xe4210850b0039 0xdb424a82b700b2 0x66c195832d0956 0x129c239800f005a) (w 0xa40028023093e 0x7616c83ae801f 0x184011c3650319 0x10fa014c4b109b2))) (q (q (w 0xadc26c402d81a2 0x92406440398962 0x12d4262844302b2 0x18613781c88087) (w 0x18421e843b0001 0x4a420c400185de 0x10e2000c001084a 0x12b425784b70036)) (q (w 0x602180010846 0x3c1ab8465001d 0x6e0ac8134801f 0x14e413180730315) (w 0x18604880588087 0x1192031c323001d 0xdc0a9406986d6 0x91a040c0c3033a))))) (q (q (q (q (w 0x2a2044c21b040e 0x9e402480ab0162 0x23e03184268093 0x125c0318189084d) (w 0x3a40d78428812b 0x10bc04d84dc8147 0x29e04f80a68157 0x10b412c8225025e)) (q (w 0x9d40d98235053a 0x63c0cf81d70832 0x146c20b40b186da 0x29a064c0ef05de) (w 0x10b405882250382 0x9d40d98235053a 0x3240c7819f0832 0x5fc02c8095083e))) (q (q (w 0x15ba053c36d0656 0xd41fd8419033e 0x16405380df01b6 0x107c215832b02fe) (w 0xb1404a836d0136 0xd616c82d105ae 0x2ac01a85710851 0x66a01ac0a305ae)) (q (w 0x10a405182d1034e 0xd601a815f0ada 0x3f40cd816f0315 0x26e0d4836304e6) (w 0xbbc05b85350a6d 0x6fc20d40a3885e 0xa64122828706fe 0x10640ce80a3053a)))) (q (q (q (w 0xbbc0ac800f00e2 0x10ac15b80590592 0x25420f81a9085e 0xa7410f842c814f) (w 0x15242bb40ab846a 0x106407580d903aa 0x28c0c7819d02ee 0x29c13181d90156)) (q (w 0x10ac15b80590592 0x25420f81a9085e 0x2dc142829a8147 0x67406381b9080a) (w 0x9d41388419085a 0x107c0ac80a304d2 0x10bc21582ef012a 0x4ac00e83590352))) (q (q (w 0x254211809b0866 0x3a051c0350852 0xd840f740a7808e 0x24a055c36307a6) (w 0x3a049c00f0ac2 0xc8c26640b18ab6 0x1640cc80b1060e 0x24c1ac83d3099e)) (q (w 0x25400780ab02be 0x3a049c0a3014e 0xd404980a38216 0xb6401d803e806b) (w 0x49201fc58103ca 0x149c118803b05ee 0xb442c0826d02d6 0x23c2b880a28127))))))))) (q (q (q (q (q (q (q (w 0xd410682aa8157 0x32611e816a818f 0x23a068c02107c1 0x18c26682d10076) (w 0x31c12e805081ab 0x3ac184804b02d6 0x33c0b380b70826 0xfd41dd83ad0a6e)) (q (w 0x130428180e30042 0xaac17e82d1051a 0x1640cc8035099a 0x2ac26a815901aa) (w 0xfc04a806308f2 0x133404a808f065e 0xca028c0630896 0x5407582b105da))) (q (q (w 0x1440ac81bf0182 0x35402c856109aa 0x18c23c84cd05a2 0x2ac01a8095001e) (w 0xdf409f83148067 0x1641db818307e2 0xadc16482ef03a2 0x11e4019808f02b2)) (q (w 0x30400781bf012a 0xea028c0350156 0x3bc00a403b85ae 0x14426a803b00b2) (w 0x23c01a81bf0182 0x2ac04a84790066 0x8cc01a4015801e 0x674016403b85ae)))) (q (q (q (w 0xfb411b8513012e 0x92426b80ff00da 0x1640c1837d0982 0x135415b82c905de) (w 0x11e400a844b0076 0x23c0558035012a 0x5600783230066 0x832016c2ef08f9)) (q (w 0xfc049803383d6 0xaac168809509fa 0x80201dc0af006a 0xec27284cd0a8e) (w 0x10b201dc015012a 0xc2c0c581a503c6 0xb4415585810a1a 0x25401d842b0866))) (q (q (w 0x2ac0e58045006a 0x5403b403b802a 0x43c175403f801e 0x1354030843e808b) (w 0x1f4033806d08f2 0x2ac01a8095053e 0x14601f83610076 0x7a4048827b087d)) (q (w 0x54055803500ca 0x135404a84790076 0x14403e834f06c2 0xec14f8095007e) (w 0x10cc03e8426806b 0xa7c00a8095006a 0x86a01ac4ff0076 0xd40af403b8672))))) (q (q (q (q (w 0x20c0264015802a 0x4d408084da806b 0xfc42808337005a 0xecc1db83b909e2) (w 0x1142016c14303a6 0xfe26e84d5070a 0x12cc25883850891 0x2e40af803f005a)) (q (w 0x13c0bb80b5031e 0x3417e83450686 0x38410a8115004e 0x86c13b803d0442) (w 0x3ec0f981f70112 0x21c0048161010a 0x5fc1c0851d002a 0x98413482d9065a))) (q (q (w 0x842002c00504be 0x12004c1f90042 0xe0412f800906ae 0x18c0cb400585b2) (w 0x722006c0150a3a 0x1402c402185de 0xb641604005803a 0xb60b282bc804f)) (q (w 0x9c00f82130422 0x9e28e816105b2 0x9a01ec1e70085 0x5fc01e83db03f2) (w 0x9e28e82d9065a 0x62016c02d04c5 0x22c058801500c6 0xcb428e802d02e2)))) (q (q (q (w 0x4e4006401985b2 0x3d2006c0270032 0x1401e800d03f2 0xb64196817f003a) (w 0x92002c0590a3a 0x8e411d8047029e 0x1cc009817503fa 0x442006c00f01ea)) (q (w 0xc241a482c3028a 0x9e25f855a8033 0x7b419280190435 0x4c1318175028e) (w 0x3d4006851d00e6 0x12e400084bc801b 0xbaa000c4750962 0x4400f809d026e))) (q (q (w 0x34c0a480a500aa 0x8a412184150096 0x98c0ec81f1043e 0x4cc220844d00e2) (w 0x20c0ac815f0102 0x136c26e803700fa 0x12cc23d84c30996 0x1c28e8015001e)) (q (w 0xb4416b800d0006 0x112008c32b02fe 0x1c2a081ad0346 0x124059834a800f) (w 0x5dc125812d013e 0x7c411480070152 0x1e001807104c6 0x11fc21a81290905)))))) (q (q (q (q (q (w 0x12fc009c47708fa 0x65a000c0870002 0x1c000c00100fa 0x3c195817f0022) (w 0xb5c006851d002a 0x1594000400785a2 0xb5c28e8015001e 0x3c023832505a2)) (q (w 0x1c192826b00e2 0xb4400680030a3a 0x1e00984748003 0x540078027014d) (w 0x5aa009c51d0023 0xcc00cc26302e2 0x419680130296 0xf640bc80188003))) (q (q (w 0x4c01380468027 0x1474000800d03f6 0x4ac000c015001e 0x4e0ab8000801b) (w 0x2c00d8099087d 0xfc406c807b015a 0xedc12c82ff0732 0x104c08183b1076a)) (q (w 0x2ec03580f103a2 0xd42258037037e 0xa1c10e84c109a2 0x3c154827f08aa) (w 0x10fa005c159002a 0xfd403883bb0576 0x914084831504c6 0x2c2664019852e)))) (q (q (q (w 0x2c29d80188017 0xd64006801502b2 0x135400083af058a 0x40d4851d08f2) (w 0x26c0af800f0646 0x428e8015010e 0x86a005c17f0146 0x4c0058073027a)) (q (w 0x7fc02c80050002 0x600280590002 0x2e13881570435 0x11ea006c1970995) (w 0x840af4007800e 0x137426d84410966 0x1c00a800f097e 0x1c03e800c800f))) (q (q (w 0x542b3800b04d2 0x3ac2bf40078a3a 0x20c040811b02be 0xb3406181590996) (w 0x137422084b3006e 0x542b3800b0986 0x1c1e982d1001e 0xcec12f826c801b)) (q (w 0x834115820e8027 0x2fc00682ab05a2 0x1c1e980130016 0x1584007851d0ab6) (w 0x1602c80050002 0xb44293858102f1 0x9ec13c85610022 0x1474000800b000a))))) (q (q (q (q (w 0x36400b400180b2 0x1e16880c8800b 0x2e0aa80ed0ae5 0xb3400585290405) (w 0x1fc08281b68017 0xcac16d818a801b 0x58c00a8087064e 0x8c008c34f0002)) (q (w 0x16c062843e8027 0x54043800102c6 0xa42c28478802f 0x1e41b283810982) (w 0x58c02d832f0396 0x5c00a80870002 0x132a009c0110026 0x58c02d8113034e))) (q (q (w 0xa7c00a80870002 0x1332009c0130022 0x58c02d836507a6 0x4400a80870002) (w 0x7940da40118026 0xf4c1ad818b0022 0x21c1ec800102c6 0x158c1364013802a)) (q (w 0x62c08f801303c2 0x58c00a808706b6 0xf4c1ec82d90002 0xb64104826c8027) (w 0x1a40c5811f07a6 0x54043800102c6 0xc5c0a5401787b2 0x34407a40198416)))) (q (q (q (w 0x62c07c80170032 0xf641e9801300d2 0x540008163010e 0xd6c1c0401385b2) (w 0x6616c803a802f 0x6e008806309b1 0x77c004804101e9 0x14a004c2d90032)) (q (w 0x3340cc815d05de 0x18c258841309aa 0x854122825504ae 0x9417e81df0012) (w 0x6416c80150002 0x1332004c01b00f2 0x11c009800900c6 0x5c15c4009801e))) (q (q (w 0x40b180870012 0x2600e82d9002a 0x4e00a83350001 0xb4422b80570999) (w 0x13541d782c505b6 0x32c1d583cf0352 0x57c26580150002 0x4c26c40178022)) (q (w 0x59a009c0170022 0x660cc801780ea 0x17420985830061 0x42410d8263000a) (w 0x222002c4cd04ea 0x115c26a800500de 0xa7411a82c508f2 0xc9c03c81a907a6))))))) (q (q (q (q (w 0x2400a800104ea 0xdb4009843f01b6 0xe408c8478800b 0x440d484d50002) (w 0x4ac2664005800a 0x3ac00b4005800a 0x394107800705da 0x13642c0819905a2)) (q (w 0x392003c0010022 0x1e42818003045a 0x2400081630b02 0x1426582ab05a2) (w 0xcca001c0070962 0x53411740078a22 0x63c1f381d7073e 0x115c01b8307054a))) (q (q (w 0xd6c0e1807908f2 0x33405e84b10896 0xbbc1638001016e 0x4426c856109aa) (w 0x142658003099a 0x4e00484c1002a 0xdec05081ab020d 0x2c006805f0326)) (q (w 0xaa40778585060e 0x232005c2ef058e 0x17c1c781270056 0x10040de81bb02f6) (w 0x4c40e7800701e6 0x1e425881990032 0xbc009800b08f2 0x158426a824905de)))) (q (w 0x142658003099a 0xaa426084d909a2 0x4400a800f0002 0xb94000c0630012) (w 0x1738001067e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2298295 : (runProg 5 (evenMask 217) (s2298295,get4 s2298295 0) p2298295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h44 h59 h64 h91 h105 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2298295 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1817 u97 97) u107 107),Z3879,(R (R u1 Z18 1) u5 5)⟩,⟨Z521,Z2383,Z4031,Z521⟩,⟨Z936,(R u127 Z2837 127),Z936,Z936⟩,⟨Z1435,Z3341,Z1435,Z1435⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1933 101),(R Z3924 u91 91),(R u65 Z118 65)⟩,⟨Z708,Z2560,(R Z4058 u91 91),Z708⟩,⟨Z1026,(R u59 (R u57 Z3014 57) 59),Z1026,Z1026⟩,⟨Z1520,Z3521,Z1520,Z1520⟩⟩,⟨⟨Z183,(R u101 Z2000 101),Z3952,Z183⟩,⟨Z787,(R (R Z2644 u113 113) u123 123),(R Z4104 u107 107),Z787⟩,⟨(R u21 Z1130 21),(R (R Z3207 u122 122) u125 125),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u127 Z1583 127),Z3654,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z471,(R u106 (R u105 Z2150 105) 106),(R Z3998 u107 107),Z471⟩,⟨Z829,Z2688,Z4144,Z829⟩,⟨Z1231,Z3301,Z1231,Z1231⟩,⟨Z1750,Z3778,Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z1844 u44 44),Z3897,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨(R (R Z588 u28 28) u44 44),(R u127 Z2428 127),(R Z4040 u107 107),(R (R Z588 u28 28) u44 44)⟩,⟨Z962,(R u127 Z2849 127),Z962,Z962⟩,⟨Z1440,Z3434,Z1440,Z1440⟩⟩,⟨⟨Z149,(R u101 Z1938 101),Z3931,Z149⟩,⟨Z722,Z2579,(R Z4062 u91 91),Z722⟩,⟨(R u85 Z1060 85),(R (R Z3100 u122 122) u123 123),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1539,Z3566,Z1539,Z1539⟩⟩,⟨⟨Z293,Z2028,Z3966,Z293⟩,⟨Z793,Z2660,Z4111,Z793⟩,⟨(R u85 Z1170 85),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1600 u91 91),Z3665,(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩,⟨⟨Z499,Z2329,Z4004,Z499⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u85 Z2736 85) 101),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3307,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1754,Z3823,Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1868 u108 108),Z3906,(R u65 Z67 65)⟩,⟨Z603,(R (R Z2460 u44 44) u64 64),Z4047,Z603⟩,⟨(R Z983 u91 91),(R Z2883 u64 64),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1504,Z3460,Z1504,Z1504⟩⟩,⟨⟨Z158,(R u37 Z1974 37),Z3937,Z158⟩,⟨Z753,(R (R Z2589 u113 113) u122 122),(R Z4069 u107 107),Z753⟩,⟨(R u85 Z1068 85),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1545,Z3614,Z1545,Z1545⟩⟩,⟨⟨Z401,Z2046,Z3977,Z401⟩,⟨Z804,Z2675,(R Z4127 u107 107),Z804⟩,⟨Z1189,(R u127 Z3292 127),Z1189,Z1189⟩,⟨(R (R Z1631 u28 28) u64 64),Z3756,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z504 106),(R u106 Z2366 106),Z4014,(R u106 Z504 106)⟩,⟨Z899,Z2793,Z899,Z899⟩,⟨Z1328,Z3322,Z1328,Z1328⟩,⟨(R Z1761 u97 97),Z3829,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1889 101),Z3918,(R u1 Z102 1)⟩,⟨Z621,(R Z2484 u108 108),(R Z4053 u91 91),Z621⟩,⟨(R Z1014 u28 28),Z2899,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1513,Z3510,Z1513,Z1513⟩⟩,⟨⟨Z174,(R u101 Z1995 101),Z3946,Z174⟩,⟨Z782,Z2630,Z4075,Z782⟩,⟨(R u85 Z1107 85),(R (R Z3184 u58 58) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1553,Z3618,Z1553,Z1553⟩⟩,⟨⟨Z405,Z2051,(R Z3986 u91 91),Z405⟩,⟨Z818,Z2681,(R Z4131 u107 107),Z818⟩,⟨Z1200,(R u127 Z3296 127),Z1200,Z1200⟩,⟨Z1712,Z3762,Z1712,Z1712⟩⟩,⟨⟨Z516,(R u106 Z2373 106),(R Z4024 u107 107),Z516⟩,⟨Z925,Z2802,Z925,Z925⟩,⟨Z1358,Z3331,Z1358,Z1358⟩,⟨Z1801,Z3861,Z1801,Z1801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1818,Z3881,(R u65 Z19 65)⟩,⟨Z522,Z2389,Z4032,Z522⟩,⟨Z941,Z2838,Z941,Z941⟩,⟨Z1436,Z3417,Z1436,Z1436⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1934 101),Z3925,(R u65 Z127 65)⟩,⟨Z713,(R (R Z2562 u49 49) u58 58),(R Z4059 u91 91),Z713⟩,⟨Z1029,(R u59 (R u57 Z3015 57) 59),Z1029,Z1029⟩,⟨Z1532,Z3524,Z1532,Z1532⟩⟩,⟨⟨Z186,Z2009,Z3953,Z186⟩,⟨Z789,(R (R Z2646 u113 113) u123 123),Z4105,Z789⟩,⟨(R u85 Z1156 85),(R u127 Z3245 127),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u127 Z1589 127),Z3656,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩,⟨⟨Z473,(R (R (R u106 Z2169 106) u108 108) u122 122),Z4000,Z473⟩,⟨(R u21 (R u1 Z836 1) 21),Z2696,Z4145,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1288,Z3302,Z1288,Z1288⟩,⟨Z1751,Z3780,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1845,Z3900,(R u1 Z44 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2430 u107 107) u109 109),Z4042,(R (R Z589 u28 28) u44 44)⟩,⟨Z969,(R u127 Z2850 127),Z969,Z969⟩,⟨(R Z1441 u91 91),Z3436,(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z150,(R u101 Z1939 101),Z3932,Z150⟩,⟨Z723,Z2583,(R Z4063 u91 91),Z723⟩,⟨(R u85 Z1061 85),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1542,Z3568,Z1542,Z1542⟩⟩,⟨⟨Z331,Z2030,(R Z3971 u107 107),Z331⟩,⟨Z794,Z2663,(R Z4124 u107 107),Z794⟩,⟨(R u85 Z1171 85),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1606,Z3668,Z1606,Z1606⟩⟩,⟨⟨(R u106 Z500 106),Z2332,Z4008,(R u106 Z500 106)⟩,⟨Z883,(R u101 (R u85 Z2742 85) 101),Z883,Z883⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3308,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u106 Z1755 106),Z3825,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1869 u108 108),(R Z3908 u107 107),(R u65 Z69 65)⟩,⟨Z605,(R (R Z2461 u44 44) u64 64),Z4048,Z605⟩,⟨Z989,(R Z2884 u64 64),Z989,Z989⟩,⟨Z1507,Z3501,Z1507,Z1507⟩⟩,⟨⟨Z159,(R u101 Z1985 101),Z3938,Z159⟩,⟨Z754,(R (R Z2591 u113 113) u122 122),Z4070,Z754⟩,⟨(R u85 Z1069 85),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1546,Z3615,Z1546,Z1546⟩⟩,⟨⟨Z402,Z2048,Z3982,Z402⟩,⟨Z805,Z2676,(R Z4128 u107 107),Z805⟩,⟨Z1193,(R u127 Z3293 127),Z1193,Z1193⟩,⟨(R (R Z1632 u28 28) u64 64),Z3759,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),(R u106 Z2367 106),(R Z4018 u91 91),(R u106 Z505 106)⟩,⟨Z901,Z2796,Z901,Z901⟩,⟨(R (R Z1337 u89 89) u122 122),Z3323,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z1765,Z3830,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3919,(R u1 Z104 1)⟩,⟨Z622,(R Z2486 u108 108),(R (R Z4055 u91 91) u107 107),Z622⟩,⟨(R Z1015 u28 28),(R u59 (R u57 Z3002 57) 59),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1515,Z3512,Z1515,Z1515⟩⟩,⟨⟨Z176,(R u101 Z1996 101),Z3947,Z176⟩,⟨Z783,Z2639,Z4076,Z783⟩,⟨(R u85 Z1108 85),Z3198,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1554,Z3619,Z1554,Z1554⟩⟩,⟨⟨(R u1 Z408 1),Z2052,Z3988,(R u1 Z408 1)⟩,⟨Z819,Z2682,Z4133,Z819⟩,⟨Z1201,(R u127 Z3297 127),Z1201,Z1201⟩,⟨Z1724,Z3763,Z1724,Z1724⟩⟩,⟨⟨Z518,(R u106 Z2374 106),Z4025,Z518⟩,⟨Z929,Z2803,Z929,Z929⟩,⟨(R u59 Z1360 59),Z3333,(R u59 Z1360 59),(R u59 Z1360 59)⟩,⟨Z1810,Z3874,Z1810,Z1810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1842 u44 44),Z3895,(R u65 Z22 65)⟩,⟨(R (R (R Z562 u73 73) u91 91) u107 107),(R u127 Z2416 127),(R Z4034 u91 91),(R (R (R Z562 u73 73) u91 91) u107 107)⟩,⟨Z944,Z2839,Z944,Z944⟩,⟨Z1438,Z3432,Z1438,Z1438⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1935 101),Z3928,(R u65 Z130 65)⟩,⟨Z719,(R (R Z2563 u49 49) u58 58),(R Z4060 u91 91),Z719⟩,⟨Z1039,Z3096,Z1039,Z1039⟩,⟨Z1533,Z3525,Z1533,Z1533⟩⟩,⟨⟨Z187,Z2011,Z3958,Z187⟩,⟨Z790,Z2647,Z4106,Z790⟩,⟨(R u85 Z1166 85),(R u127 Z3246 127),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u127 Z1595 127),Z3658,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨(R Z484 u42 42),Z2188,Z4001,(R Z484 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u21 Z2710 21) 37),Z4146,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1305,Z3303,Z1305,Z1305⟩,⟨(R u106 Z1752 106),Z3782,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1848,(R Z3902 u91 91),(R u65 Z64 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z2435,Z4043,(R (R Z590 u28 28) u44 44)⟩,⟨Z972,(R Z2880 u64 64),Z972,Z972⟩,⟨(R u85 Z1475 85),Z3437,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z155,(R u101 Z1941 101),Z3935,Z155⟩,⟨Z747,Z2586,Z4065,Z747⟩,⟨(R u85 Z1062 85),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1543,Z3570,Z1543,Z1543⟩⟩,⟨⟨Z335,Z2031,Z3972,Z335⟩,⟨Z796,Z2666,(R Z4125 u107 107),Z796⟩,⟨Z1182,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z1182,Z1182⟩,⟨(R (R Z1628 u28 28) u64 64),Z3670,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z501 106),Z2343,Z4010,(R u106 Z501 106)⟩,⟨Z896,Z2753,Z896,Z896⟩,⟨(R (R Z1314 u28 28) u58 58),Z3309,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u106 Z1756 106),Z3827,(R u106 Z1756 106),(R u106 Z1756 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1870 u108 108),Z3909,(R u65 Z71 65)⟩,⟨(R Z614 u108 108),Z2477,(R Z4050 u91 91),(R Z614 u108 108)⟩,⟨(R Z1011 u28 28),(R Z2885 u64 64),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1510,Z3505,Z1510,Z1510⟩⟩,⟨⟨Z160,(R u101 Z1986 101),Z3943,Z160⟩,⟨Z775,Z2594,Z4071,Z775⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1547,Z3616,Z1547,Z1547⟩⟩,⟨⟨Z403,Z2049,Z3984,Z403⟩,⟨Z807,Z2677,(R Z4129 u107 107),Z807⟩,⟨Z1195,(R u127 Z3294 127),Z1195,Z1195⟩,⟨Z1644,Z3760,Z1644,Z1644⟩⟩,⟨⟨(R Z506 u73 73),(R u106 Z2368 106),Z4019,(R Z506 u73 73)⟩,⟨Z903,Z2797,Z903,Z903⟩,⟨(R (R Z1338 u89 89) u122 122),Z3325,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z1770,Z3832,Z1770,Z1770⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1905,Z3921,(R u65 Z116 65)⟩,⟨Z647,(R Z2487 u108 108),(R Z4056 u91 91),Z647⟩,⟨Z1017,(R u59 (R u57 Z3003 57) 59),Z1017,Z1017⟩,⟨Z1516,Z3514,Z1516,Z1516⟩⟩,⟨⟨Z180,(R u101 Z1997 101),Z3949,Z180⟩,⟨Z784,(R (R Z2641 u113 113) u123 123),Z4077,Z784⟩,⟨(R u85 Z1109 85),(R (R Z3205 u122 122) u125 125),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1558,Z3620,Z1558,Z1558⟩⟩,⟨⟨Z459,Z2058,Z3994,Z459⟩,⟨Z822,Z2683,Z4137,Z822⟩,⟨Z1202,(R u127 Z3298 127),Z1202,Z1202⟩,⟨Z1728,Z3764,Z1728,Z1728⟩⟩,⟨⟨Z519,(R Z2379 u109 109),Z4026,Z519⟩,⟨Z930,Z2806,Z930,Z930⟩,⟨(R (R Z1362 u25 25) u28 28),Z3337,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R Z1813 u97 97) u107 107),Z3875,(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1843 u44 44),Z3896,(R u65 Z26 65)⟩,⟨Z565,(R u127 Z2418 127),Z4038,Z565⟩,⟨Z945,(R u127 Z2840 127),Z945,Z945⟩,⟨Z1439,Z3433,Z1439,Z1439⟩⟩,⟨⟨Z141,(R u101 Z1937 101),(R Z3930 u107 107),Z141⟩,⟨Z721,(R Z2567 u58 58),(R Z4061 u91 91),Z721⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1536,Z3564,Z1536,Z1536⟩⟩,⟨⟨Z287,Z2019,(R Z3965 u91 91),Z287⟩,⟨Z791,Z2659,Z4110,Z791⟩,⟨(R u85 Z1168 85),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u127 Z1599 127),Z3660,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z2192 u41 41) u44 44),Z4002,(R u106 Z498 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u21 Z2716 21) 37),Z4162,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3306,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨(R u106 Z1753 106),Z3783,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1865 u108 108),Z3903,(R u65 Z65 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z2458 u44 44) u64 64),Z4046,(R (R Z591 u28 28) u44 44)⟩,⟨Z981,(R Z2881 u64 64),Z981,Z981⟩,⟨Z1500,Z3439,Z1500,Z1500⟩⟩,⟨⟨Z156,Z1958,Z3936,Z156⟩,⟨Z749,(R (R Z2588 u113 113) u122 122),Z4067,Z749⟩,⟨(R u85 Z1066 85),Z3158,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1544,Z3572,Z1544,Z1544⟩⟩,⟨⟨(R Z349 u69 69),Z2042,Z3973,(R Z349 u69 69)⟩,⟨Z797,Z2674,(R Z4126 u107 107),Z797⟩,⟨Z1187,(R u127 Z3291 127),Z1187,Z1187⟩,⟨(R (R Z1629 u28 28) u64 64),Z3716,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),Z2345,Z4012,(R u106 Z503 106)⟩,⟨Z898,Z2764,Z898,Z898⟩,⟨Z1326,Z3321,Z1326,Z1326⟩,⟨(R u106 Z1758 106),Z3828,(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩⟩,⟨⟨⟨Z88,(R u37 (R Z1888 u5 5) 37),Z3914,Z88⟩,⟨(R Z617 u108 108),(R Z2482 u108 108),(R Z4051 u91 91),(R Z617 u108 108)⟩,⟨(R Z1013 u28 28),Z2893,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1512,Z3509,Z1512,Z1512⟩⟩,⟨⟨Z161,(R u101 Z1987 101),(R Z3945 u91 91),Z161⟩,⟨Z777,Z2626,Z4073,Z777⟩,⟨(R u85 Z1104 85),(R (R Z3182 u61 61) u64 64),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1550,Z3617,Z1550,Z1550⟩⟩,⟨⟨Z404,Z2050,(R Z3985 u91 91),Z404⟩,⟨Z817,Z2678,(R Z4130 u107 107),Z817⟩,⟨Z1199,(R u127 Z3295 127),Z1199,Z1199⟩,⟨Z1656,Z3761,Z1656,Z1656⟩⟩,⟨⟨Z512,(R u106 Z2372 106),Z4022,Z512⟩,⟨Z922,Z2798,Z922,Z922⟩,⟨(R (R Z1339 u89 89) u122 122),Z3328,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z1797,Z3854,Z1797,Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u101 Z1932 101),Z3922,(R u65 Z117 65)⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z2541,(R Z4057 u91 91),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,⟨Z1023,(R u59 (R u57 Z3013 57) 59),Z1023,Z1023⟩,⟨Z1519,Z3515,Z1519,Z1519⟩⟩,⟨⟨Z182,(R u101 Z1998 101),(R Z3951 u107 107),Z182⟩,⟨Z785,(R (R Z2642 u113 113) u123 123),(R Z4083 u107 107),Z785⟩,⟨(R u85 Z1111 85),(R (R Z3206 u122 122) u125 125),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1559,Z3653,Z1559,Z1559⟩⟩,⟨⟨Z462,(R u106 (R u105 Z2148 105) 106),(R Z3997 u107 107),Z462⟩,⟨Z823,Z2687,Z4139,Z823⟩,⟨Z1220,(R u127 Z3300 127),Z1220,Z1220⟩,⟨(R u106 Z1749 106),Z3776,(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩,⟨⟨Z520,Z2382,Z4030,Z520⟩,⟨Z932,(R Z2832 u63 63),Z932,Z932⟩,⟨Z1433,Z3339,Z1433,Z1433⟩,⟨(R Z1814 u97 97),Z3876,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2298295 ok2298295)
