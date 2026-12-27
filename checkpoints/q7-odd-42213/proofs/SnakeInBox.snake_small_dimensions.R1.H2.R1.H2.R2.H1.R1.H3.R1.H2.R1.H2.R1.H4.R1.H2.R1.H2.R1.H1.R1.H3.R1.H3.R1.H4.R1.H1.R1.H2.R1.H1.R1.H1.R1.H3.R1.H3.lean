import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 16107044971) (lf 97318121808009) (lf 97318121808009)) (lf 13758931085) (lf 132506789388489)) (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (lf 11879686313) (lf 1794259) (lf 62129856946257)) (node (node (lf 711652314142883974) (lf 10603749406) (lf 711652314142883974) (lf 711652314142883974)) (lf 16980091067) (lf 12839492372788972978204) (lf 16712122600)) (node (node (lf 53328528793617) (lf 15772057652) (lf 53328528793617) (lf 53328528793617)) (lf 118211393167559) (lf 15504023779) (lf 3293443))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (lf 1532067) (lf 14966989007) (lf 876643)) (node (node (lf 7674638256168252833928) (lf 123154966773776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074901) (lf 52232641470535) (lf 1007735)) (node (node (lf 1269787) (lf 548899) (lf 1269787) (lf 1269787)) (lf 4228243487) (lf 53332690001999) (lf 68726792364093)) (node (node (lf 123705863938201) (lf 1597547) (lf 123705863938201) (lf 123705863938201)) (lf 40136939708425) (lf 1044961022799544484) (lf 3391773))) (node (node (node (lf 40133315338245) (lf 3285391) (lf 40133315338245) (lf 40133315338245)) (lf 12684992653) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (lf 11437512784544167936022) (lf 9076798001593970114710) (lf 2056403)) (node (node (lf 33537319477275) (lf 1335403) (lf 33537319477275) (lf 33537319477275)) (lf 1548465) (lf 123710025097375) (lf 14093884496544902398014)) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (lf 114912455598217) (lf 1908841) (lf 3211569))) (node (node (node (lf 110512261177481) (lf 3424633) (lf 110512261177481) (lf 110512261177481)) (lf 12819226767) (lf 123709085556937) (lf 110620845065368920025317422)) (node (node (lf 2080579607) (lf 13087506460) (lf 2080579607) (lf 2080579607)) (lf 12685107355) (lf 14967087323) (lf 991351)) (node (node (lf 86441664234464075638292494) (lf 125355600674856) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 11953832472922519257092) (lf 53332555800657) (lf 16980582641)) (node (node (lf 88859811084653856798556166) (lf 15772418144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1794243) (lf 57731139051561) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 1044931881915957412) (lf 16912449643) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1695823) (lf 128108474212521)) (node (node (lf 927837190414786694) (lf 3539327) (lf 927837190414786694) (lf 927837190414786694)) (lf 16174686377) (lf 14698569875) (lf 13577312605488242360368)) (node (node (lf 18143619768329) (lf 123155906297886) (lf 18143619768329) (lf 18143619768329)) (lf 12685058205) (lf 14832853149) (lf 8389615675)) (node (node (lf 53328528744465) (lf 139650057355316) (lf 53328528744465) (lf 53328528744465)) (lf 118210990497927) (lf 107598678076773038304280644) (lf 3391749))) (node (node (node (lf 10134610055) (lf 3391845) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 16040714439) (lf 2056427)) (node (node (lf 10403094675) (lf 136349106503696) (lf 10403094675) (lf 10403094675)) (lf 103915996995749) (lf 103366625961301253300994070) (lf 1007715)) (node (node (lf 10404369013426501156891) (lf 13422362659) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 17114325179) (lf 53332689936415) (lf 14020088513050138345532)) (node (node (lf 123705863905425) (lf 16643981379) (lf 123705863905425) (lf 123705863905425)) (lf 99135754527527676485877828) (lf 108203214782563847118798918) (lf 3195173))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 62127843418129) (lf 130307497500845)) (node (node (lf 10268876947) (lf 10201423896) (lf 10268876947) (lf 10268876947)) (lf 335897) (lf 66526426882121) (lf 1728691)) (node (node (lf 51129505521685) (lf 16643981347) (lf 51129505521685) (lf 51129505521685)) (lf 1597507) (lf 140202699579599) (lf 17114816751)) (node (node (lf 88253503491431971867082756) (lf 123159664394326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8560226109437932765320) (lf 57731273498665) (lf 3473717))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 132505178579089) (lf 132507192058063)) (node (node (lf 5838675991) (lf 125354795368476) (lf 5838675991) (lf 5838675991)) (lf 9224227824150620029082) (lf 16846151899) (lf 7986798679)) (node (node (lf 122606218076311) (lf 131952670539816) (lf 122606218076311) (lf 122606218076311)) (lf 15369576645) (lf 106389051217826615441096736) (lf 2072817)) (node (node (lf 127005338427527) (lf 139653010145376) (lf 127005338427527) (lf 127005338427527)) (lf 5436448837) (lf 66527500509225) (lf 3375433)))) (node (node (node (node (lf 106663500726406) (lf 3277149) (lf 106663500726406) (lf 106663500726406)) (node (lf 385059) (lf 136355548954736) (lf 385059) (lf 385059)) (lf 5436465167) (lf 136904835670185)) (node (node (lf 114908697059465) (lf 9663963152) (lf 114908697059465) (lf 114908697059465)) (lf 483379) (lf 14765670548) (lf 16175145169)) (node (node (lf 84628054144109948558278664) (lf 131951999451166) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16980091037) (lf 16980353229) (lf 16980599003)) (node (node (lf 123705863954589) (lf 14362894422) (lf 123705863954589) (lf 123705863954589)) (lf 127007486173319) (lf 107598678076771388835266596) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3539301) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 16040714383) (lf 62129722662957)) (node (node (lf 12013723795) (lf 86871619387416) (lf 12013723795) (lf 12013723795)) (lf 99517749035156) (lf 103367511432038389123694614) (lf 811059)) (node (node (lf 102815008776339) (lf 15033172003) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866527) (lf 69825364418591) (lf 139105067180221)) (node (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (lf 99135754527527676485861384) (lf 108203214782563297027211302) (lf 3375401))) (node (node (node (lf 84122371432583) (lf 3539313) (lf 84122371432583) (lf 84122371432583)) (lf 3154436111) (lf 62128917192721) (lf 69826572574823)) (node (node (lf 99516339658901) (lf 138548666662936) (lf 99516339658901) (lf 99516339658901)) (lf 8120606761) (lf 53332287234073) (lf 8121131061)) (node (node (lf 121506840682651) (lf 17046683683) (lf 121506840682651) (lf 121506840682651)) (lf 811075) (lf 9371954918371161194702) (lf 140203773386943)) (node (node (lf 125906229502117) (lf 15772336214) (lf 125906229502117) (lf 125906229502117)) (lf 12175328519692063703106) (lf 66527500755017) (lf 3473719))) (node (node (node (lf 112161729937549) (lf 3391869) (lf 112161729937549) (lf 112161729937549)) (lf 62125695672337) (lf 8265082710607389065360) (lf 140203773452463)) (node (node (lf 5838659591) (lf 131951865233436) (lf 5838659591) (lf 5838659591)) (lf 68723570860061) (lf 1810525) (lf 16712130791)) (node (node (lf 8191210140627843104918) (lf 12080144436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 47834058006599) (lf 12986944727638820388896) (lf 2040033)) (node (node (lf 26940786663461) (lf 136354743648356) (lf 26940786663461) (lf 26940786663461)) (lf 7315497029) (lf 128108608659625) (lf 3490121)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3408225) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1532077) (lf 139654620758136) (lf 1532077) (lf 1532077)) (lf 7449862223) (lf 9150666052578913616040)) (node (node (lf 7674566190327676371080) (lf 9664225296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 837768498751226002) (lf 1761367) (lf 1007733)) (node (node (lf 87971199107220) (lf 11274616867) (lf 87971199107220) (lf 87971199107220)) (lf 1564735) (lf 1826911) (lf 16846119099)) (node (node (lf 10805829777) (lf 15302418532) (lf 10805829777) (lf 10805829777)) (lf 8486466157489704943750) (lf 128108474179749) (lf 3375385))) (node (node (node (lf 40133315338247) (lf 3457383) (lf 40133315338247) (lf 40133315338247)) (lf 15906250925) (lf 62127843434569) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 516119) (lf 999917328870719638) (lf 2023651)) (node (node (lf 981886983952629915) (lf 15435874339) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564861) (lf 123710025195679) (lf 2089087)) (node (node (lf 1351843) (lf 125357748158536) (lf 1351843) (lf 1351843)) (lf 128107132035271) (lf 8781695141208057757862) (lf 3260715))) (node (node (node (lf 110511187370119) (lf 3473779) (lf 110511187370119) (lf 110511187370119)) (lf 16040468655) (lf 114912858284177) (lf 69826572574767)) (node (node (lf 810733705035423890) (lf 10940022812) (lf 810733705035423890) (lf 810733705035423890)) (lf 1531963) (lf 6376104027) (lf 2023543)) (node (node (lf 8117288054694580748428) (lf 13087604776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1859779) (lf 9371954918370892693662) (lf 17114800353)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 1925325) (lf 62129454227529) (lf 3178813))) (node (node (node (lf 87420906365063) (lf 3506557) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 1728595) (lf 8855513644349823500462)) (node (node (lf 118208171548823) (lf 10603487262) (lf 118208171548823) (lf 118208171548823)) (lf 68723570745373) (lf 68725987057741) (lf 16577781975)) (node (node (lf 18144022470681) (lf 123157382692916) (lf 18144022470681) (lf 18144022470681)) (lf 56630687948871) (lf 1013431976714698912) (lf 3187075)) (node (node (lf 3288670217) (lf 131956831289446) (lf 3288670217) (lf 3288670217)) (lf 15906513101) (lf 136904835915977) (lf 3260747))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 128104984289445) (lf 16108052592) (lf 128104984289445) (lf 128104984289445)) (lf 15906611405) (lf 132506789388457)) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (lf 11879686289) (lf 1728659) (lf 13577312605488510992464)) (node (node (lf 963853893275631750) (lf 13087522846) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916399665309) (lf 15101305051) (lf 2056315)) (node (node (lf 18143888220177) (lf 131953475846196) (lf 18143888220177) (lf 18143888220177)) (lf 127007486189767) (lf 8634112179769926238370) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 1925307) (lf 16040730831) (lf 1941739)) (node (node (lf 1204243) (lf 126453501706256) (lf 1204243) (lf 1204243)) (lf 3557072917) (lf 52232641470487) (lf 974947)) (node (node (lf 17044376608787) (lf 1597475) (lf 17044376608787) (lf 17044376608787)) (lf 8523341871) (lf 69825498701911) (lf 14020088513050675347548)) (node (node (lf 10805813393) (lf 1925315) (lf 10805813393) (lf 10805813393)) (lf 48933703852103) (lf 1062975421309026468) (lf 3522845))) (node (node (node (lf 40133852209157) (lf 3309935) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 10182836931263069331474) (lf 123155503644696) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 434217) (lf 53332287348809) (lf 2056371)) (node (node (lf 51129505521691) (lf 1925283) (lf 51129505521691) (lf 51129505521691)) (lf 1548449) (lf 140202699612375) (lf 14093884496544365527102)) (node (node (lf 55528357437477) (lf 136352864600136) (lf 55528357437477) (lf 55528357437477)) (lf 128106595131529) (lf 62129454243941) (lf 3326257))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 132505178579145) (lf 110621361578709332567638062)) (node (node (lf 47830836387863) (lf 109961632350236) (lf 47830836387863) (lf 47830836387863)) (lf 12819325083) (lf 14832853203) (lf 8523800679)) (node (node (lf 86441664369572614550798358) (lf 126455112319016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11953940561512599404548) (lf 53332555735073) (lf 16980582625)) (node (node (lf 96218610196615) (lf 131956428636256) (lf 96218610196615) (lf 96218610196615)) (lf 1925339) (lf 66528037642313) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 16913358972) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 927837191354318991) (lf 83572547584016) (lf 927837191354318991) (lf 927837191354318991)) (lf 132503030800529) (lf 14161584277) (lf 13577312604388730732592)) (node (node (lf 1677910025) (lf 125354929586206) (lf 1677910025) (lf 1677910025)) (lf 16980091061) (lf 15101305037) (lf 8523833435)) (node (node (lf 88521357631641) (lf 13422362691) (lf 88521357631641) (lf 88521357631641)) (lf 127007083520135) (lf 107598678076773038304280612) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3424613) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 13893165199) (lf 1941613)) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (lf 99517816152213) (lf 103367511432038939215151126) (lf 1007699)) (node (node (lf 87421711769747) (lf 13423108168) (lf 87421711769747) (lf 87421711769747)) (lf 12819226783) (lf 69825498701855) (lf 114852565098911132447113276)) (node (node (lf 15100813465) (lf 16644595832) (lf 15100813465) (lf 15100813465)) (lf 99135164195684672269221896) (lf 108203214782563847118798886) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 99516339626131) (lf 15771828248) (lf 99516339626131) (lf 99516339626131)) (lf 991273) (lf 48934106505241) (lf 1126035161941164210)) (node (node (lf 51131384602653) (lf 16644333688) (lf 51131384602653) (lf 51131384602653)) (lf 565315) (lf 122609976598687) (lf 17114816735)) (node (node (lf 99517413531813) (lf 125358687682646) (lf 99517413531813) (lf 99517413531813)) (lf 1044945627757707400) (lf 66528037642343) (lf 3506485))) (node (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (lf 62125695688745) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 5838659603) (lf 126454307012636) (lf 5838659603) (lf 5838659603)) (lf 1548349) (lf 14967070875) (lf 974951)) (node (node (lf 122606218076303) (lf 136350717116456) (lf 122606218076303) (lf 122606218076303)) (lf 15369609413) (lf 12986944728738600517664) (lf 2072801)) (node (node (lf 783718705347707014) (lf 126459138850916) (lf 783718705347707014) (lf 783718705347707014)) (lf 6241787981) (lf 132506789404901) (lf 3408201)))) (node (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380318609442) (lf 138554572243056) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 6375989319) (lf 9150666052579048063176)) (node (node (lf 114909770817673) (lf 10939924496) (lf 114909770817673) (lf 114909770817673)) (lf 12550840499) (lf 14094467220) (lf 16174948529)) (node (node (lf 88520954929301) (lf 136350046027806) (lf 88520954929301) (lf 88520954929301)) (lf 103915996946589) (lf 14832738461) (lf 16980598971)) (node (node (lf 88521357598865) (lf 15033172035) (lf 88521357598865) (lf 88521357598865)) (lf 127008023044231) (lf 107598678076773038304034852) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3359079) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 8781650092566125265038) (lf 68727060930637)) (node (node (lf 14161207443) (lf 10200834072) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 135804653068487) (lf 679987)) (node (node (lf 120407194820755) (lf 15033720928) (lf 120407194820755) (lf 120407194820755)) (lf 140200551768223) (lf 105785658228184424664121374) (lf 16980484285)) (node (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (lf 114912455614661) (lf 128108608413863) (lf 3162411))) (node (node (node (lf 92918464454791) (lf 3359091) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 10537345173) (lf 139648178307096) (lf 10537345173) (lf 10537345173)) (lf 8120606745) (lf 66526963769369) (lf 8389566565)) (node (node (lf 121506572230797) (lf 17046986878) (lf 121506572230797) (lf 121506572230797)) (lf 1614019) (lf 8265145767599913156766) (lf 9408965512754617893054)) (node (node (lf 810742502202319010) (lf 131955757547606) (lf 810742502202319010) (lf 810742502202319010)) (lf 1695949) (lf 66527500754985) (lf 3522871))) (node (node (node (lf 112161730035853) (lf 3416479) (lf 112161730035853) (lf 112161730035853)) (lf 62125695639569) (lf 8855446076609906966672) (lf 131407143362735)) (node (node (lf 87421443301523) (lf 136349911810076) (lf 87421443301523) (lf 87421443301523)) (lf 33538661785629) (lf 68725987057755) (lf 16712130775)) (node (node (lf 8191210140627843104910) (lf 13087703092) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 56630151028807) (lf 15101321425) (lf 1974497)) (node (node (lf 3288670247) (lf 138553766936676) (lf 3288670247) (lf 3288670247)) (lf 7315628109) (lf 136905372803303) (lf 3162443)))) (node (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 1433763) (lf 139654889193596) (lf 1433763) (lf 1433763)) (lf 7449731087) (lf 1925227)) (node (node (lf 7674638247921714299016) (lf 13087408144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 52232775721043) (lf 958563)) (node (node (lf 84122707067016) (lf 11275624488) (lf 84122707067016) (lf 84122707067016)) (lf 4228341791) (lf 53332690034775) (lf 9372081034554964132026)) (node (node (lf 15100813471) (lf 15435874371) (lf 15100813471) (lf 15100813471)) (lf 1646665) (lf 130307497435301) (lf 3473689))) (node (node (node (lf 40133852209159) (lf 3506535) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 62128917192783) (lf 68726792233005)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 319511) (lf 1108007568553951382) (lf 2023635)) (node (node (lf 981886983818403986) (lf 15436374118) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564849) (lf 123710025162959) (lf 69826438225983)) (node (node (lf 1368227) (lf 126457259802696) (lf 1368227) (lf 1368227)) (lf 114912455614601) (lf 9076843046387410583718) (lf 3309867))) (node (node (node (lf 110512261111943) (lf 3252619) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 1237015) (lf 92369446043676) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 6241869907) (lf 8523817079)) (node (node (lf 8117414157133615939732) (lf 109962437656616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1613893) (lf 1843297) (lf 2089209)) (node (node (lf 6912548903) (lf 125359358771296) (lf 6912548903) (lf 6912548903)) (lf 1695939) (lf 62129454227497) (lf 3350935))) (node (node (node (lf 113809185431687) (lf 3539325) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 6107619411) (lf 9372026984762365821102)) (node (node (lf 118207768879239) (lf 10940039198) (lf 118207768879239) (lf 118207768879239)) (lf 11658617006051033448476) (lf 53332555702301) (lf 2039929)) (node (node (lf 18144022470673) (lf 125356405981236) (lf 18144022470673) (lf 18144022470673)) (lf 56630687883271) (lf 1859683) (lf 3195139)) (node (node (lf 89464347790445215167578120) (lf 136354877866086) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14027432077) (lf 136904835915945) (lf 3293515))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408215) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447385737) (lf 16643981419) (lf 128104447385737) (lf 128104447385737)) (lf 14832738445) (lf 136904835899593)) (node (node (lf 113810124955783) (lf 3473791) (lf 113810124955783) (lf 113810124955783)) (lf 16174686381) (lf 14698602707) (lf 13577312605488510992432)) (node (node (lf 963857191810515078) (lf 109961766567966) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100906021045) (lf 123709890977949) (lf 8523849851)) (node (node (lf 53328528777241) (lf 136351522422836) (lf 53328528777241) (lf 53328528777241)) (lf 113812943986823) (lf 1876069) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 14027448463) (lf 1958123)) (node (node (lf 82814444134824463330082835) (lf 15771762704) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852171285) (lf 52232641372183) (lf 974931)) (node (node (lf 32437673631771) (lf 1335363) (lf 32437673631771) (lf 32437673631771)) (lf 8523341855) (lf 53332690001951) (lf 14020088513050675347516)) (node (node (lf 15100813469) (lf 16107044931) (lf 15100813469) (lf 15100813469)) (lf 57729796874311) (lf 1062977070777794724) (lf 3522847))) (node (node (node (lf 40134925950981) (lf 3342703) (lf 40134925950981) (lf 40134925950981)) (lf 15906218125) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 125354526933016) (lf 86321931657363) (lf 86321931657363)) (lf 434201) (lf 66526963769431) (lf 1859795)) (node (node (lf 51129237069837) (lf 16107044899) (lf 51129237069837) (lf 51129237069837)) (lf 1450145) (lf 122610245099679) (lf 14093884494345342271550)) (node (node (lf 55528894341157) (lf 138551887888456) (lf 55528894341157) (lf 55528894341157)) (lf 1044949476249747652) (lf 66527500755045) (lf 3375413))) (node (node (node (lf 756688309946753158) (lf 3473785) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040452239) (lf 132506252353741) (lf 110621361574202983892762670)) (node (node (lf 1677910023) (lf 117658213859356) (lf 1677910023) (lf 1677910023)) (lf 12550824091) (lf 16846135515) (lf 8523800663)) (node (node (lf 86441664369572614550765582) (lf 11275165736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 13758963909) (lf 53332287299617) (lf 2072825)) (node (node (lf 127005338443943) (lf 136354475212896) (lf 127005338443943) (lf 127005338443943)) (lf 1053962173398220994) (lf 66528037642281) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957384) (lf 17046683755) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6376005711) (lf 136905372803241)) (node (node (lf 1187857) (lf 85771570872336) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 14832672917) (lf 16175177937)) (node (node (lf 2214797333) (lf 126454441230366) (lf 2214797333) (lf 2214797333)) (lf 12684992669) (lf 16980386013) (lf 8523833403)) (node (node (lf 88521357631633) (lf 13423370312) (lf 88521357631633) (lf 88521357631633)) (lf 127008023109831) (lf 107598382910851810972958756) (lf 3514795))) (node (node (node (lf 13355835527) (lf 3457381) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 16040845519) (lf 68727060930661)) (node (node (lf 14161191059) (lf 139647641436176) (lf 14161191059) (lf 14161191059)) (lf 103366241173668) (lf 103367511405016791359471638) (lf 1007667)) (node (node (lf 102815008792731) (lf 14362001443) (lf 102815008792731) (lf 102815008792731)) (lf 17114325167) (lf 69825364451415) (lf 14020088509751603462204)) (node (node (lf 8264866511433774596240) (lf 16912449603) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 99135754527523827993837576) (lf 108203214755541699262988326) (lf 3326245))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 53331750363153) (lf 9298240007368015970476)) (node (node (lf 10537312403) (lf 131951596797976) (lf 10537312403) (lf 10537312403)) (lf 991257) (lf 66526426882073) (lf 8389599349)) (node (node (lf 85837127663781805736280084) (lf 16912449571) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 581699) (lf 140202699579551) (lf 17114783983)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 1044949476249747592) (lf 62129454243913) (lf 3522869))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 132505178546321) (lf 140203907735727)) (node (node (lf 2080563207) (lf 10469859356) (lf 2080563207) (lf 2080563207)) (lf 33539064504349) (lf 14698569883) (lf 974935)) (node (node (lf 7010483411371519295630) (lf 138549740404776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1026932878649893058) (lf 12986944728738600452128) (lf 16712081633)) (node (node (lf 1035923583015338118) (lf 15772450916) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7315529805) (lf 136904835916005) (lf 3424585)))) (node (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1433773) (lf 139654083887216) (lf 1433773) (lf 1433773)) (lf 7449731143) (lf 8855486620552901755048)) (node (node (lf 114910844690577) (lf 92368640737296) (lf 114910844690577) (lf 114910844690577)) (lf 12148170899) (lf 120960373522580) (lf 8892402629997261095088)) (node (node (lf 84122774184073) (lf 138549069316126) (lf 84122774184073) (lf 84122774184073)) (lf 139100905971885) (lf 16980353181) (lf 17114816731)) (node (node (lf 10805829785) (lf 15033983072) (lf 10805829785) (lf 10805829785)) (lf 7896134315035445444742) (lf 125909316706469) (lf 3391763))) (node (node (node (lf 7305658333200028598407) (lf 3408231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 1712209) (lf 68727060930605)) (node (node (lf 12013756563) (lf 10939990040) (lf 12013756563) (lf 12013756563)) (lf 103366241058964) (lf 135804653068439) (lf 111830139851395718072385586)) (node (node (lf 837756402579759250) (lf 15301640227) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019321196232862) (lf 105785658223678075989245982) (lf 16980353213)) (node (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (lf 128106595147973) (lf 9076870068535266394310) (lf 3195179))) (node (node (node (lf 110510650499207) (lf 3391859) (lf 110510650499207) (lf 110510650499207)) (lf 7449600047) (lf 123709085573321) (lf 62129856897071)) (node (node (lf 12147957909) (lf 86871887822876) (lf 12147957909) (lf 12147957909)) (lf 8120508441) (lf 66526426767385) (lf 8389566517)) (node (node (lf 121508719730829) (lf 98967321215016) (lf 121508719730829) (lf 121508719730829)) (lf 1630403) (lf 9371954918371161194654) (lf 17114833145)) (node (node (lf 1026915284316102818) (lf 136353804124246) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1679555) (lf 57731273269289) (lf 3227961))) (node (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (lf 11215841098488869093392) (lf 8855446076609906933904) (lf 140203773255855)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 68723570810925) (lf 53332555816989) (lf 17114783975)) (node (node (lf 8191210140627843072142) (lf 109963242962996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 56630687899719) (lf 15101305041) (lf 1144052860462170336)) (node (node (lf 26940786663433) (lf 139653278580836) (lf 26940786663433) (lf 26940786663433)) (lf 14027432133) (lf 132506789404873) (lf 3195211)))) (node (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 100949364644900102929432590) (lf 893035)) (node (node (lf 7674638256168252850316) (lf 109960827043856) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661834789) (lf 48934106587207) (lf 958547)) (node (node (lf 87971199107208) (lf 12080021539) (lf 87971199107208) (lf 87971199107208)) (lf 8523341883) (lf 69825498701915) (lf 2072701)) (node (node (lf 88521223381137) (lf 15436636262) (lf 88521223381137) (lf 88521223381137)) (lf 44535120453701) (lf 1062977070778040516) (lf 3522841))) (node (node (node (lf 40134925950983) (lf 3178861) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 53331750412305) (lf 110016824881924623630434348)) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (lf 4228276263) (lf 1108003719927611542) (lf 2023603)) (node (node (lf 981886983952621714) (lf 876579) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564833) (lf 140202833862871) (lf 14093884496544902529118)) (node (node (lf 1466531) (lf 13422649416) (lf 1466531) (lf 1466531)) (lf 128106595147913) (lf 9076870068535266164902) (lf 3326251))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 123709085573265) (lf 69826438291503)) (node (node (lf 1677910035) (lf 98966515908636) (lf 1677910035) (lf 1677910035)) (lf 4094124083) (lf 6241869851) (lf 8121147495)) (node (node (lf 8117414157133615890572) (lf 117659019165736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 55530505183301) (lf 53332690051153) (lf 2089201)) (node (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (lf 1794255) (lf 66527500738633) (lf 3547567))) (node (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (lf 11879702673) (lf 5839151123) (lf 1974385)) (node (node (lf 118208171532435) (lf 92369580261406) (lf 118208171532435) (lf 118208171532435)) (lf 12685107381) (lf 68725987057693) (lf 13872496543863466164312)) (node (node (lf 53328528793629) (lf 126455917625396) (lf 53328528793629) (lf 53328528793629)) (lf 98530627489893313900199942) (lf 6913040483) (lf 3227907)) (node (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 14832738501) (lf 128108608430249) (lf 3342667))))) (node (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 792726454291169416) (lf 16644923512) (lf 792726454291169416) (lf 792726454291169416)) (lf 15906480269) (lf 136904835899561)) (node (node (lf 113811198828687) (lf 3506559) (lf 113811198828687) (lf 113811198828687)) (lf 11879653521) (lf 14430134419) (lf 13577312605488510795824)) (node (node (lf 1253401) (lf 117658348077086) (lf 1253401) (lf 1253401)) (lf 12685058221) (lf 16980353243) (lf 8389615707)) (node (node (lf 53328528777233) (lf 138550545711156) (lf 53328528777233) (lf 53328528777233)) (lf 127008023060679) (lf 59930162274341) (lf 3375365))) (node (node (node (lf 13355786375) (lf 3375461) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 14966972615) (lf 1925347)) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (lf 93091568025196665124454420) (lf 103367511432038939215151174) (lf 974899)) (node (node (lf 50029859676187) (lf 1597603) (lf 50029859676187) (lf 50029859676187)) (lf 12819325087) (lf 69825498701903) (lf 14020088513050675216444)) (node (node (lf 10805780625) (lf 16107724912) (lf 10805780625) (lf 10805780625)) (lf 57729259986953) (lf 1892455) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 53331750395921) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 126454038577176) (lf 99516071190675) (lf 99516071190675)) (lf 991285) (lf 53332287348761) (lf 1859763)) (node (node (lf 51131384569883) (lf 16107462768) (lf 51131384569883) (lf 51131384569883)) (lf 104466222547104) (lf 140202699612319) (lf 115457101795695841518534718)) (node (node (lf 55528894275589) (lf 139651399532616) (lf 55528894275589) (lf 55528894275589)) (lf 936859236700815496) (lf 57731273498697) (lf 3391797))) (node (node (node (lf 900812294115631238) (lf 3506553) (lf 900812294115631238) (lf 900812294115631238)) (lf 8781505959783715618958) (lf 123709085556881) (lf 140203907735783)) (node (node (lf 47830433718279) (lf 123155772080156) (lf 47830433718279) (lf 47830433718279)) (lf 16845856923) (lf 14832853147) (lf 1040503)) (node (node (lf 105014032031895) (lf 15771959336) (lf 105014032031895) (lf 105014032031895)) (lf 125907840344261) (lf 12986944728738600517712) (lf 16980517089)) (node (node (lf 127004935774343) (lf 138553498501216) (lf 127004935774343) (lf 127004935774343)) (lf 1679437) (lf 62129453998121) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 17047576702) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 7449747535) (lf 132506789159081)) (node (node (lf 26940249612297) (lf 86871082516496) (lf 26940249612297) (lf 26940249612297)) (lf 434227) (lf 14765670596) (lf 132507057660081)) (node (node (lf 2214797321) (lf 15771877406) (lf 2214797321) (lf 2214797321)) (lf 16980091053) (lf 15101304989) (lf 17114833147)) (node (node (lf 10805829789) (lf 14362001475) (lf 10805829789) (lf 10805829789)) (lf 118211393151111) (lf 107598678058756990325784612) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3506533) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 14966972559) (lf 62129722662989)) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (lf 103366241173652) (lf 103367511432038939215052822) (lf 811091)) (node (node (lf 120407194837147) (lf 14362632278) (lf 120407194837147) (lf 120407194837147)) (lf 17114325151) (lf 69825364418639) (lf 16980598973)) (node (node (lf 1335331) (lf 16913031292) (lf 1335331) (lf 1335331)) (lf 99135754527527676485877768) (lf 108203214782563847118569510) (lf 3211559))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 62127843385361) (lf 1957999)) (node (node (lf 12147925139) (lf 136349643374616) (lf 12147925139) (lf 12147925139)) (lf 3557105689) (lf 66526963769417) (lf 8121131109)) (node (node (lf 85837127663781805736230924) (lf 16912769148) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 680003) (lf 140202699514015) (lf 17114718431)) (node (node (lf 125906229469349) (lf 14362173526) (lf 125906229469349) (lf 125906229469349)) (lf 1044949476249731208) (lf 62129454243881) (lf 3359031))) (node (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672361) (lf 8855446076609906966728) (lf 140203773452495)) (node (node (lf 5838725143) (lf 15771861020) (lf 5838725143) (lf 5838725143)) (lf 68723570860085) (lf 9224371956933029675162) (lf 17114800375)) (node (node (lf 8191075032088930599054) (lf 139649252048936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1630279) (lf 12986944728738332016672) (lf 2040049)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 6241755205) (lf 128108608659657) (lf 3457353)))) (node (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 1417379) (lf 138555109113976) (lf 1417379) (lf 1417379)) (lf 5302181903) (lf 9150666052579047833768)) (node (node (lf 6493974569610265067656) (lf 98965710602256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 14765555860) (lf 974965)) (node (node (lf 720660063086346376) (lf 139648580960286) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971869) (lf 9298167940976811278492) (lf 17114816699)) (node (node (lf 123705863954585) (lf 15301640259) (lf 123705863954585) (lf 123705863954585)) (lf 8486430125394151096454) (lf 130307766132933) (lf 3178773))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 53331750412361) (lf 68726792429645)) (node (node (lf 14161240211) (lf 92369177608216) (lf 14161240211) (lf 14161240211)) (lf 516135) (lf 1108007568553951430) (lf 2056439)) (node (node (lf 981871590655615122) (lf 15302156388) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819341473) (lf 123710025195735) (lf 1139548160517701820)) (node (node (lf 811043) (lf 123158724870216) (lf 811043) (lf 811043)) (lf 110514274869385) (lf 9076870068535266394278) (lf 3244331))) (node (node (node (lf 92919001325703) (lf 3424627) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 12147990677) (lf 10469269532) (lf 12147990677) (lf 12147990677)) (lf 1405189057927249944) (lf 1794139) (lf 7852564533)) (node (node (lf 6936696433977169445004) (lf 11274838056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1728707) (lf 9371954918371161129118) (lf 2089213)) (node (node (lf 1026919682631049378) (lf 138552827412566) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1794253) (lf 66528037642341) (lf 3326265))) (node (node (node (lf 43432789811215) (lf 3473789) (lf 43432789811215) (lf 43432789811215)) (lf 11879702697) (lf 8855446076609772716176) (lf 9372026984762366017710)) (node (node (lf 87421443301511) (lf 139648446742556) (lf 87421443301511) (lf 87421443301511)) (lf 68723570810909) (lf 68725718605853) (lf 17114783959)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 47833655336967) (lf 15101304993) (lf 3162371)) (node (node (lf 3288670245) (lf 15772467302) (lf 3288670245) (lf 3288670245)) (lf 14832771277) (lf 132506789404841) (lf 3244363)))) (node (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 14027448519) (lf 909419)) (node (node (lf 7674638256168252850312) (lf 117657408552976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074917) (lf 52232775721031) (lf 958515)) (node (node (lf 87971199090824) (lf 12080930868) (lf 87971199090824) (lf 87971199090824)) (lf 69823216705567) (lf 53332690034719) (lf 68727732019261)) (node (node (lf 10805813401) (lf 1925187) (lf 10805813401) (lf 10805813401)) (lf 57729259987013) (lf 1062977070778040484) (lf 3277083))) (node (node (node (lf 13745036271621) (lf 3211631) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 62127843434513) (lf 139104396091621)) (node (node (lf 15944596496389) (lf 109961363914776) (lf 15944596496389) (lf 15944596496389)) (lf 4228177943) (lf 1108007568553853078) (lf 2056419)) (node (node (lf 1286173) (lf 1925155) (lf 1286173) (lf 1286173)) (lf 12685025441) (lf 123710025162911) (lf 14093884496544902529086)) (node (node (lf 1859747) (lf 15772221512) (lf 1859747) (lf 1859747)) (lf 128107132035269) (lf 9076870067985174806694) (lf 3178801))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 132505178595473) (lf 69826438094895)) (node (node (lf 47830433718291) (lf 10469531676) (lf 47830433718291) (lf 47830433718291)) (lf 12819341499) (lf 104576584825608357357961242) (lf 8121147479)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (lf 55530236715013) (lf 53332690051105) (lf 2089185)) (node (node (lf 6912532487) (lf 15033262176) (lf 6912532487) (lf 6912532487)) (lf 1925327) (lf 66527500738601) (lf 3178821))) (node (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (lf 16174686383) (lf 1761491) (lf 62129856946281)) (node (node (lf 118208171532423) (lf 98966650126366) (lf 118208171532423) (lf 118208171532423)) (lf 12685107357) (lf 68725718491165) (lf 16712130793)) (node (node (lf 53328528793625) (lf 12080472116) (lf 53328528793625) (lf 53328528793625)) (lf 98531217785703672605851654) (lf 106993846205060452603936802) (lf 3252619)) (node (node (lf 92919941079177) (lf 139653412798566) (lf 92919941079177) (lf 92919941079177)) (lf 15906480325) (lf 136905372803301) (lf 3359055))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28761ba84c3094d 0x287e1bc8521094d 0x1d02510c0510021 0x1b9c1928a238e0a) (w 0xca41968224944b 0x1a9435587408653 0x20a64398828944f 0x1a942544a299092)) (q (w 0x100403844a9895e 0x28ae18482ae895f 0x28b637b8549096d 0x1f3a517c87f1005) (w 0x14ac51247cf90fe 0x28ce43988709463 0x28de3918a359032 0x18dc27c8a398ad6))) (q (q (w 0x22613280889477 0x28f635e86c70b6d 0x26a51fc6510e7d 0x29061f2807300f6) (w 0x1a9e35386b30955 0x12ea359c6c10921 0x291607c8a438dee 0x21f2523c0c70021)) (q (w 0x292e4378a4990fe 0x1b9429887270e82 0x3dc0084a4d8e0a 0x3bc2564a4f81e6) (w 0x12e435d84be94a3 0x294e29d83810973 0x1c8c52aca331091 0x1dc44f34a578d06)))) (q (q (q (w 0x89252dc76514b3 0x47252ec3270656 0x15f42d44a5f832a 0x206443987a094c3) (w 0x21f443f885c8f43 0x299606a849094c7 0x299e4f2819b1225 0x29a63ad87651435)) (q (w 0x2422535c86d0fe9 0x474536c1ab032a 0x29c6197816c94df 0x29ce468875711a5) (w 0x21f453ac87f102d 0x1ad253cc56f14ef 0x1c02429c79110a6 0x29f62fc8a7b8de2))) (q (q (w 0x262423f854d1485 0x1a2253fc97711fe 0xe2401a4a818b96 0x2a163ab8a189507) (w 0x2022543ca69142e 0x163a544c839109e 0x18242ce4a8b8d5e 0x29d653a8802951b)) (q (w 0x208440f4a8f894e 0x221c548c56d103f 0x2a561c384bc9527 0x1cf254bc53f0975) (w 0x2a6e2538a998d56 0x221a538c19514e1 0xd94247478d8f1a 0x2a7e15c8740953b))))) (q (q (q (q (w 0x1bdc2a68389097d 0x73c4f68224897f 0x12e2550c1b90396 0x78c1124aa38712) (w 0x2a9e43f886e954b 0x892554c0d511b9 0xd9424b4aab8502 0x2abe0c5816e955b)) (q (w 0x2ac637786f313b1 0x211a559c0d512a9 0x2ade4198ab590fe 0x46a55cc0d51309) (w 0x3544c44abb81aa 0x2afe06a8982957b 0xf443dd88150ff5 0xa541574ac18426))) (q (q (w 0x42562c0cf1587 0x106c54d4ac7819e 0x18443804417882e 0x2a6e1c480108837) (w 0x1ef610987850f79 0x2862564c47f0921 0x15345224acb8dca 0x15b453b8a24948b)) (q (w 0x2aa60698aa8959b 0xf32567c5150921 0x1f1a568c3cb07ea 0x26ac00847c790e6) (w 0xe2425e4ad39296 0x23342eb88c495ab 0x2b660d5897895af 0x272254dc3551535)))) (q (q (q (w 0xa241074adb8356 0x82a56fc1cf15bb 0x2182570c1b90376 0x140c1f24ae390c6) (w 0x2b9e29f84b895cb 0x209c574c87f1065 0x2bb6385874095d7 0x21f23ddc7bb0425)) (q (w 0x1d145408ab5956a 0x2ad439f4a818ca2 0x2bc60f3820c95df 0x72c1074af38bfa) (w 0x289c2554af58502 0x1e44401887d15ef 0x1e46262856f102e 0x2be607d80f50021))) (q (q (w 0x89401782770419 0x2b840588293020a 0x34408f4afb95ea 0x240c0084afd833e) (w 0x3ec07a890391f6 0x293c4834aff81f2 0x2bfe57f892f1322 0x1e420a7c4fd029d)) (q (w 0xa2410647918a46 0x218c43a4b018c1e 0x16ce2d98a7a9607 0x1b2a582c4fd0e4d) (w 0x144c5564b0789ca 0x2c2e01b811e9613 0x472586c1870ad9 0x21243454b0f80be)))))) (q (q (q (q (q (w 0x2c4e27887269623 0x1c6a58ac47f0975 0x87c10e84e90e96 0x2c665258724962f) (w 0x96e12d8257068d 0x109c58dc4eb0aa1 0x168258ec17502da 0x1c643654b1f86d2)) (q (w 0xf44535883e8e33 0xea2591c6611643 0x13c42474b2586b6 0x201e4318806964f) (w 0x2cae2538b299106 0x206c3f6c8630fd9 0x15bc597c3af165b 0x1edc42d877c9663))) (q (q (w 0x8fc3264b33800a 0x83a59ac59d0b42 0x8e63268239047e 0xc1618283150449) (w 0x1c9a59bca370acd 0x1c9a3c5c78b10e2 0x2ce62b88871946a 0x162a59dc85b0fed)) (q (w 0x148c2534b3d8d52 0xa4c1124b3f8dca 0x2d0e322859c9683 0x1d025a2c17702e9) (w 0x1e143c14b4794ee 0x1e1614a80b88f07 0x2d26443881f0acd 0x202a5a5ca310a56)))) (q (q (q (w 0x32c5614b4d9042 0x2d3e22585709587 0x15aa5a8c8710ad5 0x1c5c1124b5394ea) (w 0x1fc641087f096ab 0x15ba3cec78f0f39 0x1df4002482188a2 0x4b40b8477d8efe)) (q (w 0x1c6624287188eff 0x1f4a5abc3f10e45 0x2cb41d54b598f1e 0xa540084b5b8ae2) (w 0x2d7e0f2822496bb 0x25ec316876f1305 0x1dbc316896896c3 0xeba5b2c96116c7))) (q (q (w 0x1f325b3c44b0bce 0x2ccc109478f8f1e 0x2cce31587228f9b 0xea25b4cb2d0ae1) (w 0x1edc1094b6b8896 0x2db635587228f6f 0xf425b7c6a90b11 0xbf411247f78fee)) (q (w 0xc4c181822496e3 0xc4e427884c8607 0x15c4345884d903a 0x2dd659683a896e7) (w 0x1c542a3812f09dd 0x2de641487ea96ef 0x1fba5bdc23b055d 0x1e6e3cd87ef909e))))) (q (q (q (q (w 0x227214cc0b50531 0x167a5bec44b08a2 0x1ddc0024b7f8c8e 0x4ac0b847778ef2) (w 0x9a417583468ef3 0x202c3c6873c9703 0x202e0c2856a8f1b 0x25725aac62916a9)) (q (w 0x6641a34b838592 0x2e1e2788490970b 0x6ec0f54b898176 0x2e36095815a9717) (w 0x15ba5c7c037013d 0x25ba5c8c4a914ea 0x1d4a5c9c95d0a46 0x1bc2374b958662))) (q (q (w 0x2e5e0ce8097013e 0x11ba5ccc0db022d 0x2e6e04f809707f6 0x2d425cec12f02b5) (w 0x2e7e36a82f702fa 0x1b2a5d0c62d0e45 0x1c925d1c2e705ca 0x159a5d2c63505ea)) (q (w 0x29d42b34ba78882 0xf4453588129753 0x1c5c5ca45358a6a 0x2e56031811e94d7) (w 0x2dc25d5c6ab094d 0x13f459b4b71860e 0x1cf455a8684975b 0x16841ff859e975f)))) (q (q (q (w 0x2ece23f84929763 0x1a125dac87f104d 0x1abc2d44aef95de 0xeba5dcc4ad176f) (w 0x1f404f4bbb889e 0x2efe328873c977b 0x2f0609281271581 0x163c5e1cbb510f9)) (q (w 0x2f1e55a8688978b 0x218c4414bc98e7a 0x1154235867a9797 0x17b42c085ba979b) (w 0x1b40ae4bcf8de2 0x2f4e338822497a3 0x12da5eacb031055 0x14dc25b4bd78a76))) (q (q (w 0x11fc25e4bd9890a 0x2f762418ad297b7 0x2dc25efc4810275 0x8925f0c30b1416) (w 0x20ca5f1c2ff061a 0x16ac3928833954e 0x1c02553c57d0c5a 0x2a242564be58c0a)) (q (w 0x1b4c5534be78b5e 0xa4c0ea82ac954f 0x1e6c0884be98432 0x10a433d479b875e) (w 0x196c32e8ac097d7 0xda45ee849297db 0x16b25eec94b158e 0xd545634bef8d5e))))))) (q (q (q (q (q (q (w 0x2fc62fc8700958f 0x20dc34288631095 0x2fce0ec85aa9097 0x212e316884b0b55) (w 0x2a9a5fac0250239 0x212a5fbc7050ca2 0x2892425c57d0ca2 0x1ab41604bf98a62)) (q (w 0x213c44187d10e8e 0x1d1e41b883910c6 0x1a123e8caeb0b15 0x1aa42d44bfb9452) (w 0x2ffe06a82b097fb 0x1f7435887d30581 0x2fe43a388890b56 0x1d1e19280ef0a62))) (q (q (w 0x162a3e9c8631055 0x18e40e1872b17aa 0x166415841c38da6 0x20da415c0d50926) (w 0x1c145e44bcb9796 0x300640484a69793 0x70a41cc84f1071 0xb0c4c441c385f2)) (q (w 0x301603a8bc09807 0x20b2603c62d0e49 0x13c424b482d909e 0x30262f68700909f) (w 0x3541574c0b8de2 0x4640638a20981b 0x21820d4c1a9023a 0x1bf439388619606)))) (q (q (q (w 0x12b2581c6cd0e0a 0x28bc42e4c0f97de 0xdd437e84a91823 0x2cc0084c138992) (w 0x298c37e4c158922 0x1bf460884aa982f 0x306e09682e89833 0x307636d8c171445)) (q (w 0xb2460fc2cb119d 0x2fd2611c7711843 0x96c0f58bf5805e 0x4620f5c1ab03de) (w 0x2740334c258356 0x142c2ba8bdd00e6 0x2d741588c1503aa 0x275260ac11f1356))) (q (q (w 0x293c57c891317f2 0x7bc60a4c279356 0x30a618483070356 0x2dc412e8257005e) (w 0xb2c0d58119140e 0x2ae20f5c1eb01aa 0xdd44e04c2b8536 0x2ed44014c2d93a6)) (q (w 0xb2c50348038b1e 0x30be01385ba976b 0x124a608cc110df9 0xb2c50b4c3181aa) (w 0x1a2a619c7710ed6 0x30a252ac72314aa 0x6ac08f80230682 0x2d765ae82ae9853))))) (q (q (q (q (w 0x2f7601189ab17b9 0x30d6158829515a5 0x16042dc85991861 0x1ec40fd81db13f6) (w 0x4443e80b310fe 0x99461a81c1184e 0x8c5ae8b711852 0x6ac615811f006e)) (q (w 0x7ee3af8a191356 0x34457e802316b9 0x2be41ca47b18612 0x2d746148bdd0856) (w 0x7ec0188a47023e 0x26ac5da81ab03d6 0x2ae408f41fb8ee2 0xbac58c487d8536))) (q (q (w 0x275448982b517f2 0x26ac5278af903aa 0x27c431686d30e0a 0xcd41a34af9822a) (w 0xad411a8a4f1633 0x2be410a8219060e 0x7bc0fd887d022a 0x1dcc50889ab0356)) (q (w 0x7ee3af87711432 0xa6c0fd8ab90231 0x2ef20fdc7710356 0x4d4277487d8682) (w 0x11545e683e5043a 0x1adc35d85730aea 0x16ec2dc83cd15a2 0x31c5238a4f0062)))) (q (q (q (w 0x6ac08e8afd023e 0x2f7408c45738ebe 0x7ac2b98059148e 0x270c4fd89f10b02) (w 0x17042f385cf0bb6 0x6ac4d58a1103f6 0xb2c3b98771176a 0x7ee36382ac83d7)) (q (w 0x167a2b9c6f50b75 0x35408f4a4783f6 0x2be622783b0949f 0x30c25dec6c70561) (w 0xa541584bcd88fe 0x1e0e3c1800497bb 0x12e2613c6f50b6d 0x1c1452a4c298a6e))) (q (q (w 0x17ac37c85ba94ab 0x1241d84c2b8b02 0x7ae0f58c32986b 0x22b2619c8490d05) (w 0x22a261bca1504e6 0x19443a34c3984e6 0x28440d48c388e8f 0x3bc48841a99356)) (q (w 0x30ee1ba85ae9873 0x124404083fd15c9 0xc1c5b88c150926 0x8c5108b5d0166) (w 0x26ac3d88a07023e 0x22a455c87710356 0x1dcc50881a904e6 0x9a414d81ef0ee2)))))) (q (q (q (q (q (w 0x1e404f41a983d6 0x6a616581a883d7 0xac23d8c57d0b55 0x193c3a949ab96f6) (w 0x2b962be85ac9443 0x2ca42554b5d86ea 0x2d763748b5c96f7 0x305644582731199)) (q (w 0x1b94328837517cd 0x124c1b481d497cf 0x9cc5094c3d8562 0x132c4e14c3f9156) (w 0x310e31689109883 0x1d1a622c2c9119d 0x6a461147478dda 0x16bc5e587448353))) (q (q (w 0x308e37283750ca2 0x2ffa41bc863106d 0x6a4623c1b9037a 0x312416488b49893) (w 0xc0411241a98352 0x1b3460e430f861e 0x31262c085b4983b 0x26123d2c7dd0f49)) (q (w 0x1dc4625c2c30596 0x1c1439f41a98352 0x22e416a8984989b 0xb4416788ce989f) (w 0x1b7c5654c4f989e 0xf4459d87e09597 0x3146077890c9677 0x752629c2950209)))) (q (q (q (w 0x10c40444c55847a 0x31560dc8c548113 0xe62314c6290e35 0x189433c439986aa) (w 0x19de31286768cf3 0x160a1cbc355072d 0xd541ca458386b2 0xdb61a9836c872b)) (q (w 0x19ea0f6c1bb03d9 0x188c325467b8c4a 0x1936311864c8c97 0x74a0eac1b903a9) (w 0x6e40eb41d38372 0xa66172829883af 0x2faa172c6f30e01 0x344515471b8c4a))) (q (q (w 0x18f630e863c97d7 0x78262bc6bd055d 0xd2c1b141e18366 0xdf61a6837c86c7) (w 0x7221bfc34d06fd 0x187c33141c98362 0xd861a583608cc7 0x1982332c61f0cc9)) (q (w 0x18842bf46618c3e 0x12fe07f84be8aff 0x2d72579c05b15e5 0x1ba450e4b5d8b8e) (w 0x287e3748a1e943b 0x8e2581c6db1605 0x8845f442398c46 0x212e2e1884a97d3))))) (q (q (q (q (w 0x28ea5fbc5c317ed 0x1b745404a3b8da6 0x105e29784169503 0x2e7a3c8c6df0f21) (w 0x1ba46094b9f89fa 0x308e2e68c229827 0x2fb25f3c5cd17cd 0x170c5534bed8c3e)) (q (w 0x29060058a40954f 0x123c0c7810009 0x1e2400c40058ef6 0x663c380188ef7) (w 0x84a052c7950149 0x1ed410947878f66 0x84e3dc82128f13 0xf423cac7f307a1))) (q (q (w 0x1fe41e847b38fea 0x1ee63fd83d08f6b 0x10721e8c7fd07a1 0x203c26f441d8ffe) (w 0x15fe412857e89bf 0x1ad23f9c8550d69 0x216435a47f590ae 0x107643f841c8d6b)) (q (w 0x2923bdc8730ef5 0x21cc3f940a590e6 0x1fd643187f48fe7 0x1e1a3d1c7dd0f45) (w 0x21ac3ca478790d6 0x1ea643687a88f2b 0x1e22002c86d0009 0x21b43d9478990da)))) (q (q (q (w 0x1eae42d87aa8f67 0x1f823eac85b0fa9 0x216c3f347dd90b6 0x84e42082128fc3) (w 0x1f8a3dac8410f69 0x20543c047e3902a 0x1ee640a87b88f03 0x1f0a3d6c7db0f59)) (q (w 0x1f6c3eb47c38fb6 0x1f6e4d180108faf 0x421edc3db0021 0xd4c008435786ae) (w 0x1f9e491801086a7 0x423fcc9a10021 0xd5400843498692 0xd661ac801086ab))) (q (q (w 0x421eac3d50021 0x256400843e187c2 0x1ff64cc80108ff7 0x423ffc98d0021) (w 0x26cc008480f935e 0x20964d38010902b 0x42420c9910021 0x22f40084855933a)) (q (w 0x21664ca801090af 0x4242dc9730021 0x238400848639136 0x3e00783e48023) (w 0xf92435c92707c9 0x250c435400b8016 0x1f6e4a187da87cb 0xa622c1c1bf0b05)))))))) (q (q (q (q (q (q (q (w 0x6bc3f34299837a 0x1fe64a087f88fcf 0xd621a4c9250691 0x6dc2bf4359837e) (w 0x1fee48d87fa8aff 0x1ffa3fec9370ff9 0x253c40747ff9256 0x20564a98814901f)) (q (w 0x2102412c9471049 0x24ec42a4841925e 0x215e45a885690ab 0x216a42cc93310b1) (w 0x224c431485b923e 0x4646c801090c7 0x2fda425c6e31095 0x1b9420b486b8dc6))) (q (q (w 0x21b62e88c12882f 0x1434248848306ad 0x18041b483ce90e7 0x26ac0ea487f88d6) (w 0x2b4a44dc2b11127 0x22f6503800b001e 0x1c8a470c6d3180d 0x28cc0b188e1028e)) (q (w 0x2fe444488810f4a 0x18b43828531064a 0x82c11a81d69247 0x79c2fe8af3046b) (w 0x250e0e78bdc924f 0xf324acc0c90ff5 0x25f24b9c46b0c1e 0x1df24c6c97506ea)))) (q (q (q (w 0x12ac254847d06ee 0x260c328897c9323 0x260c2eb897a932b 0x175c2f189b89333) (w 0x17142eb89f8933b 0x1b3436789f29343 0x269e24183529347 0x25ea4d7c49714ca)) (q (w 0x25ea4d9c6cf0da2 0x248a5eec9750bba 0x30140b249238da6 0x1de0b2807702c6) (w 0x2d3a5fbc35b0929 0x31540ae4b4f89a2 0x1aa43914c05856a 0x1b4c4148a330b16))) (q (q (w 0x304e22583b0980f 0x8925b4cb690761 0x1df262cc28304fa 0xc641a340dd81ba) (w 0x19440ed85aa98b7 0x14745764c5d8afa 0x10ec22283d098bf 0x318e317868298c3)) (q (w 0x1ec2632c6c10979 0xa4c60d4c6783b6 0x31ae3ce885098d3 0x31b624380fd0171) (w 0x32e065812b052a 0x252c5038c591151 0x2fa65f48c5898df 0x27c2638ca770ad5))))) (q (q (q (q (w 0x15aa639c5e50bb6 0x150c45e4c758a3a 0x31d627a8c7498ef 0xf1c200828300e5) (w 0x1ca141c099013e 0x76c2d64c798802 0xc94295874498f7 0x31fe1c283c698fb)) (q (w 0x124262ec6e718b9 0x320e28a8c8181ae 0x2a72642c3811459 0x2a454d4c878a22) (w 0x150c2778491096e 0x321464388bd0a0e 0x1bdc387847f1296 0x152c2a288bc8e1f))) (q (q (w 0x322e05e87809913 0x16a2646c62b0d05 0x1d02647c57d0ca2 0x162c49a431f863e) (w 0x372648c1b1036e 0x3fc55140dd81ca 0x22243d2816281cb 0x324e31685889547)) (q (w 0xd2c1a88997135a 0x325e38288e0992b 0xdb217dc7d905f5 0x57424a84018802) (w 0x3fc56a47d981ae 0xbc4384872695ab 0x326e37b87529933 0x327607e80ff15a5)))) (q (q (q (w 0x327e125824d0e7d 0x3286125824d0e89 0x18743ca883d0c79 0x114c3ca88009947) (w 0x1be41c384b688a7 0x3296310858a9003 0x2192653c7c307a1 0x10642d44ca9905a)) (q (w 0xfa41b04cab8826 0x32be2be8588995b 0x32c61f783f30b25 0x282650487571419) (w 0x2b92659c47f0929 0x103c39e4ae58dba 0x329265ac5270ade 0x8ac3924ca58c3a))) (q (q (w 0x11fc6404cb78c72 0x32ee5b787249973 0x32da65ec437075d 0x1ff265fc639167a) (w 0x2a52660c00f0016 0x1b743d84cc388fe 0x331e3f88866998b 0x2f86185894f17c1)) (q (w 0x12520f5c19903d5 0xd4a664c47f01ae 0x1c3439f4ccb8372 0x124c1fe8516999b) (w 0x334641c8864999f 0x334e03f845f0139 0x198266ac00f06a9 0x2c4204661908a)))))) (q (q (q (q (q (w 0xec2422c9d1001e 0x335e2b78b2d965a 0xa5406789ab1879 0x336e23f84c099b3) (w 0x1d0a597cb2f0ae1 0x2f2c3a1c7450d42 0x33763738c670e8b 0x322664e8c890971)) (q (w 0x1caa633c6eb18cd 0x8a4115858b0d52 0x28cc41486d3045a 0x337e1af83ac8e57) (w 0x1622670c5111179 0x18dc1f4872317aa 0x11fc4004ce38da6 0x115c23188bc9003))) (q (q (w 0x339e1fe836c99cb 0x33c674c4910926 0x31c66388a2299d7 0x33b648a852b1435) (w 0x12ec25b80310201 0x33c63828b5099df 0x1ee2679c00b1995 0x1fda67ac5270a3a)) (q (w 0x288a67bc5270a3a 0x15344804cf99492 0x20742b44cfb9362 0x33f61ad8cd68ad3) (w 0x11ba67fc4290ea5 0x9fc1124d01883e 0x6e41564285850a 0x1b0c1584d03837a)))) (q (q (q (w 0x341e1c984bc9a0b 0x42596cb2d0acd 0xc2415a4d0981ae 0x34363828b369a17) (w 0x343e46c83091a05 0x33561c0838919a9 0x2092688c6eb18f5 0x344e501800f0016)) (q (w 0x1c8a68ac84d0ad9 0x1541e64d178e0e 0x34260678d089a33 0x16ec2da825f1715) (w 0xf3456884729a37 0x347e31385829a3b 0x124a3a5c74b0d95 0xed41aa8d21819e))) (q (q (w 0x15aa691c47f0712 0x8c1e34d25903e 0x1ec40f886849a4f 0xd5a694c3130b16) (w 0x29dc39e4d2b890e 0x10d42b64d2d8ad6 0x34c6382873c9a5f 0x34ce62a86c90565)) (q (w 0x19ea69ac0e1120d 0x32e446d4d378846 0x11fc69184b69a73 0xd7431b85889a47) (w 0x13444e14d3b8da6 0xffc1b64d3d89a6 0x35061b783aa9a7f 0xdf2655ccab0add))))) (q (q (q (q (w 0x102c2d4401f803e 0x262a655ccab081e 0x350e1a6834b0752 0x1bf26a2c543096d) (w 0x16cc2db4d4795c6 0x352637785b38b6a 0x1fea6a5c0af0279 0x23f26a6c0f301ee)) (q (w 0x207c4334d4f8a4a 0x7526a9c56b1aa3 0x3bc57b4d5586d2 0x1b64377896f064a) (w 0x35661b484929aaf 0x6146adc4fd1471 0x357e3b789689abb 0x6246b0c44d0add))) (q (q (w 0x3596039809c9ac7 0x359e328870514ad 0x2eba6b4c7f31101 0x2ebe37186510e0a) (w 0x47a6b5ca3311c1 0x32408c4d6d80be 0x248e07789229adf 0x2bbe316870515dd)) (q (w 0x47406380590ff5 0x2cc66c4d718232 0x2acc08f80590ff6 0x246c16389551ae2) (w 0x2ce0d5877112d6 0x29326b8cab30231 0x12c434e89af09e2 0x258c4418375100e)))) (q (q (q (w 0x25742988c0b17f2 0x2c407a88fd1136 0x36c48d87fb01e6 0x30c26b9c6e70046) (w 0x1dc44b54d758d92 0x6ac08f8ab3058e 0x35de0d5811e9567 0xe5a6bcc2c712d5)) (q (w 0x3e454b4d7b804e 0x30be0128c2e952f 0x25a26bec35b1861 0x35fe4ad85e30ee6) (w 0x29245fc8d4d11f9 0x35c46bf86fd10ba 0x25b436681ab058e 0x1d7c4b786db0ed6))) (q (q (w 0x2cc4ad895d0992 0x3d43fd40b392d6 0x2cc1638d710046 0x1dc455981ab12d6) (w 0x48428c816e8167 0x61c226814d0ada 0x84028895b112a 0x23f407b811d00b2)) (q (w 0x1e8c524881f1462 0x1c9c43d886f10f2 0x1b5417b84fd0e0a 0x1abc15d85ac9567) (w 0x28bc57484a70952 0x35fe3b2896c9ae3 0x25ac3ad896f1566 0x2ec059895f058e))))))) (q (q (q (q (q (q (w 0x256606988db12b2 0x7740ef877b0f99 0x2d640ab82c100d2 0xa84444888111b6) (w 0xbbc17a82f7053e 0x1b545268a2305d6 0x23f43b2832512da 0xa3c05180f3015e)) (q (w 0x258c3fd835b09e2 0x25bc5c9895d0922 0x1aec36c86f10926 0x246438086ef05ca) (w 0x2cc4af896512ae 0x46401180db006e 0x2cb2150c959023e 0x130c2ff89690896))) (q (q (w 0x13c41fe895b06da 0x124c248835b0786 0x3d4241895d1726 0xa842e0875b0ff6) (w 0xdc01182c712d6 0x257c4ac811f0232 0x355c47e42a18166 0x170444a87010326)) (q (w 0xdc1d583ad089a 0xdd425480db0236 0x258c5178a490fda 0x15ac60588171036) (w 0x5dc1cd84c306da 0x12441fe84f106b6 0x2a4c3a147cd8926 0x2a4e51a856c92b3)))) (q (q (q (w 0x1c1417b84510e4e 0x22544b689690daa 0x1d943b7896f11b6 0x5dc3ad819f034e) (w 0x236c27e896c9567 0x257c0cf87651566 0x2e4a150c2a10166 0x1d6c4b74ab38eb6)) (q (w 0x12ec07c88fd0a56 0x2cc4af847f0de6 0x2cc4af8ab30a32 0x355e35584aa9567) (w 0x29d62b58a750955 0x1622150cab30541 0x35442b74ab38c56 0x1c145cf4d818dfa))) (q (q (w 0x1e2c4404b9f8a56 0x13f417b8a230e0a 0x36166a886fc9b07 0x2572150c2a11af1) (w 0x178c37e4d4f9a9e 0x178c2258d809af3 0x361e2f987009b03 0x28bc5248a9f0955)) (q (w 0x11443454a9f8dda 0x362e02c83569b13 0x8c3fd829517d5 0x3440cf8afd0232) (w 0x36362928a7495fb 0xe5a6c7c3751721 0x364625e84bb084e 0x4626c9c6f3090e))))) (q (q (q (q (w 0x23f46a6c1931a9a 0x365e07b811c9b2b 0x16a26ccc0510326 0x1d0a1b9c65306e6) (w 0x31c3fd4d9b8ca2 0x15c26a6cd991a9a 0x226a6cec689109a 0x1a8437e4d9f8d92)) (q (w 0x206c5198ae30e46 0x353444a4da19032 0x35360be818711fa 0x353a6d1c0fb0239) (w 0xaba6a7c0f301ea 0x3546d2c6bd0616 0x1e426d3c2a112aa 0x25a444a832508a2))) (q (q (w 0x1da40d3896b12de 0x23f44ae87650eae 0x47c06d80f701f6 0x257c1b680590236) (w 0x25745c98a9e8f23 0x1bf407d86990d3a 0x206c01b8ae30236 0x178c2b88b69102e)) (q (w 0x1da44b789690896 0x25ac37084cf0eae 0xda42cc895b0e02 0x144446d8d4d0f22) (w 0x320c1ad8ccb09e2 0x1b2414a8c3114ca 0x2cc4af82af056a 0x369c150895501aa)))) (q (q (q (w 0x1e4615089550616 0x4626d3c59903a9 0x15c447e817701ee 0x1fbc6b8881d0a4a) (w 0x130c1ba83a90fd2 0xd6c06a80b312be 0x255453284f11862 0x46a6b8c6eb0542)) (q (w 0x36a607d84bd004e 0x112c3fd8d7112ba 0xac44b18969052a 0x166460585ff12b6) (w 0x354059895f06d2 0x255461887010b82 0x2f543964dab8542 0x47c01187fa9b5b))) (q (q (w 0x120c15783430232 0x7526d7c0d50d92 0xac44d586cb0b2a 0x149443689629b63) (w 0xbc4ae88fd0b76 0x36c07d80f70062 0x17442268d709b67 0x1444ae8963112a)) (q (w 0x36cc08d84bb185e 0x369c0ea836912b6 0x30c406a80b312be 0x25b436682a112aa) (w 0x1d744b74d718f22 0x29243168bf912d2 0x15ac35588171472 0x23f4262852514ea)))))) (q (q (q (q (q (w 0x36c07d80f712ba 0x25841b680590236 0x35c26d9c6e10d9a 0x35c6150895503a2) (w 0x36d608c8023023d 0x35c415a8db78686 0x1b1c14a87fb1b66 0x13f46a680d51b62)) (q (w 0x13844af896d11b6 0x30c41fe851709ca 0x2994059879115fa 0x35c615089551b5e) (w 0x1b4c2fc8d6712c5 0x25841b68b6518c2 0x1f5c4b785c112d2 0x1d6c380876f1b56))) (q (q (w 0x135c6b8896b05ae 0x30c453283fd0a2e 0x2bf446d84fd1b5e 0x257c083896512ae) (w 0x25b415089550166 0x365403347d78f22 0x47c6b98023064a 0x2e4c4b787cd0232)) (q (w 0xbac37986ef12ba 0x26ac61e895b055e 0x1aec35e80d51236 0x35c63558a748f9b) (w 0x353c4ae8d7396a2 0x36c01187fb01ea 0x236c08c811f1a9a 0x133c1758afd0686)))) (q (q (q (w 0x256c3e6896b0d9a 0xabc4d584f1187a 0x1aec35e86d914ca 0x2cc4af891b0fae) (w 0x25b4150895501aa 0x191c39b40b38f22 0x1bf434c87408543 0x1bf46a885668f23)) (q (w 0x28723e6c6df0a4a 0x7442cf47d797de 0x16042ce4afd8c86 0x288a5f7c62b0bda) (w 0x13f469c4c3d8dca 0x33c3fd4d3989e2 0x353e5e585aa9a9b 0x22da6cac3750951))) (q (q (w 0x25526d5c0b3059a 0x1d6c4b54daf858a 0x36ac4b54db19b56 0x1b4c2eb8da09b57) (w 0xb344b54da18c5a 0x2d1e5a3856a9b67 0x1bc42f685810b65 0x36ee32889631b73)) (q (w 0x193c4b0876f12d2 0x28e46968b631b7b 0x36ac6d8896f0e0a 0x2d8e6d8896f0dce) (w 0x1a5c3698dbd1a59 0x36c44b7870516c6 0x2d8e6d58d7f1b56 0x136c2c483f30fed))))) (q (q (q (q (w 0x26441b8869d0d5e 0x255226dc6e50956 0x238469c8593053e 0x25b438286d30c5a) (w 0x36ac6d8896f0eca 0xea426d895d1a73 0x20a45198a2f0fda 0x205c40d810b0086)) (q (w 0x112c2b78cd71032 0x22dc4b289571232 0x2d8c6d8896f0166 0x136e1178ca28217) (w 0x17046d5810b1abd 0x37c07387829aff 0x39e3fb83d11322 0x195c1b884170839))) (q (q (w 0x39c20bca49145e 0x257440b86e5145e 0x13cc225847f0ade 0x1dbc4b68969091e) (w 0xd6c1f7835f0eca 0x25944ab89191afe 0x36c44b780b3116e 0x10765b184f11b56)) (q (w 0xd7c20b84f901cd 0x112c2ec810b09e6 0x1d943b7896d12d2 0x25944ab8919145e) (w 0x2d8c6d580b3116e 0x39e6d8896f0dca 0x12a4085ca890b51 0x15bc2258d5e9aff)))) (q (q (q (w 0x39e6d580e7102e 0x107407382e512b9 0x1b8c5df40e79b56 0x17b45248963083b) (w 0x112c2b782e5102e 0x1dbc4b689690e0a 0x193c6dd4bbf8eca 0x205c524873d1abf)) (q (w 0x25a4382844b0ade 0x36ee3b2876f12da 0x2554515c0d71455 0x36ea6dec6bd058a) (w 0x25845df895d0dca 0x36ac6d8896f01ce 0x15f43698c9281cf 0x124406b8dae977f))) (q (q (w 0x324e05988b70d76 0xa7c0e487ab0fed 0x238465b8cab002e 0x20dc40f858b0b12) (w 0x220c44388291466 0x1b8c328873d1102 0x258c369857d175e 0x18142fc896116ca)) (q (w 0x236c64987010b82 0x1c1427e84f309f2 0x1d943b7896d12d2 0x2d8c27880e712b6) (w 0x36c44b7896512ae 0x158434140e79b56 0x221451983130e46 0x1b8c328873d1102))))))))) (q (q (q (q (q (q (q (q (w 0x25a44b187050da6 0x17e44b6896116ca 0x1d942e086050c16 0x13444ae895b05ca) (w 0x25bc05988b7098e 0x258a14fcdab1b62 0x21bc524841d17e2 0x2d8e38285630e46)) (q (w 0x107455acab50d05 0x17e44b18c938ca2 0x1c145b187010b82 0x1964653827496c7) (w 0x1a0c345822b0cae 0x2214519831311c2 0x2552653c7051102 0x1e3c3588309054e))) (q (q (w 0x297443d858b068e 0x89c65b822b0452 0xc4c345826904ea 0x1b4c48d8967105a) (w 0x25545f483469957 0x259c11382f514ba 0x288a5f4c2eb1236 0x2fa456082db0dce)) (q (w 0x1f04655887711c2 0x246432b86590f66 0x25846538705112a 0x123a5f4c95712ca) (w 0x28cc23f8d3906b6 0x1b94424895d1052 0x329c5f4873d0d06 0x2cdc27884f309f2)))) (q (q (q (w 0x2d8c4ad844b0bb2 0x255c4b08b650da6 0x4340c4817712ca 0x61446d817f11fa) (w 0x2cc45b829f01ce 0x25b4382876f12d2 0x36c44b78dab0eca 0x2d8e2e08700821b)) (q (w 0x25745f4c47f091d 0xebc1d8837506b6 0x2d8c380860512b6 0x1fb440f856709e2) (w 0x329e20e8883110e 0x43c6538c0912c5 0x2cc45b829f01ce 0x4343b2896d0e0a))) (q (q (w 0x25bc6d5876f12d2 0x2f944ad410f9b62 0x1dbc4b4810f0896 0x236c6de810d1b56) (w 0x22dc14f80e7030a 0xa543fd40e78166 0x5d407e87fa821b 0xabc5b8833900fa)) (q (w 0x246c4b38199021a 0x14ac47e8b930a32 0x43e6a680e712de 0x2d3c4ad8d230e01) (w 0x146405988b71236 0x1cfa14fc6f301ce 0x18cc6af8ac1063a 0x238439489610c6a))))) (q (q (q (q (w 0x206440b8a331492 0x236c12384fd053e 0x259c175830916e2 0x246c4b289571232) (w 0x39c37385270a3a 0x434157429f8e0a 0x1dbc4b68969053e 0x39c5c9896f0eca)) (q (w 0x43c44a81891a9a 0x4363ad80b3116e 0x1bcc47e80ff1629 0x1d6c4b78b930a56) (w 0x36bc0738519021a 0x22dc6d980b3116e 0xda4247410d8166 0x28bc5748bb8821f))) (q (q (w 0x22560a38162853f 0x2cc45b87711b65 0x1cfa086c10d12be 0x170c2c548fd9796) (w 0x11ec53a49638afa 0x2e4e279851b12cb 0x26925dcc0e90959 0x32a437e4c098bae)) (q (w 0x32ae2c086ca994f 0x22243d2832502c5 0x15c265bca310a56 0xa546654d39830a) (w 0xd226a6c2b5055e 0x13b42488d5f8152 0x31ec4ab4dab89ce 0x26942f9860d1336)))) (q (q (q (w 0xd342e083a90896 0x20e43f783510696 0x36c63278db89b5f 0x25c26d9c1811041) (w 0x5f453a4dbb858e 0x26926dec0ef0a4a 0xdc4ab899715be 0x17042f485dd0bc6)) (q (w 0xd2c1a683a90756 0x2b7e16689a88757 0xd2c1a685e316d5 0xd3c1a68a509b7f) (w 0x37060e782b494a3 0x15e2522c47f1489 0x11542bc4dc3886a 0x17a44ab4dc58a76))) (q (q (w 0x331c1d64dc7875a 0x37260078348998f 0x45c01b805d1b8d 0xeac2268899034e) (w 0x163a6e3c34b069a 0xb2c4ab4dcb9952 0x373e0ca81189b9b 0xabc5f582e10272)) (q (w 0x357c1a480af016a 0x67c0ca8136816b 0x374e37c84bc9ba3 0x37426eac23f03a5) (w 0x375e08d811f015e 0x375a6ecc0630235 0x1be454a4dd780c6 0xd441a68c7a952b)))))) (q (q (q (q (q (w 0x372e6e586fc98f7 0x376e15782950691 0x36ac16380b512e1 0x377623f898e816b) (w 0x22ea6efc5150e6d 0x2d605a8de1859a 0x20c26f1c5f91335 0x1d944d44de58f1e)) (q (w 0xe0425e4de7816a 0x13444c7898b0de6 0x109c25e4de9898e 0x1bb42564deb8976) (w 0x12ea6f6c34f069a 0x14445644def8de6 0x64c02e81169be3 0x12441fe84929be7))) (q (q (w 0x333e66784909beb 0x357c66780b706ad 0x36bc35a4df7924a 0x263c1c68a2c9bf3) (w 0x1b9c376899b1362 0x15246f74dfb8dd6 0x37f46c6898e9bfb 0x5fc6f48cb71362)) (q (w 0x22ea6c6c34f01c2 0x2bc0908d8d0232 0x2dc6fd849109e2 0x12446fa8151001e) (w 0xd2405b812b1202 0x36ac4cf8df71abe 0x379c4d680b51352 0x175463d41519326)))) (q (q (q (w 0x67c08c4d5f8dd6 0x36ae5ca89569b1b 0x255a6f3cbcb0b51 0x37a638085fb0352) (w 0x37de4cb86d31929 0xd343288de70839 0x26a26fdc70506a2 0x54405a8dfd8ee2)) (q (w 0x5462858496816b 0x2bae64a8aeb18f5 0x12ea6ffc47f096d 0x4f2700c4b70062) (w 0x17e456a85831746 0x380427580070c0a 0x153409e4ad58de6 0x11fc7008ba309d6))) (q (q (w 0x26c4701c6f3000e 0x32544138ae9191e 0x266c2c189a50da6 0x181c2fd860d132e) (w 0x267c1a682c912ae 0x38164d685c1016a 0x33ec2ff8dfb1349 0x4dc5d1815f1a3e)) (q (w 0x2c6fa80d30276 0x13ac1c9838f1336 0x11fc70084bd0a32 0x26b470288bb01f6) (w 0x1bcc05a8007133e 0x160c5d14e058b82 0x34c247813b06d6 0xe3c0058df10a22))))) (q (q (q (q (w 0x1c07d84bd0726 0x1bcc23f8e0109d6 0x13443818df89be3 0x264c14786d70d96) (w 0x320c29f89710532 0x160c5d1813b027a 0x1c1a8834f132e 0x262c3798e0109d6)) (q (w 0x37c445d847f15aa 0xa664cf80b51c0a 0xa6430382c912ad 0x2d47028df11176) (w 0xffc3254299933e 0x14546ef848f0b07 0x4dc10c82e105ce 0x17b425e8169027a))) (q (q (w 0x13ac14c83930be6 0x2d4003847f1c02 0x12e20b4ce050de6 0xb9e07f8299871e) (w 0x2b56379847f1c01 0x13020b4c16905c9 0xbc25e4ba381fe 0x13440258b309907)) (q (w 0x146467d88bb02fe 0x1b1425e8e0101f6 0x380c2e08393069a 0x26944ab898b0896) (w 0xb942f985fb0bf2 0x264a67dc9b10de6 0x266c4d88cfb0eb2 0x2d40b486eb0dce)))) (q (q (q (w 0x1624514868282d3 0x130c6d78c008eb3 0xd3c1a685f91316 0x148c3808c018dda) (w 0x34dc1e64cfb8de2 0x33ec6f489929b5f 0x263c3ad89b10de2 0x1dc44c94cfb82d2)) (q (w 0x255c3698aea9bd3 0x182c3088997134a 0x2bae4d685c10c0a 0x297a6f8c3690b39) (w 0x26c26fcc05901ee 0x1fa4517875b167e 0xd342e6844b0752 0x1dbc4d2834b069e))) (q (q (w 0x38163b289ac9c07 0x381e291841d0e0a 0x381a704c6ef0835 0x38244d88b3f1652) (w 0x1dbc4d28e031316 0x16c2594c34f069a 0x201c41b84b10576 0xd343288e071106)) (q (w 0x148c3768351069e 0x380e3b789a48b63 0x1c0437789b10b62 0x2ca4261898b0c22) (w 0x381c5e58c7a9653 0x1bb43b789a50b9e 0x31ec3ad89b098f7 0x266c6f48b2912ae))))))) (q (q (q (q (q (q (w 0x5a60b4898f19f6 0xaba594c0570419 0x30c424b86c90e6a 0x33ee23f8c8698f7) (w 0x13026f4c1891041 0x34c5674e07871e 0x1bf2704c47f159f 0x36fc2f187f110ce)) (q (w 0x4642738dd09c17 0x374623f80d514ca 0x25c2706ca5d068d 0xf3a6e8c2c71ba2) (w 0x1c6e84e0f88ae 0x17144cb4dd181f6 0x83c0f381cf1336 0x25c402b8289041a))) (q (q (w 0xb2c16385c112ae 0x2d2708c6e10dfa 0x37460b489a91ba2 0x13b627684e70921) (w 0x15c0ca80d5022d 0xb2c163895712e2 0x5dc2b54e1381ee 0x13b62768dd69c2b)) (q (w 0xa2444c81a7013d 0x26940148435089a 0x262c6df8dc70756 0x25c402b80d509da) (w 0x1fbc16582c701ce 0x24042928a511012 0x37444c784c51c26 0x5a44d486e1016a)))) (q (q (q (w 0x265c1858dc081cf 0xeae36686cf135a 0x5a44d480e71bc1 0x16040f3857281cf) (w 0x1b0470044ed8716 0x14fc07245738d6e 0x36fe02b8dcc94a3 0x36c07d8ded131d)) (q (w 0x47c06a8dba9b8f 0x264c6f081ab1b7e 0x5a44d480b501ce 0x39e1b48496816b) (w 0xc44d7416981aa 0x2e26dfc0d50236 0x3d40638295090e 0x37462418490890f))) (q (q (w 0x375e16681ab1175 0x37326e4c00b1b91 0x267c6e44e138c06 0xa6607d82989b93) (w 0x385e08e802f0415 0x356270cc2450c99 0x16042d04e1b8906 0x375c6d588ba9c3b)) (q (w 0x15e26d5c2cd0596 0x3546f04dd78a82 0x1bf26d5cdab1bc3 0x331e1a5834d198e) (w 0x13244c784870691 0x47c01b8023198e 0x26b436681ab0232 0x2d416688bb0ed6))))) (q (q (q (q (w 0x36ac4c585e30dc2 0x22ea663c773134a 0x37846634dab81aa 0x357c4cd4cc79b76) (w 0x90e121864c9abf 0x1c02575caeb1bc5 0x37dc4d64de18bf6 0x331e6638dfc9bc7)) (q (w 0x17046008dfb1335 0x148c3b289ad0dda 0x331c4c9875b1362 0x1bc42d8899a9803) (w 0x1d6c4d88c010e02 0x255a2d8ccc71326 0x378c30385ed1abe 0x1fac3f4882915d2))) (q (q (w 0xb944c585c11a86 0x300638e85b1131e 0x350e2d882e5131d 0x2bac2fc86eb1335) (w 0x30046a1cd4315d7 0x350c4c54c018e3a 0x264c38e8c010896 0x1bcc5f84c01998e)) (q (w 0x350e30882e497e3 0x1d0a600cc011c09 0x17041724d5f94f2 0x20e45b185a89bc7) (w 0x26c438286510d6a 0xd3c1a686eb0eb6 0x16c44c786f306a2 0x1d944d686d5051e)))) (q (q (q (w 0x302c2e08c9496c7 0x1c1442988270e02 0xd3c3ad89b10dce 0x16c44c786f306a2) (w 0x1b545b1899b135a 0x2d8e1478765135a 0x1bcc380876515d5 0x30c2575c5b1131e)) (q (w 0x11fc64aca6519ce 0x2bac4c584d11176 0x16c44c78cc71326 0x2bae5b189711802) (w 0x3542438da90691 0x2d426888bb08fe 0x263c3798cc71326 0x2d8c4b88c010b62))) (q (q (w 0x2d8c5f2898a96c7 0x16c44c786f315d6 0x34c56445b19c06 0x11a403780a095d7) (w 0x2b7e2d88ade96c7 0x1804600c3690789 0x371a6d4c38108ae 0x83408d85c11822)) (q (w 0x15c112827703c6 0xad46ed82930396 0x35418582af0756 0xb2c163895712e2) (w 0x26a4370899f124a 0x304656f88bb0b62 0xc2c08d80fb1bb5 0x2cc4b8806301aa)))))) (q (q (q (q (q (w 0x16c44d482cb058e 0xf1a059cadf1176 0x12e402c8dc78842 0x3d41a44df781f6) (w 0x2cc4c74dfb81f6 0x304426784c51316 0x16c44d48cc71326 0x304624187848167)) (q (w 0x25c26fec0570691 0x16c44d482c71576 0x2aee06d8adf1176 0x36c55d8c111bf9) (w 0x3541658957016a 0x16c44d482c712e2 0x15aa55dcadf1176 0x205c0be8c118a4a))) (q (q (w 0x3cc46f8a2f1202 0x1e145f584c51bda 0x121c2418295131e 0x26a46638993016a) (w 0x2b7c45d80d50b62 0x37b42e08802816b 0x78c4c7820d098a 0x37ec1a4899704ee)) (q (w 0xabc0e081cf16e2 0xd2c4cf89250562 0x26a4663899306a2 0x2b7c45d8dfd0b62) (w 0xd1c154820e9007 0x894194819504ee 0x26c42e08af515f6 0x1fcc42e87050dfa)))) (q (q (q (w 0x13146f68805145e 0xd3c4cf89250932 0x1b84663899306a2 0x26a43668adf1176) (w 0x237e149828d0b62 0x263a480c397096d 0x1b3440188df1bf6 0x37f406a80b3135a)) (q (w 0xb1c4b88abb016a 0x26a4165895709e2 0x46c56f88bb0b62 0x35455d80b51bfa) (w 0xb2c163895712e2 0x2b7c45d85b11352 0x2b7c6d540b389e2 0x83c4a18dfc816b))) (q (q (w 0x108c6e44803839e 0x1b1424085b5079a 0x29946df83650d76 0x262c4cd8063092e) (w 0x26a449285dd0b8a 0x3542e080b30b62 0xd2246fcadf1176 0x37f4149820b154a)) (q (w 0x200c4a182b1046e 0x237c4cb81cf1b82 0x22ec4cf892501aa 0x265a11bc5c115be) (w 0x17a42ef898b02d2 0x16c44d4823712ae 0x8de0598adf1176 0x177e2d88dcd1351))))) (q (q (q (q (w 0x22642ef828b1005 0x384c3f883a9089a 0x382c37e89a510ce 0x3540b4898b099e) (w 0x22ec370834b069a 0x264c36680b315be 0x177e2d889a9198e 0x2cc15886c914c9)) (q (w 0x70456f88bb01aa 0xd4442f88290b1e 0x1bf42ef89970696 0x16c44d486cd0dc2) (w 0x299211bc9ad046e 0x264c11b84c51bba 0x22ec2d889a9198e 0x26a46dd80b315be))) (q (q (w 0x2d44b842378b62 0x2d62d889a9058e 0x265c37e8e111811 0x2d46e083ab1bb6) (w 0x26c459f8a2f10ba 0x255c4b887570616 0xd3c1a682cb058e 0x8dc56f88bb0dc2)) (q (w 0x26a46638993098a 0xb1c4d440b58b62 0x35456442378b62 0x22ec11b89710757) (w 0x2d44c780b315be 0x2d61b48be88167 0x167211bc4850975 0x31c4a145b18d8a)))) (q (q (q (w 0x16846ea859c8bbf 0x386a44cc6c51007 0x1d6c38d48bb8192 0x255e286848e91bf) (w 0xac24cbc3d70aad 0x4724cdc1cf018e 0x4c417449a580c6 0x2a961988c68935b)) (q (w 0x12e425d83931a55 0x96433d4abb8df2 0x73c14982ac95bf 0x2aae13b8aaa9813) (w 0x31a60f2827b0419 0xf42663c6f50b69 0x330a695c3f309b2 0xc8c5604cc38df2))) (q (q (w 0x329c2c44dab863a 0x15ba653c6cf0c5a 0xdca084c3af0212 0x3c42b43738b9a) (w 0x1e126ddc8cb0016 0x4ea6dfc483019e 0x1184005413b85c6 0x178c4fc4dc988aa)) (q (w 0xb7c1124dcd8ba2 0x1bdc2428d4485bf 0x4ee09d816e9a8b 0x1aec6eac0c90925) (w 0x1c1417b8b049bb7 0x11340c0856e960b 0x192632485a29bbb 0x159a54ec50b1539)))))))) (q (q (q (q (q (q (q (w 0x250c3f34ded902e 0x12a26fec0571bf7 0x2a261ba8b5d1512 0x16b2701c44b165d) (w 0x6dc0d986e906ea 0x32445ea87229c0b 0x163a705c9350c5a 0x19442d54d7d9afa)) (q (w 0x6dc0d88d7c9c23 0x12542788b029afb 0x384e06a82af05d6 0x1f9a668ccd10b55) (w 0x334437e4e1f818e 0x2a642554cd18ca2 0x24a430589449533 0x6cc2d58e050ca2))) (q (q (w 0xac2710c5c1036e 0x73c58f4e238d92 0x389e16689489c4b 0x822714c2cd1165) (w 0x30241128aab03ca 0x172c48c8939039e 0x18fc32389450bca 0x1704185893f035e)) (q (w 0x38b616489189c57 0x3562717c75b12a1 0x3d43f34e3188fe 0x330c71ac0fb1c67) (w 0x133c49688b31252 0xaba71bc4c509a6 0x2bd470f82250526 0x6bc0318af318d2)))) (q (q (q (w 0x2bd62fb8289127e 0x133c49480d51bb1 0xb2c48c82cd1166 0x38ee06a8dc09c73) (w 0xb3445986cf126a 0x24b271ec2cb1232 0x1bf42628e391c6a 0x73c3048a469c73)) (q (w 0xabc0e58b40948f 0x2d0649f81af056a 0x1d944a28cd11291 0x33460db81b30ed2) (w 0x7940f38e1f1681 0x390651e8c0c9c7f 0x148c39b84f10acd 0x2f34157892d0d86))) (q (q (w 0x163c315835b01aa 0x24a449a8c910896 0x6dc0d885fd0be2 0x3904721c76b1262) (w 0xb2c45989191c7e 0x61c4104e41859a 0x20a43278e409c8b 0xc2c433881f10be)) (q (w 0x252437e8769128a 0x254466889390eca 0x11444484e418eae 0x391e13482870d12) (w 0x391c724c2cb1231 0x390c0e582089c8f 0xb2c45989191c7e 0x24fc0d78a5d059a))))) (q (q (q (q (w 0x219c40f885f1052 0x292463e88f90616 0x25147208e4710ba 0x1bf443283130ed2) (w 0x334449c87651292 0x1dac498875712a2 0xd1c0ca8e2899a3 0x31f447c8e4719a2)) (q (w 0xc2c3b489451c82 0x21744328a490626 0x25443b289490dfa 0x33463b589310eae) (w 0xc2c3b28e3d1291 0x2a7c40b4cd199a2 0x38f63788de0953f 0x24a449a8e2b148d))) (q (q (w 0x17942f185d71232 0x1da43b289451292 0x24d2668ccd10616 0x2522712c9291c4a) (w 0x38fe3b28e2b8596 0x46c39a80fb1a99 0x2f3403183ab01aa 0x133c49688b31252)) (q (w 0x38fc48c84c509a6 0x33463b5893119a2 0x25223a2c7450b55 0x2542668ccd10eca) (w 0x1b8437389490eaa 0x1b9c7174cd199a2 0x390627883aa9c7f 0x382a721c60705c9)))) (q (q (q (w 0x38b2723c9350da6 0x35c46b4e2d8c0e 0x253427884fd1592 0x146420e4e4b99a2) (w 0x20e43f3888515aa 0x194441585ab052a 0x17b471689391166 0x6cc23f8e4b1c8e)) (q (w 0x25443828e3f036e 0x1704668894d0eb6 0x1bcc3b789450e02 0x20ac3b889309057) (w 0x38b653d89389057 0x2ba4710ce211c5d 0x1b4c316858b104e 0x181449c8945126a))) (q (q (w 0x6dc0d885f90c16 0x24b471f8cd1129a 0x2d9a725c5c11056 0x38141ba883b0fe2) (w 0x367c6184e4d8986 0x1fc41d8835b01aa 0x1b4c316858b105e 0x393449c85ed126a)) (q (w 0x25340db81b1006e 0x24b426185c119a2 0x251422581ef1056 0x24c416488b30ede) (w 0x393e72589290ee2 0x9cc44881a7149d 0x162c41488490d16 0x6dc0d886d30c5a)))))) (q (q (q (q (q (w 0x112c668894d0b82 0xb24459876f128a 0x392c49487711262 0x19447174e4f9c9e) (w 0x2ba40fc88470d12 0x17b449c8e051c9a 0x25142258e4f126a 0x24c4415892d0ede)) (q (w 0x392c49485c10ee2 0x1b4c3e88e049c9b 0x251449a89390c5a 0x246430686070bf6) (w 0x170472589291c9a 0x33444a681b70362 0x10723e8c82b125a 0x254449c87050a46))) (q (q (w 0x1c04725c6ef0de2 0x393e3e887009c9b 0x39460db81b31c21 0x20dc3ad89511c5a) (w 0x38b63e88e3f1106 0x38fe38285230e79 0x20ac4968e2d1c99 0x24c4668894d0fa2)) (q (w 0x389448c482b8ee2 0x24e42e785cd0b86 0x1f4472786b90de2 0x1dbc4a247d19056) (w 0x4623e8c7d11057 0x38ca712c1ab1c66 0x177449a4e2d8726 0x113414a8b311336)))) (q (q (q (w 0x69c01b88910fce 0x46408d851902ee 0x387c71289310976 0x38dc71687d11292) (w 0x1f444a48e251262 0xe1c494836f0df2 0x38aa4cdc3931c3e 0x266c7244b318fa2)) (q (w 0x37024cdc7d11292 0x138428b89350612 0x3541d58df51afa 0x25343e889490d9a) (w 0x20a4598891919a2 0x266c25b855b10be 0x28944a84d7d8df2 0x12dc47c85190a7a))) (q (q (w 0x2a5e668894d152e 0x1be454b8d7d1261 0x2a5e42e8a491336 0x24c406a80fb1c49) (w 0x2a5c37e84cf097a 0x1f444a486cd0dc2 0x1be44cd8cd1129a 0x35f670f8dfc952f)) (q (w 0x30ac0e7820f03ce 0x17744a289350512 0x246454b85c10bc6 0x266c3e889491662) (w 0x24a471a8a949337 0x8924cdc47f1336 0x190c54bcb711812 0x73c104859f03ca))))) (q (q (q (q (w 0x24d448c82890b02 0x178c2ee85e9128a 0x252449f81af0b82 0x79454b4b318fa2) (w 0x6bc14486430412 0x16040e7859f127e 0x61446b4a978be2 0x32a66548c909c57)) (q (w 0x1f444a4899b1c51 0x384e70989509337 0x6ac716c0d51729 0x133449888b31c67) (w 0x38d63e88949098a 0x18c57a8c6916e1 0x2bd62fb893f035e 0x8e266cc48319b1))) (q (q (w 0x16846fe823987fe 0x8e42d04dfd8b3e 0x73c6fe42398b3e 0x22cc66885810be2) (w 0x25241658919059a 0x18b46484dfd8fa2 0x3546fe8e37926a 0x251437e885f1052)) (q (w 0x33444a686cd0dc2 0x24b426482cd1166 0x2cc43e889491336 0x6bc5b88b409bfb) (w 0x25241658919127e 0x120c7094b418fa2 0x2ca451e87e70eba 0xd6c5a081e50cd6)))) (q (q (q (w 0x1b340db81b10b1e 0xb344598cd1129a 0x2cc44cd892d0992 0x2a5c49a85f70512) (w 0x252416589191bfa 0x217c41480d50fa2 0x1b842648b310dfa 0x24b4668894d0d9a)) (q (w 0x252416688b31336 0x6547064a3d8fa2 0xb3457a88b2952f 0xb2c48c8a3d1252) (w 0x1bf257ac7d11292 0x24d42eb862d1952 0x24a471a86cd0dc2 0x24b41658919147a))) (q (q (w 0x253457a89451336 0x266e3e8894919a2 0x266c2c081cf0471 0x24a42fe806315ea) (w 0xb2c4598919147a 0x1f444a48cd1059a 0x266e17e8c088473 0x28f60f18e1f1bf5)) (q (w 0x81a57ac0571af9 0x2aac0e78af5147a 0x28f649f81af1336 0x6bc51e8b711c75) (w 0x1f444a48e29127e 0x6be3e889491c92 0x38e249fc7d11c4d 0x33444a686cd0dc2))))))) (q (q (q (q (q (q (w 0x24e40d789350b8a 0x22cc3e889490472 0x13244944a3d927e 0x1bf416589191c6a) (w 0x24e40d789350b8a 0x252436686e10472 0x2bd6668894d0fa2 0x47408f80fb1c3d)) (q (w 0x22cc51e89310356 0x2cc657a892d127e 0x2cc402b8e1f1c49 0x28f44988af5125a) (w 0x1f444a482cb1232 0x198a51ec93f1166 0x84438287071642 0x18b431b893d1242))) (q (q (w 0x1b3442f88291922 0x16ac20a8cd1129a 0x28f442e8ae90b5a 0x24d42e286e1036e) (w 0x252411c8939035e 0x30c2108c1b30fa2 0xd6c10887f308f2 0x28f442f88290b1e)) (q (w 0x24d42e2893f1166 0x1b3411c8939035e 0x25343e889490dc2 0x6dc0d881b519a2) (w 0xa9c17b88d6835f 0x6c40da80bb01a6 0x8460d7891d0daa 0x2e5411cc2c31231)))) (q (q (q (w 0x235c0cf81af123a 0x8440d7891d05ee 0x1242331c9290f8e 0x1b541088a331626) (w 0x1f463e381af123a 0x11e43e846638cc6 0x6bc48e86d50fe6 0xe523e8c1b5036e)) (q (w 0x832490c5b70852 0x247249ec2890bee 0x224249fc1af058e 0x24645a5805d089a) (w 0x130c07982c311f2 0x13c428789310fce 0x124408f89510046 0x24fc4a4875b1b1a))) (q (q (w 0x1f4417b88d7033e 0x11e433187c70422 0x6bc48e86d50fe6 0x1a0a331c1b5036e) (w 0x18b44a247c78c9e 0x181c30689351922 0x6bc48e86d50b82 0x247436a8e368fa3)) (q (w 0x392c4a247e7835e 0x22ca448c76f1262 0x6bc48e8663058a 0x235e0bf8c108cc7) (w 0x252247cc7051c5d 0x198c47c8a3d927e 0x23e61fc859c8cc7 0x1bc44a88e511271))))) (q (q (q (q (w 0x388449c4af58dde 0x11e42484b138bf2 0x1c14723885309e2 0x1e3c3ad821112a2) (w 0x17b43f38831104e 0x2c4c4948e051272 0x6dc0da8af50e02 0x20d40d7891d0daa)) (q (w 0x6d649f89490cc6 0x20aa57ac6f11b0d 0x6d649f8949036a 0x22cc0d782c51239) (w 0x1dc444841b5836a 0x25240da85c10e02 0x6d63318881127e 0x198e20382450c95))) (q (q (w 0x6d60da87651299 0x2522415c6c10929 0x6bc48e81b5058e 0x378c49641b58dda) (w 0xb944964891836a 0x38ac5a7493f836a 0x255c27885151262 0x163c4a6835b091e)) (q (w 0x20ec414881f0fa2 0x194437185ab106a 0x24e436b875b12a2 0x18442fd89351252) (w 0x2464448893f0c0e 0x6dc0d881b30592 0x1dbc4a281af123a 0x6c60da892d08fe)))) (q (q (q (w 0x17b449c86e31c21 0x1f24574882d0fce 0x25140db81b30f8a 0x8e20d9c5c10ede) (w 0x12442788e0b0c0e 0x254438281b30422 0x1d944a686d50eb6 0x25140d7891d0b82)) (q (w 0x6d4496847f0ede 0x1bcc38081b11166 0x10720d7c1b5125a 0x6bc51e41b19796) (w 0x6ce1a8857e835f 0x37ba0dac4071c31 0x171457241b788fe 0x8e62e28cc48423))) (q (q (w 0x31a2203c6f10b65 0x1874695457f8bee 0x1f263738c7c8b67 0x323a3e8c5cf18b9) (w 0x3466c47e78b86 0x22ce0038d929123 0x2ee248cc4d11ac5 0x1b54582491d8dda)) (q (w 0x24b606a89ae9253 0xa7a498c3eb19c5 0x175c653429f8dd2 0x24e63698cba926b) (w 0x32fa49fc5c919b9 0x133c6c049458452 0x105e29784169293 0x11d24a6c6e51531)))))) (q (q (q (q (q (w 0x156223ac47707a6 0x16f223bc55507ba 0x319a2aac5b90d72 0x1b8c3f345598b92) (w 0x16f62418cea8b73 0x249a3f3c6e51c7d 0x1b4c4a2492780b6 0x254636a8d82928b)) (q (w 0x22a220bc439082d 0x2b4a21cc96b00c2 0x1d124d7c96b00b6 0x2fc64547458dc6) (w 0x3c6794a3d835e 0x198e331815c9533 0x2b963fb87dd06c1 0x132c23e80df0959))) (q (q (w 0x822582c6e906ea 0x16641b64b138c0e 0x3546188df51643 0x226c02b83569663) (w 0x16a25a0c1b90d92 0x11e45fb4bb986ea 0x217451784a70752 0x34da5fbc8670fe2)) (q (w 0x27b4660425984b2 0x11ec06f84aa9813 0x1f7c3ca87770a36 0x205206fc1af06c2) (w 0x15c262ec0fb01ea 0x14ca633c6fd1aa2 0x12b2299c7b31026 0x1622409c6e906ea)))) (q (q (q (w 0x1abc34e835d0c5e 0x31f6563849098d3 0x322e07a80c70231 0x224e06a889317fd) (w 0x1252647c44d18cd 0xf541f083530a2e 0x14ac29289d89923 0x241c2918916994f)) (q (w 0x1abc2554ca7994e 0x17744e04ca98b16 0x32424cec99d13de 0x2d060dc80d51682) (w 0x1d263a687490d95 0x1d4a3a6c1871151 0x3bc53a4cbb8ce2 0x1a7436789cb1216))) (q (q (w 0x15ac40d8ae30dfa 0x1b8437689d4997f 0x14c41928af69983 0xc9460e4cc581de) (w 0x78c1034cd18a62 0x2cf659e88e099b3 0x2e5442c85df0b79 0xaba66ec0d51b6a)) (q (w 0x337406a82950686 0x9c415b807699c7 0x1bf4396849f07d6 0x16a43d886830d0a) (w 0x2ba4424885f10ee 0x209c414882d0f4a 0x18b42be89631062 0x73c4f189dd13b6))))) (q (w 0x193c33686710382 0x99c10386cd0b82 0xcdc19f89e7041a 0x2784175830b16e2) (w 0x1bb40bb893313be 0x337835e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019703812),(5,1053962173398220935),(7,1053962173398220947),(8,85771705958428),(12,124521868339641412000743429),(15,12027664488512367419431),(59,26125523834744210752942738446213621525698821931025),(68,131401304367238),(82,126033542186047456325828627),(89,67),(90,125908847091913),(101,968373436358566035),(110,14647012050794166018052),(111,255925562459837279701920848160020835261842246944735236),(114,999917328266420359),(115,125908846977172),(132,479172073082119325667619339446111248261143),(133,103669742959008987713650758),(134,1376296),(135,125908847050953),(157,4503234731599910820776388678795406),(167,703187724824897537175839735820),(168,123708817047700),(180,1031445274437263513),(212,1843241),(215,35),(216,13245334269153927553118),(217,222108194734179),(218,138554573168781),(219,136904097587350),(225,2535603289261842429467073706270749),(228,10773132750418941878276),(233,98967590600869),(234,125355869667493),(235,125356406571173),(240,10847144907794660253702),(245,7674638255618496987271),(246,126455515504774),(253,124807187701924),(264,13208413748962578186278),(265,14794766160564486242338),(282,70126110063691354737000584),(283,1108007568822427798),(284,13208413752811003355174),(289,1135039063399170237),(300,1144046262788169905),(301,103365838430368),(321,515043812170785144375065297032),(322,1085496165540438178),(332,999917328669024391),(335,1022571721747150195846537592854),(336,9335178527112722612397),(367,8633936517940425097378),(370,16712007895),(371,999917328669073543),(381,14314948152665208881180),(385,8633927506343123763357),(386,9335106447525834768546),(391,1139539361270186146),(393,3481969),(399,115457101795695840444506143),(404,1148546560659128482),(411,104912165254238782732617010801404575201356133954461655186435915793),(420,9798991939),(425,108312768168070),(426,109412279795846),(427,116009349562502),(428,15234908294),(432,1459208065542299652),(433,1459221259950268420),(438,125358017413317),(441,108203214796074095909396553),(446,12027664488512367419398),(447,12027736546106405347334),(458,963883583378350214),(459,1035941177416278150),(460,1035945575865442438),(469,120960708944025),(488,15053020595190753755202),(490,112710814679174),(493,113810326306950),(496,120407396073606),(498,119860593524899),(512,125357748953229),(515,1121527164670107874),(523,124826276857160326758129737),(525,136905708085417),(526,14093884496544566927454),(540,9150490359409638965264),(553,2271892346101135253292025345753104),(570,1080987069898621072),(571,1144037465621446814),(579,968373436022988947),(596,12617996333166656798742),(599,108313439240333),(604,122060220711062),(607,1148536115969646727),(621,307042983687519092713074475045),(623,126941712488478997090025498),(630,77077581330140232613699719),(665,2555846082366163931527589801771038),(666,2555846082063747991168796903096350),(682,1071984270166769830),(684,1612349146651205673),(692,128149715970889940585807904),(697,138003609215111),(703,1085494515534733448),(705,1080994217999245484),(728,1062977070777917636),(729,15053034108739421585474),(732,13208440776058035019846),(734,125357748822163),(751,1031423831812808851),(788,1144052860663316666),(798,13429788193594314162220),(804,8449626711987856973988),(805,1080994217999302828),(806,1135039063399170220),(816,15053047628335000698926),(817,594282856124500891624589729940),(818,13503584176538181550126),(827,1144046262788341934),(828,1080995317645164718),(829,1144046262788145326),(851,12617996333166656643094),(857,16846127252),(858,128150638416193211930918962),(903,9408979024651467956344),(908,9076816018191838306482),(909,1144046262788087982),(917,126035128849273411609174061),(929,1720444884026638398),(930,314470019275912684102266372134),(931,314474553079782138636379930655),(932,1148549311787319474),(933,9408947487359985402034),(934,9150233644883486449693),(940,2353039321721917269672125079879748),(955,14351864145614343290884),(956,67102393472023290916814995),(957,126033025614159698469126149),(958,14647012050793696116740),(959,67102393593621030745907350),(960,14942159955973048942596),(961,15089733908562725355524),(962,7748447747163028619411),(963,14352044302795457003554),(964,14499618255385133416482),(965,15385147574505182036028),(966,12655038458795557503070),(967,3547445),(968,7748811437892340124226825084403774),(970,14352044320389790793794),(973,17281748995341499459303909360840900616),(974,3547417),(976,2892061),(977,3547421),(978,3547423),(980,3219749),(981,3252517),(982,3350821),(984,108203214782563847118823462),(985,14499618272979467206722),(986,14794766178158820032578),(987,14610298719827390726178),(988,14942340130748496445506),(989,14905446625006743552034),(990,15089914065743839068194),(993,3350833),(995,13577880060690827116624),(996,1720444884026662943),(998,2454458795566616722231602266636319),(999,3383607),(1000,13208440776058035019817),(1001,3449189),(1002,3252537),(1003,487341176321185540725606491530273262977062),(1004,564567156582745544208336289949),(1005,15771779206),(1006,3252549),(1008,3252551),(1009,3318085),(1011,14093884498193632993367),(1014,3449161),(1015,3481929),(1016,3514697),(1017,126035018231867610875183154),(1018,127243944051482240049889330),(1019,14610298737421724516418),(1020,9798991979),(1021,92368775725096),(1022,125354124558436),(1023,109960961769544),(1024,127008492937417),(1025,8560320698773868544168),(1027,3449175),(1029,106389051217826615440678937),(1031,138548264091772),(1033,103366958002694580072947734),(1034,139647775719550),(1039,3514721),(1040,106389641527148872540094481),(1042,131951194325104),(1044,3416421),(1045,138003474841748),(1046,3481957),(1049,3121511),(1051,3449191),(1052,3481959),(1056,117657543163990),(1058,981902380337037398),(1061,38388006967746293204910118),(1062,3023201),(1063,13154549853),(1065,124826092412252981700476978),(1066,126453636186214),(1067,83572682702872),(1068,123155101302880),(1069,98965845491764),(1072,3121529),(1073,80274013601808),(1077,38388006967746293205008422),(1078,36574286151890077655572502),(1080,13023964333070359429180),(1081,1139534411655708806),(1086,62871116277438485686788232),(1087,1085493419378811016),(1096,110513066672275),(1097,1026920232789541017),(1098,5801001907481576369783034735730710),(1100,8560320690527531335848),(1101,1026920232789541012),(1113,9187514494832574906515),(1117,125907571515539),(1118,1117012568181407864),(1131,106389051208817217095589913),(1135,1121528264651235502),(1136,14020088513050473963580),(1148,8560320698774741164228),(1150,13245334269154263154750),(1152,609136020754357694537387278470),(1153,86871217586206),(1164,12986944728737324933137),(1166,12617969311018801217561),(1168,4990047236500344315685013342699654),(1169,314474553079768619037713752093),(1171,8523422693281852891271),(1172,14020097521897922011165),(1174,990891434696712326),(1176,37783433336941040001228877),(1178,309521584181328974942577557572),(1180,940942028867007175288410374204),(1182,1085494515132055688),(1183,38387453520386985663381545),(1185,1031423831812767891),(1186,114861087508177387602190381),(1188,299617157098894243277373513760),(1190,945889557857576023181557948438),(1192,314474553264218049226603929629),(1195,139103322128580),(1196,314470019017617731374211907616),(1201,107598678099293235598630948),(1202,2393564522011669845528404686012438),(1209,8892344063958369771656),(1222,8486403092793753395252),(1224,540425225560827177691266369660657860788228),(1226,8855473082259450224692),(1227,9371954918370355814558),(1228,8855464075059792781364),(1229,125906632220841),(1230,1080989268317249641),(1232,1080990362527146085),(1233,138553766912117),(1234,905316444572688534),(1235,116011698503814),(1237,99517749108884),(1238,75564874335441879278280851),(1239,9150490364358582796328),(1241,125356406153333),(1284,8456732779),(1294,103366958043230825345597513),(1295,103366958043227526810714191),(1296,9408965512753543889007),(1297,14093884498194169839678),(1298,1720444885033271327),(1299,1720444882952806462),(1300,3023205),(1301,12148162717),(1302,1148536116574019782),(1303,3383639),(1304,1720444885033295903),(1305,3416445),(1306,3121505),(1307,13023964333070359560284),(1308,2535603292888878138225496202870816),(1309,309521885785522518650746675232),(1310,14942159953224739758086),(1311,115457101795695841719935038),(1312,38884340957047103400135936313234882695),(1313,1148539965200285846),(1314,140202162249881),(1315,8707894637619112747177),(1316,3383679),(1317,3137917),(1318,314474553190408551085338230815),(1319,99516540985480),(1320,1013428127148531847),(1321,1013428127551529110),(1322,2576175539736601708340870654853168),(1323,2535603292889062664220725840937040),(1324,138555176222816),(1325,16711123040),(1326,1053947327709200543),(1327,87421443293320),(1328,108203214782563847118823494),(1329,3137913),(1330,120960373399705),(1331,1116981226327769118),(1332,16711139452),(1333,9408947493956987871391),(1334,88520954478622),(1335,689133215487361054),(1336,9408555634605287456910),(1337,83571340443672),(1338,2393564522011669832017055712542742),(1339,3137889),(1340,14130642861308324216864),(1341,16712007911),(1342,16711999689),(1343,6641503475754548494366),(1344,314473344153958015459305963568),(1345,64987179143083960426365063),(1346,139104864944248),(1347,8456732792),(1348,255046176938117856474140295190),(1349,107598678058756989319151652),(1350,8707894651363880632489),(1351,106692057435979169445593158),(1352,15827743316089871400992),(1353,14056855885013754445856),(1354,1040449725517078678),(1355,70729097215955624801853593),(1356,8634058124478226407589),(1357,968384434159239314),(1358,123709152665801),(1359,106692389603476584385929298),(1360,6863004042621361627236),(1361,115758115495227372037423126),(1362,77078245219249011094184093),(1363,2535603293493525574025291447631910),(1364,84122639171612),(1365,1053944579265732770),(1366,120960038019220),(1367,67101249760377172994998414),(1368,136905774579798),(1369,107603142224867673034735684),(1370,14130714927699797540944),(1371,3023207),(1372,1116976830227611700),(1373,1040453574143000726),(1374,1143998427991883828),(1375,1080948033208582196),(1376,2150158270771006118241827568320546),(1377,103366241001619),(1378,12617949331),(1379,896315842521899142),(1380,14765711508),(1381,139654620700759),(1382,314474552489441286233616810015),(1383,139102315061401),(1384,1044947826982305928),(1385,136349240836216),(1386,136904097587335),(1387,8855464059666629992472),(1388,810736453881167924),(1389,963858841211764822),(1390,1085495064887853192),(1391,1144046262788145329),(1392,127554691555464),(1393,3449209),(1394,262470492037476336092465086468),(1395,1013428126947205270),(1396,3383655),(1397,120960708747417),(1398,14093884494344268505150),(1399,2576175540341064627155385100779568),(1400,8560329678483520290951),(1401,1040442026653720711),(1402,16712081639),(1403,7748727257969557929808502066757654),(1404,812122821762932697843544236040),(1405,4746658316116929172625806335336584),(1406,8892375604550803300525),(1407,84122773667870),(1408,1085478022457639048),(1409,38388007003775639376035900),(1410,12618036865012607426579),(1411,9076816019291618558130),(1412,112713432014996),(1413,87971199090697),(1414,106389051217826614903808017),(1415,905311496300576913),(1416,15348200035464847687728),(1417,9187509969790390550692),(1418,135254830145686),(1419,138555311251631),(1420,76773726359066966777659550),(1421,9371954918370892693659),(1422,5152286701149998147341654684778638),(1423,1044961022799585444),(1424,1049450876786745509),(1425,2271904730338006202848682145497134),(1426,99139185693987379016704070),(1427,14094467165),(1428,8560081976655523029127),(1429,115759001083088888255889478),(1430,2109610787560546446077945300156424),(1431,2109610786955935926285395525107720),(1432,8597128604233709691033),(1433,14020592917858611003484),(1434,623994323983129723818510745796),(1435,2535603292888878138225496202870864),(1436,2535603292888472287334577115463712),(1437,11990861078954968186946),(1438,63145550647122476797166260155119534116),(1439,103367843486943064869191750),(1440,41875306811266330158642697485547544710),(1441,9335097462319832735940),(1442,8191210140077483212833),(1443,2576168112700238546999185020272672),(1444,14130642861308592717904),(1445,38388006895682650980876319),(1446,3514711),(1447,106389641527147772021833753),(1448,2535603292888472296343975930331168),(1449,12654903335411828588576),(1450,1148555905367113890),(1451,114852565098911131373248581),(1452,3547447),(1453,1967621539120760380468360454078472),(1454,13208332683068834390054),(1455,70730683680981960566825122),(1456,9187505468386833178676),(1457,72845344589573134576918664),(1458,9187505461789763412008),(1459,812122821504678280811744927752),(1460,2109610786955935926285395390889992),(1461,812122821762973238486863757380),(1462,14020088509751603462227),(1463,107598936367221066481573956),(1464,1053946228801650850),(1465,2292179711696774792755625400336416),(1466,106691540900119108827791428),(1467,9408830389920510238877),(1468,2924873),(1469,115759001083088888255889430),(1470,900799097895395409),(1471,9335097462319832473764),(1472,104464342556721),(1473,117659019165721),(1474,855787295105867921),(1475,14094073949),(1476,14093623317),(1477,95668787273862),(1478,66497856775239681491239059),(1479,7674638256168252850185),(1480,240188780625143531241661005846),(1481,309520676712101926535528972310),(1482,905316444572688532),(1483,39881383643390443131807643919503704200),(1484,720660062952030231),(1485,4868332964281059952614886513688712),(1486,66499000599473590939918484),(1487,38388006895680449608409117),(1488,114852565098911132782731356),(1489,74357129229057803179778183),(1490,114852565098911132782338093),(1491,106389051217826615441072201),(1492,12654903335411828588624),(1493,103367696007569365969592390),(1494,2535603292888878138225495934369821),(1495,314474553079800153585719427120),(1496,1044961022799618212),(1497,14430011540),(1498,16644923433),(1499,108203214782563847118676038),(1500,886400735498763035597200875593),(1501,812122821762932697843678453768),(1502,124806717800596),(1503,107599010140684363347304516),(1504,17613853160286055090968586459025743899),(1505,3137893),(1506,115758927341155737255051300),(1507,14130714927699528908848),(1508,2576175540341064627155384631164976),(1509,3137895),(1510,118210654806169),(1511,1121523316177813670),(1512,66497856833787026402869393),(1513,77077839598069161934553250),(1514,3121509),(1515,9076811512392852299974),(1516,1108009218089869510),(1517,135254360244374),(1518,8412616116501197168692),(1519,950361786426810514),(1520,103915996954748),(1521,1053946228331790493),(1522,136905708314825),(1523,2576145825245727513675354702397462),(1524,14765711556),(1525,99517748977817),(1526,2576140873485644109582156943425570),(1527,1121523316177797229),(1528,136904701567177),(1529,108205022599515166275854434),(1530,91819959591047),(1531,513182366088748094714532029421150827782214),(1532,1720444885033213983),(1533,13171484235866900856880),(1534,108203399286036679835312198),(1535,99517749035161),(1536,1044961021591625926),(1537,139650057355305),(1538,564567155771003225575670390932),(1539,126035128867289459990429732),(1540,1026940575633997924),(1541,16711999717),(1542,103366241173657),(1543,59489889687644719326815724927050891286),(1544,106389051208817217095598111),(1545,812122821762973238486863740936),(1546,8855121781692070961176),(1547,14130750960895399886936),(1548,2454463750953809586020820575731734),(1549,75564874335441879278280861),(1550,38388007003775639510253630),(1551,136349642727448),(1552,16644243497),(1553,314470925933343368481358725158),(1554,123705327009940),(1555,9408911461862038323366),(1556,1013430327111630998),(1557,8892371100950437871782),(1558,8855401035659521876039),(1559,9076843046387410083975),(1560,115461875736729),(1561,15348200036564627947600),(1562,812120101089506725772176728081),(1563,9372026932528314458153),(1564,1080950779504418839),(1565,886400735498763035596462563366),(1566,14093884498192559169598),(1567,9298239956233342033961),(1568,9150485846462082768921),(1569,8855148792848501743646),(1570,136349643374633),(1571,12148039833),(1572,9076870068535266418886),(1573,16644472873),(1574,14093884498194169970750),(1575,136351522684969),(1576,1035914782559625239),(1577,7896021713497137275014),(1578,125355601207437),(1579,135802303979668),(1580,1053944579265675409),(1581,103365905481791),(1582,1144032513120985214),(1583,14093884494344469831742),(1584,123314603042287727034376258),(1585,111225344864159682825683021),(1586,1130538760830238870),(1587,2454463750953809599533818548191264),(1588,107598567378292547061915721),(1589,3023129),(1590,7932901679850289528979),(1591,1116994974048518160),(1592,2576175540340474259280834415018016),(1593,1117018059497611305),(1594,106390158035981287140098077),(1595,77078171589914098054824056),(1596,108313439338637),(1597,1139518470012215444),(1598,8117513257767505510534),(1599,7674777890300112208007),(1600,120960373399709),(1601,9076766473646993891463),(1602,1148536116574019785),(1603,139102315454665),(1604,9150553446643297149048),(1605,968373436425642131),(1606,13577871053491706593360),(1607,20106967047813608239381041546313072657),(1608,623989487394092257652428128390),(1609,314473646385435442613838397520),(1610,1026936177184645273),(1611,14020097521898996146236),(1612,14020088509750529450013),(1613,9408965508355497582782),(1614,1117010915759415416),(1615,14093884496544902029359),(1616,14093884494344268161071),(1617,307042983687519092713074475052),(1618,13134604256868827963428),(1619,1144031963700273247),(1620,3969998171224864727779392751712516402667880470),(1621,9224480049372071608498),(1622,1459210814321369092),(1623,107598678076773038438522948),(1624,107598678058756989990314020),(1625,120960709066900),(1626,7748752016770491319457928652120096),(1627,38388006895649661806395414),(1628,120960708944029),(1629,77078245480481981489201327),(1630,812120101421584151194838286344),(1631,310373078685703459711817846126565716066336),(1632,16644751479),(1633,127008023060630),(1634,115465033918165533286129695),(1635,9408911461862038323398),(1636,990910128676315293),(1637,108312969494662),(1638,14093884494345342009403),(1639,9298167939327006572692),(1640,38388007003775639107592223),(1641,72845418376549429549342860),(1642,70730204196258027646017698),(1643,2109610787560398836092709978243080),(1644,6494042136800291520647),(1645,1108007568553853078),(1646,8264956589473904402528),(1647,812120101569158100485777981445),(1648,9335169515515287289976),(1649,8264956589473434591328),(1650,9150670547930928717944),(1651,125359158264005),(1652,125358420066452),(1654,9372080983420290474079),(1655,74357129229057800495366290),(1656,2576175539736011349473519827648544),(1658,122408425186410819356295234),(1659,119688342092277903713206338),(1660,15237582630764162039870),(1661,139102650998985),(1662,3995892212767469942516154976436232),(1663,77078245480477032680317118),(1664,8855446076609772716231),(1665,12617949347),(1666,138000857333908),(1667,9076838533990616055943),(1668,99515802632220),(1669,99516809453716),(1670,2576175539736417191355040100188240),(1671,12148039708),(1672,13208337187768711561257),(1673,1080983771162443888),(1674,13614134027244725207072),(1675,14020088509751603462235),(1676,8560226109437932347527),(1677,74357498236005667501834374),(1678,594281344819589377503037358216),(1679,15436906723),(1680,115461875736723),(1681,74357535088955371162083490),(1682,15827743316089871466528),(1683,7674750867053080666247),(1684,38825129559574344707721234465485113576522139844649),(1686,2576168112700718175857000131002400),(1687,12987449133546267705376),(1688,14093884498194169970782),(1689,68916557090809215412502669),(1690,963857187447447575),(1692,106389051208817216625811481),(1693,107599010100150317097787465),(1694,1117002665260949529),(1695,130307430351045),(1696,99139259408901681300668424),(1697,136903627710633),(1698,140202431144134),(1699,15532703510497325809752),(1700,9408961004756541432034),(1701,981886983952621719),(1702,887312492832915590),(1703,115759001155155279460712486),(1705,13909281932424078098464),(1706,905331838540906661),(1707,103367696007569365969592342),(1708,125908175888532),(1709,2535603292888878138225495933976605),(1710,2535603292888878138225495933952025),(1711,314470019017617729175188652064),(1712,106389051217824415410814993),(1714,515044718053547161499015979150),(1715,2576175539736601708340871393149008),(1716,115759148765143262890180658),(1717,15385147574504980783164),(1718,905311496300560529),(1719,87971199107219),(1720,2495028564418346339810553052266518),(1721,170160791926406762045179126039182974386198),(1722,107764287692953),(1723,123705326993544),(1724,113643491687329515422023753),(1725,1035941177416278153),(1727,19608344260406572436277187413438677014),(1730,13023946316472826789976),(1731,136905708413159),(1732,111225344855152483302244369),(1733,7785431311701242953865),(1735,2089328377956747197197808744792086),(1736,74357424376962982666748038),(1738,103366958029716727928528918),(1739,720663361822457991),(1740,87421443252359),(1741,14093884491596093440062),(1742,2292184663456931934276724996833312),(1743,1026936725665284244),(1744,106692315812007136153272408),(1745,968361891083649159),(1746,139104798285972),(1747,1049447026616762533),(1748,1085493418707771593),(1749,2576128490155799620174094440693794),(1750,13171538282360964087868),(1751,628946084324738670260160675976),(1752,136904701681775),(1753,106389641527148872540086289),(1754,87971199090823),(1755,103914117693575),(1756,136905171460325),(1757,981897982155882520),(1758,292183169117072673797705031709),(1759,99516138307731),(1760,1031427680908943508),(1761,1013431976714305617),(1762,8302025743298712903840),(1763,8228180212511533465736),(1764,8634089656273023344775),(1765,2454463750953809617551515592458276),(1766,1080990362527146057),(1767,87421443293332),(1768,14765162643),(1769,1040449725517054102),(1770,115461875507347),(1771,8302025739450421870751),(1772,905316444102901908),(1773,135802840621203),(1774,106389051217824415410806801),(1775,1139548160517439645),(1776,136905708331177),(1778,2924853),(1779,115759001155155279460712518),(1780,106389641527148872540037137),(1781,1108003719927685270),(1782,15200554017583746711632),(1784,1062977070778040521),(1785,6235715653377287422097),(1786,14094540948),(1787,64987400661665223802036359),(1788,110511590154375),(1791,135254830145734),(1792,1108007568553951367),(1793,2292169806060655839924442538180616),(1795,74357129229057803783684231),(1796,139102650605721),(1799,8892375592454497796232),(1802,12987232960764153921624),(1803,70123933275823716049158279),(1805,125907571474579),(1806,1044962122512498852),(1809,116010624778388),(1814,905323042246492313),(1816,125908511432852),(1817,1013420429225042073),(1822,16711999657),(1824,118209647943773),(1825,136904567349417),(1826,106389641527148872540069905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde422482711581 0x16a434186851932 0x20b441a884910ee 0x18b426b8591180e) (w 0x193c4f38ccf0afa 0x1d5c12389dd13c6 0x13c45798b0104ce 0x8942e0832906b6)) (q (w 0x124c5328b311556 0x2bec0e081cb0d9e 0xad44ed86c90526 0x2cc19b8dc1055e) (w 0x239c49989df13c2 0x24240d388a1033e 0xa406d8cdd032a 0x3ec4e486ed005e))) (q (q (w 0x216406a80570236 0x1d0a19bc1af19c6 0x15f4328858f1786 0x2bcc58089dd13c6) (w 0x2cc455585c106b6 0x2bec0e086cf0926 0xad44ed86c90526 0x24cc4f08dc1055e)) (q (w 0x3ec4e48531005e 0x242419b89e9064a 0x15c08d8cdd032a 0x1126671885901aa) (w 0x248c4db8b0113c5 0x73c66889db0992 0x279c10682070b82 0x27a4224830b067e)))) (q (q (q (w 0x67c4738177066e 0xbc66e81951212 0x15c08d80fb1392 0xcde671885901aa) (w 0x1b2457d841b1661 0xd0c15782b50d7a 0x46c07d833713ca 0x654671885900ae)) (q (w 0xcde06a89e119ba 0x16343e4862d150d 0x205c32788291492 0xcf42b682671032) (w 0x27ec228857d02ee 0x17042fe85251422 0x22a448989d51602 0xbc57d8aab044a))) (q (q (w 0x69c0ca80fb0052 0x2e5408d8a0713e2 0xd4c27880630836 0x124c532836d06b6) (w 0xa4c0e081cb1bea 0xad435e86c9052a 0x3546e082af1a06 0x135e6d689628893)) (q (w 0x8142c8c343023d 0xcdc22480d50cdb 0x8345948b409063 0x22860e783090616) (w 0x80619f8201023d 0x83445080630b79 0x80606a8201039e 0x80419fc1ff0b21))))) (q (q (q (q (w 0xcdc22480d51062 0x2aac66c82249063 0x333c64883e300ae 0x22860de86c9052a) (w 0xbf418488310562 0x35422483070616 0xc244504449866e 0xac4183830b05fa)) (q (w 0xcfc418c0d5056a 0x2f34629433f81aa 0xbc19f82af1a9a 0x7fc08f811b032a) (w 0x30ca19fc83101aa 0x227c228862d180e 0x310c60348a193a6 0x1bf465f885f0a4a))) (q (q (w 0x1bec66088a1098a 0x14942628cbe9143 0x330448a89d71663 0x2cc44854b418df6) (w 0x193c5a088a11396 0x2bec2e0833d04ce 0x333c1f18aab044a 0x72c0e083371346)) (q (w 0x2c0453284f10526 0xcfc6fa81cf06da 0x6540d3819f02ee 0x3ec66080291b6a) (w 0x124c1a980570236 0x6e415782950d92 0x112437d80d51062 0x194419289589143)))) (q (q (q (w 0x27344ec889f08a2 0x32fc26289d3120e 0xd145948af30b82 0x33044508757194e) (w 0x69c0ca811b01f6 0x36d402b8b0102ee 0x29941a9836d09e2 0x1b2414a8df50926)) (q (w 0x1bec19b80d5055e 0x20c40e781b90892 0x131460c4337867e 0xcdc33682008893) (w 0x80606a8831067e 0xcde447818711a9 0xcdc0be81811119 0x16fc3128bd2866f))) (q (q (w 0x133c4da433f8dea 0x11344e0466d898a 0x94c344483188a2 0x29e420e42498492) (w 0x98412082de84a7 0x5c4557815902b6 0x33c4a185bc85bf 0xbc01984b8911b)) (q (w 0x8c01384b89143 0x25665e387429287 0x162c1f886311581 0x2f6253cc1af0b1e) (w 0x1cf2557c6f9070e 0x2b0257dc70b0a5a 0x2cc60d7852d0a5e 0x2d062b783eb0ad5)))))) (q (q (q (q (q (w 0x2fb25e0c1af1781 0x6bc3bb4bc7835e 0x160d780048eef 0x1df23c1c1af0f05) (w 0x6bc3c0477d835e 0x1eee0d787ba8f03 0x1ef203bc1af00ed 0x6bc3db47bd835e)) (q (w 0x1e1e0d787868f6f 0x84a3c4c1af0f11 0x6bc4c84213835e 0x2b060d78ac09323) (w 0x36aa06ec1af01b9 0x17445141af835e 0x3145694bd3918e 0x1ed63da881097db))) (q (q (w 0x20463088063041d 0x306610a836903ad 0x15f432885c30e89 0x310e29787429867) (w 0x2162648c44b0d11 0x32fe4f0800f0016 0x215a66cc78307a1 0x2cfa66ec2ad052a)) (q (w 0x1a746a34b3f898a 0x33ae1fb83c699c7 0x27fa627cc4f0219 0x2d7a679c6db0dba) (w 0x34ae2aa8b5f8376 0x2a0a05bc0b717bd 0x2f7e07d88a11286 0x34de55d83970971)))) (q (q (q (w 0x195c39e840d0d05 0x2194189885d1492 0x35461c985ba9a8f 0x1fda6b1c6f903ce) (w 0x317a6bec5210a36 0x38c2554d818dca 0x281a6c1c6e50a62 0x9c1ca4d8d858e)) (q (w 0x36ae2f585b69b27 0x36d41578d4d1ae9 0x1f841bf4dad81aa 0xe4c5d1437f8fee) (w 0x378e16389809747 0x37be08e80a7023d 0x28fa6fdc45118cd 0x188c6f84a3f8e0a))) (q (q (w 0x19445774df18c4e 0x381607d87da9bfb 0x2f92705cdef023a 0x11fc4804e0d8de6) (w 0x2b02480c6f315aa 0xdbc2dc4e118c6a 0x18b42918bae9c27 0x1dbc3b88a03197e)) (q (w 0x38661f183df07b2 0x45a70fc2c31301 0xdd41d44e2181a6 0xb941ad89d11c4b) (w 0x189c31186070b3a 0x38a671982009c4f 0x12a2715c02f1715 0x1c143914e2f81d2))))) (q (q (q (q (w 0x38d60e0859e9c67 0x125a71bc2cd140d 0x13f447780d306da 0x18b43828b3709e2) (w 0xf641f18c090da6 0x3ac2554e3987be 0x38fe06387da9c77 0x46a723c1a90219)) (q (w 0xd52724c0f50192 0x2a842cf4e4b8152 0x188c111821f13da 0x11fc4ab421f8c4e) (w 0x188e12a8ac08447 0x1f5a550c5c31bf9 0x3c460747d786ea 0x1eac3db4c0f86f6))) (q (q (w 0x1443ed47ab8392 0x393607c84b89bfb 0x320a727c6bd0559 0x2ba43eb4c838066) (w 0xcc1cb47d7945e 0x394e32a8ac09ca3 0x1c9272ac2e513a1 0x2fac6674e578e0a)) (q (w 0x1c0406a86bb0d7a 0x17342618e269cb3 0x2e544df836d0896 0x42425443d987b2) (w 0x131c22583750b9a 0x34c1ec84928213 0x24a44b388ef033e 0x396435d89810586)))) (q (q (q (w 0x220c51987ed0e02 0xb944e887e71102 0x19443b28a0b07c6 0x1dc44f0840713ee) (w 0x1dbc50186270c4a 0xf66465875b141e 0xde41f5801701bd 0x324c2c4872306f6)) (q (w 0x170c2be89630b72 0x37c44f686d30c5a 0x1b8c382899f0c36 0x22045198829098e) (w 0x207c08489bf106e 0x220c40387ed110e 0x395429186510fce 0x282c20389f707b2))) (q (q (w 0x1d9450789e11406 0x18943ad87710ede 0x148c71c40df8c4e 0x26fc22585850986) (w 0x1f6c0288e0a8213 0x29521bdc1a71916 0xdec45282731c82 0xf661b6848e86f7)) (q (w 0x16ac30881f112cd 0x20a441b89bf12c6 0x186e44088830896 0x20dc4b181f10b55) (w 0x220444189671052 0x386408487e70c22 0x15f436980df0b82 0x280c328862d0dc6))))))) (q (q (q (q (q (q (w 0x18963ad8a0f0ede 0x112c64985191201 0x37c2e083df137e 0x189e316870513ee) (w 0x21dc57487d31a51 0x267e2be886f10ea 0x13c427e8aeb11dd 0x18444b3899f0e46)) (q (w 0x170431289d10c4e 0x1b8c38280df0da6 0x1dbc50186510c5a 0x18964fb875b141e) (w 0x148c3f3861b1925 0x1b4c06f85c11c32 0x18b437187050afa 0x283c3b78a030ca2))) (q (q (w 0x1abc5dc461b8eb6 0x220c4038837143a 0x23be37185230fce 0x232a694c75b141d) (w 0xdec70f4df18592 0x259c2e0810913a2 0x17ec72389e10896 0x1b4c69485f9137e)) (q (w 0x27b43b28a0b0c5a 0x37c2f98a030bda 0x37c2fd89671be2 0xdee3b78a028213) (w 0x27b4313861b13a1 0x37c4fb86070c22 0x1dc44f0875b141e 0x229230dc7651416)))) (q (q (q (w 0x9cc08e88b31bfa 0x155c5e4819501f2 0x1b8c1f183df0a32 0x2744225861b12ce) (w 0x27b430289bf11de 0x19443b889e10c4a 0x27dc1bd875b141e 0x17043b28a0b0212)) (q (w 0x23bc4e8890101be 0x18944f68605137e 0x278406f85c107be 0x19443b28a0b0ee2) (w 0xdec4fb875b141e 0x186c4b38df10212 0x159a06fc10906f6 0x112c26181098a46))) (q (q (w 0x16245bc83a886f7 0x124c069851687bf 0x34c08c43e3891e 0x18c43178ac08c37) (w 0x1b8c595841c8c4b 0x229607c8aba8c4f 0x220c35788371771 0x1944371841d0c4e)) (q (w 0x14408e49ed86ea 0x213e1ad884e93ef 0x38da595c02d072d 0x38ba465c8cb01be) (w 0x87c4b34b798a46 0x149c32d873c843f 0x143c29f85789a53 0x20f63c3883c8af3))))) (q (q (q (q (w 0x1c8a6f8c2f91581 0x318226cc70709b2 0x37f62b5856f09e6 0x382e38482ef0e49) (w 0xe5270cc6590f6d 0x1c1420e4e1f8062 0x1a2411686829c4f 0x202e27e880a9c5f)) (q (w 0x7860f087890f5d 0x232a3d7c76b1415 0x30944654a0b81aa 0x15c71f4e379416) (w 0x38e64658119023a 0x38dc07980f70fb5 0x21745248bf9121e 0x2e544df84c90dfa))) (q (q (w 0x232c0d586db1416 0x1ebc06f8a070d9a 0x38e46458e048f5f 0x232c0d587af13a2) (w 0x37c5038de31c8e 0x1d7c4f047af93c2 0x27823d7c7af141e 0x179410f47db8ee6)) (q (w 0x281c3ed8a030bae 0x87e3d785c101be 0x87c4c080df1b19 0x179635485aa843f) (w 0x2ed23d7c651083a 0x8044b347db81be 0x156c46589810fb6 0x3c43be421f843e)))) (q (q (q (w 0x232e0ef8c0e8fb7 0x93e12782550b55 0x37c50382c7043d 0x87e0e0820681bf) (w 0x159a487c2310d15 0x67c30d49678896 0x26fe01384c09303 0x16ea4e8c0f10f05)) (q (w 0x69448449e183b2 0x8ac3454a03831e 0x7c60f887b0940f 0x17d62fa846b0789) (w 0x67c06883091809 0xc7e386831e81a3 0x331a505c0790069 0x283e2f586670b02))) (q (q (w 0xdc41ba87b90365 0x18fc30085a48367 0x2f865f082b4976b 0x30160ba84310ea5) (w 0x36aa607c0eb0959 0x322e37a85810cce 0x16726c6c1db0b5d 0xca26d5c5810bd6)) (q (w 0x37c112432981be 0x290606f8a40844b 0xc0a52ec0df14b9 0x37c59a430381be) (w 0x2dc606f8b70966b 0xc3a5f1c0df17c5 0x37c182430f81be 0x316606f8c58860b)))))) (q (q (q (q (q (w 0x3a005c0df0015 0x37c142400f81be 0x335606f8cd4850b 0x3722555c0df1555) (w 0x37c16f4dc981be 0x2a5e06f8a9685bf 0x34aa54cc0df1531 0x37c5af4d2b81be)) (q (w 0x2d7e126866481bf 0x1a2a6f1c2bd10a5 0x3816341866504d6 0x29b4461819b1161) (w 0x67c0d588e694db 0xbee3c382fa9c6f 0x6bc560831b0a65 0x3c00588548637))) (q (q (w 0x239c0cd88d48a67 0x2c42d419b9406 0x190c2cf48d5801e 0x38e63018a03839a) (w 0x46201cc039075d 0x15c0f64e3f81b6 0x73432185a49c83 0x2aac1a346438c06)) (q (w 0x7341074e5594ba 0x4ec0ba4e59952e 0x3872042c0f7010a 0x15f42c7413b8be2) (w 0x1bd41998cba9c3b 0x396e31685929977 0x56a09dc1cf0275 0x2c0084e5d815e)))) (q (q (q (w 0x4ac42d4e5f801e 0x247c08b82df00ae 0xf1c307847285bf 0x1afc19f4e618796) (w 0x398e11280df1976 0x56c72ac12d1ca9 0x399e1a382811ccb 0x1c2734c0a710b5)) (q (w 0x55c1a38405050e 0x1c672a8a5d1cca 0x266c3048aab041d 0x3dc08b4e55839e) (w 0x15c1034e6580ae 0x180c0eb4e6b83c6 0x1a12736c207041a 0xfac1d44e6f8cb2))) (q (q (w 0x17ec49085ba9ce3 0x39ce42686889243 0x95473ac23105f5 0x288628c8a209cef) (w 0x25ea73ccbcb0b5d 0x19443a24e7b8c5a 0x1cf46d8897c8e8b 0x7345bf4db1883a)) (q (w 0x3cc07b8ad29cfb 0x3a0633585b69cff 0x2a961128b551549 0x2b4a2a0c5411179) (w 0x151c45e4e8380ae 0x3a1e04f88a89d0b 0x2ff2744c02515a5 0x68c1a34bfd8ca2))))) (q (q (q (q (w 0x2dbe5b78ba09d17 0x203a746c0571029 0x1df46be4e8f80ae 0x36f63768dbc9d23) (w 0x1a12737cc9f1cdd 0x209c4b14e938452 0xa446b48ccc9d2b 0x72c11242918e1a)) (q (w 0x35a615782b50526 0x148421d83791721 0x3a660bf8a749d2f 0x3a6e32a81dd0b55) (w 0x216a708c6331c21 0x149474c4e9d81e6 0x3a7e3548a789d33 0x1d4a750c31111b9))) (q (q (w 0x153c7424ea38cea 0x3a9607988249d0b 0xf2c1e7841f0731 0x3aa632785549d4f) (w 0x35fa755c3750b71 0x35fe372852f06f2 0x3362756c66f0729 0x1ae42d04eaf86ee)) (q (w 0x3dc07988149d63 0x3ad63508b509d67 0x258a47ec8fd0f61 0x95c0f64eb78382) (w 0x56a12bc20f0416 0x181c380416782ce 0x3aee1758c5a9d73 0x2ea62258ba91439)))) (q (q (q (w 0x2fbe341835b17dd 0x2874085c6a90215 0x194429189ed06ea 0x62422885709d7b) (w 0xcc6198877e9d7f 0x1dfe0dc81bb0411 0x3aa2490c6f11241 0x18242764ea986de)) (q (w 0x1dac29189e489db 0x1e4a760c71d150e 0xe542df47a98f52 0x3b1607789129d87) (w 0x2252763c2eb02b9 0x1c6c6dc48958296 0x3b2642386828e37 0xdd4313810b094d))) (q (q (w 0x15ba085c6e50ca2 0x1f22313c683109a 0x148c37680ef16f6 0xb60168394909b) (w 0x2ee25bdc04916cd 0x19645604bb98dd2 0x196432b8e9e9d97 0xc7e18f87430e82)) (q (w 0x3a7e4f885d91421 0x432766c02f0b75 0x2aac1064ecf85a2 0x18c5704ed195c2) (w 0x822769c92b15c3 0x73c73e8aab01be 0x22d24cdc5811336 0x37c7684ed39da6)))))))) (q (q (q (q (q (q (q (w 0x29243d74ed580c6 0x2c3ff47af95d2 0x172c4f54ed7801e 0xd9c5a14ed993de) (w 0x3b6e3278d2c9687 0x394a5fdcbfb12c5 0x3dc5f64e538ca6 0x9947614bed82b6)) (q (w 0x2bea761c0870106 0x17646344afb8dca 0x3b7636d8d3098d3 0x15e2719c6cd1c65) (w 0x131c46b45798322 0x35e63668d7891af 0x28fa550c6e31541 0x1bac6c64a3f8dc6))) (q (q (w 0x2de62638b789b1b 0x34a25d2c6d51749 0x1b3c5d04d298dc6 0x396e3698e5a9dbf) (w 0x2e82181c3031549 0x1bac74d4aa58da6 0x3a6e2fe8ed49743 0x35a276ac52b1b65)) (q (w 0x1b946624d699a06 0x1f5e37487d6998b 0x2292465c6ed1195 0xd341bf48a58a7e) (w 0x6ce1a881b286ff 0x3842042c0070109 0x187431243518c3a 0x266e2f8899a8c4b)))) (q (q (q (w 0x394a3d7c6e30f5d 0x9747614e118c3e 0x112636f844884bb 0x3af24f6c5cd13d9) (w 0x130c5d44e538dd2 0x42e2e6810a9753 0x3a62148c31d0521 0x170c5fd4e99898e)) (q (w 0x267e2e7899e97f7 0x1c2733c18f1ccd 0x5ec03b4071831e 0x5ee0c582de80ef) (w 0x124216fcca514f1 0x35c28a82af0d92 0x18840d94317862e 0x2161ee80848367))) (q (q (w 0xa42310c4c31ca5 0x38c74c42918dce 0x179c2ea89f881c7 0x150629c854094f3) (w 0x3a8a214c4291c3d 0x3522652c54f0666 0x35262c085ed0cde 0x231a182c3051ad1)) (q (w 0x375a6b4c8b70ba6 0xe2c1aa4dd788aa 0x27d42e289fe9c3f 0x25ec2e2897c9ca7) (w 0x23142e288c69d33 0x254c3338c268b8b 0x34aa613c1bb037e 0x874335857f1b26))))) (q (q (q (q (w 0x2c0078358843b 0x19ae4d08ed88aff 0x26864c185cb12f9 0x27026c9c0f71d39) (w 0x26ea751c8cd00c6 0x15ba75ec9c10b96 0x1aac59f4e739ce6 0x188a205c40b196a)) (q (w 0x17bc58f4623882a 0x108404f4b3f8b02 0x3b0e03f8175196b 0x1916322836b0b45) (w 0x3b6611782290d15 0x22f2670c50719c1 0x3b863608711190e 0x137a221c4430d05))) (q (q (w 0x137e296847b0e16 0x2bec1e8862f0885 0xbb417987ba8887 0x11ec63487f69dc7) (w 0x105c772c4ab1322 0x2e32773ca2f0a46 0x1d944c24b8d819a 0x2b02774c2cd058a)) (q (w 0xb1c4674eeb87ce 0x3ba63b28ee91172 0xd4a620c4cd1881 0xdac1f2800b001e) (w 0xebc1ae8eae9ddb 0x1b9457b43b18762 0xf4c1eb855295ef 0x141c28888d48aa7)))) (q (q (q (w 0xe622780389d5f 0x14b4777c47b0955 0x38ee23e8e3a9de3 0xfd61fa84230015) (w 0x25e2330c7bd0cc1 0x14540ad47678ece 0x18c2fe820e9de7 0x356277ac8cf12d6)) (q (w 0x18fc1b486010b62 0x141c240848e8b63 0x3be606488249def 0x2c0277dc39d117d) (w 0xb144674efd80c6 0x3c0616988d29dff 0x3b0c0b68b1b02e9 0xb3445c4b1b80fa))) (q (q (w 0x3c0e1668a729d87 0x25ba782c2cd11a5 0xb2c4b44f078596 0x3c2e0e582ac9e13) (w 0x11e45480471385 0x3c3646782c912d5 0x3c3e10a82190669 0x6fc1f284810d95)) (q (w 0xb0c0864f11837a 0x3bc07488b09e27 0x3c5e6f289629e2b 0x12a278cc2c511a5) (w 0x13244db4f1b994e 0x2d760ed8b5c9e3b 0x230a78fc2c712f1 0x115c1e64f2185a6)))))) (q (q (q (q (q (w 0x141c2888cbe9e47 0x133426488be9e4b 0x6f418582ac9e4f 0x3545f04f298372) (w 0x3cae165895e97c3 0x16fa796c353091d 0x3cbe33981e90722 0xdcc798c47b19b1)) (q (w 0x3af2799c813160a 0x29c06c4ebd9b9a 0x3cde1f283569e6b 0x29e44e085cf1375) (w 0x3c762628f1c94f3 0x3ce64758185118d 0x22ba79dc2cb0219 0x3cf62b588d702fa))) (q (q (w 0x110479fc4fb0ae1 0x22d40c288d89e83 0x3d1606b88ae9e87 0x3592205c6df0815) (w 0x222a120c09d0482 0x222a7a3c8cd1042 0x129a7a4c8af030e 0x3a821a6c34d069e)) (q (w 0x3624456434f8616 0x42a61bca15186e 0x3032085c9ed0d56 0x340c48f49ed9aea) (w 0x35d606a84949a07 0x198c6ef86c1159d 0xc4428a80d3033e 0x3a862228f3e8d83)))) (q (q (q (w 0x34ce3ec8d3302b9 0x45a280c7b50a01 0xd7c60947b580a2 0x198c6ef4f3f808a) (w 0x3d3636088e89e97 0x27427a5c5151e95 0x159a4e8c34d1c76 0x29827a7c44509f6)) (q (w 0x15ba7a8c65306f2 0x292451784c50816 0x102e433881f10ba 0xdfa7a9c47d0959) (w 0x7625384ab003a 0x38127aac0d3092d 0x1a2c41f81f50b5a 0x11401e83f1000a))) (q (q (w 0x11f42508b670752 0x7d629085230d5e 0xfc647b817d122d 0x3b92702c287040d) (w 0x7941874ee586e2 0xf3a72cce59041a 0x3d5e1b480630c12 0x8047acc7691305)) (q (w 0xb1c79d855b1eb7 0x3d7e10089b29ebb 0xb1c7af89491eb5 0x3d8679d855b0dbe) (w 0x3cec163867d1eb5 0x28242804f638ab6 0x31a423d83710ace 0x3d3425584a90896))))) (q (q (q (q (w 0x5f40778f5d198a 0x20a47b080b30e3a 0x21745248a2f10be 0x3d7c37e8867103e) (w 0x1b7c262855b1e76 0x3a746f94a099ec6 0xfec6804c699cca 0x79c04f8097006a)) (q (w 0x32442d807901ee 0x2624085897d18d2 0x225c3ab805d050e 0x8041cd88ff1306) (w 0x31a60bb855b030e 0x31a410086c111b9 0x156c1638f631412 0x1b067b08f3b098a))) (q (q (w 0x1a6434e8a9f0add 0x1d5c4a4844b1312 0x156c36f82011eb6 0x28261638f3b098a) (w 0x4f401483dd172d 0xd1c05782e310b6 0x1741438769022e 0x237444b851502b6)) (q (w 0x604554834f1b82 0x5dc2ad815f02fa 0x1741438e58972f 0x1c446e4c698be2) (w 0x225c0c38aa9069e 0x16042f88e7d18d2 0x1d5c4c4810b12fa 0x2e5c7ad88ff123e)))) (q (q (q (w 0xb1c100855b0736 0x282479d84c50ab6 0x1d5c4c440718d82 0x33142ad834f8402) (w 0x1b061638f3b098a 0x297c6f780f710b5 0x23fc504c063032a 0x2924360820112ea)) (q (w 0x3cec2ad885d145e 0x25d2360c2c700e2 0x2a3c2b74b978402 0x3d5c1e5843506de) (w 0x2e5c1b480630c12 0x1b0437e869d1ebe 0x13142ad86df058e 0x23fa360c0711e76))) (q (q (w 0x2aa442d817d01ee 0x2e5408e8def01aa 0x156c1638b9700c6 0x3cec03886c102ee) (w 0x1b0607587da80e3 0x3cec2ad82c7069d 0xd8a038c0710a46 0xd3e1d783a90026)) (q (w 0xfbc1a787dd1af9 0x219c3f88c670752 0xd8e36f84c50dfa 0x35f43be86c11ea5) (w 0x232c1d4835f06ba 0x21745748a2f06ea 0x303a3edc8670fe2 0x1343c9800508fa))))))) (q (q (q (q (q (q (w 0x232c1d483af0026 0x2d0a002c0b306ea 0x1c74781404d8d8a 0xd8a3c9c73900e2) (w 0x2cc26286df0fb6 0x338c44148cb86ea 0x3bc36f8cc50956 0x366c513801c951f)) (q (w 0x66414383470632 0x2d0463a8f470896 0x102c524881f0ade 0x131436f885d10ce) (w 0x102e46685231192 0xaec4cd8745118d 0x1b3c25588c50572 0x102c37e869b0d3a))) (q (q (w 0x131436f8a8f1162 0x22e41858523116a 0x395215dc8cd058e 0x1b3c45f88c500c2) (w 0x15bc7a386fd0896 0xaec517881710ba 0xc5c4578769119a 0x234c29182c71172)) (q (w 0x3cec26286df116a 0xaee166879300e2 0x1cdc3d784f11bd9 0x79c21a8245118e) (w 0x81c04f809703b2 0x1b0c42b805300f2 0xc140e58f0b019e 0x22c41a3832b14ba)))) (q (q (q (w 0x22bc7a4817d050e 0xc2c3b48317119a 0x234c29182c71172 0x1c479d84c5116a) (w 0xb3415d81770f26 0x18241b483c880e3 0xaee36786fc848b 0xc1635784a10b51)) (q (w 0x2c7a1e4c6990df9 0xb1c4c4440b8c12 0x1e4e16389828e8b 0x2a3e03887690b96) (w 0x25f25a1c2c71331 0x1da43c94c0f858e 0x2e5e1638b968f27 0x22ec1b48e1f0795))) (q (q (w 0x2d0c5cb8c6980c6 0x178c79d85c10ab6 0x178c7698c0f00e2 0x1c42e08f3b0f26) (w 0x1e4e54787691dd2 0x1e4a547c5e3138d 0x6e46344793859a 0x8044634b43967e)) (q (w 0x28bc5248af6972f 0xc2c0fd840a981f 0x169c3358ebd039e 0x22d44cd8ad68817) (w 0xb342058b970402 0x1e4c2ad8f3b00e2 0x172c46640718ed2 0x134643440b918e))))) (q (q (q (q (w 0xf2c20f83990016 0xda40318f571dee 0x19ae5478a14809b 0x1e4e4ff85d1138d) (w 0x266e4be85d112e9 0x1242547c0711e55 0x391c5474b9781a6 0x2dde2408b76951f)) (q (w 0x31a61e780270789 0x3c7a643cabd11a5 0x1c446180710402 0x1c6166876b151e) (w 0x366a547cf29123d 0x3a32671c5b9093e 0x29246714dc18192 0x10c66f4ce395d2))) (q (q (w 0xa7c15f85ae99bf 0xa1c5c24ded95d2 0x37ce77284a8970b 0x25623cdc44f0f35) (w 0x3b040854e1f8c9e 0x2a1c4e189fb1422 0x39663b287690e3a 0x39964f284c31385)) (q (w 0x42a72cce590eca 0x3c4c45c4e7d8a46 0x1efa746c10d0592 0x369438047bf8f0e) (w 0x1c472c4da581aa 0x1c745434e599c8e 0x110a760c0711d3b 0x193c71d8f3f0f06)))) (q (q (q (w 0x28bc52487ed0626 0x205c40d881d0b6a 0x33841bd84090722 0x6c11f873709e2) (w 0x28144d48ad303aa 0x1c44b589f10bc2 0x1b1c14a85230dca 0x303462b82b50d86)) (q (w 0xc2c14d80711572 0x20a40748ee68723 0x15bc1af8819102e 0x233c025818519ae) (w 0x148c18b88f30722 0x28144d48ec10dca 0x112c4b589f10bc2 0x312c03889e51422))) (q (q (w 0x25ac7328e590c32 0xe463b480711386 0x110e26184c7117d 0xc7a66bc735092d) (w 0x2aa408f431f95da 0x30c46fa836c95db 0x396606a82af0d92 0x125c3648da717fd)) (q (w 0x396418a873514ca 0x462760cda501aa 0x64c6cc8ef91d4a 0x3b966da87fe9d4b) (w 0x1d8c1c8c7650721 0xe4672383909dcf 0x30403580410ef5 0x1d02020c1c706be)))))) (q (q (q (q (q (w 0x3122035c70d063a 0xbdc5a840c18cd2 0x14a6294856c8cd3 0x12ec25e854b072d) (w 0xc8c0ee88fc8e1b 0x1af460d477b8dce 0x88409a48fd8d6e 0x3be61638ec29893)) (q (w 0x3c0e0de81bf0d95 0x12da624c00d1891 0x20a46574f0b8702 0x3c2e29d8f0a9e3f) (w 0x14cc1a98cd50be9 0x14ce005800f1a26 0x31922fac067023d 0x1a643964c658d6e))) (q (q (w 0x195c3a147298e52 0x14245bb472d8a4e 0x344e2e68e2496ef 0x3896337838d198d) (w 0x19ea045c42f0115 0x7c42c547518ea2 0x22044418829106e 0x15f47138651175e)) (q (w 0x145a0f8c62d0da6 0x3ca624b849309c6 0x3cae44b805f12e9 0x17c44780f310c5) (w 0x241407987fe911f 0x47c08c8db5111e 0x1c4c18089ac911f 0x283c0198c8a8603)))) (q (q (q (w 0x322e3648df4935b 0x3d1e35e86c9096d 0x3d361aa8357096d 0x13c427e8cc90021) (w 0x318e2228c629993 0x45a70fce1f0b7d 0x1c1c1a84f5380ce 0x13f464c87271eb7)) (q (w 0x3d6e3848f5a9ebb 0x2c427afc4c31cf9 0x34ec5604b1184d2 0x15242a188d49ec3) (w 0x3d9603889769ec7 0x1dfa401c5ff1005 0x1f843db4f678512 0x247a1bec37d1ed3))) (q (q (w 0x6e436686d117c2 0x1c6c5e746d18436 0x1fea38dc21b0376 0x130c5c84be18586) (w 0x2b827b5c3750896 0x6ec00489210bf6 0x3bb41b64ae1837e 0x39c61f78e709edb)) (q (w 0x3c427b7cbff123d 0x3bb41b58f118e2a 0x21b27b8c62b0b46 0x104c56042bf857e) (w 0x152c1de83969ee7 0x1c040db811d097a 0x3dd623f81950de6 0x6fc0dc8601163d))))) (q (q (q (q (w 0x35860c38d609eef 0x3dd47bcc2c715a5 0x24006884115fe 0x3dd647d85a7116a) (w 0x251a7bdc2f70021 0x3b4c7b389331cfa 0x1dc44994f678ee2 0x251c3ff8e7d1efb)) (q (w 0x254c7b3860d0c22 0xb1c789894b0eb6 0x3d9e7ba8009001a 0x3b4e1cd86111da5) (w 0x251c4a9844b1695 0x21027bac76f0eb6 0x39f446c84f115d6 0x251c4a78b9f1eea))) (q (q (w 0x1dc43b787651266 0x1ffc45a875b12a6 0x340048f131da6 0x240068f791ece) (w 0x2e7e20f839695d7 0x18a41ee84e91201 0x11fc3798f030eca 0x341cd84c31082)) (q (w 0x2c7a7b3c2210012 0x3b4c7894b1f8c0a 0x1dc44998f671256 0xb1c4a5875b0b4e) (w 0x17240f84aeb95d6 0x3d9e623891e9da7 0x6e40de8aeb1edd 0xb1c42d4aeb916a)))) (q (q (q (w 0x305e60b8edc9eeb 0x19340df81b91761 0xb243fd4bb18b3e 0x323664685a29eff) (w 0x1bc43e3c7c70b7d 0x176422581bf0376 0x3e0437e8ad29f03 0x217c3fb893b0c5e)) (q (w 0xdbc1ba83711092 0x2644414869d08f6 0x346f984ab0952 0x1bb44a089250012) (w 0x10ac5c7462f8bb2 0xdbc1ca841f16ce 0x9a41398f8110c6 0x3b9c4a7862d0d16))) (q (q (w 0x2400689210ff6 0x112c1cd81bf0376 0xc4c3f785850932 0x217415d894b1012) (w 0x2e3e37685d9145e 0x246c43180371c09 0xdd45ae8189075e 0x5dc5c7885515d6)) (q (w 0x6e4004800d0ade 0x20e43f7844b0376 0x176451788171012 0xe44490894a971f) (w 0x6fc0dd800900e2 0x21247c049218932 0x24d42c4894b1052 0x24ec490894f0c5a))))))))) (q (q (q (q (q (q (q (q (w 0x1abc1b7837506be 0x12ac254862f0d3a 0xe6c2c285d9171e 0x35241ca462f8dda) (w 0x6ec004871b179e 0x246c1438b129243 0x3dac0c482c910c6 0x19f4490885515d6)) (q (w 0x6ec0dc8009001a 0x18bc49b84990736 0x6e410b8bb09237 0xb2c3fd4921837e) (w 0x21b449d89210be2 0x2b4c33e871d0d9a 0x24dc004800d1236 0x1c44a7462f8c5e))) (q (q (w 0x3448d8ad30c5e 0x1d944a5462f8012 0x216a48dc07110db 0x6e40de8bff1e26) (w 0x1264570800d0012 0x3a4575893b116a 0x2fac7ba4ae18c5e 0x207c2b384fd11b2)) (q (w 0x2b845698d7910ce 0x3a445a891b129e 0x6f400686ed0c5e 0x3dd2317c44b0012) (w 0x207c2b384f10756 0x112c36886fd10ce 0x18bc42086e10bc6 0x215a368c009001a)))) (q (q (q (w 0x34368891b859a 0x2c942d146d18012 0x1efc13a4ae186de 0x304c0258aea8f7f) (w 0x181c1ad88550ff6 0x24842d185c10bda 0x1ca4315862d126e 0x206440d8a330fda)) (q (w 0x253c17584fd0ace 0x247c5478d0f1a06 0x6e4004800d0cfa 0x1b444a5844b037e) (w 0x302c49d404b858a 0x252c025893795d6 0x13941ec404b8da2 0x1d6c1ecc62907ae))) (q (q (w 0x1d9423f8b139e06 0x1b444a586f30096 0x24006862f1082 0x3c0a025c39b0442) (w 0x210423f86f307b2 0x2400689530a46 0x12c1cd875b0442 0x1c0c27c8aa487b3)) (q (w 0x1bd441f87530f66 0x23ec49d8665065e 0x250449285250fb6 0x217c51984d90a32) (w 0x12c20c864f0da6 0xc4c3458683049a 0x18b422585d910ca 0x1f0c13a462f8e72))))) (q (q (q (q (w 0x382c3ec891e8ccb 0x11fc46c8ac1031e 0x13c427e84f905d6 0x38cc47d88e11082) (w 0x249429587050a46 0x18b436984d91282 0x1b46004800d0ffa 0x382c0808bcd123d)) (q (w 0xd7429a8ac102be 0x12dc1b783a906b6 0x210423f8a430dee 0x93436889530c5e) (w 0x1a2c34189450832 0x28cc3f8831309b2 0x217c43388651052 0xf6456986e11af2))) (q (q (w 0x1ff42ec86d30c5a 0x25044928009001a 0x12c28c844b0736 0x342415943d9929e) (w 0x13e45608e0b123e 0x1c9439182eb09fa 0x24940dc8009037a 0xdbc25b44d99282)) (q (w 0x18ac2d1835b0752 0x11fc28c81bf0372 0x14d6004800d1082 0x14d43928a0709b1) (w 0x24842e0804b0896 0x11fc78187030cfa 0xf64004800d1082 0xc4c43387f10d9a)))) (q (q (q (w 0x253c3708d7910ca 0x10647768c8c89b3 0x10660df81b90812 0x147c47d8a451235) (w 0x2194189841909b2 0x3c0c38a86e11af2 0x3442086f708fe 0x19f449085c10012)) (q (w 0x112c025894f07b2 0x93612686828833 0xc4c20c85350d16 0x35e443388650fe2) (w 0x253c025844b0dc2 0x1bdc33e89210b82 0xf64004800d1082 0x2b4c3708d7910c2))) (q (q (w 0x253c004800d0eb6 0x10ac5a283628833 0x2494004836f072a 0x126428c839b1282) (w 0x168a1b1c52511f6 0x18ac03f84d99dda 0x6240ba872310c6 0x2400681770abe)) (q (w 0x147e28c81bf0372 0x1a0c337862b09b1 0x24006891a89b3 0x193c7b886828a6b) (w 0xd8c0ba85bf0862 0x112c0df81bb0372 0x149447d85850a32 0xf741eb8f1086c7)))))) (q (q (q (q (q (w 0x6e432784d88c5f 0x7d474844d9837e 0x12b4022803d08fa 0x13642df836f075e) (w 0x1fec1b180db0c5e 0x654575893b0be2 0x240068535020e 0x250449281bf0376)) (q (w 0xf6449085c10896 0x149447d832f0cfa 0x2ba451786cd0096 0xc4c43387f110ba) (w 0x10643768d7910ca 0x2ddc28f403d929e 0x24747a181030d56 0x2bac1ba88cb020e))) (q (q (w 0x28bc01e86f510aa 0x1b3442f885d1466 0x2504004800d1af2 0x24842e0894f0896) (w 0x1bb424c867d07b2 0x106429288fb065e 0xb24575403d8096 0x17b430388550ff6)) (q (w 0x24006803d1296 0xf633e83d91242 0x240478183dd0c51 0x11623f82210de6) (w 0x1140fac2cd15a5 0x24006885515d6 0x2b842df40458736 0xf5c3f8867b0c9a)))) (q (q (q (w 0x35e4314886707ba 0x1c6c37c8ad31e06 0x148c420847f008a 0x170401e89530dce) (w 0x19f44a783d91242 0x6e4004800d042e 0x88410d81bf0376 0xf602585190896)) (q (w 0x2a3a022c31d1999 0xf4436803d058e 0x24dc3b28b12807b 0x252c42086f308fe) (w 0xf426884cf0986 0x884004800d0736 0x16ec46f85b6807b 0x24ec2fc804b8de2))) (q (q (w 0x86c0df81bb15d6 0xf665e68f7486c7 0x7e2d5801f0b51 0x3dba20ccecf10b5) (w 0x2bac49d8e9b1d9e 0x6e40de8217116a 0x13cc68b41bd8442 0x88616a87fa842f)) (q (w 0x3456982cd0379 0x6f601e892b0012 0x2c7a26cc6051241 0x1ff228fc1bf0372) (w 0x19f44a784d90c5a 0xf44958009001a 0x38f449d44d9837a 0x18443bf8269175e))))) (q (q (q (q (w 0x148c0de803d1256 0xb944a784d9125e 0x1d6c4a986110eca 0x3dfc01e892b037a) (w 0x19f41b18009001a 0xd8e01e892b037a 0x1ff42e1804b1275 0x6f41b185c10a3e)) (q (w 0x3433e803d1256 0x86c0df81bb0012 0x143c24b403d9efa 0x6ee29d8dfe8097) (w 0xf45698c471235 0x32e20dec009001a 0x17425741bf8a1e 0x2b4c0de8f748437))) (q (q (w 0xf6004800d007a 0xf920dec2d310ad 0x1c921b1c50b0a06 0x6d631581b51d8e) (w 0x36ea26cc0f915cd 0xe742c4451f979a 0x16e42be8c93073b 0x1ffc3fe862d0da6)) (q (w 0x1c142e086110c0e 0x16ae28c8f4c8a6b 0x2bfa314c3731581 0x2c9a317c499064a) (w 0x1b4601e835706a6 0x159c40b82b70f5d 0x172c22584cf0da2 0xb2c4d287fa8da3)))) (q (q (q (w 0x65465f86d11dae 0x2154192890309b2 0x12f437986f915a6 0xf841ed835706aa) (w 0x1464317803d07aa 0xf41aa862f0972 0x215c37981f48c5f 0x149c2d946d18c5e)) (q (w 0x16ce26a89191d7e 0xd5465f853f1bfd 0xf41ea83e107b6 0x1c6e19289030da2) (w 0x17b42f8822115a5 0x19ea110c62f10ae 0x97e2dd85b504be 0x18bc42b81e51efd))) (q (q (w 0x2e2c2fd81f48eff 0x1b4412f862f10ae 0xf41aa83db0e72 0x1dfe3bf867d06b2) (w 0x1ef43e085b304e9 0x9d6341822d0f12 0x3dfa2d9c2c510ad 0xc7413a47898bf6)) (q (w 0x17f43ff844b1922 0x207c18982d50ff6 0x134c15d886710ca 0x1ff42e083490ff2) (w 0x16fc33d82470c9e 0x1dfc3c48ad30db6 0xd5439c825f0442 0x215c368867d06b2))))))) (q (q (q (q (q (q (w 0x1c6c01e83db0c5e 0x20dc29a8f7e8443 0x107444088831052 0xd5425b87010a32) (w 0x18bc42b803d06ae 0x1c1411088550da2 0x215c0fa8765101e 0x1d9440742218c5e)) (q (w 0x181c7bf42759446 0x33243808aa51812 0x203c38282c510b6 0x9d44408a330eca) (w 0xd4c25e8aff10ae 0x88424c835706aa 0x1dc465f86e70de6 0xf41f083d507b6))) (q (q (w 0x1dc439c855702be 0x3d3401e83e107b6 0x1bcc2d5803d0de6 0xb3428f4221807a) (w 0xf6c1108ad306a6 0x3dd401e83e107aa 0xf6213ac22115a6 0x22f21ecc03d06a6)) (q (w 0xf841ed83d90eb6 0x9d440a803d07aa 0x215c3ad81f487b3 0x9d613a881507b2) (w 0xf6601e83571e59 0xf141e5806108e5 0x145c06981bc8a3f 0x147c3088ad300e2)))) (q (q (q (w 0x21141aa83530cfa 0xf6c1f08ed704ea 0xb0c3fd803d07aa 0x18447bc41bd87b2) (w 0x143c06c80630796 0xd541a98493037a 0x1fec14d8ed706ae 0xf541ed83d90586)) (q (w 0x2e120dec03d07c2 0x15d42474535865e 0xd4c33e83c50a3e 0x3b5c308835706aa) (w 0xf41ea83db07c2 0x2b4c618891a8a3f 0xf41ab83530a3e 0x215a28fc1bd10b6))) (q (q (w 0xd5c1a98c310592 0x1fec0de885b007a 0x4ec3fd41bd8a3e 0x17642f388551812) (w 0xf6c1a983e10b9a 0x4ee0de803d07aa 0x1ba45178ae91e65 0x16ae3038b348a3f)) (q (w 0x123c2788aa51812 0x1c14328829f10de 0x19f4407875b102a 0x38f442a837506b2) (w 0x215c07481bd0996 0xd4c1ab813b1862 0xf541ed8275108a 0x205209dc03d07c2))))) (q (q (q (q (w 0x1b4673e867b8eaa 0x215409d8763197e 0x30c442b84cb1c7a 0x21140de835306ae) (w 0xf841ea83db04ea 0x30c442b8f7f007a 0x4ee01e835306ae 0x1fcc4b1829d0e49)) (q (w 0x3aac41a88291466 0x1ba431686d50e0a 0x1d6c40a429d8afa 0x9d44228855053a) (w 0x216c0de83e107b6 0x1c742d587fd0276 0xd6401e835307aa 0x1d6c12f429d8cfa))) (q (q (w 0xd5414e86f10bf6 0x19f41ac803d07b6 0x32fc310867a84bf 0x38f442a85cd0ec6) (w 0xf541ed8275108a 0x203c0de803d07c2 0x255c65f425f84be 0xec401d851e853b)) (q (w 0x194c25188570fda 0x2cdc069886f10ea 0x13c428b872314ae 0xd243fc848f0926) (w 0x11f4355835706a6 0xf7c1af835d08f6 0x21141ba8cbf0896 0xf841ea83db04ea)))) (q (q (q (w 0x1a74407862d007a 0x1dc40de86af0bb2 0x19f41ac85ab0ffa 0xf41ea835304be) (w 0x21143b88cbf0986 0x6f41f083db04ea 0x215212fc03d07aa 0x1b4212fc25f1c7a)) (q (w 0x97c71e88550986 0xf541ed8275108a 0xa740de803d07c2 0xf6c1a983e104be) (w 0x2f8401e835707aa 0x2ee212fc13b10b6 0x97c0fa429d8ca2 0xbe47378ac087bf))) (q (q (w 0x128e27f84f705e2 0x397a1efc3df10ad 0x16ae27884f71eaa 0x30c42878f7b10b5) (w 0x146c2b34621891e 0x1c9c3108cbf0896 0xd5c1a987070b56 0x207c42f8a330d9a)) (q (w 0x1c44078d7910ce 0x9d442284c90dbe 0xf41f083d507b6 0xf7c0de825f15a6) (w 0x8940e884188b57 0x1b2c1a88717048e 0x17c437a828d05ba 0x12840d9885510a6)))))) (q (q (q (q (q (w 0x168c3ee834f06ea 0x20542908d7d166a 0x159c604862b0c66 0x3b7c393872306f6) (w 0xd243fc83590cfa 0x178c366835706a6 0x1fc442f8a3310ba 0x203c6bc8867103e)) (q (w 0x211426486df00e2 0xf841ea83db04ea 0x16ac12f8ad3007a 0x12520d9c1bd0896) (w 0x13c427e8e5f01a6 0x203c1ab83530366 0xf6c13a884500e2 0x2b4c01e83e107aa))) (q (q (w 0x1c9a0d9c3df04be 0xf64278850f1ef6 0x6cc65f8c3110b6 0x28cc366835706a6) (w 0x1c44078d7910be 0x9d442284c90dbe 0xf41f083d507b6 0xf7c0de825f15a6)) (q (w 0x12546bb85168367 0xa9c76780bb040a 0x302459a85a30382 0xbdc394862b0c5a) (w 0xd4c1ac867d0022 0x21a43c786cd06ae 0x203c6bc885f1466 0x211426486df00e2)))) (q (q (q (w 0xf841ea83db04ea 0x6f412f8ad3007a 0x460d986ad07be 0xdd476785f110a9) (w 0x35f459a87dd069e 0x1ca431686331812 0xd243fc83590cfa 0x217c51985e306a6)) (q (w 0x207c22585670fe2 0x1c44078d7910ce 0x97c56984c90dbe 0xf541ed8275108a) (w 0xb760de803d07c2 0x1a2c134832f068d 0x240c16e82eb0e3e 0x15c42b381770a4a))) (q (q (w 0x219c40f85e30896 0x1b7c6bc88650626 0x1c1440a81bd0992 0x2b4c038880f0366) (w 0xf6c13a884504be 0x6ce01e83e107aa 0x34c0d9804b197d 0xf541ed83530022)) (q (w 0x461ef803d07c2 0xd4c0088c3110b5 0x4601e83df06ae 0x442788d751ee9) (w 0xd5c12f8ad307be 0x3802008c03d06a6 0x14dc70041b38a76 0x1a8435584ac84bf))))) (q (q (q (q (w 0xb7647c8b3484eb 0xbe43924349878a 0xf7e2698ebe87b3 0x12ec70080f506b1) (w 0x238220cc6c50d72 0x1c147198d470946 0x292442f8a330c5a 0x128e432831310ba)) (q (w 0x366a2d5c0c71081 0x15c42046219492 0x7243d4804e8cf7 0x35b2000c0030002) (w 0xe3b78c37034e 0x13e6fa8b210925 0x1cbc15746d1856a 0x18446d2471b8d86))) (q (q (w 0x1c7c1858e588e3f 0x11dc219471f839e 0x46c62e8eb30052 0xf0c283800b0cee) (w 0x322c53e83bf076a 0x26ac76087371a9a 0x166410a8315047e 0x1d846d28c7b1b4e)) (q (w 0xc563b1871f0e36 0x18b472d8a290005 0x166450a89e913ea 0x1704305857706b6) (w 0x1c045328c310da2 0x36b46068c570d92 0x25bc18a8a1b0382 0xc154889a8007)))) (q (q (q (w 0x120c6db8814862b 0x3acc65387d6876b 0xd0c1d481190fd2 0xdd44f4844b0986) (w 0x2ac42ea81a9142a 0xb943b781db0e02 0x35641ad8da7138e 0x302c4ff83b51862)) (q (w 0xc11d896f062a 0x37d4714836c8007 0xc5638086bb1862 0x184410285911cb1) (w 0x2af400181cf062a 0x28bc48e40039312 0x132c1ba8827062b 0xd6c66b8a1a876b))) (q (q (w 0x11de2c5858d0da6 0xd6c68983150fd1 0x1cd44f484970896 0x11dc3168a1b0ec6) (w 0x27641ba84cb076a 0x1b2423c847f055e 0x28544e38ce90afa 0x27d42e0860d0c22)) (q (w 0x285218ace3d13fe 0x11de31683b58ede 0x163c41688770e52 0xed22bbc6d30afa) (w 0x286c2bb858d8b86 0xbac278873506b6 0x1aec62b84910926 0x38f44ff83150e02)))))))) (q (q (q (q (q (q (q (w 0x16344ff431593ea 0x32646f845779c7a 0x206443b8ea10e52 0x3d442c58c07105a) (w 0x1dbc50a862d1742 0x28340c284fd1726 0x3a436c857d1362 0x301a2c6c6d31562)) (q (w 0x13f42c6883508ee 0x2b0223bc77113d2 0x27a227fc4f709fe 0x2ac423b84c70ee2) (w 0x39c428f447794d2 0x3a413a8cdf154a 0x28bc2be83750996 0xbc417c84fe8a3f))) (q (q (w 0x1c0c3928aa509ff 0x147c4ec847f0d96 0x21dc3758ba106e6 0x20bc4168ae90fe2) (w 0x1b4c316858b104e 0x184450a89c714d2 0x283423b87010c1a 0x27fc2be81c11362)) (q (w 0x20542bb801b1c7a 0x35c06782ab11ee 0x70471e8d1f062a 0x2bc2155c1cf13ea) (w 0xaac4c4431580a6 0xaae50c800311a6 0x234c1b9c2c912dd 0x147e27c857088ef)))) (q (q (q (w 0xe3406045778882 0xc15584768183 0xda444c40039432 0x28421280968557) (w 0x300c4b744778346 0xaac6ac458d8536 0x4746e081188557 0x182e0cb85919d66)) (q (w 0x276433bc5251ed5 0xa9c17b88f68e37 0x1c6a38fc0bb01a6 0x13c08f847f02ee) (w 0x8ec58c471b938e 0x44c0eb82150432 0x184430382030e36 0x36c48b8e3d13fe))) (q (q (w 0x271c1ee8d1c8477 0x205433b81370062 0x47c6f7818101a6 0xcec1a282e9115a) (w 0x83476882870682 0x36c50a891713d2 0x19dc45d89c68e37 0x37bc10a817703ae)) (q (w 0x1c6c017881503da 0x1c0435b86bd1562 0x38f44ff80db0476 0x8ee4f48917142a) (w 0x1c7c27e8a910f95 0xb945438ca70daa 0x18b478b471b9432 0x27d436b8a870e3e))))) (q (q (q (q (w 0x22b4228871b0c0e 0x46c47b8177034e 0xa3c11d8981023a 0x38f44ff829b0382) (w 0x28642c6877113d2 0x8ee50c876f142a 0x113407784c31b1d 0x271c5588ca70302)) (q (w 0x18c38082e5115a 0x245c11d820500ba 0x1dc44f48e3d13fe 0x2d6a11dca190b1a) (w 0xd6c261837509e2 0x5dc558844d0922 0x271c24180c91bb6 0x20542c88701115a))) (q (q (w 0x15c102805d00c6 0x81671e89ff006e 0x8142c8ceb314bd 0x286411d877113d2) (w 0x10dc5c842058b1a 0x81478c423b8a42 0xb1c55e40038006 0x25ba2c6ce31040b)) (q (w 0xb4c16a8989039e 0xc2c6871b91a6 0x81438d80028b1b 0x317461242058006) (w 0x3504615471f840a 0x206c3c9866b0fda 0x133c0ff857116d2 0x15a2335c037138e)))) (q (q (q (w 0x30d44a187ef0a32 0x19ac4b780670bd2 0x271c456844d099e 0x4640bb81a70236) (w 0x317424884f106b6 0x1634102847f0926 0x81638f89e90006 0x12f427084271dd9)) (q (w 0x15a637c847f1576 0x1c6a2c6cecd1a35 0x2f5a102c003040a 0xa1c6c6f9071a) (w 0x3764782466b9e76 0x3c1238dc47f19d2 0x1c6e38d871f98ba 0x2b1c0648f011311))) (q (q (w 0x1be425e8393102a 0x1cbe38d847f12a6 0xe245298c291531 0x20544e389e906ca) (w 0x321c06784d509a6 0x814335871b1312 0x1c6e00182c70006 0x33cc729857d1b95)) (q (w 0x70438d872f13fe 0x19ac1ad89f50d9e 0xc38f8003040a 0x234c5e68988840b) (w 0xc10282cd058e 0x29c0578156840b 0x4f6273813c8cd7 0x1ca238dc4831a41)))))) (q (q (q (q (q (w 0xa38fc2f90c6a 0x13f4647472f859a 0x8043a247358d9a 0x36d42de81048e8b) (w 0x321c71481cf0232 0x6ac30582c71312 0x234c10280030e8a 0xe0018f3b0e5e)) (q (w 0x8da102c1870e69 0x18c56e460b8a6e 0x234c4e38f070c1e 0x1dbc50c84d3099e) (w 0x34c47b472f8006 0x1d1628484908e6b 0x12a3aac47d1e61 0x33c248404b81a6))) (q (q (w 0xc2c12147638906 0x1e2605583548eff 0x12423c9c0571c8d 0x143c0258db5134e) (w 0x156c52d404b8342 0x1ea667a87ba8343 0x216a3dec47f1539 0x1f0662780c900b2)) (q (w 0x1f0e1e983dd0a2d 0x148c3e5c75d1311 0x25ec3028c008fb7 0x1fee2918cf08ff3) (w 0x25da3fecd711a59 0x20044ba47ff85ca 0x10841fb88d4907f 0x2aa4248484589c2)))) (q (q (q (w 0x542429c4f109fa 0x140c46a415186d6 0x119c22e88d490c3 0x28945258aa488cf) (w 0x2f0c51f48638e0a 0x22b63798dfe90db 0x248c440814b1ad5 0x12a465c705144a)) (q (w 0x3d442d404b81a6 0xc442d48d981f6 0x237e36284830b1a 0xc401783130f8d) (w 0x12ac316885b1012 0x261c23c86c50906 0x3b9c674844b0986 0x17cc2fc898312ea))) (q (q (w 0x36c4bd8a7b0b82 0x14943768e3d0de2 0x364c47f88d912ee 0x10a22fcc77112f2) (w 0x160446f858d1ab2 0x23642fc8db90bda 0x2622214ce3d0de2 0x14ac431458d8eb6)) (q (w 0x1f1e3b289868bf3 0x25d45ca81a7112d 0x324c477895508a2 0x148c382865103e2) (w 0x25e4316875b1312 0x170c4bb86e90ee2 0x23fa46fc42912fa 0x1c2c20e48ef81f2))))) (q (q (q (q (w 0x1f943f087b319ee 0x14ac47781b68f67 0x3f47a647e18a32 0x23523f2cabb01fe) (w 0x75a22dc45b08ca 0x83410583690502 0x216c018802f0796 0x18c56c811d1bde)) (q (w 0x133426488b912ea 0x113c1be44658ab6 0x225c16c843f0c62 0xa1c55586890d0a) (w 0x10fe4bf891f04d2 0x2ba43e9839d14c1 0xe762be886f10ea 0x6dc56a80fd0441))) (q (q (w 0x148c295897711fe 0x25e43b789830a32 0x1ffa110c9850ee2 0x36c44bd47ff9cfa) (w 0x205c5198a49154a 0x1c141bd88ef9032 0x25f247cc6e50f8e 0x324a3ffc7ff14f6)) (q (w 0x25f44bd88fb8c5a 0x1ffc2e085fb0c0e 0x112c3e387050442 0x1dc44bc876f1306) (w 0x181c5b04221930a 0xb943f085cd1926 0x38f44bb88b912fa 0x112c11084c309a2)))) (q (q (q (w 0x1f1c382876f1306 0x16344c2877112f2 0x10a408c4221930a 0x23747468aa9033e) (w 0x39f447c897d09fa 0x1dc44bc87c70986 0x1dbc4c1875b1312 0x2364683862e8853)) (q (w 0x1a8c24987410192 0x1f4c2c9858b06b6 0x21bc43a81f71492 0x11fc4298aa514aa) (w 0x302c4bd8b610da6 0x112c2f387c70e0a 0x236425e41f78de6 0xdbc379847f0b27))) (q (q (w 0x220c0f988370b5e 0x2654371841d1792 0x1f1c38281f712fa 0x3a344c1844b0bce) (w 0x26244aa842912ee 0x1dc44bc876f0eb6 0x25dc3f08e8c83e7 0x26240f981f78a46)) (q (w 0x1dc44bc82210eb6 0x3240de41f3930a 0x297c110c11900b2 0x7c2214c975032a) (w 0x2fc44be81f18dc6 0x1f1c21488ff0a56 0x25ec3b789830bb6 0x2552214c9751c1a))))))) (q (q (w 0x1bcc46c84290836 0x23bc2b6442992ea 0x237444b84fd08a2 0x1c140bb819f034e) (w 0x88408e45db8f8e 0x1c14477422192ea 0x364c47f45fb8f8e 0x11442b681810c5f)) (q (w 0x2aa40be862e8d47 0xc401482828c5f 0x34c2b681bd086a 0x3cac6f7811f0c5e) (w 0x8842fd86a3112e 0x25dc29186e50bb6 0x25d43b789830852 0x37b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,178279083316243392578520743945),(1,17047003262),(2,32704913009177975154199383340368909285153749270544),(5,119860593524871),(7,119860593524883),(8,9798991985),(12,124521868339641412000743429),(14,3813588059840263222847001787407899843604611144),(15,59489565169092874325779411905010057288),(22,963883583378350223),(28,812122821762932697843678453767),(30,1335409),(32,126034243265919892595023877),(34,1720444884563640379),(35,9150485859658302169097),(37,123705931047065),(38,626467786062473783473385840793),(39,1049454175321366676),(53,1720444884563509307),(56,16979533911),(59,389300641935232441916208542080267184160785),(66,67103020661321796974485639),(68,131401304367238),(69,1004398385019617423),(82,126033542186047456325828627),(89,67),(90,125908847091913),(91,116010960257179),(96,74357830281905344760963279),(101,968373436358566035),(104,8412706189046654935193),(110,1787965337627713540),(111,1040433780048076967),(113,35666890761360860283920409),(114,999917328266420359),(115,125908846977172),(132,106390158035981836896362576),(133,38387564200847579227545673),(134,1376296),(135,125908847050953),(157,1121495822816559217),(158,995397782834733202),(167,703187724824897537175839735820),(168,125909182554260),(179,544751350430150354575589302420),(180,1031445274437263513),(189,36890539458853715965961296068220190772),(205,88517128732700),(208,16711950460),(212,1843241),(215,314468809833471633322033012780),(216,13245334269153927553118),(217,9076811512392852299911),(218,517271073270058844266171789271034418380916),(219,136904097587350),(221,1108009217821368518),(222,616548546871277732252913041460),(223,123709488013469),(225,2535603289261842429467073706270749),(228,10773132750418941878276),(233,98967590600869),(234,125355869667493),(235,125356406571173),(240,262474118076930293647676858374),(245,7674638255618496987271),(246,126455515504774),(248,314474553079782138637319913513),(249,98964100161588),(250,136349240836121),(251,75262273855551764460986420),(253,124807187701924),(256,123157450399897),(258,2535600817613114903316371505127441),(264,13208413748962578186278),(265,1806001728584532012),(267,14020088509751603503195),(269,7268791877096472420489),(270,4888635188481643205678709427503273),(271,792726454290939941),(272,54407565529895113861955636),(273,139103322169540),(274,102266259734690),(282,70126110063691354737000584),(283,1108007568822427798),(284,13208413752811003355174),(285,240186967199484588505170182166),(288,515044718533180521813973803150),(289,1135039063399170237),(290,8449545644995675234440),(292,13577312602188096593959),(294,111225344855152482161401903),(295,108203214755541699262930991),(297,2576168111189302646921681460396064),(299,8560325171035266678918),(300,1144046262788169905),(301,103365838430368),(302,609136323133382041685091147919),(303,9076811514592211124359),(314,12618126937555850543126),(322,132503634845858),(328,4685995472758717956155),(332,999917328669024391),(334,886403455692537632955101274185),(335,1022571721747150195846537592854),(336,9335178527112722612397),(341,8560320685028899356820),(349,13872496543862660833368),(351,299616552156283516154450272295),(366,76171182117838041390915780),(367,3969690555134157295794631275832246199942234148),(370,16712007895),(371,999917328669073543),(381,32038784983802034472189980),(384,9334908288042517389459),(385,77075699505508196780597405),(386,886400735498763035596999549011),(391,139100905914530),(393,3481969),(394,8560329678483520364679),(395,16980025501),(397,17614218290707897049534109230584676396),(399,285878856063415881603858892392999180880836598174089247),(404,140200551743650),(408,77077212197062438848536726),(411,711654512695975969),(415,631419243840446821342454792354),(420,623994323909329235073845215428),(422,12618104422856315822147),(423,6653432566578965880628686281580614),(424,309519165997544756919495245870),(425,108312768168070),(426,109412279795846),(427,116009349562502),(428,15234908294),(432,1459208065542299652),(433,123709890871459),(438,125358017413317),(441,139649252048921),(445,106390158108042179981795401),(446,2150148367250544283765036835766278),(447,262474119257666047147497807878),(454,1040455223410835663),(456,1139536063473451095),(458,963883583378350214),(459,1035941177416278150),(460,1035945575865442438),(462,63306876910825187903366614014541570121),(469,120960708944025),(472,245448422574926069058715598029328151317532899547348996),(474,139654687866992),(484,13872505552712122564696),(488,15053020595190753755202),(490,112710814679174),(492,114852565098911132446728221),(493,113810326306950),(495,106389936747113295466668049),(496,120407396073606),(497,76170591758966841065111705),(498,119860593524899),(504,9371657643955940237345),(506,1076480171736342663),(512,125357748953229),(515,1121527164670107874),(517,8855473066865884733464),(523,124826276857160326758129737),(524,124809469681817),(525,136905708085417),(526,14093884496544566927454),(532,616559125968440650321829101620),(540,9150490359409638965264),(543,33616544966626632888387541304082843988831483838470),(545,900803494868099159),(548,299616552193190518949981863958),(553,2271892346101135253292025345753104),(557,8892344073304956895284),(562,574472186947358811843161940020),(563,8302016732799110881332),(570,1080987069898621072),(571,7637744766371566289032),(579,968373436022988947),(593,513166913346809106055698241195081309110301),(596,12617996333166656798742),(599,108313439240333),(604,122060220711062),(607,1148536115969646727),(619,2535588436701712375976671587041316),(620,1013428126947205273),(621,307042983687519092713074475045),(623,15495837029652341907482),(630,9408879935013365555335),(639,309517049787010571166800003101),(640,307041169708493860410606764060),(655,106390084249003342497947680),(660,106389051208812818512216095),(665,4564081967666118052877509807964262),(666,1148521270415188113),(672,9150598493085333971064),(681,1008928926440464542),(682,1071984270166769830),(684,1612349146651205673),(692,69823915686944322184560790),(697,138003609215111),(699,106390084249003342296588320),(700,1013428127618293917),(703,124809201172684),(705,1080994217999245484),(710,136901278285876),(712,1144001726795284606),(713,74356870952116174831427636),(725,7896021699202881994838),(728,1139543212245459092),(729,83572682702901),(732,13208440776058035019846),(734,125357748822163),(738,8486529178192438960152),(749,41375872601197102593304494947080847412),(751,1031423831812808851),(754,108203399286036679835312166),(762,60452489807400288096747654),(764,38388006967745193425207327),(765,7160307138634951666170199301390388),(773,1108009218089869462),(781,87971467567254),(784,15237582624166085640254),(785,2251609936497299083896645445173292),(786,279807395833728110513388732462),(787,2292184664666116030829683314130976),(788,32702415033070910310111986987623380248706257633324),(791,54407307266470331843772449),(798,13429788193594314162220),(801,1085493417432424617),(802,1139536614974398628),(804,8449626711987856973988),(805,1080994217999302828),(806,1135039063399170220),(816,277332120402588641210264829996),(817,594282856124500891624589729940),(818,15089657353967874932752),(820,20771662175342365051649850820803166237),(821,6936696433976968110220),(822,963880279541031001),(827,279805582297411222430007156758),(828,1080995317645164718),(829,7895967656007152246870),(851,12617996333166656643094),(857,16846127252),(858,128150638416193211930918962),(864,1787976885251268612),(872,8597128604234179584148),(902,609136020496080754006604038278),(903,9408979024651467956344),(908,9076816018191838306482),(909,13154820243),(911,14020088508101261893661),(916,1711436585126035516),(917,126035128849273411609174061),(918,14093884491595690663998),(919,1144046804959764569),(922,1143998427991883804),(929,1720444884026638398),(930,120410617389204),(931,314474553079782138636379930655),(932,1148549311787319474),(933,9408947487359985402034),(934,9150233644883486449693),(936,8855513638300898812078),(938,262469585527588075255755751428),(940,2353039321721917269672125079879748),(945,14765432979),(947,1139543208956264500),(955,1751936540138848260),(956,67102393472023290916814995),(957,38387896273771601955954735),(958,1787965337157812228),(959,1080994216388567221),(960,1823994134176776196),(961,1842008532686258180),(962,7748447747163028619411),(963,1751958533056086060),(964,896314743010271366),(965,15385147574505182036028),(966,12655038458795557503070),(967,3547445),(968,7748811437892340124226825084403774),(969,123705326903431),(970,14352044320389790793794),(973,153824911597242194916258282357250884509704),(974,3547417),(976,2892061),(977,3547421),(978,3547423),(980,2576128492272046993798201285656620),(981,262460819671553603842240454660),(982,3350821),(983,124826276857169123925016614),(984,108203214782563847118823462),(985,63477269461141053071449788697713147970),(986,5903647236803349586055),(987,1783483730447679532),(988,14942340130748496445506),(989,1819512527466643500),(990,123709488210121),(991,32038674262801896899411984),(992,74960817217964941975298100),(993,1135030266232430748),(995,136901278269492),(996,1720444884026662943),(997,132503231774772),(998,2454458795566616722231602266636319),(999,3383607),(1000,13208440776058035019817),(1001,3449189),(1002,3252537),(1003,1022569908321500267456127115302),(1004,564567156582745544208336289949),(1005,8892141344793620570164),(1006,3252549),(1009,3318085),(1010,9076838537839242395807),(1011,14093884498193632993367),(1014,3449161),(1015,3481929),(1016,3514697),(1017,126035018231867610875183154),(1018,127243944051482240049889330),(1019,14610298737421724516418),(1020,75263307021877718131966004),(1021,2576175539736011340464121482543136),(1022,21103888029794898941769543500360318998),(1024,127008492937417),(1025,75264524633102766765932712),(1027,3449175),(1029,106390084249006641569308697),(1031,138548264091772),(1032,9187383869000824160409),(1033,103366958002694580072947734),(1034,139647775719550),(1039,3514721),(1040,106389641527148872540094481),(1042,131951194325104),(1044,3416421),(1045,138003474841748),(1046,3481957),(1048,1080973868241920017),(1049,3121511),(1051,3449191),(1052,3481959),(1054,1643872141999194156),(1055,8523395679380669268020),(1056,117657543163990),(1058,1004424226965717044),(1061,38388006967746293204910118),(1062,38387453493358240603979807),(1063,9932873797),(1065,7748321630426986422324),(1066,126453636186214),(1067,83572682702872),(1068,123155101302880),(1069,98965845491764),(1072,8302030241950336450612),(1073,38388006967745193223880735),(1077,38388006967746293205008422),(1078,13171547294508356788286),(1080,13023964333070359429180),(1081,1139534411655708806),(1086,62871116277438485686788232),(1087,1085493419378811016),(1094,109963310866579),(1095,5903647235698736742416),(1096,110513066672275),(1097,1026920232789541017),(1098,708130115659372115451963482134),(1100,8560320690527531335848),(1101,1026920232789541012),(1104,122060220457095),(1106,8523409190178344132761),(1110,136904097587398),(1113,9187514494832574906515),(1117,125907571515539),(1118,1117012568181407864),(1125,2576175538829464558715687311499293),(1130,981897982156111924),(1131,12986944727638752878617),(1132,968372886200049716),(1135,41376562250165349128522189724814450740),(1136,14020088513050473963580),(1149,2576175541549990419747866755711056),(1150,9113547359708362563741),(1152,9187514498681872695496),(1159,111225344837124888237309997),(1169,314474553079768619037713752093),(1171,8523422693281852891271),(1172,14020097521897922011165),(1174,990891434696712326),(1176,37783433336941040001228877),(1178,309521584181328974942577557572),(1180,940942028867007175288410374204),(1182,1085494515132055688),(1183,38387453520386985663381545),(1185,122060220211335),(1188,299617157098894243277373513760),(1190,945889557857576023181557948438),(1192,314474553264218049226603929629),(1196,314470926191642825358326612016),(1201,107598678099293235598630948),(1202,2393564522011669845528404686012438),(1203,106389641527148872808988745),(1209,8892344063958369771656),(1216,10537345174),(1222,8486403092793753395252),(1224,65969876167093161339265914265216925700),(1226,8855473082259450224692),(1227,9371954918370355814558),(1228,8855464075059792781364),(1229,8486403092796035375156),(1230,1080989268317249641),(1231,7727890247903576009709022910128169),(1232,8855473082259047522356),(1233,138553766912117),(1234,905316444572688534),(1238,1148550411634647175),(1239,9150490364358582796328),(1241,125356406153333),(1247,74357129229057799958372487),(1256,1012738319646873103806698283012),(1264,9076843046387410583591),(1270,107764757471385),(1275,720660063086321799),(1281,8892375604550803234985),(1283,111225344855152482161500205),(1284,7416401858483570548788),(1285,59847953106111429574983815),(1287,1148550411634647238),(1294,103366958043230825345597513),(1295,103366958043227526810714191),(1296,9408965512751395758175),(1297,14093884498194169839678),(1298,1720444885033271327),(1299,1720444882952806462),(1301,12148162717),(1302,1148536116574019782),(1303,3383639),(1304,1720444885033295903),(1305,3416445),(1306,3121505),(1307,13023964333070359560284),(1308,2535603292888878138225496202870816),(1309,309521885785522518650746675232),(1310,14942159953224739758086),(1311,14093884498193834369086),(1312,4422080338314117699579800034803847),(1313,1148539965200285846),(1315,8707894637619112747177),(1316,3383679),(1317,3137917),(1318,314474553190408551085338230815),(1319,99516540985480),(1320,1013428127148531847),(1321,1013428127551529110),(1323,2535603292889062664220725840937040),(1324,138555176222816),(1325,16711123040),(1326,105014904504479),(1327,87421443293320),(1328,108203214782563847118823494),(1329,3137913),(1330,120960373399705),(1331,1116981226327769118),(1332,16711139452),(1333,9408947493956987871391),(1334,88517128732696),(1335,689133215487361054),(1336,9408555634605287456910),(1337,83571340443672),(1338,2393564522011669832017055712542742),(1339,3137889),(1340,1080990367828746281),(1341,16712007911),(1342,16711999689),(1343,6641503475754548494366),(1344,314473344153958015459305963568),(1345,64987179143083960426365063),(1346,139104864944248),(1347,8456732792),(1348,255046176938117856474140295190),(1349,107598678058756989319151652),(1350,8707894651363880632489),(1353,14056855885013754445856),(1354,1040449725517078678),(1355,6936768499818081542297),(1357,968384434159239314),(1358,123709152665801),(1359,106692389603476584385929298),(1360,38388006967746293205024816),(1361,115758115495227372037423126),(1362,14020088513050473963612),(1363,2535603293493525574025291447631910),(1364,84122639171612),(1366,120960038019220),(1367,1040455223679312073),(1368,136905774579798),(1369,107603142224867673034735684),(1370,14130714927699797540944),(1371,3023207),(1372,1116976830227611700),(1373,1040453574143000726),(1374,1143998427991883828),(1375,1080948033208582196),(1376,262470492037476332793191841836),(1377,103366241001619),(1378,12617949331),(1379,896315842521899142),(1380,14765711508),(1381,139654620700759),(1382,314474552489441286233616810015),(1383,139102315061401),(1384,1044947826982305928),(1385,136349240836216),(1386,136904097587335),(1387,8855464059666629992472),(1388,810736453881167924),(1389,963858841211764822),(1391,1144046262788145329),(1393,3449209),(1394,262470492037476336092465086468),(1396,3383655),(1397,10939588632),(1398,720660062146035740),(1399,2576175540341064627155385100779568),(1401,1040442026653720711),(1402,16712081639),(1403,945889557857503962288917823510),(1404,812122821762932697843544236040),(1405,1720444884026613847),(1406,8892375604550803300525),(1407,84122773667870),(1408,1085478022457639048),(1409,38388007003775639376035900),(1410,12618036865012607426579),(1411,9076816019291618558130),(1412,112713432014996),(1413,87971199090697),(1414,106389051217826614903808017),(1415,905311496300576913),(1416,15348488268590047101008),(1418,135254830145686),(1419,138555311251631),(1421,345764107516461582118808967110381446242440),(1422,5152286701149998147341654684778638),(1425,2271904730338006202848682145497134),(1428,8560081976655523029127),(1429,1035941177416278159),(1430,2109610787560546446077945300156424),(1431,2109610786955935926285395525107720),(1432,2576128491667288936085707345477676),(1433,14020592917858611003484),(1434,76171182117838041390874820),(1435,2535603292888878138225496202870864),(1436,2535603292888472287334577115463712),(1437,11990861078954968186946),(1438,63145550647122476797166260155119534116),(1439,127008962584740),(1440,12986944728738331992096),(1441,8560329707622726181017),(1443,2576168112700238546999185020272672),(1444,14130642861308592717904),(1445,38388006895682650980876319),(1446,3514711),(1447,106389641527147772021833753),(1448,2535603292888472296343975930331168),(1449,12654903335411828588576),(1450,1148555905367113890),(1451,114852565098911131373248581),(1452,3547447),(1454,13208332683068834390057),(1455,13503584176538181550129),(1457,72845344589573134576918664),(1458,9187505461789763412008),(1459,812122821504678280811744927752),(1460,2109610786955935926285395390889992),(1461,812122821762973238486863757380),(1462,14020088509751603462227),(1463,63145550647122476797166260155119796292),(1464,103915996954786),(1465,2292179711696774792755625400336416),(1466,106691540900119108827791428),(1468,12618144956902162350105),(1469,812122821504678280811744927761),(1470,900799097895395409),(1471,9335097462319832473764),(1472,104464342556721),(1473,117659019165721),(1474,855787294636105873),(1475,14094073949),(1476,14093623317),(1478,8117414157133750182035),(1480,240188780625143531241661005846),(1481,309520676712101926535528972310),(1482,905316444572688532),(1483,120960373203097),(1484,720660062952030231),(1485,4868332964281059952614886513688712),(1486,66499000599473590939918484),(1487,1035942826683719814),(1488,13208377720715449483311),(1489,74357461301979076927676551),(1490,14020088513050473570349),(1491,106389051217826615441072201),(1492,279805582297442758076450619465),(1493,103367696007569365969592390),(1494,2535603292888878138225495934369821),(1495,314474553079800153585719427120),(1497,14430011540),(1498,9335137994714801275044),(1499,108203214782563847118676038),(1501,812122821762932697843678453768),(1502,124806717800596),(1503,107599010140684363347304516),(1504,2150128559605231334346751075393563),(1505,3137893),(1506,115758927341155737255051300),(1507,314470321470415540720478142508),(1508,2576175540341064627155384631164976),(1509,3137895),(1510,118210654806169),(1512,66497856833787026402869393),(1513,8486263457566811160592),(1514,3121509),(1516,1108009218089869510),(1517,135254360244374),(1518,8412616116501197168692),(1519,8191322753158112985223),(1521,103915527094429),(1522,136905708314825),(1523,2576145825245727513675354702397462),(1524,14765711556),(1525,99517748977817),(1526,41210530464959013098370621046831374456),(1527,7464543298107294035887320063410245),(1529,108205022599515166275854434),(1530,91819959591047),(1531,513182366088748094714532029421150827782214),(1532,1720444885033213983),(1533,287236245327382478658266857508),(1534,886403456061535570322036416582),(1535,99517749035161),(1538,5172633493307947841262007134445718),(1539,126035128867289459990429732),(1541,16711999717),(1542,103366241173657),(1543,124826276771591933837950998),(1544,106389051208817217095598111),(1545,812122821762973238486863740936),(1546,8855121781692070961176),(1547,2576175541247943486331990578020440),(1548,905331839077834917),(1549,75564874335441879278280861),(1550,38388007003775639510253630),(1551,136349642727448),(1552,16644243497),(1553,314470925933343368481358725158),(1555,1085495069048594558),(1556,1013430327111630998),(1558,8855401035659521876039),(1559,9076843046387410083975),(1560,115461875736729),(1561,38387564200851427920691238),(1564,1080950779504418839),(1565,886400735498763035596462563366),(1566,14093884498192559169598),(1567,9298239956233342033961),(1568,1117002664724062233),(1569,14093884489945752133694),(1570,136349643374633),(1571,12148039833),(1572,89620802142363),(1573,16644472873),(1574,14093884498194169970750),(1576,1035914782559625239),(1577,7896021713497137275014),(1578,125355601207437),(1579,135802303979668),(1580,102266460979345),(1581,103365905481791),(1582,1144032513120985214),(1583,14093884494344469831742),(1584,123314603042287727034376258),(1585,111225344864159682825822285),(1586,138003139313814),(1587,2454463750953809599533818548191264),(1588,1044949476249731207),(1589,3023129),(1590,7932901679850289528979),(1591,1116994974048518160),(1592,2576175540340474259280834415018016),(1593,1117018059497611305),(1594,106390158035981287140098077),(1595,77078171589914098054824056),(1596,108313439338637),(1598,8117513257767505510534),(1599,7674777890300112208007),(1600,120960373399709),(1601,1108003719927357575),(1602,1148536116574019785),(1603,1143996227424518168),(1604,9150553446643297149048),(1605,13758783636),(1608,111225344864159682557190192),(1609,314473646385435442613838397520),(1610,1026936177184645273),(1611,14020097521898996146236),(1612,14020088509750529450013),(1613,9408965508355497582782),(1614,1117010915759415416),(1615,14093884496544902029359),(1616,14093884494344268161071),(1617,307042983687519092713074475052),(1618,9408965512752537133215),(1619,1144031963700273247),(1620,3969998171224864727779392751712516402667880470),(1621,9224480049372071608498),(1622,1459210814321369092),(1623,107598678076773038438522948),(1624,107598678058756989990314020),(1625,120960709066900),(1626,67405252188283597323616392),(1627,38388006895649661806395414),(1628,120960708944029),(1629,9408965504507206557855),(1630,812120101421584151194838286344),(1631,1008926177124515936),(1632,16644751479),(1633,127008023060630),(1634,14094852773211552800799),(1635,9408911461862038323398),(1637,108312969494662),(1638,14093884494345342009403),(1639,9298167939327006572692),(1640,38388007003775639107592223),(1641,72845418376549429549342860),(1642,8043748802220925706402),(1644,262470492037476332790507159556),(1645,1108007568553853078),(1646,6936791013417500590104),(1647,812120101569158100485778120709),(1648,1139547059999326328),(1649,1022576860013924958494261960766),(1650,9150670547930928717944),(1651,125359158264005),(1652,125358420066452),(1653,8154384229017440518280),(1654,9372080983420290474079),(1655,74357129229057800495366290),(1658,122408425186410819356295234),(1659,119688342092277903713206338),(1660,15237582630764162039870),(1661,139102650998985),(1662,3995892212767469942516154976436232),(1663,77078245480477032680317118),(1664,8855446076609772716231),(1666,138000857333908),(1669,99516809453716),(1670,2576175539736417191355040100188240),(1672,13208337187768711561257),(1673,812122821726039217393512292420),(1674,13614134027244725207072),(1676,8560226109437932347527),(1677,74357498236005667501834374),(1678,594281344819589377503037358216),(1679,15436906723),(1681,74357535088955371162083490),(1682,15827743316089871466528),(1683,7674750867053080666247),(1684,14093884496543895789647),(1685,71939646596761015184359593),(1686,2576168112700718175857000131002400),(1687,12987449133546267705376),(1688,14093884498194169970782),(1689,4624934143703094195728004704084116),(1690,963857187447447575),(1691,67103316016415099577352326),(1692,106389051208817216625811481),(1693,107599010100150317097787465),(1694,1117002665260949529),(1695,130307430351045),(1697,136903627710633),(1698,140202431144134),(1701,981886983952621719),(1702,887312492832915590),(1703,115759001155155279460712486),(1704,74357498236005668642668679),(1705,13909281932424078098464),(1706,905331838540906661),(1707,103367696007569365969592342),(1708,125908175888532),(1709,2535603292888878138225495933976605),(1710,2535603292888878138225495933952025),(1711,314470019017617729175188652064),(1712,106389051217824415410790417),(1713,8560329705974398263431),(1714,515044718053547161499015979150),(1715,2576175539736601708340871393149008),(1716,8486258962214796730392),(1719,87971199107219),(1721,170160791926406762045179126039182974386198),(1723,123705326993544),(1724,113643639274794003492175945),(1725,1035941177416278153),(1727,2576138397908276708162469263695894),(1728,14093884482799195054142),(1729,103367843446410118131081241),(1730,13023946316472826789976),(1731,136905708413159),(1732,111225344855152483302244369),(1733,7785431311701242953865),(1734,13208364209916567142441),(1736,74357424376962982666748038),(1737,810735354369990708),(1738,103366958029716727928528918),(1739,720663361822457991),(1740,87421443252359),(1741,14093884491596093440062),(1742,2292184663456931934276724996833312),(1743,1026936725665284244),(1744,106692315812007136153272408),(1745,968361891083649159),(1748,1085493418707771593),(1749,1085497268072390852),(1750,103366241026201),(1751,628946084324738670260160675976),(1753,106389641527148872540086289),(1754,87971199090823),(1755,103914117693575),(1756,136905171460325),(1757,981897982155882520),(1758,29319845722928921511714845),(1759,99516138307731),(1761,1013431976714305617),(1762,8302025743298712903840),(1763,8228180212511533465736),(1764,1013429776953188487),(1766,1080990362527146057),(1767,87421443293332),(1768,14765162643),(1769,1040449725517054102),(1770,115461875507347),(1771,8302025738900263403679),(1772,905316444102901908),(1774,106389051217824415410806801),(1775,1139548160517439645),(1776,136905708331177),(1777,1022575349041176426090307510311),(1778,2924853),(1779,115759001155155279460712518),(1780,106389641527148872540037137),(1781,1108003719927685270),(1782,8376927353406708660923870835425343),(1783,87971199082632),(1785,32522225018673593348898117115195992547684008509444),(1786,14094540948),(1787,64987400661665223802036359),(1788,110511590154375),(1789,20106967047816328580752111692056625169),(1790,67797767502730360792979215978949263392),(1791,135254830145734),(1792,1108007568553951367),(1793,2292169806060655839924442538180616),(1795,74357129229057803783684231),(1796,139102650605721),(1797,14020088509751603191861),(1798,136904567349449),(1799,8892375592454497796232),(1800,279808000370424893023302664236),(1801,13208765042928458195045),(1802,12987232960764153921624),(1803,70123933275823716049158279),(1804,119688342123810798424244268),(1805,125907571474579),(1806,107598678058758090038738980),(1807,2743306117881008802609010552901108872564424752),(1808,720662262310944904),(1809,116010624778388),(1810,9408884439714182652111),(1811,14093884498193834369118),(1812,110513066680473),(1813,95668787273879),(1814,905323042246492313),(1815,13577312605488242360365),(1816,125908511432852),(1817,14020097521899533074524),(1818,1062977070778040357),(1819,88520954478620),(1820,1085493419445690537),(1821,12618104422856315822099),(1822,16711999657),(1823,87971199090711),(1824,8486285993161497190537),(1825,136904567349417),(1826,106389641527148872540069905),(1827,1843368),(1828,118207768846472),(1829,896305396691673222),(1830,999917328065093785),(1831,135802303979684),(1832,1035941177416278183),(1834,8449514108801221148808),(1835,14020097521899197530172),(1837,107599010140684363212816420),(1838,66497856775238581576958099),(1840,4543769844176793034921651578470536),(1841,5172586444332014540822760685584543),(1842,9150593976835685163095),(1843,544751048198735984964343668884),(1844,810730956054904884),(1845,6494042136800291659911),(1846,72844422252376046974582920),(1847,7748791630851748451635522859499567),(1849,2292184663456931943283924251574304),(1850,32947139568993738032529436),(1851,274855635860932423614562992156),(1852,115759001155155279460483110),(1853,8412526014271543156788),(1855,1116980129031184504),(1856,74357830281905344559308966),(1857,9150346253019401756792),(1858,9408956492908697215096),(1859,614081130122143145027645145104),(1860,1116984526607818872),(1861,855787295105851537),(1862,12080971928),(1863,9297920205609078169724),(1865,111225344864161882049978405),(1866,124523639573898044044517412),(1867,279805582297415733729370046486),(1868,8486529193585601749044),(1870,16979574904),(1871,9150666049822886010953),(1873,8855198339041673674776),(1874,1080951332012171376),(1875,70126184003803232857030790),(1876,1044962118283944007),(1878,77077839584549018143350918),(1879,1139532215585505332),(1880,1112516666678870180),(1881,1144001726795407486),(1882,2535595865248236584062326535585824),(1883,107600485893726007131431013),(1884,136905708314793),(1885,96767761178685),(1886,1080990367828877417),(1889,98966248038452),(1890,1116979577060253719),(1892,15200626083974951534672),(1893,21103786620225480697445307646606786604),(1895,11275280437),(1896,1044937379474096264),(1897,314474553264290111771061764137),(1898,106390158108042179712901137),(1900,13577312602188096577573),(1901,4847810368919319084661649793810464),(1902,14093884498194371297374),(1903,114852565098913881561800796),(1904,9335183041156771029112),(1905,14905446626656480772125),(1906,7379418289546772758600),(1908,16980017304),(1909,507587455961990950708201242668),(1910,125908712800453),(1911,103367511432040588549742614),(1912,103367843581520306378563606),(1913,9334899265998446346388),(1914,614088082368015202518468722712),(1915,16980336836),(1916,12080840825),(1917,7379382221162167181336),(1918,1085478022457639065),(1919,136349643374645),(1922,139648178307193),(1924,131952670613616),(1925,9076811512392852299977),(1926,136350717378680),(1927,139650795937950),(1929,1376309),(1930,86871619854359),(1932,139648178307125),(1933,6937213022672189215577109965619222),(1934,1008916275814670423),(1935,126034796825896133352792132),(1936,1008889887535661109),(1937,8892375592454497812616),(1938,1139533865859792992),(1939,900803496478711895),(1940,9298167931629485654164),(1943,9076838540037728886919),(1946,810733705035440277),(1947,8043730788922128744582),(1948,8486204919017993150497),(1949,1376377),(1950,7139794463720405264970357685280799),(1951,6652910155882424384177620761518085),(1952,106389051190796770332639261),(1954,815235105437220888),(1955,122060220711091),(1956,5756068777312087449624),(1957,626473226597592412882832957588),(1959,106389641527148872540463133),(1960,886400735609443500039659511887),(1961,495226796502223161188336926854),(1962,120959433679001),(1963,1031438677367398553),(1964,139100301426740),(1965,37783470270965980770877486),(1966,517249969260299925194123394567616422330397),(1967,4685981958111478079561),(1968,32519805371484503681167479345375530309060292624428),(1969,9408843898519966613556),(1970,1139528365549494324),(1971,10939998260),(1972,1472735356159115308),(1973,279805582297442755326731616278),(1974,981897982156275909),(1977,2150170653798176453410861072367660),(1979,132506520723619),(1980,136349240836149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa407388df12f5 0x8840de84f109fa 0x25dc29186e50bb6 0x25d43b789830852) (w 0x2a943fc41bd8f8e 0x1c142fd8567086a 0x170c65742218f8e 0xda44bd862d0507)) (q (w 0x884278848f06b6 0x12ac1b7869d08f2 0x20a451988070952 0x260c20e88811106) (w 0x1c1453e897d0ede 0x22e426386e50f8e 0x25d43b88979037a 0x22e4074898503e6))) (q (q (w 0x7cc3b88979037a 0x7c44aa41bd930a 0x106c4be85c11306 0x1f1c53e82e50ede) (w 0x25dc706897b0de6 0x26140f98975037a 0xe1c2dc897c837b 0x106c0fb41f186de)) (q (w 0x6f429189770de6 0x7cc4ba877112f2 0x6f64c2858d130a 0xbea0f9c8710acd) (w 0x23720fbc31d0646 0x1ecc00f422182fa 0x10a65748a4905f7 0x45a2c6c4cf0409)))) (q (q (q (w 0x4fc55445db9552 0x12ec27486ca8bf7 0x1b2a055c0a70156 0x124c27285690162) (w 0x1be423f80ab0922 0x1be406044e98b02 0x15a63208daa8183 0x13a406088d51dda)) (q (w 0x25544c18d6310b6 0x266c2f485e30b02 0x13a62e0891f12ea 0x20041c388450789) (w 0x16c73484b88d47 0x1ece1e283cb108a 0x23541f088bb1d85 0xe246d4891f08c6))) (q (q (w 0xda471880b50f66 0x1ecc7ab8ec28f67 0x25f44d085d312aa 0x13a41b480b50d46) (w 0x236476144e98b82 0x13a45ee8e99152a 0xe4c2c944e988fe 0x164e37c885b01b2)) (q (w 0x462351cf631485 0xec3be47b395b2 0x178c4c1403b8086 0x364c08c477d92ea) (w 0x2e7a3f0c0c9032e 0x1c55d84b90776 0x4cc09585168777 0x14442d8d9302de))))) (q (q (q (q (w 0xfdc42280910126 0x25dc46c83ba8123 0x133c36685e90f9a 0x255442d88ff037a) (w 0x247c02e80510122 0x25d442284f1086a 0x23fa048c98712f2 0x236425c40939c9a)) (q (w 0x107c7b288450777 0x1fe675782cd1172 0x2f7450789ad0729 0x1df23ffc46f1336) (w 0x140c46a845b08aa 0xc9c0b9487187ee 0x216c47f812b031e 0x34ac4c481e71696))) (q (q (w 0x107c2128a0f0aaa 0x10d446a85170846 0x261c1fb884509e2 0x21c44bc84c50ff2) (w 0x260c50184e912ee 0x17a44aa85810bc6 0x17045ee899b12ea 0xc945c288fe91bf)) (q (w 0x1c9c3a082eb0632 0x206440b8a331492 0x262438285230ace 0x237c1ee87ff08e2) (w 0x10d44ba85e912aa 0x1b7c36683f709e2 0x25e426287f9130e 0x1ffe274897710e2)))) (q (q (q (w 0x26641b485811669 0x2d0c76148df8b82 0x3984064835491df 0xf7448f80630926) (w 0x2d2c4c448f98902 0x3cc36588ff0dea 0x12346658dd90162 0xa24031820f11f2)) (q (w 0x139424082cd1172 0x240e4bc84c509e2 0x246647f8b4b0f95 0x2e4761897901e6) (w 0x120448f848d06a6 0x249c48186c709ce 0x25e426284f111de 0x21c43ff88df08da))) (q (q (w 0x261c2e084e912ee 0x240e21a83f70ff2 0x249c48188f91d85 0x237c23685c111de) (w 0x21c43fc87ff07ee 0x240e625895491df 0x3982477c6fb11de 0x18c47c8efd0066)) (q (w 0xda41ee82cd1172 0x268423685d312aa 0xfdc477897d1d32 0x26822e9c7ff10e2) (w 0x174c46a845711be 0x174e3fc83f70ffe 0x26241978d9302e9 0x22e440f85670a46)))))) (q (q (q (q (q (w 0x5dc0c488ff10ce 0x131463387cd0dfa 0x115422c8979112e 0x13c421a88d5084a) (w 0x1fe44c386cd07ee 0x20044bb86df0ba6 0x356473d47ff908a 0x5c4327862f0d06)) (q (w 0x262437a832f0ea6 0x207c18985670a46 0x23fc43388651172 0x1f3437e8177030a) (w 0x25e446e84c518ce 0x140c28484e509ce 0x25dc36f87ff0902 0x211427884351002))) (q (q (w 0x1fe44c385d30d9a 0xe3443047ff9306 0xfdc430487188fe 0x9b41388f6091bf) (w 0x1a2c35487070e12 0x28cc414862d1dbe 0x1c26432831310be 0x2fe447f87e107b5)) (q (w 0x79c37c898912ee 0x17c42aa85b5198e 0x2924384897b0b02 0x247c4bf897110ba) (w 0x107c2118409086a 0x1bf222ec45d112e 0x237c723845d0dc2 0x260c2e986cd09e2)))) (q (q (q (w 0x1ffc4ba87f9130e 0x37fc4bb445d9d86 0x5ba384c6d90dbe 0x1f860ce81531b26) (w 0x1f8446fcc59012d 0x23fc4c486f514d6 0x10d448f87cd06f6 0x108c4bc897509e2)) (q (w 0x11d40ce8091084a 0x1bf4433881f0f86 0x1174680846f0e12 0x211476183f70ffe) (w 0x261c36689830ba6 0x1be46ff40918ff2 0x1174680809112ee 0x2463ff83f7108a))) (q (q (w 0x133c4bb887112f1 0x1ffc4ba80910992 0x140c22d409187ee 0x246222dc091033b) (w 0x61445c823701f2 0x1be4278850911ba 0x235420f8dfe88bb 0x10d436d8c6708ba)) (q (w 0x1b341fb884509e2 0x116c4bc80910ba6 0x1f2c37c87f9130e 0x1f6c2b3445d8122) (w 0x1b7c37e8867103e 0x13c421a845d12ee 0x25e404885d30d9a 0x2463fc898708b6))))) (q (q (q (q (w 0x1314267883f12ed 0x211422d89790122 0x247c66a83ba8123 0x12e222dc3f7108a) (w 0x106459a88d90772 0x10661fb884506d2 0x359c4c488d90d45 0x260c20c897b0c5a)) (q (w 0x1b341fb84f1086a 0x25f42e987f9130e 0x2b3220cc47f0122 0x3241f0445d8a56) (w 0x247c1c483b30926 0x25d41dd845b08fe 0x131426788b912ee 0x25da22dc84509a6))) (q (q (w 0x135426488b90776 0x235420f845512ea 0x25e41fb88450a06 0x236461443bb88b6) (w 0x76c77e895488b7 0x18b4108898303b2 0x38cc315859d12f6 0x217c42e8a3315d2)) (q (w 0x8dc4c486b90dfa 0x84636e86cd0d46 0x225c4bc818118cd 0x1b3421a846d08d6) (w 0x84407c88ff0832 0x33541d983b909c6 0x21141fb836f123e 0x2444be86dd0776)))) (q (q (q (w 0x1fe44c384f10ba6 0x115422d88d48423 0x23521d9c21107ee 0x262444b8d4508b2) (w 0x25e46338b4b0302 0x12e407c88ff0766 0x211427884350422 0x1fe44c386cd07ee)) (q (w 0x2444be86dd0ba6 0x142446a42118776 0x225c46e84590767 0x10d463383df030a) (w 0x84445c83f709e2 0x260c37e8867103e 0x261c36683bb0ba6 0x2444be86dd0ff2))) (q (q (w 0x25e422a88608773 0x319a1dcc3f70772 0x11ac44b89790312 0x84445c83b908da) (w 0x261c36684f1086a 0x25f436e85d30ff2 0x5ba108c3bb0122 0x5be5cf803100f2)) (q (w 0x237444b845f0765 0x319c1fb81850312 0x174c048897d0dba 0x10d43fc89870d9a) (w 0x12e21d9c3bb09e2 0x5f447f80f902de 0x844048884511ba 0x2354273850902ee))))))) (q (q (q (q (q (q (w 0x1b7463383f708be 0x1b342e9809112fa 0x13c421a87f9130e 0x5be1d988b90776) (w 0x11c40c0841f0125 0xecc45c816f112e 0x13c421a855b18ce 0x261c36683f7108a)) (q (w 0x25f436e85d30ff2 0x5be10883bb0122 0x5be0b7857512f1 0x359c51f823103ed) (w 0x11fc51689891606 0x11bc68087c3027e 0x13c421a897f0aea 0x29242e986cd07ee))) (q (q (w 0x5bc4c18d7910ba 0x1b7410889750776 0x1fe44c3809112fa 0x225c01188de82df) (w 0x247c08381890206 0x364c45c410382ee 0x54c47f89790206 0x5d40b980af025a)) (q (w 0x10940bb88ff065e 0x25e446a8c670f9a 0x13c421a850f0a12 0x5bc4bb83f7108a) (w 0x261c36683bb0ba6 0x2444be86dd0ff2 0xcbc6c981708207 0x139c0bb88ff1172)))) (q (q (q (w 0x145c63387cd059a 0x10d4081857512f2 0x1b341fb884509e2 0xeec048897d0dba) (w 0x261c2e9816f12ee 0x9b459841038ff2 0x225c20e86330d12 0x119c4c189951932)) (q (w 0x143c281819d11ba 0x38cc118810912f2 0x28cc524881f0626 0x217c42e886710ca) (w 0x26243828b030dfa 0xeec0b789770206 0x174c048897d0dba 0x25c43fc89870d9a))) (q (q (w 0x6f4278843512fe 0x40e70885a88123 0x24e28c852b0125 0x25520a9c4511619) (w 0x24fc0ec8269041a 0x260c4ca8c331502 0x261a0b7c97d086a 0x163c3b4882719f2)) (q (w 0x25f42be820f0382 0x626144898912f6 0x25520cec68d0e6d 0xc940b78c4b0312) (w 0x26cc46a854511fe 0xd941e083bf09d2 0x123c4c4898506b6 0x108436c86f70de6))))) (q (q (q (q (w 0x2a5425c84bd0a32 0x24405a88d912f6 0x10fc103416f88fe 0xc4c2c785b90382) (w 0x7740ef8829106e 0x2204441888503b2 0x260c4ca8d9b1866 0xf1c1e6835b0c1e)) (q (w 0x13a424c806302de 0x25ec4be857d1366 0x31e40d380a08313 0x10d42788227091e) (w 0x3d042b7856b178e 0x225c0be828b00ba 0x317c6ee88dd1306 0x38246cd87c900d6))) (q (q (w 0x219c4c38a49103e 0x133c37e8c1d10ba 0x25c4259818912ea 0x25f436d84e908fe) (w 0x26cc16688b9064a 0x163c34084da83ef 0x13c4247835b0b12 0x15bc2b58b41081e)) (q (w 0x11fc27488dd02fa 0x26cc4bd89711c12 0x20f2108c9871eca 0x8c6651863d0cbe) (w 0xfa42b3822312f1 0x1f1c4c28f6507de 0x25e21d9c35b130e 0x3d941b082230896)))) (q (q (q (w 0xd6c4c387c7130a 0x2b043ef82290d16 0x162400b83b30f2a 0xc7c32c86570c4a) (w 0x1d0c035897f12e2 0xc943a0870b0d52 0x219c40f885f1052 0x261437e88650626)) (q (w 0x8a63738a250f8e 0x25e416682111171 0x1c2c35487430446 0x3d9419286e70e82) (w 0x28944c387c7130a 0x219c40f885f1052 0x1f1c4c286fd06b6 0x8462c286e7144a))) (q (q (w 0x16242c7822f0461 0x1ac4bf89710422 0x1d0438586a90e86 0x1bf442f8829064a) (w 0x1b9c51287c7130a 0x159c3b342118452 0xecc2c483ed07e6 0x261c11489830422)) (q (w 0x20a419287410d52 0x1bf4433881f10be 0x1b9c51287c7130a 0x88e46c8a948423) (w 0x8a62a2854b11a9 0x1f1c4c284e91ec9 0x24405a42318e3a 0x1c743e389851eca)))))) (q (q (q (q (q (w 0x261405a8f64863f 0x9021d9c71d0f8e 0x90613e819900fa 0xf121d9c5070765) (w 0xee667d836919aa 0xee21ddc6c70171 0x26147b2891f0766 0xece18f871d0f8e)) (q (w 0x38c41b487c1078d 0x3d941c083b30c12 0xc7c38e87c7130a 0x3d9475780b4863f) (w 0xc7c38e87c7130a 0x14ac0bf856e863f 0x261423f8f648767 0x12e21dcc71d0f8e))) (q (q (w 0x15aa1e0c0f90452 0x292410842218442 0x25ec11882bb10ba 0x261436d831f1366) (w 0x2624295871d0f8e 0x8463b589790eae 0xc940fb893f12a9 0x25f44ca84b9097a)) (q (w 0x25ec7b2822311b2 0x14ac1dc867d063e 0x134c45c87571312 0x1c743e389850422) (w 0x216a1dcc76b12f2 0x3abc56483df8192 0x22e41dc83810712 0x26147b2821109a6)))) (q (q (q (w 0x1dac4bc871d0f8e 0x26943e08a5e8423 0x3abc0ca80f91592 0x217437e84d31172) (w 0x3d941c081f115d2 0xc7c4d9897b0462 0x262436d876b12f2 0x1c743e389850eae)) (q (w 0x420f8c21111fe 0x8a425c80e501fa 0x84447f81f119f6 0x1c743e389851eca) (w 0x8461e9899683e3 0x25520f8c1f11eb1 0x302118cc4b0312 0x39dc76e40c18bd6))) (q (q (w 0xb6c5198a490e46 0x3074581885f10ba 0xc7e36d87050dfa 0x176a1dccad917e9) (w 0xbc02b88dd033e 0x26243ae89a087d3 0x29245718cc50dfa 0x15ac40b881b145e)) (q (w 0x10660de86e10a4a 0x2f7c37e85191aa5 0x1b8420c897709d2 0x6f40f889870d9a) (w 0x1bdc0fb89888833 0x5bc6418519048a 0x13144bb847f17be 0x7c44c384fd0832))))) (q (q (q (q (w 0x23fc019802b037a 0xee45fa8177032a 0xae1f4805703ce 0x146441087af102d) (w 0x1d5c45089831312 0x8144c38f650ed2 0xac4ba899b099e 0x2fd40bb81a7112e)) (q (w 0x79c4be81d907d2 0xae1dc81bd0dc2 0x7de4ba899b0b19 0x23740cf805715d9) (w 0x8d611a820c8773 0x358a1f4caa91729 0x25d220cc5810be2 0x26842f184259686))) (q (q (w 0x83411a82891306 0xac02b81bd0b82 0x261c1028424887f 0x25dc7b286df098a) (w 0x8d41438419112e 0xac02b81bd041a 0x8144c344198772 0x133c4bb8f650dbe)) (q (w 0x11fc2c98116840b 0x301a212c00701f6 0x13f4143885f043e 0x261c44b82bb0c5a) (w 0x25dc7b282050dbe 0x25ec4ba84cf084a 0x260c20c85f10bfa 0xac02b81bd127a)))) (q (q (q (w 0x87e21f83b9027e 0x75c11e86910141 0xe6c0de86fb0c26 0x260c2258004847b) (w 0x834103823d0c06 0x7bc1028897050e 0xee40158057020e 0x1fc442e8ae9145e)) (q (w 0x10fc36686fd10ce 0x261c10f897d0dba 0x6f44bb84c51eca 0x18bc60888fe847b) (w 0x25d45ca811d1b26 0x1bf4433881f047a 0x13144c386cd09fa 0xee402b89771eca))) (q (q (w 0x87c4be86dd087e 0x1d7c4c4421f837a 0x25dc20cccd1047b 0x364c47f8f65130e) (w 0x368c10f8979023a 0x109602b81bd087e 0x1d7c4c485311195 0x119e298886288b7)) (q (w 0x18244bd845b047a 0x2c044c1842508ca 0x3d944c3802b12ea 0x4746c988ff12ee) (w 0xee46d1821f12f2 0x1062212c057037a 0x364c47f84250992 0x87c4c38979023a)))))))) (q (q (q (q (q (q (q (w 0x10fc6d189771eca 0x260a10fc057037a 0x13f45808c6708a2 0x8144c389750d9a) (w 0x126436f84c51eca 0x1d5c4c34205837a 0x12f42c9838903ee 0x1bdc08d847f0dc2)) (q (w 0x15c00381bd01f6 0x225c56c83b9027e 0x25d20fbc21f034e 0x260c4d085e309da) (w 0x170410682350512 0x6f40fb8977040a 0x5dc1dc802b00ae 0x87c0d3889715b2))) (q (q (w 0x34b433f898283ef 0x13f438282891472 0x17044c3820d0d9a 0x126426282051eca) (w 0x2a02102c1bd0db6 0x10661068269064a 0x18240c44425837a 0x357c26789750712)) (q (w 0x11443288425064a 0x11fc2c9897d037a 0x3ec08d8007027e 0x23fc295820512ee) (w 0x225c0fb8989032a 0x87c0bb8ad9034e 0x62602b802b0772 0x133c6ee89b31b09)))) (q (q (q (w 0x39b41038975039a 0x6244c182891602 0x14ac102897709d2 0x6f40fb89890db6) (w 0x5dc1dc802b00ae 0x23fc0d3889715b2 0x374a015c21f032a 0xe1412241898726)) (q (w 0xb340de41f780b6 0xc9411842059172 0x26244c2822911fe 0x1bcc28c836906ca) (w 0x12f425c83c70dee 0x16411180fb02de 0x25d423f8389040a 0x87e031890282df))) (q (q (w 0x156c42d80c90f65 0x882111c79311b2 0x290c35185190a26 0x292440f8a311312) (w 0x1b3437e885d10ce 0x13c437084e908fe 0x292457187908443 0xc942b588171036)) (q (w 0x1a8c0be89890a56 0x261c704851111ba 0x1b84274847f0442 0x3246e7422189e2) (w 0x152c4a1885b0463 0x91646c88ff1d5e 0xeb41ad8dd510b5 0x8a41e0894306de))))) (q (q (q (q (w 0x272114c03708fe 0x260c098816b050a 0x159c64586810172 0x216c28c80c91dba) (w 0x225c0ca80511a6e 0x144c20288dd0b1a 0x207c719822907a6 0x219c5198a490fe2)) (q (w 0x133c37e885f10ba 0x13a423f891f0736 0x29fc47f809109e2 0x261c366849911b2) (w 0x87c4ba4091848a 0x1b8437d80910263 0x884267813082d7 0x4c637d88d902d6))) (q (q (w 0x5ae42d80c91592 0x33f4247416f82de 0x11340c08131043f 0x1444a188970a32) (w 0x133c274803708fe 0x25e2098c16b02de 0x87a098c1310446 0x225c049844d030e)) (q (w 0x32442d8d99004e 0x133c0488ac91552 0x1b6c111897902de 0x13a409888ff14fe) (w 0x24601b847f0932 0x37d427083b71ed9 0x216c0648ac91766 0x6dc25e8deb004e)))) (q (q (q (w 0x11fc04889850de6 0x3c7c424409191b2 0x4c60cf811e8127 0x216a0b5cab70d05) (w 0x312c72489550056 0x2460de86fb0122 0xd520b7c6fb0379 0x22b456a81b7014e)) (q (w 0x6f6108836c836f 0x5bc4c280911d85 0x88600380d8843f 0x31b2111ce4b09dd) (w 0x1b3472b42298266 0xeb60db8ac8848b 0x2d3a01dc03b0fed 0x2c43a443b9946a))) (q (q (w 0xf0629a87748163 0x1c1427e86d50cd1 0x20a45198938880b 0x170c0498684884b) (w 0x3e452f40938ca2 0x12f41de8d7a887f 0xbc456043bd9bd6 0x11962ee86fc88b7)) (q (w 0xd8210bc6d3042d 0x109c67f43618026 0x12245834471872a 0xace06782b28913) (w 0x251a26dc0111049 0x13544da403d807a 0x138e62089d51e4e 0x1672274c1d10c91)))))) (q (q (q (q (q (w 0x142411044ed9dda 0x14d62408493091e 0x215a2c7c0c907b5 0x3245694593819e) (w 0x174e16d8e748b53 0x25ec4c18935130d 0xf4c1eb85508c5f 0x18f607b87b48aa3)) (q (w 0x192615782950021 0x215c62382c7123d 0xca4004800d059a 0x30f412a8d308cbf) (w 0x140c28588bc8cd3 0x1a4609681728cff 0xf2351cc270079 0x143479247099eee))) (q (q (w 0x1e4678e8e648ecf 0x1e22131c2630ea1 0x41c27147518372 0x164e06a859289c7) (w 0x2d0a3c4c6ed1c75 0x1b5470547938c12 0xc0619383008f67 0x97a035c6e700d5)) (q (w 0x1b9c022425f890a 0xc9e3748f50808b 0xaea182c6a50609 0x1be43f242bb8bae) (w 0xa762e6829c890b 0x19822e9c61d0ba5 0x196c6bf46618c3e 0x1363c9804c8d4b)))) (q (q (q (w 0x27423dac5e11e7d 0xf9429947c18dda 0x1f1e0f78ece8a67 0x264211dc3710475) (w 0x85410e47cd869a 0x1f6e3758dec843b 0xe723f0c5251e79 0x35c699439d8b8e)) (q (w 0x128e2eb84a28fcb 0x121a6c34d1be5 0xd9c2b440058dd2 0x1fe627e8a4c8ad3) (w 0x1ffe29583251abd 0x2086069819f1729 0x2a92412c92313d5 0x103c330483d8e0a))) (q (q (w 0x159c5e382550d02 0x216212acc1d1dba 0x3802340c0f501f6 0x374241fc6f70a7a) (w 0x103476e4845819a 0x17c527440d881e 0x5d4057817280bf 0x4bc28284ee82e7)) (q (w 0x1204281810e825f 0x14161928914881f 0x2186031888d1d1d 0x346a19fc471067d) (w 0x3d7c4e24395872a 0x21846bb447193fa 0xb2c4b648618402 0xf0c027487190c2))))) (q (q (q (q (w 0xad436487011862 0x46c1a18c0d18ae 0xf0e4388a170232 0x256453e865113f9) (w 0x1c0419285c1009e 0x315c15a84510d92 0xd0c5098c3f181a 0x25b450b876f150e)) (q (w 0x69c45581ab13ce 0x14944388195122a 0x279c4308195122a 0x36d4407404f8356) (w 0x16f440748cb9122 0x148c08589fd1816 0x1dbc54384c31426 0x21c450b8a5b1b6a))) (q (q (w 0x218402788cb138a 0x3ec07a880e809f 0x3254364889290c3 0x2992438ca7d1816) (w 0xf0a465c4810a06 0x21844eb43c381aa 0x13e1e180d5009e 0x12aa1e1c7cd0f6d)) (q (w 0x1a5e34e86970a46 0x135a3dbc3850799 0xabc15882eb0382 0x318428f44d78c5a) (w 0x37f4290851b07a2 0x34c08f451f898e 0x23563078e468f9b 0x15ac5818141063d)))) (q (q (q (w 0x207c57184f309be 0x50629184c510ce 0x25da18fc5230cd1 0x134c26288b90122) (w 0x159c51086888123 0x21941898867103e 0x268436e86fc89bf 0xd6c31748b992fa)) (q (w 0x747aa80e70d5e 0x13f427988dd1552 0x261c36f897f09e2 0x25d421d84450122) (w 0x72073c9830896 0x39c39186ab0e0e 0x1a2c22584450876 0x260c36686df12fe))) (q (q (w 0x28bc42f8a33130e 0x244432831310ba 0x39e0b78c4a803b 0x3462317c1a7161d) (w 0xd6c72d48d98716 0x1eec3f18cac91bf 0x18b410b8c608fc7 0x23e61b88cbc91df)) (q (w 0x1e2a481c81f1a5d 0x39c4aa478b8d56 0x19e45aa875281cf 0x38cc2e987268cf3) (w 0x34e22e9c7050d9a 0x246e225891989fa 0x22e248ec4370add 0x1b3404887e714c6))))))) (q (q (q (q (q (q (w 0x24864ca816f130a 0x13e42b383ed0e45 0x24961ef8dd887db 0x23fc44b852b1bb9) (w 0x26140488195034e 0x2824102492782de 0x39c5248a3111fe 0x24ae4bc81f1130e)) (q (w 0x2d6440386a70581 0x28c419288891106 0x76406d8d9311fe 0x3be45798efd124a) (w 0x261c04886e10512 0x148c0b7898503e2 0x39c4bc821f12ee 0x3a9c60c81ec926b))) (q (q (w 0xa240158efd041e 0x24d477c80630c1e 0x5bc4c2821f01ce 0x24ae495885c926b) (w 0x3be449bc7931331 0x24d4490892b0dfa 0x244370821f12ee 0x261c366897901ce)) (q (w 0x7c60b7898503e2 0xd440d78a070489 0x105c40f831307da 0x50418e83231466) (w 0x217c42e886710ca 0x1df42258d79183a 0x1b844b8897f1306 0x1b3429189750122)))) (q (q (q (w 0x24860b789850e0a 0x176a15fc2bf0fad 0x15bc084817709fa 0x8143f888f9006e) (w 0x2c8c1b884a901b6 0x504490867d057e 0x207c42f8a3307da 0x29243f3870510ce)) (q (w 0x25fc4b88c1d0646 0x217451781f112ea 0x261c36686e10dfa 0x87c4bb85231eca) (w 0x5bc4c289790122 0x1f9c15f8b23086e 0x28cc524881f07da 0x217443381410646))) (q (q (w 0x25fc37e8c1d10be 0x25d404886e112e2 0x19f438286cd0a46 0x26147b289871242) (w 0x7c410f897702de 0xae425445db92f2 0x13cc59947d7900e 0x1f9c3278b230d2a)) (q (w 0xc8c3eb88751106 0x19f438286cd0a46 0x45c40f89268d2b 0x12a442d80db0192) (w 0x3be4403831500ba 0x1a5461e8883110e 0x110421b83a5112e 0x25c44bf8435089a))))) (q (q (q (q (w 0x248414485230122 0x3d944c385d10b82 0x25d44bc821f12ee 0x26142ed899b01ce) (w 0x374218ac1f102de 0x42442d84f10192 0x221c77c881f0056 0x39c2918091187a)) (q (w 0x5bc4c28f65130e 0xc544bc821f12ee 0x1e0c0618018874b 0x13f411782330f2e) (w 0x1c940d7879507a2 0x28cc40f83ed0e4e 0x25fc44088871492 0x2614366809112e2))) (q (q (w 0x2cda061c70502de 0x2c8c33084f90c76 0x25c44bf80c30fce 0x261436685230122) (w 0xc8c18e870502de 0x11ec54f85668187 0x216c05180c309e6 0x3be454b802b05d6)) (q (w 0x148c048891f059a 0x1744144867d0e0a 0x39c4cd85811c72 0x3d944c3892117ba) (w 0xc544bc816f130a 0xdc41d2832511fe 0xe7c10f897706ee 0x7c44ba85db074e)))) (q (q (q (w 0x2a5c10e8be28147 0x23742048ef90512 0x1f9c27984fd1646 0x206c441810907da) (w 0x23fc05187d710ea 0xc541d283250646 0x266c2e885811c72 0x19f42ed85c117ba)) (q (w 0x261c36687051242 0x87c4bb8f650a46 0x25fc48f81f112ea 0x26144bc809112e2) (w 0x1df2051c0e702de 0x1bf407388b9126e 0x217477c86cd0dc2 0x5bc4c289790122))) (q (q (w 0x261c05189890eba 0x5bc4c284991eca 0x6be05187ca8187 0x1bf445c87930ef9) (w 0x206c6d08ae312f6 0x1b3407386e10ace 0x24424c8f65130e 0x10ec290816f130a)) (q (w 0x23e20f8c9791306 0x36c3f88117006e 0xdc46bc84a910ce 0x67c5ca89750efa) (w 0x7c427e88dd1552 0x24437081af1306 0x12647b2898701ce 0x25e4290816f130a)))))) (q (q (q (q (q (w 0x261477c80c3145e 0x23841a740c382de 0x398c4c641f184ea 0xbfc06d81f106de) (w 0x399c0bd82eb061a 0x28bc3f888ff065e 0x219c28c85251466 0x112c4a4885f10ba)) (q (w 0xfa44ba877d1af2 0x247c0d78983033e 0x262407380910dc2 0x237427886cd0146) (w 0x1f7c10284fd1552 0x25fc4b884f90f2a 0x3d944c3897909e6 0x30c0b789850932))) (q (q (w 0x73414b80de83e3 0x16d42dd874910b6 0x17c42c0802b0b3e 0x11e40da88e112f6) (w 0x39c37084ab0d56 0x2aa446e84f10d9a 0x260c0bb820509fa 0x262437a885f1466)) (q (w 0x24442e8a2f0146 0x261c4bc81f10abe 0x5bc4c284991eca 0x7941dd833e81bf) (w 0xbfc58b84830256 0x5ec42d830d17c6 0x247c015832f1cce 0x2aa446e84f101ce)))) (q (q (q (w 0x3d944c3897909fa 0x8140b789850932 0x36c05189890dea 0x1a0a0bdc0ef11fe) (w 0x37c390801d16be 0xdbc4c6837502f6 0x1ee442182050146 0x30c4b884f309f2)) (q (w 0x178c1cd856312fe 0x261c6bc88650626 0x260c37084991eca 0x157c0b789850122) (w 0x1f0200ec97903e2 0x12a41d483af0026 0x219c51787f1003a 0x1b846bc85e310ba))) (q (q (w 0x13cc27c83d10122 0x261424c8f65130e 0x30c4b8897f02de 0x25e40f885630abe) (w 0x2e544ba40139306 0x25e427e8aa901ce 0x261424c8f65130e 0x7c40bb820502de)) (q (w 0x743ae8012803b 0x45a009c0a31312 0x12941d7803707be 0x25d43be844b0ace) (w 0x260c0b789850122 0x249406d881f0fe2 0x36c07788ff032a 0xac0d7801312f2))))) (q (q (q (q (w 0x7643380e7040a 0x814073802b1249 0x216a06fc2051b26 0x61c46e8d930ef2) (w 0x5dc07382050056 0x14642f186cd18ce 0x159c29288ff065e 0x1b846bc8867103e)) (q (w 0x4c24c8f65130e 0x2440d789830896 0x26244bc816f130a 0x92c160417b8146) (w 0x1c0c7ad84df0492 0x1bd439387290d5a 0x141e0897d05d6 0x23fc197817b112e))) (q (q (w 0x207c18985670a4a 0x28cc5178ae90fe2 0x219c432801d16b2 0x178c434885f10ba) (w 0x1b844b8844b1af2 0x1b3405189890122 0x261424c8f65130e 0x41c061897902de)) (q (w 0x7bc0d789830026 0x23fa002c20501ce 0x25d44bc852501be 0x37c4ba401d800a) (w 0x24dc07340a3800a 0x6bc102816f130a 0x3b7a061c00512ea 0x217c355897b1466)))) (q (q (q (w 0x30c37e84490f26 0x7405188ff01de 0x1b3407380910dc2 0x261424c8f65130e) (w 0x4c102897902de 0x144ba81af1306 0x149470a8dee803b 0x207c06f88ff020a)) (q (w 0x7445c8867124a 0xac002897500c6 0x1b341028013035e 0x24424c8f65130e) (w 0x39c0b7898512f2 0x1410f8976800b 0x4e01281ec800b 0x2e5200ec7730009))) (q (q (w 0xac2ad8ad907be 0x261477c80051c8e 0xac1ef409182de 0x261477c80051c8e) (w 0x364c6e7402b82de 0x28e0b789851df2 0x28c2648cd111fd 0x2444ba877d0056)) (q (w 0x26144bb8f65130e 0x8f410f801d02de 0x8b43df4005800a 0x2caa00ec6830d12) (w 0xf9466a402b8856 0x28e43e8b708123 0xfec23784210109 0x1e4028809f012e))))))))) (q (q (q (q (q (q (q (q (w 0xa5406382ae810b 0x30e0be845c812f 0x1206fc7730401 0xc2c00240e796e2) (w 0x5ee1f78b5682df 0x13c0d7c2cd11a1 0x33c40741ed80e2 0x97c0d9800a83e3)) (q (w 0x2344164896c8367 0x545724205809e 0x16042f58afc802b 0x87e2848b9c843b) (w 0x1bf2116c54918ed 0x1072117c6df0992 0x3ec0c4423397fa 0x92e3b78910847b))) (q (q (w 0x254212fc76f1381 0x23c429582ff864a 0x1b9c0ca819f0496 0x1d94509877113c6) (w 0xc2e3b7875b076a 0x70448880f704ad 0x1e3c52482a71462 0xbdc494887b10de)) (q (w 0x23c218ac6d5051e 0x269405d831501a6 0x18447518a7d172a 0x278c08382c312d2) (w 0xed43b28a130ee2 0x97c3b7830b0eb6 0xc5602c8d968617 0xc5419fc0f309b5)))) (q (q (q (w 0xe963b889e2873f 0x1dbc07a89d30ff2 0x136c55f8db4874f 0xe9e192876f074e) (w 0x38c46da88bb0209 0xe7c3698abf13de 0xc241d388f08753 0x36b4002876f05d6)) (q (w 0x92c002876f0752 0x16418a811d074f 0x1d94509875b076a 0xea612f876f0616) (w 0x31c08c839f074d 0x1d6c1da83a909b6 0xc2c00287651426 0xb5a1d3c25f0ede))) (q (q (w 0x1f5434f82c103b6 0x49c17c87f70e4e 0x1b9c0598cb700ee 0x111c192852b0e0a) (w 0x2d6427e845d087a 0x220451988890f4a 0xdf468842d79462 0x15f432e8c990386)) (q (w 0x17044f785590da6 0x350c1728e0d12d2 0xb5c61c80ed13a6 0x220c21e8a33106e) (w 0x13f4518845d1102 0x278c453824b11e2 0x6ac0d38195033e 0x284c38283a702ee))))) (q (q (q (q (w 0xc2c53e89f90eca 0x1dbc50081070df6 0x3b63ad83b504be 0x70e6a182c912d1) (w 0x2b045238a3b13dd 0x28e417582f90c56 0xc8c18e865b16a2 0x29d45a38d2d0d3a)) (q (w 0x28040c284fd1726 0x131c07487050dd6 0x28ac478424b8a46 0x25a420d86bd0496) (w 0x27e40e189d30592 0x284c3ad8a1514fa 0x270446683a50eca 0x3b400280b30ede))) (q (q (w 0x92e06684da8387 0x70c07682c51199 0x1aac5a341c38ede 0x4ba12fc52314ea) (w 0xb1c508412f8a72 0x150c11b42d78386 0x142c556430b8dee 0xe9e16688cc86fb)) (q (w 0x28421d4c3850789 0x3c221ddc1c3074e 0x70c50883bb1c52 0xb5e16b80051382) (w 0x10ca185c30b199d 0x6ea1ddc3810a76 0x1b744e641bb8702 0x1d8c1ab43c18dbe)))) (q (q (q (w 0x7b44eb43df8922 0xfa602788d083db 0x207c71983ed04a9 0x219c0a08a331492) (w 0xbe4178885f10ba 0x1b6c2628b030dfa 0x50627e87050d9a 0x95660e8ebb1605)) (q (w 0x304a1fdc0711395 0x193c22585e717de 0x101e2f68581080e 0x101a21bc5451b75) (w 0x220c44287ed0626 0x10f65a984a8880f 0x28e2220c8450021 0x622224c7070a36))) (q (q (w 0x63c457446f81fe 0x15c429284fd1162 0x1012252c1770ade 0x28cc59e44df830e) (w 0x14e631686d31052 0x25ba159c2950565 0x12422acc6f11bc2 0x146c777455f9c46)) (q (w 0xb24643855e8ac7 0x157e00182c3000a 0x15622e8c2c911a5 0x156653e8ce70abe) (w 0x1b4c4148a3316dd 0x302c2ac455f8c5a 0x1406b8d0a8ab3 0xdce71e83728bb7)))))) (q (q (q (q (q (w 0x1455e8e231861 0x38f446980031e26 0x4621b9c55906e6 0xddc254433f867e) (w 0x1c1c0f9455981e2 0xfd41e6463b89e6 0x1a1a1fac3cb0aaa 0x19861a3865b84d2)) (q (w 0x70431286990b15 0x1a560cc81748d0f 0x136a356cbd51079 0x21c4002470781f6) (w 0x1dc446187219e26 0x1c1c55d47499c7a 0x1c1c07a8aba8e0f 0xc940be8b468e0f))) (q (q (w 0x1c823bcc6e70a56 0x21844c047219c7a 0x1e4e2918d0c8efb 0x35c15786c90da1) (w 0x7e420347958612 0x1bb429187e71792 0x112c6dc864f0986 0x38f439088b70bce)) (q (w 0x1d6c1b941f98e92 0x1dbc46641f983f2 0x1c843b288d103f2 0x1c8471e8e8c83f3) (w 0x1494077834c880f 0x1a2c60a81991162 0x28bc3f683130f6a 0x205c40d881d1052)))) (q (q (q (w 0x1bb446484a51032 0x18b422585e10986 0xc243f244a5919a 0x178627884fd115e) (w 0x17843ad879306e5 0x2334225862d094a 0x2344369840715ea 0x22dc0fc88c50722)) (q (w 0x130c1cd87211c7a 0x3d1424841f98e92 0x230423f84f109fa 0x22c42378010880f) (w 0x20f44378a491462 0x16f4203875b06e6 0x233423f85850736 0x1c840fc88c10e92))) (q (q (w 0x4671e87211d1a 0x6f65f481bd0759 0x44390876511a1 0x7e417288c08023) (w 0x1c8400888c50bda 0x29f445f40118ede 0x1d12008c7210022 0x36fc00241f98902)) (q (w 0xabe1578004880f 0xcfe0c98d99067d 0x34d206ac0d50009 0x37241ab44a581d2) (w 0x8c01783f48b0b 0x1bc46c384da87eb 0x1d3c10845e18ec6 0x11bc5f485bf06da))))) (q (q (q (q (w 0x1bc423f88ad1906 0x1b4c2258bac8e43 0x256c4b0896911b6 0x131c29182c916ca) (w 0x8141b987051706 0x38f400887650eb6 0x33a22f9c5ed0be6 0xb244af47459b3e)) (q (w 0x38f400885f30e93 0x1c843a280d70be7 0x1c862f685e11c7a 0x22b4237875b0421) (w 0xdb467480d70be6 0x178439086c5091e 0x17b637887010bda 0x1b2471e848b1135))) (q (q (w 0xe4c2f9448b9816 0x125c06b85e10bda 0x29ea245ca7b0916 0x17842f683930be6) (w 0x391c245849101ae 0x122e53e80051c7a 0x1d222f0c00b09b5 0x17b60088e3d0ee2)) (q (w 0x236c41e81850771 0xb244ad896112d2 0x1c041b987950bda 0x1d943ad82051816) (w 0x38f400886f115ea 0x1453e848b09e2 0xee600785e086e7 0x2b02245c6571abd)))) (q (q (q (w 0x13fc41e45e189ee 0x229a27fc70511c2 0xc5c00245ed9062 0x35e06b8004862f) (w 0x25922f9c00b1e6d 0xdca28dc51b09ea 0xee2008c011058a 0xd4a1b9c5070a22)) (q (w 0x2a624784ef0152 0x13fa230c4610771 0x19442e183270ef6 0x292c64b46f18e0a) (w 0x1f8a3a4ce270e43 0x324c14187b3038e 0x194431689630ef6 0x1c145d286d51052))) (q (q (w 0x170c71388811466 0xee46e487b68e9f 0x1e560c0856c8f27 0x295c43784450851) (w 0x194431685c3154a 0x10a6382857d0dc6 0x13e42ae816b05f5 0x1b8c7138d290852)) (q (w 0x18b438285c30afa 0xd6c141416b8ca2 0x220421a8829079e 0x1c142e18e271926) (w 0x9a440842838c5a 0xc4c4b186850382 0x170c44088851052 0x9a40ec884a85f7))))))) (q (q (q (q (q (q (w 0x18c30888110416 0x124c35d87008853 0x12422aec3690c0a 0x1e5e38885070446) (w 0x123a184c3090009 0x1bcc0dd47b59dda 0x1ede5a48e268377 0xd3e3168633069d)) (q (w 0x2efa3e0cdad0009 0x292c41e47cb8b86 0x1ffa0b5c6d302d6 0x6143fe47d58ca2) (w 0x1f5e29184c701d2 0x1f7e21d85210acd 0x30123f1c0f91b9d 0x3f425c47e58a9e))) (q (q (w 0x20c61c08df68ffb 0x162a131c42d04c5 0x1a22421c6311d26 0x1242dc6591942) (w 0x135c00241bf837e 0xee582803a89af 0x12430c44b16e9 0x166444d4295852a)) (q (w 0x1aec24b8e230e02 0x24a2434c4910d92 0x1a22438ce271496 0x1f0243ec659193e) (w 0x72c002489785ee 0x22b65f580048397 0x12156c2ad0009 0xbf400242b18562)))) (q (q (q (w 0xc1e183800485fb 0x36215ac2b50009 0x31c00240d98536 0x33e0678004818f) (w 0x12154c2a90009 0x73c00242938526 0x7460e88004839f 0x75a0e9c29b03a5)) (q (w 0x299400241d78536 0x22e66188004916f 0x1246dcbcd0009 0x2ef400241fb83f6) (w 0x32e065800491bb 0x1247cc92d0009 0x1f6400248ff98a6 0x16f62de80048fb3))) (q (q (w 0x12448c8910009 0x348c002491f9972 0x5a60b480049243 0x12492cd4d0009) (w 0x2ffc0024487890e 0x1e163c28004924f 0x1244cc29b1131 0x177c00243ab8756)) (q (w 0x24ae62b80048bbf 0x12496cc7d0009 0x223400242018402 0x224e4498004911b) (w 0x1249acac70009 0x337400249379c5a 0x24f672780049273 0x12068c0d10009))))) (q (q (q (q (w 0xa6c736493f9caa 0xc0e18180049283 0x124a2cac30009 0xa6c7744947981a) (w 0x254e4f68004929f 0x3cd2401c29b1005 0x1d8c00249558536 0x4ee09d80048ec7)) (q (w 0x12368c6d10009 0x226c002477f8efe 0x1c6e38d80049137 0x124abcac50009) (w 0xa6c11a44e989d2 0x14d614d8534846b 0x8822c9c5930009 0x192400242218536))) (q (q (w 0x232e46580048c93 0x1202fc05f0009 0x3414002404f809e 0xfa61f4800492b7) (w 0x122d5c5ab0009 0x7b400240df81be 0x28e051800483db 0x12159c2b30009)) (q (w 0xf7c00241f183e2 0x25e04b800487bf 0x1214dc29b0555 0x8740024205840a) (w 0xaae3a28004843b 0x123a2cc810009 0x194400f400590d2 0x32433d401f8afa)))) (q (q (q (w 0xb3446048698232 0x142428983b892bf 0x389c02287a892c3 0x1b6c60b47a98ca2) (w 0x194424f8a6092cb 0x70472d49698e92 0x3b7c43a87d30562 0x1c6c14a84f106b6)) (q (w 0x233456b82c70ec6 0x234c3828e1b118a 0x22d4003887311a2 0x21cc3b888ce90e7) (w 0x25b602a8ad290e7 0x1c5e38b82930d95 0x4e222ac45508c1 0x11fc3da413989ce))) (q (q (w 0xf3c01384da88c3 0x39a273c71b078a 0x64c48942418482 0x22a429280db022e) (w 0x2dec50e8813006e 0x20ec3f88b4d075e 0x112c34e869b1a22 0x168a34dc3750b9a)) (q (w 0xaa424a84038806 0x3d4a3dac36b0d92 0x22f413f819519a6 0x4ac099822500e6) (w 0x252c73f878505c2 0x1144743427f95a6 0x1a842f24785886a 0x1a8637b8cda8bcb)))))) (q (q (q (q (q (w 0x22f23f8cc45135d 0x24a245ec4e107ee 0x32124b7c4fd1526 0x19f41dc497188fe) (w 0xb1c49645338a66 0x27ec23f81b317b2 0x2abc29b893b075a 0x25de16688c692eb)) (q (w 0xe2425c897981f6 0x25d435b84910152 0x14dc49d83ad13f6 0x25da054c47f155e) (w 0xe344fd84910226 0x11fc0dd8a531b8a 0x44c05485328227 0x2f6a054c47f153a))) (q (q (w 0x88c00741139a4e 0x36452984b9001a 0x1ef423f86b712aa 0x14ce1638efe8447) (w 0x146411189551629 0x1db40fa497594a2 0x1d8c0fac59309b6 0x1f2a4baca5112ea)) (q (w 0x1dac50b886d90da 0x284450c8913064a 0x21b4468497b93e2 0x22c24bec325059a) (w 0x25f6782897d059a 0x25f44bfc2cd1189 0x25ec1cd876b05ae 0xf426d83ad107e)))) (q (q (q (w 0x123c3b1835b0ee6 0x146405480b508fe 0x29c080497b92ea 0x25ec1108223162a) (w 0x12f24bac51912ea 0x6cc080860b0122 0x14dc27740919e16 0xd4c5298c4907ca)) (q (w 0xf9604886b70202 0xe245298c290015 0x245420c82048c17 0x268c4bf8f050506) (w 0xa0a102c39b05ae 0x27c450c8a170da6 0xb5c21a83bf040a 0x2f0c71342058736))) (q (q (w 0x27c450b8e5b077f 0x20a470e897e8833 0x14143a1497b9102 0x10644d1897b1c4e) (w 0x70400186510833 0x8141e685c1055a 0xb842c1873705ae 0xd6c1cd81350432)) (q (w 0x70420c8002826b 0x1dac16b8343055a 0x37141dd85c10c9e 0x13bc1dc84550f26) (w 0xa40178773026a 0xe2430584b50046 0x123c06c835b07ca 0x1adc35e86f30dee))))) (q (q (q (q (w 0x2d423f839b0122 0x4d64ba87bd0152 0x3c29b8223046d 0x1c3b180a714a6) (w 0x29440fa40078f7a 0x1e003813501b2 0x123c1a980fb0c15 0x11fc08380c915d6)) (q (w 0x14ca054c7bd0152 0x2a400381bf0de6 0x136c2358578826b 0x33409a81b30122) (w 0x1ef423f80a9000e 0x27ea003c47f0922 0xb344fd409192ee 0x285c35687ca8153))) (q (q (w 0xb344f88a111432 0xd6c3b988730152 0x29c07a8e310926 0x6ec4b88a53071a) (w 0x1434278847f001e 0x29e003850b0a06 0x7c02288431ed1 0x2ba452487d30626)) (q (w 0x1dec437887510ee 0x15f42e1883d0da6 0x19200fc7050ca2 0x18244a1896d0b1e) (w 0xda46ac8349078e 0x286450b801f13e2 0xe6c24c8a051422 0x25c4204803d08fe)))) (q (q (q (w 0xf1c4a183da803f 0x2a209ac3690153 0x135c46640a9891a 0x25fc0d782c7059a) (w 0x4d47a3801f1346 0x136c07d8091007a 0x3c2c35c86d90152 0x6ec529853b071a)) (q (w 0xf41dc845519aa 0x140c28684f108fe 0x7e05380070a16 0x29c4fd897910a9) (w 0xe34529801f0eda 0x25cc723409188fe 0x7c05381010046 0x2baa054c38114a6))) (q (q (w 0x29441ed8091059a 0xf6c4a580a70152 0x1db405380a914a2 0x2bac1ed40a9803e) (w 0x24405481070532 0xf12048c0a70a76 0xd8c1aa835311aa 0x7c23580910016)) (q (w 0x1c281850b014e 0x7e3678464800f 0x6541cf80d50231 0x326400b87aa8123) (w 0x18b45198c070abe 0x2a635e82b0814f 0x40629583251865 0x4d61078e410411)))))))) (q (q (q (q (q (q (w 0xd9c32086010b39 0x167411f81d28377 0x16920e9c6b91d62 0x35da0fac609039e) (w 0x3542ef82010cf6 0x814165895c840b 0xd1a10cc75b13aa 0x1c02111c27d034e)) (q (w 0x24ac4ea82378da2 0x1b246ac82cb01aa 0x8144ae80d5055e 0xb8627888b684fb) (w 0x2c0c3368e471391 0x26d44ec895d0bd2 0x4640618afe8693 0x36d42fa4363834e))) (q (q (w 0x112c1b1834306cf 0x1dc43b789c913a6 0x354170834913aa 0xbac10c89d9040a) (w 0x5bc4eb830911ca 0x3546db4205936a 0x9f410284831082 0xc46758f28840b)) (q (w 0x21046c5811b1aee 0xda40b488bb1ab2 0x9f4184816f040a 0x1c02102c92f01aa) (w 0x28fa10cc6071d62 0x1dc44ea427d8e42 0xd260698ce885c3 0x239422584fd1acd)))) (q (q (q (w 0x272420d80d3136a 0x1b4c3ad89d905c2 0x444e685c30c5a 0x272c4ea876f13a6) (w 0x27521b1c9d51d72 0x213c3ac43819d72 0x106c4da844b1ace 0x170c3ad89d90ca2)) (q (w 0x1b4c3b789d30c5a 0xd8c1c089cb0afa 0xb844e48011139a 0x1d944eb436393aa) (w 0xd8e4ea83630703 0x27521ddc76513a9 0x21a452f43e58ede 0x239220cc15f15fe))) (q (q (w 0x19ec2d580c512a2 0x119608e811900ae 0x2df40c08b8708b9 0x18c02e8115113e) (w 0x11941f289d30d76 0x10646538907064a 0x2ac41dd89d70dde 0x27244ea83630db2)) (q (w 0x60465b411585c2 0xa1c174889f0242 0x834768833b0682 0x4546f7884117ea) (w 0x329c192846501b6 0x275c37f8419120e 0x1adc17089c90776 0x1bbc55886d90d7a))))) (q (q (q (q (w 0x274a08ac9d506c6 0x254422e80df08a2 0x275a06fc32509fa 0x329c06f83e58776) (w 0x654472889f120e 0x4540bb819f034e 0xd8c36c8ab10dde 0x37e17089c913aa)) (q (w 0x70a08ac75b13a9 0x13f40a9856d089a 0x67c0d388e5113e 0x57c653817713aa) (w 0xf945188887103e 0xb844e4811513b2 0x4540ca8906822b 0x13f45548004822b))) (q (q (w 0x37c17089c909e2 0x4543e0436393aa 0x111413787a8822b 0x1141a88d670d0a) (w 0xc4c7138d290a3a 0x1c9c43788771492 0xb844e4898f139e 0xeec4eb870506c6)) (q (w 0x25742e789d90ca2 0x275400889cd01be 0x1b4c10289ca86c7 0x1d6c3b789d306c6) (w 0x45417580e7048e 0x275449783bb13ae 0x45406f8f12822b 0x4560698d5881bf)))) (q (q (q (w 0x362c1e3838506a9 0xd8e1b488bb0e12 0xe6401880d50235 0xf3c2f7847f06c6) (w 0x1c246c58369078e 0xb0c4b543639176 0x3d5c78983628777 0xf9630283ba86c7)) (q (w 0x17ca20cc3f70a2d 0x2a341e583f9083e 0x120436283690c12 0xd8c45d87091b16) (w 0x148c68a868887f3 0x23cc0c382730ca2 0x279450889fb1152 0x3c4a232c0df12d6))) (q (q (w 0x1194542449387f2 0x106226bc4f10a2a 0x10d426b84ef915a 0x81403884ee89af) (w 0xf2c2e085ef09ae 0x17cc22b8459083e 0x5a406a83f70aba 0xd8c2c283f90926)) (q (w 0x1b24240847f1b16 0x5a645d83690e12 0x142c6e48c7f0771 0x1640878369081e) (w 0xd8e0b488bb09b6 0x10621fcc45918fd 0x12e41e3837309c2 0x16407d83891062)))))) (q (q (w 0x47404a820c88b3 0xfdc018803308e6 0x1347ab83cb0f86 0x22e4767804d8c12) (w 0x136c1b1845900b2 0x5a408a810f1176 0x164026409586d2 0x22ec26d836308b2)) (w 0xda40b48115021e 0x9b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178279083316243392578520743945),(1,17047003262),(2,1121517264769810484),(3,15101255881),(5,119860593524871),(7,119860593524883),(8,2040039),(9,126455515504777),(10,262470492037476336092465086485),(12,124521868339641412000743429),(14,61146779990770191806619566153929130000),(15,13872496543862459400265),(21,126457260597391),(22,963883583378350223),(28,812122821762932697843678453767),(29,465523892308099012833420471533647876530185),(30,1966243),(32,126034243265919892595023877),(34,210015244632123),(35,9150485859658302169097),(37,123705931047065),(38,1080989818140565657),(39,138548733771828),(47,905311496300535860),(53,210015244501051),(56,16979533911),(59,389300641935232441916208542080267184160785),(66,39881383628527908515178591336019402887),(68,131401304367238),(69,1004398385019617423),(72,1080974422159073332),(73,314471832996706020120186093616),(74,1080989818140434553),(75,103364361871412),(81,515040184065160728829720854580),(82,126033542186047456325828627),(83,38091780377421361216578730962790555272452992466973),(84,135800693096500),(85,74357276821027540949966995),(88,9408915962161720909971),(89,67),(90,125908847091913),(91,116010960257179),(96,1085494519158989007),(97,38388006895682650443603997),(99,84122639949876),(101,968361341596360756),(103,10000425012),(104,8412706181899091124276),(106,10268876852),(107,10537312308),(108,702645114753925173),(110,1787965337627713540),(111,117658012811350),(113,35666890761360860283920409),(114,999917328266420359),(115,103915527094324),(118,136899466231880),(128,38387564200851428121821215),(129,3991994022591623291395634858234270115495886892),(132,106390158035981836896362576),(133,38387564200847579227545673),(134,1376296),(135,125908847050953),(137,74356870943110626052440199),(151,9224385467181551575197),(152,86321931649160),(154,70126183832651601798267033),(156,995397782834741403),(157,1121476580557594676),(158,995397782834733202),(160,172884214037704915515739446193407505367069),(167,703187724824897537175839735820),(168,125909182554260),(169,106389641527148872808505361),(179,544751350430150354575589302420),(180,125908242997401),(181,172884213875445638384442215364310881337410),(183,16980090932),(185,8191210140627843047566),(189,14020088513050675093573),(196,1040449725516660871),(205,88517128732700),(206,9335178533709792551100),(208,16711950460),(212,1843241),(215,138548666663033),(216,13245334269153927553118),(217,9076811512392852275335),(218,517271073270058844266171789271034418380916),(219,1121518367435669653),(221,1085493419445952713),(222,5152348602384125257348515372482718),(223,123709487816756),(225,16711024712),(228,10773132750418941878276),(229,95119098552372),(231,125905424130100),(232,125905692565556),(233,9113736533433304547381),(234,125355869667493),(235,125355869642805),(240,262474118076930293647676858374),(245,7674638255618496987271),(246,1135024762164027444),(248,1134989028707237940),(249,2535603292888472296343975930495036),(250,8707894637619649519668),(251,8449545648294411444359),(252,14698127508),(253,124807187562548),(256,123156644962356),(258,1031441972680376372),(264,1144037465621373086),(265,1806001728584532012),(267,14020088505353087230043),(268,1121522214451355812),(269,7268791877096472420489),(270,1085494519158644788),(271,8080520668986331078804),(272,702645114753835061),(273,855787295038709905),(274,102266259734690),(276,8080642276071874658451),(278,9408956492909435781240),(279,13872496542763149090889),(280,87421443293331),(281,7748766872050815147554488925798470),(282,8560316163836146155573),(283,75264709014960816753115188),(284,13208413752811003355174),(285,29319698144468333557448726),(286,1040449725516685447),(288,515044718533117470869434802228),(289,1135039063399170237),(290,14020097521899533074492),(292,13577312602188096593959),(293,131951932645510),(294,111225344855152482161401903),(295,108203214755541699262930991),(297,2576168111189302646921681460396064),(298,3570100269443272320078323456376920),(299,8560325171035266678918),(300,1144046262788169905),(301,103365838430368),(302,609136323133382041685091147919),(303,2576158202832879216515097276186646),(305,131957436178623),(314,12618126937555850543126),(318,38388006967746293205024828),(319,185597648111996975158693139909353327678236622666530868),(321,38551688978850972992570315507980083294),(322,132503634845858),(328,4685995472758717956155),(329,12550823988),(330,12013690932),(332,999917328669024391),(333,8560320685028093886517),(334,108203546837467422681391177),(335,1022571721747150195846537592854),(336,9335178527112722612397),(340,103915862663220),(341,1026930677478752308),(342,103366039732276),(343,103366039601204),(344,97867541938228),(345,103365100068916),(346,103365100077108),(349,13872496543863264813144),(351,68623849741191848776764721270425722943),(363,16107044936),(366,76171182117838041390915780),(367,3969690555134157295794631275832246199942234148),(368,123709420404822),(370,16712007895),(371,999917328669073543),(381,521353962421429331845390997178438367633509),(382,12685107252),(383,314474553264218049225999769629),(384,1139513522008613011),(385,77075441242078467832651828),(386,108202919607636519708975187),(387,12684992564),(388,12684861492),(389,631425590627289396237514752148),(391,139100905914530),(393,3481969),(394,905311496703254663),(395,16979828788),(397,17614218290707897049534109230584676396),(399,115457101809206639528173615),(403,108203030288100962368938063),(404,140200551743650),(408,77077212197062438848536726),(411,711654512695975969),(415,1080951332012195985),(420,1026936177184448665),(422,3969998171224803875597914686913573309043097604),(423,54504919637412299927881261193687015494),(424,309519165997544756919495245870),(425,108312768168070),(426,109412279795846),(427,116009349562502),(428,15234908294),(432,1459208065542299657),(433,1080989819751440537),(435,7379454322192417980560),(438,125358017413317),(441,139104328851662),(445,106390158108042179981795401),(446,123708817088660),(447,262474119257666047147497807878),(448,136903559970902),(454,1040455223410835663),(456,1139536063473451095),(458,4990047236500344315688311944708230),(459,1035941177416278150),(460,1035945575865442438),(462,7727890247903465320234632484626505),(463,8855342466877288030359),(466,136905304703072),(467,131951596871792),(468,8560226112736668975239),(469,120960708714548),(470,1121518367771648162),(472,245448422574926069058715598029328151317532899547348996),(473,106390158035979637335777305),(474,139654687866992),(476,131956026753228),(477,136350717116469),(478,74357535124984168784773257),(479,13171547294508356788318),(480,126458199482487),(481,3813588059840100948713984854722287600952066052),(484,13872505552712122564696),(488,15053020595190753755202),(490,112710814679174),(492,114852565098911132446728221),(493,113810326306950),(495,990880988396568628),(496,120407396073606),(497,76170591758966841065111705),(498,8597214173175512760373),(500,138546787024920),(502,7708187196958725059795520710180941),(504,9371657643955940237345),(506,70126220915305778919956615),(508,7637857377802727260295),(509,1139536064412590180),(512,125357748953229),(513,8449626720784554164388),(514,314474552489441284032781615133),(515,84672462872628),(517,8855473066865884733464),(518,14093884498194371059791),(519,125909182669001),(523,124826276857160326758129737),(524,9298167940976811319452),(525,136905708085417),(526,14093884496544566927454),(530,126035128867289459990233148),(532,41376298551609145412224653295660884069),(539,67405547471320955692974104),(540,9150490359409638965264),(542,240188780772721991279255486486),(543,118208171548808),(544,120956816244849),(545,900803494868099159),(548,2535588435190149223543669781094432),(553,2271892346101135253292025345753104),(554,1080987620258488521),(557,20771337592410081520240228793716146205),(558,38388006895682650443612191),(560,1031445275578392782),(562,185597556991179318877643681074796345633230660949475408),(563,38388006967745193089622047),(567,1040449725516734599),(568,623991300413729154540505931863),(570,1080987069898621072),(571,7637744766371566289032),(578,1040453574143000735),(579,968358592548855860),(580,9076816019291618295955),(581,2576145823432560149684795973550112),(593,62642445476905408454064726708182335517),(594,117658347577367),(596,12617996333166656798742),(599,108313439240333),(604,122060220711062),(607,1148536115969646727),(620,1013428126947205273),(621,16107323526),(623,314474552489441284032781590545),(625,1117010368754556953),(627,8855482104856834506804),(628,8449626711987856973876),(630,8707908163813708087502),(639,63140905975322333611988508737368604701),(640,307041169708493860410606764060),(653,292183169080179185646930468886),(655,67797767502730360792979212129181892633),(660,106389051208812818512216095),(666,986396080735313973),(668,126035128889807458127020068),(672,9150598493085333971064),(680,1144037465621446861),(681,1008928926440464542),(682,1071984270166769830),(684,12617996333166656823303),(687,126035128889807458127282244),(689,103367511445551387431854102),(692,1085494519158907081),(697,138003609215111),(699,106390084249003342296588320),(703,124809201172684),(710,309521584181288440345229762577),(711,932334193576419462),(712,1144001726795284606),(713,81922609283096),(724,1116976830227726456),(728,1139543212245459092),(729,83572682702901),(732,13208440776058035019846),(734,125357748543540),(738,8486529178192438960152),(744,139648178307113),(745,7707630123941009637078583111696412),(749,11007139892),(751,1031417233669251124),(752,20771337599837721755952508793843449885),(754,13208422760010325221414),(758,8855337954478413062225),(761,981900731069595794),(764,38388006967745193425207327),(765,86321931657268),(781,87971467567254),(784,15237582624166085640254),(785,2251609936497299083896645445173292),(786,279807395833728110513388732462),(787,2292184664666116030829683314130976),(788,32702415033070910310111986987623380248706257633324),(791,110511187476625),(797,309520072249205631669158674492),(798,5903674260050381250695),(801,1085493417432424617),(802,1139536614974398628),(804,846758102799622196),(805,1080994217999302828),(806,1135039063399170220),(813,13577600837514064396368),(815,140200551743609),(816,911181299827167986996514488400),(817,594282856124500891624589729940),(818,15089657353967874932752),(820,115457101809206639326847023),(821,6936696433976968110220),(827,279805582297411222430007156758),(828,42374132432687432042625728914939805858),(831,1117016417478754424),(832,1008924524299870304),(835,3969757252139791343579595028697824770887467054),(840,67102393593621030745907342),(842,8191210140077483237518),(843,103367843577020005286076438),(845,2765500682019504984775575647888723687181459497),(848,1148539965200187542),(849,127558852305022),(850,314468205850267250514920595478),(851,12617996333166656643094),(857,16846127252),(858,128150638416193211930918962),(864,1787976885251268612),(872,8597128604234179313716),(888,517288683248813378279290915355454326980637),(899,8855477608954727776409),(900,15369576611),(902,609136020496080754006604038278),(903,9408979024651467956344),(907,9408947487359112798260),(908,9076816018191838306482),(909,13154541620),(911,14020088508101261893661),(912,14130777986341253455932),(916,1711436585126035516),(917,126035128849273411609174061),(918,14093884491595690663998),(919,1144046804959764569),(922,1143998427991883804),(929,1720444884026638398),(930,120960373202996),(931,314474553079782138636379930655),(932,38388006967746293205286972),(933,9408947487359985402034),(934,9150233644883486449693),(935,2576175538829649066693219569958965),(936,896314743211597958),(938,262469585527588075255755751428),(940,2353039321721917269672125079879748),(945,14765154356),(947,139103053660256),(955,1751936540138848260),(956,38387896215218208723165213),(957,38387896273771601955954735),(958,1135025314134696060),(959,1080994216388567092),(960,1823994134176776196),(961,1842008532686258180),(962,5030473384961714991453310915715153),(963,1751958533056086060),(964,1540282755513507859),(965,15385147571205036466236),(966,12655038458795557503070),(967,3547445),(968,1117015866312695895),(970,106389051217826614903824401),(971,76472749431397802812129414),(973,153824911597242194916258282357250884509704),(974,3547417),(976,2892061),(977,3547421),(978,3547423),(982,3350821),(983,124826276857169123925016614),(984,108203214782563847118823462),(985,1711436585125765173),(986,69219342024600676442734644),(987,2576175538829538359203331123642448),(988,14942340130748496445506),(989,1819512527466643500),(991,32038674262801896899411984),(992,103364831682612),(993,1135030266232430748),(995,8120606761),(996,1720444884026662943),(997,13134644792563942072388),(998,87971467567240),(999,3383607),(1000,13208440776058035019817),(1001,3449189),(1002,314470925933356879830466166815),(1003,314472437348885817348361265177),(1004,564567156582745544206926979124),(1005,1022571721747150195846537592895),(1006,3252549),(1007,106389641527147773028917327),(1008,871556941372119782221796794399),(1009,118208171548820),(1010,631424986976000288374280937622),(1011,14093884498193632993367),(1014,3449161),(1015,3481929),(1016,9150490367657721798776),(1017,126035018231867610875183154),(1018,127243944051482240049889330),(1019,14610298737421724516418),(1020,2576175539736011317931827882352669),(1021,2576175539736011340464121482543136),(1022,999917328065093779),(1023,38387453493358240133808159),(1024,127008492937417),(1025,75264524633102766765834293),(1027,3449175),(1029,106390084249006641569308697),(1031,138548264091772),(1032,9187383869000824160409),(1033,103366958002694580072947734),(1034,139647775719550),(1039,3514721),(1040,110512261275801),(1042,38219929582680517006614235593694240797),(1044,3416421),(1045,138003474841748),(1046,3481957),(1049,3121511),(1051,3449191),(1052,3481959),(1054,14020097521898996146268),(1055,1148541614467727495),(1057,7464808182514804135206361469042733),(1058,14765236371),(1061,38388006967746293204910118),(1062,38387453493358240603979807),(1065,7748321630426986422324),(1066,126453636186214),(1067,83572682702872),(1068,123155101302880),(1069,7748791630851600855159986304188463),(1072,874019823727242252231819968580),(1073,38388006967745193223880735),(1077,38388006967746293205008422),(1078,38388006967746293205073982),(1080,314474553079777631738687561757),(1086,7748791630851748451635522590867503),(1087,1085493419378811016),(1094,109962505379892),(1095,5903647235698736742416),(1096,110512194084916),(1097,1026918582850887732),(1098,708130115659372115451963482134),(1099,6936696431776199319581),(1100,8560320690527531237429),(1101,1026918582850846772),(1104,122060220457095),(1106,8523409190178344132761),(1113,9187514494832574906515),(1116,115461875507252),(1117,125907571515539),(1118,9150589484786903531640),(1125,123709756219444),(1131,12986944727638752878617),(1132,8560329696077853892743),(1133,118210654576692),(1134,124805576818740),(1135,107601666525879120920616996),(1136,14020088513050473963580),(1143,8276163990502839726534314276036674),(1148,990880988732112948),(1149,2576175541549990419747866755711056),(1150,9113547359708362563741),(1151,7896012694752540540980),(1152,9187514498681872695496),(1153,15828247720897538654240),(1159,111225344837124888237309997),(1164,106390084249003342497554457),(1165,871547570758171728896317431833),(1166,106389051217824415813804064),(1167,120960708747316),(1168,74357535088955371161927732),(1169,314474553079768619037713752093),(1170,887312490618208308),(1171,97867541979188),(1172,14020097521897922011165),(1173,135802303709236),(1174,8117513257766230212660),(1176,37783433336941040001228877),(1178,896305396288897076),(1179,905316444572688436),(1180,6936714445625556893720),(1182,135802303840308),(1183,8449514102203681407028),(1184,72844274660407409319673909),(1185,122060220211335),(1186,103364630306868),(1187,103366039642164),(1188,299617157098894243277373513760),(1190,945889557857576023181557948438),(1191,16979787829),(1192,314474553264218049226603929629),(1193,107764757241908),(1194,702645114888167477),(1195,12617670708),(1196,314470926191642825358326612016),(1197,137999716352052),(1199,117657945710678),(1200,131956228079773),(1201,107598678099293235598630948),(1202,314474553374984090860693209176),(1203,106389641527148872808988745),(1204,487305453460810353680756729324555335295036),(1207,314474552489441279634735104029),(1208,140202162643145),(1216,10537345174),(1230,1080989268317249641),(1231,7727890247903576009709022910128169),(1233,138553766912117),(1239,9150490364358582796328),(1247,74357129229057799958372487),(1264,9076843046387410583591),(1275,720660063086321799),(1285,59847953106111429574983815),(1294,103366958043230825345597513),(1295,103366958043227526810714191),(1297,14093884498194169839678),(1298,1720444885033271327),(1299,1720444882952806462),(1303,3383639),(1304,1720444885033295903),(1305,3416445),(1306,3121505),(1307,13023964333070359560284),(1308,2535603292888878138225496202870816),(1309,309521885785522518650746675232),(1310,14942159953224739758086),(1311,14093884498193834369086),(1312,4422080338314117699579800034803847),(1313,1148539965200285846),(1316,3383679),(1318,314474553190408551085338230815),(1324,138555176222816),(1325,16711123040),(1326,105014904504479),(1327,87421443293320),(1328,108203214782563847118823494),(1331,1116981226327769118),(1332,16711139452),(1334,88517128732696),(1335,689133215487361054),(1336,9408555634605287456910),(1337,83571340443672),(1338,2393564522011669832017055712542742),(1339,3137889),(1340,1080990367828746281),(1345,64987179143083960426365063),(1346,139104864944248),(1347,8456732792),(1348,255046176938117856474140295190),(1349,107598678058756989319151652),(1350,8707894651363880632489),(1353,14056855885013754445856),(1354,1040449725517078678),(1357,968384434159239314),(1360,38388006967746293205024816),(1361,115758115495227372037423126),(1362,14020088513050473963612),(1363,2535603293493525574025291447631910),(1368,136905774579798),(1369,107603142224867673034735684),(1370,14130714927699797540944),(1372,1116976830227611700),(1376,262470492037476332793191841836),(1380,14765711508),(1381,139654620700759),(1383,139102315061401),(1384,1044947826982305928),(1385,136349240836216),(1386,136904097587335),(1387,8855464059666629992472),(1389,963858841211764822),(1391,1144046262788145329),(1394,262470492037476336092465086468),(1396,3383655),(1397,10939588632),(1399,2576175540341064627155385100779568),(1403,945889557857503962288917823510),(1404,812122821762932697843544236040),(1405,1720444884026613847),(1407,84122773667870),(1408,1085478022457639048),(1409,38388007003775639376035900),(1412,112713432014996),(1413,87971199090697),(1416,15348488268590047101008),(1421,345764107516461582118808967110381446242440),(1422,5152286701149998147341654684778638),(1425,2271904730338006202848682145497134),(1428,8560081976655523029127),(1430,2109610787560546446077945300156424),(1431,2109610786955935926285395525107720),(1432,2576128491667288936085707345477676),(1436,2535603292888472287334577115463712),(1437,11990861078954968186946),(1439,127008962584740),(1440,12986944728738331992096),(1446,3514711),(1447,106389641527147772021833753),(1448,2535603292888472296343975930331168),(1450,1148555905367113890),(1452,3547447),(1454,13208332683068834390057),(1457,72845344589573134576918664),(1459,812122821504678280811744927752),(1460,2109610786955935926285395390889992),(1461,812122821762973238486863757380),(1462,14020088509751603462227),(1465,2292179711696774792755625400336416),(1468,12618144956902162350105),(1470,900799097895395409),(1471,9335097462319832473764),(1472,104464342556721),(1476,14093623317),(1478,8117414157133750182035),(1480,240188780625143531241661005846),(1482,905316444572688532),(1483,120960373203097),(1484,720660062952030231),(1485,4868332964281059952614886513688712),(1488,13208377720715449483311),(1489,74357461301979076927676551),(1490,14020088513050473570349),(1491,106389051217826615441072201),(1492,279805582297442758076450619465),(1493,103367696007569365969592390),(1495,314474553079800153585719427120),(1498,9335137994714801275044),(1499,108203214782563847118676038),(1501,812122821762932697843678453768),(1504,2150128559605231334346751075393563),(1506,115758927341155737255051300),(1507,314470321470415540720478142508),(1509,3137895),(1512,66497856833787026402869393),(1513,8486263457566811160592),(1517,135254360244374),(1521,103915527094429),(1522,136905708314825),(1523,2576145825245727513675354702397462),(1524,14765711556),(1526,41210530464959013098370621046831374456),(1529,108205022599515166275854434),(1531,513182366088748094714532029421150827782214),(1532,1720444885033213983),(1533,287236245327382478658266857508),(1539,126035128867289459990429732),(1543,124826276771591933837950998),(1545,812122821762973238486863740936),(1549,75564874335441879278280861),(1550,38388007003775639510253630),(1551,136349642727448),(1552,16644243497),(1553,314470925933343368481358725158),(1558,8855401035659521876039),(1559,9076843046387410083975),(1561,38387564200851427920691238),(1565,886400735498763035596462563366),(1566,14093884498192559169598),(1568,1117002664724062233),(1569,14093884489945752133694),(1570,136349643374633),(1574,14093884498194169970750),(1576,1035914782559625239),(1578,125355601207437),(1581,103365905481791),(1582,1144032513120985214),(1583,14093884494344469831742),(1584,123314603042287727034376258),(1585,111225344864159682825822285),(1586,138003139313814),(1587,2454463750953809599533818548191264),(1588,1044949476249731207),(1589,3023129),(1591,1116994974048518160),(1592,2576175540340474259280834415018016),(1593,1117018059497611305),(1594,106390158035981287140098077),(1601,1108003719927357575),(1604,9150553446643297149048),(1608,111225344864159682557190192),(1609,314473646385435442613838397520),(1611,14020097521898996146236),(1612,14020088509750529450013),(1613,9408965508355497582782),(1614,1117010915759415416),(1616,14093884494344268161071),(1618,9408965512752537133215),(1619,1144031963700273247),(1620,3969998171224864727779392751712516402667880470),(1621,9224480049372071608498),(1624,107598678058756989990314020),(1625,120960709066900),(1626,67405252188283597323616392),(1627,38388006895649661806395414),(1629,9408965504507206557855),(1631,1008926177124515936),(1632,16644751479),(1633,127008023060630),(1634,14094852773211552800799),(1635,9408911461862038323398),(1637,108312969494662),(1638,14093884494345342009403),(1639,9298167939327006572692),(1640,38388007003775639107592223),(1642,8043748802220925706402),(1644,262470492037476332790507159556),(1647,812120101569158100485778120709),(1648,1139547059999326328),(1649,1022576860013924958494261960766),(1650,9150670547930928717944),(1652,125358420066452),(1654,9372080983420290474079),(1655,74357129229057800495366290),(1658,122408425186410819356295234),(1659,119688342092277903713206338),(1661,139102650998985),(1672,13208337187768711561257),(1673,812122821726039217393512292420),(1678,594281344819589377503037358216),(1679,15436906723),(1682,15827743316089871466528),(1686,2576168112700718175857000131002400),(1688,14093884498194169970782),(1693,107599010100150317097787465),(1694,1117002665260949529),(1695,130307430351045),(1698,140202431144134),(1701,981886983952621719),(1703,115759001155155279460712486),(1704,74357498236005668642668679),(1706,905331838540906661),(1707,103367696007569365969592342),(1708,125908175888532),(1709,2535603292888878138225495933976605),(1710,2535603292888878138225495933952025),(1711,314470019017617729175188652064),(1712,106389051217824415410790417),(1714,515044718053547161499015979150),(1715,2576175539736601708340871393149008),(1716,8486258962214796730392),(1719,87971199107219),(1721,170160791926406762045179126039182974386198),(1723,123705326993544),(1724,113643639274794003492175945),(1728,14093884482799195054142),(1729,103367843446410118131081241),(1732,111225344855152483302244369),(1734,13208364209916567142441),(1736,74357424376962982666748038),(1738,103366958029716727928528918),(1741,14093884491596093440062),(1742,2292184663456931934276724996833312),(1751,628946084324738670260160675976),(1753,106389641527148872540086289),(1754,87971199090823),(1757,981897982155882520),(1758,29319845722928921511714845),(1761,1013431976714305617),(1763,8228180212511533465736),(1766,1080990362527146057),(1771,8302025738900263403679),(1774,106389051217824415410806801),(1775,1139548160517439645),(1777,1022575349041176426090307510311),(1778,2924853),(1779,115759001155155279460712518),(1780,106389641527148872540037137),(1781,1108003719927685270),(1783,87971199082632),(1786,14094540948),(1788,110511590154375),(1789,20106967047816328580752111692056625169),(1791,135254830145734),(1792,1108007568553951367),(1793,2292169806060655839924442538180616),(1795,74357129229057803783684231),(1798,136904567349449),(1799,8892375592454497796232),(1801,13208765042928458195045),(1803,70123933275823716049158279),(1804,119688342123810798424244268),(1805,125907571474579),(1806,107598678058758090038738980),(1807,2743306117881008802609010552901108872564424752),(1808,720662262310944904),(1810,9408884439714182652111),(1811,14093884498193834369118),(1813,95668787273879),(1815,13577312605488242360365),(1816,125908511432852),(1818,1062977070778040357),(1819,88520954478620),(1823,87971199090711),(1825,136904567349417),(1826,106389641527148872540069905),(1827,1843368),(1828,118207768846472),(1832,1035941177416278183),(1837,107599010140684363212816420),(1838,66497856775238581576958099),(1845,6494042136800291659911),(1847,7748791630851748451635522859499567),(1849,2292184663456931943283924251574304),(1852,115759001155155279460483110),(1855,1116980129031184504),(1856,74357830281905344559308966),(1857,9150346253019401756792),(1858,9408956492908697215096),(1860,1116984526607818872),(1861,855787295105851537),(1866,124523639573898044044517412),(1867,279805582297415733729370046486),(1870,16979574904),(1871,9150666049822886010953),(1874,1080951332012171376),(1875,70126184003803232857030790),(1876,1044962118283944007),(1878,77077839584549018143350918),(1880,1112516666678870180),(1881,1144001726795407486),(1882,2535595865248236584062326535585824),(1883,107600485893726007131431013),(1884,136905708314793),(1886,1080990367828877417),(1890,1116979577060253719),(1892,15200626083974951534672),(1893,21103786620225480697445307646606786604),(1897,314474553264290111771061764137),(1898,106390158108042179712901137),(1900,13577312602188096577573),(1901,4847810368919319084661649793810464),(1904,9335183041156771029112),(1905,14905446626656480772125),(1906,7379418289546772758600),(1909,507587455961990950708201242668),(1910,125908712800453),(1912,103367843581520306378563606),(1913,9334899265998446346388),(1914,614088082368015202518468722712),(1915,16980336836),(1917,7379382221162167181336),(1918,1085478022457639065),(1919,136349643374645),(1922,139648178307193),(1926,136350717378680),(1927,139650795937950),(1929,1376309),(1930,86871619854359),(1932,139648178307125),(1933,6937213022672189215577109965619222),(1934,1008916275814670423),(1936,1008889887535661109),(1937,8892375592454497812616),(1939,900803496478711895),(1943,9076838540037728886919),(1948,8486204919017993150497),(1949,1376377),(1952,106389051190796770332639261),(1955,122060220711091),(1956,5756068777312087449624),(1957,626473226597592412882832957588),(1959,106389641527148872540463133),(1966,517249969260299925194123394567616422330397),(1967,4685981958111478079561),(1971,10939998260),(1973,279805582297442755326731616278),(1977,2150170653798176453410861072367660),(1980,136349240836149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107c018862f08e5 0xfdc45d84db06c6 0xf2a087c169021e 0x16445c810f07ca) (w 0x5a445d84db012a 0xf3a087c04d06d2 0x254026810f07ca 0x22e445d84db00b2)) (q (w 0xd52026c16906d2 0x2561e783c500b2 0xd641e580631005 0x22ec384835515a6) (w 0x18040b483691172 0x1a4c4a0410f809a 0x74c38041158c86 0x22ec04a88b9022a))) (q (q (w 0xf2c01981690e12 0xda4026860100b2 0x25477e83ba812b 0x43c02c83cb0066) (w 0xda40b486011172 0xb1c45c404d809a 0x136026836902d2 0x145c2bf863f09d9)) (q (w 0xda43468a8c812b 0x1345f28efe821f 0x19408786b9058e 0xda41e583c508da) (w 0x3bfa032c601009a 0x38c40268709036e 0x3bfc3008700821f 0x194026810f0966)))) (q (q (q (w 0x15a41cc410f858e 0x1dcc3e1411587a6 0x43c03281698732 0xc37a8caa83a7) (w 0x6146ac87fb0ea2 0x279424084e5098e 0x74c1c1867f012a 0x180450b86d505ee)) (q (w 0x233c032811509e2 0xb1c4ea88f3009a 0x456026894f021e 0x45459f8bb502d1) (w 0x456087806506d2 0xe643b687610f85 0x19408781150022 0x6ec43f851680cb))) (q (q (w 0x16c414d86c500b6 0x19411085351ab2 0x196300804d06d2 0x123c24b848301b1) (w 0x196026836900ca 0x6ec02d8e0f0015 0x1b14240889906ae 0xda4384848f108a)) (q (w 0x7da087c0650c02 0x17cc44c835708ae 0x18041b487090906 0x2c22b83a8822b) (w 0x6ee346859c82d3 0x3341aa8359078a 0x5a438481151ab2 0x19408785130a12))))) (q (q (q (q (w 0xf6a032c3690c02 0x35640fc85f302d2 0x180438480d71612 0x43e1b480650e36) (w 0xf14247846b0129 0xd541ea83db06ae 0x19438d86010e12 0x31a204ac10f06d2)) (q (w 0xda404a816908c6 0xb5408640958c02 0x13143668c66822b 0x230c4688d691e92) (w 0x3c3408a81699182 0x3bdc207810f009a 0x31a4236843509e2 0x1ae47008cc10b02))) (q (q (w 0x1c6c384860107c2 0xda4032848f09c2 0x5a208ac0950902 0x1a3c10641698782) (w 0x9c019811503ea 0xf8463486b90e02 0x19404a871b0e12 0x5a208ac3690c02)) (q (w 0x16c0868c4505aa 0x380438081150796 0x43c02686b90b02 0x13842788ef7081e) (w 0x11b421a8481091e 0x1c2404a83e118d2 0xda430080650e36 0x2541f08c690376)))) (q (q (q (w 0xda438480650e36 0x12042f940658c02 0xa5436540958906 0x45606782b0821f) (w 0xfe2066c0cd1c35 0x29244a6405580aa 0x1343f84169945e 0x6ec162871a8377)) (q (w 0x6ee02688cf06d2 0x35ca0e9c04d1dfd 0x33c26d41f58d3a 0x3c32032c0651c62) (w 0x6ec0268709127e 0x129a0e9c1d30377 0xde45178ae9176e 0x38a0fbc5210ca6))) (q (q (w 0x28d427c863316da 0x38e29284c71682 0x253214dc7a10299 0xb565248a2f0a46) (w 0xe66291865102d1 0x225a0a0c5230281 0x1ac3dd43a985d6 0x112c6af43bb8f02)) (q (w 0x21f412485e48783 0x292457486510dc6 0x926432831310ba 0x1cda1e2c24f0c51) (w 0xf9638186a91566 0xfde4e18d9513a9 0x10ca1fcc2c51181 0x204112441f8c9e)))))) (q (q (q (q (q (w 0x1e42040c3d31aca 0x21222bc39b0ed6 0x6c42dc41938326 0x443b789f88363) (w 0x4340298ad288b3 0x11ce264801e88c7 0x124e46285dd117d 0x12ce2db8ead0b75)) (q (w 0x135e22881870ae1 0x4640648e831c8d 0x12c406d81ab023a 0x201c41b829d0d5e) (w 0x115c50b8e271106 0x27ec565810b06ea 0xa764ea8a19119e 0xaba219c0870865))) (q (q (w 0x37c1fc44e582de 0x13be55a873e87f3 0x1d02282c6070b3d 0x80479d450d9546) (w 0x462299c0df0a43 0x14ca29ac0d515fe 0x24dc44645338ab6 0x57c47f81051126)) (q (w 0x35429a81191b6a 0x816102853315b6 0x121a299c2cb13c9 0xd4c18482fd0272) (w 0x236c1d58f67124a 0x145a09cc0d50fc6 0x2f6c270892b02de 0x26040d580271286)))) (q (q (q (w 0x35407d8db50236 0xeae1d588db07fa 0x4321fec2010219 0x1b1c1574487841e) (w 0x14d60e7810c8a2f 0xac22aecaeb1275 0x2df42f64569852a 0x24443bc8a148af3)) (q (w 0xa54272457f91e2 0x15c26d40c7818e 0x180c741820e8b07 0x4e2107c5df039e) (w 0x3ec56941398756 0x4e410243ab81ea 0x8160d389f68273 0x2b4a2c2c8291c39))) (q (q (w 0x31142fd819f1b6a 0x7a42df45a5928a 0x27ec37a858103d3 0x36741b783750c9e) (w 0x23cc27e81871c06 0x169413985e70092 0x9dc735404988a2 0x12408681cf0b4b)) (q (w 0x12609c809715a6 0x2ae410081d50569 0x22a42ad8049039f 0x28444a583290446) (w 0x74c2ad81ce8093 0x8943ae80491386 0x39fc0ba40499296 0x4e424c82410aa2))))) (q (q (q (q (w 0x252c073807d0612 0x25413f41cf832a 0x18f40e7845f08d2 0x1dd41078ab9009a) (w 0x6542ad88a918de 0x5bc4a582fd14ba 0x1a7471f8a74841f 0x148c2ad87910ff6)) (q (w 0x23cc0c384fd05d6 0x224418a8ad28447 0x156c55c82010446 0x285c1848139032a) (w 0x286409c8acb02de 0x1b4c3c881f28447 0x27c43ba843508da 0x88c454820f039e))) (q (q (w 0x23cc52e870509fa 0x5bc1848307142e 0x148c2ad894b05d6 0x1f020e7ca190272) (w 0x148c60e420f832a 0x1b0c1574223898a 0x1e440d3805e8483 0x20640a9856b1152)) (q (w 0x14940be84fd180e 0x43463989e50272 0x9fe4f8862d0402 0x3460ab813d01a1) (w 0x315413f88f3033e 0x83c48982b50382 0x1e44024413d8402 0x2a1c09e81d103a6)))) (q (q (q (w 0xa4c14a875b13ca 0xad43af87390272 0x1d745084049928e 0x1263ad8049027b) (w 0x1220abc75f0401 0x1260ab810d0596 0x8920abc0710271 0x1924327836f03d2)) (q (w 0x27ec3ff8b9103a2 0x115c7af844b0722 0x6e428b892b0736 0x11920e8c0ef0a46) (w 0x11441398e2b1c3e 0x85445483850236 0x69c2788ce100b2 0x12446658d5518e6))) (q (q (w 0x270c4a9804d0f82 0x148c0be832503a2 0x4344f2891311e6 0x24ac24c82010eca) (w 0xa4c36480c70a2e 0x124001815709ca 0x1660278139056a 0x55c02c87651421)) (q (w 0x13f42bf4059809e 0xb5c47887050986 0x8da063ca1513c6 0x55e4a386c91256) (w 0x24320e8ca251225 0x7460e8801117f2 0xdec27e815711e5 0x3d7c0e88887103e))))))) (q (q (q (q (q (q (w 0x74609c85230736 0x23ac0be8be51049 0x7a600889bb121a 0x242c11bc1db0e8d) (w 0x4345f28ed30b9e 0x7a40ab86e50836 0x7a609c85231256 0x23cc4e1804d04fd)) (q (w 0x7040e881e91226 0x3ae408641d1856a 0x1bc40ed89db03d3 0x2d6451988370582) (w 0xa3444488811106 0x14c4512832513ba 0x242400882af01de 0x7444f289df11ce))) (q (q (w 0x24ac09c80b30dca 0xad409c80c70006 0x16629080590092 0x67c0e8cdb509b5) (w 0x31540684097812e 0x162068c19f056a 0x23fc1574059812e 0x4e424c8db50232)) (q (w 0x16610780590356 0x27ea04bc2cb1385 0x9ce25483750596 0x28742ea86af1a21) (w 0x25c1398c5106ea 0x288c4418807106e 0x25e5658499194e 0x14cc04b85eb1d01)))) (q (q (q (w 0x3c3c19a81d504b6 0xa4c14283470632 0x8044a38003021a 0x13c02485171256) (w 0x83c02c81b90ed2 0x1dbc09c8791056a 0x13f43bc409780b2 0x96e382891311e6)) (q (w 0x43429982738596 0x6540cf80030402 0x4e43c88049012e 0x1da40274097856a) (w 0x55c02c809704ff 0x55e29983fc812f 0x13414980d104e5 0x8040868957128e))) (q (q (w 0x25c3b7820f02ae 0x12415a800300b2 0x22a4223807681a3 0x214c113845d11e6) (w 0x5dc0cf81a70f4a 0x1f0444486c91aaa 0x3bc100894712a6 0x28144898bf9064a)) (q (w 0x2cc2628ca70e5e 0x55c3b781390932 0x1dbc10782b501a2 0x9fc0248059012e) (w 0x12602c877300b2 0x36d43b9889109b5 0x19a02cc1ab172a 0x1640d58d771b6a))))) (q (q (q (q (w 0x15d404083b8812f 0x14415588f902a2 0xf404b8d771196 0xc1c18483410ee6) (w 0x1640d5804905fa 0x2062f18cd080a3 0x1dcc6bb888d0b05 0x1484028c05100b2)) (q (w 0x1e440fa8dbc80b3 0x1ca43ef8f5c812f 0x73c4f240d189fa 0x7d60e989f0839f) (w 0x96c3fc87910da6 0x76c611420f864a 0x13410089b7021a 0x2774063827d13b6))) (q (q (w 0xc2417580110ede 0xc9439c816f009e 0x55c09c89090a62 0x55a139c0510092) (w 0x14413989e90eb6 0x9fe028820084e7 0x15ac454805f0f21 0x25a142c13902a6)) (q (w 0x1ca431689f103a6 0x5f414288191466 0x23cc29280ef09fa 0x330402c89131422) (w 0x4e424c875d0eb6 0x5bc027830905d6 0x9cc024834300a2 0x223c11b89ba812f)))) (q (q (q (w 0x2cb211bc67d14f2 0x23411b844b0986 0x29e4033835b0006 0x13c4448871b124e) (w 0x1409d88ff006e 0x4346da811f0232 0x329c1a1804f0402 0x4409c849904e6)) (q (w 0x25c028867d0eea 0x23ca002c04902de 0x1dbc50c8913041e 0xbac09c8005018e) (w 0x1240b7804f0612 0x148404b827300a2 0xcfc1b3400580a2 0x1402483430122))) (q (q (w 0x165444d40678ede 0x1b1445c88dd0d8e 0x2dc3a5408d84fe 0x1bd412e816d02ea) (w 0x28cc40e80d08123 0xdd45b387eb0fde 0xdc04889fb0d36 0x74c4e18e7f022e)) (q (w 0x23cc12384990166 0x43417582a903aa 0x18641ca89fa8123 0x223c02f808516ba) (w 0x2ba440f84d71152 0x18b4394886f10f2 0x57c175849913e2 0x329447984fd021a)))))) (q (q (q (q (q (w 0x23404880a912b6 0xd0c13f875d1422 0x5bc02783410672 0x4e4184830705fa) (w 0x1640e78f6701ce 0x17e002804900a2 0x3a142cf8cbb0c2d 0x17c0e987b50efe)) (q (w 0x234048895b124e 0xbf418383090272 0xd0c19c816f009e 0x28447b380e704fe) (w 0x14400281cf0eba 0x462027c0590092 0x1d740278791073e 0x14409c8059039e))) (q (q (w 0x19c00280490686 0x804033400584fe 0x10345fb404980a2 0x217452484c90a5e) (w 0x140248156809f 0x15c086400580a2 0x1606a80048093 0x173c7138bcb1b19)) (q (w 0x14ac4b740518ca2 0x17e3ad89e880b3 0x22cc2c140678ee2 0x21600880f9087e) (w 0x242a046c7711211 0x10fa042ce43010a 0x1bcc00880f9077a 0x15b427881bc8123)))) (q (q (q (w 0x221c086881f1c86 0x271422587c90586 0x684083855d000a 0x286c3b78a130ca2) (w 0x5f43ad8ced13fa 0x23d423f8091122a 0x1d941728a590efa 0x106c78940978022)) (q (w 0x143798097016f 0x31e7898004812f 0x24540ca839f14bd 0x18c11a81d90202) (w 0x27cc00280c70c22 0x284c7af89c5009a 0x27f437d80df0ede 0x1d6c50d8a590022))) (q (q (w 0x316a04bc765012e 0x14c451f82eb14da 0xbec43581fd0a46 0x1b5408384290506) (w 0xb9406f8651012e 0x184411a81d90df6 0x4e6002804d00c6 0x1c8c47484f1172d)) (q (w 0x1f9c4408a331252 0x1436a813913b6 0x13432880970e0a 0x37c20d86bb0ee2) (w 0x4e637d861105ca 0x28cc494882111d1 0x18b44ed87e71102 0x1dc417280df0272))))) (q (q (q (q (w 0x1bec002804d0c22 0x1e5209cc651012e 0x174482889d0af2 0x124408f80f309e2) (w 0x67c4c080d31dca 0x207c35d892911c6 0x22044438eb91466 0x3d7c29187e71372)) (q (w 0x4e4328867d000a 0x23a209dc0970c5a 0x220451989290692 0x21423f852b1c4e) (w 0x1409d80df1c86 0x18b409c867d0df6 0x1dc44ed413b812e 0x55a0d0ce4302af))) (q (q (w 0xc6a0abc0970c5a 0x389c57d81dd0a5e 0x2ba452485af147e 0xa9a0dec6510dc6) (w 0x73e36a87271712 0x74408f821b0cd5 0x38dc473898101a6 0x1f140e782eb05ee)) (q (w 0x7040e681bd10de 0x16742e68375051e 0x1ae435d89b70a0a 0x55c75c86070ee2) (w 0x18d409d81a101be 0x1874315862d0c66 0x1c1437d80050166 0x4ee09c80970cfa)))) (q (q (q (w 0x26e4341844b13b5 0x1c0475c85c10ee2 0x12441ad86bb0f96 0x239a0abc097092e) (w 0x1734341844b0ee2 0x13c40ab80d311c6 0x211c392872305ee 0x25c36a886f104e)) (q (w 0x3dc0464157800a 0x37c02b87e714de 0x1bec06481b709b6 0x25c08380110aba) (w 0x136c079808c8343 0x41c5368db50232 0x11fc70984b6811b 0x148c06f86f3010a))) (q (q (w 0x19f437d81a1011a 0x2924713851915d2 0x194409c813b02ae 0x28fc19280970e0a) (w 0x4e409d81571492 0x31c32880970e0a 0x228c1cf862e810b 0x236008890d032a)) (q (w 0x277209cc4fd02a5 0x23409c813b8ee2 0x21e4524881f144a 0x1417b8c9710de) (w 0x1344f580970cfa 0x218a046c011010a 0x36d4486844109e2 0x67c4c080d3073e)))))))) (q (q (q (q (q (q (q (w 0x19f404b808d11d6 0x44042804d13d6 0x44295813a811b 0x11fc04882e48273) (w 0x148c0abc0df0123 0x4e4486877113ba 0x21437d8011011a 0xdec0ab890c811b)) (q (w 0x21e4524881f1462 0x1449484fd10de 0x2344dd80970df6 0x215209cc0850022) (w 0x34c6da898101e6 0x21409c88eb033e 0x3d406f41578022 0x2f4c76a84db0986))) (q (q (w 0x28c4443881f1e26 0x47c6da8157121a 0x23ac0cf898101a6 0x25c37d81070272) (w 0x2344dd80050cfa 0x21409d80850022 0x23622c80858022 0x69c478857912dd)) (q (w 0x4e60028177033e 0x23437182ff0009 0x2143b789110a56 0x13c422e408d812e) (w 0x229c2bc88450302 0x36d4789805d09b6 0x23447880d3023e 0x1dbc488852b0272)))) (q (q (q (w 0x214076839b000a 0x3dc26d408d812e 0x4e6046898101e6 0x4e445384df11e1) (w 0x148c04b80051d4a 0x23404880df0986 0x1dbc04280ed0df6 0x216042876f074a)) (q (w 0x4d2046c75b076a 0x167c32682150502 0x3ae410c86b906d6 0x1c7400880c70c0e) (w 0x1d6c0428003012e 0x1ca2048c08d0cfa 0x3c6a076c2f709fa 0x23dc4c080db1d66))) (q (q (w 0xdd403384c301da 0x126400889ff000a 0x27d4316880910ee 0x2343ad80850122) (w 0x385c12b4091812e 0x20443088063068a 0x440488097938e 0x31c3ad80850006)) (q (w 0xebc0698b0a8123 0x112c261817707e2 0xdd42e680670cee 0x1fbc046801113fe) (w 0x1d6c48b80ef0122 0xc0088097010a 0x19e063875b010a 0x236042875b0b21))))) (q (q (q (q (w 0x15c40a8eb30461 0x1d6c0638067011a 0x31741de4057810a 0x81c789406788fe) (w 0x205408e8c83068a 0x11fc001800518ba 0x2ac417280671c92 0x37c008875b010a)) (q (w 0x169202bc6fb00ae 0x19e002821503ae 0x40a042c2c70009 0x326439381270d52) (w 0x28cc574814d0e3e 0x208c40c88170f46 0x4f427e81530b9a 0x25bc50c822d07ce))) (q (q (w 0x1405986d505ee 0x23cc08d80bb02ee 0x1bac21f89131302 0x270c226823d13f6) (w 0x22a408e81ab13ca 0x146407d820500ae 0x1664594408d86de 0x4344ac8269040e)) (q (w 0x284416186510b9a 0xdb450c83250ed2 0x244c00283d70a86 0x27944e1844d087e) (w 0x15c454811d0356 0x24628c80fb040a 0x123c04887570aad 0xcc0468a1719c2)))) (q (q (q (w 0x4740d5843f084e 0x15c11e89fb01f6 0x155c0488ef6811b 0x285c21f8035085e) (w 0x2f6c37b8a1912de 0x270c226898111e6 0x81445481ab13ca 0x4740bb80050a32)) (q (w 0x1cda01ac05701f6 0x1ebc76440918686 0x18fc50886510b9a 0x123c1b680910c56) (w 0x54a04bca191386 0x1da45088d9b14ee 0xd40ec809709e2 0x2864192896f142e))) (q (q (w 0x2f6c63286f70422 0x5dc0028519011a 0x8f44fd898111e6 0x270c226843f1226) (w 0x22a408e81ab13ca 0xd607d820500ae 0x76c046c20b0219 0x34fc04b85970b36)) (q (w 0x3384247809107fe 0xc942958951142e 0x15cc45082991432 0x1bac22680351486) (w 0x244c45489e51386 0x15c00288f313f6 0x8144c0823d087e 0xb1c07d811d0356)))))) (q (q (q (q (q (w 0x2c040864035800a 0x2a0c0ec8100812f 0x19c3b4808b1422 0x285c02689f1040a) (w 0x10fc489832512a2 0x23cc08e81ab13ca 0x12e428c80051302 0x2f6c37b8a190db2)) (q (w 0x3ec0048e491536 0x2144fd8f1300ae 0x15c002823d006a 0x13616688c2806b) (w 0x19e00282c91185 0x3352045c2db1999 0xe2423f8cfb0f2e 0x28641e08a10818f))) (q (q (w 0x13f40c28b3881f7 0x2e941e28a3e8203 0x28cc5748a490f66 0x13e42798849108e) (w 0x18b42be8d670d06 0x1b8c22587050daa 0x2732081c5cd0ca2 0x1bac660811b8022)) (q (w 0x17342f189fa826b 0x27d43e589fe8273 0xee209dca1b142a 0x252a0a6c5430a92) (w 0xd4c26d82cd0ede 0x68602b8f7882af 0xd4c0ab88b51ece 0x6f63b784da82af)))) (q (q (q (w 0x74626d8769101d 0x4320d0c1a10009 0x1bb409a41d58c1e 0x7f62358454826b) (w 0xc02100c00514e5 0x152c1734205852e 0x83e21088bc8417 0xc9a10ac0111201)) (q (w 0x1b7c23942198b86 0x8c63718ed28437 0x19a211ac4c30475 0x1b9418f42378dca) (w 0x95e0dc83de8477 0x2592139c03d0e0d 0x4477a427f8d9a 0xa1632e877a8507))) (q (q (w 0x2c8a055c0ad0155 0xd2c57240ad8c3e 0x561a580148533 0x12ca0fbc6e903ed) (w 0x1b6c25142a98dea 0xb9e27984488557 0x28a12fc6e504bd 0x1b8c11940a38686)) (q (w 0xbee37287d68467 0xf92071c17f01c5 0x1b8c4b443018d32 0x6d638e81b4860f) (w 0x43218ac60d0219 0x72c08642818502 0x9de13b810c8397 0x432143c2870219))))) (q (q (q (q (w 0x181c08642898512 0xc7e308810c8637 0x432193c6030219 0x1824086433f8be2) (w 0xd262fb810c8687 0x4321a5c5fd0219 0x9ec086428b8516 0x9e613c810c84f7)) (q (w 0x432101c2030219 0x184086405d80ba 0x18e031810c80c3 0x432029c0530219) (w 0x78c086405b80b6 0x7960f2810c83c7 0x4320f3c1e70219 0x7fc08641cd839a))) (q (q (w 0x826104810c83ff 0x432103c2070219 0x7bc30a410d841a 0x29e36980a683df) (w 0x1a82027c6df009d 0x14d42d0420d8a9a 0x2b4c3b683e286a7 0x1c740ab84db010a)) (q (w 0xf841ea835703a2 0xc9c1a941578372 0x1a8c1aa85b48373 0x20541ac84db0cce) (w 0xc5618a82e483a3 0x74626d834903a1 0x2b4a1aac1a10b65 0x215c16681bd837a)))) (q (q (q (w 0x143c3ec43598342 0x15c46343678612 0x20ec11943918022 0x10ec2944233910e) (w 0x22a40238bba872b 0x8404e439f9386 0x14d42ed40218142 0x78204ec1a506ce)) (q (w 0x494128835107b2 0x23cc0bc850d02ca 0x11e41b882c1013a 0x12a435385590d3a) (w 0x28cc4038ef11b06 0xb140858b590f4a 0x22244408883188a 0x1c145fc83250a62))) (q (q (w 0x285c50889131432 0xb3450289d51386 0x1dcc08384e3094a 0x3304059875f0ed6) (w 0x38d40e7409d8ee2 0x27c43158581067e 0x1b543828c970e4a 0x23cc2878b968143)) (q (w 0x1dac50b80a10752 0x1d7c50c87731422 0x28600281ab0ee2 0x16ec64b833f13e1) (w 0x12c4479836f05ee 0x1aec23c86c50096 0xb040d481d90142 0x2d643c78a33100e))))))) (q (q (q (q (q (q (w 0x22244408883053a 0x3bc1928531051e 0x244c50c800517f2 0x233c4e18a171422) (w 0xf43af876b13aa 0x2743b88cc10ee6 0x234c79380808143 0x230445888cd117e)) (q (w 0x1dcc16381ed000a 0x28404e875f0ed6 0x27603888d08103 0x286281850b1b75) (w 0xd20d2c5030771 0x3241ac40358092 0x7866a28cbe839f 0x32fa128c71b10b1))) (q (q (w 0x35c58481f983f2 0x27244db897105a6 0xd6214ec4cd09aa 0x4c2169c0f701e6) (w 0xb44098c0d300c6 0xb4614e88c3000a 0x1bdc23f86811bd5 0x34c0fc88c31392)) (q (w 0x34c23f8df51186 0xb4478e88c31392 0xc6c17241f9853a 0xb4618f82e4853b) (w 0x1c021b3c75b13c9 0x7e41b343a9863e 0xe2c0f3855483f3 0x15c04289e4876b)))) (q (q (q (w 0x1d6c79089e4810b 0x123c20c83c6877b 0x351465f8cfb06ca 0x12221e0c97108fe) (w 0xa5466783871a3e 0x2a6c49a80650ece 0x24cc1e08389125a 0xf064b8847f0dee)) (q (w 0x7821dec9b7077a 0x7864b88365076e 0x16c0f082c704a1 0x279426a89b7077a) (w 0x21446181f90eb6 0xe240118bda876f 0x1bdc0f082cf04a2 0x7843e383c083c3))) (q (q (w 0xd9a0f0c75b13ca 0xedc0f089b709aa 0x78604288c303f2 0x7844e484cd06cd) (w 0x13fa0f0c0851186 0x14bc4738bfb04d6 0xab44e480d70382 0x13c417583ad055e)) (q (w 0x267c28c883d192e 0x277c49989930462 0x1a7c14686510dc6 0x2ba45f941f98c5a) (w 0x258c1348827021a 0x6f40e0805b17f6 0x1a7c1468957055a 0x9f2128c5c30d62))))) (q (q (q (q (w 0xbac1b3c86b057a 0x1bec371831f04a2 0x18b40f089e90ca2 0x258c28c83be84a3) (w 0xabc15681c1036e 0x132c4e4836705d6 0x18b40fc8251136e 0xa340f089e91266)) (q (w 0xb2429a41f98d3e 0x139c35c82dc84a3 0xd9e1b4860517ca 0x14640ed8d4f1c4d) (w 0xac417281b70636 0x132c2e682511392 0x7e44ed8367136e 0x1b8c499828d0d62))) (q (q (w 0x7844f486510cfa 0xb2418d41b78e3a 0x26dc26589c905ca 0x7e633e871d06ce) (w 0x146425e836f00a1 0x11fc3798ad501fe 0x6c41d18c9280a3 0x6f44e48ad50a32)) (q (w 0x1bec4db85bd0996 0x170c0f089e90e0a 0x8c2128c9db0c5a 0xb94490831f0a32) (w 0x12743f943a38de6 0x1b8c71381b11102 0xede2be86d30e0a 0x127c35a88390b71)))) (q (q (q (w 0xe8c4e483b70936 0x276c369857d04a2 0x27a438286e31266 0x296c0db81f903c2) (w 0x7863b789e2836f 0xb344f241b7836e 0x7e20dbc1b703f3 0xb140db89dd0022)) (q (w 0x7e60248a6e836f 0x12e4128c02b02e9 0xd623f80348747 0x6dc042c0851185) (w 0xede23f8d90836f 0xef6011802717b5 0x16f414a85350561 0x28fc3288e78877f))) (q (q (w 0xd2408643c18b9a 0xf560e0808c878b 0xf6625684130955 0x2984698824f1ee5) (w 0x1b8c2be8bc70e7e 0x704103424f8e0a 0x8940e5848687bf 0x3a021f0c1e3004a)) (q (w 0xd621f1c34903ca 0x692005c00b001e 0x3e49a84911bea 0x167a0d2c3e10411) (w 0xd520e6c647039a 0x8ac48743558092 0x43429a861287c3 0x1ec1dc43e5840e)))))) (q (q (q (q (q (w 0x86010809f00de 0x2a037c0f70111 0x241ac407b80fe 0x9dc1814009801a) (w 0xcbc0c783470502 0x2d543278c9a801b 0x9a414082771922 0x5ec01d407f868e)) (q (w 0x112c0fb8d13075e 0x81a01dca2f06ea 0x3a2a07bc1c103b2 0x1b846fd41f7850e) (w 0x32181cf491116 0x3cc1aa400d8612 0x178c45f43e7823e 0x79408643f1919a))) (q (q (w 0x282a13dc34904f6 0xe4c0f3805301fe 0xe61bb803880a7 0x2e621fec5251b65) (w 0x9e4133440d81a6 0x19c40f2833300fa 0xcce1ff824284f3 0x2312209c2930e31)) (q (w 0x31c6ff441b800a 0xf437b8cfb029a 0x53607f8e06818f 0x2a6c26d805b078d) (w 0x123c38d89610832 0xee41b2803d08fe 0xee6283800a807b 0x35470083bf06b1)))) (q (q (q (w 0x13021dfc47f0dee 0x10a67288427805e 0x19e207ec0fd06b1 0x2414082770cbe) (w 0x394401383e48877 0x8c1f24397872e 0x10a61cb84c10852 0x70429a85390835)) (q (w 0xa544ab82b105d6 0x10a421fc59309b6 0x11fc37b86fb0876 0x233439c82011d7a) (w 0x11d420f4429800a 0xf9413482871922 0x130401780290046 0x11fc37b86fb071e))) (q (q (w 0x230c214843f1d7a 0xc4c42f88cd117e 0x231c36e86fd10ca 0xb1c10086cd000a) (w 0xb343af8ebd0e72 0x68e0d18b9a871f 0xf9601480231735 0x43a20fc1d7040d)) (q (w 0x19454d87151a3e 0x12dc01ec2c7007a 0x1c4b880c71c02 0x2423f86f7071e) (w 0x133c1df88be821f 0xb1c3af81b709a6 0x31c01e410f821e 0x12dc087800712e2))))) (q (q (q (q (w 0x2423f86f71c02 0x133c26988be807b 0x32cc46f841a818f 0x35c4b081c10a6a) (w 0x43e00288cd0bb6 0xcbc13c80e700fd 0x15c40bb817d1162 0x112c45784fd0606)) (q (w 0xc4c433881f119a 0x1b3437086fd10ca 0x22fc26787390402 0xf440082c7000a) (w 0x197c3a9407f8012 0x43c0e582410cde 0x1fc2ed830901ae 0x133c37e885f1052))) (q (q (w 0x230c45f86cd0dc2 0x1bdc39c80050402 0x1fe163803d1002 0x1fa100c4fd169d) (w 0xe34007407f859a 0x11fc37b883f1bfe 0x79c6a8400f8012 0x32ac14a81d104f3)) (q (w 0x38942d08eed0e2a 0x17044ce85350b02 0x2004163800f00fe 0x11fc37b8739007a) (w 0xf616683e8801f 0x3e165875d001d 0x32ca03fce490341 0x1d5c01e41a19dda)))) (q (q (q (w 0x17403f403d858e 0x3546fa41d1866e 0x43c457433788fe 0x252442f817d1052) (w 0x22c41f886e11af2 0xe6c2a68519119a 0x2c19b803d0d9a 0x133c00785490a86)) (q (w 0xf63ae82cd058e 0x2c16383370099 0x3c29e85490a86 0x22fa01ec2cb007a) (w 0x44a087c8d119f6 0x35c2c98a9b0832 0xd946fa871b091e 0xb1c19b88bf19f6))) (q (q (w 0x2c29e847f0dee 0xf400785490a86 0x27a007c2cd0012 0xa2c0c68b6300f6) (w 0xc441a3403d80ba 0x2174524885a80f7 0xd1a04fc8650626 0x149c2454113833e)) (q (w 0xa2e6af8ecb031b 0x22a219bc6c30e6d 0xf621a844d007a 0x112c26888610add) (w 0x271c05a89f4871f 0xefe4ff85cd0b86 0x4e42e181f51385 0x8f40de41f593f6))))))))) (q (q (q (q (q (q (q (q (w 0x2aa0dec47f0192 0x167a055c00b1a3e 0x1514005423d867e 0x10a639a88d28833) (w 0x37ac05a83650155 0x8844aa80d9076e 0x4423f8be91592 0x194427740ab8de6)) (q (w 0x40c46240b58dc6 0x234446688bf01b3 0x4416288c71192 0x1c140d841038166) (w 0x277452c89e313b6 0x3fc5ed836f0206 0xea40f4836d0422 0x2ac28c824b0586))) (q (q (w 0x13c41d68be91592 0x1d9439c86f30022 0x2c42081c0090ede 0x81c31688290896) (w 0x4ec4e383bd1906 0xefc0018a1b13ea 0x1dbc0f4824b142a 0x2ac3ad83a906b6)) (q (w 0x4423f8be91592 0x31ac34140ab8de6 0x3a7416180aa8277 0x40c02f810309e2) (w 0x1be45d1405f9dfe 0x40e2178cb48157 0x88629b853b08c1 0x17e02f87711dfd)))) (q (q (q (w 0x92e00484f10759 0x73a1b2c0090759 0xeb623f8491006a 0x17e161805f09e2) (w 0x2a07ac0f506a9 0xca21dfc5130a12 0x2411243298012 0x10be0048a5c844b)) (q (w 0x39a21dc00916a9 0x245f140e78012 0xc3e004830e887f 0xf6a1abc00906ad) (w 0x2466a43db8012 0x111e00488a48883 0x163a224c0090909 0x2405144558012))) (q (q (w 0x12e004804a8147 0x3222bc0091535 0x240d2400d8012 0x292432887c88013) (w 0x15b437c881713f6 0x28641d5852b1bd6 0x74423f8a110eae 0xdcc22a87e31226)) (q (w 0x112c02f83ad006a 0x279477f8a111386 0x3241aa41a58586 0xdce07c8a5f0fc6) (w 0xeb637b83ab076d 0xeb41d581bd0615 0x74402c8a1908fe 0x3bfc01a83731226))))) (q (q (q (q (w 0x285c4e1844b11e6 0xb0c0d28a1113ca 0x18c01a807e80b3 0xd61618eff00b2) (w 0x244c26c80f904a1 0x389c18c8519064a 0x1c9c4378a49147e 0x27ec3af8a190e0a)) (q (w 0x285c36a81ab00be 0x9ca02cceff0ed6 0x111c4898a250a32 0x1c14393886f1492) (w 0xbdc02f875f1432 0x3bfc3b58a170daa 0x285c17b8a1100b2 0x1c47980350ed6))) (q (q (w 0x1663b48035806a 0x292451883731225 0x16450b892910de 0x23cc77f875d1432) (w 0x1dcc16189e5006a 0x3d408f4035806a 0xd40cf80d30c36 0x3141aa40359dfe)) (q (w 0xd202cc11d0232 0x2b4464440358586 0x364468407f88ae 0x232446388cd11a6) (w 0x1d940f482c50166 0x31601a86f30022 0x316062875b0069 0x3662e685d913d5)))) (q (q (q (w 0x31207ac20b07b5 0x1d9401a40c58586 0x5ac0f489b881f3 0x12644e380f9138a) (w 0x26f44c586f300be 0x270401a80111376 0xb3c01a875b018a 0x359a062c0c5117e)) (q (w 0x20f432886e3073a 0x27a44ed81a58c5a 0x4406c877113ba 0xe9452c86d5053a) (w 0x17c06280f90eb6 0x1dc44db405f806a 0x17e062803500be 0x14ec110850b0015))) (q (q (w 0x3e6167805e81b3 0x31407c81a91185 0x15c01a405f80be 0xb0c01a82d100be) (w 0x14646f38e2680bf 0x1b8c25e84bb06de 0x4c24340c58ca2 0xb0c18a40138412)) (q (w 0x44201ac03500be 0x17e45480470306 0x8cc3558b4d143d 0x3e629183790362) (w 0x6f61f783eb0eb1 0x1c141bc852f0361 0x6f61f981bc83a3 0x8cc0d88b4d1755)))))) (q (q (q (q (q (w 0x88600b829883d3 0x97211ec5810479 0x81426d42518d8e 0x2dfc0f281e7044a) (w 0x81619f85810aaa 0x8144f881c70699 0xd44ea8a050382 0x7fc08b425d9422)) (q (w 0xcfc10285551cfe 0x3a7c16f4273832a 0x2ec139829993e2 0x3314489825d054e) (w 0x193c32c86af063a 0x3bc434b84ab15ee 0x28bc52481690d4e 0x206440b878f1052))) (q (q (w 0x2e442b7836f1046 0x2b2c7af852313f6 0x1e4477f89a91432 0x8d4508844b0ab6) (w 0x1d5c4e1803513aa 0x2a12167c2c3142e 0x79c0ab430b8a46 0x81413985550192)) (q (w 0x1ccc3304205867e 0x1e3434b42738c56 0x167c0e082a70d32 0xb543e2884704e6) (w 0x73421782050c9e 0xc2c225833f0b02 0x3d7c4fd8eff142e 0x9ce508803513aa)))) (q (q (q (w 0xc560e281c70785 0xc541538de505bd 0x12ac03586590d5e 0x28bc52481691de2) (w 0x4a218ac6d7051e 0x11f4052814309ba 0x84c3dd879f0f02 0xc8c6508958814b)) (q (w 0x221c03580a50cb2 0x71c1a68805169a 0x209c153837b038a 0x1b5c18a87c5102e) (w 0x26a413989f11d3e 0x5dc508844b140a 0x1d5c5658a190616 0xdbc147815f142e))) (q (q (w 0xd44ea837706e2 0x61c09588f2814b 0x17404488a902da 0x45c21783550092) (w 0x16041028e7f039a 0x4a60bb8eff067e 0x524134807b11e5 0x207c424837b0d16)) (q (w 0xc6416f882f1052 0x1ac32c86250d5e 0x5a477884ab15ee 0x112c4d48a2f1492) (w 0x1004415407b82ee 0xc44331815d1bbe 0xdec278814911e6 0x27c474f807b102e))))) (q (q (q (q (w 0x2ec15182a50252 0x1e441b78371014a 0x2b2c18581770ab6 0x1d5c50c8f5f13f6) (w 0x284401a89d5142e 0x10ac016407b9386 0x2ec094402d963a 0x734217802d04e6)) (q (w 0x1e4419f85811cfe 0x27ec56581770ab6 0x285c3ab8a191ebe 0x284401a89d51dfe) (w 0x23c3df40a59386 0x161c341868b0cb2 0xc447a54129838a 0x2ec0a4882b11e6))) (q (q (w 0x2dac1ad8129054e 0x27c474f86d7075e 0xdec03584f1014a 0x1fbc1898817110e) (w 0x20245178b4d0f1e 0xa3c03d84a9101a 0x112c2ad8791140a 0xc2c0bb8a111386)) (q (w 0xb3c3ab8a1913aa 0xf9203dca17006a 0x2bc6a58ad307ba 0xa1c0fb811705c6) (w 0xc4428a815b00ba 0x60447988a901a6 0x3bfc03d891302fa 0xb3c0bb8a170ab6)))) (q (q (q (w 0x39fc52f407b8586 0x2b040928500814b 0x7743d2847b02c6 0x209c423884d1086) (w 0x19446198889088a 0x366c3ea8e970732 0x26a44fd81f50afa 0x2be192825f140a)) (q (w 0x18bc46c8def0209 0x15bc4548435034e 0xd2c60788171daa 0xc2c0e989f1015e) (w 0x294489832513aa 0x3bca094ca1700c6 0x23cc069819f0622 0x58c10c81211782))) (q (q (w 0x1e9441b8c631086 0x220c0ee8827108e 0x19446198ce31112 0x27ec0fa857d1b36) (w 0x50e1928a051352 0x1d0c0ec8ea90961 0x28bc52482c1144e 0x32435941498f9e)) (q (w 0x8fc0f381570122 0xd14141810d03ae 0x23cc454815309e2 0x74c083819f034e) (w 0x3bfc50b830b00c6 0x2461a5803513aa 0x2ec0f383d5054d 0x2446f7811f15a6))))))) (q (q (q (q (q (q (w 0xd2c0a487c5102e 0x74c4f886d71422 0x4d414789d50616 0x18c0528913064a) (w 0x3bfc01a8a1700f6 0x11e456788f282c7 0x285c057884d02fa 0x72057c9fb0ca2)) (q (w 0x12742b281810522 0xc4c2dc80af0286 0x220c44281dd106e 0x15f46cd86511866) (w 0xc940b189fb03ea 0x27c436b8a11140a 0x244c4ea830b03a6 0x285c03d8063014a))) (q (q (w 0xb0c5438eff006a 0x96a03dca170ed2 0x259a057c195033e 0x58e27e8929146a) (w 0x71638e87390ee9 0xa6c26b41c78ab6 0x136c03c88a9030e 0x5d405d80c90242)) (q (w 0x13f473f811702e2 0x1e445088eff11e6 0x1e62ad803513aa 0x34c064ce7f022d) (w 0x244c28c8eff00f2 0x77601a89d50a4a 0x4ac32a80d111e5 0x5c4519829f103a)))) (q (q (q (w 0x3cc3f587e90fde 0x26a401b8355075e 0x156c3c886d51dfe 0xd44ea83750896) (w 0x27ec0fa81dd1386 0x149448985191422 0x8920eec03513aa 0x29477f42138502)) (q (w 0xd44ea85251226 0x61c3818b38847f 0x224479875309fa 0x22a40b881750256) (w 0xd54024805d01e6 0x22611f86d51dfe 0x156c3c881dd0dea 0x146450889c30896))) (q (q (w 0x1494489832f032a 0x71c50c803513aa 0x2cea079c07b1dfe 0x1a2c344834f0ca6) (w 0x1d4c33a83e483bb 0x125435d848306ae 0x1084010423f9056 0x12042418357012a)) (q (w 0x10fc11f8553092a 0x45c73f80350226 0xca2010ceff01a6 0x22a4010833917a2) (w 0x34c0ee8269011e 0x13c427c84fd11e6 0xebc2b3835b006e 0x1fbc18988171a26))))) (q (q (q (q (w 0xfdc0bb8809145e 0x27ec0fa8f6b06ea 0x286477f8a051352 0x156c3c8863b038e) (w 0x275450889c30896 0x1c9a010c6d5006a 0x205c5198a2f1aae 0x2e2047c9671032)) (q (w 0x4ac21f8a7104a2 0x45c1aa8483171a 0x1bd401a81951cfe 0x55a05cceff01a6) (w 0x167c66381e70162 0x27c419f85810b76 0x1aac23c88e1036a 0x28cc517836f0956))) (q (q (w 0x60440c88171722 0x13c437a844b1bba 0x23c27e88f301a6 0xcfc0eb40b19422) (w 0xc340f28207021a 0x55e14381f7087e 0x55c058c0b11151 0x23cc0cf80d3022e)) (q (w 0x2844660808f09fa 0x3bfc01a89d50daa 0x57403680b082af 0x55c1968329087e) (w 0x67c06984f1022e 0x330404784fd11e6 0xd44ea86d51422 0x167a058c9131dfe)))) (q (q (q (w 0xcfc2c082a903fe 0x1aac47081b513e2 0x205c5198a2f0956 0x1744548ddd1032) (w 0x67c48980b10092 0x13f447980d30172 0x84660808f09e2 0x270c50886d51dfe)) (q (w 0x156c01a89d50f22 0x1ec07981c71432 0x3b42288a928043 0x69c47988a909fa) (w 0x12677f8177033e 0x1a421a80991151 0x207c0a7856d02a6 0x3b443d88790f46))) (q (q (w 0x23cc01484fd02fa 0x37bc05d80d3020a 0x1494024811f023a 0x2944f889130c5a) (w 0xd44ea8eff03a6 0x1ec508802100c6 0x2e9c05640219dfe 0x12a47788237082a)) (q (w 0x292416a881f07ee 0x24a44378879145e 0x1e444e189a909fa 0x28642918acb0ab6) (w 0x322024c03513aa 0x12447980d3032a 0x1a677f867d0eba 0x12540ac830d095d)))))) (q (q (q (q (q (w 0x23e0958483171a 0x113404784f103e5 0x1a41aa805d1152 0x1e444e186d501a6) (w 0x275429181950ab6 0x23cc50c8705006a 0x19f477f875d0092 0x19f43ae804880d3)) (q (w 0x2d344438a308093 0x79c72e8ad28133 0xd2413d810d087e 0xa2404c83f713f6) (w 0x244c292855b0f22 0x27540cf80d3022e 0x44c0aa84768133 0x29340c083191152))) (q (q (w 0x26427883bf0ff6 0x156c4ea87910512 0x8dc05640999226 0x13e41ba8a4905aa) (w 0x2ce411a8b91102e 0x11340c08ddd0c76 0x262058c7050a4a 0x286405888a900ba)) (q (w 0x244c02488f30eba 0x26a44e1879100d2 0x156c77f803513aa 0x23ca024c67d0daa) (w 0x2b2c50c852505fe 0x1f32034c03513aa 0x2944898069033e 0x12677f804900c6)))) (q (q (q (w 0x122034ceb51ae5 0xb0c03d80210eba 0x39fc6b78ad28043 0x285a024c1951bf2) (w 0x13ac276407b8eae 0x994339817502da 0x2662c0830f0e66 0x2b7c218842d02e9)) (q (w 0xb41028099068e 0x160419f81cd085e 0x17458d402d832a 0xec41d085888133) (w 0x1ac25386a90c4a 0x1fb451387411b02 0x1045178a49082e 0x205c40d82b91052))) (q (q (w 0x2644548e451032 0x26a41a3830f048e 0x156c3c880db140a 0x2b2c50c8a170616) (w 0x3ac4e1844b00f6 0x27540778913032a 0x26636b8eff006a 0x1e0434586310f75)) (q (w 0x39cc02083130cb2 0x61c16c8819103a 0xa0445482251c8a 0x26a4134828704ee) (w 0xd44ea8791140a 0x2c64e1844b0ab6 0x1740c985a9022d 0x292432c83ba8193))))) (q (q (q (q (w 0x206440b8d5f0082 0x3244548e45030e 0x26418c842f044e 0x28144d488f30162) (w 0x3ac225830b0f22 0x3a7c4f8819501e2 0x27ec0778913005a 0x1ec5088a191ebe)) (q (w 0x156c06d8a1713aa 0x2664e180351dfe 0x2e34075c355022d 0x264188851501a6) (w 0x27540778913032a 0xd450b80db1dfe 0x2660108a170ed2 0x3b638e855b0ee9))) (q (q (w 0xdc02e874d165d 0x65447984fd00f2 0x3b4197844b1dfe 0x284409c855b0f22) (w 0x14644e189fb06ea 0x388203cc03513aa 0x5c403c812b06aa 0xcbc77f81950a32)) (q (w 0x1e2c40c407981da 0x3c622585671752 0x45c1aa805d011d 0x13c427e88f301a6) (w 0x3c2047ceff032a 0x1e444e189fb00f2 0x284404786d50ab6 0x22203cc03513aa)))) (q (q (q (w 0x284422581950a32 0x26407686f5065e 0x156c01a89d50f22 0x5c2044ceff1386) (w 0x13b426d85470266 0x160419f85bb03ce 0x1f9425389f106de 0x1c0c355862b0c5a)) (q (w 0x28cc51787270e52 0x2242b38819102e 0x3b419780790dea 0x1e444e18a110896) (w 0x23c0ca86d50ab6 0x4d406d8eff0132 0x1e601a89d50042 0x21bc52482b91879))) (q (q (w 0x286429187050e4e 0xd44ea80790eba 0x36c04c808f0daa 0xd44ea8ec50042) (w 0x29476240798042 0x3bfc031803513aa 0xb0c01080790113 0x1ee420b88168043)) (q (w 0x3b8c27d84f50ade 0x1e622585230296 0x13ec27a83230515 0xbb417980790296) (w 0x3aa03cc44b0a46 0x3bfc0698b8d1cfe 0x9841ee81a28133 0x45c17182251a96)))))))) (q (q (q (q (q (w 0x17414381f700da 0x205c76a406d833e 0x1b40778c0f1152 0x56c04c8913064a) (w 0x23cc0cf80d302ba 0x28144d484f100f2 0x1e4401082eb1dfe 0x275450885230ab6)) (q (w 0x1e64e18a19006a 0xdbc12e82050531 0x12a4191864f0d5e 0xb5434b85630956) (w 0x27ec77f89a9181e 0x270c50884171ebe 0x3314489852300d6 0x27542ad87911492))) (q (q (w 0x3862052ca2f006a 0xc6402087430d82 0x2c406483471152 0xbac50289a911e6) (w 0x148c03585590f12 0x3a7c1f089f1032a 0x20a405280db005a 0x33144898acb1032)) (q (w 0x205c51787911492 0x3bfc2ad8f5f13f6 0x207418980210896 0x270c508807906f6) (w 0xb601a89d51432 0x65401685150131 0x28bc5248cc51226 0x3bfc03c837b102e)))) (q (q (q (w 0x156c3c8802105d6 0x286401a89d51422 0xb62ad87751386 0x4242788167011d) (w 0x23cc069821f007a 0x30f4443881f05ee 0x1e4405783470632 0xbac1448eff0ab6)) (q (w 0x1da450b85230042 0x275450c89c3005a 0x1741e2403d806a 0xfdc45481d913f6) (w 0x244c0778ddd0582 0x2d64403881f007a 0x30f44448883110e 0x285c05783470632))) (q (q (w 0xa3c01682890ed2 0x270c01082eb1dfe 0x148c565855b0f22 0xb0c01a89d51432) (w 0xb439c8a86805b 0x13c45f6808e807b 0xbdc479819f05d6 0x1a42020ceff0042)) (q (w 0x176198875300de 0xfdc4fd83bf0171 0x205c517840d006a 0x17428c854f12ce) (w 0x23f414b83550082 0x10ec112812d1836 0xd1c0fb82770502 0x1e444e182eb065e))))) (q (q (q (w 0x23cc0cf802d0ab6 0x2754010803d05ee 0x582020ceff006a 0x208c56087a500ea) (w 0x22a40c083fd046a 0x56c0ae812100da 0x13c427984f901a6 0x1e444e18a051352)) (q (w 0x1494508819f0ab6 0x2784160406d9226 0x27c4190833f0b02 0x1bd43918aa506a2) (w 0x27ec355836f06e2 0xfdc2b184ab0952 0x205c5ac8a33145e 0x1b44b388231032))) (q (w 0x26a4660828f01de 0x156c3c889c305d6 0xbd417786d5005a 0x8401e82f711e6) (w 0x10448985251dfe 0xb0c01a89d51422 0x16c02d0eba 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,178279083316243392578520743945),(1,17047003262),(2,1253428),(3,15101255881),(4,70124560519167615516966952),(5,14631420108),(6,1148505326690402344),(7,17114521721),(8,2040039),(9,8560325174884228694056),(10,32039854985043498058162197),(12,124521868339641412000743429),(14,61146779990770191806619566153929130000),(15,13872496543862459400265),(16,1116958684795600949),(21,126457260597391),(22,1117002666804518965),(26,14429388853),(28,812122821762932705540461174791),(29,169917429943417796228101570546703082675157209829480011864501403673),(34,210015244632123),(35,9150485859658302169097),(36,1117003219178037368),(37,15100780697),(38,123155503849568),(39,513182366088770383983095915480476465832006),(40,5050852353585941171688363204075561),(41,8523364123394603802664),(42,932355636938809479),(43,2039961),(44,5903665252851259973672),(45,110510113611816),(46,347129557624247976660300211325931625848976),(47,46528010385273302637171533040167600148),(48,110510650499112),(49,110511187370024),(50,1031442525657808948),(51,123151745187881),(52,20771540433842114880613154476613959702),(53,210015244501051),(56,16979533911),(59,389300641935232441916208542080267184160785),(61,140204376555640),(63,614088385116091527483280654456),(64,123709421060254),(66,15033171992),(68,9150490350059293835287),(69,14093884494345342001211),(70,1044926384022028328),(72,479158783378285007951659628598311279566888),(73,314471832996706020120186093616),(74,14161658060),(75,1085478022256066600),(78,684615321202122776),(79,933445177369890057084497166383),(80,1013431426018902040),(81,7674696802413652803636),(83,4649875533854591027643909671721600993779318813),(84,135800693096500),(85,8523395679382683246727),(86,277332120254960645426268094510),(89,67),(90,314473646385435442613838282814),(91,136905708085301),(96,1085494519158989007),(97,38388006895682650443603997),(98,40878122108431104105064486619365302370),(99,900803496478777433),(101,968361341596360756),(102,125907571548307),(103,10000425012),(104,4237620726064983551705445587782019126869213213),(106,10268876852),(107,10537312308),(108,1031448024693031127),(110,1787965337627713540),(111,117658012811350),(113,2535593389368748322620184807596057),(114,999917328266420359),(115,12685000756),(120,170160459558575443192495483081091736739900),(122,118211392823442),(123,792708303892570149),(124,2576145825548512433959865410052175),(125,345768095727618255005717143322211633315872),(126,118208171532422),(128,2535603292888472269315779217039385),(129,8228180198765087563912),(133,38387564200847579227545673),(134,1044931881714384936),(135,7933023273189923946520),(138,97867541930036),(141,136903559790678),(148,185595181727561196133255048684664340791783128547196950),(151,9224385467181551575197),(152,110511455936552),(156,1117019159009239113),(157,10367579136663049011280),(158,140204376522864),(160,21104030033899525819792409015706091549),(161,12706374320119590665505908598559219779464836208933448179769366),(164,68626101373391015024670834322307432470),(166,74357129229057803783757959),(168,125909182554260),(177,2576175538829316984760347916673053),(180,124826276843652826478075926),(181,172884213875445638384442215364310881337410),(183,16980090932),(185,8191210140627843047566),(189,14020088513050675093573),(196,1040449725516660871),(198,314470925711955414151191838752),(205,88517128732700),(206,9335178533709792551100),(208,8449599697538193670292),(210,2576175539736601690325922993635401),(212,1843241),(215,138548666663033),(216,38387896287281850947977286),(217,9076811512392852275335),(219,15033172057),(220,8892362092100639424552),(221,1117018615159128116),(222,287236245327364463160044789837),(223,123709487816756),(225,16711024712),(226,1117024664016642173),(227,1117024657507065953),(228,10773132750418941878276),(229,95118829191208),(231,10268876934),(232,38388006967746293205229647),(233,136354811420792),(234,132506789158952),(240,136904230961248),(241,96218475716648),(242,127005338427432),(243,127004801294376),(244,21103888037224655129748079772831506502),(245,7674638255618496987271),(246,1135024762164027444),(247,8855486620552901754921),(248,1134989028707237940),(250,1117019159479066729),(251,855787293830684712),(252,5645379300722706022430),(253,124807187562548),(254,123709689569481),(256,871547570758171720647228760089),(257,128104984256552),(259,792724804889280552),(260,1044931881714614312),(261,118211392823431),(262,1148536115768320150),(263,1117015317967151224),(264,1144037465621373086),(265,102266461077544),(266,1121518367436030152),(267,14020088505353087230043),(268,13208377720165559361615),(269,1693419987123494985),(270,1085494519158644788),(272,32039854985043498058162213),(273,38388007003775639711572030),(274,12483674284),(276,8080642276071874658451),(278,9408956492909435781240),(279,13872496542763149090889),(280,38388006967746293205286953),(281,129359748680723983330164806),(284,13208413752811003355174),(285,14093884498192760496175),(286,1062976521021718568),(288,138001326964788),(289,1135039063399170237),(290,14020097521899533074492),(292,113945944480637461352546351),(293,136904097587293),(294,111225344855152482161401903),(295,34897343597550057887119129673395410492580658888748),(297,2576168111189302646921681460396064),(298,3570100269443272320078323456376920),(299,990882637664010292),(300,1144046262788169905),(301,614066017811379571079953260632),(305,131957436178623),(314,12618126937555850543126),(315,11879702568),(316,74357498236005668642414632),(317,1085494515534463016),(318,38388006967746293205024828),(319,38388007003778938716274776),(320,11879686184),(322,4686022491058282995759),(323,11879456808),(324,16174686248),(329,12550823988),(330,12013690932),(334,136904567349288),(336,9335178527112722612397),(341,7646782895130054720405976321114141),(342,103366039732276),(343,103366039601204),(344,97867541938228),(345,103365100068916),(346,103365100077108),(349,13872496543863264813144),(351,68623849741191848776764721270425722943),(360,136903627710504),(361,10671562903),(363,16107044936),(366,76171182117838041390915780),(368,123709420404822),(370,16712007895),(371,309520072655047512089650978848),(381,38387453493360439626801177),(382,12685107252),(384,881489780646695517812570234948),(385,212361455211552114081096731859096624103448),(386,108202919607636519708975187),(387,59485528986913814887725082871941750844),(388,12684861492),(393,3481969),(395,16979828788),(397,136904835899432),(399,136904835670056),(403,132506789388328),(404,17114325164),(409,1135039063399112893),(411,1139540462862303411),(415,128108608659496),(417,128108474212392),(421,128108608430120),(422,3969998171224803875597914686913573309043097604),(423,54504919637412299927881261193687015494),(425,8560320698773867495464),(428,1196166),(432,1459208065542299657),(433,1080989819751440537),(434,136904097628375),(435,9298280541413594177588),(438,125358017413317),(446,123708817088660),(447,262474119257666047147497807878),(448,136903559970902),(454,1040455223410835663),(455,2292169806060729559345093564170265),(456,16710942744),(458,106389641527147772424486943),(459,5030631862445306834899754472079400),(460,1022576860013924956295171596310),(463,54503378359982797874707006628448223257),(465,569519521387264314457717989526),(467,131951596871792),(468,136905708085288),(473,106390158035979637335777305),(474,8781695141206379520040),(476,139103053660364),(478,135254359744647),(479,14832746653),(480,2576175540341064595613143198580774),(484,13872505552712122564696),(488,15053020595190753755202),(492,103367511405016791359545366),(495,792724803009445925),(497,9076883578784056729640),(499,48362899538334372673789992),(500,138546787024920),(502,7708187196958725059795520710180941),(504,8855337958877063618584),(506,70126220915305778919956615),(508,117655797940277),(509,1139536064412590180),(510,106389641527145573938094097),(513,8449626720784554164388),(514,314474552489441284032781615133),(515,84672462872628),(517,8855473066865884733464),(519,125909182669001),(521,9076816018191838306356),(524,1004420928229703839),(525,125351036878872),(526,14093884496544566927454),(527,68915265746658213220491304),(530,126035128867289459990233148),(531,74357129229057803179843719),(532,1143996227424321560),(535,12819202207),(537,71939277558301698171461791),(539,67405547471320955692974104),(540,9150490359409638965264),(541,140204578291884),(542,240188780772721991279255486486),(544,981902929958609095),(545,900803494868099159),(548,127008492937375),(553,2271892346101135253292025345753104),(555,118210990497938),(557,20771337592410081520240228793716146205),(561,9150242665829321605160),(563,38388006967745193089622047),(567,1040449725516734599),(568,623991300413729154540505931863),(579,1044931881580167208),(580,9076816019291618295955),(585,8412616101108034379800),(604,122060220711062),(607,1148536115969646727),(619,106389641527147773028442129),(621,16107323526),(625,1117010368754556953),(626,139100167503924),(627,8855482104856834506804),(628,8449626711987856973876),(646,2576168112700127722386565512773654),(651,124807187431476),(653,292183169080179185646930468886),(655,67797767502730360792979212129181892633),(666,125905154768936),(672,9150598493085333971064),(682,1071984270166769830),(687,126035128889807458127282244),(692,90169886793780),(697,138003609215111),(699,106390084249003342296588320),(706,126034796807881184953008164),(710,309521584181288440345229762577),(713,81922609283096),(732,13208440776058035019846),(734,125357748543540),(738,8486529178192438960152),(744,139648178307113),(745,7707630123941009637078583111696412),(749,11007139892),(752,20771337599837721755952508793843449885),(764,38388006967745193425207327),(784,15237582624166085640254),(785,2251609936497299083896645445173292),(786,279807395833728110513388732462),(787,2292184664666116030829683314130976),(791,110511187476625),(802,1139536614974398628),(805,1080994217999302828),(806,1135039063399170220),(813,13577600837514064396368),(818,15089657353967874932752),(831,1117016417478754424),(835,3969757252139791343579595028697824770887467054),(842,8191210140077483237518),(843,103367843577020005286076438),(850,314468205850267250514920595478),(857,16846127252),(872,8597128604234179313716),(902,609136020496080754006604038278),(903,9408979024651467956344),(907,9408947487359112798260),(909,13154541620),(911,14020088508101261893661),(912,14130777986341253455932),(916,1711436585126035516),(917,126035128849273411609174061),(918,14093884491595690663998),(930,120960373202996),(932,38388006967746293205286972),(935,2576175538829649066693219569958965),(938,262469585527588075255755751428),(940,2353039321721917269672125079879748),(945,14765154356),(955,1751936540138848260),(956,38387896215218208723165213),(959,1080994216388567092),(961,1842008532686258180),(962,5030473384961714991453310915715153),(963,1751958533056086060),(973,153824911597242194916258282357250884509704),(974,3547417),(978,3547423),(982,3350821),(984,108203214782563847118823462),(987,2576175538829538359203331123642448),(988,14942340130748496445506),(989,1819512527466643500),(993,1135030266232430748),(997,13134644792563942072388),(998,87971467567240),(1000,13208440776058035019817),(1001,3449189),(1002,314470925933356879830466166815),(1004,564567156582745544206926979124),(1005,1022571721747150195846537592895),(1006,3252549),(1008,871556941372119782221796794399),(1011,14093884498193632993367),(1014,3449161),(1015,3481929),(1017,126035018231867610875183154),(1018,127243944051482240049889330),(1019,14610298737421724516418),(1021,2576175539736011340464121482543136),(1022,999917328065093779),(1024,127008492937417),(1027,3449175),(1029,106390084249006641569308697),(1033,103366958002694580072947734),(1039,3514721),(1044,3416421),(1046,3481957),(1049,3121511),(1051,3449191),(1052,3481959),(1054,14020097521898996146268),(1057,7464808182514804135206361469042733),(1061,38388006967746293204910118),(1067,83572682702872),(1073,38388006967745193223880735),(1077,38388006967746293205008422),(1078,38388006967746293205073982),(1080,314474553079777631738687561757),(1098,708130115659372115451963482134),(1104,122060220457095),(1131,12986944727638752878617),(1134,124805576818740),(1143,8276163990502839726534314276036674),(1149,2576175541549990419747866755711056),(1150,9113547359708362563741),(1153,15828247720897538654240),(1164,106390084249003342497554457),(1165,871547570758171728896317431833),(1166,106389051217824415813804064),(1167,120960708747316),(1169,314474553079768619037713752093),(1173,135802303709236),(1176,37783433336941040001228877),(1180,6936714445625556893720),(1182,135802303840308),(1185,122060220211335),(1188,299617157098894243277373513760),(1195,12617670708),(1199,117657945710678),(1200,131956228079773),(1201,107598678099293235598630948),(1203,106389641527148872808988745),(1208,140202162643145),(1231,7727890247903576009709022910128169),(1233,138553766912117),(1239,9150490364358582796328),(1247,74357129229057799958372487),(1298,1720444885033271327),(1303,3383639),(1304,1720444885033295903),(1305,3416445),(1307,13023964333070359560284),(1308,2535603292888878138225496202870816),(1309,309521885785522518650746675232),(1310,14942159953224739758086),(1311,14093884498193834369086),(1312,4422080338314117699579800034803847),(1316,3383679),(1324,138555176222816),(1325,16711123040),(1331,1116981226327769118),(1332,16711139452),(1334,88517128732696),(1339,3137889),(1345,64987179143083960426365063),(1347,8456732792),(1348,255046176938117856474140295190),(1349,107598678058756989319151652),(1354,1040449725517078678),(1360,38388006967746293205024816),(1362,14020088513050473963612),(1363,2535603293493525574025291447631910),(1376,262470492037476332793191841836),(1380,14765711508),(1381,139654620700759),(1384,1044947826982305928),(1385,136349240836216),(1387,8855464059666629992472),(1391,1144046262788145329),(1396,3383655),(1399,2576175540341064627155385100779568),(1404,812122821762932697843544236040),(1409,38388007003775639376035900),(1432,2576128491667288936085707345477676),(1436,2535603292888472287334577115463712),(1437,11990861078954968186946),(1448,2535603292888472296343975930331168),(1460,2109610786955935926285395390889992),(1465,2292179711696774792755625400336416),(1468,12618144956902162350105),(1472,104464342556721),(1488,13208377720715449483311),(1495,314474553079800153585719427120),(1506,115758927341155737255051300),(1517,135254360244374),(1523,2576145825245727513675354702397462),(1524,14765711556),(1532,1720444885033213983),(1533,287236245327382478658266857508),(1539,126035128867289459990429732),(1545,812122821762973238486863740936),(1550,38388007003775639510253630),(1551,136349642727448),(1552,16644243497),(1558,8855401035659521876039),(1559,9076843046387410083975),(1565,886400735498763035596462563366),(1566,14093884498192559169598),(1568,1117002664724062233),(1569,14093884489945752133694),(1570,136349643374633),(1574,14093884498194169970750),(1583,14093884494344469831742),(1584,123314603042287727034376258),(1585,111225344864159682825822285),(1586,138003139313814),(1587,2454463750953809599533818548191264),(1592,2576175540340474259280834415018016),(1594,106390158035981287140098077),(1601,1108003719927357575),(1609,314473646385435442613838397520),(1611,14020097521898996146236),(1612,14020088509750529450013),(1614,1117010915759415416),(1620,3969998171224864727779392751712516402667880470),(1621,9224480049372071608498),(1624,107598678058756989990314020),(1625,120960709066900),(1627,38388006895649661806395414),(1632,16644751479),(1633,127008023060630),(1639,9298167939327006572692),(1644,262470492037476332790507159556),(1647,812120101569158100485778120709),(1648,1139547059999326328),(1650,9150670547930928717944),(1652,125358420066452),(1655,74357129229057800495366290),(1658,122408425186410819356295234),(1659,119688342092277903713206338),(1661,139102650998985),(1673,812122821726039217393512292420),(1678,594281344819589377503037358216),(1679,15436906723),(1682,15827743316089871466528),(1686,2576168112700718175857000131002400),(1693,107599010100150317097787465),(1694,1117002665260949529),(1695,130307430351045),(1698,140202431144134),(1709,2535603292888878138225495933976605),(1710,2535603292888878138225495933952025),(1712,106389051217824415410790417),(1724,113643639274794003492175945),(1732,111225344855152483302244369),(1741,14093884491596093440062),(1751,628946084324738670260160675976),(1761,1013431976714305617),(1763,8228180212511533465736),(1766,1080990362527146057),(1771,8302025738900263403679),(1777,1022575349041176426090307510311),(1780,106389641527148872540037137),(1783,87971199082632),(1792,1108007568553951367),(1798,136904567349449),(1806,107598678058758090038738980),(1815,13577312605488242360365),(1837,107599010140684363212816420),(1847,7748791630851748451635522859499567),(1855,1116980129031184504),(1856,74357830281905344559308966),(1860,1116984526607818872),(1866,124523639573898044044517412),(1871,9150666049822886010953),(1875,70126184003803232857030790),(1880,1112516666678870180),(1883,107600485893726007131431013),(1900,13577312602188096577573),(1901,4847810368919319084661649793810464),(1904,9335183041156771029112),(1909,507587455961990950708201242668),(1910,125908712800453),(1915,16980336836),(1917,7379382221162167181336),(1919,136349643374645),(1922,139648178307193),(1927,139650795937950),(1930,86871619854359),(1932,139648178307125),(1937,8892375592454497812616),(1939,900803496478711895),(1943,9076838540037728886919),(1948,8486204919017993150497),(1952,106389051190796770332639261),(1955,122060220711091),(1956,5756068777312087449624),(1959,106389641527148872540463133),(1967,4685981958111478079561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89447988fd00b9 0x9dc14082f70876 0x1d5c1a38a17050e 0xcbc77f819505d6) (w 0x286429289130586 0x146401a89d50a46 0x12477f403d8042 0x52440b4041805a)) (q (w 0x4a40a1834b0122 0xf4508828f064a 0x27c436b80411226 0x2b2c50c8a1703a6) (w 0x3bfc044803513aa 0x108c1e64049805a 0x41401883b51a3a 0x50c08e8def0696))) (q (q (w 0x22a40c081290092 0x104489803d0ab6 0x74c4f886d713aa 0x2240318035142e) (w 0x284450c802d1dfe 0x3c3c017841e8063 0x18bc6f78347020a 0x18c01881a7050e)) (q (w 0x3bfc020802105d6 0xb0c016803503a6 0x18c3e6403180f6 0xb41618130807b) (w 0x8401882f711e6 0xf401640319dfe 0xb617b88f3033e 0xc650b87690061)))) (q (q (q (w 0xc477f802d0041 0x73c08c40218586 0x6ac0af8e7f03f2 0x2044f2402d93ca) (w 0xd477f8021005a 0xf63908bf88063 0x27c401e875f1431 0xb4489803106c6)) (q (w 0x284477f803513aa 0x27943b58a1705ee 0x2792016c8f30042 0x2f9c4fd40318096) (w 0x121c103833f03b2 0xf3412c810c807b 0x84018802c8083 0x844f287731dfe))) (q (q (w 0x8601089e50352 0x121c2cf82810c99 0xbdc27e8b38805b 0x3d7c47140318daa) (w 0x12647888eb11ee 0x26d202ec2c50109 0x274c4ec88e502c6 0x285407889c680c7)) (q (w 0xbdc27e840513fe 0x4401a80630092 0xc2036c6d50042 0x274c47289b50896) (w 0x275c03185230e0a 0x11c4509403193b2 0x84008852300da 0x18e78c80350062))))) (q (q (q (q (w 0x110c4da84d11181 0x18e01a806300db 0xc2037c7650041 0x1b447288c1030a) (w 0x18e03780628063 0x233445f8f5f11a5 0x12403181851e72 0x8400880350062)) (q (w 0x82018c05d00de 0xfe2018c03100ae 0x1d6c0104049806a 0x15c46640318062) (w 0x1b602b88ae80c7 0x232203ac05711a5 0x15c468407980ae 0x1be162802100de))) (q (q (w 0x21c203dc0571189 0xb141c880750a46 0x20437780b68103 0xc41cd802105ae) (w 0x82018c04900de 0x17401882c500da 0x12606f88c08063 0xc601887710041)) (q (w 0x194452487db147d 0x30ec15b8a3e80bb 0x19443748ae91492 0x2063b289fc80db) (w 0x15677b80550015 0xb72044c7651425 0xda41e7848f0d8a 0x62c1f38058811f)))) (q (q (q (w 0xd3c0bd8b3a80b3 0x19443828d130d06 0x14bc29685cd06ea 0x211c3f4886f0216) (w 0x26602d83588123 0xf2c753838512c1 0xda40668099011e 0x1d2047c31f0022)) (q (w 0x16448b40a58eb6 0x16609f88d30852 0xe44052cf5f0149 0x2c602b88be815f) (w 0x2140248021015e 0x162057c035058a 0x149429187010dde 0xb14024831f010a))) (q (q (w 0x8401a8031015e 0x1bbc3a7807480b3 0x1e41c8807b0752 0x2bc047839b058a) (w 0x84018806f0e3a 0xc61618059006a 0xb1401880630041 0x22c2018c0210ee2)) (q (w 0x131c0db403580ae 0xc43b7802080af 0xc626781b68043 0x304a010c2c70041) (w 0x532021c043002e 0xdbc5ed40598a96 0x1ee13b821280df 0x279a047c76b11a1)))))) (q (q (q (q (q (w 0x24743dc40af80e2 0x2de7a08c7519ea 0x272a05cc5110771 0x1062064c9f5001e) (w 0x3c47240cd8a96 0x4bc00540d391ee 0xdf46eb86b3012a 0xd6204ac1910a1e)) (q (w 0x11042a5820b0ffa 0x3ae56485070172 0x18b40b585611925 0x3b6328870504fe) (w 0x18b41228833060d 0x36629b80d881df 0x13cc0568371009d 0x61c05b404f89e2))) (q (q (w 0x2de67d80ea815b 0x104a075c0210009 0x6e477682250042 0x160410e80c107c6) (w 0xd62060c0210df2 0x940f880f18ad2 0xc9c1448209090e 0xd62079c0210a6a)) (q (w 0x90c0168957185e 0xcfc11e835307fe 0x8429a86f90b02 0x42607581ae820b) (w 0xd0c1c4805b0795 0x196010836900ca 0x38bc3dd80ad0039 0x29243288249008a)))) (q (q (q (w 0xc4c433881f10ba 0x9e200ec44b10ca 0x1cc465540ad867e 0x44e01082950566) (w 0x8f4089827909b5 0x17046e686f90b02 0x44e010847f0a6a 0x23208bc2770449)) (q (w 0x2e208ec1e7185e 0x8406783590416 0xa8408b8396823f 0x47c07f84c1029a) (w 0x1f5412988b10a32 0xad42c9893d08fe 0x5bc15682930d86 0x14d43b488cd0896))) (q (q (w 0x844638065117e 0x47c150842e822f 0x5f414388b1068e 0xc5c45781771e92) (w 0x14d415686c3056a 0xf22090c02102de 0x1bec4638117003a 0xc5c45788c90166)) (q (w 0x31c00788d30db6 0x22fc3b48113119a 0x2b4010812100ca 0xad40fd893d0b26) (w 0xb2c010816f0a6a 0x424075808f1186 0x146401189be815b 0x9dc0f18627040e))))) (q (q (q (q (w 0xa8419b82250c56 0xab414986c3127a 0x8e010853502de 0x1c44af82cd0159) (w 0x244a056c0eb0212 0x19443ea8023023e 0x27ec09c87571432 0x1da4508844b08fe)) (q (w 0xad456980651386 0x14d40b782b3053a 0x327448940238042 0xda475883a88213) (w 0x44e010831b0a6a 0x6ec69e82c90045 0x285c18b88f3030a 0x8405680eb119e))) (q (q (w 0x45e3b589e48047 0x8e0568a170046 0x4860568769142d 0x6ec4e18f5f1422) (w 0x2b42d3802313aa 0x2b450b81170042 0x24f408e8ad28047 0x484322877f12ae)) (q (w 0x311429a833f047a 0x2b450b80eb0b02 0x8c54341178042 0x8e056811713f6) (w 0x27147af80f31425 0x296414e81130702 0xb24011801113fa 0x8a056c0eb11a2)))) (q (q (q (w 0x1d940568a1b0eb6 0x7f427340238046 0x841b48343081e 0x24f46178938815b) (w 0xd4c1ff877f005a 0x3ce2c0833f047a 0x22bc2e980d7009d 0x50411d87e707da)) (q (w 0x232438285230446 0x292442f8a330d9a 0x84433881f10ba 0x8f419985a0809f) (w 0x14d4011871d067e 0x164c07841138042 0x4c10481e301e3 0x14d406083270512))) (q (q (w 0x746bc40138042 0x30637380b3018e 0x54414a81b310ad 0x8423f80a90562) (w 0x81c13b80e6822f 0x38044a188a1127a 0x164c06cc0d90042 0x231c06088c3022e)) (q (w 0x4c466810507e2 0x1c7423f8065117e 0x176c45788c90046 0x3c2009c0210a6a) (w 0xa241048487004a 0x960108535064e 0x14d4011871d01e5 0x2172032c021004a))))))) (q (q (q (q (q (q (w 0x2b445f822f00da 0x231c20581411186 0x230401288cd00ca 0x14d42ed88af0026) (w 0x232446786cd0596 0x84059802301d6 0x39c12380d08027 0xcbc0cc834705d6)) (q (w 0x28cc40f87e11162 0xc0c42f8867050e 0x2cc26284fd0dfa 0x22bc00788c10d9a) (w 0x1d7c46140ad8042 0x176c466840b015a 0x1b8429a802500ca 0x3ac46788d30596))) (q (q (w 0x4e01080230026 0x176a012c2950229 0x2f466c40658042 0xac34a839e817b) (w 0xcbc2a6820d06de 0x4e406d80e11226 0x32741d1402b9386 0xc944898a670a7e)) (q (w 0x92060c55b0632 0x3a2410440258042 0x941938289090e 0xb2068c0210a6a) (w 0x136c1ff893d185e 0xcfc11e811306a6 0x94011871d0b02 0x2b4a016c0210a6a)))) (q (q (q (w 0x13440db80d981b2 0x9416681bb1386 0x11fc00982c90a6a 0x3640e240f18042) (w 0x14d4012802308fe 0x4c16682c901a2 0x28c1a340d98042 0x2441e084350632)) (q (w 0xf4103869d03b2 0x244c533828708c6 0x42c3f48531073e 0x3a403683751ebe) (w 0x8c06c89d509c6 0x14d40128a050166 0x6ec4e18a110272 0x34401689fb0dd6))) (q (q (w 0x8400982cd0592 0x23743bf85a2807b 0x4441ad80bb056a 0x109a036c02116d2) (w 0xa1c1038ad30066 0x8b40368037008e 0x1bdc23f8139004a 0x208c3ce844b09fa)) (q (w 0x80440d87ed0056 0x23cc3af89e5030a 0x8c4e1853500ca 0x344508802d01e2) (w 0x6ec01e8a190592 0xce0108013059a 0xf4c46e84030341 0x1b6010836b07ae))))) (q (q (q (q (w 0x7ec38b84e90449 0xa1c10381e301ce 0x44402f8ad3006e 0xcc1b5806d0176) (w 0x206c3ce87ed0056 0x27940c282011046 0x11fc3af80f10dee 0xb40dd89c30046)) (q (w 0x23cc0688a11004a 0x2864164853500ca 0x8400982cd007a 0x9d434e803a8057) (w 0x28cc51787ed1026 0x80440c88171036 0x2792019c3750a36 0x281401980378ebe))) (q (q (w 0x61401b40339386 0x275427180e90066 0x1bac01e8a190056 0x284409c89fb11e6) (w 0x14d4068802d00ca 0xb3416481bb1386 0x8401180b30026 0xae2ff82e48027)) (q (w 0xd402880fd0e19 0x32c07a83be805b 0xce010847f0e8a 0x24f41a082fd0011) (w 0xd64004c0210e02 0x4c29a831b004a 0x143c3a240258042 0xd9c05840358042)))) (q (q (q (w 0x8400980230e3a 0x35c18486d08077 0x13f4061403d8042 0xf4457802d00a3) (w 0x18c03a844b000a 0xac172875b0162 0xe4423f86f31c1a 0x1bec00880230092)) (q (w 0xb2401080250026 0x1dbc0094023804a 0xec05280628057 0x8c00983910056) (w 0x4c16480248027 0x940d480668027 0xf32009c0210026 0x14460402388ae))) (q (q (w 0x3b6456040058042 0xae0bf87d4804b 0xaba016c0210559 0x8415a403b8042) (w 0x19e01080d68093 0xa52036c021019d 0x840e440918042 0x2c60108292814b)) (q (w 0x39a061c02102dd 0x840fd40cb8042 0x34601087d8819f 0x247a06bc0210b79) (w 0x8420340d98042 0x3c6010892a81cf 0x6fa079c0211279 0x8418b40f58042)))))) (q (q (q (q (q (w 0x416010876281fb 0x255a085c0210e35 0x8400041138042 0x45601085928003) (w 0x7b208bc02107d1 0x84051411d8042 0x48601081f08147 0x502094c02104ad)) (q (w 0x843a2412b8042 0x35601080d4825b 0x29a097c0210611 0x8438b40a78042) (w 0x2a601080a88263 0x145a09ac02109c9 0x8412041398042 0x50601081ca827f))) (q (q (w 0x106a006c0210019 0x841cb41438042 0x52602d83cc8043 0x285a0a6c12f0075) (w 0x9ac3dd414f94b2 0x1dc44fd415184de 0x46e08d89d482a7 0xf3467287110339)) (q (w 0x7540828457135e 0x26bc7918ce0820b 0x34f40ea810508ae 0x3960728358820b) (w 0x454072820b086d 0x55605b8cfb00da 0x33ec03680cd01c9 0x1b41ac40b7816e)))) (q (q (q (w 0x15bc53b806a819b 0x5660ea88cc82af 0x22c4086851910c6 0xcc1de8e0109e2) (w 0x45c23f80c7025a 0x10bc1a3415b81fa 0x17120aec12f031e 0x30742e08ad71d02)) (q (w 0x574458852b064a 0x89413b81e302b6 0x4e408b83590162 0x504089803b01e2) (w 0x19c032812f01fa 0x56e009814301d6 0x4c075876915ad 0x1cdc3b4864a82bf))) (q (q (w 0x2e20b0c0130186 0x5040b0848d1b8e 0x12e463280f101e6 0x44c22b809917b6) (w 0x9dc13341638186 0x15cc2ab8225085a 0x59e0b087110e26 0x5b61408141040d)) (q (w 0x189456082711b11 0x1024123888b0626 0x8940818885024a 0xcec3a0850d0aae) (w 0x1c443898573067a 0x13ec0b081670e06 0x1b6c39c84f109ea 0x14ac46481430166))))) (q (q (q (q (w 0x5b407588b102fa 0x6b41a341038026 0x1234112805504ee 0x3d1c2b980f105d2) (w 0x115c23f80eb19de 0xd640b1802f02da 0x44c28381370132 0x89202ac0b70186)) (q (w 0x124058820304ce 0xf341e3848d026a 0x2e402a8421085a 0xa422b80b702ce) (w 0xd640b1802f02da 0x15606181130132 0x12344438903078d 0x231c07887371b36))) (q (q (w 0x11fc4008cef0ae6 0x14ac089835908ae 0x220209ac0b71162 0x1d040e088c70b0a) (w 0x1afc381802d0b7e 0x123c0b0833706b6 0x50c36786db01d6 0x2f1209bc0130186)) (q (w 0x1242be8d9b0382 0xd2c1ad848d118e 0x2e421083cd078e 0x4d425a8263026e) (w 0x5b4325810300aa 0xbc014809705ae 0x5f40af816301b6 0xd64458852b064a)))) (q (q (q (w 0x43c05b809908ae 0x11fc39c8031018e 0x56c45781430d9e 0x45c061811301d6) (w 0x40c692410f8026 0x1bf404b886705ae 0x57c06d802f0052 0x33ec04c835902c6)) (q (w 0x50c36786db0736 0xc9429580c30226 0x56c45788b102fa 0x2332081c01301d6) (w 0x40c45f89490ed2 0x1b6c458852b02fa 0x56c45781430d9e 0x2b02081c01301d6))) (q (q (w 0x1cb462f8227013e 0xc64217844b1e9e 0xa1c3b48347119a 0x1ac6b0888b0332) (w 0x30c07588c90166 0x219c40f885d1492 0x1b6c0a186cf0dfa 0x44c1ac406b8026)) (q (w 0x146405588c6813f 0x233437e806b003a 0x5543b48493117e 0x30c04f810f0206) (w 0x232405986db022e 0x22bc0a186cf08fe 0x7600980eb02b6 0xbac08980990045)))))))) (q (q (q (q (q (q (q (w 0x233451981d50e4e 0x1444318881086a 0x13f4382852b1462 0x3b40ac8ad08047) (w 0x151446385c50016 0x394237820b0a32 0x44c04f809908ae 0x4c23f88c90166)) (q (w 0x16c0f180968017 0x333c048822880d7 0x39623f811506b2 0x3fc0f180831505) (w 0x2c06580e500b6 0x7438e815b0286 0x4c07580c70062 0xc401188b08063))) (q (q (w 0x22bc0a186cf018e 0x4c00e80eb02b6 0x11bc2e28b028047 0xe6c00580e505d6) (w 0x22bc27e871d08fe 0x1474127400b8026 0x1c8c12a88c70c6e 0x27c0cc828700a6)) (q (w 0x222c5198ae91492 0x217417582f905e2 0x1bf4581858d10be 0x22c40058493117e) (w 0x1c1427e80230ef2 0x1b3c0ad88af003a 0x3ac05981431192 0x333a005c0130db6)))) (q (q (q (w 0xa240ae401d8266 0x2a011c1410eea 0x8c032400b859a 0xc6033814c8047) (w 0xb2c075800b0099 0x16c0f380968017 0x161668004809b 0x1ac112400b8016)) (q (w 0xc404f81410162 0x114a035c065025e 0x104431c863700ee 0x1e9451981650e46) (w 0x32dc4448881024e 0x3841928a3100a2 0x61436987050a56 0x26bc03f405189fa))) (q (q (w 0x1b400e80e680ef 0x244c00ecc9d00ee 0x75403588f300a2 0x27c450289a91422) (w 0x34f423f84d1142e 0x4c4f280eb119e 0x244c27885f880a3 0x4c4f8803301b2)) (q (w 0x330c51881088067 0x5ac43789fb1492 0xcc47984fd154a 0x27c450289a900a2) (w 0x34f42688a170e0a 0x27544f280eb119e 0x233c16480130016 0x362019c0eb0016))))) (q (q (q (q (w 0x14ac1928c7109e2 0x1b9c07588cf02fe 0x144011891280a3 0x8e50b89e50e72) (w 0x7623f81d50039 0x1b4c31b8a370aed 0x28f415c805e80a3 0x1e741a387bb0332)) (q (w 0xc6418e83230c72 0x202c6388a391046 0x1b4c3828a051352 0x233c0c286e713e2) (w 0x4c00d84fd01d6 0x22a423181ea80db 0x27ea03bc435089a 0x146428e80ab049e))) (q (q (w 0x14450289a900da 0x233c0c284fd1386 0x4c4f8870501d6 0x146476d855480a3) (w 0x27ec1c980ab03ce 0x292402885c10b8e 0x205c17c82f115d2 0x27c03b89190202)) (q (w 0x27c436987050226 0x3ac46781850dce 0x4c4e1847f09fa 0x1f464e817480a3) (w 0x113428c88a90332 0x32c0808b510656 0x744e1805105d6 0xa244f886d30e0a)))) (q (q (q (w 0x3ac467818504b6 0x279401188f309fa 0x765088013142e 0x1ce400e867d0ee9) (w 0x233c4ea80330592 0x205a00ec0eb0016 0xd2c2b689fb0c42 0xcec278810d0f0a)) (q (w 0xc640618737067a 0x114464940239422 0x1704454862513f6 0x43404d82471e5e) (w 0x10242108127024a 0x15cc286807b066a 0x1afc38187131dc2 0x1cc50880230d6e))) (q (q (w 0xc6478781050c96 0xa402d80db005e 0x58c02a81130dce 0x27c44d48739013e) (w 0x23cc0c28cfb0186 0x2dc489852b01fa 0x279407588cf1a7a 0x233c4ea82c90026)) (q (w 0xce00e80eb0016 0x62028c0fd0039 0x1e0c1ad88a9007e 0x29241e38a4107a2) (w 0x13d427d8123028a 0x102405d84210382 0x1de4286874100f6 0x3b8409f8573005a)))))) (q (q (q (q (q (w 0x1b0c38187110e26 0xbc014864b0046 0xe2402a81631e1e 0x26a439c8cfb00b6) (w 0x1da44798185140a 0x6c37389e50a56 0x233c07080c3013e 0x4c489832501d6)) (q (w 0x1d0462f86868033 0x20a4524857b019e 0x1be41c981e70b7e 0x19644fd8819102e) (w 0xecc0c681570c9e 0x3a7c22580fb0056 0x1b9c19280191386 0x27c44d48739013e))) (q (q (w 0x233c47981850186 0x14ac3b48a1101d6 0x6600989e51226 0x47c05c80f100b1) (w 0x195c012402388fe 0x18ac313858b0cb2 0x1c2c180873706ba 0x20a438186990d52)) (q (w 0x15bc40e83131032 0x2ec02f40258896 0x79c2df81390572 0x193c37c839300a6) (w 0x1d04129873d13f6 0x205c3ce8a49004a 0x26a42b781571046 0x112c0c289f1140a)))) (q (q (q (w 0x27c01180b71386 0xe8408840258026 0x1e7457480dd0b72 0x214442380bb19ee) (w 0x1a0c659835d06be 0x1cdc3158d3f0eb2 0x15f422587030d32 0x1302014c0130ca2)) (q (w 0x1adc03d80590042 0x18ac312873705b2 0x8605580ff0186 0x211c57482b70f61) (w 0xa140108683016a 0x2ac4fd86510052 0x9428c851d0a4e 0x270c74f844b0046))) (q (q (w 0x26a423f809f016e 0x61406189f1140a 0x1b9c50880eb119e 0x27943b480190026) (w 0x23cc019801d13aa 0x233c164800b00a2 0x842005c0eb0016 0x85200cc36d01fe)) (q (w 0x16b200ec3650f86 0x3fc5ed836f056e 0x333c40b80cd15d2 0x14642a2880b18e2) (w 0x6143bc8911003a 0xb9401e88f109fa 0x284c38282d108fe 0x278c07588cd09a2))))) (q (q (q (q (w 0x27bc2be81c30b8e 0x1bcc3b789f90dc6 0x33a2010c0130022 0xb44009847f00ce) (w 0x13f40b540238016 0x26f44e289bb11c6 0x23ea012c0131372 0x4c0a181170e0a)) (q (w 0x23a427e87b68053 0xe3a015c01313e6 0x3141b788f5030a 0xdb410880ff17b6) (w 0x2b245f480cd06b6 0x15f423f87390de6 0x146422584d10056 0x8ca015c013003a))) (q (q (w 0x48440f80ff00de 0x1edc4b38557199e 0xac27887c309c2 0x1ce4379802909a2) (w 0x112c00e851908fe 0x18b43698d5a8053 0x23ac79c84d10e0a 0xa41c889eb13fa)) (q (w 0x2cc2e08519004a 0x3ac00882e5003a 0x8c005802105a2 0x64066401d8026) (w 0x2b245f48365018a 0x4c379873908fe 0x15f436981a509e2 0x277452c89b70b8e)))) (q (q (q (w 0x44010801d13b6 0x1d94009800b05a2 0x1dbc4e940198016 0x239200ec0190016) (w 0x13c427e86bb025a 0xe044da816b0752 0x272c37d811b131e 0x192010c013139e)) (q (w 0x212447288291d6e 0x112c0d2868309fa 0x170c328862d0042 0x272c4e486d3003a) (w 0x1bec00c83810236 0x2a00cc0130016 0x1dbc0f7401d8386 0x4400e839b05ca))) (q (q (w 0x7600980190016 0x8c44258cf502a1 0x318c0228765022e 0x2ba441c8847110a) (w 0x17243e8865103b6 0x2cc0a1839100f2 0x6400580130592 0x92c41e4021803a)) (q (w 0x8c43168519133e 0x19443b28a590da6 0x844ed89dd0dc6 0x640058011003a) (w 0xb24460401d8026 0x1bec00c801d01be 0x274467400b8016 0x7608e8a168033))))))) (q (q (q (q (q (q (w 0x7403887691421 0x3d22010c00b0932 0x32c3fd827b00c2 0x1714026809f05d6) (w 0x1ac45784fd0256 0x1b3426280eb1192 0xafc42e40238026 0x124c00f804f183a)) (q (w 0x13143668023117e 0x1b944678143119a 0x4c05980eb0a46 0xb6c17c8622803f) (w 0x28ec6388d2d087a 0x61427e851b00d2 0x1b4c38285230dca 0xc43648ce88047))) (q (q (w 0x23cc033806b004b 0x28144f880231422 0x7c02b80e9059a 0x4c010800b0166) (w 0x4c0338024803f 0x960758c1e8043 0x7e00f82c9003e 0x222014c76f00c5)) (q (w 0x1d52015c01f0ede 0x1fbc3f98d3b19be 0x2014404828d1052 0x2de435281df0062) (w 0x15f42e38a8911e2 0x27e401186d3185a 0x1b9424c8a0113de 0x3a4261839b0a46)))) (q (q (q (w 0x1dbc00987050166 0xac01481c30022 0x27ca00fc00b003e 0x8e00989f107f6) (w 0xa62e186e503d1 0x1a5c3d880f71c39 0x10744418807106e 0x194429186e50602)) (q (w 0xae1cc88270b86 0xac00a83610221 0x1fdc45487dd050e 0x16c27884fb1bd2) (w 0x270c17d8799102e 0x19442e180f90732 0x30c04f85231ebe 0x3a428d8a051352))) (q (q (w 0x3f447981850dca 0x13c40b0401580e2 0x1ec17d83d30e26 0x4340b6864f15be) (w 0x1ce41a5805b076a 0xd7c545402b83ce 0xd3425586970086 0x206c4148a2f0fda)) (q (w 0x3a7c2b78819102e 0x27ec01589c30896 0x148c37280e9002a 0x2814061809f0cfa) (w 0x1c407e88f3030a 0x8c00e80570026 0x7c00584990032 0x1d9408b401581d6))))) (q (q (q (q (w 0x23d40c2856e8047 0x1af41e68031086a 0xea418f806106de 0x27cc4e288ab0052) (w 0x148c0118de91ebe 0xe6440b87650026 0x44040802301d2 0x2c00a802300ae)) (q (w 0x6400ac2c9003e 0x8a00cc00b01d6 0x71a00ac019002a 0x6600f80150cfa) (w 0x10d418f8149013d 0x324c45f82eb06de 0x8c43a485c30362 0x50c1c8862d1ebe))) (q (q (w 0x8e00987050a46 0x202c35e803111d1 0xe644dc88170752 0x4429189eb1ebe) (w 0xa600980eb0046 0x1144477822b0cc9 0xe646498baf10de 0x23ac3a485c3050a)) (q (w 0x2cc382852311da 0xe6474a402b8c5a 0x28c453b83b2805f 0xbc4dd890d0896) (w 0x2c41d4807b02ba 0xc40e0814101e2 0xac097806500ce 0xa4369862d1aba)))) (q (q (q (w 0x3a400887050a46 0x8c16480eb0046 0x64011805701d6 0x3ac00f800b002a) (w 0x2bc52d89e4802b 0x21200cc0150016 0x544f2801f859a 0x8c00a81e08047)) (q (w 0xa600a801e8047 0x1ec451f84a11bc5 0x2ba4524805d02d2 0x1b4c38281b70dca) (w 0x170c328857d0032 0xa44f2801113ba 0x214074802313b6 0xae009800b002a))) (q (q (w 0x19447384f708b5 0x258c42181bd0382 0x209c423883d192e 0x264c142802b10de) (w 0x18b4369870513be 0x15f400c800b03a2 0x444ee85c30ca2 0x544ed802913ca)) (q (w 0x1c005c0130046 0x661698118802b 0x8e16680130285 0xa607a804b1181) (w 0x2a015c53f0891 0x3ac467402f8ee6 0xbc07583a68067 0xf43b88a10807b)))))) (q (q (q (q (q (w 0x62017c00b005e 0x34200cc19701aa 0x3ac458403d8d92 0x10e07588ae807f) (w 0x53a022c0eb1191 0xf4018404b8ed6 0xf6009812f0a1e 0x292026c7710015)) (q (w 0x8e2027c7870f4e 0xca028c02f0ca2 0x27c2029c00b0ee2 0x21b202ac0130ee2) (w 0x13c45f4835b0182 0x1b4c00389c3034a 0x2c02a85c30b4e 0x1e0058771005e))) (q (q (w 0xd6c44081470849 0x2fa44318a250a1a 0x14640bc832501c2 0x33bc47989130cfe) (w 0x3d406b802b071a 0x18b4382800b08fe 0x3a7c37c86e7020e 0x4c017867d1386)) (q (w 0x1dc40038153002a 0x15e00b804e800f 0x2c07582cd011d 0x2c2ad804b00b3) (w 0x212c5368b808097 0xc6415b8325154e 0x1944382800b0ab6 0x5477d405d805e)))) (q (q (q (w 0x20a441b87cb0b72 0x2d451f88811106 0x1b6c38282cd00ba 0x172c025862d01d6) (w 0x2252030c023005e 0x6243d2842501b6 0xd6c1ac88891102 0xc945f48863144a)) (q (w 0x33bc01f80a10a32 0x35c0158043071a 0x18b4005802908fe 0x4c37c804b005e) (w 0x3ac16688c7002a 0xbc01185d700c2 0x39bc0458056802b 0x211c44287cb12c6))) (q (q (w 0x2ba441c822b1052 0x2a9c028884b106a 0x1b3436d87050ca2 0x14a014c02f0c5a) (w 0x12c00a8055000e 0xb8400280078016 0x310a002c00b000e 0x1e002802f0cae)) (q (w 0x66c03380950079 0xaac5fc88b1115e 0x2c2ad804501d6 0xbc0598059000a) (w 0xd200ac85d1492 0x119a015c0310d92 0x1401789230296 0xbc02e8aa0806b))))) (q (q (q (q (w 0xf602c80050dca 0x231c1c58daf0769 0x9a413b8203007a 0x1ce40a0842f068e) (w 0x16c075802f0cfa 0x231a01ec00b0352 0x81c0ec81e70052 0xf401680b100f6)) (q (w 0x10c01a803f14da 0x3ac45f805b0056 0x142ad80150436 0xbc01185d700b2) (w 0x2c0d482eb013e 0x79c01e808c8053 0x6a41a5809f00b6 0xd6c085403d8016))) (q (q (w 0x4340e080991cb6 0x32c1a081e50412 0x231c536834b007a 0x2fe401f80191e4e) (w 0x21bc43a8a490fa6 0xa437e8c9701de 0x1b942ad82cd002a 0x6a402c86cd000a)) (q (w 0xbc01185d70016 0x541668044802b 0xe2c02083b4802b 0x19f439c834b03ce) (w 0x2fea00cc05b005e 0xbc328809300ae 0x24c42f080a68047 0xc6451f80b51102)))) (q (q (q (w 0x299c0118269068e 0xbac01a82f105f2 0x2814059800b0ab6 0x140e8862d0da6) (w 0x27c42e182850afa 0x540258705005e 0xc143fa40238026 0x21bc43a82bd15d2)) (q (w 0x325c13e874910d6 0x19442e1857d0046 0x1c1400286e5005e 0x12c00a89f10da6) (w 0x193c09d40238026 0x16fc454844f00be 0x118c05d89c31882 0x33c0798099004e))) (q (q (w 0xbc0a0816d0092 0x9e0f38015000a 0x270c62080470f35 0xbc2aa83b506de) (w 0x5445481e7000a 0x32c4598873c8053 0x211c41480a71492 0x2bbc34283231092)) (q (w 0x70410180290c9e 0x60c01d802d0176 0xa1c03d88a90162 0x9c217834704d2) (w 0x3a450287050dca 0x27c431686d3000a 0xa6009802f002a 0x1764016c0191385))))))))) (q (q (q (q (q (q (w 0x44c53389130052 0xd417882f9013e 0x2cc017855b05d6 0x27ec4f880330096) (w 0x2c01588f30046 0x10ba014c013002a 0x27c0898347004e 0x54005802b11e6)) (q (w 0xd2c0948208804f 0xd7c05e4035819a 0x2be402f803906ba 0xd44e18c41008e) (w 0x1f404388a90cfe 0x193c29682670106 0x2c6268c3d000e 0x281401780050dca))) (q (q (w 0x4c0f2801513e2 0x19fc28c8dc2800f 0x193c339873d0d06 0x1b94005808304ce) (w 0x27c43168705000a 0xe6009802f002a 0x19fc1c186730865 0xdf401a85410aea)) (q (w 0x3340f280150016 0x1f405f805e806b 0x193c39d8267069a 0x27c450286e5005e) (w 0x1462080151386 0x5cc231403b8026 0x113c45480a300fa 0x1cf43418519086a)))) (q (q (q (w 0xe401a89c30076 0x32c0f2832b000e 0x1c1400286e5004e 0x23cc01789f10c5a) (w 0x4c00a800b0056 0x113c016809e800f 0x9dc34588a90196 0x18b40038269050e)) (q (w 0x4c017801513e2 0x32c1a08034800f 0x17644e18019013e 0x2fe45338913000e) (w 0x29243f687d30626 0x21d443b879d145e 0xa464b887b10de 0xac479802313f6))) (q (q (w 0x2cc017800b0ab6 0xcc07489f10096 0x1340098015000a 0x234a002c00b0352) (w 0x1e00288c1001e 0x1222005c3bf01b1 0xd642488ccf0122 0x25c40054015819a)) (q (w 0x28640758f048017 0x8844b14019800a 0x8e31687cb0432 0x9e16b875d0031) (w 0xa607582cd000d 0x3c540e085251951 0x1944148a2f007e 0x2b442f885d001a))))) (q (q (q (q (w 0x50c56b82bb0c5a 0x268c26280eb0cfa 0x4c0078071023a 0x3304014802b859a) (w 0xa60138019001e 0x115c700820f078d 0x42c247809f0132 0x157c394835b05d6)) (q (w 0x18b437b847f1466 0x27c400c870f142e 0x320c1ef402d8026 0x544b1807b00b6) (w 0x11fc68f89fb0262 0x18b436986f70016 0x27c400c870f142e 0xfd4066402f8026))) (q (q (w 0x2a541c38d45199e 0xd6005847f0696 0x326438f83951dd5 0x244c1168ba1042e) (w 0x380440c883510ee 0x15f4016882d097e 0x27ec0fa802f002a 0x61427e80351a3e)) (q (w 0x285c47986d30c5a 0x11fc387800b0dee 0x27c4502855b0032 0x2a1a005c0130066) (w 0x2ba40114015800a 0x206440b89fb1052 0x22a408683fd0696 0x89417381f703c6)))) (q (q (q (w 0x38c04c807b0652 0x2c404f814102fe 0x4bc03289130122 0x281400c800d0062) (w 0x18b43698033098e 0x4c4f889c3002a 0x9b40008110801b 0x208c5b987770f3a)) (q (w 0x147c630801b0176 0x1e9c3d6809f0092 0x704052804f05d6 0x326438f8729002e) (w 0x13f4519855f180e 0x1b4c316818505ce 0x28c1a34001898e 0x244c1438199065e))) (q (q (w 0x235c21a88a90872 0x131c00c891909ae 0x196a00bc4fd0066 0xdfc327810d088a) (w 0x6c02d83b503ce 0x9d417583d9013e 0x17042e181f50d56 0x28bc1898aa50e52)) (q (w 0x205c40e8a330002 0x13f417380171032 0x18b400688f3030a 0x131c07480150da6) (w 0x270c0058cc113aa 0xa450289f10066 0x600980b3004e 0xb34075875d1199)))))) (q (q (q (q (w 0x2e00c813d0032 0x319c27e87570039 0x1c06986cf030a 0x14075800f0192) (w 0x3304010802b0026 0x6400784cf0bc6 0x4005844b0736 0xc4c12680a6800f)) (q (w 0x2dcc40c881d0e56 0x54316891b09fa 0x134401088f3030a 0x28144f880331d3e) (w 0x2c33e844b000e 0x600980010736 0x1e519871f014d 0x643af8001003d))) (q (q (w 0x600c8001006e 0xea405480090199 0x418f875b0006 0x1dbc0004009800a) (w 0x1453480008017 0x1c5748ba0801b 0x13f41008819102e 0x28340058a15001a)) (q (w 0x27fc4fa85c70afa 0x19447b81850022 0x1400080750006 0x244f489c70026) (w 0x1dc4000875b000a 0xe01280018002 0x400280eb0ba1 0xc0838c20800b)))) (w 0x2875b0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  intro h27 h28 h64 h66 h91 h96 h106 h108 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,Z4154,Z1027,Z1027⟩,(R u101 Z1938 101),Z2685⟩,⟨⟨Z336,Z3882,Z336,Z336⟩,(R u96 Z1219 96),(R u121 (R u106 Z2096 106) 121),Z2862⟩,⟨⟨(R Z559 u91 91),Z3967,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u96 Z1530 96),(R Z2354 u42 42),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z786,Z4045,Z786,Z786⟩,Z1796,(R u121 Z2516 121),Z3325⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1069 85),(R u101 Z1986 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z405,Z3909,Z405,Z405⟩,(R u28 Z1300 28),Z2181,(R u57 Z2919 57)⟩,⟨⟨Z618,Z3989,Z618,Z618⟩,(R u27 Z1570 27),Z2387,Z3178⟩,⟨⟨Z816,Z4093,Z816,Z816⟩,Z1822,(R Z2591 u122 122),Z3452⟩⟩,⟨⟨⟨Z154,Z3823,Z154,Z154⟩,(R u85 Z1110 85),Z2022,Z2791⟩,⟨⟨Z476,Z3930,Z476,Z476⟩,(R u27 Z1367 27),Z2222,(R u121 Z2940 121)⟩,⟨⟨Z674,Z4007,Z674,Z674⟩,(R u128 (R u96 Z1647 96) 128),Z2417,(R Z3234 u64 64)⟩,⟨⟨Z883,Z4110,Z883,Z883⟩,Z1857,Z2647,Z3546⟩⟩,⟨⟨⟨Z186,Z3860,Z186,Z186⟩,(R u85 Z1169 85),Z2048,Z2829⟩,⟨⟨(R u27 Z518 27),Z3948,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1481 85),(R u101 Z2304 101),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z746,Z4026,Z746,Z746⟩,(R Z1734 u42 42),Z2446,(R u128 Z3301 128)⟩,⟨⟨Z959,Z4136,Z959,Z959⟩,(R u101 Z1898 101),Z2663,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u92 92),Z4158,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1958,Z2689⟩,⟨⟨(R Z349 u69 69),Z3886,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1226 96),(R u121 Z2109 121),(R Z2884 u64 64)⟩,⟨⟨Z570,Z3972,Z570,Z570⟩,(R u96 Z1538 96),(R u106 Z2362 106),(R u57 Z3112 57)⟩,⟨⟨Z795,Z4049,Z795,Z795⟩,Z1800,Z2562,Z3330⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3776,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3915,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1319,Z2192,(R u57 Z2923 57)⟩,⟨⟨(R Z642 u5 5),Z3993,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1583 96),Z2391,(R Z3182 u64 64)⟩,⟨⟨Z821,Z4097,Z821,Z821⟩,Z1839,Z2615,Z3489⟩⟩,⟨⟨⟨Z160,Z3827,Z160,Z160⟩,(R u21 Z1130 21),Z2027,Z2798⟩,⟨⟨(R u106 Z489 106),Z3934,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u28 (R u27 Z1402 27) 28),Z2231,(R u121 Z2944 121)⟩,⟨⟨Z684,Z4011,Z684,Z684⟩,Z1659,Z2425,(R u128 Z3239 128)⟩,⟨⟨Z904,Z4124,Z904,Z904⟩,Z1867,Z2651,Z3568⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,Z1182,Z2053,Z2838⟩,⟨⟨(R u27 Z522 27),Z3953,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1496,(R u101 Z2316 101),(R u57 Z3013 57)⟩,⟨⟨Z763,Z4030,Z763,Z763⟩,(R u106 Z1752 106),Z2457,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z981,Z4140,Z981,Z981⟩,(R u37 Z1906 37),Z2667,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3746,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u21 Z1049 21),Z4162,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u37 Z1962 37),Z2693⟩,⟨⟨Z386,Z3898,Z386,Z386⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u128 Z2902 128)⟩,⟨⟨Z587,Z3977,Z587,Z587⟩,(R u96 Z1542 96),(R u106 Z2372 106),(R u121 Z3137 121)⟩,⟨⟨Z807,Z4084,Z807,Z807⟩,Z1810,Z2566,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3783,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u101 Z2000 101),Z2766⟩,⟨⟨(R u65 Z446 65),Z3919,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1338 u92 92) u122 122),Z2196,(R u57 Z2927 57)⟩,⟨⟨Z656,Z3999,Z656,Z656⟩,Z1595,Z2401,Z3193⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4101,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1844,Z2620,Z3508⟩⟩,⟨⟨⟨Z172,Z3832,Z172,Z172⟩,(R u21 Z1141 21),Z2031,Z2811⟩,⟨⟨Z497,Z3938,Z497,Z497⟩,(R u28 Z1409 28),Z2241,(R u57 Z2950 57)⟩,⟨⟨Z701,Z4015,Z701,Z701⟩,(R u37 (R u1 Z1678 1) 37),Z2429,Z3257⟩,⟨⟨Z927,Z4128,Z927,Z927⟩,(R u37 (R Z1888 u5 5) 37),Z2655,Z3577⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3874,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1198,Z2059,Z2850⟩,⟨⟨(R u27 Z532 27),Z3957,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1510,Z2329,(R u121 Z3027 121)⟩,⟨⟨Z773,Z4036,Z773,Z773⟩,Z1770,(R Z2461 u64 64),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z990,Z4145,Z990,Z990⟩,(R u37 Z1911 37),Z2677,Z3658⟩⟩⟩,⟨⟨⟨⟨Z61,Z3759,Z61,Z61⟩,⟨(R u85 Z1062 85),Z4166,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1972 37),Z2699⟩,⟨⟨Z401,Z3904,Z401,Z401⟩,(R Z1282 u91 91),Z2170,(R u57 Z2915 57)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3981,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1553,Z2382,(R u121 Z3150 121)⟩,⟨⟨(R u96 Z811 96),Z4088,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1817,Z2583,Z3432⟩⟩,⟨⟨⟨Z148,Z3789,Z148,Z148⟩,(R u85 Z1106 85),Z2017,Z2771⟩,⟨⟨Z455,Z3923,Z455,Z455⟩,(R u28 (R u27 Z1347 27) 28),(R Z2218 u108 108),(R u121 Z2936 121)⟩,⟨⟨(R Z668 u69 69),Z4003,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u128 (R u96 Z1636 96) 128),Z2412,Z3211⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4106,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1850,Z2643,Z3522⟩⟩,⟨⟨⟨Z176,Z3839,Z176,Z176⟩,(R u85 Z1159 85),Z2044,Z2815⟩,⟨⟨(R Z506 u66 66),Z3942,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1447,(R u37 Z2278 37),Z2999⟩,⟨⟨Z719,Z4021,Z719,Z719⟩,(R u101 (R u65 Z1704 65) 101),Z2433,(R u128 Z3296 128)⟩,⟨⟨Z936,Z4132,Z936,Z936⟩,(R u101 Z1892 101),Z2659,Z3598⟩⟩,⟨⟨⟨Z331,Z3878,Z331,Z331⟩,Z1214,Z2064,Z2855⟩,⟨⟨Z545,Z3961,Z545,Z545⟩,Z1520,Z2343,(R u121 Z3039 121)⟩,⟨⟨Z778,Z4041,Z778,Z778⟩,Z1782,(R Z2483 u108 108),Z3318⟩,⟨⟨(R u28 Z1006 28),Z4150,(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u101 Z1934 101),Z2681,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1028,Z4155,Z1028,Z1028⟩,(R u101 Z1939 101),Z2686⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,(R u96 Z1222 96),(R u121 (R u106 Z2100 106) 121),(R Z2880 u64 64)⟩,⟨⟨(R Z562 u91 91),Z3968,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1532,(R u106 Z2356 106),Z3105⟩,⟨⟨Z788,Z4046,Z788,Z788⟩,Z1797,Z2537,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z3911,Z406,Z406⟩,(R u28 Z1302 28),Z2183,(R u57 Z2920 57)⟩,⟨⟨Z619,Z3990,Z619,Z619⟩,(R u27 Z1571 27),Z2388,(R Z3179 u64 64)⟩,⟨⟨(R u96 Z817 96),Z4094,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1823,(R Z2592 u122 122),Z3458⟩⟩,⟨⟨⟨Z156,Z3824,Z156,Z156⟩,(R u85 Z1111 85),Z2023,Z2792⟩,⟨⟨(R Z482 u42 42),Z3931,(R Z482 u42 42),(R Z482 u42 42)⟩,(R u28 (R u27 Z1396 27) 28),Z2228,(R u121 Z2941 121)⟩,⟨⟨Z675,Z4008,Z675,Z675⟩,(R u128 (R u96 Z1648 96) 128),Z2420,(R Z3235 u64 64)⟩,⟨⟨Z896,Z4111,Z896,Z896⟩,Z1860,Z2648,Z3551⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,(R u85 Z1170 85),Z2049,Z2830⟩,⟨⟨Z519,Z3949,Z519,Z519⟩,(R u85 Z1487 85),(R u101 Z2307 101),(R u57 Z3010 57)⟩,⟨⟨Z747,Z4027,Z747,Z747⟩,(R Z1737 u42 42),Z2450,(R u128 Z3302 128)⟩,⟨⟨Z968,Z4137,Z968,Z968⟩,(R u101 Z1901 101),Z2664,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1039 u92 92),Z4159,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u37 Z1959 37),Z2690⟩,⟨⟨(R Z350 u69 69),Z3895,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1227,(R u106 Z2152 106),(R Z2885 u64 64)⟩,⟨⟨(R u28 Z573 28),Z3973,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u96 Z1539 96),(R u106 Z2366 106),(R u57 Z3117 57)⟩,⟨⟨Z804,Z4079,Z804,Z804⟩,Z1801,Z2563,Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3778,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z2753⟩,⟨⟨(R u65 Z440 65),Z3916,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1322,Z2193,(R u57 Z2924 57)⟩,⟨⟨Z645,Z3994,Z645,Z645⟩,(R u96 Z1587 96),Z2392,Z3183⟩,⟨⟨(R u96 Z822 96),Z4098,(R u96 Z822 96),(R u96 Z822 96)⟩,Z1840,Z2616,Z3491⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,(R u21 Z1131 21),Z2028,Z2802⟩,⟨⟨Z491,Z3935,Z491,Z491⟩,(R u28 (R u27 Z1403 27) 28),Z2232,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z687,Z4012,Z687,Z687⟩,(R u37 (R u1 Z1666 1) 37),Z2426,(R u128 Z3240 128)⟩,⟨⟨Z920,Z4125,Z920,Z920⟩,(R Z1868 u108 108),Z2652,Z3569⟩⟩,⟨⟨⟨Z258,Z3866,Z258,Z258⟩,Z1189,Z2054,Z2839⟩,⟨⟨(R u27 Z528 27),Z3954,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1500,(R u101 Z2317 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z765,Z4031,Z765,Z765⟩,(R u106 Z1755 106),(R Z2458 u64 64),(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R Z983 u91 91),Z4141,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u37 Z1907 37),Z2674,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4163,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1969 37),Z2694⟩,⟨⟨Z397,Z3899,Z397,Z397⟩,(R u121 Z1268 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u128 Z2905 128)⟩,⟨⟨Z592,Z3978,Z592,Z592⟩,Z1543,(R u106 Z2373 106),(R u121 Z3138 121)⟩,⟨⟨Z808,Z4085,Z808,Z808⟩,Z1811,Z2567,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3784,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1086 21),Z2009,Z2767⟩,⟨⟨(R u65 Z447 65),Z3920,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1339 u122 122),Z2213,(R u57 Z2928 57)⟩,⟨⟨Z657,Z4000,Z657,Z657⟩,Z1599,Z2406,(R u128 Z3199 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4102,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1845,Z2630,Z3517⟩⟩,⟨⟨⟨Z173,Z3833,Z173,Z173⟩,(R u21 Z1142 21),Z2034,Z2812⟩,⟨⟨(R u106 Z498 106),Z3939,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u28 Z1410 28),Z2242,(R u57 Z2951 57)⟩,⟨⟨Z706,Z4016,Z706,Z706⟩,(R u101 (R u65 Z1692 65) 101),Z2430,Z3263⟩,⟨⟨(R Z930 u66 66),Z4129,(R Z930 u66 66),(R Z930 u66 66)⟩,(R u101 Z1889 101),Z2656,Z3579⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3875,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1201,Z2061,Z2851⟩,⟨⟨Z539,Z3958,Z539,Z539⟩,Z1517,Z2332,(R u121 Z3028 121)⟩,⟨⟨Z774,Z4037,Z774,Z774⟩,Z1771,(R u128 Z2469 128),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u28 Z994 28),Z4146,(R u28 Z994 28),(R u28 Z994 28)⟩,(R u37 Z1913 37),Z2678,Z3661⟩⟩⟩,⟨⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨(R u85 Z1065 85),Z4167,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1974 37),Z2700⟩,⟨⟨Z402,Z3905,Z402,Z402⟩,Z1288,Z2171,(R u57 Z2916 57)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3982,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u27 Z1565 27),Z2383,Z3155⟩,⟨⟨(R u96 Z813 96),Z4089,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1818,Z2586,Z3436⟩⟩,⟨⟨⟨Z150,Z3791,Z150,Z150⟩,(R u85 Z1107 85),Z2019,Z2773⟩,⟨⟨Z459,Z3926,Z459,Z459⟩,(R u28 (R u27 Z1349 27) 28),(R Z2219 u108 108),(R u121 Z2937 121)⟩,⟨⟨(R Z669 u69 69),Z4004,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u128 (R u96 Z1641 96) 128),Z2413,Z3231⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4107,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1851,Z2644,Z3524⟩⟩,⟨⟨⟨Z177,Z3854,Z177,Z177⟩,(R u85 Z1166 85),Z2045,Z2823⟩,⟨⟨Z512,Z3943,Z512,Z512⟩,(R u21 Z1449 21),(R u37 Z2281 37),(R u57 Z3000 57)⟩,⟨⟨Z720,Z4022,Z720,Z720⟩,Z1712,Z2435,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u27 Z945 27),Z4133,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1894 101),Z2660,Z3613⟩⟩,⟨⟨⟨Z333,Z3879,Z333,Z333⟩,Z1215,(R u57 Z2076 57),Z2856⟩,⟨⟨Z547,Z3962,Z547,Z547⟩,(R Z1521 u32 32),Z2344,Z3052⟩,⟨⟨Z779,Z4042,Z779,Z779⟩,Z1785,Z2488,Z3319⟩,⟨⟨Z1012,Z4151,Z1012,Z1012⟩,(R u101 Z1935 101),Z2682,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3718,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1031,Z4156,Z1031,Z1031⟩,(R u101 Z1940 101),Z2687⟩,⟨⟨Z344,Z3884,Z344,Z344⟩,(R u96 Z1223 96),(R u121 Z2102 121),(R Z2881 u64 64)⟩,⟨⟨(R Z564 u91 91),Z3969,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1533,Z2359,(R u57 Z3106 57)⟩,⟨⟨Z790,Z4047,Z790,Z790⟩,Z1798,Z2541,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z429,Z3913,Z429,Z429⟩,(R u28 Z1304 28),Z2188,(R u57 Z2921 57)⟩,⟨⟨Z621,Z3991,Z621,Z621⟩,(R u27 Z1572 27),Z2389,(R Z3180 u64 64)⟩,⟨⟨(R u96 Z819 96),Z4095,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1824,(R Z2593 u122 122),Z3467⟩⟩,⟨⟨⟨Z157,Z3825,Z157,Z157⟩,(R u85 Z1112 85),Z2025,Z2796⟩,⟨⟨Z486,Z3932,Z486,Z486⟩,(R u28 (R u27 Z1397 27) 28),Z2229,(R u121 Z2942 121)⟩,⟨⟨Z680,Z4009,Z680,Z680⟩,(R u128 (R u96 Z1652 96) 128),Z2421,(R Z3236 u64 64)⟩,⟨⟨Z901,Z4112,Z901,Z901⟩,(R Z1865 u108 108),Z2649,Z3563⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3862,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u85 Z1171 85),Z2051,Z2832⟩,⟨⟨(R u27 Z520 27),Z3951,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u85 Z1490 85),(R u101 Z2310 101),(R u57 Z3011 57)⟩,⟨⟨Z749,Z4028,Z749,Z749⟩,(R u106 Z1749 106),Z2453,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z969,Z4138,Z969,Z969⟩,(R u101 (R Z1904 u69 69) 101),Z2665,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u92 92),Z4160,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u37 Z1960 37),Z2691⟩,⟨⟨Z353,Z3896,Z353,Z353⟩,Z1235,(R u106 Z2161 106),(R u128 Z2899 128)⟩,⟨⟨(R u28 Z577 28),Z3974,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u96 Z1540 96),(R u106 Z2367 106),(R u57 Z3118 57)⟩,⟨⟨Z805,Z4080,Z805,Z805⟩,Z1808,Z2564,Z3337⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3780,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z2764⟩,⟨⟨(R u65 Z441 65),Z3917,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1336 u92 92) u122 122),Z2194,(R u57 Z2925 57)⟩,⟨⟨Z647,Z3997,Z647,Z647⟩,(R u96 Z1588 96),Z2394,(R Z3184 u64 64)⟩,⟨⟨Z825,Z4099,Z825,Z825⟩,Z1842,Z2618,Z3496⟩⟩,⟨⟨⟨Z162,Z3829,Z162,Z162⟩,(R u21 Z1133 21),Z2029,Z2803⟩,⟨⟨(R u106 Z492 106),Z3936,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u28 (R u27 Z1404 27) 28),Z2233,(R u57 Z2947 57)⟩,⟨⟨Z694,Z4013,Z694,Z694⟩,(R u37 (R u1 Z1672 1) 37),Z2427,(R u128 Z3242 128)⟩,⟨⟨Z922,Z4126,Z922,Z922⟩,(R Z1869 u108 108),Z2653,Z3570⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,Z1192,Z2056,Z2841⟩,⟨⟨(R u27 Z529 27),Z3955,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1506,(R u101 Z2320 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z771,Z4032,Z771,Z771⟩,(R Z1761 u66 66),(R Z2459 u64 64),(R u128 Z3307 128)⟩,⟨⟨(R Z988 u91 91),Z4143,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u37 Z1908 37),Z2675,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1060 85),Z4164,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1970 37),Z2696⟩,⟨⟨Z399,Z3900,Z399,Z399⟩,(R u121 Z1271 121),(R (R u106 Z2168 106) u122 122),Z2908⟩,⟨⟨Z593,Z3979,Z593,Z593⟩,Z1544,(R u106 Z2374 106),(R u121 Z3143 121)⟩,⟨⟨(R u96 Z809 96),Z4086,(R u96 Z809 96),(R u96 Z809 96)⟩,Z1813,Z2577,Z3403⟩⟩,⟨⟨⟨Z139,Z3786,Z139,Z139⟩,(R u85 Z1103 85),Z2011,Z2768⟩,⟨⟨(R u65 Z449 65),Z3921,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1340 u92 92) u122 122),Z2215,(R u57 Z2929 57)⟩,⟨⟨(R Z665 u69 69),Z4001,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1605 u91 91),Z2408,(R u128 Z3200 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4104,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1847,Z2641,Z3519⟩⟩,⟨⟨⟨Z174,Z3835,Z174,Z174⟩,(R u21 Z1144 21),Z2042,Z2813⟩,⟨⟨(R u106 Z501 106),Z3940,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u28 Z1414 28),Z2243,(R u57 Z2953 57)⟩,⟨⟨Z717,Z4017,Z717,Z717⟩,(R u101 (R u65 Z1698 65) 101),Z2431,(R u128 Z3291 128)⟩,⟨⟨(R Z932 u66 66),Z4130,(R Z932 u66 66),(R Z932 u66 66)⟩,(R u101 Z1890 101),Z2657,Z3583⟩⟩,⟨⟨⟨Z308,Z3876,Z308,Z308⟩,(R Z1203 u32 32),Z2062,Z2852⟩,⟨⟨Z542,Z3959,Z542,Z542⟩,Z1518,Z2333,(R u121 Z3036 121)⟩,⟨⟨Z775,Z4038,Z775,Z775⟩,Z1773,(R u128 Z2475 128),(R u128 Z3311 128)⟩,⟨⟨Z995,Z4147,Z995,Z995⟩,(R u101 Z1932 101),Z2679,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),Z1983,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z403,Z3906,Z403,Z403⟩,Z1293,Z2172,(R u57 Z2917 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3983,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u27 Z1566 27),Z2385,Z3158⟩,⟨⟨Z814,Z4090,Z814,Z814⟩,Z1819,(R Z2588 u122 122),Z3439⟩⟩,⟨⟨⟨Z151,Z3810,Z151,Z151⟩,(R u85 Z1108 85),Z2020,Z2777⟩,⟨⟨Z460,Z3927,Z460,Z460⟩,(R u27 Z1352 27),(R Z2220 u108 108),(R u121 Z2938 121)⟩,⟨⟨(R Z670 u69 69),Z4005,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u128 (R u96 Z1642 96) 128),Z2414,(R Z3232 u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4108,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1854,Z2645,Z3525⟩⟩,⟨⟨⟨Z184,Z3858,Z184,Z184⟩,(R u85 Z1167 85),Z2046,Z2824⟩,⟨⟨(R u27 Z515 27),Z3944,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u21 Z1452 21),(R u37 Z2285 37),(R u57 Z3001 57)⟩,⟨⟨Z723,Z4024,Z723,Z723⟩,Z1724,Z2437,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u27 Z954 27),Z4134,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1895 101),Z2661,Z3620⟩⟩,⟨⟨⟨Z334,Z3880,Z334,Z334⟩,(R u96 Z1216 96),(R u57 Z2080 57),Z2859⟩,⟨⟨Z551,Z3963,Z551,Z551⟩,(R u96 Z1527 96),Z2345,(R Z3073 u64 64)⟩,⟨⟨Z781,Z4043,Z781,Z781⟩,Z1787,(R u57 Z2490 57),Z3321⟩,⟨⟨Z1016,Z4152,Z1016,Z1016⟩,(R u101 Z1936 101),Z2683,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u92 92),Z4157,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1941 101),Z2688⟩,⟨⟨Z346,Z3885,Z346,Z346⟩,(R u96 Z1225 96),(R u121 Z2106 121),(R Z2883 u64 64)⟩,⟨⟨Z565,Z3971,Z565,Z565⟩,(R u96 Z1537 96),(R u106 Z2361 106),(R u57 Z3111 57)⟩,⟨⟨Z792,Z4048,Z792,Z792⟩,Z1799,Z2560,Z3329⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3775,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u101 Z1995 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3914,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1313,Z2191,(R u57 Z2922 57)⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,(R u96 Z1582 96),Z2390,(R Z3181 u64 64)⟩,⟨⟨(R u96 Z820 96),Z4096,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1828,Z2594,Z3488⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,Z1129,Z2026,Z2797⟩,⟨⟨Z488,Z3933,Z488,Z488⟩,(R u28 (R u27 Z1398 27) 28),Z2230,(R u121 Z2943 121)⟩,⟨⟨Z681,Z4010,Z681,Z681⟩,(R u96 (R Z1653 u92 92) 96),Z2424,Z3237⟩,⟨⟨Z903,Z4113,Z903,Z903⟩,(R Z1866 u108 108),Z2650,Z3564⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3863,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1180,Z2052,Z2837⟩,⟨⟨Z521,Z3952,Z521,Z521⟩,(R u85 Z1493 85),(R u101 Z2311 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z762,Z4029,Z762,Z762⟩,Z1750,(R Z2456 u64 64),(R u128 Z3304 128)⟩,⟨⟨Z972,Z4139,Z972,Z972⟩,Z1905,Z2666,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u92 92),Z4161,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 Z1961 37),Z2692⟩,⟨⟨Z370,Z3897,Z370,Z370⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z2901⟩,⟨⟨(R u28 Z582 28),Z3976,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u96 Z1541 96),(R u106 Z2368 106),(R u121 Z3132 121)⟩,⟨⟨(R u96 Z806 96),Z4083,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1809,Z2565,Z3339⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3782,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u101 Z1999 101),Z2765⟩,⟨⟨(R u65 Z443 65),Z3918,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1337 u92 92) u122 122),Z2195,(R u57 Z2926 57)⟩,⟨⟨Z648,Z3998,Z648,Z648⟩,(R u96 Z1589 96),Z2399,(R u128 Z3188 128)⟩,⟨⟨Z830,Z4100,Z830,Z830⟩,Z1843,Z2619,Z3500⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,(R u21 Z1140 21),Z2030,Z2806⟩,⟨⟨(R u106 Z495 106),Z3937,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u28 Z1408 28),Z2240,(R u57 Z2948 57)⟩,⟨⟨Z697,Z4014,Z697,Z697⟩,(R u37 (R u1 Z1677 1) 37),Z2428,(R u128 Z3245 128)⟩,⟨⟨Z924,Z4127,Z924,Z924⟩,(R Z1870 u108 108),Z2654,Z3572⟩⟩,⟨⟨⟨Z288,Z3873,Z288,Z288⟩,Z1195,Z2058,Z2849⟩,⟨⟨(R u27 Z531 27),Z3956,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1507,Z2325,(R u121 Z3026 121)⟩,⟨⟨Z772,Z4033,Z772,Z772⟩,Z1765,(R Z2460 u64 64),(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z989,Z4144,Z989,Z989⟩,(R u37 Z1910 37),Z2676,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1061 85),Z4165,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1971 37),Z2698⟩,⟨⟨Z400,Z3901,Z400,Z400⟩,(R u121 Z1280 121),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z2914 57)⟩,⟨⟨(R Z612 u92 92),Z3980,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1545,Z2379,(R u121 Z3144 121)⟩,⟨⟨Z810,Z4087,Z810,Z810⟩,Z1814,Z2579,Z3412⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,(R u85 Z1104 85),Z2016,Z2770⟩,⟨⟨(R u65 Z450 65),Z3922,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 (R u27 Z1346 27) 28),(R Z2217 u108 108),(R u121 Z2935 121)⟩,⟨⟨(R Z666 u69 69),Z4002,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1635 96),Z2409,(R Z3209 u122 122)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4105,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1848,Z2642,Z3521⟩⟩,⟨⟨⟨Z175,Z3837,Z175,Z175⟩,(R u85 Z1156 85),Z2043,Z2814⟩,⟨⟨(R u106 Z504 106),Z3941,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R u28 Z1420 28) u32 32),Z2276,(R u57 Z2955 57)⟩,⟨⟨Z718,Z4020,Z718,Z718⟩,(R u101 (R u65 Z1703 65) 101),Z2432,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R Z934 u66 66),Z4131,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u101 Z1891 101),Z2658,Z3587⟩⟩,⟨⟨⟨Z309,Z3877,Z309,Z309⟩,(R u96 Z1213 96),Z2063,Z2854⟩,⟨⟨Z543,Z3960,Z543,Z543⟩,Z1519,Z2339,(R u121 Z3037 121)⟩,⟨⟨Z777,Z4040,Z777,Z777⟩,Z1774,(R u128 Z2477 128),Z3317⟩,⟨⟨(R u28 Z1000 28),Z4149,(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u101 Z1933 101),Z2680,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z404,Z3908,Z404,Z404⟩,(R u28 Z1299 28),Z2175,(R u57 Z2918 57)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3984,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1569,Z2386,Z3167⟩,⟨⟨(R u96 Z815 96),Z4092,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1821,(R Z2589 u122 122),Z3446⟩⟩,⟨⟨⟨Z152,Z3820,Z152,Z152⟩,(R u85 Z1109 85),Z2021,Z2790⟩,⟨⟨Z470,Z3928,Z470,Z470⟩,(R u27 Z1358 27),(R Z2221 u108 108),(R u121 Z2939 121)⟩,⟨⟨Z671,Z4006,Z671,Z671⟩,(R u96 Z1646 96),Z2415,(R Z3233 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4109,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1856,Z2646,Z3545⟩⟩,⟨⟨⟨Z185,Z3859,Z185,Z185⟩,(R u85 Z1168 85),Z2047,Z2826⟩,⟨⟨Z516,Z3947,Z516,Z516⟩,(R u85 Z1475 85),Z2299,(R u57 Z3002 57)⟩,⟨⟨Z724,Z4025,Z724,Z724⟩,Z1728,Z2439,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u27 Z956 27),Z4135,(R u27 Z956 27),(R u27 Z956 27)⟩,(R u101 Z1896 101),Z2662,Z3632⟩⟩,⟨⟨⟨Z335,Z3881,Z335,Z335⟩,(R u96 Z1217 96),(R u121 (R u106 Z2093 106) 121),Z2860⟩,⟨⟨Z556,Z3964,Z556,Z556⟩,(R u96 Z1529 96),Z2349,(R u128 Z3083 128)⟩,⟨⟨Z784,Z4044,Z784,Z784⟩,Z1788,Z2511,Z3322⟩,⟨⟨Z1018,Z4153,Z1018,Z1018⟩,(R u101 Z1937 101),Z2684,Z3680⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
