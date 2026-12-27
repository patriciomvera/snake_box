import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2742942 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12752142502) (lf 108203214782563847118569510) (lf 3375461)) (node (lf 7674566190327676371080) (lf 56630687883271) (lf 1135037413527748780) (lf 109962437656616)) (node (lf 14966579355) (lf 132506252353743) (lf 8523800679) (lf 14966579355)) (node (lf 1433773) (lf 16980353229) (lf 3162371) (lf 1433773))) (node (node (lf 13221798021) (lf 33538661785629) (lf 57731273269289) (lf 3482023)) (node (lf 99516339658901) (lf 936859236700815496) (lf 140203907735727) (lf 123158724870216)) (node (lf 123705863938201) (lf 14161584277) (lf 17114833147) (lf 123705863938201)) (node (lf 4228259887) (lf 52232641437727) (lf 3326235) (lf 4228259887))) (node (node (lf 40133852274697) (lf 69823216705567) (lf 132506789404841) (lf 3441021)) (node (lf 14429708435) (lf 14027432077) (lf 9445818464107210014928) (lf 136354743648356)) (node (lf 125905692565637) (lf 122060220809414) (lf 139104127525053) (lf 125905692565637)) (node (lf 62125695672337) (lf 12986944727638820388896) (lf 3211583) (lf 62125695672337))) (node (node (lf 110512261177481) (lf 1459208065542299652) (lf 1941613) (lf 123155503644696)) (node (lf 102815008792731) (lf 13893165199) (lf 2056419) (lf 102815008792731)) (node (lf 127005338427527) (lf 16846135515) (lf 1153061709118423230) (lf 127005338427527)) (node (lf 1532083) (lf 107598678076773038304280644) (lf 3293515) (lf 1532083)))) (node (node (node (lf 9798992004) (lf 8120508441) (lf 1044962122311188646) (lf 3359079)) (node (lf 7674638256168252833928) (lf 127007486173319) (lf 62129856897071) (lf 123157382692916)) (node (lf 18144022470681) (lf 132506252353741) (lf 13872496543863466164312) (lf 18144022470681)) (node (lf 3288703013) (lf 1826911) (lf 3293443) (lf 3288703013))) (node (node (lf 1122439) (lf 11658617006051033448476) (lf 66527500738633) (lf 3375481)) (node (lf 12147957909) (lf 181425459019852) (lf 131407143362735) (lf 136352864600136)) (node (lf 55528894308389) (lf 120960373522580) (lf 17114816699) (lf 55528894308389)) (node (lf 7449600047) (lf 140202699612319) (lf 3309863) (lf 7449600047))) (node (node (lf 92918464454791) (lf 1432213954964602910) (lf 136905372803301) (lf 3383707)) (node (lf 1761439) (lf 6376005711) (lf 9445818464106941382832) (lf 139654083887216)) (node (lf 1026919682362613892) (lf 66526426882121) (lf 1139548160517701820) (lf 1026919682362613892)) (node (lf 132503030849681) (lf 141302345474257) (lf 3350935) (lf 132503030849681))) (node (node (lf 42333143965709) (lf 15369576645) (lf 68727060930637) (lf 136349643374616)) (node (lf 33537319477275) (lf 53331750412361) (lf 1859763) (lf 33537319477275)) (node (lf 3288670247) (lf 53332555816989) (lf 141304359002353) (lf 3288670247)) (node (lf 3557187605) (lf 128108474425509) (lf 3408215) (lf 3557187605)))) (node (node (node (lf 4630683653) (lf 12819341499) (lf 62129454243941) (lf 3506535)) (node (lf 1220629) (lf 1035945575865442438) (lf 69826438291503) (lf 1835104)) (node (lf 53328528793625) (lf 8855446076609906966728) (lf 2040040) (lf 53328528793625)) (node (lf 11879686309) (lf 53332690001999) (lf 3514795) (lf 11879686309))) (node (node (lf 13355835527) (lf 103915996946589) (lf 66528037642281) (lf 3473785)) (node (lf 12147925125) (lf 14631420108) (lf 1974385) (lf 131955757547606)) (node (lf 99517413531813) (lf 52232775721031) (lf 14020088513050675347548) (lf 99517413531813)) (node (lf 16040468655) (lf 8265145767599913156766) (lf 3195179) (lf 16040468655))) (node (node (lf 84122371432581) (lf 12819226783) (lf 136904835899561) (lf 3506559)) (node (lf 10330573015638421438472) (lf 7449731087) (lf 1007735) (lf 10330573015638421438472)) (node (lf 56627600613383) (lf 53332287234073) (lf 14093884496544902529086) (lf 56627600613383)) (node (lf 1080961229026328744) (lf 1153045214564941984) (lf 3342661) (lf 1080961229026328744))) (node (node (lf 112710479126669) (lf 13758931077) (lf 139104396091621) (lf 1277980)) (node (lf 103914654638229) (lf 62128917192781) (lf 8121131109) (lf 103914654638229)) (node (lf 792726454291169416) (lf 68725987057693) (lf 141304358904033) (lf 792726454291169416)) (node (lf 103915996881045) (lf 1062977070778040484) (lf 3440987) (lf 103915996881045)))) (node (node (node (lf 11074117765) (lf 1548349) (lf 66528037642343) (lf 3375473)) (node (lf 10268876947) (lf 99135754527523827993837576) (lf 140203907735783) (lf 2031736)) (node (lf 88521357631641) (lf 1761491) (lf 8389615707) (lf 88521357631641)) (node (lf 15906218149) (lf 69825498701855) (lf 3375385) (lf 15906218149))) (node (node (lf 1122313) (lf 851282596235411612) (lf 128108608659657) (lf 3219847)) (node (lf 1253511) (lf 7315497029) (lf 13577312605488510992432) (lf 136354475212896)) (node (lf 125906229469349) (lf 12618104419557713788998) (lf 14020088509751603462204) (lf 125906229469349)) (node (lf 8781505959783715618958) (lf 12986944728738600517712) (lf 3375413) (lf 8781505959783715618958))) (node (node (lf 110511187370117) (lf 1144019321196232862) (lf 132506789159081) (lf 98966247473176)) (node (lf 17044376608787) (lf 16040730831) (lf 1007699) (lf 17044376608787)) (node (lf 11342766215) (lf 6241869907) (lf 141304358985919) (lf 11342766215)) (node (lf 3959840787) (lf 15504023779) (lf 3457353) (lf 3959840787))) (node (node (lf 113810124972175) (lf 47834058006599) (lf 139104127590573) (lf 117658348077086)) (node (lf 8117288054694580748428) (lf 62128917192721) (lf 7852564533) (lf 8117288054694580748428)) (node (lf 1044931881915957384) (lf 14832853149) (lf 141303956250849) (lf 1044931881915957384)) (node (lf 846776247694688404) (lf 1892455) (lf 3440993) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 3557105689) (lf 131407277777063) (lf 3391845)) (node (lf 7674638247921714299016) (lf 127007486189767) (lf 1957999) (lf 125355600674856)) (node (lf 14966579343) (lf 132505178595473) (lf 8523800663) (lf 14966579343)) (node (lf 1532077) (lf 14832738461) (lf 3187075) (lf 1532077))) (node (node (lf 7231862348606289805445) (lf 68723570810925) (lf 66528037642341) (lf 3359091)) (node (lf 10537345173) (lf 1044945627757707400) (lf 132507191861423) (lf 125357748158536)) (node (lf 123705863905425) (lf 14765670596) (lf 16980599003) (lf 123705863905425)) (node (lf 7449485359) (lf 69825364418591) (lf 3522845) (lf 7449485359))) (node (node (lf 40134926016521) (lf 69823216607263) (lf 136904835915977) (lf 3473789)) (node (lf 1761427) (lf 14832738501) (lf 9445818464107210014896) (lf 139653278580836)) (node (lf 125906229436549) (lf 53332287348809) (lf 1153060609606910172) (lf 125906229436549)) (node (lf 62125695639569) (lf 141302345490653) (lf 3277119) (lf 62125695639569))) (node (node (lf 110512261243017) (lf 1459221259950268420) (lf 68727060930661) (lf 125354526933016)) (node (lf 120407194837147) (lf 16040845519) (lf 2056403) (lf 120407194837147)) (node (lf 15503515783) (lf 9224371956933029675162) (lf 1153061708313116862) (lf 15503515783)) (node (lf 1466515) (lf 107598678076773038304280612) (lf 3342667) (lf 1466515)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 1071984270166769830) (lf 3408231)) (node (lf 10109185075051814354963) (lf 963883583378350214) (lf 69826572574799) (lf 131953475846196)) (node (lf 18144022470673) (lf 132505178579089) (lf 17181909224) (lf 18144022470673)) (node (lf 4094042157) (lf 53332690034775) (lf 3326211) (lf 4094042157))) (node (node (lf 11208302727) (lf 103916399665309) (lf 66527500738601) (lf 3408249)) (node (lf 99516339626117) (lf 1695949) (lf 140203773255855) (lf 138551887888456)) (node (lf 55528088969221) (lf 14765555860) (lf 1144052860663316666) (lf 55528088969221)) (node (lf 11879702695) (lf 140202699579599) (lf 3375401) (lf 11879702695))) (node (node (lf 92919001325703) (lf 12819325087) (lf 132506789388489) (lf 3408255)) (node (lf 1761415) (lf 7449747535) (lf 9445818463007429755056) (lf 138555109113976)) (node (lf 1026919682631049348) (lf 48934106505241) (lf 1153060608667254972) (lf 1026919682631049348)) (node (lf 97318390276241) (lf 123709890896033) (lf 3547567) (lf 97318390276241))) (node (node (lf 86321394720901) (lf 13490495621) (lf 68727060930605) (lf 138548666662936)) (node (lf 85837127663781805736280084) (lf 62127843434569) (lf 1728691) (lf 85837127663781805736280084)) (node (lf 2751782921) (lf 68725718605853) (lf 141304359002337) (lf 2751782921)) (node (lf 4094074901) (lf 130307766132933) (lf 3424599) (lf 4094074901)))) (node (node (node (lf 10000343173) (lf 12685107379) (lf 66527500755045) (lf 3211631)) (node (lf 29139004465171) (lf 1646665) (lf 13503521126143398363182) (lf 1867876)) (node (lf 53328528793617) (lf 1728595) (lf 17181909224) (lf 53328528793617)) (node (lf 12685025453) (lf 69825498701911) (lf 3547567) (lf 12685025453))) (node (node (lf 1368199) (lf 139100905971885) (lf 62129453998121) (lf 3506553)) (node (lf 1253523) (lf 6241787981) (lf 62129856946257) (lf 136353804124246)) (node (lf 95119098552453) (lf 103367511432038939215151174) (lf 14020088513050675347516) (lf 95119098552453)) (node (lf 11745419407) (lf 9371954918371161129118) (lf 3244331) (lf 11745419407))) (node (node (lf 92918464454789) (lf 17114325167) (lf 128108474212521) (lf 3539327)) (node (lf 10805780629) (lf 100949364644900102929432590) (lf 974947) (lf 10805780629)) (node (lf 1324083581899038726) (lf 66526963769369) (lf 14093884496544902398014) (lf 1324083581899038726)) (node (lf 1080961229026328720) (lf 1153045214564843680) (lf 3375433) (lf 1080961229026328720))) (node (node (lf 87420906365063) (lf 15369543813) (lf 139104396091597) (lf 136349911810076)) (node (lf 121506840682637) (lf 62128917192777) (lf 8121131061) (lf 121506840682637)) (node (lf 1044931881915957412) (lf 68725718491165) (lf 141304224751857) (lf 1044931881915957412)) (node (lf 103366241173668) (lf 1044961022799544484) (lf 3318163) (lf 103366241173668)))) (node (node (node (lf 13221601413) (lf 33539064504349) (lf 62129454243913) (lf 3408241)) (node (lf 10537312403) (lf 99135754527527676485877768) (lf 132507192058063) (lf 2064508)) (node (lf 88521357631633) (lf 1794259) (lf 8389615675) (lf 88521357631633)) (node (lf 15906349229) (lf 69825364451415) (lf 3473689) (lf 15906349229))) (node (node (lf 40133852209159) (lf 1135011022429913260) (lf 128108608659625) (lf 3375485)) (node (lf 14429659271) (lf 5167947789) (lf 13577312605488242360368) (lf 138553498501216)) (node (lf 125905424130181) (lf 12618104422856315822150) (lf 141304224653533) (lf 125905424130181)) (node (lf 1450033) (lf 12986944728738600517664) (lf 3473717) (lf 1450033))) (node (node (lf 110512261111941) (lf 1613893) (lf 136904835670185) (lf 1245208)) (node (lf 32437673631771) (lf 14027448463) (lf 1007667) (lf 32437673631771)) (node (lf 15503532199) (lf 8255152219) (lf 141304358756543) (lf 15503532199)) (node (lf 1482931) (lf 15436906723) (lf 3490121) (lf 1482931))) (node (node (lf 113811198828687) (lf 56630687899719) (lf 1135039063399366828) (lf 136350046027806)) (node (lf 8117414157133615890572) (lf 123709085573321) (lf 8523817079) (lf 8117414157133615890572)) (node (lf 1044931881915941000) (lf 15101305037) (lf 1157564759124410592) (lf 1044931881915941000)) (node (lf 103366241058964) (lf 108203214782563847118798918) (lf 3473761) (lf 103366241058964))))) (node (node (node (node (lf 1204357) (lf 8120606761) (lf 128108608413863) (lf 3424613)) (node (lf 7674638256168252850316) (lf 113812943986823) (lf 69826572574823) (lf 131952670539816)) (node (lf 8191210140627843104910) (lf 123709085556937) (lf 7986798679) (lf 8191210140627843104910)) (node (lf 1532079) (lf 16980353181) (lf 3227907) (lf 1532079))) (node (node (lf 4765048839) (lf 68723570810909) (lf 62129454227529) (lf 3391859)) (node (lf 99516071190661) (lf 1044949476249747592) (lf 140203773452495) (lf 126457259802696)) (node (lf 1008894837821505680) (lf 14765670548) (lf 16980598971) (lf 1008894837821505680)) (node (lf 4228243495) (lf 140202833862875) (lf 3227943) (lf 4228243495))) (node (node (lf 40134926082057) (lf 1432179320012783646) (lf 136904835915945) (lf 3539325)) (node (lf 1302663) (lf 15906480325) (lf 8892402629997261095088) (lf 131956831289446)) (node (lf 810742502202318980) (lf 66526963769431) (lf 1153060609606910140) (lf 810742502202318980)) (node (lf 97318524493969) (lf 123710025212065) (lf 3309887) (lf 97318524493969))) (node (node (lf 7379454317793297612932) (lf 13758963909) (lf 62129722662989) (lf 126454038577176)) (node (lf 981886983952621714) (lf 8781650092566125265038) (lf 2056371) (lf 981886983952621714)) (node (lf 1035923583082487942) (lf 1810525) (lf 1148555359906676926) (lf 1035923583082487942)) (node (lf 1482805) (lf 107598678058756990325784612) (lf 3359055) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 8254906427) (lf 1071983720075411622) (lf 3424615)) (node (lf 1220755) (lf 1035941177416278150) (lf 69826572574767) (lf 1638472)) (node (lf 53328528793629) (lf 132506252353737) (lf 17181909224) (lf 53328528793629)) (node (lf 4094009381) (lf 69825498701915) (lf 3350935) (lf 4094009381))) (node (node (lf 13355786375) (lf 139100906021045) (lf 57731139051561) (lf 3424633)) (node (lf 10537312389) (lf 1794253) (lf 1080995317645164718) (lf 139651399532616)) (node (lf 55528894341157) (lf 1761367) (lf 2072701) (lf 55528894341157)) (node (lf 12819243183) (lf 140202699579551) (lf 3408169) (lf 12819243183))) (node (node (lf 110511187370119) (lf 17114325179) (lf 132506789388457) (lf 3441023)) (node (lf 963857191877623942) (lf 7449731143) (lf 1007733) (lf 139654620758136)) (node (lf 1368103) (lf 66526426882073) (lf 2089087) (lf 1368103)) (node (lf 132503030833321) (lf 141302345474209) (lf 3178821) (lf 132503030833321))) (node (node (lf 95117487743109) (lf 125907571875973) (lf 68726792429645) (lf 139648178307096)) (node (lf 85837127663781805736230924) (lf 62128917192783) (lf 137454121795762) (lf 85837127663781805736230924)) (node (lf 7046832169) (lf 68725987057741) (lf 141304358969585) (lf 7046832169)) (node (lf 3557072917) (lf 128108474179749) (lf 3473751) (lf 3557072917)))) (node (node (node (lf 11074084997) (lf 12685107355) (lf 57731273498697) (lf 3285391)) (node (lf 15944596496389) (lf 44535120453701) (lf 13503584177088541343790) (lf 1884262)) (node (lf 53328528777241) (lf 6107619411) (lf 2056315) (lf 53328528777241)) (node (lf 15906250925) (lf 53332690001951) (lf 3383707) (lf 15906250925))) (node (node (lf 1630343) (lf 139100905971869) (lf 66527500509225) (lf 3539321)) (node (lf 10671562887) (lf 7315529805) (lf 62129722499121) (lf 139652339056726)) (node (lf 125905692598437) (lf 12617996333166656897094) (lf 14020088513050675216444) (lf 125905692598437)) (node (lf 16040452263) (lf 9371950412022486253726) (lf 3309867) (lf 16040452263))) (node (node (lf 110510650499205) (lf 17114325151) (lf 136905372803273) (lf 1179664)) (node (lf 10805780617) (lf 14027448519) (lf 974931) (lf 10805780617)) (node (lf 11745435815) (lf 66526426767385) (lf 14093884496544365527102) (lf 11745435815)) (node (lf 3959857203) (lf 1153045214430625952) (lf 3408201) (lf 3959857203))) (node (node (lf 113809185431687) (lf 1026932878649892996) (lf 139104396091565) (lf 1294366)) (node (lf 121508719763613) (lf 53331750363153) (lf 8389566565) (lf 121508719763613)) (node (lf 8560081976655523119240) (lf 15101305051) (lf 141304224751841) (lf 8560081976655523119240)) (node (lf 103366241173652) (lf 1062975421309026468) (lf 3375457) (lf 103366241173652)))) (node (node (node (lf 11074183301) (lf 68723570860085) (lf 62129454243881) (lf 3441009)) (node (lf 12147925139) (lf 99135754527527676485861384) (lf 132507192058031) (lf 2080894)) (node (lf 123705863954585) (lf 1728659) (lf 8523833435) (lf 123705863954585)) (node (lf 15906218125) (lf 52232909938719) (lf 3490073) (lf 15906218125))) (node (node (lf 40133852209157) (lf 1135011022429847708) (lf 136905372803303) (lf 3391869)) (node (lf 1761433) (lf 14832771277) (lf 13577312604388730732592) (lf 126459138850916)) (node (lf 99517413499013) (lf 12618104422856248672326) (lf 141304224653501) (lf 99517413499013)) (node (lf 62125695688745) (lf 12986944728738600452128) (lf 3440955) (lf 62125695688745))) (node (node (lf 92919001391241) (lf 55530505183301) (lf 8855486620552901755048) (lf 109961363914776)) (node (lf 50029859676187) (lf 14966972615) (lf 811091) (lf 50029859676187)) (node (lf 127004935774343) (lf 104576584825608357357961242) (lf 1153061709118554334) (lf 127004935774343)) (node (lf 12550840499) (lf 1876069) (lf 3195211) (lf 12550840499))) (node (node (lf 927837191354310790) (lf 47833655336967) (lf 1080994217999302828) (lf 139648580960286)) (node (lf 1302559) (lf 132505178595529) (lf 8121147495) (lf 1302559)) (node (lf 483375) (lf 16980386013) (lf 1157564759124345056) (lf 483375)) (node (lf 1564851) (lf 108203214782563847118798886) (lf 3490145) (lf 1564851))))) (node (node (node (node (lf 1204359) (lf 8120606745) (lf 1071984270166999206) (lf 3457381)) (node (lf 7674638256168252850312) (lf 127007083520135) (lf 62129856897103) (lf 1474612)) (node (lf 1318945) (lf 132505178579145) (lf 2039929) (lf 1318945)) (node (lf 12483674284) (lf 9298167940976811278492) (lf 3252619) (lf 12483674284))) (node (node (lf 9597689991) (lf 68723570745373) (lf 62129454227497) (lf 3252619)) (node (lf 10268876933) (lf 1044949476249731208) (lf 140203773452463) (lf 131954818023496)) (node (lf 1351717) (lf 14094467220) (lf 17114816731) (lf 1351717)) (node (lf 7449468967) (lf 140202833862863) (lf 3260711) (lf 7449468967))) (node (node (lf 84122371432583) (lf 1432213954964701214) (lf 128108608430249) (lf 3359103)) (node (lf 14429708423) (lf 8707854109071898083468) (lf 9445818464107209818288) (lf 136355548954736)) (node (lf 1026915284316102788) (lf 53332287348761) (lf 1153060609606779068) (lf 1026915284316102788)) (node (lf 132503030849705) (lf 123710025113761) (lf 3326271) (lf 132503030849705))) (node (node (lf 24740957921293) (lf 125907840344261) (lf 62129722662957) (lf 131951596797976)) (node (lf 1286173) (lf 1712209) (lf 1859795) (lf 1286173)) (node (lf 1384489) (lf 68725987057755) (lf 141304359002361) (lf 1384489)) (node (lf 3557187621) (lf 107598678076773038304034852) (lf 3359063) (lf 3557187621)))) (node (node (node (lf 4630618117) (lf 94905178124558541550665754) (lf 1908841) (lf 3457383)) (node (lf 1728659) (lf 1035945575462789254) (lf 69826438291535) (lf 1753174)) (node (lf 18144022437905) (lf 132505178546321) (lf 2097401) (lf 18144022437905)) (node (lf 7315365933) (lf 53332690034719) (lf 3416479) (lf 7315365933))) (node (node (lf 1171591) (lf 139100906021021) (lf 66528037642313) (lf 3449251)) (node (lf 12147990677) (lf 1794255) (lf 1144046262788145326) (lf 126458199326806)) (node (lf 55528894275589) (lf 48934106587207) (lf 68726792364093) (lf 55528894275589)) (node (lf 11879702671) (lf 140202699514015) (lf 3162411) (lf 11879702671))) (node (node (lf 110512261111943) (lf 140200551866527) (lf 136904835899593) (lf 3473791)) (node (lf 1253401) (lf 5302181903) (lf 958547) (lf 1253401)) (node (lf 56628003282983) (lf 66526963769417) (lf 14093884496544902529118) (lf 56628003282983)) (node (lf 132503030800529) (lf 1153045214564942032) (lf 3227973) (lf 132503030800529))) (node (node (lf 95118293082253) (lf 15369609413) (lf 68726792429613) (lf 98966515908636)) (node (lf 121506572230797) (lf 53331750395977) (lf 8389599349) (lf 121506572230797)) (node (lf 89464347790445215167578120) (lf 53332555702301) (lf 141304358969569) (lf 89464347790445215167578120)) (node (lf 93091568025196665124454420) (lf 1062977070778040516) (lf 3490135) (lf 93091568025196665124454420)))) (node (node (node (lf 13221568645) (lf 16845873339) (lf 57731273498665) (lf 3342703)) (node (lf 99516071190675) (lf 99135754527527676485877828) (lf 13503584176538181550126) (lf 1966192)) (node (lf 53328528744465) (lf 5839151123) (lf 8523849851) (lf 53328528744465)) (node (lf 12684992677) (lf 53332689936415) (lf 3358995) (lf 12684992677))) (node (node (lf 13356032135) (lf 139100905906333) (lf 136904835916005) (lf 3187075)) (node (lf 1302681) (lf 6241755205) (lf 13577312605488510992464) (lf 125359358771296)) (node (lf 99517145063557) (lf 12618104422856315822162) (lf 14020088513050138345532) (lf 99517145063557)) (node (lf 16040583343) (lf 1843297) (lf 3326251) (lf 16040583343))) (node (node (lf 92919001325701) (lf 140200551768223) (lf 136905372803241) (lf 86871619387416)) (node (lf 87971199090824) (lf 14966989007) (lf 1007715) (lf 87971199090824)) (node (lf 127005338443943) (lf 6376104027) (lf 14093884494345342271550) (lf 127005338443943)) (node (lf 3557187603) (lf 6913040483) (lf 3424585) (lf 3557187603))) (node (node (lf 96217938927759) (lf 1630279) (lf 139104127590605) (lf 109961766567966)) (node (lf 103914386137229) (lf 62127843385361) (lf 8389566517) (lf 103914386137229)) (node (lf 1044928033423917192) (lf 16980353243) (lf 141304224686305) (lf 1044928033423917192)) (node (lf 99517749035156) (lf 1062977070777794724) (lf 3408225) (lf 99517749035156)))) (node (node (node (lf 13221666949) (lf 68723570860061) (lf 66527500755017) (lf 3457393)) (node (lf 86321931657349) (lf 1044949476249747652) (lf 140203907735759) (lf 117661166649416)) (node (lf 88521223381137) (lf 14832787605) (lf 8523833403) (lf 88521223381137)) (node (lf 3288719399) (lf 69825364418639) (lf 3522841) (lf 3288719399))) (node (node (lf 40134925950981) (lf 1564735) (lf 132506789404873) (lf 3416479)) (node (lf 1302675) (lf 15906513101) (lf 141303419347121) (lf 131956697071716)) (node (lf 125906229502117) (lf 14430134471) (lf 141304224522429) (lf 125906229502117)) (node (lf 62125695688721) (lf 12986944728738332016672) (lf 3178813) (lf 62125695688721))) (node (node (lf 110511187435657) (lf 55530236715013) (lf 9150634525732254580904) (lf 117657945423896)) (node (lf 10404368998033204142098) (lf 16040714439) (lf 111830139851395718072385586) (lf 10404368998033204142098)) (node (lf 15503581351) (lf 14967087323) (lf 1153061709118554302) (lf 15503581351)) (node (lf 12148170899) (lf 59930162274341) (lf 3244363) (lf 12148170899))) (node (node (lf 6493974569610265067656) (lf 56630687948871) (lf 1135039063399170220) (lf 1376296)) (node (lf 14966595743) (lf 114912858284177) (lf 8121147479) (lf 14966595743)) (node (lf 163831125229612) (lf 15101304989) (lf 1157563659344281824) (lf 163831125229612)) (node (lf 1564839) (lf 108203214755541699262988326) (lf 3514795) (lf 1564839))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b3e13d83430665 0x1a3c368c3450d21 0x11c02880088da7 0x1b5628b8552808f) (w 0x1b5e26a84d90aa5 0x1b6602680590011 0x186c301c63f0c05 0x109c0e184bd07ce)) (q (w 0x135419a46db8252 0xe541a383358676 0x13561d583408677 0x174c36ec6490bcd) (w 0x9ec2108299066a 0x1b7e31f863c8533 0xeec29886e18bee 0x1b9627484068dc7))) (q (q (w 0x9d2373c4e30ab9 0xc8c1928471003e 0x1ba618d85230a86 0x3e407d821501c9) (w 0x1bae36e859881cb 0x1bb61d383a50561 0x1bbe2a184e30649 0x22378c5210a85)) (q (w 0x191a379c097014a 0x1bde31d86f58c92 0x1be6058826b064d 0x1b7c30d46fb89c6) (w 0x169a37ec4b70a62 0x15d434845a78c2a 0xfea37fc69b0c2b 0x1924314470187ae)))) (q (q (q (w 0x2a419247038c8e 0x1a742b3869a8e0b 0x1a4c23886f08e0f 0x1c2634d869d0d2e) (w 0x17d2385c5210a8d 0xefc323870d8c92 0x165431184de8e1f 0x188e22185108b2b)) (q (w 0x1c4634a868d0d32 0x17b2389c7070d31 0x1a4a38ac60f0c42 0x1c5e33f869908a2) (w 0x179a38cc45307dd 0x1c3619985e78e1a 0x17f238dc15b0811 0x13642a745fd8bfe))) (q (q (w 0x194238fc3330e3b 0x99419145918b22 0x1c8e29085448e43 0x18ea385c56b0e15) (w 0x2a433747258c92 0x1c9e18683d48cdf 0x1862394c5730d35 0x116c288472b8c92)) (q (w 0x1cb631f861a88b7 0xefa345c0a90d15 0x17cc2f0472f8bea 0x16d60bf82a90b6a) (w 0x1cc604e81df03e9 0x1c7a399c09d0011 0x16da167c2cf05a2 0xc92168c17f0b1a))))) (q (q (q (q (w 0xdc0bb45b78632 0x1c7e28186cc806f 0x19ba39ac525030d 0xe14192466f8146) (w 0x1ce60ed81f48e6f 0x7d239dc253030d 0x9340c3473d846a 0x1d0609086908e7f)) (q (w 0x18223a1c62f0c59 0x1cac32347458c92 0x5740bc472b8aa2 0xb0c1584747888e) (w 0xf4c1ea82dd06be 0x11d40e684ca87a7 0x1cf60ed873c8e93 0x1d2e05c80b30011))) (q (q (w 0x1cca3a6c62f0c81 0x1014288474f8162 0x1d4e1b885348ea3 0x35a3aac63f0b59) (w 0x9a41f94757813e 0x193431785ea8eb3 0x175a3aec3330eb7 0x1d7e2fc85d78c5e)) (q (w 0x1d8e1df87618536 0x16123b2c5210ab9 0x1d9e00085b30c4e 0x1da61168233030d) (w 0x14d23b5c4610a65 0x14d22c7c58f0c7a 0x1dbe1e0876d8dc2 0x177a09ec13d03ed)))) (q (q (q (w 0x135c1f147718c4e 0x1dd60ed81f68ee7 0x61a3bbc47707dd 0x162a117c22f046e) (w 0x784276458b8b1a 0x16362ff85ee83c3 0xeea2f7c6e10781 0xbcc1e0470d8e1a)) (q (w 0x1db63b683ba8ef3 0x1dee26481950981 0x12023bec5e70775 0x176a260c4c10ef6) (w 0x164c2cf45db8bfe 0x161c2c280008b27 0x132415f84808b0b 0xae429844818986))) (q (q (w 0x167e0ed81f28b0f 0xa6a2ffc157030d 0x1dee02282f30866 0x167a3b3c76702fd) (w 0x1d7c1e0477f827e 0x16ce2d9817e8f03 0x1afa3c1c4d707c1 0x177c1544785885a)) (q (w 0x8c411581868bbf 0x187a3c3c6710457 0x1e2e2fd87898c42 0xd8a3c6c3c1097a) (w 0x1e3e29383a901c6 0x7d23c8c6030ba9 0x65c0fa4793803a 0x176631085d88f2b)))))) (q (q (q (q (q (w 0x11e41f8459b8b36 0x1e6608a86708f2f 0x16062c185810001 0x157a2c1c1150775) (w 0x9cc1f9479b8a42 0x1e7e01080088f3b 0x1e8619a85e7077d 0x78e18e81e309d9)) (q (w 0x2023d1c15b0cfd 0xb0418847a580a2 0x35a3d3c08700fe 0x118c29847a9820e) (w 0xcac1b285308f57 0x11ac11185328f5b 0x1ec62f383b88f5f 0x8ea3d2c06b0f49))) (q (q (w 0x18c06b423b842a 0x1ed611286708f67 0xcaa3dbc1970479 0xc6419347b984b6) (w 0x12e411f872a8f77 0x76c28b84630402 0x1a4c34a84850a02 0x1a5c34e86870d36)) (q (w 0x113c22a86150ade 0xedc288850f081e 0x1a1a3dec2030e57 0xe8c19a47bf8406) (w 0x8f23e0c34b04f6 0x1f0e2cf87750156 0x32c06180090286 0x94433a87c10d1e)))) (q (q (q (w 0x167a3e2c181030a 0x96400482110286 0x1f1e06580c90186 0xce43e4c4dd07f5) (w 0x1a3c1a5827b0f97 0x118c34987c50f8e 0x18642f5860d0972 0x191c32686490c5e)) (q (w 0x145c28084850aa2 0x15e434d869d0d2e 0x108428786150ade 0x80411f86950d1a) (w 0x1ef41db87bf03b6 0x1f3624284ba8f7b 0xc9a375c6eb01a1 0x167a3e7c1f70042))) (q (q (w 0x1f460ed87938f26 0x16d23e9c4850a9d 0x1a6206dc0db01ba 0x193206ec2090f7a) (w 0x1fc32a47bd8c5e 0x1a1a087c107021e 0x164436a47d583b6 0x1854068869b0b3a)) (q (w 0x1c4428780450696 0x43c2c8c503076e 0xbc01480910746 0x3f4196808d019a) (w 0x15e4286402f819e 0x7422cec43d021f 0x7460d682590306 0x60e0c0818304b1))))) (q (q (q (q (w 0x10dc12cc3d90811 0x19c408485908faf 0x60c0a3859f01ee 0x1a1c2ce81d1005e) (w 0x33400187d50402 0x33c0b38091011a 0x153407e832d07f2 0x1dd4343402f8746)) (q (w 0x1400180cc81ef 0x51c0cb873883a3 0x3da0a4c1d10292 0x33c19681490406) (w 0x824101802f02ce 0x802017c0fd0fae 0xbc11f85918faa 0x1cec34e402f8406))) (q (q (w 0x1644343859f0422 0x1cee06781d1028e 0x60c3ecc56f0a1d 0xbc39d80fd0b22) (w 0x1f5c101816701fa 0x80c2c8402f865a 0x61c3a7813c8b23 0x92c12886870012)) (q (w 0x164405f80c503fa 0xbe101802f0cea 0x14cc0fec74d0c09 0x167c108823c8b23) (w 0x1eea055c01d0156 0x1eee07b873b8042 0x30c00481830156 0x18542b780cb0192)))) (q (q (q (w 0x1a3c0ed850f0402 0x2ae10183b70d0e 0x82406e8699005e 0x1a5417387cc81bb) (w 0x1f3620784430542 0x5bc3e680450d19 0x18f431f85ad0c36 0x1a4c27a84630a66)) (q (w 0x49c0a18021002a 0x1f4410c874f01ee 0x145c01980c30012 0x103c34d869d0d2e) (w 0x144430a856f0af2 0xedc343868f0a1e 0x1a6406e814d0406 0x82434c45ad8412))) (q (q (w 0x1f5e019874e8f9b 0x37434381db03ea 0x1c9430447db8406 0xf5c23183fd0a66) (w 0x1f7622785108e4b 0x14cc0b787550c79 0x3dc27a8463024e 0x1c443a78693008a)) (q (w 0x8241fc8163086e 0x1a1c288840f029a 0x13d439247118406 0x49c3eb87748e4b) (w 0x182432485ab02de 0x1a34022827b0802 0x12143928693089e 0x145c28187110d2a))))))) (q (q (q (q (q (q (w 0x103c34d869d0d2e 0x144430a856f0af2 0x1a1c3ed82190a1e 0x80c1db85ad0f9a) (w 0x34206ec0dd029a 0x12ba2cdc29b0b36 0x12442da45ad85be 0x9440c3448f891e)) (q (w 0x7d40a48211032e 0x804067874f01ee 0x65e196868703b6 0x10dc248c3d9080d) (w 0xa4c14582df032e 0x82434c8203006a 0x188c346832d02ce 0x1a6405582090d32))) (q (q (w 0x1a643a880ab8412 0x18720cbc0dd0412 0x183425c86098c5e 0x534349840108c6) (w 0x103c34a872b089e 0x241f487c28c3b 0x14ac19f80c309da 0xd40b28181030a)) (q (w 0x1d6c3e2433f83b6 0x8fc3e3855107d3 0x1174157833f0402 0x1874346828f051a) (w 0x1a5c28b8501090a 0x15bc2bc869b0d3a 0x1a5428785110c2a 0x1a1c0ed8035032e)))) (q (q (q (w 0x82406e82770d32 0x3760b383b70406 0xe8c0cbc0b70ce9 0xcf2147c64d0a9e) (w 0x1a3413d83fb09ba 0x12e42318693089e 0x153c32386490c32 0x183405b86750746)) (q (w 0x1a6c28b840f0bd6 0x121428083b70c2a 0x15bc34e85790d2e 0xcfc317828e867f) (w 0xedc30a869b0a2e 0x15e434b84850a02 0x1a3a147c56f0d3a 0x1a54147833f817a))) (q (q (w 0x1c92147c0dd0cb6 0x143a30ec517090a 0x540fb428f851e 0x1442323c0a501ae) (w 0x135c1fd428f851e 0x1c9605481f68e23 0x1832302c62f0c09 0x1884307472b8f7a)) (q (w 0x1d4602c87568c1f 0x12f23aac4630a65 0xbdc32a472d8e5a 0x2cc36c80470d1a) (w 0x1884303475781ae 0x1ef600b83268c0f 0x187c31086430f59 0x35c3ab8017097a))))) (q (q (q (q (w 0x1b6a30fc46309ee 0xf3432a82f70f72 0x1d2c053861f0246 0x188c346846309ee) (w 0x15bc34e85170d26 0xedc28786150d36 0x10dc288461f851e 0x7d410887b68c43)) (q (w 0xbdc396464383ee 0x48c29986550c7a 0x1d2c3e886470432 0x118c28b84430d1a) (w 0x1a7428881db09ea 0x18542b786870d36 0x109c1db850f0c3e 0x1884349859d0d2e))) (q (q (w 0x57c100428f851e 0x14d43a6862c8887 0x167627785170a12 0xcd430fc6dd0c51) (w 0x18f61a4827b0a12 0xc94195808f0f3d 0x1c0e38185088db7 0x1cb6284861f066d)) (q (w 0x1d3627d87030da9 0x102206ec0dd0cb5 0x2a41934757805a 0x1ede27481f28f5b) (w 0x7da3dcc4e903ed 0x162c00047c383be 0x3b403380da8b17 0x1afa033c10b01d6)))) (q (q (q (w 0x35a06dc4310856 0x9ec2004047808e 0x128424c816481d7 0x93410b855f0402) (w 0x1cfe129873e8803 0x7da3e2c1850479 0xdf436d47c78286 0x1f7e0da82008fb7)) (q (w 0x1f8629082530abe 0xd2434682830541 0xac4100859d02ca 0xdec1ba83650796) (w 0x8f40c282110db6 0xf2e10c84ff0a5a 0x841e587db0d35 0x10ac0b381f7027a))) (q (q (w 0x1a3c0ed87c70d26 0x1bb21e5c1db03ea 0x11ec1e383c5058e 0x93410b84010ac2) (w 0x1f840c342c7847a 0x6401082c7045a 0x1f1c0b381f7027a 0x4f60ed81f503b6)) (q (w 0x1a72163c3d707f9 0x48406a813d0796 0x2e4379874b017a 0x76c3a586470d32) (w 0xf163ca81f6827b 0x4f21e3c6090c59 0xf3436d413d8a1e 0x1d2c379864703ee)))))) (q (q (q (q (q (w 0x4f609e81db0172 0xf2e13d83d707fd 0xf2a1e6c75b066d 0x82432d43cb8a0a) (w 0xb9223dc13d0803 0x1014201814900f2 0xac40c28165086e 0xdd41e183c9047a)) (q (w 0xcc36d837f06f6 0x3dc28785750a22 0xcb40ed83c503ca 0x1a541f4868c85cb) (w 0xe8c310844f0daa 0x61c12886750292 0xb94100823f0422 0x1a74288832d0a06))) (q (q (w 0x143c2ba869b0ade 0xf1432d81e501ee 0x1cec004414983b6 0x52434780cb0186) (w 0xba0a4c1e501ee 0x183407540ab8156 0x1934227862f0d1a 0x121430e85510d26)) (q (w 0x80411f80ab0d2a 0x196c0ed85030fae 0x15d434d85170a22 0x52410c856f0d3a) (w 0x15e434b81c30caa 0x5a423d86990a1e 0x59c09e80dd02da 0x1a3c065874e8157)))) (q (q (q (w 0x19540b381490156 0x143c2bc86970386 0x4f406e847b0d32 0x18bc2f587c08157) (w 0x1b54227864d0d1a 0xe8c2818695028e 0x1a3c017823f0306 0x32c01a82010cea)) (q (w 0x2340048033018a 0x2ac3e881f503e6 0x15bc2ba869d0d36 0x76c0b3850f0a22) (w 0x11ec34c813d0cb6 0x76c3f08768805f 0x2c418c87ce8157 0x10fc15240dd83b6))) (q (q (w 0xd2c35440eb861a 0xce0198200827b 0xc920a4c62f0c19 0x13bc3a6416986fa) (w 0xbc102868682db 0xf0e13d833285cb 0x1a5a172c2e50d31 0xa3c1e4c6550386)) (q (w 0x11ee28782e487d3 0x48c23d857907d1 0xbc34343e985ca 0x1d2c0538046805f) (w 0x1a5c0e186550166 0xfa423d8579051e 0x80c32d404785ca 0xbe023802f051f))))) (q (q (q (q (w 0x3aa023c4ff0e3d 0x1dc42e740eb850e 0x13c3a342e58552 0x11ee08f87a487d3) (w 0x1b3a1e5c4150795 0x13ec2a9456f8a0a 0x17ae1a8877a8af3 0xb3a2cec4fb0b39)) (q (w 0x141431e42cf873e 0x62c480008c13 0x5fa045c5970115 0x16c40bf45898b5e) (w 0x83e2de820e82ff 0xaa22cbc5dd0551 0x178c15445af8bc2 0xb4e2f282d28553))) (q (q (w 0x137a1aec5f106b9 0x192404544df8c4a 0xb4e32482d28117 0x168a26fc63f09bd) (w 0x18dc2c445a38b96 0x5fe31c817e8b13 0x16922cbc6390b2d 0x189c2e745a58c4e)) (q (w 0x62f980008b63 0x171a2d7c5f30b5d 0x17242d045bd8b92 0x171e15686e88b43) (w 0x1822167c503059d 0x127c15845c9883e 0x11841fa45cb8dce 0xc9c1b284e70a72)))) (q (q (q (w 0x4a41f345cf8656 0x172c1d382b08bbb 0xc94377831b08e6 0x9ac00445cb86fa) (w 0xc94195831d0bc3 0x10ac35145e386fa 0x540a34435886a 0x1d522f2c1f7078a)) (q (w 0x66c2a345f189ea 0x138c304c47d0be7 0x1bbc192832b058a 0x6b40e9460d86fa) (w 0x5dc0c8814a83a7 0x18760ae844707d2 0x14a41e2823d03e9 0x4e43e1423d89ca))) (q (q (w 0xc3422c82a48a53 0xc5c13e85848c4b 0x2213ec337066a 0x4dc0fb45858172) (w 0x1b0a316c1db0c4f 0x1a8a317c6ad0852 0x1b1231bc423085e 0x150a31cc4130846)) (q (w 0xc041e746098c12 0xc74004463d874e 0xc8c16286088c7f 0xdf437885210c93) (w 0x75c06c808a8d87 0x14241e384bc8117 0xca206cc42f05ee 0xd443bc43c784b6)))))))) (q (q (q (q (q (q (q (w 0xf8c26b85308d9f 0x1b6e27a86030dbe 0xa72374c2f30539 0x66423e46f38f02) (w 0x151c0ca873488fb 0x5443b341958a96 0x14842b0471f829e 0x1cee23284b68e6b)) (q (w 0x10c621884270d81 0x9221c6c38d0775 0x151a0bec24702fa 0xda41c642478a4a) (w 0x195408d86708493 0x1d1e0108274871b 0x1c823a6c2850541 0x2c419247218702))) (q (q (w 0xf5c24283fa8eab 0x1d9e12085528eb7 0xf82064c0c90ce9 0x145c2f8477188c6) (w 0x8a62df82288ef3 0x68e0d081a30aa1 0x44130858b0ba1 0x19d41d6869c8aa3)) (q (w 0x16fe3038630875b 0x177a2e8c3d707c1 0x15a434b477b85d2 0x1e5634d869d0f03) (w 0x14ca3d2c0450535 0x13f416347838f06 0x1f3e30786308f87 0x8cc3ebc4750e45)))) (q (q (q (w 0x124e30b84928fb7 0x1f8624e815f080d 0xa723f1c5690fb5 0x158214ec3bf0ebe) (w 0x14842b487db0e7e 0x1d863b083c08ebf 0x15562ab84d10aa9 0xe0415845578e56)) (q (w 0xbf418382b08fb7 0xc9c16182748fcb 0x1404e87e7864a 0x167c3e881468fd3) (w 0x1e1621987848fd7 0xc420ccc1990b3d 0x146429847ed85aa 0x1fc604e83268fdf))) (q (q (w 0x14aa3f9c1b70959 0x145c2a7436186c2 0x130624f84c08a57 0xe0623983810de1) (w 0x7d23f5c0ab0fd5 0x1fa115c0af0456 0x6642a247f580e6 0x2ae29080ab0fd6)) (q (w 0x15b428541998ace 0x97423683e08a8b 0x184c24a47eb89ea 0xe5e1cb83be892b) (w 0x1422309c1550401 0xdd415847f78e86 0x17f431947f986f6 0x1ff613481468ff7))))) (q (q (q (q (w 0xefa3ffc269064d 0x35a400c11705ea 0x201602c8803814e 0x1bf624285170df9) (w 0x35a2bac5750a1d 0x150a403c059014a 0x107c28448098aee 0x20361be832a9017)) (q (w 0x1822407c4710a85 0xac3ab43eb87d6 0x1d5e053874a8057 0x204636e827b0669) (w 0xcda1dec6e10779 0x1b861dd85e78bce 0x1fee28487fb077d 0x1a1634184230d09))) (q (q (w 0x142215dc2bb01d9 0xbcc3fd4813885e 0x10f42884815885e 0x20662b9850e902f) (w 0x155240dc2f90979 0xd94370481d890a 0x208601480d6903f 0x14e23fec26b0ff9)) (q (w 0xf140a345ef8bde 0x209627785c89047 0x1432413c6dd066d 0x1b52414c56d0892) (w 0x6dc3ef482b8a06 0x1ff63fe832a8fbf 0xb4a019c1db0065 0x1b742458279059e)))) (q (q (q (w 0x1c541fd42cf8dea 0x1f4e28087d285a7 0x1dc61eb84f50ee1 0x7da416c2690645) (w 0x1d143e5482f8ffa 0x8c43bf47cb8dba 0xf5c20883e28463 0x3fc08080f88eff)) (q (w 0x4062df850881ff 0x7e191801f0649 0x158a2dfc1150781 0xc341e748318942) (w 0x2b4135832a9067 0x20de09c81fa906b 0x16da2a2c4550a89 0xb0c1934839870a))) (q (q (w 0x120c1fd42c3864a 0x20f618c83409077 0xd0618c80350681 0x1fce2ae87f30ac1) (w 0xcac275853f03e9 0x1cda41fc0a90f5a 0x41c1dd48418146 0xa8a422c3651087)) (q (w 0x9a41954847850e 0xc92425c0a91093 0xc743ff484d863a 0x21461ec83f2909f) (w 0xd8e1d2852706c5 0x158e16b82d90ac5 0x1552429c4450a21 0x1c404445558e1e)))))) (q (q (q (q (q (w 0x128c261430b8616 0x21560b3845e8947 0xa9a294c0970a51 0x4e43924857861a) (w 0x216e0ad817690b3 0x1f1a427c099109d 0x150a42ec0a703b6 0x217e29084710ad2)) (q (w 0x143a430c5670a1d 0x115428848638ada 0x219e2b9850c90cb 0xc8a3e7c7cf0a11) (w 0x15ac378486986fa 0xab41d9486b86fa 0x21660ed88588767 0x1dd2433c43d10cd))) (q (q (w 0x15415047758272 0xaac18084c080ab 0x6c425744c18ae2 0x4e40ee81f2895f) (w 0x55c0e3817890db 0xb7c016829082af 0x19c2437c29f054e 0x69c0a94871846a)) (q (w 0x1c6a1ffc3fb07fe 0x4041f0471b87b2 0x7da080c4f108c6 0xac2439c1db015e) (w 0x1b1243ac2fb060a 0x1e6a43bc41f085e 0x8440c348798e7e 0x21ee2a385430336)))) (q (q (q (w 0x1d4e28b82250ea5 0xcd238dc43b0e35 0x1c5613d83cb0e2a 0x21f620582770669) (w 0xf8a43fc2f30ec1 0x15f4287488188c6 0x10f6288843d0afb 0x189a441c3650b39)) (q (w 0x76c39246278162 0x221e0d68172910b 0x1242444c1db0c4d 0x1c7419b449182be) (w 0x222e27581f68e3b 0xff2446c4990f35 0x114428845578aae 0x145c1c9854e911f))) (q (q (w 0x57414384089123 0x225616b83d49127 0x2232395c72b0fa5 0x15c431e488d8ad2) (w 0x1f0e20987c28c7b 0x171a0abc44102ad 0x24c04545c786ee 0x1d6e208875a8117)) (q (w 0x8f22eec4f90bb9 0xd44400423d8a42 0x1d4e27b87529003 0x172a384c7950e11) (w 0xc30e45cb8ae2 0x1b0e2b586c28c3b 0x4023e5c5050f95 0x13d43c141018846))))) (q (q (q (q (w 0x20561a788148f07 0x1c72167c39f059d 0xf14417471d8a06 0x1d6e280875a905f) (w 0x22423f4c31d0fd1 0x13c30e48918a06 0xb3e17582ce8c3b 0xf92175c5010aad)) (q (w 0x155e1eb812909f2 0x16c62ef85b104c1 0x9ec1a583170671 0xfb413a48978a0a) (w 0x118c2f743ed8042 0x9ec1fd489985e6 0xf1a44dc3d707f7 0x1b7419982970626))) (q (q (w 0xf1e31985db0c52 0x152a44ec52109d9 0x5da44fc4750466 0xce2450c04b02b2) (w 0xf8219cc50504f6 0x1374267825d08ca 0x22963a783249147 0x208e05488230e49)) (q (w 0x1ad61cc83950d69 0x1ad433c83930cf9 0x1afc21486a68cf3 0x13d444c467d8c6e) (w 0x1dce3b985f08d6b 0xf42396c3450e59 0x69c25d43d1912a 0x1c3c3e9419f833e)))) (q (q (q (w 0xae423385b48e1f 0x15215cc3e507c6 0xe6c2a7405584d6 0xe8c38e48958a3a) (w 0x229e1ce83369133 0xace1df82b30775 0x16d2454c35f0761 0x9741f048ab85d2)) (q (w 0x10ec20348ad8b6a 0xbaa457c3d902b6 0xbae1eb84850822 0x22c62d985a502a5) (w 0x1fda2c5c58b0551 0x150a3fbc5f9099e 0x17fc20544e589ca 0x153c16484b69167))) (q (q (w 0x1e2431486f50916 0x61411c42c98c62 0x29c195448b8302 0x4c15048b584d6) (w 0xca2009c26b0656 0xe8c19b48b78162 0xb414548b98a06 0x22ee04680d6805b)) (q (w 0x16d245ec1db09d9 0x145c29848bf88d6 0x137e18b84de9183 0x19fa461c27307e9) (w 0x76c41148c5805e 0x231e18c801e9047 0xf8a464c0350521 0x185a0c6c18d031e))))))) (q (q (q (q (q (q (w 0x12242da461785a2 0x233628b85329197 0x61ff80010b51 0xffe0fa84eb0649) (w 0xa5a2d4c3930771 0x1f4a3c8c3e10f22 0xfea3aec5010eba 0x1d7432684dd0292)) (q (w 0x9ec24285010fa6 0xc6018828c919f 0x13dc1eb81291101 0x20961c98824851b) (w 0x14ce28d821d0a65 0x1f4a440c0350515 0xdc42c148d18a2e 0x1f4c26b83fc8b07))) (q (q (w 0x63c25e48d3890a 0x235e17983b891ab 0x1cf21adc35b0b29 0x196c34d86710142) (w 0x1cf628f87668143 0x154a050c0a10d0d 0x1a423b3c51f0416 0x15ac34848d98aee)) (q (w 0x13841f748db8d3a 0x237e0cb865a91bb 0x8a20a2c4790289 0x116442b42298b12) (w 0x11340b948e180c6 0x239612b818691c7 0x1892428c43b10a1 0x118c1f3462580c6)))) (q (q (q (w 0x214609c885087cf 0x1fa309c73f0c25 0x7340c3407780ee 0x46433a48e7838e) (w 0x23a609086708233 0x167a475c71b0d29 0x92c0c348ed8272 0xb7c2ae424b84a2)) (q (w 0xec2477c29105ba 0xec639a879b05c6 0x47c1df82f90ca9 0xebc15848f1820e) (w 0x1dd435b43a98752 0x116426446b78d12 0x73426148f3861a 0x80247ac4410932))) (q (q (w 0x2fc00444e989d2 0x18b631688f7818a 0x25e04b80a50b09 0x5c40bc844d0295) (w 0x1c6c2d688ae91f3 0x123624684b88b5b 0x203c226847111b9 0x54c2d285de91bb)) (q (w 0x23ee129887a8b4b 0x8a247ec78b0975 0x8a60d4818f831e 0x23fe0fa87690c85) (w 0x1634307865111a5 0x4d43cb49018bda 0x240e2bb880e826b 0xfc2388c4850e21))))) (q (q (q (q (w 0x61a482c471089a 0x116401b47978f2e 0x1e5a01bc0630c4a 0x6ac3b4886d0f6e) (w 0x5ee09c817702f6 0x1e5e17984630f21 0x12e20d1c1a30919 0x4c40c341898312)) (q (w 0x12360fa81fb03ba 0x22fa25cc1110dc1 0xe5425c46e188d2 0x12ae25585648973) (w 0x15c3dbc04b0011 0x14a6294844d02f6 0xa42436c3d91209 0x22fe15182a705aa))) (q (q (w 0xa2a482c27b0eb5 0xd400444a5894a 0x242617082a0920f 0x15be17987b10add) (w 0x2382169c4d705a5 0xf4e186862507a6 0x162a071c0e301f1 0x216a2c5c28104fe)) (q (w 0xb4c19947b1888e 0x140c242827b0eba 0x12dc3c583be85a7 0x1e2e28188268ebb) (w 0x14842af82e30e69 0x157e101867e85c7 0x182442dc5230561 0xfee28283fa91c3)))) (q (q (q (w 0xfca24dc49b0815 0xfca0a2c3ef028a 0x19fa136c26d0286 0x36c34243f3840a) (w 0x56c06a817881b7 0x1a1609c886c81ab 0x21b63a286f511a5 0x19e076806900cd)) (q (w 0x1a635f84190d79 0x802141c2830935 0x126e47382130422 0x1dda35fc47511e9) (w 0x12a4203426784ce 0x149415881870bfe 0x11d40c347778a46 0x138429287e10a96))) (q (q (w 0x6ac261454b8a8e 0x8dc25088788987 0x6d4261422f845e 0x8de12788e4836b) (w 0x138429287e1030d 0x12b6256879a849f 0x12b2261c2bf0c11 0x14141e144ad85c6)) (q (w 0x1f8610882388787 0x1242261c4c30a85 0x121c4654491894e 0xa0e21f8282894f) (w 0x225220bc4170aad 0x109445145578a06 0x228e27d852a912b 0x229a460c4ef1181)))))) (q (q (q (q (q (w 0x141444d48a7862a 0x204e27788129137 0xa323d7c4f70f5d 0x13d41f3428d8822) (w 0x1eae27a87aa87cf 0x2402117c569045d 0x140443648cb8a02 0x1cb627f872c90db)) (q (w 0x15ba467c41b119d 0x106c169456f8686 0x12e61a384b885a7 0x1d023bbc4e10eed) (w 0x25c31648d391e2 0x2bc1c283fe812f 0x105444d4235846a 0x226e3b4854887ff))) (q (q (w 0x10ce21984210d89 0x22bc38d82df1101 0x239602682a48d8b 0x12aa24bc617092d) (w 0x1d2a12bc3af04ae 0x1da424644ab90ba 0x185e21a8680891b 0x1a063f1873f1119)) (q (w 0x10d430b84290d05 0x185e1438008886b 0x15a444686bf0e7d 0x1afe1c988268d07) (w 0x123603181570919 0x91e3b48247030d 0x12740ab802d1165 0x18e4034402d830a)))) (q (q (q (w 0x55e0db85ac80d3 0x91c0aa88870401 0x4e41fb853d0a82 0x616476823303b6) (w 0xfde35384190d49 0x1d640a2801d1019 0x14f61ec843904d2 0x1cda2d6c8fd077d)) (q (w 0x19fa31cc09b063a 0x1efe32d87378f7e 0xcaa413c49d0991 0x17cc378401d803a) (w 0x57c0c345f38a42 0xf6421c8758910f 0x11dc13783f49167 0x23d61bb87da91e3))) (q (q (w 0x1c720d6c1ad030d 0x102c36e86f50906 0x1e841df82770bea 0x214c34c48fd8726) (w 0x81c34347bf8f7e 0xf6409d879c9203 0x1efe48087be9217 0x13642a7848310f9)) (q (w 0x1bd436e83930d7e 0x55e0ab88ae8a9f 0xe6c18a851d06b9 0xc5444a85de86bb) (w 0xb3c28ec33704fa 0x2022167c6dd0726 0x177e239872109c6 0x103235fc7bf0cb5))))) (q (q (q (q (w 0x9dc241823f09d2 0xcdc19a871d0dae 0x4f2274c6dd0dea 0x9bc158413d869a) (w 0x1b5e103869884df 0x1c76281815b0a9d 0x18742f147bf8882 0xe8c27448099092)) (q (w 0x1a9c21386a290fb 0x85411c46a38f0a 0x6c00b8080842b 0x9243bd478584ea) (w 0x16d23bdc2b3077e 0x2dc072489586de 0xe8c33a401b8036 0x18dc284490d8d3a))) (q (q (w 0x1a6434b84cd1012 0x18a432888db0aa6 0x55c36e858d0c1a 0xc4c1008337047e) (w 0x24343ab816909d6 0xdf4462815b016e 0x11e34880470d7e 0xf442e383090561)) (q (w 0xdf41e9860d87aa 0x126c06a43d38aee 0x11040ad83d30a96 0x183206ac57706fa) (w 0xf4e2bb837d0e4e 0x11c35f80d51189 0xb461688492808f 0x21a2249c0470d21)))) (q (q (q (w 0x15d4348449b84ea 0xc8a249c4930a97 0x131a306c3770636 0x96c2e8463785ae) (w 0x64c31b480988c2 0x21ec39f87650a82 0x148415883b1093e 0x23e404c87b68763)) (q (w 0x80231bc01f064a 0x21a619387b789d6 0x84c44e48f98f3e 0x217c2f983db0472) (w 0x122c1d883770636 0xe040f2832d045e 0x81c32d42138d06 0xedc10983f2845f))) (q (q (w 0x127c43c42138d2e 0x151c23a83770562 0xe0429082130e46 0x64c26342138d2e) (w 0x1c5211cc2d708ea 0x9ba1bbc201029a 0x9be40788dd0a46 0x1bc430482c50655)) (q (w 0x96c2ee43b18a42 0x17761a486a088eb 0x127c43c82390ec9 0x20bc3a381f68473) (w 0x1bbc40684eb08e6 0xf92304c37d02d2 0x4ae216812b04be 0x4d447384a3030d))))))))) (q (q (q (q (q (q (q (q (w 0x113423884e10a4a 0xd341a4865c87cb 0x1bbc23982b0885b 0xc241e7444d8b8e) (w 0x34c2264471876a 0x1cd2251c37d07a6 0x17cc39f82b1074a 0xe961be866d0702)) (q (w 0x52c06a88a10521 0x116431288b50e92 0xcb41d284a3061a 0x128e48083a586fa) (w 0x11361be80a90899 0x4742e384710561 0xcb4117837d07a6 0x22238c6870a9a))) (q (q (w 0xc6c1928099006e 0x47445a83b50296 0x52e480865a806f 0x11644198749006e) (w 0xcb4238830d0e4e 0x5c2238c54d06fa 0x2740f880090052 0x22240aa82750652)) (q (w 0x1386062800883e3 0x148c18d81f10a8d 0x227c12381c7055a 0x1f7c26341f186fa) (w 0xac4239830909ca 0x227c12381c703e2 0x1a720f8c37d08e2 0x9d2184c37d0c7a)))) (q (q (q (w 0x2a440684eb0c4e 0x18da239c37d0e0a 0x122c0aa854709c6 0x126a263c181038e) (w 0xdda24dc37d003e 0x126c27184eb10f6 0x243406a8695098e 0xdf41e9811d0242)) (q (w 0x1a4c34683490a9a 0x35618482ab0296 0xfea137c3e504dd 0xc2624183c309ba) (w 0xf0e1be80a90761 0xd8c38288410429 0x8561be870b0636 0x158c37387050fc1))) (q (q (w 0xf441e7812105b2 0xa242064363874e 0xfda0b0c4a902c2 0x34c1ea428990ee) (w 0xdf429084c30762 0xf4617d83ce874f 0x1a92182c305079d 0xf3e21986a7083a)) (q (w 0x1a5c346841b0d29 0x1f8424584ac87cb 0xdf438585f301e2 0x91e44f824681e3) (w 0x1a1a1fbc3450bb9 0x9f21fdc3f30156 0x434411877b0016 0x14b406780a10cea))))) (q (q (q (q (w 0x1a1c20085fd0726 0x18a431986dd0d1a 0x1a7433f842b0a12 0xfdc1fd83f309e2) (w 0x2dc20043f789fe 0xfde34883f70cfe 0x1a4a1b7c36f0781 0xfcc34343f787ee)) (q (w 0x1284454824687f7 0x1cfc43c83a905c6 0x1a741c087e30ebe 0x208a1d4c32d07f6) (w 0x21144034433916a 0x1a1c32d88230866 0xea41c983f30412 0x10ac28486330bfa))) (q (q (w 0xfdc27f84f10cfe 0xea636886910d26 0xfde34384ab0cb5 0x13fc1dd87f70e19) (w 0x8241fb4433868a 0xea41fbc3f30cfe 0x122e054832a8753 0x2ae34380ab0d39)) (q (w 0x122c1b2884301ad 0x179431980210bfa 0x208c05485090e4a 0x1a4c32d84f103b6) (w 0x824055839307f6 0xd1427f83f30cfe 0x1a1a055c3a901b6 0x17c15343a990e2)))) (q (q (q (w 0x1f4c106824480bf 0x13643c5420d903a 0x1364169449b8fa6 0xfdc05542d3919e) (w 0x5860b082b08157 0x126a055c0ab0d21 0x169c2e143f78dea 0xa040d2820d02a6)) (q (w 0x1d6c3e1881d1132 0xbc41b74153890a 0xfc12f86e8834b 0x121c13f8700807f) (w 0x212c45a8144841b 0xc4c396414584d2 0x8429f848a86df 0x2a4392882303ea))) (q (q (w 0x2ac1f9868703b6 0x19fc104865b076e 0x122c25583fa8917 0xfee33f82090cb6) (w 0x1a52245c4850aad 0x126e1a287bf0b92 0x22254c69309e2 0x2e445d84ad814e)) (q (w 0x131e34680630f66 0x1a34272c8b50e95 0x147613c851c8a47 0x1c222b1c8590d0d) (w 0xa9a2d3c4b10936 0x170e134806308a6 0x1a722e3c4f10d25 0x1a5c34a849b0d06)))))) (q (q (q (q (q (w 0x171c28486291022 0x205427f834507f6 0xcda24dc4ff0b8e 0x1b743a18509099e) (w 0x1a7219bc5f50bf2 0x12a405087950426 0x18a4067852d0962 0xd141fd85c70a12)) (q (w 0x126c08680fd09fe 0xe1428e83c68143 0x28c3a5800b05e6 0x28434986970ce2) (w 0x18ac301849b021a 0x171c28486290dba 0x2860cb84ff068a 0x18a421983650b4d))) (q (q (w 0x13cc34a850904f6 0x14b429486870d8a 0xfec1a284ff065a 0x84e05083dd0526) (w 0x1a5c40a84f30ac5 0x2841fd84ff0426 0xea441b86868427 0x19c21d4c10d0cde)) (q (w 0xf7429685a7070a 0x13cc2848629021a 0xfec05082130752 0x10ce34b84ff068a) (w 0xf1c13b827b11d5 0xbcc33883850146 0xea427985090866 0xfec1a284ff021a)))) (q (q (q (w 0x2860cb80a10426 0x17f41dd83650a45 0x13fc2e385090c66 0x1e82109c0a1068a) (w 0x114c17382a304ee 0x18c10985c304d2 0x2841fd83450d1a 0x84c08384c68427)) (q (w 0x1252050c3fb0142 0xffc1e58597034e 0xa5c0068262834f 0xe540cb42138536) (w 0x139c13340a18142 0x286050865a84c7 0x22720bdc45302f5 0x1da21b7c4f106de))) (q (q (w 0x8ce0ed82330c26 0x133426783cd0af1 0x13c428443a98a12 0x1cca1e6c629078f) (w 0x81c0504433818a 0xf6c44e44958d0e 0x7d44768547063e 0x14843c081db0466)) (q (w 0xf6c1b78692863f 0xfec0ed823311da 0x3421b7c3f9092a 0x5e42c58039012a) (w 0x164c36e8459066a 0x18d4314868d062e 0x13fc28485c90e5a 0x4e44714039868a))))) (q (q (q (q (w 0x55401c84f10d26 0x256116876911ce 0x65429284bf0a91 0x56401c81c711ce) (w 0x274349800909e2 0x92404a873911da 0x2224050869d0ce2 0xacc1fd8495046a)) (q (w 0x1a5c1a283bb06ca 0xe61a284ff066e 0x18a40bd85c70a11 0x1a3432a83f700c2) (w 0xefc17982f90d3a 0xdbc01c834509fe 0x1a72030c49507f6 0xe403085f507ee))) (q (q (w 0x18b201cc36f068a 0x19d444480618866 0x5ee2298758812b 0xe404ac3950129) (w 0x1a5a01cc3fb092a 0xea20cac31f0d02 0x1a7411f84e90c52 0x65434a815b0402)) (q (w 0xfec01c834509fe 0x8020cac49503b6 0x1a543d181310e7e 0x76c0b382330b3e) (w 0xc5e01c8694845b 0x55c27483cd0d25 0xc5c0ad82010d3a 0x13fc0ca84b1045a)))) (q (q (q (w 0x76c1fd8039068a 0x12541fd8095092a 0x125411a87988073 0xa8a01cc0a10072) (w 0x18c42782690c2e 0x2a424640959216 0x199420c86668143 0x1a54209869282af)) (q (w 0x1a4c214868c832b 0xac41318720845b 0x170c30682a305aa 0x55c131c26900c6) (w 0x55e20780690512 0x1a32144c1950071 0x98c18bc695083e 0xe420783fb0512))) (q (q (w 0x9a40c2814a866f 0xfec19b8289062e 0x1f6a0a5c039081e 0x243cf88b50c1a) (w 0x28414187b10c3a 0x56c059822d00c6 0x91c0e388268143 0xc7404e8324830b)) (q (w 0x226a144c3e9019a 0x93c14481c7097e 0x76c10086830306 0xd940c288f702b6) (w 0x17d434682e70776 0xe4c38e842911fa 0x196c34e8693022a 0x1afc44482350ce2))))))) (q (q (q (q (q (q (w 0x103c1a2832d0142 0x52c341815b0072 0x1d2c35f40a187f6 0x52c050890b0d0a) (w 0x28601c840f07f6 0x56e34b84230d25 0x1afa050c0a10072 0x25645980950272)) (q (w 0x22bc38d82df1102 0xe4207814b0142 0xed201cc32d07f6 0x172c18d88e5050a) (w 0x2a4382811d0bc6 0xdf44198727061a 0xdf42ef40a18aee 0x52e01c8690823b))) (q (q (w 0x60e1b182150561 0x21ac38585f308ee 0x23140a5421586fa 0x130c07883d4849f) (w 0x14842b583b10786 0xc6c3c740f186fa 0x85610a865a8513 0x236406a84710749)) (q (w 0xaac22643378072 0xe446c833708e6 0xb743768036866f 0x20cc31280a10e92) (w 0xcdc22c830d023a 0x23641be832d07a6 0x93c32d80378072 0x1f3c48240a18296)))) (q (q (q (w 0x1a34278869d0692 0x13fc34b869301e2 0x2860a580a100d2 0x52c050837d09c9) (w 0x11c425140a18cb6 0x35601c88d901aa 0x19d403d82510371 0xc7c34e87c103e2)) (q (w 0x53406a8247038e 0x1a341ff83cb0906 0xe446c84b1049e 0x1d1436e814b06fa) (w 0xd340ca85090c52 0x13fc34984f10142 0x132c404886e80f7 0x1a1c12381c711e6))) (q (q (w 0x1ec22c830d040e 0x13c4284862b0c06 0x52c1be8693032a 0xe427f832d11b2) (w 0x1ee050834d049e 0x1a1a06ac1e51201 0xdf438580d50466 0x238206ac0390d22)) (q (w 0xe2434683d1060a 0x35434e8153120a 0x1a441be869702ce 0x1bd43a286dd0072) (w 0x1a4c27885090c52 0x1692078c4ff069a 0x47625b819f08ca 0x4c10380610d0d))))) (q (q (q (q (w 0xa0433a811d05ce 0x22642ab868d04ee 0x1214482875b058e 0x1e2410680f111b6) (w 0x18c436e87450dea 0xdf427885090c52 0x1a434886970d26 0x13fc050834d00f6)) (q (w 0x4e12781670072 0x1bd43ad83311039 0x225c00040618e8a 0x9bc481400184f6) (w 0x85434e406986fa 0xe446d814b00f7 0x3c622982628143 0xdf4385856b0305))) (q (q (w 0x476435847908ee 0x1a2050c0a10025 0x2dc486415391b2 0x18a42a6869707ee) (w 0x1a320c1c4ff0a12 0x3c40c181f18692 0xe4127801302a6 0x52c05084f30cb6)) (q (w 0x1a62bb80688143 0x54e242827b0f95 0x1a435082630cc1 0x55e2078157083e) (w 0x198434480a90d6d 0x4c0ab80a107ba 0x1ea0c1c039049e 0x1a1a03dc03911b6)))) (q (q (q (w 0xd24169890d012e 0x1ec2a686970d1a 0x1a401c81570142 0x93c00980f10306) (w 0x20b4273817a80f7 0xe8c0628656812f 0x8cc004866d05a6 0x1dd444488ed013a)) (q (w 0x4e404b842d0cba 0x1a403d86670cb2 0x55c050818306fa 0x1ee009824f0072) (w 0x1a1c34e823311d9 0x93c009807b040e 0x27427086748143 0xb4c3ba88890746))) (q (q (w 0x1a41a686970d0e 0x25a034c2070296 0x1a4343868d0272 0x52c1be82070142) (w 0x1a54127801300f6 0x1a62b583a68027 0x1fa440682710b09 0x148a03dc0a908e6)) (q (w 0xdc03480470692 0x33c1be80390a0e 0x93c0a580130d7e 0x139c2238892806f) (w 0x152423e81f8808f 0x178c0b0876880d3 0x139c18d826500d2 0x5a440684e309d6)))))) (q (q (q (q (q (w 0x15dc304406986fa 0xdc03d814a812f 0x1a7203dc65b049e 0x28603d824f01aa) (w 0x18b406ac87d0ce9 0x142431481670f46 0x4c27f869309e2 0x1ec1a6824f006e)) (q (w 0x31406a40f18142 0x13c40ae85090c52 0x27405886930012 0x1ec1a680a101e2) (w 0x93c01b801309fe 0x15dc186818480f7 0x12bc1f440a1888e 0x102c15286c305f6))) (q (q (w 0xa1c0ae804f008e 0x1a404e80b10012 0x1ec22380478142 0xdc0a5837d0026) (w 0xc040164069849e 0x227c2208247030a 0x11a016c57706fa 0xda023c44706fa)) (q (w 0x52c009832d005a 0xb603484350cfa 0x6ac20582870e9d 0x91c24e80970992) (w 0xdf406d8577061a 0x1a401b8047081e 0xb6009814b005a 0xe435f811d0925)))) (q (q (q (w 0x230a01bc02d0026 0xdc0a540398286 0x6c40ba403783e2 0x17fc0c3802b0dca) (w 0xae0ef81dd0012 0x13b2023c13903ed 0x1ddc01580470642 0x23c442881351216)) (q (w 0xdc21d83d90272 0xae009802d049e 0x14f40a2853b0155 0xf6413483ef0d7e) (w 0xb40098439012a 0xa1c14f40378056 0x183404e800910ea 0x50c0a5837d0ffa))) (q (q (w 0xfbc04a8479006e 0xac45982690872 0x4e009802d07b2 0x1a5a015c5730d31) (w 0xe4c34a868d05a6 0x14b438986990c2a 0xd0c354402b8056 0xd0c346402d8d72)) (q (w 0xac0168615006f 0xac28986988057 0x206422e402b8026 0xb4a015c02b08be) (w 0x1d14000402d8726 0x231401540018dba 0x11e00986988057 0xb3a034c51f0571))))) (q (q (q (q (w 0x97c2fb85f50c06 0xb3a03dc29d077e 0x17e430185d7007e 0xfe1df85f70bea) (w 0x234a04ac10d032d 0x2e4004801b0bce 0x18e419583130636 0x6e1c280a31082)) (q (w 0x6c3388095007d 0x1c1c1c985030d26 0xd0c33f86a30a5a 0x11c346869705e6) (w 0x1e64022807a8037 0x6c35f865b046a 0xe4c351834305e6 0x1a3434986970a06))) (q (q (w 0xac29687070cfe 0x1a44023850f008e 0x2314015804710ce 0x1444222855e8037) (w 0xfe05887c68057 0xdc4023c2250ed9 0x4c347407b822a 0xf64443840c812f)) (q (w 0x2ae16a82b08143 0x35629b84cd0a71 0x2206dc3790511 0x47606580f18186) (w 0x4d60a187b90f39 0xb20a2c2f10e75 0x129c25b402d8686 0x33604680cc8297)))) (q (q (q (w 0x9ec17983430f41 0xcac1b280d482af 0x228a0aec25b07be 0xd9c3f741618e06) (w 0x5d61bf832a82d3 0x16d20bdc29507c1 0xdac10f82270346 0x29c193418386e6)) (q (w 0xb240c185f0830b 0x1b7c23185171182 0x1e2431486f50c56 0xfb419341838c62) (w 0x10ac28441ab8586 0xb141f5850a8363 0xc9419586ef09c6 0xec282800083bb))) (q (q (w 0x8400e4001807a 0x22416d807e803b 0xf6296857c8077 0x1fe088839502ad) (w 0x8561c183790561 0x1602119c31d0fe1 0x9842e6858903b2 0x3e411d80fa83b3)) (q (w 0xdc408683ba81f3 0x616135818481f7 0x23120bac0a302e9 0x5c31f423b90a6) (w 0x5d441080d7064a 0x143a00bc12106fe 0xe1a0bac3b70dfe 0x11ea123c2ab055e)))))))) (q (q (q (q (q (q (q (w 0x16602c82ff1212 0x12e2127c44f0a15 0x5ec38042638626 0x18ec32087450c0a) (w 0x1274240417b87ae 0xaf43f6883c84df 0x176c319881284ef 0x13bc3c8829709a6)) (q (w 0xaac1d9428788c6 0xa562b483808513 0x1bd429882291145 0x18ac314820b0dbe) (w 0x145c284816d0b3a 0x29c3de422989f6 0xa5e1c785b4814f 0xa761a0808d0011))) (q (q (w 0x17f41dd81150451 0xd4c27785090c66 0x1d9c122429f89f6 0x145c2a9852b0352) (w 0xa7a152c5af0b8a 0xde4071429f86e2 0xb0e27788cc81c7 0x1d92162c5270fe5)) (q (w 0x14842b0887b036e 0x7c14e85b6836f 0xba41cb401f8632 0xb3e2b481b6858f) (w 0x145c1b884f7008d 0x180c36f8782808f 0x8440c981ac85b7 0x6b621485088327)))) (q (q (q (w 0x1cc20b4c4f502d1 0xf6418e84ed042e 0x2740fc421183b6 0x61c09f83f10336) (w 0x8440ed83d902be 0xfc40cd81f882bf 0x99c42d413f827e 0x66c1b088a48337)) (q (w 0x30c047828b09da 0x23409f81870922 0x57c204840705be 0x76c1ec80070422) (w 0x2363ce8008800f 0x23604681430011 0x2340b180350811 0x241a003c00707b2))) (q (q (w 0x19fa046c85d0166 0x10dc32d86990412 0x236003808d0876 0x1acc21683550d3d) (w 0x1f7c050408f827a 0x1cc41e28217030e 0x78c04e808d03b6 0x1f3432d408d87b2)) (q (w 0xfc00480b90143 0x10ec21b81db0cfe 0x12b2003c08d000e 0xc1c153408d8132) (w 0x82c0c7409984ca 0xefc1b388aa827b 0x159209fc2b30776 0x57e28a84d71076))))) (q (q (q (q (w 0x58e41581a90a55 0x23a070c0e10209 0x2c409a408f819e 0x63e2b487d6826b) (w 0x8e20cdc4f70a65 0x1414106420b8ad2 0x84621183c6841b 0x1ea0d8c4f10361)) (q (w 0x10540bd407b89ee 0x85e217828682f7 0x60a11cc5030a9d 0x11400041838846) (w 0x19e08580668003 0x1f2085c50309d1 0x1f60448081035e 0x1eaa040c1810f89))) (q (q (w 0xb2c16841818a2e 0xee424781a90966 0x21320d7c16d1146 0xe543fd42658136) (w 0x13fc1a282f90226 0xc6c1ba882c84cf 0xa2e21f8290850f 0x2a405380151115)) (q (w 0x11bc0c682c2802b 0x8a2148c6df0c06 0xd741dd859d01d2 0x18cc2fe874306ce) (w 0x58a074c393068a 0x15c441942298726 0xb2e12d83e68567 0xb76244814f07f9)))) (q (q (q (w 0x1c32174c4d90b1d 0x17d2178c38b062a 0x13d43cb42f98002 0x230409e853485f7) (w 0x16fa09ec51709de 0x187c19c42ff86e2 0xc0627e83491016 0xdb41dc82b50a61)) (q (w 0xb1615782c4856b 0x161a018c2e10061 0x442d842b7856e 0x13fc1a485088023) (w 0xc1638887d285c3 0x196a183c23d0d0d 0xc361aa8349067e 0x26e056809b0011))) (q (q (w 0xcaa18ac45b0abd 0xc7e1b2852f08ea 0x1aba0ebc1d709bd 0x6ba190c4ff09fa) (w 0x1bd42fe88c1056a 0x18a431980e90dbe 0x1424113821f0c56 0x13bc27d83450b3a)) (q (w 0x912074c3710a2e 0xc420bfc17f0b82 0x5d435d41af85b2 0xcc63be8334848b) (w 0x1b8a0d7c2c1035d 0x16d2160c5190716 0x9e4113821f037a 0x17bc160878d04ba)))))) (q (q (q (q (q (w 0xdc408a86f310fe 0xd4402282f3084e 0x10f20dec4f508c6 0x110a10fc6230036) (w 0x2f432d422784a6 0x214c06e873684bb 0x1a3a06ec11d04ba 0x25435a401b8036)) (q (w 0x1ea435a409586e2 0xc943f38365014e 0x35c0288654814f 0xb2a12ec1070226) (w 0xd942fb832b0c06 0xe5412e86b5077e 0x2e405b80090cea 0x19c405180a7063a))) (q (q (w 0x2561a182f3012a 0x4a4301831f0db5 0x35c028874a814f 0x70c32a8051823e) (w 0x28c053861b097a 0x118c04a82250ce2 0x6c347865b0d36 0x1a3417986a30252)) (q (w 0x1a5c310885301ba 0x28c028401b8056 0x188400d86928057 0x6e429867f0c46) (w 0x19c2028c21f0d1d 0x1a4c32d868d037a 0x22a42018564812b 0x8f400e8201048e)))) (q (q (q (w 0x208c05b851111fe 0x8ac04a88850152 0x6640ed82270c46 0x1a3c0cc869b0cfe) (w 0x37400d868700a2 0x1a5c11d88530c42 0x180c36f87728037 0x1a42028c46309ea)) (q (w 0x6e40b801b0476 0x22b204ac2cd05a1 0x57402840a7831a 0x37636f846305b6) (w 0x1a1a0aec1f50d0d 0x159c0db40a98152 0x2c400e888a831b 0x8d434341998eaa))) (q (q (w 0x2be0578686836f 0x70e46886f70ef1 0x9920edc45b0cb9 0x31c00441f586fe) (w 0x9ac45f40c18182 0x87e1c28834818f 0x84e23184690425 0x1d9211ac4110ee1)) (q (w 0x8ee1d584d505be 0xc9a11ec7930d0d 0x6241f1425d89c6 0xd9c178418988ce) (w 0x77e0ef868684cb 0x1a1a160c7d10d0d 0x7cc34341318262 0x7de0fb868683e7))))) (q (q (q (q (w 0x1a1a0fcc1f90d0d 0x27434341fb83f6 0x2960528686813b 0x1a1a058c0b10d0d) (w 0x4e43434137826e 0x50e0a186868273 0x1a1a165c6fb0d0d 0x1e1c34342cd8b3e)) (q (w 0xb6e3d6868685a3 0x1a1a16fc3c50d0d 0x191c34342f18c86 0xcde39c8686863f) (w 0x1a1a19cc7e90d0d 0x8ac34343418df2 0xce01986868457 0x1a1a1a9c84b0d0d))) (q (q (w 0x20fc34342318462 0xd76439868686ab 0x1a1a1b0c8b70d0d 0x23b4343436390ba) (w 0xdbe255868686d7 0x1a1a136c26d0d0d 0x4d434340398072 0x3e60f280f8826b)) (q (w 0x1a1a0f2c8bd0d0d 0x1cc434342338466 0x1e003868686eb 0x1a1a01fc03f0d0d) (w 0x22143434015802a 0x6660cc868686f3 0x21b20b0c4fb02c1 0xef43a9437d8726)))) (q (q (q (w 0x1b5c334437f86e2 0x32c46380088703 0x13c40d643878186 0xcde0548336835b) (w 0xabc156831100f9 0x27c05b806b01ca 0x1608f80050006 0x11fa03ec10d06fd)) (q (w 0x28c3ff409f8a82 0xfd40ce802281cb 0xfcc34c411f8282 0x170c13482a7089e) (w 0x7e20a0c84f0db2 0x5040a18039013e 0x2340048849023e 0x139c27582ab050a))) (q (q (w 0x1b64153844b0542 0x10e44648269109e 0xc6413482a70542 0x1a6201cc84f0db2) (w 0x1f7434c408d889e 0x47e1b48894813f 0x2aa0a0c3f3013d 0x114c38c82a3057e)) (q (w 0x1b6418d84e704d2 0x2ae0a08039109e 0x18cc2fe85a90d39 0x13bc34883450a12) (w 0xd9417380130d36 0x15fa0a0c3210d1e 0x5042ae868f0026 0xa8c20784390d32))))))) (q (q (q (q (q (q (w 0xbf416c82d505ae 0xd4c15e87dd0562 0x1b6401c88750156 0x9a4271831b0632) (w 0x1d341584039909e 0x9a4143837b10ea 0x213c004804d105a 0x211a055c039030a)) (q (w 0xd415141418872 0xb6c1f9814388a6 0x6144278009009a 0x50a0cec2690072) (w 0x19e403e4143809a 0x19cc365867b0d9a 0x15fc12782c50d72 0xac41af87dd016a))) (q (q (w 0x50416d82d511ea 0x2405580bb009a 0x9a40728185109e 0x20b415e82e7033a) (w 0x234151407d8072 0x240ce804d00fa 0x9a401c8185109e 0x1f404682a680fb)) (q (w 0x213c004804d033a 0x13601c818504d2 0x1a64026844b0a21 0xfcc1348142809b) (w 0x9a401c82db009a 0x213c01c81850012 0x27c103865b0073 0x9b42738340809b)))) (q (q (q (w 0x8cc225890700fb 0xa8a046c269009a 0x1f4004808d0052 0x9a4225804d0466) (w 0x1f618d82b0809b 0x92c34e86790da9 0x2740fb408d847e 0x34404880f6813f)) (q (w 0x1d143e483328157 0xe44243827f0dba 0x14842ad88fa816b 0x3961c980e88177) (w 0xb4a074c3990e79 0x9445841418696 0x50e395875a804b 0x19fa0cec3490359))) (q (q (w 0xdac33f41ad83b6 0x4fc163829683b7 0x101c2528408827f 0x2405f80cc83f3) (w 0x1f9415040cd8066 0x4e609c867e8467 0x19fa006c00d02dd 0xe8c0e1416f911e)) (q (w 0x12e025867e8497 0x5a127c6490a85 0xdc406a40178146 0x5dc33f4269844a) (w 0xdc408a876e82ef 0xebc10a80fe84db 0x9ce13985ce81ff 0x19fa142c45b0cfd))))) (q (q (q (q (w 0x6c34a428788b2 0x836208820c852f 0x58a0cec4ff0339 0x140c11441638a06) (w 0xa8620e82dc8453 0xa420b0c4ef02c1 0x141405a429189e2 0x3fe05680fe816b)) (q (w 0xa7a0c1c4fb0305 0x13440af4207840e 0xa7e21282fa82bf 0x19fa151c5010609) (w 0x72c33f42ab88ae 0x7360e6867e8397 0x19fa099c1330cfd 0x114433f41318262))) (q (q (w 0xabe21d867e855b 0x19fa15ec4530cfd 0x111c33f42bf8882 0x73e0e7867e858b) (w 0x19fa0e3c1c70cfd 0x17433f41c5838a 0x18e031867e80bb 0x19fa02bc0570cfd)) (q (w 0x12433f405380a6 0x13e027867e8093 0x19fa09bc1370cfd 0x4ec33f415582aa) (w 0x16e02d867e8277 0x19fa0acc1590cfd 0x5c433f417382e6 0x5e60bc867e82e3)))) (q (q (q (w 0x51a0b2c16702c9 0x59c22e414782ce 0x1960b38064858f 0x1a32046c73f0119) (w 0x220b3c6930072 0xaac28642d582b2 0xb66155851085af 0x49216dc2ab021d)) (q (w 0x35c10a80b7039e 0x9ac45a817910ae 0xb76031817681af 0x1b40e580530111) (w 0x7340e3818685f7 0x194430882a2839b 0xe00180c68547 0x9e04480270109))) (q (q (w 0x42a042c8bb0b09 0xb8431480898f46 0x8142798349085e 0x1a5433a868d0746) (w 0xb4c00986aa818f 0x7c420c848502c2 0xb843e586288217 0xe8c33b834904f6)) (q (w 0x106424284f30216 0xc3434640c7818e 0x7c610a88348217 0x161214ec0ad0539) (w 0x59410042d3863a 0xcdc05c82f10102 0xde217ec0a90faa 0x4ec3ce4305826e)))))) (q (q (q (q (q (w 0x3b2186c2af07b2 0x200c042400f801e 0xcce224857c81db 0x296052813703f5) (w 0x2a41bc82d30355 0x7ee1b180a98a22 0x3da1a0c0b10f75 0xafc0bc43538272)) (q (w 0x274004435f8f46 0x1bc02487f486c7 0x64c0b943698396 0x4b41f141738402) (w 0x11bc2c884f708de 0x22096c4f70446 0x7da025c04b00ae 0x1bc01d436b826e))) (q (q (w 0x62e0c588d480df 0xac21acc35906b5 0x9c043807100ea 0x1c603c82b0804f) (w 0x1d61ce83a1034d 0x48403187510109 0x14641b985b0810b 0x64c0b84121841a)) (q (w 0x7341af417183fe 0x804059824d0096 0x126415f87a30dca 0x1be0e5806e8327) (w 0xabc12c803503f1 0x196a01ac7a307b2 0x220d3c3ad0222 0x8ba024c04900a6)))) (q (q (q (w 0x2c41b541cd817a 0x1f5406580c30012 0x2f420040c3839a 0x18c04c40c38186) (w 0x43433a4099850e 0x1c4043410d8ce2 0xac2038c11b0616 0x73c18580710606)) (q (w 0x2f41c040718236 0x7e6156850c839b 0xa4c13a80c10511 0x71403b40c18a9a) (w 0x21b401282a280ef 0x7fe1b28386804b 0x147c23381a10049 0x16b42aa85f50bfa))) (q (q (w 0x12141df870f0eba 0x52a012c3990822 0x3a438f414b82d2 0x93c11d88f48343) (w 0x13dc112826c8477 0x93e0b781cc849b 0xa7405680c10645 0x9406440c1870a)) (q (w 0x9617983510d26 0x943cc80c11071 0x143c3838319076e 0xa5c0e6824f0a5a) (w 0x7342be8697039a 0x8ea012c65b076e 0x159c0fc85210632 0x52a060c025039a))))) (q (q (q (q (w 0x180c36f87890fd6 0x17dc2fd821d0446 0xbcc1a886cf0d6a 0xc9a064c46307ae) (w 0xe0c13b80310f0a 0x195400f883d053a 0x41c08b8799034e 0x1a6c1f286930192)) (q (w 0xc641db801b0d2a 0x106c21286bc803f 0x93c2a6801e8063 0x30401281cd03fe) (w 0x1a34147865b0d2e 0x7c2a581cc803f 0x14040bd86fc804b 0x1a542318181090a))) (q (q (w 0xc601886930d3a 0x91427b801b02de 0x1f6434840c18d2e 0x7fc00f80250182) (w 0x80c012c68d039a 0x30401786608183 0xa1405e8025003e 0xb6405e828f039a)) (q (w 0x7e05e828f039a 0x17c40cd81a3014d 0x18ec30086190c9e 0x54c1ab839f0c1e) (w 0x13dc0a0890507ae 0x8e2012c4630a2e 0x58c0bf40a7868e 0x1b7437a88a71056)))) (q (q (q (w 0xbb439740c18736 0x121c17240b5816a 0x32625e84bb0426 0xee42b782e90bed) (w 0x10843b1414b85e6 0x10e02182f504f6 0xec01182710621 0x72c17d806d0266)) (q (w 0x157424f88f48047 0xee2b48521059e 0x17cc1ed81e1030d 0x23d403e84a110be) (w 0x148444682e30f36 0x1e82036c2950ad2 0x82c47a407d85ea 0x1b439f80bb031e))) (q (q (w 0xa2c02f403b8076 0x22d41358055048e 0x34c06e4055861e 0x3b4059804a80bf) (w 0x8941b8876e8097 0xb434640bb89ee 0x6c099c6970d2a 0x1a6400f868f0d3a)) (q (w 0x4cc34841538d22 0x60634c801b02f7 0x63e43f84d705f1 0x1a620d1c1330d39) (w 0xa820a9c15310c2 0x17d4370816f0e8a 0x135c28d86930722 0x99435a814b0782)))))))))) (q (q (q (q (w 0x8941b880bb0bde 0xbcc1a1869b09ee 0x63c12641a784f6 0xbcc1a1811505fe) (w 0x63e1b8841b04f6 0x1a6a0e5c01f0d1d 0x67c1fe418f831e 0x1b8425387450f12)) (q (w 0x11a42fa85fb0722 0x52c26b851b08d6 0x2ec13285ef0782 0x19ac27b822506e2) (w 0x141413d841b031e 0x2ee1798343052e 0x1a5c05d81150cb5 0x2ee0a981cb0d32))) (q (q (w 0x72c14b8505034d 0x4320a5c69902a6 0x1a5c05d814b016e 0x2ee348868d0ce2) (w 0x1a620a5c8610d35 0xa1434c4153862a 0x122c03487d2831f 0x1bd4303820d0542)) (q (w 0x14142dc85bb0e8a 0x762034c3d7083a 0x5140c4811f001e 0x5243c484170542) (w 0xa0413f85a30c06 0x194c325864d0c9e 0x136c0ea87d30286 0x121420e850503de)))) (q (w 0x13e4094806907ae 0x53c006400f8726 0x1dfc15c85b1096a 0x69412483bf082e) (w 0x2d42d585f50c02 0x13e41c9841d07ee 0x6c12907ae 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1022569908321504767206523871241),(1,8560325195776761331845),(2,4868332968512300235693847414374533),(3,15504023604),(6,11601929378630877535934311935493076980951138172957),(7,11601929378630877535931831521499938283177094914068),(8,3320765255824928448533),(9,16979533911),(10,84121834528820),(11,15100780697),(13,2040039),(14,14765301893),(15,14429388853),(17,39881383628527001820764334719782395944),(18,11602063203521004718937155990170066432474999070745),(19,539804727765020336780639010951),(21,10537345169),(22,4685981958111478079561),(23,1843241),(24,628943061603879332170536026185),(25,12751790132),(26,9408879935014238224424),(27,109957673066583),(28,15369576601),(29,17114833137),(30,1144051210657726589),(31,125906027847732),(33,2089328377956747197193958306611217),(35,314474552489441284032781615133),(36,80274080735272),(37,10738671656),(38,16175112393),(39,110510113611816),(40,126035128889807458127020068),(41,79723788017704),(42,41875570482601152596535602797526171781),(43,84121834528808),(44,62569327638966539927036037),(45,110510113595432),(46,84122371432488),(47,1032490657673513336728082751548),(48,1022576860013924958494261960766),(49,110511187370024),(50,7379382251952721133609),(51,5760432131980570209328342092644369),(54,140204713058494),(55,62568294459168825069862952),(56,72845824128356207287140392),(58,59485508672314747789369234267646271519),(59,52896408282395678191190056),(61,309521885637935051961304064025),(62,240188780625143527393370308625),(63,34155954870289455863029785),(64,138551150108828),(66,1013420427614298152),(68,124830113842981351730110504),(69,15237379929192672763923),(70,115460311839942729089859681),(71,1117010368754556953),(74,33854018585800178959499308),(75,16980295801),(76,1085480223628271656),(77,10537312390),(78,10000425012),(79,97867541930036),(80,16644243497),(82,846760851511083048),(83,1022608598670405184976264552473),(84,1121506268646768692),(85,84630858301425575620976648),(87,10537312308),(88,10000310324),(90,2292169807874229063816968638423072),(93,8855446071658748510261),(96,8376949640861404076114546763710508),(97,1761401),(99,60452120723882431667167285),(100,33618195150983287056415298310607734817013191196720),(102,7896062231049772498996),(106,1711436585126035516),(107,40047699402140688691786016415259074600),(108,2454463750954141690464541191045137),(109,140202430685341),(110,126035977494082992298827836),(112,67102393593621030745907342),(113,8080394567646874599564),(114,314474553374930040517197987869),(116,14093884494344469569567),(117,8892371098750474584199),(118,10738671752),(120,14429503620),(123,11007066164),(124,623988277066311086771828523061),(125,106390084249006641569325085),(127,9408843867730486591621),(128,309521584181328974942577557572),(133,13422764121),(134,86871888371745),(135,136905372795105),(140,88521223381022),(142,1761412),(144,3992003552159614614091096343981568665369944068),(149,107598678045244540498288645),(150,37783433336941040000999469),(152,95118829191208),(153,8855473093254566387799),(154,127558717841460),(155,90718635196456),(156,125905154768936),(157,125905155432488),(158,7707630123941009637078583111696412),(159,479138343779727127840355885847298164654111),(160,38387564200847579160322073),(162,111225344864159682825822285),(163,1026915284114505769),(165,17114800252),(169,110508972089369),(170,11745419304),(171,34155954870293305093595168),(172,11208286248),(173,131956697145449),(174,103366039601204),(175,886442145340542829720847048774),(176,38388007003778938716274776),(177,14093884498192559169583),(178,1035923583015108649),(179,10268475464),(180,14020088505353087230043),(182,38388007003775639510253630),(183,16711983144),(184,860291443683557416),(185,8560140528398481260584),(186,16711950460),(187,1044926384022028328),(188,1044931881714384936),(189,8855473106453605113943),(190,174830805049374),(191,283758665448914974),(192,8855446071656802353239),(193,113945944534690003401089053),(194,115462211051653),(197,13577312602188096708653),(198,1148557009912316124),(199,13489864744),(201,1148550411634024488),(202,126459139006569),(203,1253406),(204,14765039668),(205,1711436585125765173),(206,1693419987123494985),(208,519972560543206435908583270257499855536132),(209,9372026979812280901719),(210,106389641527145573267013661),(213,1049454175321366676),(214,1121479874931130392),(215,8855513638850856026253),(216,13872496543862459400233),(218,9445818463007429484711),(219,16979828788),(222,2535581005434293304408522434519065),(225,38388006967746293205286972),(226,97318524297256),(227,132503030849576),(229,8053768245),(231,132503030603816),(232,117658348617861),(233,1080968925809049744),(235,1032478869355459468289835966483),(237,125906698272808),(238,9445872513350320750740),(239,12013690932),(241,16779067539),(242,137454121795636),(248,113263187828869),(249,103366039732276),(250,15100780691),(251,97867541938228),(253,1121522214719660084),(254,3121509),(259,314474553374930040517667561497),(262,13208377720165559361615),(263,126941712344346214680379418),(264,13872496543863264813144),(266,14832746653),(267,2535600816101846907796848086925380),(271,139101711081605),(275,140203236147375),(276,14093884498192760496175),(277,97868213100596),(278,125357748330601),(279,10201538613),(280,125905692500020),(281,8892312538760978399368),(282,13134644792563942072388),(283,140200551743647),(286,103366039478324),(290,138555176222816),(292,106390158035981287140098077),(293,314474553079777633937241112607),(299,1148555357825917087),(302,16845930644),(305,63775190853172831648473113),(307,299616552525263439123412410385),(308,14020088505352818434077),(311,5192920853160968421677524556570796),(313,940903646911260608491082907708),(318,983027758704023977209119711236),(321,1085494517682479270),(322,16711753768),(323,132506789158952),(326,107599010140683813456879657),(328,1032480380771010924905849700397),(331,2039910),(332,255044061096568090692025655304),(335,2535581005434330242940914612355140),(336,108203214796074095909134377),(338,63473212974270073294717581424647970846),(340,224306412503116),(341,136905372803112),(345,9408924968812025708745),(346,7708187196958725059795520710180941),(347,14020088513050675093573),(349,703177750449056501326776868884),(350,128108474212392),(351,132506789404712),(352,12617556020),(353,14020097521899533074492),(354,128108608430120),(355,8855486620552901754921),(356,933445177517486532621052477519),(357,138002199257140),(358,12617809972),(360,103915526193180),(361,14161223812),(362,91819019894824),(363,140754200436776),(364,16712081448),(365,136905372737576),(366,8560194564996805632040),(367,97868145918004),(368,13872496542763149090889),(373,38387564200851427920691238),(376,9298019298545446846516),(382,9298194926836084277289),(384,4464634540025174442057),(386,84121565429800),(387,1148555904158957620),(388,7261949461331324320545016308752457),(390,127008962027560),(395,126457259958377),(399,801728704870916148),(400,126458199482487),(408,29319919527920164951080992),(409,9372081033455385485536),(410,1540282755513507910),(411,12617719860),(412,125357748543540),(413,12618009843414641926169),(415,1253462),(416,14429495348),(425,125904013918248),(426,1157564205609721908),(428,124825944829283296829202482),(430,11007139892),(432,990907379896852532),(433,81922609938484),(436,52291945372594961009139752),(439,15369183284),(442,12617670708),(443,470471015927901549889426481225),(444,11007107124),(446,1022576860013929463193937829926),(454,88521356574736),(484,131951059410985),(487,1080990367828746281),(498,131956832010345),(507,124826276857168573565173847),(523,13134545706772720951337),(536,1117018059497611305),(545,127006345150639),(576,633901471333153050184327233708),(583,38387490413869084560539692),(587,38085258954455229361668140),(595,34156250045217882449068076),(608,77078319244940828349309135),(624,10671505540),(626,14765596825),(674,140204444623049),(680,2804229396311583113222),(695,279805582297442758076450619465),(698,16980582625),(702,1144052860529279200),(705,106390084249006641569308697),(708,213858904293420),(710,3514711),(713,3547417),(714,124826092412252981700476978),(717,2109588500407897883215809248133128),(720,3350811),(721,3547421),(728,3320765255824928448516),(729,217707194990636),(730,3320765255823988736044),(734,3350847),(740,4464634540025644245065),(744,107598678076773038438522948),(747,3449161),(748,3481929),(752,110514140233862),(757,99136086609449551411879961),(760,14020088513050473963580),(761,1153061709319733421),(766,3514721),(769,3416421),(770,3449189),(791,9371972920119112179817),(830,1080989268317249641),(837,1080948033208582196),(873,123159664599129),(877,126035128867289459990429732),(878,3383639),(879,3416445),(885,12654862768925824942088),(886,140202833862860),(890,3383679),(896,108203214782563847118823494),(899,141303955308668),(906,31133566520766339901628454),(907,128101158518824),(911,31131979875570177766735876),(916,141303956250748),(926,14093884494344268242975),(927,17114325164),(928,88521223381088),(930,3383655),(933,1253508),(936,905311496569036933),(937,14020097521897922011165),(939,1253525),(941,13208440776058035019846),(944,2109610786955935926285395525107720),(947,14093884494344268259387),(949,14020592917858611003452),(956,14020097521898996146236),(959,107598678099293235598630948),(964,3481969),(972,85768416796697),(976,29319919509905216216023072),(977,15503515688),(978,812120101089506725772310945817),(979,4868332964281059952614886513688712),(983,14020088513050473570349),(986,85770296074293),(987,14161526950),(992,103367843513964111937658905),(997,124825649627337670391423046),(998,16643334169),(1002,1466420),(1004,17114800353),(1006,16711983305),(1010,132505782591689),(1013,107599010100150317097787465),(1020,15101305038),(1024,12986944728737324933137),(1026,110511657263237),(1032,15237474527328661594185),(1033,113643639274794003492175945),(1034,299617157098894243277373513760),(1036,16980582641),(1037,111225344855152483302244369),(1039,547205164254908450115043344416),(1042,38388007003775089955758153),(1044,140204444623077),(1048,9445881516150320775343),(1050,120959769223301),(1056,139102315061401),(1066,9150634525732254580777),(1067,8892375602350102446216),(1072,17114833145),(1073,17114800369),(1074,16712081609),(1076,107764891566228),(1084,1153061709319880876),(1089,66797837569719464983461948),(1096,14093884498193632993367),(1099,12618036865012607426579),(1100,115465033918161135239618591),(1114,120959769190533),(1116,12618144951954360123423),(1125,103670075013913113367658534),(1131,106389641527148872808988745),(1135,245784),(1140,123705863905308),(1143,77380661420840224095264902),(1147,1302660),(1148,7010510436267415715974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742942,get4 s2742942 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742942 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x22a005c00b0e95 0xa840bf871f065e 0x1d14030837d0eb6 0x1a61eb841d0a0a) (w 0x1624121814f05d5 0x98405b85cd0cea 0x180430c8417028a 0x884006800b00d2)) (q (w 0xe4c20e800f0436 0x2e1498697090a 0x6941248011082d 0xfdc05a85f50c02) (w 0x612006c393083a 0x8fc0a6874b0f6e 0xcf2007c06106fa 0xa040a883131196))) (q (q (w 0x51412d8551064e 0x3c3008619082e 0x2c0488093001a 0xe4c24286930cb6) (w 0x1a74282841d0fba 0xa1414982970d2e 0x1a640a5869902a6 0x43405b865a8017)) (q (w 0x72c05d800b022a 0xa340fe82688017 0xa143ee869308c6 0x2ec34c8697052e) (w 0x2e34886710016 0x1c5c01880250d39 0x13dc288816f0fb2 0x6c34a85050696)))) (q (q (q (w 0x1a341f2800d8d32 0x1a640e581750036 0x3e0058697005e 0x19d2008c1750d31) (w 0x91405b87170496 0x1a6428883b70aea 0x1a3c3ec869d005e 0x89434b8297003e)) (q (w 0xedc32d8575048a 0x3e005800f0d32 0x96091805d01d9 0x2c007802f031d) (w 0x68c348400b8ce2 0x1a640a5868f0036 0x3e34c8285003e 0x1d1418440318406))) (q (q (w 0x1e942e988790dba 0x28c0ee406184f6 0x17cc1c480610cb6 0xd0c3838385031a) (w 0x1a5434d81a305e6 0xf3c348868d0266 0x1a64347800b0036 0x2102007c00f003e)) (q (w 0x87c018865b05a6 0x1a5c005800f0d36 0x9c0d781b8801f 0x3840c381c500ee) (w 0xda4039811b046e 0x8c07c40278236 0x20d4169402380d6 0x3a018c0a3064a))))) (q (q (q (q (w 0x6040e5400f8022 0x129a008c699050a 0x1f2c0f581e9041e 0x175c2e981170b36) (w 0x9ec1a380410536 0x57c0be80df0f5e 0x1d142de85a1112e 0x174c15486df0dba)) (q (w 0x1d8414d836d0baa 0x2c07381170082 0x9ec12a8347001e 0xb5404d80228083) (w 0xc92011c04902b2 0x8c3db80270136 0x2fc02480db04aa 0x61c07780768047))) (q (q (w 0x1e4037810501c2 0xe340248023042a 0x95405f80410caa 0x68c1f2868d0cea) (w 0xa5c29680e70036 0x1a64005800f0022 0xe541c8838b0712 0xbcc34640118396)) (q (w 0x1e9a008c011004f 0x3241d781bb0206 0xd941b683670046 0x17643c485f511ae) (w 0xf9429685ed0dba 0x2fc024868d0036 0x45c33a8655066a 0x9ec0ab81070222)))) (q (q (q (w 0xd1c00d81a30d1a 0x3c0e582970022 0x4601386990016 0x8e02d804f0011) (w 0x1a4434c82850021 0x237a008c2030d2e 0x7c3478691072a 0xc4c2b740278022)) (q (w 0x96c195832706ca 0x5bc34983d7053e 0xa5c13d865b0146 0x1a3c00586990d1a) (w 0x7c0088691001e 0x1a443478037004e 0x9e34c8285003e 0x196a01bc1130085))) (q (q (w 0xdc32a40418022 0xd0c0cb83950056 0x2c14b80410d1a 0x9c00f86910d1e) (w 0x186c40d40378d32 0x19541e483650db6 0xac01884630252 0xa5c20e865b02ce)) (q (w 0x1a44007800b0d32 0xdc14980270022 0x3400740118d2e 0xf94346801f0d1e) (w 0x3634c801b0022 0x4400680170cb5 0xbc008400b8016 0x44017818f0016)))))) (q (q (q (q (q (w 0x38c038400b8d2e 0xb5a006c05300d6 0x1a64005800f8e52 0x1a6416b800a8023) (w 0x3140068008802f 0x19c405f8655071a 0x3405684e0801b 0x1f2006c671017e)) (q (w 0x9ec1c98347022e 0x1daa013c01b0d2a 0x120c09f84c50446 0x1944448822901d2) (w 0xb9c17786df0bea 0x1e842f486dd0b1a 0x73c33a81110f82 0x9ec0138655001a))) (q (q (w 0x141427b800b0556 0x1ec34c801b0d2a 0xd1c34e83930a2e 0x1a32006c6910396) (w 0x5c2b6800d050a 0x43c008800b0d32 0x3634c800b0556 0x32008c3470d21)) (q (w 0xb64005400d8406 0x3432d40178d32 0x4ac0d0400d816e 0x163430181d70ca2) (w 0x141419a87150bd2 0x7c347839304f6 0x1a4c1eb812d07ae 0x1a6c19984f70a2e)))) (q (q (q (w 0x3433a88190a22 0x1a6414b869d0842 0x3600b83b70016 0x1a6400688630015) (w 0x9e432868c801b 0x36006800b0d32 0x1a6434882db0015 0xc601786908057)) (q (w 0x34348802f0055 0x1a641a18026801b 0x3400f868f0016 0x1a42005c0170062) (w 0x554100400d869e 0x626e8000802f 0x1a443d182bf014d 0x30c347401f8d2a))) (q (q (w 0xae117800a804f 0xc615b846d0ba1 0x13415984c10ff1 0x3ac2f04037850e) (w 0x8e143802310ae 0xaa020c3730575 0x1263478043817a 0x220a027c74b0055)) (q (w 0x1d0400e83490f6a 0x3b40bb868d045a 0x2cc34d80570046 0x2c00987a30e96) (w 0x1a5c15f802b0d22 0x56c005401d8092 0x16e0cb802a80a7 0x34c0e9826b10d1))))) (q (q (q (q (w 0x3b40bc81910e96 0x18c3d1802505ba 0x3f40638061858a 0xac348800b00b6) (w 0x7600e80490962 0x64c31780b30045 0x1a72034c02b0016 0x14a035c02b0326)) (q (w 0x97c13e405380d2 0x125c13c83a1042e 0x1e240cd84b70b66 0x18a431886df0dba) (w 0x14240df81c10c56 0x1a3423182f701b2 0x1a4c34d86550216 0x13fc279802500c2))) (q (q (w 0x1ac34b805300b6 0x1a4400e800b0026 0x13a00ec02b0092 0xda00ec01d061a) (w 0x1a5201bc0990dda 0x143a5401d803a 0x43402e83b906ca 0x18cc40a86550bfa)) (q (w 0xbcc409839504ce 0x2dc34b867d0cea 0x1a743468193006a 0xcb401583b709e6) (w 0x13fc1fc801d068a 0x1cfc47c40058016 0x64405980b901a6 0x1e8c0bc817701da)))) (q (q (q (w 0x1416280630d3a 0x2c009869b0056 0x1d2a002c00b004e 0xac005822d061a) (w 0xa0c06b874a804f 0x9c01c806302b6 0x1424338840f0146 0x22431d86290ea6)) (q (w 0x13ec279869b0f46 0xe4c0058013068a 0xac1fc801d000a 0x1722002c02b067e) (w 0xac05b8675072a 0x2c002869509e6 0xd6025802a804f 0x34c2e480dd00e9))) (q (q (w 0x1fac31487450056 0x13cc170862b0c06 0x12601a83d70016 0x1d2c069813b04e5) (w 0x1d043da80490d26 0x1b7c013805b006a 0xc5c34682e10c56 0x1401584f30d2a)) (q (w 0x2c009869b0016 0x1261b284e4804f 0x18cc2fe83950776 0x2c27983450a12) (w 0x12e01580ed020e 0x17c406a812f0241 0x18a436f80510e8a 0x13cc28481010c56))))))) (q (q (q (q (q (q (w 0x13e23183d70016 0x59c231804901a9 0x16c2024c02b0526 0x4bc033804106b2) (w 0x8d43bf81e703da 0x18ec32085a30c0a 0x1c0424480490c8a 0x1a541eb84f3041a)) (q (w 0x1d043da8463020e 0x59c03180ed0096 0x1401c81950526 0xac00580130d36) (w 0x14e02f802a80a3 0x165402085190b61 0x1dfc0f381ed025e 0x19042d18605046a))) (q (q (w 0xcbc02486450c76 0x14c305820d00a2 0x1a5c32a8463009e 0xdc01288e90f6a) (w 0x19d402586910e82 0x3b41eb8107016e 0x1a7434d819502ce 0x1419084f30d2a)) (q (w 0xe4149800b0026 0x1a3c015802700c6 0x9e0028694804b 0xb841d188110c51) (w 0x13cc346805b0692 0x1401383170016 0x462013c0250016 0x11c0ca86710096)))) (q (q (q (w 0x1400583450726 0xd408380630072 0xc3a540358056 0xe8c0e18697050e) (w 0x18c149805b02ce 0x1a4404287b5003a 0x141908025006a 0x1a6c01580270016)) (q (w 0x10c347800b0026 0x7c2001c00b040a 0x1a343a5826b00b2 0x2e001836e800b) (w 0x76001803903f5 0xd8a012c8610d39 0x1f540658353007e 0xaf40b940278006))) (q (q (w 0xc0ed87d50272 0x2e005865a8057 0x25c0058209004d 0xd0408e40358d36) (w 0xd601a8698806f 0xda01cc11d0d1d 0x1f740bd40378006 0x1a3c2ba801b1032)) (q (w 0x9401a869b006e 0x27a012c0350d36 0x5da01ac00303be 0x19d2020c1590052) (w 0x40554043818a 0x1a5402181090602 0x164c338868f0d1a 0x23c28486350c52))))) (q (q (q (q (w 0x2bc00481590056 0x9c1a9803f0642 0x9427780070faa 0x2c1048139006a) (w 0x10400440018006 0xd4000840f026a 0xc00582090272 0x9ec1c983308003)) (q (w 0x1a62003c371022a 0x9e3ee80018002 0x22015c16f0001 0xc12a80bf0066) (w 0x10e013868c8083 0xc3ea803f0071 0x21c07983288073 0x240d9831d0106))) (q (q (w 0xcc10081c900ca 0x200404682e70caa 0x17642fa86510f4a 0x17b436e858d04b6) (w 0x8c411583350532 0xe4c0038671015e 0x108413d80450a0a 0x20a434686950d3a)) (q (w 0x7400d8025009a 0xac3ea803f023a 0x2c01c83470002 0x9634b801d8006) (w 0x68c020807f0ce9 0x94020c01b0d2a 0xe400e80270086 0x43ea803f0016)))) (q (q (q (w 0xe8c0a040018006 0xbc00086908017 0xc0f940018056 0x9600181f6803b) (w 0x2ba013c00302b9 0xc04e402b8006 0xfe00180b08073 0xb2a021c0030fa9)) (q (w 0xc34540478006 0x12e00182cc8093 0x3da026c00305a1 0xc160404f8006) (w 0x14e00182de80a3 0xc7a02cc00305e1 0xc183405b8006 0x17e001833880bb))) (q (q (w 0xca030c0030455 0xc11e40338006 0x196001835480c7 0xd82033c00306b9) (w 0xc0db40698006 0x1be00181e480d7 0x4f2038c00306e9 0xc00a40738006)) (q (w 0x1d60018378802b 0x66203bc00301c9 0xc06640798006 0x1f6001813680f7) (w 0x2a203fc0030261 0xc19b40838006 0x21e00180a4810b 0xc12044c00305f9)))))) (q (q (q (q (q (w 0x49c02540038006 0x2040b2408b8432 0x1c403180088103 0xe401f800880c7) (w 0xfc03e802480e3 0x10c06580f100fb 0x1a3c05e80a1011b 0x24e01b868e811f)) (q (w 0x19a404bc0030e95 0x26e04b865a8133 0x27634c80130d35 0x71c240409f8126) (w 0x120c015806100a6 0x81c0b082870ce2 0xe4c41284130d1a 0x434980430a5a))) (q (q (w 0x14c0e3826e8143 0x160c338802b00c2 0x1a5400f82bf0bea 0x24c00883930142) (w 0x1a5c00080430a5a 0x27c296857b0136 0x20a00fc6990a9a 0x1a5a050c003050a)) (q (w 0x15f2007c01f001e 0x14b400f854d05b2 0x3d403c400f801e 0x6d43db401f8ea2) (w 0x22d4034885508c2 0x51c22182c30042 0x1d402980610432 0x1cc1b28043010a)))) (q (q (q (w 0x8fc0d486710dbe 0x5b403b81610c56 0x1b4c21581b10eae 0x1a4c34c86970cb6) (w 0x3c1c98503065a 0x27c296857b0126 0x3c3e680010a9a 0x1ce029814680d3)) (q (w 0x9c0a3853f00f1 0x143c021804f00a6 0x206434d40778002 0x1e2051c0690d2e) (w 0x6ac0a38313103e 0x1444021804f00a6 0x41c02d404f8002 0xd0c0218083009e))) (q (q (w 0x140c3ab88650d1a 0x7440a3404f8726 0x19c029806104a2 0x19c402183770056) (w 0x44432868d000e 0x1a5c34a804f0cb6 0xe4c19680a30d26 0x1a400d800f0126)) (q (w 0x24437540078002 0x404b8662801f 0x1a61a28098809f 0x196c17980050ca9) (w 0xa940c5867104ce 0x1d9c15a85b50306 0x1e240d4877902d2 0x58436f86f50bfa))))) (q (q (q (q (w 0x18cc31882c902da 0x844211862b0c52 0x13d428b83930a06 0x1a404c800588c6) (w 0x27c0038093009e 0x1a60008692809f 0xa9414884dd1171 0x5a43b382b50b6a)) (q (w 0x1bd42fe81a90ef2 0x5b40b086df0dba 0x18ac31486330592 0xe4c28182110846) (w 0x1a6423184f50a2e 0x13c008806900f3 0x13e04f80070126 0x1a434c83450009))) (q (q (w 0x410486c0800b 0x13c002801100f2 0x1604f80070126 0x6b2001c0030105) (w 0xc332404f8142 0x6c0278293005a 0x196c3ab80768007 0x5ea001c69b0006)) (q (w 0x12c400d8093050a 0x342016c007000a 0x1ec11f82eb02d6 0xfdc048803f0b32) (w 0xe4c196806900ee 0x1a540358799019e 0x15f401680030036 0x24c2a680030022)))) (q (q (q (w 0xf400280070962 0x1400384b10a9a 0x1f447b40038d22 0x13c401840058086) (w 0x7d401140078826 0xb601c80588023 0xc6001802f0119 0xc01782db011d)) (q (w 0xe404686b08073 0x25201cc003005e 0x226419a873d02c6 0xf601c85030746) (w 0x22e401e84dd0521 0xf601c834d00d2 0x9600080730049 0xfe001802f0135))) (q (q (w 0xa440608007091d 0x18a412086030dbe 0x14240b0816d0c56 0x145c28183d70826) (w 0xe8c1a6806909ea 0xb410040078072 0x10c3d180230022 0x1600286748023)) (q (w 0xbc0088695000e 0xf2008c52d0006 0x10a40178005000e 0x18a437a86dd0c56) (w 0xc008868d033a 0xfc34c80690072 0xbc16d8039013a 0x20403140058006)))))))) (q (q (q (q (q (w 0x10c00d80330402 0x160028696800f 0x274008c0310d1d 0xac33840238a0e) (w 0x196a013c043004e 0x60c013402d810a 0x18ac36f87790432 0x108c01f834d0a12)) (q (w 0x44281800500d2 0x8e34c802309de 0x26c33a800b0d19 0x440028297050a) (w 0x17c27040058046 0x8c021807d050a 0xc0178001000a 0x16061865e8007))) (q (q (w 0x2e004805d03c5 0x460218253002d 0x12a005c0710015 0xa439f807f02e2) (w 0x18400581590402 0x2e008804300fa 0x1d2c02b8171010d 0x2401481708023)) (q (w 0x7440218035003a 0x95403f8011011a 0x263d182010e7e 0x97419582570429) (w 0x5e001869c8023 0x2a004c0430011 0x400b800907b6 0x1600286688013)))) (q (q (q (w 0x23ba005c8630d4d 0xa9c202805500ca 0x3d43f28233024a 0x201445a80470636) (w 0x1ac434f8201030a 0x2e405e80150e7e 0x1d401280530042 0x10c3ab80b7010a)) (q (w 0x1a5a002c0050012 0x16c00f812500aa 0x1419680130d1a 0x9405c8085016e) (w 0x2402180170eae 0x7c02a8124802b 0x1b1c354806d00b6 0x14c05c873f002a))) (q (q (w 0x1d5c05b8085004a 0x5c002832d0086 0x92002c65b0012 0x560428089003e) (w 0x2c22a86670092 0x1400d88610a22 0xbc00480170086 0x82400440058012)) (q (w 0x2c43286cc8017 0xc36486ad000a 0x241048004803b 0x9ac00881d0800b) (w 0x10c0158061004a 0x151434c40118012 0x1a3400e80050d2e 0x6407f81d0800b))))) (q (q (q (q (w 0x18401282531062 0x10c2b680670056 0xddc34a40198012 0xb40268253044e) (w 0x4349804301ce 0x7407d8670803b 0x18cc2fe88df072a 0x1a3c009819d0d36)) (q (w 0x5c061800d0d22 0x3600080050d26 0x5c00688630d31 0x164007833a801b) (w 0x1a54003810d04f6 0xd2c02280430cea 0x1a007c0090036 0x1a4200ec00904aa))) (q (q (w 0x1a6400c801d001e 0x2c01d80370d1e 0x1400b800d019e 0x16004802f0d2e) (w 0x109c20e801b0d79 0x2e00080090862 0x2402187570029 0xac10c80dc801b)) (q (w 0x2c338802d001f 0x560008693000a 0xdc436d808b01a9 0x4c34d8463002a) (w 0xd14284862b0dbe 0x13c4002800b0d22 0x30c34784ff0d26 0x2401780010d32)))) (q (q (q (w 0xb1a009c0090f9a 0x142588511001a 0x400988610036 0x98c037400d8012) (w 0xdc412a85590cea 0x442878671000e 0x1a5428283db0d1a 0x24c19686910036)) (q (w 0x196c00988610d36 0xc004869d001a 0x3c2ea40078002 0x1042f5867100a2) (w 0x1c149827b037a 0x218434d800d0cb6 0x1400584b10d22 0x1a54349869d0126))) (q (w 0x400480130036 0x1f6400940018006 0x180010d3a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h64 h75 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2742942 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2619,Z3775⟩,⟨Z401,Z1785,(R Z2804 u117 117),Z4022⟩,⟨(R u75 Z763 75),Z2045,(R u57 Z3010 57),(R u75 Z763 75)⟩,⟨(R u85 Z1060 85),(R u106 Z2372 106),Z3317,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1517,Z2657,Z3830⟩,⟨Z497,(R Z1866 u108 108),Z2841,Z4105⟩,⟨Z816,(R u106 Z2152 106),(R u121 Z3132 121),Z816⟩,⟨(R u21 Z1131 21),Z2400,Z3449,(R u21 Z1131 21)⟩⟩,⟨⟨Z159,Z1569,Z2680,Z3876⟩,⟨(R u75 Z551 75),(R u101 Z1935 101),Z2906,Z4145⟩,⟨Z928,(R (R Z2217 u108 108) u123 123),Z3204,Z928⟩,⟨Z1198,(R Z2461 u64 64),Z3608,Z1198⟩⟩,⟨⟨Z186,(R (R Z1734 u33 33) u42 42),Z2753,Z3931⟩,⟨Z647,(R u101 Z1997 101),(R u121 Z2939 121),Z647⟩,⟨Z981,(R u101 Z2310 101),(R Z3260 u123 123),Z981⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2562,Z3668,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u28 Z1414 28),(R Z2644 u123 123),Z3784⟩,⟨Z405,Z1810,Z2813,Z4041⟩,⟨Z778,Z2051,(R Z3073 u64 64),Z778⟩,⟨(R u21 Z1077 21),Z2382,Z3325,(R u21 Z1077 21)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R Z1521 u32 32),Z2661,Z3858⟩,⟨(R u106 Z501 106),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2851,Z4111⟩,⟨Z898,(R (R u106 Z2168 106) u122 122),(R u121 Z3144 121),Z898⟩,⟨(R u21 Z1144 21),Z2424,Z3505,(R u21 Z1144 21)⟩⟩,⟨⟨Z173,(R (R Z1578 u27 27) u32 32),Z2684,Z3881⟩,⟨(R u91 (R u75 Z557 75) 91),(R u37 Z1960 37),Z2910,Z4164⟩,⟨(R Z933 u81 81),Z2231,(R Z3209 u122 122),(R Z933 u81 81)⟩,⟨Z1218,Z2475,Z3613,Z1218⟩⟩,⟨⟨Z262,(R u106 Z1752 106),Z2767,Z3937⟩,⟨Z674,Z2016,(R u121 Z2943 121),Z674⟩,⟨(R u28 Z994 28),Z2333,Z3292,(R u28 Z994 28)⟩,⟨(R u28 Z1291 28),Z2571,Z3718,(R u28 Z1291 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1475 85),Z2648,Z3791⟩,⟨Z459,(R Z1817 u97 97),Z2824,(R (R Z4070 u32 32) u96 96)⟩,⟨Z784,Z2058,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z784⟩,⟨(R u85 Z1103 85),Z2387,Z3337,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1543,Z2665,Z3862⟩,⟨(R u106 Z505 106),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,Z4129⟩,⟨Z920,Z2175,(R Z3179 u64 64),Z920⟩,⟨(R u85 Z1159 85),Z2430,Z3519,(R u85 Z1159 85)⟩⟩,⟨⟨Z178,(R u91 Z1596 91),Z2688,Z3885⟩,⟨(R Z587 u11 11),(R u37 Z1974 37),(R u57 Z2919 57),(R Z587 u11 11)⟩,⟨Z946,Z2241,(R Z3233 u64 64),Z946⟩,⟨(R Z1230 u96 96),(R Z2484 u108 108),Z3641,(R Z1230 u96 96)⟩⟩,⟨⟨Z288,(R u106 Z1756 106),Z2790,(R (R Z3946 u32 32) u96 96)⟩,⟨Z709,Z2025,(R u57 Z2948 57),Z709⟩,⟨(R Z1036 u92 92),Z2345,Z3298,(R Z1036 u92 92)⟩,⟨Z1331,(R Z2589 u122 122),Z3737,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1500,Z2652,Z3826⟩,⟨(R u106 Z489 106),Z1842,Z2837,(R (R Z4076 u32 32) u96 96)⟩,⟨Z804,(R u121 (R u106 Z2093 106) 121),(R u57 Z3111 57),Z804⟩,⟨(R u85 Z1109 85),Z2392,Z3432,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R Z1547 u96 96),Z2676,Z3868⟩,⟨(R u91 (R u75 Z546 75) 91),(R u37 Z1911 37),(R Z2881 u64 64),Z4138⟩,⟨Z924,(R Z2194 u11 11),(R Z3184 u64 64),Z924⟩,⟨Z1180,(R Z2456 u64 64),Z3563,Z1180⟩⟩,⟨⟨Z182,(R Z1603 u96 96),Z2692,Z3923⟩,⟨Z619,(R u101 Z1987 101),(R u57 Z2924 57),Z619⟩,⟨(R u91 Z970 91),(R u37 Z2281 37),Z3241,(R u91 Z970 91)⟩,⟨(R u57 Z1254 57),(R u121 Z2516 121),Z3656,(R u57 Z1254 57)⟩⟩,⟨⟨Z335,Z1770,Z2797,Z3971⟩,⟨Z719,Z2031,(R u57 Z2955 57),Z719⟩,⟨(R Z1040 u92 92),(R u106 Z2362 106),Z3307,(R Z1040 u92 92)⟩,⟨(R Z1339 u122 122),Z2594,Z3760,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 Z1408 28),Z2627,Z3776⟩,⟨Z402,Z1797,Z2806,Z4026⟩,⟨(R u75 Z768 75),Z2047,(R u57 Z3011 57),(R u75 Z768 75)⟩,⟨(R u85 Z1062 85),(R u106 Z2373 106),Z3318,(R u85 Z1062 85)⟩⟩,⟨⟨Z87,Z1518,Z2658,Z3833⟩,⟨(R u106 Z498 106),(R Z1868 u108 108),Z2842,Z4106⟩,⟨Z821,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3137 121),Z821⟩,⟨(R u21 Z1133 21),Z2401,Z3458,(R u21 Z1133 21)⟩⟩,⟨⟨Z160,Z1573,Z2681,Z3877⟩,⟨(R u91 (R u75 Z554 75) 91),(R u101 Z1936 101),Z2907,Z4147⟩,⟨Z929,Z2228,(R Z3205 u122 122),Z929⟩,⟨Z1201,Z2464,Z3610,Z1201⟩⟩,⟨⟨Z187,(R (R Z1737 u33 33) u42 42),Z2764,Z3932⟩,⟨Z648,(R u101 Z1998 101),(R u121 Z2940 121),Z648⟩,⟨(R u91 Z982 91),Z2325,(R Z3262 u123 123),(R u91 Z982 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2563,Z3670,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),(R Z2645 u123 123),Z3786⟩,⟨(R Z429 u11 11),(R Z1813 u97 97),Z2814,Z4046⟩,⟨Z779,Z2053,(R (R (R Z3099 u108 108) u122 122) u123 123),Z779⟩,⟨(R u21 Z1078 21),Z2383,Z3327,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1532,Z2662,Z3859⟩,⟨Z502,(R u101 Z1889 101),Z2852,Z4112⟩,⟨Z899,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3155 u117 117),Z899⟩,⟨(R u85 Z1156 85),Z2425,Z3508,(R u85 Z1156 85)⟩⟩,⟨⟨Z175,(R u91 Z1591 91),Z2685,Z3882⟩,⟨(R u91 (R u75 Z558 75) 91),(R u37 Z1961 37),Z2911,Z4165⟩,⟨(R Z934 u81 81),Z2232,(R Z3210 u122 122),(R Z934 u81 81)⟩,⟨Z1220,Z2476,Z3620,Z1220⟩⟩,⟨⟨Z284,(R u106 Z1753 106),Z2768,Z3938⟩,⟨Z694,Z2017,(R u121 Z2944 121),Z694⟩,⟨(R u28 Z997 28),Z2339,Z3293,(R u28 Z997 28)⟩,⟨(R u28 Z1300 28),Z2579,Z3719,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1478 85),Z2649,Z3820⟩,⟨Z465,Z1818,(R Z2829 u53 53),(R (R Z4071 u32 32) u96 96)⟩,⟨Z786,Z2064,(R (R (R Z3104 u92 92) u108 108) u122 122),Z786⟩,⟨(R u85 Z1104 85),Z2388,Z3339,(R u85 Z1104 85)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1544,Z2666,Z3863⟩,⟨(R u91 (R u75 Z541 75) 91),(R u37 Z1907 37),Z2862,Z4130⟩,⟨Z921,Z2191,(R Z3180 u64 64),Z921⟩,⟨(R u85 Z1167 85),Z2432,Z3521,(R u85 Z1167 85)⟩⟩,⟨⟨Z179,(R u91 Z1597 91),Z2689,Z3886⟩,⟨(R u75 Z592 75),Z1983,(R u57 Z2920 57),(R u75 Z592 75)⟩,⟨(R (R Z957 u17 17) u27 27),Z2242,(R Z3234 u64 64),(R (R Z957 u17 17) u27 27)⟩,⟨(R Z1232 u96 96),(R Z2486 u108 108),Z3652,(R Z1232 u96 96)⟩⟩,⟨⟨Z331,(R u106 Z1758 106),Z2793,Z3958⟩,⟨Z712,Z2028,(R u57 Z2950 57),Z712⟩,⟨(R Z1037 u92 92),Z2349,Z3301,(R Z1037 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2591 u122 122),Z3756,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1506,Z2653,Z3827⟩,⟨(R u106 Z492 106),Z1843,Z2838,(R (R Z4077 u32 32) u96 96)⟩,⟨Z805,(R u121 (R u106 Z2096 106) 121),(R u57 Z3112 57),Z805⟩,⟨(R u85 Z1111 85),Z2394,Z3436,(R u85 Z1111 85)⟩⟩,⟨⟨Z150,(R Z1548 u96 96),Z2677,Z3873⟩,⟨(R u75 Z547 75),(R u37 Z1912 37),(R Z2884 u64 64),Z4139⟩,⟨Z925,(R Z2195 u11 11),Z3198,Z925⟩,⟨Z1182,(R Z2458 u64 64),Z3568,Z1182⟩⟩,⟨⟨Z183,Z1712,Z2693,(R (R Z3925 u32 32) u96 96)⟩,⟨Z621,(R u101 Z1988 101),(R u57 Z2925 57),Z621⟩,⟨(R u91 Z971 91),(R u37 Z2284 37),Z3247,(R u91 Z971 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3658,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z346,Z1773,(R Z2801 u117 117),Z3978⟩,⟨Z723,Z2042,(R u57 Z3000 57),Z723⟩,⟨(R Z1041 u92 92),(R u106 Z2366 106),(R Z3313 u96 96),(R Z1041 u92 92)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2615,Z3761,(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 Z1409 28),Z2630,Z3778⟩,⟨Z403,Z1798,Z2811,Z4030⟩,⟨Z774,Z2048,(R u57 Z3013 57),Z774⟩,⟨(R u85 Z1066 85),(R u106 Z2374 106),Z3321,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1519,Z2659,Z3835⟩,⟨Z499,(R Z1869 u108 108),Z2849,Z4107⟩,⟨(R Z827 u96 96),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3138 121),(R Z827 u96 96)⟩,⟨(R u21 Z1140 21),Z2411,Z3501,(R u21 Z1140 21)⟩⟩,⟨⟨Z161,(R (R Z1574 u27 27) u32 32),Z2682,Z3879⟩,⟨(R u91 (R u75 Z555 75) 91),(R u101 Z1937 101),Z2908,Z4150⟩,⟨(R Z930 u81 81),Z2229,(R Z3206 u122 122),(R Z930 u81 81)⟩,⟨Z1214,Z2465,Z3611,Z1214⟩⟩,⟨⟨Z191,(R u106 Z1749 106),Z2765,Z3933⟩,⟨(R Z670 u69 69),Z2009,(R u121 Z2941 121),(R Z670 u69 69)⟩,⟨(R Z985 u81 81),Z2329,(R Z3263 u123 123),(R Z985 u81 81)⟩,⟨Z1288,Z2565,Z3680,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1462 21),(R Z2646 u123 123),Z3787⟩,⟨(R u75 (R u65 Z434 65) 75),(R Z1814 u97 97),Z2815,(R (R Z4067 u32 32) u96 96)⟩,⟨Z781,Z2054,(R (R (R Z3100 u92 92) u122 122) u123 123),Z781⟩,⟨(R u21 Z1081 21),Z2385,Z3328,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1533,Z2663,Z3860⟩,⟨(R u106 Z503 106),(R u101 Z1891 101),(R Z2855 u117 117),Z4113⟩,⟨Z901,Z2170,Z3158,Z901⟩,⟨(R u85 Z1157 85),Z2427,Z3509,(R u85 Z1157 85)⟩⟩,⟨⟨Z176,(R u91 Z1592 91),Z2686,Z3883⟩,⟨(R u75 Z560 75),(R u37 Z1970 37),(R u57 Z2915 57),Z4166⟩,⟨Z936,Z2233,Z3211,Z936⟩,⟨Z1221,Z2477,Z3632,Z1221⟩⟩,⟨⟨Z285,Z1754,Z2770,Z3939⟩,⟨Z697,Z2019,(R (R (R u121 Z2945 121) u122 122) u123 123),Z697⟩,⟨(R u28 Z1007 28),Z2343,Z3295,(R u28 Z1007 28)⟩,⟨(R u28 Z1302 28),Z2583,Z3721,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1481 85),Z2650,Z3823⟩,⟨Z470,Z1819,(R Z2830 u53 53),(R (R Z4072 u32 32) u96 96)⟩,⟨Z790,(R u57 Z2076 57),Z3105,Z790⟩,⟨(R u85 Z1106 85),Z2389,Z3341,(R u85 Z1106 85)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1545,Z2667,Z3864⟩,⟨(R u75 Z543 75),(R u37 Z1908 37),Z2875,Z4132⟩,⟨Z922,(R Z2192 u11 11),(R Z3181 u64 64),Z922⟩,⟨(R u85 Z1168 85),Z2434,Z3524,(R u85 Z1168 85)⟩⟩,⟨⟨Z180,(R u91 Z1598 91),Z2690,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u75 Z596 75),(R u101 Z1985 101),(R u57 Z2921 57),(R u75 Z596 75)⟩,⟨(R u91 Z967 91),Z2243,(R Z3235 u64 64),(R u91 Z967 91)⟩,⟨(R u57 Z1242 57),(R Z2487 u108 108),Z3653,(R u57 Z1242 57)⟩⟩,⟨⟨Z333,(R Z1761 u97 97),Z2794,(R (R Z3966 u32 32) u96 96)⟩,⟨Z713,Z2029,(R u57 Z2951 57),Z713⟩,⟨Z1038,(R u106 Z2356 106),Z3302,Z1038⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z2592 u122 122),Z3758,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1507,Z2654,Z3828⟩,⟨(R u106 Z495 106),Z1844,Z2839,(R (R Z4078 u32 32) u96 96)⟩,⟨Z810,(R u121 (R u106 Z2100 106) 121),(R u57 Z3117 57),Z810⟩,⟨(R u85 Z1112 85),Z2395,Z3437,(R u85 Z1112 85)⟩⟩,⟨⟨Z156,(R Z1550 u96 96),Z2678,Z3874⟩,⟨(R u91 (R u75 Z548 75) 91),(R u101 Z1933 101),(R Z2885 u64 64),Z4141⟩,⟨Z926,(R Z2196 u11 11),Z3199,Z926⟩,⟨Z1189,(R Z2459 u64 64),Z3593,Z1189⟩⟩,⟨⟨Z184,Z1724,Z2696,Z3928⟩,⟨Z622,(R u101 Z1995 101),(R u57 Z2926 57),Z622⟩,⟨Z972,Z2299,(R Z3258 u123 123),Z972⟩,⟨(R u121 Z1268 121),Z2541,Z3663,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z352 u69 69),Z1774,(R Z2802 u117 117),Z3980⟩,⟨Z724,Z2043,(R u57 Z3001 57),Z724⟩,⟨(R u21 Z1050 21),(R u106 Z2367 106),(R Z3314 u96 96),(R u21 Z1050 21)⟩,⟨(R u91 (R u75 Z1379 75) 91),Z2616,Z3762,(R u91 (R u75 Z1379 75) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u28 Z1410 28),(R Z2642 u123 123),Z3780⟩,⟨Z404,Z1801,Z2812,(R (R Z4035 u32 32) u96 96)⟩,⟨Z777,Z2049,Z3052,Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2379,Z3322,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z115 65),Z1520,Z2660,Z3854⟩,⟨(R u106 Z500 106),(R Z1870 u108 108),Z2850,Z4110⟩,⟨Z883,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3143 121),Z883⟩,⟨(R u21 Z1142 21),Z2416,Z3503,(R u21 Z1142 21)⟩⟩,⟨⟨Z172,(R (R Z1576 u27 27) u32 32),Z2683,Z3880⟩,⟨(R u75 Z556 75),Z1957,Z2909,Z4162⟩,⟨(R Z932 u81 81),Z2230,(R Z3207 u122 122),(R Z932 u81 81)⟩,⟨Z1215,Z2470,Z3612,Z1215⟩⟩,⟨⟨Z261,Z1750,Z2766,Z3936⟩,⟨Z671,Z2011,(R u121 Z2942 121),Z671⟩,⟨Z989,Z2332,Z3291,Z989⟩,⟨(R u28 Z1290 28),Z2567,Z3716,(R u28 Z1290 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1470,Z2647,Z3789⟩,⟨(R u75 (R u65 Z447 65) 75),(R Z1815 u97 97),Z2823,(R (R Z4069 u32 32) u96 96)⟩,⟨Z782,Z2056,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z782⟩,⟨(R u21 Z1085 21),Z2386,Z3331,(R u21 Z1085 21)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1536,Z2664,Z3861⟩,⟨(R u106 Z504 106),(R u101 Z1895 101),(R Z2856 u117 117),Z4126⟩,⟨Z903,Z2172,Z3178,Z903⟩,⟨(R u85 Z1158 85),Z2428,Z3517,(R u85 Z1158 85)⟩⟩,⟨⟨Z177,Z1595,Z2687,Z3884⟩,⟨Z565,(R u37 Z1971 37),(R u57 Z2917 57),Z565⟩,⟨Z943,Z2240,(R Z3232 u64 64),Z943⟩,⟨Z1227,(R Z2482 u108 108),Z3635,Z1227⟩⟩,⟨⟨Z287,(R u106 Z1755 106),Z2771,Z3944⟩,⟨Z706,Z2022,(R u57 Z2947 57),Z706⟩,⟨Z1012,Z2344,Z3296,Z1012⟩,⟨Z1313,(R Z2588 u122 122),Z3722,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1482 85),Z2651,Z3825⟩,⟨Z488,Z1839,(R Z2832 u53 53),(R (R Z4075 u32 32) u96 96)⟩,⟨Z795,(R u57 Z2080 57),(R u57 Z3106 57),Z795⟩,⟨(R u85 Z1107 85),Z2391,Z3401,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1546,Z2675,Z3866⟩,⟨(R u91 (R u75 Z544 75) 91),(R u37 Z1910 37),(R Z2880 u64 64),Z4133⟩,⟨Z923,(R Z2193 u11 11),(R Z3182 u64 64),Z923⟩,⟨(R u85 Z1170 85),Z2435,Z3525,(R u85 Z1170 85)⟩⟩,⟨⟨Z181,Z1599,Z2691,Z3919⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 Z1986 101),(R u57 Z2923 57),(R (R Z617 u92 92) u108 108)⟩,⟨Z969,(R u37 Z2278 37),(R Z3236 u64 64),Z969⟩,⟨(R u57 Z1245 57),(R u57 Z2490 57),Z3654,(R u57 Z1245 57)⟩⟩,⟨⟨Z334,Z1765,Z2796,Z3969⟩,⟨Z714,Z2030,(R u57 Z2953 57),Z714⟩,⟨(R Z1039 u92 92),(R u106 Z2361 106),Z3304,(R Z1039 u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2593 u122 122),Z3759,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1510,Z2655,Z3829⟩,⟨Z496,(R Z1865 u108 108),Z2840,Z4104⟩,⟨Z814,(R u106 Z2150 106),(R u57 Z3118 57),Z814⟩,⟨(R u21 Z1130 21),Z2399,Z3439,(R u21 Z1130 21)⟩⟩,⟨⟨Z157,Z1553,Z2679,Z3875⟩,⟨(R u91 (R u75 Z550 75) 91),(R u101 Z1934 101),Z2900,Z4144⟩,⟨Z927,(R u75 Z2211 75),Z3200,Z927⟩,⟨Z1192,(R Z2460 u64 64),Z3598,Z1192⟩⟩,⟨⟨Z185,Z1728,Z2697,Z3930⟩,⟨(R Z640 u5 5),(R u101 Z1996 101),(R u57 Z2929 57),(R Z640 u5 5)⟩,⟨(R u91 Z980 91),(R u101 Z2304 101),(R Z3259 u123 123),(R u91 Z980 91)⟩,⟨(R u121 Z1271 121),Z2560,Z3665,(R u121 Z1271 121)⟩⟩,⟨⟨Z400,Z1782,(R Z2803 u117 117),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u75 Z757 75),Z2044,(R u57 Z3002 57),(R u75 Z757 75)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2368 106),(R Z3316 u96 96),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2618,Z3763,(R u91 (R u75 Z1384 75) 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
