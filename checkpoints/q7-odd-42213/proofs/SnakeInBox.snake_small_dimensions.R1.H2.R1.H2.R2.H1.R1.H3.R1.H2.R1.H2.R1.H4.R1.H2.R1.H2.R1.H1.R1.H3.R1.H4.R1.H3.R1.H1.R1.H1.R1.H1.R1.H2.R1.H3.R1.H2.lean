import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2304660 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228309023) (lf 3252619) (lf 155653)) (node (lf 172051) (lf 15906513101) (lf 3473749) (lf 172051)) (node (lf 86441664369572614550798350) (lf 6510321741) (lf 139653010145376) (lf 86441664369572614550798350)) (node (lf 1433773) (lf 15638257833) (lf 1433773) (lf 1433773))) (node (node (lf 4765048839) (lf 175926021586976) (lf 3408153) (lf 4765048839)) (node (lf 30238650343447) (lf 53331750395977) (lf 3211631) (lf 30238650343447)) (node (lf 6509830169) (lf 140202833862875) (lf 6509830169) (lf 6509830169)) (node (lf 16040452263) (lf 69826438291503) (lf 16040452263) (lf 16040452263))) (node (node (lf 79791760605864921497911300) (lf 118210990497927) (lf 3244331) (lf 79791760605864921497911300)) (node (lf 118209782145171) (lf 132506252353737) (lf 100065222246416) (lf 118209782145171)) (node (lf 303109) (lf 1585320401457250336) (lf 303109) (lf 303109)) (node (lf 1080961229026328720) (lf 141303419363505) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 95118293082253) (lf 8560262142083443769540) (lf 3473729) (lf 95118293082253)) (node (lf 7969822190145161576584) (lf 122060287959190) (lf 1294366) (lf 7969822190145161576584)) (node (lf 1384489) (lf 130857454854342) (lf 1384489) (lf 1384489)) (node (lf 104465886920854) (lf 140753059381432) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 1204359) (lf 69823216672799) (lf 3326211) (lf 1204359)) (node (lf 204821) (lf 5436465167) (lf 3473751) (lf 204821)) (node (lf 122608365592719) (lf 123160135155916) (lf 1966192) (lf 122608365592719)) (node (lf 3288703013) (lf 15638012073) (lf 3288703013) (lf 3288703013))) (node (node (lf 13355901063) (lf 598085) (lf 3522841) (lf 13355901063)) (node (lf 47832447000599) (lf 62127843385361) (lf 3457393) (lf 47832447000599)) (node (lf 123705863954585) (lf 140202833862863) (lf 123705863954585) (lf 123705863954585)) (node (lf 3288719377) (lf 140203773452463) (lf 3288719377) (lf 3288719377))) (node (node (lf 110511187370119) (lf 963883583378350214) (lf 3375413) (lf 110511187370119)) (node (lf 6715326495144419672198) (lf 8855446076609906966672) (lf 100065759117336) (lf 6715326495144419672198)) (node (lf 30239724216359) (lf 9445746397716005191840) (lf 30239724216359) (lf 30239724216359)) (node (lf 20670021652) (lf 9445818463007429755056) (lf 20670021652) (lf 20670021652))) (node (node (lf 113810124972175) (lf 8560262142083443753096) (lf 3408201) (lf 113810124972175)) (node (lf 120407194837147) (lf 123709622509721) (lf 126456051843126) (lf 120407194837147)) (node (lf 10920940892388331913224) (lf 7584161895) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12416524441) (lf 141304358887615) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 10000343173) (lf 140200551866527) (lf 3482023) (lf 10000343173)) (node (lf 86321931657363) (lf 16040730831) (lf 3473761) (lf 86321931657363)) (node (lf 2214846493) (lf 69825498701915) (lf 2214846493) (lf 2214846493)) (node (lf 3288719375) (lf 132507057627309) (lf 3288719375) (lf 3288719375))) (node (node (lf 40133852209159) (lf 47834058006599) (lf 3359007) (lf 40133852209159)) (node (lf 118207768879251) (lf 132506252353743) (lf 3252619) (lf 118207768879251)) (node (lf 123705863938193) (lf 140202699612319) (lf 123705863938193) (lf 123705863938193)) (node (lf 3288670225) (lf 1974385) (lf 3288670225) (lf 3288670225))) (node (node (lf 110510650499205) (lf 12101532530700077023300) (lf 3506485) (lf 110510650499205)) (node (lf 10330320810210796666888) (lf 22817570836) (lf 1245208) (lf 10330320810210796666888)) (node (lf 56627600613383) (lf 7315431461) (lf 56627600613383) (lf 56627600613383)) (node (lf 1499191) (lf 843863) (lf 1499191) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 1794255) (lf 3539273) (lf 7674566190327676371080)) (node (lf 85837127663781805736280084) (lf 15101272265) (lf 126457259802696) (lf 85837127663781805736280084)) (node (lf 8560118009301034123428) (lf 57731273269289) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819325083) (lf 140754603065534) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 13221666949) (lf 860289795624386718) (lf 3293449) (lf 13221666949)) (node (lf 17044108140563) (lf 1712209) (lf 3391845) (lf 17044108140563)) (node (lf 2214830105) (lf 69825498701903) (lf 2214830105) (lf 2214830105)) (node (lf 12819243183) (lf 62129856897103) (lf 12819243183) (lf 12819243183))) (node (node (lf 22541666230281) (lf 56629748359175) (lf 3457321) (lf 22541666230281)) (node (lf 118207768879239) (lf 132505178579145) (lf 3416479) (lf 118207768879239)) (node (lf 3020234789) (lf 9371954918371161129118) (lf 3020234789) (lf 3020234789)) (node (lf 132503030849705) (lf 13577312605488242360368) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 110512261177481) (lf 128107132035271) (lf 3350935) (lf 110512261177481)) (node (lf 1261025489527668744) (lf 122610110881991) (lf 1277980) (lf 1261025489527668744)) (node (lf 127004935774343) (lf 1892455) (lf 127004935774343) (lf 127004935774343)) (node (lf 101717107859607) (lf 2105561) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1220629) (lf 6241787981) (lf 3293515) (lf 1220629)) (node (lf 8117414157133615890572) (lf 1008925627905540248) (lf 123159664394326) (lf 8117414157133615890572)) (node (lf 385069) (lf 62129453998121) (lf 385069) (lf 385069)) (node (lf 499741) (lf 17249067233) (lf 499741) (lf 499741))))) (node (node (node (node (lf 141838207991812) (lf 4228243487) (lf 3260675) (lf 141838207991812)) (node (lf 1946361877) (lf 14832738501) (lf 3490133) (lf 1946361877)) (node (lf 86441664369572614550765582) (lf 6510321693) (lf 131956831289446) (lf 86441664369572614550765582)) (node (lf 1532077) (lf 128108608430249) (lf 1532077) (lf 1532077))) (node (node (lf 11208302727) (lf 175925887369248) (lf 3424537) (lf 11208302727)) (node (lf 47830836387863) (lf 62128917192781) (lf 3285391) (lf 47830836387863)) (node (lf 6509830161) (lf 123710025162959) (lf 6509830161) (lf 6509830161)) (node (lf 16040583343) (lf 13503521126143398363182) (lf 16040583343) (lf 16040583343))) (node (node (lf 84122371432583) (lf 127007083520135) (lf 3260715) (lf 84122371432583)) (node (lf 100615985488007) (lf 123709085524113) (lf 1179664) (lf 100615985488007)) (node (lf 95119098552453) (lf 1585320401323032608) (lf 95119098552453) (lf 95119098552453)) (node (lf 4093943829) (lf 9445818464107210014896) (lf 4093943829) (lf 4093943829))) (node (node (lf 112710479126669) (lf 7969930299079227113608) (lf 3506497) (lf 112710479126669)) (node (lf 7969822190145161560200) (lf 118761685827734) (lf 1376296) (lf 7969822190145161560200)) (node (lf 10920940892388331929636) (lf 130857454854310) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101717107875993) (lf 2089087) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 9798992004) (lf 96114251522628260181950494) (lf 3350935) (lf 9798992004)) (node (lf 1946329093) (lf 6375989319) (lf 3318163) (lf 1946329093)) (node (lf 8191210140627843072142) (lf 121510666272924) (lf 139654083887216) (lf 8191210140627843072142)) (node (lf 3288702989) (lf 1080992019110232232) (lf 3288702989) (lf 3288702989))) (node (node (lf 13356032135) (lf 112713432342661) (lf 3326235) (lf 13356032135)) (node (lf 47832447049751) (lf 62128917192721) (lf 3482023) (lf 47832447049751)) (node (lf 123705863954577) (lf 140202833862815) (lf 123705863954577) (lf 123705863954577)) (node (lf 7583703087) (lf 1080995317645164718) (lf 7583703087) (lf 7583703087))) (node (node (lf 110512261111943) (lf 1035941177416278150) (lf 3391797) (lf 110512261111943)) (node (lf 7895918115861830975622) (lf 6241689621) (lf 123155503644696) (lf 7895918115861830975622)) (node (lf 56628003282983) (lf 9445746397715736690848) (lf 56628003282983) (lf 56628003282983)) (node (lf 20669825044) (lf 1040487) (lf 20669825044) (lf 20669825044))) (node (node (lf 927837191354310790) (lf 181425459019852) (lf 3424585) (lf 927837191354310790)) (node (lf 837756402579759250) (lf 14564384969) (lf 131953610063926) (lf 837756402579759250)) (node (lf 101716705222823) (lf 7047274569) (lf 101716705222823) (lf 101716705222823)) (node (lf 101717040758936) (lf 141304358756543) (lf 101717040758936) (lf 101717040758936)))) (node (node (node (lf 11074084997) (lf 105015642808479) (lf 3514795) (lf 11074084997)) (node (lf 86321931657349) (lf 14966972615) (lf 3490145) (lf 86321931657349)) (node (lf 2214846489) (lf 53332690034719) (lf 2214846489) (lf 2214846489)) (node (lf 4228243495) (lf 15906472108) (lf 4228243495) (lf 4228243495))) (node (node (lf 40134925950983) (lf 56630151028807) (lf 3211559) (lf 40134925950983)) (node (lf 100615985504407) (lf 123709085573265) (lf 3449251) (lf 100615985504407)) (node (lf 123705863905425) (lf 140202699579599) (lf 123705863905425) (lf 123705863905425)) (node (lf 7583703081) (lf 62129856946257) (lf 7583703081) (lf 7583703081))) (node (node (lf 92919001325701) (lf 12101532526851584983048) (lf 3522869) (lf 92919001325701)) (node (lf 1261025489527685140) (lf 186923151294484) (lf 139648178307096) (lf 1261025489527685140)) (node (lf 10847144912193109417990) (lf 195720318353476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1396149973036613654) (lf 843831) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 7674638256168252850316) (lf 14631420108) (lf 3162443) (lf 7674638256168252850316)) (node (lf 85837127663781805736230924) (lf 123709622395033) (lf 131954818023496) (lf 85837127663781805736230924)) (node (lf 8560118005452542083208) (lf 7584161865) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1548349) (lf 140754602934462) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1543577607) (lf 1441185969645944864) (lf 3277079) (lf 1543577607)) (node (lf 30238247673875) (lf 53331750412361) (lf 3457381) (lf 30238247673875)) (node (lf 6509830173) (lf 53332689936415) (lf 6509830173) (lf 6509830173)) (node (lf 11879702671) (lf 62129856897071) (lf 11879702671) (lf 11879702671))) (node (node (lf 40133852274697) (lf 118211393167559) (lf 3506473) (lf 40133852274697)) (node (lf 118209782161559) (lf 114912724066449) (lf 3359103) (lf 118209782161559)) (node (lf 335909) (lf 1843297) (lf 335909) (lf 335909)) (node (lf 132503030849681) (lf 13577312604388730732592) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 110512261243017) (lf 119310502125705) (lf 3375425) (lf 110512261243017)) (node (lf 7969714099905612644488) (lf 119311441649815) (lf 139648446742556) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 131407277777095) (lf 127005875298439) (lf 127005875298439)) (node (lf 104465954168998) (lf 2105529) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 1677893651) (lf 7315497029) (lf 3342667) (lf 1677893651)) (node (lf 1302559) (lf 122060556427418) (lf 1753174) (lf 1302559)) (node (lf 483373) (lf 16175145191) (lf 483373) (lf 483373)) (node (lf 1564735) (lf 17248952545) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 8523341871) (lf 3293443) (lf 1106053)) (node (lf 1677893637) (lf 15906611405) (lf 3539285) (lf 1677893637)) (node (lf 88521357615255) (lf 123709890977949) (lf 1884262) (lf 88521357615255)) (node (lf 12483674284) (lf 16175145161) (lf 12483674284) (lf 12483674284))) (node (node (lf 13355786375) (lf 1613893) (lf 3473689) (lf 13355786375)) (node (lf 30238247673863) (lf 62128917192777) (lf 3408241) (lf 30238247673863)) (node (lf 88521357631641) (lf 140202833862871) (lf 88521357631641) (lf 88521357631641)) (node (lf 16040452239) (lf 140203907735783) (lf 16040452239) (lf 16040452239))) (node (node (lf 110510650499207) (lf 127008023109831) (lf 3309867) (lf 110510650499207)) (node (lf 118209782210711) (lf 132505178546321) (lf 139647641436176) (lf 118209782210711)) (node (lf 11544076420) (lf 141302345490593) (lf 11544076420) (lf 11544076420)) (node (lf 169328817504276) (lf 8892402629997261095088) (lf 169328817504276) (lf 169328817504276))) (node (node (lf 87420906365063) (lf 8560262138234951729288) (lf 3522881) (lf 87420906365063)) (node (lf 17044376608787) (lf 123709622509769) (lf 109963377180726) (lf 17044376608787)) (node (lf 10920940888539839889416) (lf 127558852591782) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12416639145) (lf 1720444884026638398) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 1089541) (lf 105015911309471) (lf 3416479) (lf 1089541)) (node (lf 237589) (lf 7449731143) (lf 3408225) (lf 237589)) (node (lf 1318945) (lf 1826911) (lf 2080894) (lf 1318945)) (node (lf 11879686309) (lf 1941613) (lf 11879686309) (lf 11879686309))) (node (node (lf 1122313) (lf 13691822212) (lf 3440925) (lf 1122313)) (node (lf 84023517546408279781031942) (lf 101553901283135817486237712) (lf 3506545) (lf 84023517546408279781031942)) (node (lf 88521223381137) (lf 140202699612375) (lf 88521223381137) (lf 88521223381137)) (node (lf 3288702993) (lf 1144046262788145326) (lf 3288702993) (lf 3288702993))) (node (node (lf 84122371432581) (lf 1035945575865442438) (lf 3424565) (lf 84122371432581)) (node (lf 7896026202252887867526) (lf 22817767492) (lf 126454038577176) (lf 7896026202252887867526)) (node (lf 30239321546759) (lf 9445746396616225063072) (lf 30239321546759) (lf 30239321546759)) (node (lf 169328817504276) (lf 1040471) (lf 169328817504276) (lf 169328817504276))) (node (node (lf 97317584773257) (lf 1695949) (lf 3457353) (lf 97317584773257)) (node (lf 981886983952621714) (lf 119311441666201) (lf 1490998) (lf 981886983952621714)) (node (lf 101716168335497) (lf 7047274537) (lf 101716168335497) (lf 101716168335497)) (node (lf 1531963) (lf 140203773386943) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13221568645) (lf 140200551833775) (lf 3547567) (lf 13221568645)) (node (lf 85771907383428) (lf 16040714439) (lf 3514795) (lf 85771907383428)) (node (lf 53328528793625) (lf 53332690001999) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449468967) (lf 1957999) (lf 7449468967) (lf 7449468967))) (node (node (lf 22541666164741) (lf 56630687899719) (lf 3408169) (lf 22541666164741)) (node (lf 118208171548823) (lf 132505178595473) (lf 3187075) (lf 118208171548823)) (node (lf 725166411895472272) (lf 122609976598687) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 62125695639569) (lf 62129856913489) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 110511187370117) (lf 12101532530700077023240) (lf 3359031) (lf 110511187370117)) (node (lf 1261021641035644936) (lf 1761367) (lf 100066027552796) (lf 1261021641035644936)) (node (lf 100616656707719) (lf 195720049623076) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015777091751) (lf 712759) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 7674638256168252833928) (lf 1679437) (lf 3195211) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 15101272217) (lf 1638472) (lf 8117288054694580748428)) (node (lf 8560118009301034123400) (lf 7584161833) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 499771) (lf 140203706269886) (lf 499771) (lf 499771)))) (node (node (node (lf 2617319431) (lf 175926021685296) (lf 3293463) (lf 2617319431)) (node (lf 47830433718291) (lf 62128917192783) (lf 3506533) (lf 47830433718291)) (node (lf 2214797329) (lf 69825498701855) (lf 2214797329) (lf 2214797329)) (node (lf 16040468655) (lf 62129856700463) (lf 16040468655) (lf 16040468655))) (node (node (lf 40134926016521) (lf 127007486189767) (lf 3522857) (lf 40134926016521)) (node (lf 100615985488019) (lf 132506252353741) (lf 3383707) (lf 100615985488019)) (node (lf 2751766533) (lf 1585320401457348688) (lf 2751766533) (lf 2751766533)) (node (lf 132503030833321) (lf 132507192074449) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 86321394720901) (lf 128106595147913) (lf 3408193) (lf 86321394720901)) (node (lf 7969822190145161576596) (lf 122609976533143) (lf 123155906297886) (lf 7969822190145161576596)) (node (lf 819750800968704134) (lf 128108608413863) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 104465954168982) (lf 1908953) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1677893651) (lf 14027432133) (lf 3178833) (lf 1677893651)) (node (lf 52231030431767) (lf 1810525) (lf 126458870415456) (lf 52231030431767)) (node (lf 483375) (lf 132506789404873) (lf 483375) (lf 483375)) (node (lf 4228341791) (lf 141304291786976) (lf 4228341791) (lf 4228341791))))) (node (node (node (node (lf 1204357) (lf 8523341855) (lf 3318163) (lf 1204357)) (node (lf 1677893637) (lf 7449747535) (lf 3359063) (lf 1677893637)) (node (lf 105014032031887) (lf 123709890863261) (lf 139653412798566) (lf 105014032031887)) (node (lf 1417261) (lf 16175145129) (lf 1417261) (lf 1417261))) (node (node (lf 11208417415) (lf 5167980613) (lf 3490073) (lf 11208417415)) (node (lf 47830433718279) (lf 53331750363153) (lf 3441009) (lf 47830433718279)) (node (lf 88521357631633) (lf 123710025162911) (lf 88521357631633) (lf 88521357631633)) (node (lf 1450033) (lf 132507192058063) (lf 1450033) (lf 1450033))) (node (node (lf 92919001325703) (lf 127008023044231) (lf 3326251) (lf 92919001325703)) (node (lf 118209782145159) (lf 8855378520966094717072) (lf 86871619387416) (lf 118209782145159)) (node (lf 1368103) (lf 9445746397716005191888) (lf 1368103) (lf 1368103)) (node (lf 20670021668) (lf 9445818464106941382832) (lf 20670021668) (lf 20670021668))) (node (node (lf 96217938927759) (lf 8560262142083443769480) (lf 3547567) (lf 96217938927759)) (node (lf 10404369013426366930962) (lf 15101272279) (lf 123157516910646) (lf 10404369013426366930962)) (node (lf 10920940892388331929608) (lf 1908841) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12416639129) (lf 141304358887647) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 4630585349) (lf 140200551866551) (lf 3449251) (lf 4630585349)) (node (lf 172037) (lf 14027448519) (lf 3440993) (lf 172037)) (node (lf 18144022470681) (lf 53332690034775) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228259887) (lf 7584194605) (lf 4228259887) (lf 4228259887))) (node (node (lf 22541666164743) (lf 1630279) (lf 3490077) (lf 22541666164743)) (node (lf 100615582834835) (lf 123709085573321) (lf 3539313) (lf 100615582834835)) (node (lf 123705863938201) (lf 122610245099679) (lf 123705863938201) (lf 123705863938201)) (node (lf 7583703085) (lf 1144045712428351662) (lf 7583703085) (lf 7583703085))) (node (node (lf 92918464454789) (lf 1646665) (lf 3473717) (lf 92918464454789)) (node (lf 1253401) (lf 22817767444) (lf 131951596797976) (lf 1253401)) (node (lf 56628540153895) (lf 7046996005) (lf 56628540153895) (lf 56628540153895)) (node (lf 169328817504276) (lf 1040439) (lf 169328817504276) (lf 169328817504276))) (node (node (lf 6493974569610265067656) (lf 1794253) (lf 3490121) (lf 6493974569610265067656)) (node (lf 51129237069845) (lf 14564384921) (lf 139650191573046) (lf 51129237069845)) (node (lf 101716705222793) (lf 62129454243881) (lf 101716705222793) (lf 101716705222793)) (node (lf 12685107355) (lf 140754603065566) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 11074183301) (lf 140200551833759) (lf 3383707) (lf 11074183301)) (node (lf 1237015) (lf 16040714383) (lf 3539297) (lf 1237015)) (node (lf 6509830175) (lf 53332690001951) (lf 6509830175) (lf 6509830175)) (node (lf 11879702695) (lf 69826572574823) (lf 11879702695) (lf 11879702695))) (node (node (lf 40133852209157) (lf 47833655336967) (lf 3424553) (lf 40133852209157)) (node (lf 100615582834823) (lf 123709085556937) (lf 3219847) (lf 100615582834823)) (node (lf 1351717) (lf 140202699579551) (lf 1351717) (lf 1351717)) (node (lf 7583703057) (lf 13577312605488510992464) (lf 7583703057) (lf 7583703057))) (node (node (lf 110512261111941) (lf 12101532530700077006856) (lf 3277119) (lf 110512261111941)) (node (lf 1261025489527685128) (lf 1540282755446259734) (lf 126454307012636) (lf 1261025489527685128)) (node (lf 127005875314855) (lf 1603340847951675428) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015777091735) (lf 2105577) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 10403111059) (lf 5436448837) (lf 3244363) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 14564270233) (lf 139651399532616) (lf 8117414157133615939724)) (node (lf 8560118009301034107016) (lf 7047028777) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 499757) (lf 17249067249) (lf 499757) (lf 499757)))) (node (node (node (lf 1543626759) (lf 175926021685280) (lf 3375385) (lf 1543626759)) (node (lf 17044108140551) (lf 53331750412305) (lf 3539301) (lf 17044108140551)) (node (lf 53328528744465) (lf 123710025195735) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819226791) (lf 69826438291535) (lf 12819226791) (lf 12819226791))) (node (node (lf 40134926082057) (lf 127008023060679) (lf 3195179) (lf 40134926082057)) (node (lf 118208171532435) (lf 123709085556881) (lf 3539327) (lf 118208171532435)) (node (lf 3020201989) (lf 1585320401457348640) (lf 3020201989) (lf 3020201989)) (node (lf 132503030833297) (lf 141303419363537) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 112709673787525) (lf 128107132035209) (lf 3440961) (lf 112709673787525)) (node (lf 7969822186296669536392) (lf 122060287959238) (lf 126454441230366) (lf 7969822186296669536392)) (node (lf 1035923583082487942) (lf 131407143297191) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101167352037526) (lf 1908921) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1946329107) (lf 14832771277) (lf 3391829) (lf 1946329107)) (node (lf 86441664369572614550798358) (lf 6510321755) (lf 1835104) (lf 86441664369572614550798358)) (node (lf 163831125229612) (lf 15638257865) (lf 163831125229612) (lf 163831125229612)) (node (lf 8523341883) (lf 3227907) (lf 8523341883) (lf 8523341883))))))
set_option maxRecDepth 65536 in
private def p2304660 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143e21184b3091d 0xb5a288c4b90931 0x144e20f8417090e 0x72228ac31705ad) (w 0xccc16f45178112 0x115625e84548a33 0x7bc076451b883e 0xb82076c0f501f2)) (q (w 0x28c28a40f5816a 0x145609480e083df 0x3cc22684b30859 0x12e422e40f3838a) (w 0x11361c483e0885b 0x11fa28ec21703b9 0x1486246851f8972 0x124a291c15706c9))) (q (q (w 0x10b42254493892a 0x7160e2821b085b 0x1034292c44b0395 0x14a611f82e28a4f) (w 0x116a193c32705c1 0x115422d452b897a 0x14be1c283e08a5b 0x10ba203c4070839)) (q (w 0x122c23c441d8826 0x10be0bf826b088a 0x2a0aac15503bd 0x102c22345318482) (w 0x904171444782fe 0x14d619b80f48a67 0x9f6132827d04cd 0x112a29bc18d0309)))) (q (q (q (w 0x125422845398972 0x72c29ec4830a77 0xd0a2a0c2d10a7f 0x83c0c245218a42) (w 0x103423f82d08a87 0x12ee29584ba8a8b 0xb4a295c42d0445 0x125424145478a42)) (q (w 0x1116222817e8a93 0x152e1c1815902e9 0x77a1d7c295075d 0x2c4005454d82ae) (w 0x14ac0e7454f8172 0x38a2a8c13b0366 0x74a2a9c10d005a 0x12e421a452d8a5a))) (q (q (w 0x37a2abc44b0aab 0x24c071455980f2 0x131e08b84c68ab7 0x123c2aec4b308d5) (w 0x110425883fe8abf 0x12e423444b18006 0xd522b0c25108fe 0x102c20445638276)) (q (w 0x103423f82cc8813 0x58a2b2c4690817 0x15a61ba85678276 0x15ae181808d059d) (w 0x15b609d837706a9 0x15be0e4842d043d 0xf0c147839104e5 0x7541f84571878e))))) (q (q (q (q (w 0xf8416c83ee8ae7 0x65c0b5815c85b3 0x10ec0d98166832f 0xa9412a846f0826) (w 0x11ba0b3c03f06f2 0x15d621d8413892a 0xb32214c4150851 0xffc00145778452)) (q (w 0x155423f43ff8802 0xf1c14083928803 0xa641e342818786 0xf0e11484e48727) (w 0x9521e3c4150879 0x72a21ec2a506f2 0x105422945558112 0x114e258817e882b))) (q (q (w 0x11fe206847f059d 0x15e61a184b1891a 0x15e2220c44102fd 0x11dc135457b854a) (w 0x12a625584a888ef 0xd0c1dd84918922 0xd0c2af82508afb 0x157e152822906e6)) (q (w 0x15fe11480890a8d 0x1606114837304a1 0x14342c1c3f70a11 0x16142af84f48b0b) (w 0xe4c28445878242 0x5ac090855f0afe 0xfc40ea819f02ba 0x1434015822f05b2)))) (q (q (q (w 0xe4e117858709ea 0xbea2afc54508d1 0x15c410c833101d2 0x1602074c2810306) (w 0x3a42848331854a 0x8a40b580890abe 0x67c0ea84d902ba 0x13d428682d907e2)) (q (w 0xd7c1ae802b045e 0x3a618182fd047e 0x1e4037802d01b1 0x18407b80f9020e) (w 0x6dc0f984c3024e 0x88410f8185034e 0x117c0fd819f0422 0x1044212846b081e))) (q (q (w 0x8a4168406f88da 0x138403783f481ef 0x123c1a0830d0142 0x4842c0846b081e) (w 0x224069406f854a 0x55c276806f01f3 0xd7c28684d909c6 0x16042368411084a)) (q (w 0x16140b382a50242 0x3a427a822f028e 0xd741c982fd0606 0x1082037c23f06be) (w 0x15a2074c44b0972 0x149c21041078366 0x12ac236416781b2 0x10d20eac42502d7)))))) (q (q (q (q (q (w 0x10820f9c13b0a4e 0xc0416642118a3e 0x103e1e784ec8727 0x4ec0b3406f80de) (w 0x138c01f808902cf 0x13d4090806f02ae 0x108201fc4d1047e 0xf54276406f88fe)) (q (w 0x11b61e6850c8823 0x109423fc4ab0871 0x41c2c183f08a4f 0x1434225840d086a) (w 0x143410b83cd0aaa 0x51c0f784e1079a 0x13b40ab84e306be 0x15520f7c22f07aa))) (q (q (w 0x7bc24384170892 0x13b40ab84e30276 0xfc26884fb07aa 0x7be2598422807f) (w 0x884206c0d308be 0xf6e1ed81dc882f 0x592211c08501b1 0x13ea225c13b06ee)) (q (w 0x14ec0e44487879a 0x15c61ea84fa8a77 0x16120dfc1bf00e5 0x104427d457f879a) (w 0xfbc23684fa8b07 0x1e42a9458787b2 0x10ec29283410896 0x12cc24a84b9091e)))) (q (q (q (w 0x944235846f08d2 0x1362225c3770452 0x1e404680dd025a 0x125424e8356891f) (w 0xb441e28483071a 0x12e421a8163034e 0xa9c261848f0a4a 0xddc1fe844b0532)) (q (w 0xc341f5813b0452 0xf6c17084f509c6 0x8bc0a382ef0176 0x55c19d835f06ba) (w 0x16121abc03f03ce 0x11a412883cd054a 0x12e424c856c871b 0x138c1148377071a))) (q (q (w 0x55c1ab84fb09ea 0xa4c2c34357845e 0xd5c1f082ef0492 0x79c1af835d0056) (w 0x45c2704357807e 0x7ec10b845f0442 0xff421b83f50966 0xec419d81b3020e)) (q (w 0xb5a1c6c57f028e 0x10e404b84ab0912 0x16141f5810703ba 0xe341e6830d0a1a) (w 0xbdc1f084fb09c6 0xd7c1178147047e 0xd7401f81e702ae 0xcc427242d786ae))))) (q (q (q (q (w 0x10ec24a846f079e 0x14842b5430d820e 0xbdc0f483e08663 0xa4c0cf824902ba) (w 0xf3428683ef07e2 0xd7c1ae802b09f6 0x14321abc2d7007e 0xa041f88509061a)) (q (w 0x5742718181033e 0xbbc1f081e9032e 0x8bc0a38357047e 0xfc1af835d0056) (w 0x70c1aa419785ae 0x157c22f849d043e 0x80408b84b3092a 0x1604270846b08de))) (q (q (w 0x161429a8373054a 0x13d4114840f0a1a 0x13b401f822f047e 0x160c0cb83d905ae) (w 0x14ec241403f85ae 0xa0605d82e0832f 0xbdc1f782930491 0x57216bc3e105b2)) (q (w 0x67c16b81e703d2 0xb5e015850d07e2 0x882186c3d509f1 0x146c06943578a5a) (w 0x284089808903a6 0xcdc19284dd09ce 0xfc40fd814707de 0x132c19283ee871b)))) (q (q (q (w 0xfc1af8583071a 0x13fa1c6c35f0ae6 0xfbc149824905e2 0xac1c683e105b2) (w 0x143401f835f06ba 0xb5e1ae835f05ae 0x13fa16cc40d0445 0xfc16b850d07f2)) (q (w 0x79c05981dc85af 0x1c00280ca86bf 0xe3619182de8197 0xb8a1f8c31f05bd) (w 0xcac1f9440d8182 0x3460ea80d08657 0xae014802b03bd 0x7561cf83a1085d))) (q (q (w 0x3821cfc19f02bd 0xac1cf43a18046 0x2ec17181df03ba 0xc7c1828348873f) (w 0xb8c1ae81de886f 0x12ac24d435d8176 0x38400880dc8873 0xfec1bd83e08023)) (q (w 0x6660cc85368877 0x95a225c02506c9 0x1024001446b8552 0x11be01e82568813) (w 0xb82241c2150a85 0x119c2324489864a 0x119e24181dc88cb 0x6d626181b50a11))))))) (q (q (q (q (q (q (w 0x14ba247c35b07dd 0x2ac276449985e2 0x8a427a40ab89c2 0x12661fd84988937) (w 0x14ca255c04b0a95 0x101400144b385d6 0xe2018002880b 0x5fa201c43f02fd)) (q (w 0x11cc135417f8886 0x110e23a826a887f 0x9aa239c47904d5 0x12f4218426b88f6) (w 0x109e24a84268863 0x100a21fc4b5087d 0x12dc2214403896e 0xe25180028887))) (q (q (w 0x10620bfc4a302fd 0x122c20244198916 0x11ce2458472880b 0x72a215c4590855) (w 0x4ec0e344598276 0x11e60fc84d888eb 0x5a223ac53908e9 0x11ee09d84f5007a)) (q (w 0x122e0b9818d0289 0x12560ac83830956 0x95a0e3c52b038d 0x8441694257854a) (w 0x15f2251c0d90423 0x54422944ab8546 0x51c0b141518296 0x26e04d83fe88a7)))) (q (q (q (w 0x12d614e82a304d5 0x88a189c313067d 0xc20d44b78366 0xbfc1664003815a) (w 0xbfc188833e859b 0xc4e17f83128837 0x12e603e809901a5 0x1462258c4b1067d)) (q (w 0xa8c1a144bd8476 0xbc04f80d68547 0x26e052809a89f3 0xab6156843f08f9) (w 0xffa21fc0350845 0x40a23ec47700fa 0xd820c7c18f0322 0x85c2704191847e))) (q (q (w 0x148603e82ce8a37 0x5a2292c42701a5 0x782293c0d90a4e 0xf2c1d141e1818a) (w 0x115c10543a387ca 0x90406382e28417 0x115e232821e8483 0x10bc25081ff0745)) (q (w 0x12ec1f243a38886 0xc7428644438442 0x10fc1ff44a189c2 0x11ca21fc4f90972) (w 0x11da25dc3190622 0x1412188c3190622 0x31428e44f987a6 0x36428783408a57))))) (q (q (q (q (w 0x14be05084ec8a5b 0x8ae15d822b04d1 0x14ce13e822d04c9 0xd941b081a102b9) (w 0x146028822a82bb 0x56133801504c1 0xeaa115c22d04c1 0xfcc1f782618346)) (q (w 0x6ec033807284cf 0xc74103844280cf 0x944145834080e7 0xc6c1a041bb8536) (w 0x110e21080d28517 0xd8a29ac32d05bd 0x14de1f1836105ae 0x14ee1ad82950495))) (q (q (w 0xc9a2a1c0250495 0x9ca174c2e9016a 0x8c225454b857a 0x77c01180de8897) (w 0x154e05d82e28047 0x92a1ddc2ab0775 0x157e17182e10526 0x15ce1b0803f06c5)) (q (w 0x11aa17cc2f907c1 0xb041e4446b8076 0x15f611482d28793 0x34a292c52508a1) (w 0x14c2ad42118422 0x160604180d28ab7 0x7222c3c12101a5 0x8fc1324589811a)))) (q (q (q (w 0x8ae00a822a8b17 0xb8a2c6c415093d 0xc9a149c2e10526 0xdfc13e432785ce) (w 0x7c41f9458f847e 0xb7c01482e083e3 0x80408b82208b23 0x165612383648b27)) (q (w 0x165e01382eb05c5 0xd9401382e705c5 0x4bc1a44599848e 0x65e0cb82d08b37) (w 0xee217dc32105f5 0x165c1b2459d8366 0x165e1bf823f02ba 0x5ca2cfc2c104d1))) (q (q (w 0x12407045a182ae 0x8a2d2c0b70b47 0x942a94023816e 0x154e02d80e0804b) (w 0x169e11f838306c9 0x8b20cec19d0759 0x79422640198032 0x131e09084c68b53)) (q (w 0x16ae040808f0811 0xabe15782b704e5 0xeaa087c10f0b01 0x76a0d2c1a5052e) (w 0xd741cf429782ae 0x5560638154856f 0x9221aec03901b1 0x14da2c0c363052a)))))) (q (q (q (q (q (w 0xbd41f045ad874a 0xa8e18082a28b5f 0x14a22d6c37b0b59 0x15242b545b18162) (w 0xa0c00c456b88a2 0x16c617685b08033 0x157a2c7c2eb0b1d 0x1424a455f8012)) (q (w 0xac6158854a892b 0x1252039c11700e5 0xc04135404b8096 0x5040e5449585fe) (w 0x72c2c683548283 0x2400280948a97 0xafc1598272812b 0xd0413c833e8567))) (q (q (w 0x40400f840884f3 0x22c077807f01fe 0x3fc00f810080ff 0x1fc04085ab01ce) (w 0x9e4143826b0856 0x116c218833f0682 0x10ba00fc4630926 0xd4a03fc2ad035a)) (q (w 0x5f41d183b50766 0xb2c143801f02f6 0xc4c19f834104f2 0x117423185110926) (w 0xc741f2821f0ade 0x12fa00fc207022e 0x45c103801f08ae 0x22e15283b8803f)))) (q (q (q (w 0x39e18782ff0961 0x3be14d823104a1 0x158a07fc0c105c1 0x40611484810872) (w 0x4e0ba801302e1 0xa3c12583a5058d 0x5660ac859482f7 0x5a20bec1f90b11)) (q (w 0x9c1d041ad8276 0x81e05d80e0804f 0x8c60fa81f7088d 0x71a13cc42d0439) (w 0x48411042878276 0xc3e10b832a858f 0xcae171854301b5 0x88a1a9c39b085d))) (q (q (w 0x8a42b241c38386 0x7741f582e08737 0xe29080028743 0x536220814d07fd) (w 0x29e04e80a70811 0x8721d1c54d0495 0xc041a143b3835e 0x8140ff8444876b)) (q (w 0xf9602e80ec840b 0x154a1f5c2290ad9 0x8a4205442b85da 0x10b604783fe8817) (w 0x73a0a8c151020d 0xd9222bc13b03f2 0x7dc0e7415b82b6 0x80c22041398272))))) (q (q (q (q (w 0xcc129445b83fa 0x2dc0054237846e 0xe5e1cb859c897f 0x14460fa81f70889) (w 0x10ba267c089099d 0x8340c245538406 0x158416845658426 0x145617985148ac3)) (q (w 0x169225fc4bf09d9 0x21c20442f385e6 0x16c28a407d80fa 0xe042c083648a2b) (w 0x1606178844c8adb 0x162609782f501b9 0x2a248c4910771 0x14122c6c0b7015e))) (q (q (w 0xfec1f0459587a2 0xea429b45a5870e 0x11c00543a98702 0x8b413445b380a6) (w 0x16d6299826d051e 0x5122dbc465095d 0x5d40c6856d000a 0x122c0ba45b982e6)) (q (w 0x3e00782d08917 0x16920b5c16b04a9 0xbdc226425585ea 0x29e053826a8b77) (w 0xfd22dec3f908d9 0x15b20d2c10b034a 0x120c0ed43f582ae 0x12fc2d081430907)))) (q (q (q (w 0x55c2a680af0b66 0x143428284ed0702 0x7a41e683d107aa 0xa9411a85608b7f) (w 0xeec26142358452 0x16840b88059034e 0xb4409b83510936 0x14e428f84a90aaa)) (q (w 0x25c0698421084a 0xe040ab81e50a9a 0xf542c2850509da 0x22409083cd07a2) (w 0x16f427f85bf09a2 0x7560fb81d482e3 0xd4608f82ab0685 0x9521ddc3ff08b5))) (q (q (w 0x44c069425583d2 0x65e11481968953 0x16e22b0c53902f9 0x7940ab83f50896) (w 0x16f62ca85b98702 0x104416a81e50b02 0x85c1af45bf82e2 0x65e044819686bf)) (q (w 0x16f22ddc1e90b75 0x5c426885bb05aa 0x8d428445bd8822 0x16e417c8505070e) (w 0x93c1ea84ed03ca 0x16fc27f817105aa 0x8d62de8089019e 0x5d40cc820f08d9)))))))) (q (q (q (q (q (q (q (w 0x148c0ed825b0b42 0x16a41e8850502ae 0x13d41c4817103ca 0x5d20b8c411046a) (w 0x5d60ab852304b6 0x8820ccc2ab0771 0x1252107c123036e 0x7942a642358b56)) (q (w 0xee617a834a85f3 0x1502051c0a30951 0xb3a24ac13b0452 0x11ba254c13b0a7e) (w 0x47c1ae42a7854e 0xd761a782d0823f 0x139222cc53908b1 0x1164210453f87a6))) (q (q (w 0x159408540a38146 0xe408e85268217 0x11d422e821c8073 0xbd4097834c8b73) (w 0x9e613c817c8b7b 0x144221ec0330879 0x15d412b45bf8356 0xd4e1cc835284af)) (q (w 0x158a08cc1190aa1 0xe0c0ba439986da 0xe0e17b83e082eb 0x158e1bc83710a05) (w 0xb4429c834f0aa9 0xd3e06984210a3e 0x5c21aec35d0395 0xdac0b8455586e6)))) (q (q (q (w 0x47401d80d88b83 0x16be0f485ae8b87 0x98a0b1c36f02c5 0x5a200cc0e30032) (w 0x23426a425784ae 0x6bc0d5844684c7 0x120e0ab8482888f 0x72a04ac12f0129)) (q (w 0x34a0e5c09d0a4a 0x7cc0b444d58a26 0x7600e815283e7 0x7dc0c984030866) (w 0x12441a0415383ea 0x144e28780d28923 0x149610f85bf0441 0xa429145bf840a))) (q (q (w 0xb1a1fac38107ea 0x1716069842708c6 0x10920bfc17f0415 0x170c01d82a902d6) (w 0x6be0d7820482d7 0x75c2b281430b41 0x2f606180bd0016 0x88a061c5110391)) (q (w 0x14420d7c21f035e 0x5e62df81af02f2 0x7dc0e781890445 0x6be10282c68313) (w 0x11941e381c302d1 0x19603280708387 0x1e40b48557039d 0x72607080dd005a))))) (q (q (q (q (w 0x6060c081830431 0x158c279836f09e1 0x73e1e584d28307 0x81627e83cb0a01) (w 0x82e08d81f9050d 0xb8a10fc1e703bd 0x75c1f942a985de 0xb9c19283e1084b)) (q (w 0x14ec24c83aa89e7 0xb7c2c88215052a 0xfe41f083f307de 0xb7a1d5c2e7064a) (w 0xd8211dc2e50476 0x5240a642e586fe 0x13f61e7850c829b 0xfec284450187f2))) (q (q (w 0x6cc105455789fe 0xb6c01582488417 0xd8c1b281df074e 0xe9e2c8824a8493) (w 0x8ea29ec53d01ed 0x304005423b8646 0x6ac15640c7818e 0x7e400f41a98352)) (q (w 0xaa401f81de855b 0x10ee17a843a8ac7 0x57c0118095004d 0x9540ee81df033e) (w 0x1682011c1e705ea 0xe0a013c1e50702 0x16861fb8383870a 0x10b2119c23304a1)))) (q (q (q (w 0xa3c12542518102 0x16fe0448494885b 0x171e09081b30a4d 0xeb22e4c2e705bd) (w 0x6861b283610342 0x16421b0c3250b91 0x11403245cb8646 0xdfc11e822a808b)) (q (w 0x1ec09d81ca80cb 0x58e0d9816280f7 0xe320e5c32f05c1 0xc7c170438d848a) (w 0x152e09d854a863f 0x9e626c847904f1 0xfe41d5848f05bd 0x12221d5c32505ce))) (q (q (w 0x75c170448f89e6 0x116c11041d787e6 0x9b4148806488b7 0x1242032c2e50342) (w 0x16222e6c1b30242 0xa942ce45898122 0x2d406281ea8b9f 0x1724216834a83d7)) (q (w 0xc8e17383230b96 0x4f609e80870a4d 0x8fc1bf823b0341 0xbc41bf83e08343) (w 0xa7e14f833c885b 0xffa1d3c3a70a69 0xa0229ac0370062 0xa3c28c428185da)))))) (q (q (q (q (q (w 0x3d617780f4851f 0xe4a0c6c18d0905 0x3040ef4227844e 0xa26144842e8727) (w 0x5ea241c29b0515 0xfa41a383490262 0x68c1d6417b87da 0xfb628f80f6875b)) (q (w 0x146627181e909a1 0xa4c171825d0a85 0x11615d804484bb 0x15b400280470915) (w 0xaee1c082f705de 0xeee04c809f0775 0xffe04c809f07fd 0x56a245c3ad06c5))) (q (q (w 0x173c27f415b848e 0x91e28484e309ea 0x55406083a30819 0x153412582e28747) (w 0xcbc07a454382aa 0xaa605d82a881eb 0xe22a5c36d0a95 0xa4c19540398362)) (q (w 0x4f601a813c8657 0x1aa03fc1a900fd 0x1ae03a80710336 0x1f2038c08909a1) (w 0x1d606c80d7014a 0x161a052c2a10769 0xdc018809b08fa 0x48423b826b00ea)))) (q (q (q (w 0x112018c30105fe 0xc142cd404580c6 0x79c21d802280eb 0x66e1e584f08047) (w 0x79c059851d0a19 0xfbc1ad85048167 0x13ec19282df07a6 0x14341fc83e107aa)) (q (w 0x14120d4c2f5079e 0xd6e11f82a18796 0xc9416f823f09f1 0xed617383cf0a1a) (w 0x13d221dc53d0a2d 0x91427c4197832e 0x10dc1838272848b 0x5ac26181310692))) (q (q (w 0x92c2d6850906e6 0x11e41fc8089048a 0x8bc1738591032e 0x5ae19284f50b92) (w 0x74c072818b0299 0x107407880f3038a 0x11e408881ed08aa 0x4ec10c844908a2)) (q (w 0x13840e8851902fa 0x3960fd84d9011a 0x3941f082590a75 0xfcc00581a3001a) (w 0x164404b80b107de 0x3d403a82e107e2 0xbf413f828f04e6 0xc941fc83490772))))) (q (q (q (q (w 0x1422072c4d105ce 0x6c40db84e304aa 0x5f429c845d0436 0x138426184790402) (w 0x4bc094813309b2 0x39626880e5021a 0x13ca078c3b502d5 0x6140bd818104b2)) (q (w 0x7c403b81a301d6 0xbec1f783f3020a 0x9cc17083f10b22 0xb9c1928347051e) (w 0x3c4276407787f2 0x164429d84f301d7 0xfbc1b082e70912 0xf82078c3f9064a))) (q (q (w 0x39427681e70756 0x3961fc82e709a2 0x1b424481eb0269 0xe142cf83c902de) (w 0xc1c14182850932 0xabc11f834704ce 0xc941fc82e701e2 0xd8413780e5019e)) (q (w 0x3ac072406d84da 0x13d403785c281d7 0x39406780710476 0xa3c1a581310986) (w 0xfe4173830504e6 0x123a037c2fd064a 0xc2a072c3f905ce 0xeaa078c2e7063e)))) (q (q (q (w 0xc941fc80e5084a 0x1be03780f101d6 0xb9c03780770691 0xd2a037c32507f2) (w 0x1bc036834904fe 0x1b617383f9064a 0x234037c4790add 0xec068846a80ef)) (q (w 0x1584210810e8077 0x4c409584d909c2 0x224086803b0986 0x9cc02f806a81a3) (w 0x92c06283f10566 0xf4427d83230a86 0xf7c1eb83dd009e 0x142406883810a0a))) (q (q (w 0xe2427a849b070e 0xea027c00506ce 0xd9c02784c3023a 0x2241c385090936) (w 0x2a01dc38909ea 0xf7419181550746 0xf7c1c0838907ae 0x13b41e8803b09f6)) (q (w 0xe1c28480d107a6 0x13d424d83810a0a 0x14ba01dc3670712 0xc9c14984e10a86) (w 0x25c1ef838907ba 0x5c427d403b8076 0xee1b3803b009f 0x37a02fc367009d))))))) (q (q (q (q (q (q (w 0x97412580e1012a 0xf7402f82e30526 0x13441ef83810712 0x1dc26c405f8076) (w 0x1ba035c10d025e 0x1be26c82090222 0x1ac071855b00f2 0x16cc276800b0412)) (q (w 0x2ec05c850d09c2 0xf7403682e90162 0x17c01d84d107be 0x160a01dc367009e) (w 0x156c2d9858d0162 0x146417a812f01c6 0x234044807109b2 0x13ea027c4e300f2))) (q (q (w 0xf2c286405f87a2 0x17c03bc06d00d7 0x2f40f28296812b 0x2f600380cb019a) (w 0xa5c1fc83fb0915 0xbc42d481e502ae 0xec2da84110197 0x1405e40cd85e2)) (q (w 0x13ec067803b019a 0x14e428f835c819b 0x33401680d50842 0x13b2066c4fb02e2) (w 0x33411d83b50196 0x1b427e40cd8076 0xa5c2d2848a81a3 0x34427681e502ae)))) (q (q (q (w 0xec173806d071a 0x13ec1fa841081a3 0x32a066c0cd01a2 0x13b429183f5047a) (w 0x13b2065c03b0352 0x146406580bb0352 0x25428280cd09a2 0x150a027c4e3009e)) (q (w 0x14a41e784ed03ca 0xb9c027829309c6 0x1434150806d0a1a 0x155c2c0409580da) (w 0xcec1b5836909ea 0x25402f40cb82e2 0x3362aa855680bf 0x17c28282f90821))) (q (q (w 0x138c027809509f6 0x13ec19384e0809f 0x79427680a90142 0x13c04b84e30a32) (w 0x2c2c4806e80bf 0x134406e801100f2 0x16642a684ed0142 0xd1427083cb0a0a)) (q (w 0xb8419383e10a1a 0x1be04b82e700da 0x25627d80cd09e9 0x145405582f90541) (w 0x16bc1fc850d012a 0x1bc27d80970676 0x32c28240958076 0x134405484ed05f2))))) (q (q (q (q (w 0x17c03784fb012a 0x138c01d804f012e 0x13e1bb81ac8077 0x13ec02fc1e70821) (w 0x93400c406f80da 0x3dc27a842d00aa 0x13b42a480b70b1a 0xec22b83d508a2)) (q (w 0x234037806d09f6 0x9cc1a6830709b2 0x6617a83290642 0x7ec23f845303b5) (w 0xf540e2844f09da 0x2340d8847908ae 0x4bc09984d90986 0x15d423d4095821a))) (q (q (w 0x126c0da84c308de 0xabc15e82bf09ea 0xd9c04a80190532 0x9cc03783e10276) (w 0xbd401d83290642 0x125200cc06d09f6 0x1d427a84d9011a 0x9fc130827306fe)) (q (w 0xee41a48291077a 0xfcc1f7803b07c2 0x4ec1b3809505ea 0x13ec17a803b07c2) (w 0x13ec02f806f80da 0x25200cc01900da 0x79c1f0813b06ce 0x13ec01d83d509da)))) (q (q (q (w 0x142203ac2f500da 0x72427681b30046 0xbd401d847907aa 0xec09d806d09f6) (w 0xbd403a83e106ce 0x100402740238032 0xafc27a81b501ee 0xc1c2de825f0562)) (q (w 0xca419082730046 0x3840378079005a 0xbd401d83e101ba 0x13ec02f80750032) (w 0xf4c276401980da 0x103a02fc5050047 0x143401d8161056e 0x121c17a83e10032))) (q (q (w 0x103a037c0190a1a 0x64286806f03ce 0x2a037c5010033 0xbd40f382f30022) (w 0x143405d848680eb 0x1434207801907f2 0x1d2046c01907f2 0x88423c810d0b12)) (q (w 0x11840f381b3043a 0x87c0a3810708fe 0xcec00c85570076 0x2560fd81dc80eb) (w 0x150203ac1e700ea 0x28603c849b0276 0x9e2054c1e701ba 0x1d404a80a9025e)))))) (q (q (q (q (q (w 0xbd403784ed03ce 0xcec00c85570366 0x15c200cc08d0076 0x1be1e7850d00da) (w 0xec03ac5bf09e9 0x13a046c01909a2 0xfe4187404f878e 0x14340628486812b)) (q (w 0x2a603784ed012a 0x14340548327090d 0x25603784ed012a 0xd6c20680150015) (w 0xb0403682410a1a 0xe1403784ed05e2 0x13ea037c08d0a12 0x254270806f0146))) (q (q (w 0x64268803b00e2 0x9a401681f280df 0xdd409d8541044a 0xdfc2ca40958366) (w 0x130c16180950147 0x1bc09d83750072 0xec00c84d105e2 0x1dc04ac4fb011a)) (q (w 0xec40d0808c80ef 0x1412036c06d00de 0x1b604a806d00ee 0x66036801900e1) (w 0x1b60ab81750491 0x138c1ba85ad0a11 0x1252037c46d0b2a 0x165203bc577046a)))) (q (q (q (w 0x2361e6850d0b5a 0x8dc019804f08e1 0x14440ca8246809f 0xf1c23a84ad0ad2) (w 0x3bc23884690826 0x13c202810100ee 0x8a42a0808f0102 0x6427f806f049e)) (q (w 0x4ec04685090366 0x28c27a404f89c6 0x2cc2704077809e 0x13b400c84ff062e) (w 0xa8c053409587aa 0x27420280c28147 0xe7424b84d5082a 0xa742e68341051a))) (q (q (w 0x234284806f062a 0x22400c84ff0242 0x2762718035005e 0x1ee135807b0811) (w 0x1ec180827b0955 0x3e203dc08901ce 0x147c214848d0146 0x27403d82d1090a)) (q (w 0x6cc037802f006a 0x22407384e30a12 0x6427f8121011a 0xbc09d85c6805f) (w 0x1bc00c84ff0112 0xbe271808d0a12 0x45c00a82990921 0x138405784bf05ae))))) (q (q (q (q (w 0xfa41af81dd03b6 0x2541f08573072a 0xbc26881e705ee 0x143402784f50b2a) (w 0x14240d98077079a 0x1bc1ea84ed011a 0xbe00c84ff09c6 0xdcc27a403582e2)) (q (w 0x1042027c4d10b76 0x14142b983e9052e 0x6427f83fd06d2 0xd9c1d881610a32) (w 0xd60178035009e 0x1704282404f8afe 0x13d41e6850d0b5a 0x1464268804f0706))) (q (q (w 0xd4284802f02c2 0xbe404b834e806b 0xf541b484ed0a0a 0x13fc28481710242) (w 0xd4044802f0032 0x10c005402f811a 0xbb42d14035809a 0x10fc22d40438172)) (q (w 0x9b41388308809b 0x18603081be809f 0x36406b809f00f9 0x12e413584770a6a) (w 0x1be18980a50906 0x1ba018c1bb0061 0xbc27d406f822a 0x1ee18e84b080ef)))) (q (q (q (w 0x4400585b1073d 0x2ec17680430856 0xdf411f80148087 0x1f60fa8516802b) (w 0xb8a046c2eb0b15 0x6427f409583b2 0x6740c68026813b 0xd8c0ba829504b6)) (q (w 0x55c0f283810a46 0x11341f483ac813f 0x148c1b1809f052a 0x55c0f2838103b6) (w 0xb6c1f483e0813f 0x153414a83f5075a 0xe040ed852306c6 0x13b404f815703ca))) (q (q (w 0xa9c0e18470813f 0x5a201ec03d0246 0x12dc110810702a6 0xdd409d845d086a) (w 0x8fc03240a38366 0x1342032c37f05d6 0x28a053c4ed03ce 0x89404640a988b2)) (q (w 0x149c28f802d05a2 0x22409d83750146 0x1d41bf81210366 0x142404f835909c6) (w 0x19203ac0a700ee 0x15cc16f83e107ce 0x1961bf82eb047e 0x13b2046c09f09c5))))))))) (q (q (q (q (q (q (q (w 0x1d626880750ac6 0x13b403a80bb09a1 0x48404480a880eb 0x1d42848359013f) (w 0x7fc2dc4075811a 0x1d403b408d83ea 0x20c08c4075813a 0x2f40a2408383f2)) (q (w 0x8fc12d81bd004e 0x1b4124854d0052 0x55c1f082bb06ca 0x1d41bd84ed03ca) (w 0x27401f8094804f 0x8fc1f0836509da 0x1dc03a837b05d6 0xfe17783e08053))) (q (q (w 0x13d42df84d103ce 0x13b403b84e30052 0x9e013807506f6 0x56c1e080130015) (w 0x27403a837b0ae6 0x13b40f28393004e 0x27405d85628053 0x1342036c4ed03ce)) (q (w 0x13ec03680958b7e 0x55c014406d89ea 0x13b427d806d09c6 0x540634029879a) (w 0x15cc1df80770a52 0x2741bd802907b2 0x5603a802709da 0x9c00a83b10b09)))) (q (q (q (w 0x124c018401580ea 0x129c25684290aba 0xedc013c121095e 0xa9411483730a8e) (w 0x16b427e40298242 0x11e40e34031802a 0x704071810d025a 0x69c09b8143002e)) (q (w 0x2c029801302e6 0xb7c17082d70162 0x16b429b83a907ce 0xbbc0f483e10a1a) (w 0x541e7838102b2 0xa9a009c07709a2 0x15c400a40178736 0xd5c0a4851080db))) (q (q (w 0x138410081170b72 0x4b406d8097016a 0xb401984050986 0x95c040808f007a) (w 0x2840368229092a 0x14240d9820b09b2 0x13d41bb813b0062 0x54009809d09c6)) (q (w 0xc417780768063 0x165c03b403189a2 0x54009806d83a2 0x112c13240138062) (w 0xfb422140318486 0x1dc17584f480eb 0x108c07481408143 0x7d421d4037806e))))) (q (q (q (q (w 0x21401b40a38112 0x2160fa856e806f 0xdfc17283bf0455 0x141168030814f) (w 0xf8405382c8800b 0xa441b2816d00b2 0x140ae82e50456 0xc61bf801503a2)) (q (w 0x14a416f832f0191 0x14cc003827300ee 0xb9411582910062 0x4c067801503a2) (w 0x1da002c37f000a 0x1432002c005047e 0x2fc005400787ce 0xb7c02b85ad0672))) (q (q (w 0x14a411f858f00ca 0x9bc136804b00ee 0x5b42c74031800a 0x1403b804b8b4e) (w 0xc600a830d0062 0xf8416f83cf000d 0xc411f804b0322 0x16002837f002a)) (q (w 0x64002806d0029 0x1d2002c24f0142 0x6ac05184410136 0x151c1c780270116) (w 0x142415283730052 0x138c1c08572800f 0x4c00284f50b7e 0xe541d28006804f)))) (q (q (q (w 0xf3c01b850d004e 0x22427a80150242 0x16002849b0026 0x1e08f850f06a1) (w 0x66c002c0050139 0xf2c285401389ee 0x133200ac0050a06 0x53c0b14027839e)) (q (w 0x9c419683a68053 0xde1e984ea8063 0xb3a025c43906a9 0x1234037406584a2) (w 0x12c240406d8842 0x12e2be822906d6 0x94a03ac30309b1 0xc6414f40218042))) (q (q (w 0x22e0bb84e280ef 0xddc00bc229002d 0x11e02384e28137 0xbbc00280b10abd) (w 0x137408984ca8147 0xccc13940a7898e 0x12d414540a9865a 0x45c0fb8231085e)) (q (w 0x11609380448157 0x3a057c1210b89 0x6c401e400f810e 0x21e0f484e2807b) (w 0xe1c27140b187c2 0x2de0de84e28167 0x138a05ec38909c5 0x6e427140bf83ca)))))) (q (q (q (q (q (w 0x16602c84e28187 0x138a02dc05b09c5 0x78c271405380a6 0x15e02b84e28193) (w 0xe2a065c16102bd 0x26429a40cd82c2 0x33e2b585168133 0x30e05b80c30309)) (q (w 0x10d4019802102c9 0x63c144402188d2 0x40c18984170682 0xcc14e85528067) (w 0xc4c20f84310682 0x4540698429092e 0x346048800a8067 0x34206ac1f70765))) (q (q (w 0x2ec07080dd004a 0x85406540118022 0x2c2d8839303ba 0x37c02a805b0092) (w 0x30c1e240258176 0xb8c015824a8093 0xa4c00280bb03ce 0x2cc1fb80b08057)) (q (w 0x2c60cf80ca80ab 0x306060839303ba 0x30e2b2810900c1 0x22e05980b70115) (w 0x11e02380530015 0x14e19b82170349 0x81a05bc44704d5 0xa7414540c98192)))) (q (q (q (w 0x35e0db819881a3 0x376062812700a5 0x132071c0c503b9 0x10f2026c0fb014e) (w 0x31402940a78472 0x6cc09c804c80a7 0x138402984ec81cb 0x294241847280a7)) (q (w 0x64c00e40a58626 0x7609d856702d2 0x1112073c51b09d9 0x772052c1fd014a) (w 0xa941cb40e9818e 0x18419a810a81d7 0x49c06282b500d2 0xbbc05d802a80c3))) (q (q (w 0x14b404c80328057 0x6ac05b84410636 0x484152830105fe 0x7bc249806e80d3) (w 0x1a2037c45f08c6 0x1a6037822101aa 0x22403781890149 0x108429c82030242)) (q (w 0x48407c8429092e 0x484042806880df 0x38c27040698112 0x266276850d01ce) (w 0x3423381870775 0x7ec03780e9012e 0xac268400d80d2 0x13b405f8099001a))))) (q (q (q (q (w 0x35a006c50d0a12 0x362034c20f0b6e 0xffc28f81ef001e 0x1494057845d08be) (w 0x2142398477016e 0x732037c0890242 0x11741ff8539027e 0x10bc118822305b2)) (q (w 0xa7425a8477016e 0x382042c1210112 0x9f2052c125016a 0xe8406382dd00ae) (w 0xbac05e80bf07c2 0xf2c00640578152 0x1428284f507a6 0x3442a9806e801b))) (q (q (w 0x118c24b807d0312 0x108421384290a72 0x25c268807101a6 0x2641f083a10502) (w 0x142427680bf00ae 0xf4c28682eb017a 0xc0417f80050a0a 0x138402c80a48153)) (q (w 0x45c261851909a2 0x16617581230242 0x3402c83cb0151 0x3600280750a0a) (w 0x1661f080bf0045 0x1384044854500d9 0x13d405f849b0a56 0x1428280230a1a)))) (q (q (q (w 0x146401f84d080db 0x2cc1d8858500da 0xfc00282a0807f 0xec42c28058807f) (w 0xbac00285050166 0xebc024403f807e 0x8342b282b90722 0x72c0ee82730426)) (q (w 0x2fc06282e30526 0x12617580b3000a 0x1428283cb007d 0x75c1f0400d801a) (w 0x3f428882d8807f 0xc6c239806f0406 0x1ba02cc0890242 0xd4c1dd8491053a))) (q (q (w 0x4f40fb81f50066 0x6cc04481210aa2 0xf1c0a8403386de 0xa1c24f81f703ea) (w 0x42036c1b30732 0x1412008c2ef03ce 0xa402940a5800a 0x127c0868117078e)) (q (w 0x142409d839900da 0xf942a740298a1a 0x4b401a80db016a 0x28c018803d0986) (w 0xbbc03c800509ea 0xf2c0028028806b 0xa6165808f0102 0x494008c0bb0021))))))) (q (q (q (q (q (q (w 0x6cc02c8032807b 0xcc06e84e08067 0x4ec1b780390986 0xce1e984ed0a1a) (w 0x12b410184930155 0xaac1a9859d00d2 0x154426181f703ea 0x4404c810d025a)) (q (w 0x13b401984d103ce 0xdbc18082ff000a 0x212014c02907a6 0xa74037820303fa) (w 0xf2c01485088067 0xa6052800d00ea 0x894134802d02cd 0xe1416280538a96))) (q (q (w 0xe427a80a10986 0x1c426880950242 0x75201cc13b06da 0x6c400f8073011a) (w 0x4b409284c309c2 0x7e1e984ed0022 0xbf424d80350a95 0xc0400f850d06da)) (q (w 0x79c011403585fe 0x7c28680350b42 0x1d418082ff0072 0x3600680a50052) (w 0x2c07f80c303c1 0x14402280670196 0x184093827300c6 0x1406281cb058a)))) (q (q (q (w 0x24060401f870a 0x3404e4009800a 0xbac05e83e0801b 0xa8c25d833e8053) (w 0x10a4231849702f2 0x12341a84035884e 0x429080410a3e 0x6c20c8407015a)) (q (w 0x147c00780028003 0x6c000817908ba 0x48401a80d901f2 0x224090807b0112) (w 0xd0c18980328003 0x6ba001c1210546 0x1dc13b84bb00fe 0xb4c19f83430836))) (q (q (w 0x118c24b818900fa 0x109c21485390a3e 0x3e04481210842 0x1194214841501c9) (w 0x8ca00dc003092e 0xdc400b40338536 0x100c219801c802f 0x12dc0fe820303ee)) (q (w 0x11941e385930442 0xde41528343092e 0x33a00ec1170366 0x4842bd403583f2) (w 0x134400685090112 0x15e201cc09d09ea 0x32406f810d00f2 0x21c177840f0176))))) (q (q (q (q (w 0x143415280a3008e 0x81401c800d0a12 0x15642a34041800a 0x26427681170176) (w 0xa9428283d30452 0xf8c0518047000a 0x274284808705de 0x6401c800d0082)) (q (w 0x46c198404189ea 0x135c01e84de808b 0x7600284e9003a 0xcf411380650621) (w 0x147c2ae8493014e 0x3ac25284a7095a 0x4b4008403d854a 0x13bc26d84c50023))) (q (q (w 0x11400e8017007a 0x140c182a509fa 0x10400c8005040a 0x7600a800d0072) (w 0x136201ec00509f1 0x11427684c30022 0xf428282a5002e 0xf82008c09d000a)) (q (w 0x2ec0f380cd0742 0xdc00bc2ef000a 0x3400e80110a06 0x460208039000a) (w 0x13c400980170a7d 0x1401c80410022 0x13bc00084e68023 0xff401480bf0992)))) (q (q (q (w 0x4412782d509fa 0x600a8019001a 0x22404b85130005 0x48401480990742) (w 0xf8c276809d017e 0x3401e84d105d6 0x628480110002 0xf2c002809f0999)) (q (w 0x133c254400389fa 0xe000800d0006 0x134083814b02fd 0x11742108435058e) (w 0x154422c81f703ea 0x142c09081b30112 0xcec00184d30a0e 0x27400084fd000a))) (q (q (w 0x37400d84e08007 0x20c00384d90986 0x1e284833b0112 0x1c009c00500bd) (w 0xc268809d000a 0xff2000c00d0002 0xe04380290076 0xc00980570501)) (q (w 0x1e03580a48007 0x11e404982410015 0x2403c810d0aa2 0x4c0f380250086) (w 0x1c284800305d6 0x119a000c0110002 0x4dc01680970116 0x126c02584a30422)))))) (q (q (q (q (w 0x141401180bf0112 0xe090800509ea 0x1c001809509e9 0x134404e800d0002) (w 0x1c425084b08007 0x13b402480098242 0x47a008c09d09fa 0x136400f84c3001e)) (q (w 0xec42868071006a 0x13b400882eb049e 0x3404e800909fa 0x1401380010006) (w 0xae403880528013 0x2fc01f832d04e6 0x48428283d309da 0xe141fb83e1000a))) (q (q (w 0xc00482eb097a 0xe268809d0002 0x174139804f01d9 0x2e4135800b04ea) (w 0xcac01982cd016a 0x4b423485490b56 0x1304205849d0042 0xfac09d807904c6)) (q (w 0x125404d83c306e2 0x1401880a309ca 0xbbc00380550676 0xac04e803d014a) (w 0x2440498530800f 0x37c27082ad09b2 0x13b405d80490552 0x21c02d82ef0a1a)))) (q (w 0x77a004c00709fa 0xe0c25983db0162 0x2e00280bb03ce 0x2400584fd09d9) (w 0x17a004c09d000e 0x1c00485a103ce 0x3400280010006 0x2f09f6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2304660 : (runProg 5 (evenMask 217) (s2304660,get4 s2304660 0) p2304660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h62 h64 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u26 := (R (R (R Z4048 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u42 := (R (R (R Z4122 u62 62) u106 106) u126 126)
  have u50 := (R (R (R Z4146 u62 62) u114 114) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have good : Claims4 f s2304660 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1559 32),Z3322,(R u1 Z5 1)⟩,⟨(R u42 (R u26 Z469 26) 42),(R u101 Z1934 101),Z3712,(R u42 (R u26 Z469 26) 42)⟩,⟨Z748,(R u42 Z2340 42),Z4140,Z748⟩,⟨(R u85 Z1060 85),(R u124 Z2682 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3433,(R u1 Z104 1)⟩,⟨Z518,Z2022,Z3820,Z518⟩,⟨(R u32 Z796 32),Z2411,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u85 Z1168 85),Z2824,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z164,Z1800,Z3521,Z164⟩,⟨Z554,Z2054,Z3902,Z554⟩,⟨(R u50 (R u26 Z903 26) 50),(R (R Z2460 u44 44) u64 64),(R u50 (R u26 Z903 26) 50),(R u50 (R u26 Z903 26) 50)⟩,⟨(R Z1232 u96 96),Z2894,(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨Z287,Z1865,Z3617,Z287⟩,⟨Z616,(R (R Z2219 u105 105) u123 123),(R (R Z3979 u62 62) u126 126),Z616⟩,⟨Z989,(R (R Z2641 u113 113) u123 123),Z989,Z989⟩,⟨(R (R Z1393 u89 89) u123 123),(R u124 (R Z3103 u123 123) 124),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1572,Z3327,(R u65 Z25 65)⟩,⟨(R u42 (R u26 Z475 26) 42),(R u37 Z1962 37),Z3721,(R u42 (R u26 Z475 26) 42)⟩,⟨Z770,(R (R Z2376 u106 106) u126 126),(R (R Z4163 u62 62) u126 126),Z770⟩,⟨(R u21 Z1077 21),(R u124 Z2693 124),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u50 (R u42 Z1726 42) 50),Z3439,(R u65 Z129 65)⟩,⟨Z522,Z2030,Z3829,Z522⟩,⟨Z810,Z2416,Z810,Z810⟩,⟨(R u32 Z1190 32),Z2850,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z176,(R Z1813 u97 97),Z3563,Z176⟩,⟨Z559,Z2061,Z3924,Z559⟩,⟨Z941,Z2484,Z941,Z941⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z2911,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨Z335,Z1870,Z3653,Z335⟩,⟨Z648,Z2256,Z4058,Z648⟩,⟨(R Z1015 u28 28),(R u50 Z2648 50),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u124 Z1440 124),Z3246,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1595,Z3335,(R u65 Z63 65)⟩,⟨Z486,(R u101 Z1987 101),Z3761,Z486⟩,⟨(R u32 Z780 32),Z2385,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u21 Z1132 21),Z2795,(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨Z150,Z1770,Z3460,Z150⟩,⟨Z542,Z2045,Z3854,Z542⟩,⟨Z818,Z2424,Z818,Z818⟩,⟨(R u32 Z1199 32),Z2859,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z180,(R Z1839 u44 44),Z3569,Z180⟩,⟨(R Z587 u44 44),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R (R Z3938 u62 62) u126 126),(R Z587 u44 44)⟩,⟨Z946,(R u50 Z2560 50),Z946,Z946⟩,⟨Z1341,(R u59 (R u57 Z3013 57) 59),Z1341,Z1341⟩⟩,⟨⟨Z401,(R u101 Z1895 101),Z3660,Z401⟩,⟨Z694,(R u124 Z2266 124),Z4107,Z694⟩,⟨Z1037,Z2657,Z1037,Z1037⟩,⟨(R u85 Z1487 85),(R (R Z3259 u123 123) u125 125),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1600 u96 96),Z3357,(R u65 Z70 65)⟩,⟨Z513,Z2011,Z3776,Z513⟩,⟨(R u32 Z789 32),Z2390,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u85 Z1157 85),Z2812,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z158,Z1775,Z3512,Z158⟩,⟨Z547,Z2049,Z3875,Z547⟩,⟨(R u26 Z894 26),Z2432,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1215,(R Z2884 u64 64),Z1215,Z1215⟩⟩,⟨⟨Z186,Z1850,Z3613,Z186⟩,⟨(R (R Z591 u28 28) u44 44),Z2201,(R (R Z3959 u62 62) u126 126),(R (R Z591 u28 28) u44 44)⟩,⟨Z972,Z2594,Z972,Z972⟩,⟨Z1375,(R u124 (R u122 Z3090 122) 124),Z1375,Z1375⟩⟩,⟨⟨Z459,(R u37 Z1907 37),Z3668,Z459⟩,⟨Z723,(R Z2271 u106 106),Z4124,Z723⟩,⟨(R u21 Z1044 21),Z2666,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R u124 Z3296 124),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 Z1561 32),Z3323,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u26 Z471 26),(R u101 Z1936 101),Z3713,(R u26 Z471 26)⟩,⟨Z749,(R u42 Z2342 42),Z4150,Z749⟩,⟨(R u85 Z1062 85),Z2683,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3434,(R u65 Z117 65)⟩,⟨Z519,Z2025,Z3823,Z519⟩,⟨(R u32 Z797 32),Z2413,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u85 Z1170 85),(R Z2829 u53 53),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z172,Z1801,Z3522,Z172⟩,⟨Z555,Z2055,(R (R Z3916 u62 62) u126 126),Z555⟩,⟨Z921,(R (R Z2461 u44 44) u64 64),Z921,Z921⟩,⟨(R u26 Z1305 26),Z2907,(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩,⟨⟨Z288,Z1866,Z3618,Z288⟩,⟨Z617,(R (R Z2220 u105 105) u123 123),(R (R Z4032 u62 62) u126 126),Z617⟩,⟨(R Z1011 u28 28),(R (R Z2642 u113 113) u123 123),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1428,Z3211,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1579,Z3328,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u26 Z476 26),(R u37 Z1969 37),Z3756,(R u26 Z476 26)⟩,⟨Z775,(R (R Z2380 u106 106) u126 126),Z4164,Z775⟩,⟨(R u21 Z1079 21),(R Z2696 u114 114),(R u21 Z1079 21),(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1751,Z3449,(R u65 Z130 65)⟩,⟨Z531,Z2031,Z3830,Z531⟩,⟨Z812,Z2418,Z812,Z812⟩,⟨(R u32 Z1191 32),(R Z2855 u117 117),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z177,(R Z1814 u97 97),Z3564,Z177⟩,⟨Z560,(R u42 Z2135 42),Z3931,Z560⟩,⟨Z943,Z2486,Z943,Z943⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u59 (R u57 Z3010 57) 59),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R Z352 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3654,(R Z352 u69 69)⟩,⟨(R Z665 u69 69),(R u124 Z2257 124),Z4061,(R Z665 u69 69)⟩,⟨Z1020,(R u50 Z2650 50),Z1020,Z1020⟩,⟨(R (R Z1441 u90 90) u96 96),Z3247,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1596,Z3337,(R u65 Z64 65)⟩,⟨Z496,(R u101 Z1995 101),Z3762,Z496⟩,⟨(R u32 Z783 32),Z2386,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u21 Z1140 21),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z151,Z1771,Z3500,Z151⟩,⟨Z544,Z2046,Z3861,Z544⟩,⟨Z821,Z2425,Z821,Z821⟩,⟨(R u32 Z1200 32),Z2862,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨Z181,(R Z1842 u44 44),Z3570,Z181⟩,⟨(R (R Z588 u28 28) u44 44),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3939,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z962 u17 17),(R (R u50 (R Z2562 u49 49) 50) u58 58),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1362 u25 25) u28 28),(R u59 (R u57 Z3014 57) 59),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨Z403,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3661,Z403⟩,⟨Z697,Z2267,Z4110,Z697⟩,⟨Z1039,(R u50 Z2659 50),Z1039,Z1039⟩,⟨Z1500,(R (R Z3260 u123 123) u125 125),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u32 (R Z1627 u28 28) 32),Z3427,(R u1 Z90 1)⟩,⟨Z515,Z2016,Z3780,Z515⟩,⟨(R u32 Z793 32),Z2391,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u85 Z1158 85),Z2813,(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩,⟨⟨Z159,Z1796,Z3514,Z159⟩,⟨Z548,Z2050,Z3880,Z548⟩,⟨(R u50 (R u26 Z898 26) 50),Z2435,(R u50 (R u26 Z898 26) 50),(R u50 (R u26 Z898 26) 50)⟩,⟨Z1218,(R Z2885 u64 64),Z1218,Z1218⟩⟩,⟨⟨Z187,Z1853,Z3614,Z187⟩,⟨Z613,Z2205,Z3960,Z613⟩,⟨Z982,Z2626,Z982,Z982⟩,⟨(R (R Z1389 u89 89) u123 123),(R u124 (R u122 Z3091 122) 124),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u26 Z462 26),(R u37 Z1911 37),Z3670,(R u26 Z462 26)⟩,⟨Z724,(R (R Z2325 u105 105) u125 125),(R (R Z4131 u62 62) u126 126),Z724⟩,⟨(R u21 Z1046 21),(R u124 Z2678 124),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1553,(R u124 Z3307 124),Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1562 32),Z3325,(R u65 Z19 65)⟩,⟨(R u26 Z473 26),(R u101 Z1939 101),Z3715,(R u26 Z473 26)⟩,⟨Z751,Z2359,(R (R Z4152 u62 62) u126 126),Z751⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u124 Z2690 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z118 65),Z1712,Z3436,(R u65 Z118 65)⟩,⟨Z520,Z2028,Z3827,Z520⟩,⟨Z804,Z2414,Z804,Z804⟩,⟨(R u85 Z1171 85),Z2837,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z174,Z1808,Z3524,Z174⟩,⟨Z557,Z2056,Z3917,Z557⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z2471,(R (R (R Z934 u81 81) u90 90) u114 114),(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨(R (R u26 (R Z1309 u25 25) 26) u28 28),Z2908,(R (R u26 (R Z1309 u25 25) 26) u28 28),(R (R u26 (R Z1309 u25 25) 26) u28 28)⟩⟩,⟨⟨Z331,Z1868,Z3619,Z331⟩,⟨Z619,Z2254,Z4053,Z619⟩,⟨(R Z1013 u28 28),(R (R Z2644 u113 113) u123 123),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u124 Z1429 124),(R (R Z3235 u61 61) u64 64),(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩⟩,⟨⟨⟨Z35,Z1591,Z3331,Z35⟩,⟨(R u42 (R u26 Z478 26) 42),(R u37 Z1970 37),Z3759,(R u42 (R u26 Z478 26) 42)⟩,⟨Z777,Z2382,(R (R Z4167 u62 62) u126 126),Z777⟩,⟨(R u85 Z1103 85),Z2753,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z141,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3454,Z141⟩,⟨Z538,Z2034,Z3831,Z538⟩,⟨Z814,Z2420,Z814,Z814⟩,⟨(R u32 Z1196 32),(R Z2856 u117 117),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨Z178,(R Z1817 u97 97),Z3566,Z178⟩,⟨Z562,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3933,Z562⟩,⟨Z944,Z2487,Z944,Z944⟩,⟨(R (R u26 (R Z1313 u25 25) 26) u58 58),(R u59 (R u57 Z3011 57) 59),(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R u26 (R Z1313 u25 25) 26) u58 58)⟩⟩,⟨⟨Z396,(R u101 Z1889 101),Z3656,Z396⟩,⟨(R Z670 u69 69),Z2258,(R (R Z4063 u62 62) u126 126),(R Z670 u69 69)⟩,⟨Z1023,(R u50 Z2651 50),Z1023,Z1023⟩,⟨Z1447,Z3257,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1597,Z3339,(R u65 Z65 65)⟩,⟨(R (R Z510 u90 90) u106 106),(R u101 Z1996 101),Z3763,(R (R Z510 u90 90) u106 106)⟩,⟨Z784,Z2387,Z784,Z784⟩,⟨(R u21 Z1142 21),Z2806,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z155,Z1773,Z3509,Z155⟩,⟨Z545,Z2047,Z3866,Z545⟩,⟨(R Z824 u96 96),Z2426,(R Z824 u96 96),(R Z824 u96 96)⟩,⟨Z1201,Z2865,Z1201,Z1201⟩⟩,⟨⟨Z182,(R Z1843 u44 44),Z3572,Z182⟩,⟨(R (R Z589 u28 28) u44 44),Z2170,Z3945,(R (R Z589 u28 28) u44 44)⟩,⟨Z970,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z970,Z970⟩,⟨Z1372,(R u59 (R u57 Z3015 57) 59),Z1372,Z1372⟩⟩,⟨⟨Z405,Z1905,Z3663,Z405⟩,⟨Z719,(R u124 Z2268 124),(R (R Z4112 u62 62) u126 126),Z719⟩,⟨Z1040,(R u50 Z2660 50),Z1040,Z1040⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z3263 u123 123) u125 125),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3428,(R u1 Z91 1)⟩,⟨Z516,Z2019,Z3782,Z516⟩,⟨(R u32 Z794 32),Z2392,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u85 Z1159 85),Z2816,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z160,Z1797,Z3515,Z160⟩,⟨Z550,Z2051,Z3881,Z550⟩,⟨(R u50 Z899 50),(R (R Z2456 u44 44) u64 64),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1221,Z2891,Z1221,Z1221⟩⟩,⟨⟨Z284,Z1854,Z3615,Z284⟩,⟨Z614,Z2214,Z3972,Z614⟩,⟨(R Z983 u81 81),Z2630,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u124 (R u122 Z3092 122) 124),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u42 Z463 42),(R u101 Z1932 101),Z3689,(R u42 Z463 42)⟩,⟨Z743,Z2329,Z4134,Z743⟩,⟨(R u21 Z1050 21),Z2679,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u32 Z1556 32),(R (R Z3314 u96 96) u126 126),(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1563 32),Z3326,(R u65 Z21 65)⟩,⟨(R u42 Z474 42),(R u37 Z1961 37),Z3716,(R u42 Z474 42)⟩,⟨Z764,Z2370,Z4153,Z764⟩,⟨Z1076,(R u124 Z2691 124),Z1076,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R u42 Z1723 42),Z3437,(R u65 Z128 65)⟩,⟨Z521,Z2029,Z3828,Z521⟩,⟨Z805,Z2415,Z805,Z805⟩,⟨Z1182,Z2838,Z1182,Z1182⟩⟩,⟨⟨Z175,Z1811,Z3525,Z175⟩,⟨Z558,Z2060,Z3919,Z558⟩,⟨Z936,Z2482,Z936,Z936⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2910,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨Z334,Z1869,Z3620,Z334⟩,⟨(R Z643 u5 5),(R u124 Z2255 124),Z4056,(R Z643 u5 5)⟩,⟨(R Z1014 u28 28),Z2647,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u124 Z1430 124),Z3245,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1592,Z3333,(R u1 Z39 1)⟩,⟨(R u42 (R u26 Z479 26) 42),(R u101 Z1985 101),Z3760,(R u42 (R u26 Z479 26) 42)⟩,⟨Z778,Z2383,Z778,Z778⟩,⟨(R u21 Z1131 21),(R u50 Z2766 50),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z149,Z1765,Z3456,Z149⟩,⟨Z541,Z2042,Z3832,Z541⟩,⟨Z816,Z2421,Z816,Z816⟩,⟨(R u32 Z1197 32),(R Z2858 u117 117),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨Z179,Z1818,Z3568,Z179⟩,⟨Z565,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3936,Z565⟩,⟨Z945,(R u50 Z2557 50),Z945,Z945⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),(R u59 (R u57 Z3012 57) 59),(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R (R u26 Z1314 26) u28 28) u58 58)⟩⟩,⟨⟨Z400,(R u101 Z1891 101),Z3658,Z400⟩,⟨Z678,(R u124 Z2259 124),Z4064,Z678⟩,⟨Z1032,Z2654,Z1032,Z1032⟩,⟨(R u85 Z1481 85),(R (R Z3258 u123 123) u125 125),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1598,Z3341,(R u65 Z69 65)⟩,⟨Z512,(R u101 Z2000 101),Z3764,Z512⟩,⟨(R u32 Z787 32),Z2389,(R u32 Z787 32),(R u32 Z787 32)⟩,⟨(R u85 Z1156 85),Z2811,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z156,Z1774,Z3510,Z156⟩,⟨Z546,Z2048,Z3868,Z546⟩,⟨Z883,Z2427,Z883,Z883⟩,⟨(R u32 Z1202 32),(R Z2880 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨Z183,(R Z1844 u44 44),Z3610,Z183⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z2192 u41 41) u44 44),Z3954,(R (R Z590 u28 28) u44 44)⟩,⟨Z971,(R (R u50 Z2567 50) u58 58),Z971,Z971⟩,⟨Z1373,(R u124 (R u122 Z3089 122) 124),Z1373,Z1373⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1906 37),Z3665,(R u65 Z443 65)⟩,⟨Z721,(R u124 Z2269 124),Z4113,Z721⟩,⟨Z1041,(R u50 Z2663 50),Z1041,Z1041⟩,⟨(R u32 (R u26 Z1511 26) 32),(R u124 Z3295 124),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3432,(R u1 Z99 1)⟩,⟨Z517,Z2020,Z3783,Z517⟩,⟨Z795,Z2409,Z795,Z795⟩,⟨(R u85 Z1166 85),Z2823,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z161,Z1799,Z3519,Z161⟩,⟨Z551,Z2052,Z3886,Z551⟩,⟨(R u26 Z900 26),(R (R Z2458 u44 44) u64 64),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1224,Z2893,Z1224,Z1224⟩⟩,⟨⟨Z286,Z1863,Z3616,Z286⟩,⟨Z615,(R (R Z2217 u105 105) u123 123),Z3974,Z615⟩,⟨(R Z985 u81 81),Z2639,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u124 (R u122 Z3093 122) 124),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u26 Z465 26),(R u101 Z1933 101),Z3708,(R u26 Z465 26)⟩,⟨Z747,(R u42 Z2330 42),(R (R Z4139 u62 62) u126 126),Z747⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u124 Z2681 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 Z1557 32),Z3321,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2304660 ok2304660)
