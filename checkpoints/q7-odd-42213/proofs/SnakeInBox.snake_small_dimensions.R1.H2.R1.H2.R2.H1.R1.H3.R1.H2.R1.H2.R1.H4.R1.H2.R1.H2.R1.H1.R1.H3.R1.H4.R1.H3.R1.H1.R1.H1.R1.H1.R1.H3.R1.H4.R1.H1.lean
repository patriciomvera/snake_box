import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2751470 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 1679437) (lf 1957999)) (node (node (lf 110510650499205) (lf 14362632278) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 981902380672499858) (lf 16980598971)) (node (node (lf 702645114753925252) (lf 1597524) (lf 702645114753925252) (lf 702645114753925252)) (lf 855784546461073558) (lf 53332690034775) (lf 3326217)) (node (node (lf 121508719730829) (lf 15435915366) (lf 121508719730829) (lf 121508719730829)) (lf 1728707) (lf 66527500755045) (lf 3440993))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 8707854109071898083468) (lf 8855513644349823500462)) (node (node (lf 112710479093893) (lf 17046986878) (lf 112710479093893) (lf 112710479093893)) (lf 7583703057) (lf 999917328870719638) (lf 1153060609606779068)) (node (node (lf 87421443301511) (lf 16913031292) (lf 87421443301511) (lf 87421443301511)) (lf 12685107355) (lf 140202699612375) (lf 3244331)) (node (node (lf 999886538786652302) (lf 139654083887216) (lf 999886538786652302) (lf 999886538786652302)) (lf 1630279) (lf 62129453998121) (lf 3506545))) (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (lf 6789194545579406164104) (lf 1712209) (lf 141303419314353)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 1677910037) (lf 15301640276) (lf 1677910037) (lf 1677910037)) (lf 139100906021021) (lf 141302345474257) (lf 3178821)) (node (lf 204817) (lf 8486466154191170060422) (lf 132506789388457) (lf 3473791))) (node (node (node (lf 22541666164741) (lf 138549069316126) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 123709085556937) (lf 991317)) (node (node (lf 46731190509587) (lf 13087719478) (lf 46731190509587) (lf 46731190509587)) (lf 170428463505446) (lf 53332555767837) (lf 3162371)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866527) (lf 1612349146718330950) (lf 3342667)) (node (lf 95119098552453) (lf 128107132035269) (lf 2056427) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 125354526933016) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 7315497029) (lf 69826572574767)) (node (node (lf 110511187435657) (lf 15302156388) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 1761367) (lf 9372081034554964132026)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 101717107875993) (lf 69825498701855) (lf 3424537)) (node (node (lf 990895282651873420) (lf 138553901154406) (lf 990895282651873420) (lf 990895282651873420)) (lf 55530505183301) (lf 62129454243913) (lf 3408231))) (node (node (node (lf 11074084997) (lf 10469670940) (lf 11074084997) (lf 11074084997)) (lf 10920940888539839889416) (lf 7449862223) (lf 13577312605488510992464)) (node (node (lf 87420906365063) (lf 13087604776) (lf 87420906365063) (lf 87420906365063)) (lf 97318390276241) (lf 16711868617) (lf 210015244632158)) (node (node (lf 118207768879239) (lf 117661166649416) (lf 118207768879239) (lf 118207768879239)) (lf 16845889723) (lf 122609976598687) (lf 3408183)) (node (lf 8191210140077751713934) (lf 56630687883271) (lf 132506789404901) (lf 3424633))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 62127843418185) (lf 9445818464107209818288)) (node (node (lf 1543675923) (lf 12080283700) (lf 1543675923) (lf 1543675923)) (lf 101716973740197) (lf 14832853203) (lf 141304359002337)) (node (node (lf 10268893321) (lf 16107044948) (lf 10268893321) (lf 10268893321)) (lf 139100905906333) (lf 8634112179769926238370) (lf 3162439)) (node (lf 10625756948515482959888) (lf 44535120453641) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 12080021539) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 123709085556881) (lf 1024053)) (node (node (lf 46730922074117) (lf 123157516910646) (lf 46730922074117) (lf 46730922074117)) (lf 101717107957927) (lf 123709890977949) (lf 3252619)) (node (node (lf 981886983952621714) (lf 15772418144) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551768223) (lf 131407277777095) (lf 3473749)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 139104396091621) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 15906513101) (lf 140203907735759)) (node (node (lf 7379454317793297612932) (lf 1925283) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8781505959783715618958) (lf 188022327394326) (lf 139105067180253)) (node (node (lf 47830433718279) (lf 15436636262) (lf 47830433718279) (lf 47830433718279)) (lf 136901614280873) (lf 140202833862875) (lf 3277083)) (node (node (lf 87421577519247) (lf 16643981419) (lf 87421577519247) (lf 87421577519247)) (lf 125907840344261) (lf 57731273269289) (lf 3539303))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 101716168335525) (lf 16040730831) (lf 13577312604388730732592)) (node (node (lf 113811198713999) (lf 123156577386536) (lf 113811198713999) (lf 113811198713999)) (lf 797232803100295312) (lf 15101141145) (lf 1720444884026638398)) (node (node (lf 118209782145171) (lf 13422649416) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 8265145767599913156766) (lf 3522871)) (node (lf 2080579601) (lf 127007083520135) (lf 136905372803303) (lf 3539321))) (node (node (node (lf 13355835527) (lf 117658348077086) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 62127843385361) (lf 2056403)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 16846151899) (lf 141304224751857)) (node (node (lf 828746454143238280) (lf 123159664394326) (lf 828746454143238280) (lf 828746454143238280)) (lf 4228309039) (lf 1062977070778040484) (lf 3424585)) (node (lf 1351843) (lf 12101532526851584983048) (lf 8855486620552901755048) (lf 98965710602256))) (node (node (node (lf 79791760533807327459983364) (lf 1597475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 132505178546321) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 15772074038) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107859607) (lf 139103322218653) (lf 3416479)) (node (node (lf 6241624093) (lf 139653010145376) (lf 6241624093) (lf 6241624093)) (lf 516145) (lf 131407143297191) (lf 3473751)) (node (lf 125906229436549) (lf 1794253) (lf 139104396091565) (lf 86871619387416)))) (node (node (node (node (lf 1409359877) (lf 86871887822876) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 13758931085) (lf 140203773452463)) (node (node (lf 95117487743109) (lf 16644333688) (lf 95117487743109) (lf 95117487743109)) (lf 7583703085) (lf 14430134423) (lf 141304224522429)) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (lf 1116994424628641944) (lf 123710025162911) (lf 3424553)) (node (node (lf 122606218076303) (lf 17046683755) (lf 122606218076303) (lf 122606218076303)) (lf 1026932878649893058) (lf 66527500738601) (lf 3375473))) (node (node (node (lf 7231862348606289805445) (lf 136349911810076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289445) (lf 13893165199) (lf 141303419363537)) (node (node (lf 927837190414786694) (lf 131952670539816) (lf 927837190414786694) (lf 927837190414786694)) (lf 1080961228892078224) (lf 123159665246360) (lf 140204578824383)) (node (node (lf 118209782145159) (lf 138551887888456) (lf 118209782145159) (lf 118209782145159)) (lf 4094009373) (lf 15101321425) (lf 3440961)) (node (lf 1946361873) (lf 127008023044231) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 10604077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 114912858284177) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 136351522422836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 1157564759124410608)) (node (node (lf 120407194837147) (lf 15772336214) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705591) (lf 1892455) (lf 3162443)) (node (lf 1351717) (lf 13490512069) (lf 909419) (lf 109960827043856))) (node (node (node (lf 92919001325703) (lf 13423108168) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 8855378520966094717072) (lf 16712016057)) (node (node (lf 86321931657349) (lf 139650191573046) (lf 86321931657349) (lf 86321931657349)) (lf 855785096552530086) (lf 1135030266232520860) (lf 3547567)) (node (node (lf 121506572230797) (lf 131956697071716) (lf 121506572230797) (lf 121506572230797)) (lf 565315) (lf 1071984270166769830) (lf 3440987)) (node (lf 1368103) (lf 1925327) (lf 139104127393965) (lf 98966247473176))))) (node (node (node (node (node (lf 1106053) (lf 10201235480) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 5436448837) (lf 69826572574823)) (node (node (lf 92919001325701) (lf 15033172003) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 6241820741) (lf 17114816731)) (node (node (lf 810733704834072708) (lf 14362001475) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107974313) (lf 53332690001999) (lf 3490067)) (node (node (lf 846763051944411276) (lf 15772467302) (lf 846763051944411276) (lf 846763051944411276)) (lf 1859779) (lf 57731273498697) (lf 3490145))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 57727649128487) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 112711552966797) (lf 98967321215016) (lf 112711552966797) (lf 112711552966797)) (lf 97318524493969) (lf 15101255881) (lf 1139548160517701820)) (node (node (lf 100615985504407) (lf 17046683715) (lf 100615985504407) (lf 100615985504407)) (lf 16845873339) (lf 122610245099679) (lf 3260715)) (node (node (lf 999903581552459926) (lf 138555109113976) (lf 999903581552459926) (lf 999903581552459926)) (lf 47834058006599) (lf 66527500509225) (lf 3539313))) (node (node (node (lf 4765048839) (lf 92369580261406) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123428) (lf 62127843434569) (lf 9445818464107210014928)) (node (node (lf 936845489248256140) (lf 12080144436) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282388627) (lf 6376104027) (lf 1148555359906676926)) (node (node (lf 1677893641) (lf 15435874388) (lf 1677893641) (lf 1677893641)) (lf 103915996946589) (lf 17248821457) (lf 3227973)) (node (lf 6509764625) (lf 8486466157489704943750) (lf 136904835899593) (lf 3506559))) (node (node (node (lf 40133852209157) (lf 139648580960286) (lf 40133852209157) (lf 40133852209157)) (lf 4094009381) (lf 132505178579145) (lf 991285)) (node (node (lf 29139004497941) (lf 109963377180726) (lf 29139004497941) (lf 29139004497941)) (lf 170428463505430) (lf 51132995575837) (lf 3187075)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642808479) (lf 1612349146718330918) (lf 3359055)) (node (lf 125905692598437) (lf 15638012101) (lf 1941613) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 7315628109) (lf 140203907735783)) (node (node (lf 110512261177481) (lf 15435874339) (lf 110512261177481) (lf 110512261177481)) (lf 12819226767) (lf 52232641372183) (lf 2072701)) (node (node (lf 30238650343447) (lf 15301640259) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297257) (lf 69825364451415) (lf 3473689)) (node (node (lf 8117414155484147122316) (lf 139653412798566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55531042054213) (lf 62129454243881) (lf 3424615))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 13577312605488510992432)) (node (node (lf 113809185431687) (lf 109962437656616) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 14430052505) (lf 210015244632126)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 12550824091) (lf 140202699579551) (lf 3424567)) (node (lf 2080612377) (lf 98531217785703672605851654) (lf 136904835916005) (lf 3449251))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 1234000593027235859) (lf 117659824472116) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 99517816152213) (lf 16846135515) (lf 141304358969585)) (node (node (lf 12416393367) (lf 16643981396) (lf 12416393367) (lf 12416393367)) (lf 851282596235411612) (lf 1876069) (lf 3342663)) (node (lf 1335331) (lf 44535120437257) (lf 136905372803241) (lf 86871082516496))) (node (node (node (lf 40134926016521) (lf 12080930868) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 132505178579089) (lf 827477)) (node (node (lf 46732801155093) (lf 125356540198966) (lf 46732801155093) (lf 46732801155093)) (lf 101717107957911) (lf 139103053766813) (lf 3293443)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 860289795624386718) (lf 131407277777063) (lf 3539285)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 132507057823949) (lf 138548129792016)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 14027432077) (lf 140203907735727)) (node (node (lf 7379454317793767399558) (lf 16107044899) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1450033) (lf 1540282755446259734) (lf 139105067180221)) (node (node (lf 47832447000599) (lf 1925187) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 123710025195679) (lf 3244321)) (node (node (lf 105014032031895) (lf 16644923512) (lf 105014032031895) (lf 105014032031895)) (lf 112713432342661) (lf 62129454227529) (lf 3178857))) (node (node (node (lf 11074183301) (lf 10469859356) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 14027448463) (lf 132507192107241)) (node (node (lf 96217938911367) (lf 125355600674856) (lf 96217938911367) (lf 96217938911367)) (lf 1080961229026328744) (lf 16711950489) (lf 141304358985967)) (node (node (lf 100615985488007) (lf 15772221512) (lf 100615985488007) (lf 100615985488007)) (lf 4094124085) (lf 1843297) (lf 3277117)) (node (lf 253977) (lf 127008023109831) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 62128917192721) (lf 2056371)) (node (node (lf 10403111059) (lf 12080472116) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 14967070875) (lf 141304224751841)) (node (node (lf 10404369013426501156891) (lf 125358687682646) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228309023) (lf 1044961022799544484) (lf 3457353)) (node (lf 1368227) (lf 12101532530700077023240) (lf 9150666052579047833768) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 1335363) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 132506252353681) (lf 25233924200)) (node (node (lf 86321931657363) (lf 131953610063926) (lf 86321931657363) (lf 86321931657363)) (lf 105015642841255) (lf 139103053652125) (lf 3449251)) (node (node (lf 86322065875085) (lf 126459138850916) (lf 86322065875085) (lf 86322065875085)) (lf 499761) (lf 1071984270166999238) (lf 3490135)) (node (lf 6641602578041397330052) (lf 1925325) (lf 139104127590605) (lf 10200834072)))) (node (node (node (node (lf 2483101701) (lf 10469269532) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447522) (lf 15906611405) (lf 131407143362735)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 3288670225) (lf 14967038151) (lf 139104127525053)) (node (node (lf 87421443301523) (lf 16643981379) (lf 87421443301523) (lf 87421443301523)) (lf 4228358203) (lf 140202833862863) (lf 3457321)) (node (node (lf 122608365592727) (lf 17047576702) (lf 122608365592727) (lf 122608365592727)) (lf 918844288368394372) (lf 57731139051561) (lf 3441009))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 128104447385737) (lf 16040845519) (lf 141303419363505)) (node (node (lf 927837191354310790) (lf 136350717116456) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282405043) (lf 136354475983000) (lf 1153061709118554334)) (node (node (lf 7895918115861830975622) (lf 139651399532616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 95509714816837451367415836) (lf 17248821471) (lf 3473729)) (node (lf 237593) (lf 8486466157489772093634) (lf 128108608430249) (lf 3383707))) (node (node (node (lf 1122313) (lf 15771877406) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 132506252353743) (lf 137454121795762)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 1810525) (lf 1157564759124345056)) (node (node (lf 102814874558611) (lf 131955757547606) (lf 102814874558611) (lf 102814874558611)) (lf 69823216672799) (lf 61029942616135) (lf 3244363)) (node (lf 55528894308389) (lf 15638012103) (lf 1941739) (lf 9664364560))) (node (node (node (lf 110512261111943) (lf 688163) (lf 110512261111943) (lf 110512261111943)) (lf 8707709976289488437388) (lf 14698602707) (lf 140754200363192)) (node (node (lf 99516339658901) (lf 13422362691) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552530070) (lf 1135028616763637916) (lf 3383707)) (node (node (lf 121508719730843) (lf 136354743648356) (lf 121508719730843) (lf 121508719730843)) (lf 581699) (lf 1071983720075411622) (lf 3277149)) (node (lf 30239724216359) (lf 1794243) (lf 8855504637150434525356) (lf 100065759117336))))) (node (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 6241787981) (lf 62129856897071)) (node (node (lf 110512261111941) (lf 15033720928) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 51132995510293) (lf 17114816699)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 69825498701911) (lf 3178773)) (node (node (lf 990878240020267148) (lf 131956831289446) (lf 990878240020267148) (lf 990878240020267148)) (lf 1613893) (lf 57731273498665) (lf 3514795))) (node (node (node (lf 9463472261) (lf 13087506460) (lf 9463472261) (lf 9463472261)) (lf 10920688686960707141640) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 100066832859176) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849705) (lf 16711950551) (lf 1153060608667254972)) (node (node (lf 118208171548823) (lf 17047249022) (lf 118208171548823) (lf 118208171548823)) (lf 12819325107) (lf 140202699612319) (lf 3309867)) (node (node (lf 999903581552459918) (lf 139654620758136) (lf 999903581552459918) (lf 999903581552459918)) (lf 56630687899719) (lf 108807751488355205487820872) (lf 3252619))) (node (node (node (lf 9597689991) (lf 98966650126366) (lf 9597689991) (lf 9597689991)) (lf 8560081976655523119240) (lf 62128917192783) (lf 9445818464107210014896)) (node (node (lf 936845489248256136) (lf 13087703092) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550824083) (lf 1558297154291458074) (lf 141304359002361)) (node (node (lf 1261021641035644936) (lf 876628) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971885) (lf 1153045214564942032) (lf 3293509)) (node (lf 794649) (lf 1646665) (lf 136904835899561) (lf 3539327))) (node (node (node (lf 40134925950981) (lf 11274616867) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 114912724066449) (lf 1024101)) (node (node (lf 46731190542357) (lf 12214501430) (lf 46731190542357) (lf 46731190542357)) (lf 170427993604118) (lf 105181121531399715726917660) (lf 3195139)) (node (node (lf 981886983952629915) (lf 126458870415456) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551833775) (lf 1612345848116068390) (lf 3375445)) (node (lf 99517145063557) (lf 13490495625) (lf 68727060930661) (lf 15771762704)))) (node (node (node (node (lf 1335431) (lf 10201423896) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 14027432133) (lf 132507192058063)) (node (node (lf 110512261243017) (lf 15436374118) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 188022797295686) (lf 8389500989)) (node (node (lf 47830836387863) (lf 15302418532) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 69825364418639) (lf 3490073)) (node (node (lf 990895282651824268) (lf 16107044971) (lf 990895282651824268) (lf 990895282651824268)) (lf 46734143692805) (lf 66527500755017) (lf 3457383))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331913224) (lf 14027448519) (lf 13577312605488510795824)) (node (node (lf 96217938927759) (lf 11274977320) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833297) (lf 16711868569) (lf 210015244501054)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (lf 16845856923) (lf 140202699514015) (lf 3473719)) (node (lf 253981) (lf 127007486189767) (lf 128108608659657) (lf 3473785))) (node (node (node (lf 10134610055) (lf 109961766567966) (lf 10134610055) (lf 10134610055)) (lf 10994736881380318609442) (lf 62128917192777) (lf 9445818463007429755056)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 103916265447589) (lf 14832853147) (lf 141304358969569)) (node (node (lf 10268876937) (lf 16912449620) (lf 10268876937) (lf 10268876937)) (lf 1135011022429847708) (lf 130307766132901) (lf 3375433)) (node (lf 303139) (lf 12101532530700077023300) (lf 132506789159081) (lf 10939924496))) (node (node (node (lf 40134926082057) (lf 12214255651) (lf 40134926082057) (lf 40134926082057)) (lf 11879686285) (lf 132506252353737) (lf 827445)) (node (node (lf 46731190509573) (lf 126456051843126) (lf 46731190509573) (lf 46731190509573)) (lf 105015777091751) (lf 139103322218701) (lf 3326211)) (node (node (lf 4093878299) (lf 136354475212896) (lf 4093878299) (lf 4093878299)) (lf 1144019321196298414) (lf 128108608413863) (lf 3359063)) (node (lf 125906229502117) (lf 1695949) (lf 132507057823917) (lf 139647641436176)))) (node (node (node (node (lf 873787397950718084) (lf 138548666662936) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427527) (lf 14832738501) (lf 132507191861423)) (node (node (lf 7379454317793767399556) (lf 16107462768) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 62125695688745) (lf 14967038163) (lf 141304224653533)) (node (node (lf 47832446984211) (lf 1925315) (lf 47832446984211) (lf 47832446984211)) (lf 136901614182553) (lf 123710025162959) (lf 3309861)) (node (node (lf 122606218076311) (lf 16912449643) (lf 122606218076311) (lf 122606218076311)) (lf 125907571875973) (lf 62129454227497) (lf 3309933))) (node (node (node (lf 13221666949) (lf 15771861020) (lf 13221666949) (lf 13221666949)) (lf 101716705222823) (lf 14966972615) (lf 141303419363565)) (node (node (lf 113810124955783) (lf 126455112319016) (lf 113810124955783) (lf 113810124955783)) (lf 1080961229026328720) (lf 16711753881) (lf 141304358887615)) (node (node (lf 118208171532423) (lf 131954818023496) (lf 118208171532423) (lf 118208171532423)) (lf 4094124061) (lf 1585320401457348688) (lf 3350935)) (node (lf 253969) (lf 118211393151111) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 13355901063) (lf 125354929586206) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 123709085573321) (lf 1859795)) (node (node (lf 14161207443) (lf 15772057652) (lf 14161207443) (lf 14161207443)) (lf 846777897163571348) (lf 14698569883) (lf 141304224686305)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 8523341879) (lf 1062975421309026468) (lf 3490121)) (node (lf 1466531) (lf 12101532530700077006856) (lf 9150666052578913616040) (lf 9664225296))) (node (node (node (lf 92918464454791) (lf 1597603) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 8855446076609906966728) (lf 17249018089)) (node (node (lf 99516071190675) (lf 136351656640566) (lf 99516071190675) (lf 99516071190675)) (lf 100617327796375) (lf 1135030266232520908) (lf 3482023)) (node (node (lf 121506572230805) (lf 15301697636) (lf 121506572230805) (lf 121506572230805)) (lf 175926021685296) (lf 1071984270166999206) (lf 3539287)) (node (lf 8412490009117514285188) (lf 1695939) (lf 139104127590573) (lf 10939990040)))) (node (node (node (node (lf 4630585349) (lf 10940022812) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 14832738445) (lf 140203773255855)) (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 7583703081) (lf 14430036119) (lf 1153060609606910172)) (node (node (lf 100615582834835) (lf 16644595832) (lf 100615582834835) (lf 100615582834835)) (lf 4094124059) (lf 123710025097375) (lf 3506473)) (node (node (lf 122608365592719) (lf 136355548954736) (lf 122608365592719) (lf 122608365592719)) (lf 1026930679425286276) (lf 66528037642313) (lf 3457393))) (node (node (node (lf 1543577607) (lf 139648446742556) (lf 1543577607) (lf 1543577607)) (lf 128105521225897) (lf 16040714383) (lf 141303419347177)) (node (node (lf 792713258540826760) (lf 138549740404776) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550840499) (lf 136353804779672) (lf 1153061709118554302)) (node (node (lf 7896026202252887867526) (lf 14362001492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916399665309) (lf 15101305041) (lf 3522881)) (node (lf 237585) (lf 7896134315035445444742) (lf 136905372803301) (lf 3408255))) (node (node (node (lf 40133852209159) (lf 131951999451166) (lf 40133852209159) (lf 40133852209159)) (lf 1925307) (lf 123709085573265) (lf 1024121)) (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 51133398294557) (lf 1157564758855909600)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 105015911309471) (lf 61029942616103) (lf 3260747)) (node (lf 88255274414894044026257412) (lf 13490512009) (lf 1958123) (lf 117657408552976))) (node (node (node (lf 84122371432581) (lf 1335380) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 14430134419) (lf 17114833147)) (node (node (lf 99516071190661) (lf 13423370312) (lf 99516071190661) (lf 99516071190661)) (lf 828762948696850582) (lf 1135030266232406172) (lf 3178761)) (node (node (lf 103914386137229) (lf 138553766936676) (lf 103914386137229) (lf 103914386137229)) (lf 1614019) (lf 1908841) (lf 3318163)) (node (lf 30239321546759) (lf 1925339) (lf 9298240007368015970476) (lf 10201096216))))) (node (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 7315529805) (lf 69826572574799)) (node (node (lf 92919001391241) (lf 15301640227) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 1531274456545656852) (lf 16846119099)) (node (node (lf 30238247673875) (lf 15033172035) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297269) (lf 53332690001951) (lf 3375385)) (node (node (lf 990895282651873428) (lf 136354877866086) (lf 990895282651873428) (lf 990895282651873428)) (lf 46734412161093) (lf 66528037642343) (lf 3359079))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 5302181903) (lf 1974385)) (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849681) (lf 15101255833) (lf 2089087)) (node (node (lf 100615582834823) (lf 13422461000) (lf 100615582834823) (lf 100615582834823)) (lf 12819325083) (lf 140202699579599) (lf 3359031)) (node (node (lf 999903581552427150) (lf 139654889193596) (lf 999903581552427150) (lf 999903581552427150)) (lf 47833655336967) (lf 108807751456828358694338600) (lf 3375481))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (lf 8560118005452542083208) (lf 53331750395977) (lf 8892402629997261095088)) (node (node (lf 936845489248239752) (lf 109963242962996) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 14967087323) (lf 141304359002353)) (node (node (lf 10268893333) (lf 1925204) (lf 10268893333) (lf 10268893333)) (lf 139100905971869) (lf 15504023779) (lf 3342661)) (node (lf 794641) (lf 40136939708425) (lf 128108474212521) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 11275624488) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 132506252353741) (lf 1024085)) (node (node (lf 29138736029701) (lf 117659958689846) (lf 29138736029701) (lf 29138736029701)) (lf 1396149973036613654) (lf 139103322218715) (lf 3227907)) (node (node (lf 981886983818403986) (lf 15033262176) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551833759) (lf 13208364209916567142438) (lf 3391829)) (node (lf 125906229469349) (lf 15638077641) (lf 110016824868412175078228012) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 15771828248) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 14832771277) (lf 132507192058031)) (node (node (lf 7379382255801213173892) (lf 1925155) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452239) (lf 188022797295638) (lf 141304224768237)) (node (node (lf 30238247673863) (lf 15435874371) (lf 30238247673863) (lf 30238247673863)) (lf 101716973658265) (lf 69825364418591) (lf 3522841)) (node (node (lf 1302559) (lf 16108052592) (lf 1302559) (lf 1302559)) (lf 97926681115943859833552900) (lf 66527500754985) (lf 3506535))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 14966989007) (lf 13577312605488242360368)) (node (node (lf 113810124972175) (lf 117659019165736) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 16711950537) (lf 1720444884026638398)) (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029082) (lf 9371954918371161194702) (lf 3506487)) (node (lf 6509813789) (lf 127008023060679) (lf 128108608659625) (lf 3506553))) (node (node (node (lf 11208351879) (lf 10603888670) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 53331750363153) (lf 2056419)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 14967070931) (lf 141304358904033)) (node (node (lf 12416393353) (lf 17046683732) (lf 12416393353) (lf 12416393353)) (lf 1564735) (lf 1062977070778040516) (lf 3408201)) (node (lf 319523) (lf 12101424440460528091144) (lf 136904835670185) (lf 92368640737296))) (node (node (node (lf 79790579942186610048679940) (lf 12215148598) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 123709085524113) (lf 696373)) (node (node (lf 46732801187861) (lf 12214689846) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091735) (lf 123709890863261) (lf 3350935)) (node (node (lf 4093878293) (lf 138553498501216) (lf 4093878293) (lf 4093878293)) (lf 1144019321196232862) (lf 127008828350631) (lf 3424599)) (node (lf 125905692565637) (lf 1679555) (lf 139104396091597) (lf 85772107743256)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 15906480325) (lf 140203773452495)) (node (node (lf 86321394720901) (lf 16643981347) (lf 86321394720901) (lf 86321394720901)) (lf 7583703087) (lf 14430134471) (lf 141304224653501)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 833265998702641304) (lf 140202833862871) (lf 3375401)) (node (node (lf 105014032031887) (lf 16913358972) (lf 105014032031887) (lf 105014032031887)) (lf 125907840311429) (lf 66527500738633) (lf 3285391))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 128104984289447) (lf 16040714439) (lf 132507192107185)) (node (node (lf 113811198828687) (lf 15771959336) (lf 113811198828687) (lf 113811198828687)) (lf 1080961229026295952) (lf 136354475983048) (lf 141304358756543)) (node (node (lf 118209782210711) (lf 136352864600136) (lf 118209782210711) (lf 118209782210711)) (lf 4094074925) (lf 15101321437) (lf 3375425)) (node (lf 794655) (lf 127007486173319) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 132505178595529) (lf 1859763)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 828761849185206420) (lf 16846119067) (lf 141303956250849)) (node (node (lf 102815008792731) (lf 14362173526) (lf 102815008792731) (lf 102815008792731)) (lf 8523341855) (lf 1062977070777794724) (lf 3539273)) (node (lf 1859747) (lf 114912455614661) (lf 893035) (lf 13087408144))) (node (node (node (lf 110510650499207) (lf 13422362659) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 8265082710607389065360) (lf 17249018041)) (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 1008927827197264028) (lf 3514795)) (node (node (lf 103914386186381) (lf 15772450916) (lf 103914386186381) (lf 103914386186381)) (lf 1597507) (lf 1044962122311188646) (lf 3391835)) (node (lf 8412526040113556504708) (lf 1794255) (lf 130307497500845) (lf 92369177608216)))) (node (node (node (node (lf 2483200005) (lf 92369446043676) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 15906480269) (lf 9372026984762366017710)) (node (node (lf 95118293049477) (lf 17046683683) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 122609976533143) (lf 1153060609606910140)) (node (node (lf 118207768879251) (lf 16912449603) (lf 118207768879251) (lf 118207768879251)) (lf 12819341499) (lf 140202833862815) (lf 3522857)) (node (node (lf 855771350710796430) (lf 138554572243056) (lf 855771350710796430) (lf 855771350710796430)) (lf 1026932878448541828) (lf 66528037642281) (lf 3482023))) (node (node (node (lf 4764803079) (lf 10603487262) (lf 4764803079) (lf 4764803079)) (lf 128104984289417) (lf 8781650092566125265038) (lf 141303419347121)) (node (node (lf 936828446616682632) (lf 139649252048936) (lf 936828446616682632) (lf 936828446616682632)) (lf 12148170899) (lf 136354475868312) (lf 1153061709118423230)) (node (node (lf 1253401) (lf 15033172052) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 17248821469) (lf 3547567)) (node (lf 794653) (lf 8486430125394151096454) (lf 132506789388489) (lf 3441023))) (node (node (node (lf 40134925950983) (lf 136350046027806) (lf 40134925950983) (lf 40134925950983)) (lf 1053944579064430754) (lf 132505178595473) (lf 991333)) (node (node (lf 46730922074131) (lf 12214362166) (lf 46730922074131) (lf 46730922074131)) (lf 34638307581975) (lf 68725987057749) (lf 1157563659344281824)) (node (node (lf 120409073885339) (lf 138552827412566) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866551) (lf 61029808136231) (lf 3293515)) (node (lf 99517413531813) (lf 14027399365) (lf 1925347) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 14698569875) (lf 16980599003)) (node (node (lf 99516339626117) (lf 688195) (lf 99516339626117) (lf 99516339626117)) (lf 855785096552431766) (lf 1826911) (lf 3211529)) (node (node (lf 121506572181645) (lf 139653278580836) (lf 121506572181645) (lf 121506572181645)) (lf 1630403) (lf 62129454243941) (lf 3375457)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12321f3c3e708e9 0xd0c16d49a9874a 0xbea4d5c0ff03d6 0x79416d49ad8576) (w 0x9cc0c149af81fe 0x15421f49b184e2 0xa0c0b4851d034e 0xfa24d9c25704fe)) (q (w 0x106405249b58b76 0x26e63dd876c936f 0x1e342b249bb8e9a 0x124c37ac7710dea) (w 0x26f61d2859103fe 0x1c1c4dfc7bb0e4d 0x195c2ba49c185c6 0x271630186aa9387))) (q (q (w 0x6140c6832102d1 0x271e4dc87068643 0x1dbc37987bf0d59 0x147428983fe9393) (w 0x273608b82e29397 0x524e7c67d0d39 0x1ee24e8c0f501fa 0x3dc0c149d38f76)) (q (w 0x48400a49d582aa 0x276604b89d78236 0x143c4edc9c9091d 0x1b144e749dd822e) (w 0x236446d88dd13bf 0x236c2f488ce93c3 0x17a44a049e391ae 0x249a4f2c949129a)))) (q (q (q (w 0x27a64a589e7896a 0x12cc49549eb9006 0x12c449b49ed896a 0x27b64f6896d13df) (w 0x20044f8c4af100d 0x1e9a4f9c9ed1026 0x1d924fac7b90f76 0x1234243876d0f76)) (q (w 0x27e62f489ce93ef 0x1dfa4fdc67d0d41 0x27fe3dc89fd8f76 0x280618783131175) (w 0x280e49f84b1124d 0x28163c6879f0ee1 0xbea503c36705fd 0x1edc3b34a0986ce))) (q (q (w 0x20242e188129417 0x27f43b64a0d9002 0x283e106857693fb 0x23623c1c7850f05) (w 0x284650088a3062a 0x97a509c67d0d3d 0x7440ef81e712ee 0x285e1aa86ac942b)) (q (w 0x1cda50cc20f00b1 0x1b244fd4a1b8f76 0x287e340832e943b 0x288646384b511b1) (w 0xb82511c41f0d45 0x1eec3cc4a258e4e 0x1a92514c787144f 0x194c34f4a2b8bd2))))) (q (q (q (q (w 0x1c943be875e945b 0x97a517c24d07d6 0xafc16a4a318c26 0x109e213848c9467) (w 0x16251ac1df05b5 0xd1c3504a378416 0x20a407d88c89473 0x28f6134825e9477)) (q (w 0x247644c891d0029 0x28fe27985ef0d49 0x290625584b512b9 0x290449b84ad1251) (w 0x291610685789487 0xbfa523c34705a9 0xd7c12f4a49840a 0x286e50d87b89497))) (q (q (w 0x19ea526c6c50cf5 0x74c1234a4f8622 0x1eac3d44a5183a2 0x294e3dd87868f53) (w 0xbf252ac5e90c85 0x13ac1ff4a578cb2 0x1c96392824c94b3 0x1aac3dcca270f71)) (q (w 0x296e1078248944f 0x13c451c4a5d8b76 0x11fc0ae84d894bf 0x2104425801482bb) (w 0x494094811f1097 0x24144eb885094c3 0x213a530ca611102 0x275e480887d13ae)))) (q (q (q (w 0x74c0ea82fd10dd 0x291e15d8a4694c7 0x23e4093811d0029 0xeb44944a65924a) (w 0x191c36d4a678766 0x15444a04a698bfe 0x200c18988c894d7 0x1fe418387fa94db)) (q (w 0xc3418988c094df 0x1bec5124a6f94de 0x29c61aa82e0944b 0x14ba539c4170bf9) (w 0x69c0cf843509a6 0x29de343865a94eb 0x1fc253cc66d1011 0x1dcc2464a7b836e))) (q (q (w 0x29f6170872f0dee 0x1dba53fc3550a0a 0x2a0e3df8a818f56 0x1eac3a84a85891a) (w 0x1aea3c0c781150f 0x1eac3954a898cfa 0x2a2e17087bf0e57 0x1ac3e34a8d8d5a)) (q (w 0x154c13a85fc951f 0x9d41254a918a9e 0x97a549c5fd04de 0x1eac38c4a95868a) (w 0x18c4113879b0e33 0x153c2a985e303b2 0x2a5619f8a94952f 0x1dbc2464a9985aa)))))) (q (q (q (q (q (w 0x1c9c1724a9b8de6 0xaec16b4a9d8df6 0x2a86282848c953f 0x200c551c6671029) (w 0x2a9e24484b8954b 0x2aae1e28aa98a66 0x312556c66b1011 0x13ac26c4aaf80b6)) (q (w 0x1fbc3f88ab182b2 0x11ec33f81bf036e 0xecc407837f07fe 0x153a559caab100a) (w 0xe2c4048ab58be6 0x17cc2a84ab7870a 0xb14340865a9573 0xe5c0f1801504be))) (q (q (w 0x2ab42f9854f0aa2 0x15c0e9837f0412 0x15b42b78803101e 0x2aee04e80be858b) (w 0x6fc02d87c70fde 0x1bdc38e822b038e 0x168414e83cd0eaa 0x2adc24b82c50fee)) (q (w 0x15b40fc83a11566 0x2aac40288030ade 0xb163688811089a 0x1034208854f1559) (w 0x14cc162849788ea 0xf14401856f0ada 0x1b4455588050766 0xd041a4825e858b)))) (q (q (q (w 0xf1429984969567 0x29662798a58892f 0x542fc80350841 0x55c06783ff04be) (w 0x2acc0c6818902b2 0x19fc0ae4ab794b2 0x27404b83ff002a 0x1fbc52cca59156e)) (q (w 0x2e405d8497037e 0x74c1bf82c5050e 0x203c2b7856d00ae 0x2aac40283b31006) (w 0x27fc35642c58da2 0x684193836c892f 0x1bbc37649ff834e 0x1bbe15f80d88ddb))) (q (q (w 0x154c137863f14e5 0xc440f385510496 0xd74138825e94e7 0xaec4d682d705aa) (w 0x2af6160865a956f 0x2a8a55fc7830a69 0x1dca162c803058a 0x34c09e4ac18f0a)) (q (w 0xa141098a75034a 0x1fbc3f88a59050e 0x114c0df81b70f8e 0x14cc1bf85350882) (w 0x1414407805703a6 0x28ca229c805102e 0x26bc00a8a3381ee 0x2b0e1d08a7e94b3))))) (q (q (q (q (w 0x2b1617d834f0d59 0xd5c17d812d0fe1 0x2b1e16186ad069e 0x1efc563866f14dd) (w 0x205c246876f0de6 0x29e2563c7fb0d8a 0x29e601a80330aa6 0x2b262ca81db044d)) (q (w 0xffc0c584d50cb5 0x153c2f9802f0d1e 0x20241ca818b8aa6 0x29bc1748a791592) (w 0x1fec40781f906fe 0x2b2e160825e85d3 0x20242a785f50316 0x2acc1bf8a791592))) (q (q (w 0x3fc523418b901e 0x29e40c587f894f3 0x2b1c00a82e907b2 0x84c3fb8ab3053a) (w 0x1fbc56187fb041a 0x1dfc22984db09c2 0x12343b686fb0e2e 0x2a9436288170a0a)) (q (w 0x7e40e9837f1022 0x203c2b7856d00ae 0x20041d78805075a 0x62e1d08803058a) (w 0x200c0c586d11545 0x1fe453789ac8317 0x285c3fd42c58ff6 0x1bcc32d87bf0576)))) (q (q (q (w 0x14bc3b784cf0cfe 0x205c27f8489091a 0x114e1aa8a8c85d3 0x1b14174849b1009) (w 0x19bc33387f9102a 0x14cc0c584350742 0x196a0c5c8030ade 0x19bc40142e98cfe)) (q (w 0x19ec53f8a6e899f 0x15b40fc83a1099e 0x199c40144cf8316 0x14240d387f09587) (w 0xa1c1428355151a 0x29bc18383110432 0x15c0fc81d30ff2 0x133c402849b093a))) (q (q (w 0x19bc0c5856d0cf6 0x29f2267c803102e 0x13fc40287fb069e 0x1aec35e849b05da) (w 0x7e41d0867d0cf6 0x200c0c584cf1546 0x190a0c5c5710ada 0x1b02267c64b04de)) (q (w 0x19a44644a7d8936 0x1bdc3b98490958f 0xb92566c2e70e5e 0x1dce3b986f70e5e) (w 0x133c2ff4acf8926 0x8d410c44cf8c86 0x7140c545ff84fa 0x2b46342825e8317))))))) (q (q (q (q (q (q (w 0x1bdc38e829d0455 0x168422683d30eaa 0x2b3e0898ace8def 0x23ca569c6f90ead) (w 0x1e143aa4ad594fe 0xf4c56cc71d15af 0x1be43874adb8456 0x2b7607288208e1f)) (q (w 0x1b9e37486e70001 0x68a23bc4770c85 0x11ec53b46e982ae 0x84c56582fa95bf) (w 0xdc1ce4ae183a6 0x2b9615d82d295c7 0x1cc2573c6f90e3d 0xafc00a46f98df2))) (q (q (w 0x2ba6104825e8e63 0x2bae22685a107a5 0x7b45724aed80da 0x2bc61838a9e95df) (w 0x932579c44d0799 0x1b41e847218e42 0x2bde2cd897895eb 0x97a3adc75b07d5)) (q (w 0x1cc257cc343067a 0x1cc616d82d503ca 0x25f23cec79f0f39 0x164c1e64afb8cd6) (w 0x1b144bf4afd8716 0x1b2c4cf4aff92fa 0x1b444d04b018d8a 0x25fa580cb01134e)))) (q (q (q (w 0x194c16c4b038cd6 0x14940ac84d8960b 0x113457e4b078d06 0x2c2e33788dc9613) (w 0x2b22586c66b1259 0x19bc4514ac9853a 0x2c4633788c6961f 0x209a589cad70799)) (q (w 0x39441b4b1581ca 0x2c663358978962f 0xb5258dc03305a9 0x19bc4674b1d84e2) (w 0x29c2590c66b163f 0x1d4a37dc6fb0e4e 0x3ac56e47538f3e 0x2c8e33788c095bb))) (q (q (w 0x1bc63788767090d 0x1f3a3b3c30715c9 0x26b2592c06d00d2 0x17d42a84b27860e) (w 0x1b8c37080009653 0x1b8e1888a588dc3 0x124252cc66f11b5 0x2cb60898b2b8ee6)) (q (w 0x2b42597c79f0e35 0x5641ff4ad18bc2 0x1c263d587089663 0x2cce4118a7f1079) (w 0x1af259ac35305cd 0x74c2ff4b378cfa 0x2ce608688468bff 0x2cee12f868f1579))))) (q (q (q (q (w 0x258259ec44d12b5 0x2a543984b3f965a 0x2d060e982090622 0x74c10c82bb1531) (w 0x1bcc3df8a169533 0x141424986f38ede 0x540f88a688edf 0xb6c32982bf0d86)) (q (w 0xd32534c67b05aa 0x25025a1c2770646 0x2be43714b458cca 0x2532371c1d30412) (w 0x166c1144b478cd2 0x41453a4b4983b6 0x2d3604d80c29697 0x299e1d98b3d14cd))) (q (q (w 0x30a59ecb2d12bd 0x27423a4b4f855a 0x20825a8c0bd018a 0x1f445a88b53837e) (w 0x231c37b805b00d6 0x29fc46583af0766 0x1b1414388d711ba 0x17fc46d82190da2)) (q (w 0x29bc18983151422 0x19c40e981f9061a 0x4fc29980570742 0xe1454b4b518316) (w 0xa742d088cf079a 0x8343a688a315fa 0x29fc3b688c10f76 0x235c46e8aa1089a)))) (q (q (q (w 0x236c46586d10d8a 0x19c40fc8a211192 0x15b4256856f0742 0x3143e94b558316) (w 0x2d5e37b805b00d6 0x29fc47188f3114a 0x1ac06287ec96b3 0x24ec45f86f700b6)) (q (w 0x1f725accb591602 0x1bdc02d806b018a 0x2d6452188af12b6 0x1b4425a84ad0ce2) (w 0x2a6413e82130d8a 0xfe41d081f91682 0x12b41de8439085a 0x15c0e989d1096a))) (q (q (w 0x1faa5a0c37f0316 0x1bdc02d806b018a 0x7e410c88bd04fa 0x6fc41d4b5983a6) (w 0xe845ac86e316b7 0x2d6649c805706fe 0x23dc5ac8a7f1601 0x12025acc3a103f2)) (q (w 0xc8c4d6865b023a 0xb54138825f063e 0x2d6415d821315e2 0x2d544e88b4112be) (w 0xfe41fb842d0872 0x2d4425684b5077a 0x15bc02b837f03a6 0x29fc46e4b418316)))))) (q (q (q (q (q (w 0x236c46584351512 0x12d45378313077a 0x7e45a0867b095a 0x15b402b837f0742) (w 0x2d060c5813f0ae2 0x62a5a8c66f1299 0x1f405f4b55895a 0x2d763378b4096b3)) (q (w 0x154459484811675 0xe641cd8037000a 0x14240865a8733 0x17d412f81f30582) (w 0x2cee2a785530d1e 0x25025afc06b0ded 0xe6459d8b618cda 0xfb41fb8b5d129a))) (q (q (w 0xdfc0e98b55077a 0x83410982c700ae 0x19ec2b6856f1682 0xe660c5830d0ada) (w 0xef259dc4b50315 0x2cec1cc83f9095a 0xe660c5805706fe 0x1d545388b0911c5)) (q (w 0x1c743cf87850e5a 0x1c5a38dcac90e36 0x1c9e3938b098f76 0x2cee4528a7f115d) (w 0x2fa56acad512b5 0x27664ff808713b2 0x71c4238b330fa6 0x7e453f81b7037e)))) (q (q (q (w 0x1a9c1bf83a103a6 0x20ac4ec87dc8fa7 0x6dc0df81c710a2 0x10b421a81d30fa6) (w 0x15c1bf83bd0872 0xe640c582090d4e 0x2d5c47147d396aa 0xc41cd49d994fe)) (q (w 0x1f744a980c1152e 0x24f402d806b0e36 0x24a453386f70b42 0xe8456a829d13b2) (w 0x10e421683ed06fe 0x2766368864a8e37 0x86459d827d0e36 0xe840e981f90fa6))) (q (q (w 0x2d042b8856f0ada 0x2d541de842d0732 0x277238dc05706fe 0x19bc4a747d386b6) (w 0x299e3628b4113bb 0x3144d08b5f0fd9 0x24ec0a788bf13b2 0x19ec54483150bfe)) (q (w 0x10b421c871b14ce 0x7e45aa83bd086a 0x15b402b837f0742 0xe661cc818b0ae2) (w 0x61a38dc66f1279 0x12d41cc4a6782b2 0xe665a08b510316 0x2a5e1d081f914fd))))) (q (q (q (q (w 0x1ab256ac0cf0341 0x19a41cc4b3386ae 0x2d0625a83bc9677 0xcae196832b0cb5) (w 0x2caa5abc66711c9 0x27f429a4b5d820a 0x41402d815093fb 0x2d9614380bc96c7)) (q (w 0x23225b3c09716b1 0x2cee59d83990cce 0x1f6a5b4c2710699 0x25245af86f7155e) (w 0x239453f894f0d96 0x9f41048213115a 0x6fc4144b5f83f2 0x74c5af8af916d7))) (q (q (w 0x10e421683f90742 0x24f402b837f077a 0x2cec25a892716aa 0xa145344b5f8316) (w 0x5410c81eb04fa 0xb6c16a82bf0576 0x2d7a398c1d30e62 0x10d421687310cce)) (q (w 0x12d41de83f907da 0x62c0e989d116aa 0x14cc34586771676 0xdfc02b856d0ae2) (w 0x35424047318732 0x86418a867a93a3 0x62c2b6805703a6 0x1ee43154a698e62)))) (q (q (q (w 0xc3433d4b3b8d52 0x2d56398818b0ada 0x23925afc505142d 0x12b449e4a97952e) (w 0x2d0254bca9716db 0xdfc53e86c1086a 0x199c54b894e9683 0x29a402b82851682)) (q (w 0x15c40c5873116aa 0x12cc4b8418b8732 0xc3418a82188733 0xe645a082850cf6) (w 0x25421ccc05703a6 0x12bc40388e9165a 0x29f43608435077a 0x74c0fc8219050a))) (q (q (w 0x1cc602b837f0742 0x23da534c667158d 0x19f45348815167a 0xef254bc3a103f2) (w 0x2a5c35d8435095e 0x15b40c58731149e 0x2cb602b837f0ae2 0x201c4748acf12a1)) (q (w 0x2a5c35d84ff165a 0x1cc452783a103f2 0x2a5e2b685710316 0x2334567c66f127d) (w 0x293c54b8b2d894a 0x62c2b8856d0e62 0x2334334896e8e63 0x1b0421a83bd095e)))))))) (q (q (q (q (q (q (q (w 0xbb41838b3714fa 0x15c402b837f0e62 0x1cc62b6867b0316 0x23e41d084a5167d) (w 0x1cc40fc881712e2 0x15b42b8818b0732 0x2a5e183867a94fb 0x29f454b89dd11b9)) (q (w 0x15c42b683990e62 0xfb454843998316 0x12941e883bd070a 0x2cc2398c37f0742) (w 0x272c0d381a30872 0x105c2a849cb86fe 0x269a53ec55313bb 0x62c4b886d30cd2))) (q (q (w 0x2b641e84b318732 0x1b41c5822b167b 0x1c7c56987308717 0x16841c5822b12fe) (w 0x266c1d0829d00da 0x12bc49d894f1342 0x1b8c0dd883c8717 0x12cc40b838b117e)) (q (w 0xdfc0fc8b3111ba 0x266c2b7856d00ae 0x62c4b886d70da6 0x199c49f438b8732) (w 0x62c362896f0adf 0xe2e1cc838b0d9a 0x214a1ccc1bb1059 0x143c59946e3834e)))) (q (q (q (w 0xc3409182fa8e3f 0x2b4e036822a8e63 0x274432d4b318b42 0x17841fe85df122a) (w 0x44006813a93a3 0x2cfe07288229667 0x1a7c329826905a5 0x11441e94b4184de)) (q (w 0x2dbe05b81a496ab 0x1aa25b8c0ad0189 0x1ee43174b738c06 0x2dde3d587be96eb) (w 0x16c45bcc6d70cf5 0xdbc12982b296f7 0x94c1b74b7d84fe 0x151c2bb4b7f849e))) (q (q (w 0xc09d4b818b56 0x26c0c64b83800a 0x2e1e30c825e970b 0x2c6e15d8b1b0ecd) (w 0x1f623b6cb090ed9 0x213a033c06d00ce 0x1e143c74b89821a 0x2e3628f86be9717)) (q (w 0x2e3e2b38a050921 0xb4a3aacb8b0ea9 0x2e2e12982bd03ea 0x2e4602a805705f9) (w 0xf425c9c4370c45 0x151c2ba4b959376 0x2e663d5879a972f 0x18ba5cdc78b0c56))))) (q (q (q (q (w 0x2e6c2b14b9d8f32 0x179630185e51737 0x1e2c3d587bf0d61 0x24cc2e4898e8d63) (w 0x2dde5bb878a973f 0x1e1a3c6c79f0f19 0x49c10e47879612 0xbe417d81d304fa)) (q (w 0xb5418f8b688f3f 0x3ec16d4b0985ae 0x1d465cc875096d3 0x1ac22883d50c62) (w 0x2e8605682909733 0xbe25d1c65305a9 0x26e43d34ba58426 0x2ea60ab832e974f))) (q (q (w 0xb6a5d5ca83091d 0x15ca5d6c0270052 0x55c0c34baf8c02 0x2ece330894c9763) (w 0x17a434f4bb58cba 0x25243018942976f 0x28f613f8a3c9773 0x69a5ddc04b0aed)) (q (w 0x195c1694bbd89fe 0x2f0622883d4977f 0x29a5e1c65705ad 0x1bb40004bc5883e) (w 0x151c2d485768ddb 0x2f261378554978f 0xbf25e5c06b07a9 0xe945664bcd842e)))) (q (q (q (w 0x23cc08b885c979f 0x2f4e05681a697a3 0xdba5eac0a90189 0xd945254bd7863e) (w 0x2f6612b834c9497 0xbe25edc1f105ad 0xd9435e8bdd8512 0xa1417e4bdf8cfa)) (q (w 0x97c5f0c2bb135a 0x1d441e94be38d02 0x2f9622886030c5e 0x2f5e4d68be117ad) (w 0x1b0a58ecb1d05ad 0xa6c3f34be78c02 0xc8c32d4be9853a 0x1cf639f873c97d7))) (q (q (w 0xd8c17f8287034d 0x2fb652589ac8e7f 0x1c7a5f7c3a50ac9 0xaca5f8c50f1756) (w 0x2adc5eb4bf384d2 0x2fd615d82d517c2 0x2fde3e3829f1021 0x2e3a5fcc0af087d)) (q (w 0x2a525c7c603074a 0x2f25fdc2bb17be 0x4025fec049009e 0xbe25ffc00b0006) (w 0x1eac3c54c0180a6 0x1eae22887c68f17 0x300e2f583910a9d 0xf4a602c5470ae5)))))) (q (q (q (q (q (w 0x1ac5aa4c079376 0x1efc2878a9a96ab 0x1afc3098ad09537 0x167c49a4c098d82) (w 0x48c5044c0b8b46 0x45c47b4c0d8576 0x193c2aa4c0f90c2 0x97c1b086be9823)) (q (w 0x45c4764c1395a2 0x9cc0fa4c1590ae 0xc44db4c17805e 0x305e0e88c16936f) (w 0x1a2210dc1d30435 0x177431246898bc2 0xf0e1bf83c28c4b 0x187a310c5dd0c41))) (q (q (w 0xdfc1dd461f8bba 0xefe1bf83be8777 0xef22a4c3830a91 0xe0424043bd86fe) (w 0xe7e1be839e8903 0xe721cdc37d0735 0x74c10c439d86fa 0x87e0e9821e8433)) (q (w 0xf0210ec1d30439 0x177431143c186fe 0x17ee2ed85fa8c47 0x7d22fec5db0bf9) (w 0x7440f941f583a2 0x7de0e881f683e7 0x2d0a571c37d15c5 0xc146064b438d26)))) (q (q (q (w 0x28f60e88a3c981b 0x179a5c9c5dd1725 0xde41c745e78bae 0xeae1bd83aa871f) (w 0x29720eec1cd03b9 0x22845324a5d80f6 0x2c6e1838b1a94cb 0x2cd25f7c58317dd)) (q (w 0xd145a04b35822e 0x2a4e2ed8a929683 0x17925c5c25b1715 0x143421345e58afe) (w 0x2e6614f8b98884f 0x26ca5c7c589171d 0x2f8455b49b38502 0x2f962c48be4956f))) (q (q (w 0x2375c6eb0001 0x1c0c06540018dca 0x936391824c8197 0xfaa372c75907d5) (w 0x1d7c1f547038eba 0xfae3b083ea8e47 0x1312215c7630855 0x1de426247598eee)) (q (w 0x10ae3dd842a898b 0x1c323acc7b70eb1 0x1e14065470d8f0a 0x1d263d987488197) (w 0x2372c7b30dc9 0x1e943a140018f6a 0x9363cb824c8e87 0x1d12381c7970e05))))) (q (q (q (q (w 0x1df437547458efa 0x1c8e3be87228dd7 0x52380c7350e01 0xfd400a4735922a) (w 0xe061c0801487eb 0x521bec37d0029 0xddc00a475d90e2 0xdfe1bf801486ef)) (q (w 0x521c1c3830029 0xfec00a43ef87de 0x1d7e454801487f7 0x523b0c90d0029) (w 0x240400a476391fa 0x1de649080148eef 0x523bec9250029 0x241400a47859232))) (q (q (w 0x1e9647080148f2f 0x523d9c9110029 0x242400a47b58ffe 0x1eee46280148f6f) (w 0x523ebc7d70029 0x4c1ff4015904a 0x1ffe43a83fe8027 0xffa004c00907fd)) (q (w 0x22443ff400f801e 0x1cd6448873487ff 0x1d722a4c1d70a91 0x21cc1bb475d8396) (w 0xe0e0eb838286ef 0x1d823afc8670ebd 0x21e43b147619112 0x1dde43e87768ec7)))) (q (q (q (w 0x1df23bcc89d0ef1 0x22543c2477d9142 0x1e5e44087968f0b 0x1eca3d2c86f0f49) (w 0x1fd43da47b3911a 0x1ede44287b68f6b 0x1f5a3ddc86b0f75 0x207400a47cd8f9a)) (q (w 0x1f5e57082fe802b 0x26ca3ffc5a11731 0x171453948258016 0x2c7401481f490e3) (w 0x4c48e487585ae 0x22464c98009001e 0x22a6093811d06f9 0x2316093811d1239))) (q (q (w 0xb8a470c3531399 0x24063e288fd8df2 0x154415e85ed0699 0x79c5e182db05ae) (w 0x146c00749058b82 0x9dc35049098a22 0x9fc15a490d8bf6 0x79c15f82d69223)) (q (w 0x246652582fa922b 0x2486330865f1281 0x249646383a511a1 0x2a2435f828d06d5) (w 0x180c46849b38cfa 0x79416b4a7391ae 0x165c4934ae18576 0x243434e45979282))))))) (q (q (q (q (q (q (w 0x197432f897c921b 0x197c33188ce9733 0x306e5fe82fc9833 0xa2c05e4c1d8272) (w 0xcc1694c1f84fe 0x2e2e5c582bd1843 0xb6c611cc170319 0x309e22683d4984b)) (q (w 0x7d2614c67d0d7d 0xb4c16a803304ea 0x30ae35286a10ca6 0xb52616c1f9044d) (w 0x1b9a5c5c2bd1716 0x7fc2b14c2f820e 0xfaa619c6031863 0x1dda222c4450896))) (q (q (w 0x194c351444b81ee 0x30de15e8ba8986b 0x30e630084ff0d75 0x18aa61dc9211295) (w 0x89a61ec5d70bb2 0x2ac261fc1cf039a 0x2ac633f852308f6 0xafc23e812f01b1)) (q (w 0x179a097c0f702aa 0xb8a2f3c7230f2a 0x106c2fd4107820e 0x1e560ec82d88e47) (w 0x1a82620c28317e5 0x9343994c438d02 0x19ac4bd424d8676 0x1cce61d89210677)))) (q (q (q (w 0x29a622c26903e9 0x7fc2b24c478832 0xd6c28486ae9893 0x313620d86a09897) (w 0x313e29485231121 0x1df2628c6030ac1 0x314e4cd8009001e 0x315604b8081018d)) (q (w 0x1625eac07717a9 0x26c05e4c5797fa 0x43c6174c598152 0x30be08582e2821f) (w 0x253262dc9d30d59 0x2f5448e4c5d968a 0x19944bd4bd598aa 0xb6415d831898ab))) (q (q (w 0xd8c5d04c5f85b6 0x31863638a889743 0x30a2631c3671851 0xa2454a4c658d8e) (w 0x1afa633c1d30bba 0x194c3504c698a56 0x17643544c6b85b2 0x31be03683d298db)) (q (w 0x1b7a638c03706f9 0x31ce35f86c30c16 0x31c263acad70f5d 0x4dc1804c7183a2) (w 0x31e608582e498ef 0x284a63dc6111511 0x30a63ec3450be2 0x27ea63fc0af08be))))) (q (q (q (q (w 0x84c2ba4c818d8e 0x1b1c63e4c838c1e 0x240078796990b 0xf52643c9590026) (w 0x193c36147818f02 0x31f452586be9913 0x252a645c67d0d8e 0x274c50b4c8d8cd6)) (q (w 0x13cc2758890991f 0x324e34086a29923 0x15ea64ac7870455 0x26fc1714c978766) (w 0x115c23188909933 0x327651f88909937 0x304a64fc6810d3d 0x31f46148a89051a))) (q (q (w 0x3286332894c98fb 0xc1c5728b1b03e9 0x3296333897c9947 0x97c54a85f10d3d) (w 0x32a61c283d0994f 0x2c9c5eb8b7f1945 0x32ae0078c7097af 0x15d2656c35505c5)) (q (w 0x1b2c30586bb0c9e 0x193c2b94caf8b62 0x32bc305818b0d76 0x1e42657c6cb0b62) (w 0x32ce1708cb18df2 0xb8265ac3691811 0x1f143554cb78df2 0x32ee4e986aa9973)))) (q (q (q (w 0x314a512ca250e2d 0x213a629c99b0026 0x212265ec94f0a56 0x28fa65fc9230a56) (w 0x1592660c6d1068e 0x32562c281ff192a 0x2bda661c6c51425 0x1b146144af78b42)) (q (w 0x331e3358948998b 0x33260ea81d105a5 0x332e25086550aed 0x60a3c0c7810a69) (w 0x30a666c2d9182e 0x19ac4754ccf854e 0x1e12669c8e519a3 0x33564c78013001e))) (q (q (w 0x253264ccc990e6d 0xba41ff4cd78cd6 0x33661c1837f03aa 0x15dc2b982890431) (w 0x15262ef854899b7 0xb5266ec667109d 0x1be45384c219842 0x7fc619879119bf)) (q (w 0x338e146862099c3 0x330a672cc291512 0x199c4a04ce7989a 0x33ae2fd8cc299d3) (w 0x136c2708a391045 0x33be65882e699db 0x1af2678cb03129d 0xa9c568825f06c2)))))) (q (q (q (q (q (w 0x2740c64cf3855a 0xa9c05680c299eb 0x184c1b486bc99ef 0xc1c5fd8ca299f3) (w 0x33f61b18ba499f7 0x1d9a67fc66b1279 0x2fec67d869f04ea 0x33ee18386c50cfa)) (q (w 0x2fa679ccf30c95 0x132432d4d0182f2 0x341608588509a07 0x188a683c7270451) (w 0xd4c1714d098862 0xd9417c4d0b8216 0xde41e688fa9a1b 0x940614d0f86f6))) (q (q (w 0x81417c4d11818a 0x15cc1c585749a27 0x127c1de438b8d4e 0x120224fc055086a) (w 0xfc427c4d1581aa 0x9405344f989fa 0xb5227ec0c3018a 0xa2c05c4d1781f6)) (q (w 0xfdc28981a30342 0x346631086bc8173 0xb420e817f014d 0x5fe05f80c504da) (w 0x1aba20ec5e90d39 0xe945f24d1b8f86 0x2eee0248bba97cb 0x15c14485710439)))) (q (q (q (w 0x34764dc89a88ae3 0x2eea68fc6030d5d 0x30e42b04d218a8e 0x154a61cc3a51352) (w 0x2c740fa4d239786 0x26c0634d2585ae 0x34a651485669a4f 0x34ae2f681ed0aa1)) (q (w 0x19ea696c5e91171 0x62c2ba4d2f8b62 0x2b0468d418b8ae6 0x1cc268dc9a90c06) (w 0x151c2a84d3186c6 0x34d62de867a9a67 0x1f40a84d378d96 0x151c2a74d3981f2))) (q (q (w 0x9f405e4d3b8b56 0xa345ee4d3d815a 0x34fe10b8b8097bb 0x300615d8c01164d) (w 0x34d26a0cb770ac5 0x2fec3504d438da2 0x8726a2c67d0d8a 0x151c0c54d4780a6)) (q (w 0x16ac33d4d498b56 0xe8c213842a9a97 0x1582213c9b90c0e 0x13da215c493140a) (w 0x1ee43144d4d87da 0x1afc5ee8ad08f73 0x2f926a7ca4b0d82 0x26e42484be580d2))))) (q (q (q (q (w 0x354e14186c09aa3 0xf4a6aac27d0439 0x13c0d34d578e9a 0x1aaa6adc2ff1ab3) (w 0xd0c5774b7796ee 0x357e07f8bda9abb 0x6126b0c13305f9 0x73c1704195832a)) (q (w 0x359608984909ac7 0x11cc1e780690fa9 0xf3e1bc837b0882 0x23fa3eac5470cb5) (w 0x35a648f8d678cce 0xd326b5c66f11fd 0x199c48f4d6d84ee 0x35c60e289069adf))) (q (q (w 0x230a6b9c1c50ff9 0x19944854d758cde 0x35ae6b588c29aef 0x2a84379c5050de5) (w 0x35ee3008d489af3 0x243c57e86af1216 0x35f668d87530f86 0x1dd26bfc37b1ac9)) (q (w 0x44c6b28d8191fa 0x361630986c09b07 0x361e360828f034d 0x19ca6c4c66111fd) (w 0x15125d3cd65174e 0x363636a8d8b88e6 0x246a6c7c46d11f5 0x7c416c4d919b12)))) (q (q (q (w 0x36561d685729b27 0x79c16d4d978c2e 0x1aea6cdc30f1b33 0x2841904d9d8c16) (w 0x368663a83d09b3f 0x368e308851b0d81 0x31226d2c27503e5 0x31d43394c4986f6)) (q (w 0x369e28f86c098eb 0x36a6308852d0d81 0x36ae3d389b91ac9 0x297a1e7c3cf1b1d) (w 0x19b44614d8f8cfa 0x36be335890a9b5b 0x2e326d8c67d19f1 0x36ce369867d06d2))) (q (q (w 0x23fa6dac6d314bd 0xb526dbc90b0cd6 0xda40d34db98626 0x36f604381509b77) (w 0x240a6dfc3131ae9 0x31244534dc1895a 0x16446244dc3921e 0x364e07f8d929893)) (q (w 0xcb619683270d7d 0x1aaa57acaf5114d 0x35dc48f4dc586aa 0x371e5608d649aef) (w 0xdec5794dc98f1e 0x293c6ba4af386f2 0x37363688a4e9b97 0x12826e5cdcb114d))))))))) (q (q (q (q (q (q (q (q (w 0x17a42a84dcf826a 0x374e1cd85529ba3 0x18042bc4dd59572 0x35e61bd8d789baf) (w 0x37661e889bb1ac9 0x229c3fe85a100da 0xde41bd83110626 0x377637c8cac9bb7)) (q (w 0x377e49186c51ad1 0x15426f0c5c50cf5 0x4840d34de3859a 0x1aec67186be9bcb) (w 0x29fe0ff8a7e99c7 0x248a6f3c1ff1655 0x2a8454186cb16be 0x37a61bd86cb1246))) (q (q (w 0x12826f5c6611235 0x1e9c3394ded876a 0x37c622085349bdf 0x192264fc5e9193d) (w 0x9e42fe4df384fe 0x37de2a385529beb 0x13626fcc35506e9 0x32b226cc5110d06)) (q (w 0x9dc2fe4dfb8226 0x1e3c56b8d0e9bfb 0x38062c485611bff 0x97c32782691651) (w 0xa0c54a8c9f0d3e 0x17a42de86430c9a 0x1b4c4898873079e 0x15f42e28af4879f)))) (q (q (q (w 0xf3c48b8ddb0cf6 0x35a4369866b1216 0x1dc43a9866f1186 0x23fc3fe88fb1aca) (w 0x129425984af1206 0xde41bd8d891236 0x2bcc48343cf91be 0x2bd63a9857d079e)) (q (w 0x23ec2e785b71b85 0x15f446f878d15ea 0x35fc25a87fc95eb 0x1dc446f84a91206) (w 0x37fc6244d6995ea 0x237c6db85ab121e 0x35a447d844d0afa 0x30ba6bfc3cf120e))) (q (q (w 0x2a2459b8cbf069e 0x31442b089230c02 0x343c3a68a531aee 0x15f41bd84ad0ffa) (w 0x23ec2268af50e5a 0x17141e789071ad2 0x35fc45385b9121e 0x19f461c4c2f91be)) (q (w 0x248c3a68a531aee 0x30bc4818aa11a1e 0x229c2dc85c5121e 0x35a447d844d1afe) (w 0xdec2be8af50ee2 0x35c257ac3cf120e 0x30be25a87fd079e 0x23ec33d8ddb1ad5))))) (q (q (q (q (w 0x30be57a88df185e 0x1804628c29d0c5d 0x1e84624890f1a92 0x36dc3a68ad714a6) (w 0x237c1bd85a115da 0x23ec22684ad0ffa 0x372c1e789070952 0x2bd4617890311fe)) (q (w 0xf3c6bc890695db 0x11346be4af591be 0x23ec47f87711582 0x14141bd84b5091a) (w 0x2bb457a8dde985f 0x16244dd8d0e95eb 0x312647d844d1352 0x2bd657a84a91205))) (q (q (w 0x380265fca530ac9 0x35a647d837b0c06 0x36da6b8cdc511bd 0x274c6b886011a92) (w 0x35a44878d0f0e9a 0x248c57a88fb089a 0x2bb46b3891f0d8a 0xb8a687c3cf120e)) (q (w 0xd416d4d71820a 0x154455c839b0d2e 0x35de18881e70aa6 0x229c48585471ad6) (w 0x343c2be85a10b26 0x23ec2268d69121e 0x247c362892315ea 0x2bb41e789071ace)))) (q (q (q (w 0x23fc6df867a95db 0x245c25689031bd2 0x237c1e7890715da 0x237c2de8dae91bf) (w 0x237e47f8aed122e 0x11ae235809d018d 0xf3c48388df1ae5 0x237e1a38a2a879f)) (q (w 0x2bb633e8347176d 0x2bd632684310c89 0x31f2687c6c71b61 0x18543224c7d8d8e) (w 0xf3e1e78d909acf 0x8aa6b4c20f048d 0x36942a74d6b83f2 0x91a6b9c6550aa6))) (q (q (w 0x178c3184d79841a 0x151c0f485529afb 0x15f42d0890f114e 0x350c48b8af31892) (w 0x23fc3338507123e 0x12cc25a890711f6 0x1dc43a98d891236 0x52c082837b0922)) (q (w 0x4741bb812b1206 0xf3c0918849024e 0x21cc52587d686ef 0x154a6bfc3cf1226) (w 0x16ac69d8d7f04ea 0xf3c6c4891b061a 0x30ba6bfc54706ee 0x18d43eb8917069e)))))) (q (q (q (q (q (w 0x240c33d818b04ea 0x16ac69d8553120e 0x244c18684b3095a 0x248c2a383cf06ee) (w 0x28aa617cd911afe 0x1b1c34e4d7f8daa 0x35ba6c8c67d0bd2 0x369648b8d6f9a86)) (q (w 0x7e42b24daf8b12 0x248c4248a53140e 0x2bcc28285070e9a 0x36bc6b789171892) (w 0x241c48188fb11fe 0xc3425984ad096a 0x30bc4878d891236 0x36dc1e7837b06ee))) (q (q (w 0x2126368867a86ef 0x273a481c4b3120d 0x83417e49cf8d92 0x31261498374985f) (w 0x36da6b7caf11b59 0x2bcc48f89171a86 0x12cc4838af38cce 0x362647d88ff15ae)) (q (w 0xe7457180351add 0x35be1bb83cf1216 0x19ec2d58c39121d 0x199c48f86c50cfa) (w 0xdec55089231ade 0x36243c788fb11fe 0x16c442449239206 0x240c57988fe9873)))) (q (q (q (w 0x23ec49187710ea6 0x242a481c4b51b82 0x229a491c5831b5e 0x166c0158af39af2) (w 0xf3c485839d15c6 0x248c487857d06ee 0x23fc48184b511f6 0x245c2d08af2873b)) (q (w 0xac01b85510c6a 0x242e2a3857d079e 0xbfc160828d04bd 0x21cc10681e305fa) (w 0x3692489c3cf1226 0x154448988a70b42 0x242c454839b082e 0xe746a485470cf6))) (q (q (w 0x241c47d8923121e 0x240c2be84b3096a 0x23fc1bb83cf10e6 0x79c07a82d686ef) (w 0x23fc1bb8dea873b 0x21ce28b86ba86ef 0x35d2453c51b18f5 0x23fc1e78377060a)) (q (w 0x22a61b3830086ef 0x2a7a47dc30305a9 0x91a481c30303ce 0x1dda483c5bb010a) (w 0x251c00780090026 0x243e1b08c369217 0xa9c12f8ad115f2 0x3f43bb4913855a))))) (q (q (q (q (w 0x2a450c491781ea 0x3e43bb49238772 0x2740c24a1981e6 0xa0c3114ae389de) (w 0x79c15e82d295e7 0x183c1528644986f 0x92263dc6a51566 0x7ca6b7c209054a)) (q (w 0x153c1388d75806e 0x28ac34e864f0aa2 0x283a6c4c6d10bd2 0x11645fc4da58a8e) (w 0x71c0db87ca97f3 0x29ee0e28a7a9b5b 0x36be12f8ab31925 0x19f41b486c518d1))) (q (q (w 0x36c62ce867298d3 0x2400780130f69 0x33456a4db7901e 0x36fe193816695ab) (w 0x3a6e0c6c91719 0x261222ac45508c2 0x2cda6e1c58d0b3a 0x44c1714dcb9496)) (q (w 0x97a6efc9bf1bb7 0x1a8434e8277063e 0x263c0048cd49bd3 0xbc012824099ab) (w 0xcc01382409bd7 0x36fe6df81a09bff 0x1552700c0fd1639 0x16bc6d24e038bee)))) (q (q (q (w 0xa3c21e86209b4b 0x381e282848e9c0b 0x180443f852b0d81 0x227c41f834f0226) (w 0x31e46b182e50ac6 0x1c5c4df8a5314e2 0x224c445829d187e 0x73c2be85c90b6e)) (q (w 0x382e335887a9c13 0x383625a8e090fe5 0xa742b28787187d 0x16f44458893074a) (w 0x30fe0e7857d0b56 0x30fc707c66b110d 0x12b443f887b0cf6 0x3846333889a987f))) (q (q (w 0x2d7e37c87c516bd 0x2d7c44f86c51c21 0x1cbc560848e96bf 0x27364e681171c27) (w 0xdd270ac66710f5 0x2d7c43d4e178e6e 0x2fbc502849296bf 0x83417c4e19874a)) (q (w 0xb54066875c9c37 0xbe41028a951636 0x223c0e58b271802 0x2f6a70ec3070576) (w 0x49c08e875d01fa 0x6cc3f94e1f8576 0x388e1838e1f1c43 0x388c705ce0b110d))))))) (q (q (q (q (q (q (w 0xc1c5f08363107e 0x38960dd87f29c47 0x20fc16a80fb1c41 0xb4c0f6825f06ba) (w 0x72c4478e23152a 0x38861838e0b0576 0x20fc71081ad1035 0x382c0f6825f06ba)) (q (w 0x72c7118a9505a6 0x388618382bb111e 0x29e4711c1bb1035 0x3004066875d1c4f) (w 0x38845938e1f0fe6 0x291c7114e29860e 0x2c9c70f87f31c52 0x220a70fc3071c42))) (q (q (w 0x12d425787f3038a 0x21fc2848e189c53 0x12cc095883f1106 0x389408281cf0246) (w 0x206c4458e2910ee 0x2c9c54c8a470426 0x221c15d82f91802 0x72c70f8cfb113e)) (q (w 0xc1c7108e1d111e 0x1d7471387f28397 0x30040e580cd028e 0x72e1838e21164e) (w 0x158a3aec26b1bfd 0x385444d481b8f0e 0x198443d41cb8396 0x72c44dc897111f)))) (q (q (q (w 0xc0c07e8ae08397 0x79401382469c2b 0x387e0868bf09c3b 0x1aa25cbc213172d) (w 0x1c9c5384e218a0a 0x389e2f48d329c4b 0x38a6396878d0ac5 0x37ba715c4b31135)) (q (w 0x226a6f7ca71137e 0x7c41cd4e2d8da6 0x17a42a8854f09da 0x224c44385471456) (w 0x16442d0859b1116 0x19ec188886510ee 0x223c44b8e2d0afa 0x38be4478897095e))) (q (q (w 0x38c644784af112d 0x222c4498e27110d 0x21dc2c885a10b36 0x219471782cd1c62) (w 0x38b42be867b0622 0x388a713c88f112e 0x29c444f867d1b6a 0x73c1148717137e)) (q (w 0xc444328e27039a 0x38b471587f30cf6 0x223c44b81cb10da 0x1b425788769c47) (w 0x19ec18888651c46 0x225c7168e2b0fe6 0x38b47044e23911e 0x1fcc711888f112e))))) (q (q (q (q (w 0x38b60e5886d1c56 0x147c662834f1ac5 0x31e4538883f113e 0x1c5c4df888f112e) (w 0x38b443b806d0452 0x1fcc0e681cf1c4e 0x20fe0e5886d1c56 0x21fc5f783a51b91)) (q (w 0x129443b88871116 0x21942e785c50b72 0x223c44b8e23107e 0x21b40e78e2b0fe6) (w 0x1714707483f8396 0x223e188867b10f6 0x21fa3b9c773091d 0x7b45944c798952))) (q (q (w 0x383e0e287f29b93 0x20fc441867b0626 0x1b470488769c47 0xb943968b2f0452) (w 0x21940e681cf0226 0x21b4711857d111e 0x30fc43b41cd8396 0x388c44788651c1a)) (q (w 0x1fcc18981cb10da 0x12b470741cd839a 0x73443f883f1106 0x223e1108318839b) (w 0x2cda0e6c1cd1135 0x1d44914c3f8c16 0x18046a48e0a9247 0x382637c87c50d56)))) (q (q (q (w 0x73c4e286031a81 0x21b47048d629a83 0x222c41f88830396 0x227c36e83551a82) (w 0x73441f81cb10da 0x1b1444d4d418c4e 0x35060e68d411ac7 0x1b1c44b8def113d)) (q (w 0x73c6a088930da2 0x225e0e681cb10da 0x21dc357850518f1 0x20fc44185890c06) (w 0x31e60e686d11126 0x164c44385471aed 0x224c2be84a910ee 0x21fa443c1cd0da2))) (q (q (w 0x20fc441888716be 0x1f1463c888b039a 0xd540e78a710df2 0x72e44b81cb10da) (w 0x21dc0e284b50fe5 0x224c0e588650b42 0x20fc441889b0da2 0x358c44f8897039a)) (q (w 0x1ac42b141cb839a 0x73e365867a839b 0x105c1cd46b18b96 0x128241fc02b0fe7) (w 0x19ea432c6c30ca2 0x72c708486d8d9a 0x141422941cb90f6 0x21de1878dbc88a7)))))) (q (q (q (q (q (w 0x15d443fc4370779 0x221e305838a9107 0x222e20f82790bf5 0x72e0e5866f10d1) (w 0x381a434c4f10d41 0x224e08986f38de6 0x2dc20e5c1cb10f5 0xb045d4487b8546)) (q (w 0x226e3658d2e912f 0x1892443c5b1110d 0x1896322864d0862 0x1a9244fc0370735) (w 0x119c3264b5f8be2 0xddc3fe4c798bde 0x1ff620f8df486ef 0x30fa600c3071801))) (q (q (w 0xc0c5704c3f8d8e 0x2bb63638aec95c3 0x35ba491c1351245 0xc3c1ce4d418b6a) (w 0x30ce2c58c32873b 0x2092673c67d19cd 0x175c2f3482587ee 0x35161838d448bcf)) (q (w 0x35da213c50d084d 0xc1c5eb4d638b8a 0x31ee2da8c7a97af 0x24e04980030129) (w 0x25615b824f0571 0x30c215bc2bf0739 0x1b1467342b98b0a 0x339e2de8d88873b)))) (q (q (q (w 0x109a6b7c5051a35 0x22c3f444278886 0x1ec48e4d779176 0x10640c44d899176) (w 0x13c446f4def882a 0x32ae0098caa91bf 0x19e0338a8f1001 0x89a445c88b0319)) (q (w 0x1b245444a8f944a 0x362e3678d8a9beb 0x1932704c30b0cf5 0x28e2705c5f1055a) (w 0x2122706c67f09d6 0xf7c3214e0f8b96 0x388e20b86a49c23 0xe940a289c71ac9))) (q (q (w 0x227a4e3c11300da 0x38ae2a88e27882a 0x12f2716c5cb1c11 0x90a717c54508da) (w 0xc6c1704e318b8a 0x15861d285608637 0x2152719c1130289 0x19f432d4e358a1e)) (q (w 0x17c41a286a49c6f 0x345e1878d169c73 0x38ee03c820b048d 0xb9271ec3a50921) (w 0x1c140784e3f822a 0x2582078c1cb0dc2 0x218a284c5090a0e 0x142628488510a0a))))) (q (q (q (q (w 0x1b0a382c6b30cb5 0x143c2474e418c32 0x17745c34e43822e 0x1b145444b878af6) (w 0x45408c80f09c8b 0x13c43514e478226 0x392e28b84a09c93 0x393623384ef0a89)) (q (w 0x2dba47dc2bb11f5 0x32641ba4b6f86d2 0x2dd43574c9986aa 0x393e28586a896eb) (w 0x223a5c74b0755 0x318a728c46908ba 0x17d434e4e538d92 0x72c3704e55921a))) (q (q (w 0x60e580008dc3 0x1b9a376c1cb0dd9 0x72c37546e78396 0x1c960e587248dd7) (w 0x28ba390c1cb0e41 0x72c1264a2f8396 0x43e0e5810e849b 0x25ca0e5c4c70a61)) (q (w 0x200a72bc5b90b8a 0x252272cc93d095a 0x38b272dc94d0da2 0x270c17e4e5d8da2) (w 0x1b8637086fc9cbf 0x18ba37ec44d16e9 0x3c3db4e61889a 0x398e4b480130012)))) (q (q (q (w 0x39962f784630c85 0x36da733c6ed07d5 0x36da734c4f309d6 0x10547114e6b8a36) (w 0x92401482429c47 0x39be329869c9cdb 0x1eae40887ab1001 0x39c613c82770319)) (q (w 0x2f82574c1d315d1 0xc0c5724e73860a 0x39de06480f09ceb 0x39e628185010eb5) (w 0xbec565c2051595 0x246273dc30b05fe 0x2f6a565c2ff1596 0x1b0a73ec0fd060a))) (q (q (w 0xe1c7334e7f9496 0x89c38c87be9d03 0x180c2c581ff0d56 0x176c2f0869e9d07) (w 0x153c44f85509d0b 0x3a1e2ef85db07e6 0xef2744c1f90af5 0x16a42ba4e8b8096)) (q (w 0x3a3e0ed822c9d1b 0x3a462ba80570ae5 0x373a749c5df0bba 0x45c5664dcf8772) (w 0x3a5e393822a9d2b 0x121a74cc1ff05c1 0x19844a34e9b870a 0x3a7e38781449d3b)))))))) (q (q (q (q (q (q (q (w 0x266a55fcabf0f41 0x7fc1154ea18d7a 0xbe46a382fa9d47 0x281650289a89a8f) (w 0x3a9625a893317de 0x2a72753c3a50799 0x1bb43a54ea98226 0x176c2f0869c8e97)) (q (w 0x15446ba854e9d57 0x177c2ed82551aeb 0x3abe07c81509d5b 0x3ac602a8051034d) (w 0x25a436b84730c85 0x176c2ee818b1d67 0x19744cb4eb58bbe 0x3ae674e89929d6f))) (q (q (w 0x95415882b31d6a 0x6dc42d4eb584b2 0x3ab675689769d77 0x264c75ec65f12ed) (w 0x3ad42d885a91d7f 0x3ad612c82550566 0x3ad42dc85af1d7d 0x25dc50a85509d7f)) (q (w 0x177c2ed825d04b2 0x337e66f87b0942b 0x198c32f8a1511a9 0x264c761ceb51d83) (w 0x25a42ee8ebf0316 0x32dc3d84ebf8bbe 0x3b0c2d78ebc996f 0x12bc1de4ec39d6a)))) (q (q (q (w 0x3a4c2b98ec5894a 0x177476189930b72 0x3afc75a85df07f2 0x3afe15d82f89d6b) (w 0x21ce2ee85e110e5 0x3b0e40781c512d1 0x1a7433d83150a6e 0x17742f08e450d8a)) (q (w 0x199c4a34ec78bb6 0x7144074ec9932e 0x264c7638ec89d97 0x6cc4074ec79d82) (w 0xaec4e882fc9d9b 0x2354337894693a3 0x3b044c9830b13a2 0x23c41aa8d829d9f))) (q (q (w 0x256449983a51d9e 0x12cc25284af101e 0x3b1c4cd8ec11326 0x11da6c1ceb51306) (w 0x263c4cb82af0da2 0x25644998d6f0cce 0xfcc2ee84ad096a 0x3ad44c185db07f2)) (q (w 0x25a41aa8ecb12d2 0x19ac4bb4477928e 0x2352767c9471d0e 0x3b3c25489d10cde) (w 0x11dc478830b128e 0x264c763899b1b06 0x3aac4cb44779d82 0xb5c07d834c9b07))))) (q (q (q (q (w 0x19b44bb4ec185a6 0x190c26d8df09d8f 0x265c3bf86d11d56 0x14144d486671372) (w 0x12d44a389591266 0x260c2ed85dd095a 0x19b446a4df19d6a 0xacc6f88eca9d57)) (q (w 0x3acc12c825508ee 0xacc15885db0bba 0x37c612c825508ee 0x3ace37c81ff14e1) (w 0x37c475c4ecf8f62 0x3aee1b38eba9be3 0x177423986cf0c85 0xd3c1704ed18bb6))) (q (q (w 0x1b840384ed391e2 0xea408c84908dc3 0x136c26f8d829dab 0x14ac4d4895889bf) (w 0x13fc12e825906d6 0x3aec4dc8eb51306 0x13fc35e85350efe 0x137c2ee85e10d76)) (q (w 0x1b2c3218441128e 0x11c449985dd0bb6 0x3a744c986cb0c86 0x37c44cd8ed112d2) (w 0x95423b82b10566 0xac62ed82590bba 0xfe41b384ad0a61 0x178435d86bd07fa)))) (q (q (q (w 0x3a944ac44778bba 0x23c41b581ff0a56 0x3ad44c1825d08ee 0x16f44bb86bd0a66) (w 0x95411082b30562 0x178435d84ff04b2 0x11de0e2880f0bba 0x3aec47881ff1da5)) (q (w 0x1ec437c8eb51306 0x178435e44df8ce6 0x264c26f877f8bba 0x11de158857d08ee) (w 0x11dc45b85c71d79 0x1a344cb44df8562 0x263c2268e850c62 0xcc40e387e5055e))) (q (q (w 0x1e743bf834f06ea 0x19cc3d887ad0e7a 0x15f414984df1266 0x137e1588477116e) (w 0x5445b380f30e69 0x7140df880f106a 0x66c0ce83bb00b2 0x6dc407885b095a)) (q (w 0x8f411f8eb5038a 0x17742f086bb0d7a 0x11d412a8259056a 0x173c29983f30b96) (w 0x11dc45b84df1326 0x36f20cdc3f90562 0x682079c0f30236 0x5440b9819f0d6e)))))) (q (q (q (q (q (w 0x11de0548121017e 0x6140c186990dbd 0x3e46de81910cea 0x11dc39a8b67012e) (w 0x216c41a83e701e6 0x7140db81bf101e 0x8f429983f907e6 0x96415a82b3047e)) (q (w 0xac40cd864104aa 0x1b2475b899281f3 0x66e07c89690d9a 0x25dc11ec66b128d) (w 0x3aaa1f3c5c5047f 0xc34766447793a2 0xacc2de897708ee 0x147c42d836b07ce))) (q (q (w 0x3a744c986bd0d76 0x3e44b4819b10e6 0x9642ee85e104aa 0x3aaa07cc2b104ba) (w 0xacc2de8977060e 0x66e158825904aa 0x23540368313101d 0x260c149866d192a)) (q (w 0x66c47844df9d6a 0x16f44bb88b709be 0xacc3138b9f074a 0x260c158825904aa) (w 0x122423b44df9d6a 0x1a36259880e88ef 0x11dc4788c9500da 0x25dc45b829309be)))) (q (q (q (w 0x189c5cf83a50b7a 0xac412c82550566 0x3aaa23bceb51306 0x29fc47882fd0576) (w 0x260c07c899b074a 0x48c76544df9d6a 0x23c426f81b710b6 0x3e44cd83a514fe)) (q (w 0x16f44bb8eb51306 0x189c5cf847712d2 0xac412c82550566 0x29fc478819b116e) (w 0x260c1d2847712d2 0x22dc07c899b1d6a 0x9541598627173e 0x203a07cc2b104b2))) (q (q (w 0x25640cdc1c5095a 0x12944b4447781f2 0x3e607c895908ee 0x3e223bc9d31389) (w 0x128207cc2b107ce 0x3ae2158c13714ae 0x1b411640f981f2 0x1ade3d4867289bf)) (q (w 0x154239acecf0ce5 0x1e9a3bfc237045e 0x176c3bf4873997e 0x155a3bfc0f90bbe) (w 0x2852117c237045e 0x8de07c8237047a 0x8dc46a877f1d8d 0x12b42528ec2846f))))) (q (q (q (q (w 0x178415d865b0902 0x19bc46a821b0bbe 0x8740058e9d1326 0x3ad407c8259046e) (w 0x154207cc94707fa 0x3aaa10dc5df0bb6 0x2a5c1858ead152e 0x53c0c080bc846f)) (q (w 0x6fc40787e5106a 0x25a40ce81c5038e 0x391435e853706d6 0x177407c825d04b2) (w 0x176c34e8e85046e 0x3a4c10c423d8bc2 0x62c4b4436b8aea 0xd2c74c84f11306))) (q (q (w 0x95418a8313116e 0x9562ef825d0bba 0x22dc4df829d1c2d 0x956198831504aa) (w 0x6ec4b484f11069 0xd5412a880f038a 0x3a1434e823d1336 0x19144c785e1132e)) (q (w 0x23c42ed85dd01f2 0x17741b5423d846e 0x3a8212ac5df04b2 0x17742f0834f06aa) (w 0x97633488d484b3 0x1aea1b5c23d0622 0xff62ee85e10a3e 0x3a0c4bb81d90435)))) (q (q (q (w 0x216c1fe899b0bca 0x203c0e289690366 0x260c0ff825d0626 0xdac45b8255053a) (w 0x19144c7823d04b2 0x23c42ed85dd01f2 0x2eac710421b846e 0x19ea11bc5050226)) (q (w 0x26ec57e421b8436 0x11341d289a912ee 0x12d44a389331d0e 0x177c2ee818b1306) (w 0x256428286d1131e 0x25a4362899b095a 0x25a4765821b0da6 0x86e764821b0da6))) (q (q (w 0x2a3211eca530ac1 0x8dc282876f0abe 0x14d211bc11306aa 0x86a12ac44d0a0a) (w 0x28a42b0425987ce 0x96612c88b684bb 0x86c4c785bd047d 0xf9e25a8eca86d7)) (q (w 0x1a740ce81810185 0x1b1459b8e451426 0x3e42ed85dd0bc2 0x216c0df88351d92) (w 0x11d40e387e5036e 0xdac31383f307ce 0x1e6207cc3f90a66 0x260c3018e611a3a))))))) (q (q (q (q (q (q (w 0x86c2be823f0b56 0x24cc1b58259053a 0x66c4ac850507ce 0x285a07cc0f91336) (w 0x6061aa81131202 0x176c2f084f10d39 0x6765428b728337 0x3b2211fc75118dd)) (q (w 0x20d410d86750336 0x1a3407c89690376 0x67207cc0f912d2 0x286c1ba419b874a) (w 0x1441df419d938a 0x43e08787208437 0x18c212cc06d07a9 0xa741ba436b853a))) (q (q (w 0x42408886ec87cf 0xfe618189ac87e7 0x12f21fec3890799 0x18c22edc54508de) (w 0x180c2b345dd880a 0x3e607c8eb88bbf 0x2dca2f0cc8f0f4d 0x20c75745e593a6)) (q (w 0x1c8608c86e68d1b 0x1baa3b7c02b0735 0x1094317477f83fa 0x3dc3b044258852) (w 0x147c729442981fe 0x5be0b783748fcb 0x1c92407c6c91851 0xa1c10e483584c6)))) (q (q (q (w 0xd9c42dc1a7009e 0x1b5452f48b79152 0x26246c7898a91ab 0x2062478c9651062) (w 0x2406411883d1152 0x139245bc51f116d 0x8a2272c7030ef6 0x1b5446f40438086)) (q (w 0x23343f288dc8ef7 0x237e460884511b6 0x2400780130f75 0x20543648d8e9267) (w 0x1fe440388170fde 0x25666068852928f 0xaec17e81d317d9 0x1eda4b4c0f9060a))) (q (q (w 0x19324bbc21701ea 0x291a4c1c5e90b7e 0x23a24c7c0fb060a 0xc1417e495992b2) (w 0x235c36489f89327 0x233446d88dd119e 0x266e0ee8226932f 0x27461c683a31ccd)) (q (w 0x27e641e898f11f1 0x15da50ac0f917c5 0x7c1164a1b842e 0x1cc02c4a298032) (w 0xaec4c94a578152 0x2bf60548058950b 0x2d9e2d4860b1809 0x2e7e49584f1104d))))) (q (q (q (q (w 0x2f8e2f485bf0aad 0x325643084f11031 0x274265fc04f0439 0x28c24e8c387074e) (w 0x9c46048a89063e 0x19f45db8be303a2 0xfc0214a3181f2 0x10401e8228807f)) (q (w 0x18c201ec03f0922 0x102c2ee403f8812 0x10621284c309ca 0xfe222803f07d5) (w 0x10e0ea81d305f1 0x3a32212c1150921 0x159a222c5470c16 0x1d1438a45dd83fe))) (q (q (w 0x2f8e09387788e8b 0x139c27688a71265 0x2374364899711ae 0x201a499c0f9119a) (w 0x18646fa495992b2 0x360e2d4854e932f 0x7ca6c7c11505c5 0x151c6c14df18bea)) (q (w 0x97e07c825e9b07 0x2ada3ebc0f90fad 0x3e44384ab781f2 0x2ace07c8ab290e3) (w 0x2a4257cc0f915f1 0x3e44e54a9181f2 0x133e07c84ce9397 0x28f254cc0f91531)))) (q (q (q (w 0x3e45254a3d81f2 0x2a5607c8a949497 0x2fd2609c0f91825 0x3e45fd4bf581f2) (w 0x2fb607c8bec97f7 0x2248cc0f91231 0x3e4007400981f2 0x4e07c8012801f)) (q (w 0x322a484c0f91211 0x3e463e4c8b81f2 0x329e07c8ca698fb 0x33ea679c0f919e5) (w 0x3e46a24cfb81f2 0x353e07c8d4e9a8b 0x372a6f4c0f91bd1 0x3e463d4dcb81f2))) (q (q (w 0x244e07c891298f7 0x36ba22ac0f908a9 0x3e47284daf81f2 0x32ae07c8caa9c2f) (w 0x39fa710c0f91cf5 0x3e45744e5181f2 0x3e607c8aca95d3 0x2232132c26503b9)) (q (w 0x22244508895088a 0x25644b84acb83a6 0x243dd4959919a 0x2064606883c9ca7) (w 0x39c42fd4e7b9046 0x2400987a49cff 0x3a163018c509d07 0x1eca743c0130ef1)))))) (q (q (q (q (q (w 0x3a360048013001e 0x3a4e009800f1ca5 0x3a760ea81d105ad 0x3a86091836701f1) (w 0xd9c50486530d7d 0x4c3af4ea58246 0x33e4609475f8012 0x36161b48d849d57)) (q (w 0x32147554ead952a 0xda412f4eaf8cfa 0x3ade5fd88fa9d6b 0x69a75cc2bd1365) (w 0x36fe09080b51b7e 0x3aee46080eb0ff5 0x348a75ec0970071 0x37da691c1e70b8e))) (q (q (w 0x3c7434ec38b5e 0xcdc3924e878012 0x3ac46643338666 0x13b46db4337900e) (w 0x30a430c86171bd2 0x184c54a4ec79bea 0x19f43fa8ec69d93 0xe9c2484ec78d92)) (q (w 0x3b361b48c289d97 0x366c16b8a951d72 0x91a768c1e71d3a 0xda46c34ed3840e) (w 0x28c63638a309b0f 0x3b5e40880eb11ad 0x2b743f780ef0ff1 0x233c075880881df)))) (q (q (q (w 0x26c04e85fa95bb 0x26d276cc18d0d46 0x390276dc459075a 0x361c6094e4186d2) (w 0x3b2e08c8eca9dbb 0x3b7e3638ead1901 0x3b0a770cd871529 0x2ccc17e4ee383ce)) (q (w 0x2be451a4b3383a6 0x1f1a51ac3651496 0x82c4c94ee5836a 0x1b2455989fa9327) (w 0xe846d2892493f7 0xa94155825e9dcf 0x26c0ab825e9dd3 0x3bae559818d030e))) (q (q (w 0x97a776c1e71ce9 0x3b62777c36306ba 0xb5416d865303ce 0x10ec2984ed9868e) (w 0x3e2778cc29166e 0xa0c54a40f99496 0x118c732869f0c9a 0x184c3244e658bde)) (q (w 0x103c19f8a951dd2 0x19f42f7869d0d3e 0x207c4c788a29de7 0x77c73a4ef5914a) (w 0x81c05980589def 0x8342968d189df3 0x28245038ea50ca6 0x2cfc3fd4d1986ce))))) (q (q (q (q (w 0x237e08688de967f 0x3aba752ca950d41 0x3fc3da4eaf8a3e 0x264a77dc7ef01ee) (w 0xadc3e649938576 0x1e404380830fc2 0x3bfe33588549dfb 0x3aba5f1cbe311ed)) (q (w 0x902757ce9d0d92 0xb0c6174f01808e 0x13c44cb89fa9e07 0x1d7e007875e9e0b) (w 0x18ba741c00f1d05 0xaec61746058c0a 0x2acc5d8825e9e0f 0x30bc32b8a0e9763))) (q (q (w 0x194c5114f098b76 0xb5476c81df014a 0x288e4d782db031a 0x292276cc32f04bd) (w 0x29261a28a951dde 0x542785cee90491 0x2b92786c0790242 0xe347404f0f952a)) (q (w 0x4b409987b69d03 0x37c07486ec9e23 0x25f4523882e9e27 0x3c5e5248eec9e2b) (w 0x22344c48a951dd9 0x9fc1204f1992e6 0x16bc1234f1b952a 0x79c6fb4f1d841e)))) (q (q (q (w 0xf741608f0a9bef 0x17341068f09185e 0x1b5422d85449e13 0x3bbc374825e9e17) (w 0x1826304862a9e3f 0x2232790cb950919 0x1d8a446c1d5185e 0x9d412f4f2380f2)) (q (w 0x21ac57888989e4b 0x3bbc6894f2783a2 0xaec16a8b1d15f2 0x4cc096891c9a27) (w 0x220e44185769e53 0x2e4c2ba4f2b8b72 0x20e407288129e5b 0x3cc62e2886c9e5f))) (q (q (w 0x3cce2ab87fd0071 0xbe4120826b1495 0x20f407288169e6b 0x48c5f8885e9e6f) (w 0x4b400a4f39820a 0x20ec0df896e9e77 0x20640df88529e7b 0x20b407288069e7f)) (q (w 0x3d0e4628bec9e83 0x3d1640c80e50fe1 0x2726247834f1391 0xd8c7778af91ded) (w 0xb461688f1a9def 0x1df25f3c4ff17cd 0x49c1b2884b17e2 0x2f8417c8105023a)))))))))) (q (q (q (q (q (w 0x2be468981e5040a 0x3ec68b8f2715e2 0x3c0409d4d138576 0x81417c8ef704fe) (w 0x2fb277bc2bb15f2 0x3bba780c76703be 0x1b5c716475d8eba 0xc09381009c5b)) (q (w 0x2a545844f1b819a 0xf9425c4b0985aa 0x171479885570496 0x18fe31f86da9e8f) (w 0x21a27a4ce050349 0x3a2c12448698da6 0x10dc12f82ab1e12 0x270c507828d1726))) (q (q (w 0xb0432b82ff0b72 0x2a6c38f4f0985fa 0x26745f287e89537 0x170414982a3130e) (w 0x4ec70e8dff19fa 0x33478d88130202 0x240c15d84891e72 0xe9454d4dff840a)) (q (w 0x3c1c524898710be 0x3bb454a83471bfe 0x33417f4a499132 0x90c123827f1b12) (w 0x240c11085c71c3a 0x269254dc20503ce 0x2a6c49b8a491a1a 0x25ec7768a95040a)))) (q (q (q (w 0x292615d88991346 0x66a686c9031e29 0x1d844bc81331c6a 0xd1c44e4dff92e6) (w 0x38d60f38eed1dee 0x1b4c77bc5b90cf5 0x258a6ffce2d1bfe 0x4cc6ff8855036e)) (q (w 0x122471a897d0ec2 0x5ac68680ff01ee 0x2be477684289bff 0x2f8417e81d30416) (w 0x344c6868dff1e2b 0x1582689c2bb02d6 0x38f430187710f1a 0x1b4c54b8e571bff))) (q (q (w 0x3c6279cc97d12f2 0x7e4102820d171e 0x1b4c080899f1c3a 0x240c54b84b3019a) (w 0x4147168f390b8a 0x3d2e0df89629e73 0x12e27a6c66b105e 0x3d344818f4f828e)) (q (w 0x19ac52484891e72 0x217279cc6610cce 0x3c5e4bc899f1e2e 0x172c4248e2d1e79) (w 0x1f0438f89c51e2e 0x74c1d285650f1a 0xbf41a78f1903f2 0x3ce47838b2717c2))))) (q (q (q (w 0x19ac52482bb1a26 0xe0a689c6610cce 0x154470a82b71c76 0x2a5c36986970972) (w 0x24e42e281e71dda 0x29242448d13125a 0x344e33086670cd6 0x10a428289c91801)) (q (w 0x12240828e3512c6 0x3c540b58d0d01ee 0x10a615d816b1a1a 0x92c1178a950c7d) (w 0x38740428035040a 0x3bb40668101000e 0x1a9c7a6890303ce 0x25e430181cc8c7f))) (q (q (w 0x25f44b18e5d0a0a 0x3bb454a8f3c9393 0x3c640fc81d31392 0x2c9c5f082fd069e) (w 0x2a5c214863f1e0e 0x344c2e784af096a 0x199c3358a490576 0x3c6c09d44298cc2)) (w 0x3adc3f284f1019a 0x22244bf8d450966 0x31fc97d15fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(30,103374078517964623246032903),(31,555401969594952438438998576675246869856304),(32,500916249433730844350698202408922258997276),(33,104465954168995),(51,900803498021822473),(73,900812294652559497),(74,131953274978448),(92,68010157743384189075587206),(101,1932058535269662739),(119,810733705034899477),(120,163423802254450952530827460612),(121,55616823417928518548480145),(124,77075810226505036154028182),(131,1396149973036507155),(135,2150098843603716468584700197396484),(151,968373436358566035),(174,9224371956933029240979),(183,1441185968840482837),(191,8154397711225463095432),(192,572008835561480217),(197,9187550532977523703905),(202,67405731727066671241920652),(205,4685981958111276752969),(206,4685981958109129048112),(229,8265145769249180598430),(230,38387453524891684802379814),(231,1148554810352271544),(238,10773348927599370608644),(249,810742502202318980),(250,1026915284316102788),(251,1026919682631049348),(268,819750800968704134),(269,1035941177416278159),(270,1035923583082487942),(271,1035927981531652230),(279,8707894634869595381927),(283,4685936918815998140441),(286,15237506058024617959497),(287,111527244142544980015390745),(294,307041168527758110209454997532),(298,106390158108042179981795401),(300,99135754491495030840434713),(302,13614192579538177417289),(303,102266259734690),(306,10773389486384832880644),(344,67103315980377507874783391),(347,1031423831812808851),(348,13208364209366676987945),(354,75262642718388286111776792),(360,42040709774929214065692443350488227976),(372,1139534965237235890),(397,1396149423549374502),(400,66498963570875804693971084),(405,124258908332187),(406,1153061707239088283),(409,1819512527668027438),(411,8264952076524132671509),(413,136354743648341),(437,13577312604388730732585),(443,548888),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(453,9408961004756541432034),(455,11953940565911115702276),(460,123155772080153),(461,112163609419908),(462,1148557009912176828),(463,125358017388676),(469,12027736546106405347334),(477,1035945575865450695),(478,963883583378350214),(479,1035941177416278150),(480,1035945575462789254),(481,1035945575865442438),(487,1491011),(499,1441214007326769193),(501,15053020595190753755202),(503,923326993851793540),(505,15089828501747556081668),(506,932334193106534532),(508,855784546662424726),(509,986377388634980484),(510,99135754586074471910154310),(511,119860593524899),(526,9445872513900143747292),(530,1540278906014588947),(531,15237582624165011775561),(532,3732416507836414716260124419858484),(533,33249297426092078395867158),(546,1148550411634647206),(549,6678428501746964791380),(553,572010484828921894),(554,1013429776953188487),(565,8892253978219175354504),(571,1860056472676524094),(576,119861130453138),(587,194072325898302),(591,122608969900183),(610,1891563526716874778),(615,633901471333153050184327495884),(620,9408852908469007302810),(623,89464347903039054343864345),(626,2515281263158786803703400460992540),(636,138553499295900),(638,62871669684270893469147278),(644,1144031963700273247),(676,15436906723),(688,13208364209916567281737),(695,15033409632),(696,131404995559591),(715,1026930674324283476),(749,633900261816965561004399460497),(750,108202919607636518030991401),(751,108203546837467972772610086),(752,207266465431607),(754,1860056472676524126),(755,307042076661112988414421516332),(765,1080994217999302828),(766,1135039063399170220),(767,833265998501306502),(770,111225344837137533896097839),(772,111225861386506744799559727),(783,1144046262788341934),(784,1080995317645164718),(785,1144046262788145326),(786,633902075796053850299794063534),(799,2776753152124572749723065397226853551351758948),(836,1144052860663316666),(838,6789163013784072274053),(856,1148554810351878313),(859,28253823080),(880,178283313818643190094904737796),(881,67708037108554362927185950),(882,14352044320389790793794),(883,1787965337157812228),(884,8191210155471250104470),(885,1823994134176776196),(886,1842008532686258180),(887,7748447747163028619411),(888,1878051627853185044),(889,572010484828921878),(890,1544791853705510950),(891,34155733401264832295256072),(892,3547447),(893,227057674412070),(894,2576145827361938038853907807453232),(896,3350793),(897,14794766178158820032578),(898,9482775003198496850098),(900,3449113),(902,3514649),(903,3547417),(908,3449129),(909,14362001461),(911,210015244443679),(912,119989097627488584571437060),(913,1080994217999442092),(914,1819512527466643500),(915,2548009),(917,3449143),(920,9187334333253817720985),(921,2031844),(922,4686017987458655248425),(926,3547457),(927,8191183131675536384150),(929,3252549),(930,2662693),(932,3187015),(933,252563344724350999821138575364),(936,3023177),(937,3481929),(938,2941257),(940,1878052727834763290),(941,14610298737421724516418),(942,31739152230397205680303013565392134277),(943,981897982156013608),(944,1026900988382969956),(945,900800198816596040),(947,1121499673590669476),(950,2810153),(951,112163609419913),(953,423386197419933718),(955,80273342496852),(956,1134987379439861884),(957,9335137994716411764893),(958,1143994578694602878),(959,122406174453919455710953476),(960,257520848090887012944982867976),(961,3514721),(962,1080944183911415920),(963,2941225),(965,3449191),(966,3481959),(970,846776247694557221),(971,963850593599782998),(974,3481969),(975,569509848836932697064733999257),(978,819735405523927094),(980,3449209),(981,8855337958878606925848),(985,1035908187637710950),(986,684627416702812184),(987,1008886589873487968),(988,14130714927699797540944),(989,810728206269186100),(998,657604719426961424),(1001,69824827285535),(1002,1126026915805282482),(1003,8523251547150365327510),(1010,1148557008301383839),(1017,130305551278212),(1022,138554573168781),(1023,4169450589554852831249),(1031,1148557008301703358),(1037,1337629569448730662),(1042,68009752131199995640766599),(1050,14905446626656816316453),(1055,130305551278217),(1060,1139547611097530552),(1061,711649014467035166),(1069,69521425837986203972133014),(1074,77077802650529023699435670),(1076,9335178538108174434461),(1078,1148554809748234424),(1080,636377351706831180215142916232),(1081,1697914241036107814),(1082,68915560935102388437680265),(1083,6678482547142590365841),(1085,7674633757517367353480),(1087,1076477972109123718),(1089,70126220951341722898841734),(1091,1148554810352263394),(1093,72544293960510362747117716),(1094,6789226070776596316262),(1095,1116994424628510761),(1096,1117012568181407864),(1097,572010484828921881),(1099,75564874335441879613825181),(1101,1148554810352263352),(1103,112163609419941),(1107,9445881522748665897167),(1108,9408663734191356371094),(1115,631418941572030871145016451222),(1122,9150409303414520447096),(1130,9335178533710127866013),(1135,3651145727027443166898294345637911),(1136,170430141227039),(1144,633894820027031418338370387996),(1149,846777347407683732),(1150,238048428613654),(1152,440756830163169145189180882972),(1153,1031424932129874068),(1154,623994626029900987564490457236),(1155,69822882502617717389164677),(1156,1148541615004549255),(1157,119860593524820),(1158,77380587633869427754893516),(1159,77078245219249011094184093),(1160,1080968925809049744),(1161,631422264494694302494345109649),(1162,8449437547607555735699),(1163,815235655193903188),(1164,77075810226508334890238102),(1166,1116972980930379896),(1168,1867897),(1169,8523364128893101547655),(1170,8486403092793753395252),(1177,626452066189423091919782412340),(1187,45943830283361617287807000),(1196,67704494910301063121977368),(1204,9408663735841026416790),(1211,4685791270896170439204197865914464),(1217,77380587593330982452273328),(1223,1139511323186667673),(1225,6752323575429251383431),(1227,9408979015306290380975),(1229,49187358565167906820731697376048496644),(1236,1540287703718486089),(1237,828761848849604741),(1238,855785096552554646),(1239,6936804533563372576901),(1240,779213455781740692),(1241,77380661434346623051677854),(1242,69823140833611887920095368),(1243,108313439240333),(1244,3383639),(1245,2810185),(1246,31133308234815862091358230),(1247,3383607),(1248,154485544902678),(1249,1071984270166614182),(1250,1720444884228038718),(1251,31133049917338538830143508),(1253,68009604521225754697244822),(1254,423386197889835039),(1255,1148557009039925468),(1256,2150158273491421285300415744196626),(1257,3383679),(1258,6936791010669057171596),(1259,689133764974641182),(1260,76473745654672370307825840),(1261,572008835561537558),(1262,8560320698774472663204),(1263,1148557009912430812),(1264,71334740735372763992096820),(1265,8744567407048492089396),(1266,1067421288924741716),(1267,136899466002504),(1268,84120693276744),(1269,65976335400984),(1270,84120693375048),(1271,1117016412914647112),(1272,1121506818335178776),(1273,65977140707352),(1274,3137913),(1275,28413151353713249686683668),(1276,76776124413265903276703772),(1277,77078356066364781036322973),(1278,1544788004811014224),(1279,76774980719648479999344782),(1280,833265447134494760),(1281,84119082664008),(1282,1616848897383784521),(1283,9408668240539762811030),(1284,9408668240540568117398),(1285,3416405),(1286,8596867351469420511256),(1287,8560329705973257527465),(1288,833250051756556328),(1289,1153061709319864508),(1290,626473526762809314453939830934),(1291,210015244501047),(1292,707149264137011284),(1293,8560329705973257527431),(1294,1148557008301686972),(1295,9334908288592877338778),(1296,810732053619867700),(1297,5132043907440586483128774136406164),(1298,163281637924902),(1299,202868419051582),(1300,10920940892388331790341),(1301,9445872508951536042172),(1302,1153060608666992819),(1303,262470492037476332793191841836),(1304,77078356138427326098120900),(1305,846777897163399315),(1306,5172487397643522999219932435292308),(1307,59848580340445931772117127),(1308,9445872513898734067869),(1309,689132662241525788),(1310,105015844151461),(1311,9445872508949925167261),(1312,110511187230806),(1313,84120693293128),(1314,8781695141206178586793),(1315,9334881264245931221140),(1316,5030493198955106014980563597557847),(1317,1148522920622260386),(1318,1148557009912398008),(1319,1153058409375244457),(1320,1044936279962443912),(1321,3383655),(1322,77380587593335931865440464),(1323,59847953106113079178043527),(1324,138550545711189),(1325,70126220762169645747732615),(1326,8523301086745796616327),(1327,9445872513899069612189),(1328,689133764974657566),(1329,101166009729078),(1330,9371635123209427206198),(1331,8117553784115361456276),(1332,1474685),(1333,8707908162160278929492),(1334,1121498017678393368),(1335,1121498015665127448),(1336,170432825581606),(1337,8855473082259450224692),(1338,628941247698974383220349649038),(1339,1017933926403367090),(1340,9334881264245931221125),(1341,10604445793),(1342,1044961022799618212),(1343,38387195238940657773371433),(1344,3449175),(1345,3137879),(1346,824258248752439446),(1347,3449161),(1348,1153061709319880926),(1349,210560637919270),(1350,572008833883758630),(1351,31434358953969869062979620),(1352,76171182117838041390874820),(1353,623994324093810174514053849224),(1354,1139514621721690274),(1355,1153058409375260853),(1356,626453277144609765429198618758),(1357,5030604618998918631017312618356856),(1358,227052842434582),(1359,828762948898160788),(1360,1540300898059345990),(1361,138548666343448),(1362,16912678936),(1363,123158725328983),(1364,109961364119639),(1365,83569393983561),(1366,125354526810136),(1367,936845489248256009),(1368,1139531116677685405),(1369,1139514621251829917),(1370,9335097462319832735940),(1371,55617340025844523399823508),(1372,9335097462319832735908),(1373,7674768858908179153032),(1374,1126024165750956215),(1375,1661881595122647120),(1376,3514711),(1377,10201571352),(1378,115459204999272809710477406),(1379,12080619604),(1380,10920981453922841731110),(1381,734156016010969188),(1382,3210048754887929675798),(1383,15033172021),(1384,1148555905367113890),(1385,89464347903039054343880729),(1386,999886538451083406),(1387,3514697),(1388,2695465),(1389,257515709381291302889053274120),(1390,8412526029114077519893),(1391,1017933926738911410),(1392,824258248953725061),(1393,8301958157414907936913),(1394,846777897297813668),(1395,3547433),(1396,1040433780048076967),(1397,99136086609449551411879944),(1398,9408979020804116619421),(1399,8449455563656272453805),(1400,1121496924677243028),(1401,1144046262788145329),(1402,9445818463007429746864),(1403,1080989261941514281),(1404,851279847053607069),(1405,138553766936661),(1406,59847953106111429574983815),(1407,9482747975546707083364),(1408,1157562001888608368),(1409,139653278580821),(1410,1130506872711053460),(1411,9408830389920510238877),(1412,472948712273240629038416101524),(1413,139650057355349),(1414,125357748035656),(1415,98967321485352),(1416,109963243069512),(1417,15827774833589406449732),(1418,7379400237759766667285),(1419,8855139778500810186773),(1420,131956697071701),(1421,1121499673590669445),(1422,828761849185280148),(1423,125356405981269),(1424,15302295637),(1425,100067638419510),(1426,756683907134595081),(1427,1121500773102297238),(1428,9335097462319832473764),(1429,391851654179504150),(1430,136903627538528),(1431,3481897),(1432,89464679944432381115809817),(1433,64684320575458385245487256),(1434,1396163716931960863),(1435,1153061709319880894),(1436,6715326459403781218327),(1437,38387564232380474274332720),(1438,10957834394281592782856),(1439,6715317487940734992405),(1440,9445872477612233072813),(1441,138004615635100),(1442,15301845076),(1443,16912121909),(1444,89464237222577360865640456),(1445,628941247698974383220349583383),(1446,7674638263315883761806),(1447,8892267487367984693388),(1448,16912449589),(1449,98966516277300),(1450,99136086640974748803473425),(1451,12214837302),(1452,7674534665130284777605),(1453,138548935098465),(1454,680091377186824230),(1455,9445872508950931800237),(1456,15301509173),(1457,828746454007996425),(1458,6494042135699504857224),(1459,1148550411634647238),(1460,6936804533563037032601),(1461,10469777492),(1462,136899466018900),(1463,9408839390520346402970),(1464,7674638264415529607304),(1465,1720444884228038750),(1466,314470926191642825358326612016),(1467,197370860912702),(1468,1121528813937500344),(1469,1121528813870391480),(1470,9372026958370261237918),(1471,139650795937950),(1472,1121523316177813670),(1473,963857191877664901),(1474,8117414164280441471121),(1475,631419243840446821342454792354),(1476,711616575517696023),(1477,8412562077158187901096),(1478,9445881521098324426911),(1479,38387564200843729929814038),(1480,896317493198864519),(1481,1144046262788087982),(1482,12654934849062871531528),(1483,8781695141208258961583),(1484,16913301625),(1485,34156213174255431560069158),(1486,15200626083974682902576),(1487,9335047906772287815708),(1488,71937838568131166416920721),(1489,1130506872912519316),(1490,8523251547150365376687),(1491,4464580488032411901977),(1492,75564874335441879278280861),(1493,210562785665046),(1494,846777897163235461),(1495,1044962122311188591),(1496,626464157218722869561510830228),(1497,16912449657),(1498,2064505),(1499,9445872513900143747260),(1500,1080990362929848404),(1501,1044962122310688903),(1502,855771350442295391),(1503,1022420481855627428),(1504,99136086640974748669059080),(1505,1022418282630906004),(1506,1067447680156934276),(1507,1085494519158849702),(1508,8449626707038779580580),(1509,99135754491495030840434705),(1510,8523224525002509566087),(1511,31133049917342388060471318),(1512,8855256897381701705751),(1513,8191210148874180280465),(1514,5030552625516973389041000359534712),(1515,628948804001783746175322800278),(1516,1135011021691650204),(1517,8449437547608159715461),(1518,1076461478293684399),(1519,77380661434325732129390767),(1520,828762948898250902),(1521,76167972019532010070442038),(1522,314470925933311835585707712529),(1523,1148555356684542047),(1524,131951059410985),(1525,1017928977191755954),(1526,77075810226509984157679766),(1527,13208332683068834390054),(1528,69824827088918),(1529,1080961229026295973),(1530,76773578771606326192816276),(1531,8855121781692070961176),(1532,71939277553794800009076881),(1533,633902378470018916152197423266),(1534,792725353370058887),(1535,85772108734599),(1536,1121500773102297223),(1537,8892375604550803497161),(1538,1071984270167023814),(1539,12654934852911363571720),(1540,77380661380303427791585442),(1541,1080973869852729385),(1542,1148518522441425049),(1543,9297978755151536250903),(1544,1130533264211607716),(1545,77380661294708645384437919),(1546,8486322015906839584791),(1547,125355601207437),(1548,15302295673),(1549,455617249381100916695742120071),(1550,532369834232725859626782916743),(1551,860283745827127432),(1552,846777897163571333),(1553,68916889132195395157598356),(1554,564567155771016743521914953876),(1555,99136086640987943144554504),(1556,1153061709319749822),(1557,633901773084911518939671339176),(1558,10921224649951651635236),(1559,8523224525002509721750),(1560,13208364209916567019561),(1561,13208440776058034642985),(1562,1139540462862303411),(1563,8449455565305607004329),(1564,1139547611097522360),(1565,16644866132),(1566,1657386792460812336),(1567,1148557009375518910),(1568,1080995314088083621),(1569,1153060607593251003),(1570,1026918033095172228),(1571,887303695062114436),(1572,175933739221052),(1573,14093884489946423025695),(1574,9445872513899875115196),(1575,9150589481488032718968),(1576,13577312605488242360361),(1577,1144034165945630846),(1578,136354743689336),(1579,490277453827749954677296398471),(1580,53199119352651849338519687),(1581,227057674731582),(1582,16913301588),(1583,74960337607122626161082516),(1584,1148557009375576286),(1585,9445881522747390484639),(1586,1148557009375445182),(1587,1139542110049312935),(1588,9408979025201223557279),(1589,77380587498732848476881044),(1590,210015244607582),(1591,99135754491495030974652441),(1592,108312969494662),(1593,631425591586668718407550746814),(1594,22079807592),(1595,7932955736241568268447),(1596,77380587593332632860598448),(1597,5192923329041194566386265514852509),(1598,77078356138423475055640735),(1599,8892262985418564313228),(1600,1148557009375428796),(1601,8892375605650314944687),(1602,1148557009375109293),(1603,981902380337037398),(1604,1148548762098712766),(1605,77078356138423475190014114),(1606,16643981413),(1607,227057674731575),(1608,9335169515514481582200),(1609,1139540462862303419),(1610,8302030215556687446044),(1611,8781690634858913194150),(1612,571990141716267030),(1613,9150670547930928717944),(1614,5192923331156999159598113203921016),(1615,9445872508951535780027),(1616,16912261204),(1617,75264044833085625088704680),(1618,138553766740053),(1619,633901773896662832675353378978),(1620,12101951378659562012680),(1621,981897982156251301),(1622,170432825581590),(1623,9408961006405741690977),(1624,2941239),(1625,197366498385958),(1626,633902378027445672222330732703),(1627,207262103035942),(1628,237503035326526),(1629,227057674862654),(1630,1004420922860011550),(1631,1035923583082487951),(1632,9335174030109158318237),(1633,1148557009912430780),(1634,1148557009912316094),(1635,16107044965),(1636,103366442524835),(1637,70126220933327874010955926),(1638,564557484106178380711255556244),(1639,8892267488467496321164),(1640,125356540076086),(1641,15302311990),(1642,1080983771162443888),(1643,16912449637),(1644,626461136084909589234153734276),(1645,70126220951332925597876358),(1646,10604224542),(1647,207266465112102),(1648,4685981958661636284457),(1649,77380661420845722727334094),(1650,77380661434356521609445582),(1651,76473745654667421699965096),(1652,15301845092),(1653,631425893781194103469796458668),(1654,5192923331759285186911614091829302),(1655,1616826354777767958),(1656,17047519358),(1657,5192928280801425499380662037373073),(1658,8117490733720443977873),(1659,8892267488468435869836),(1660,9445881521099398045855),(1661,631425893781140035533712720034),(1662,8523224525002509770911),(1663,14362124374),(1664,66800826086393288456257672),(1665,1126024166489415858),(1666,7895918079571503816727),(1667,11474343210751126437896),(1668,1144046262788169902),(1669,170427993546777),(1671,1148557009375060127),(1672,936845489248256133),(1674,119861130453143),(1675,6936791021115223023769),(1676,42540468473833075305856787603927539862),(1677,38387564200847579160322110),(1678,1860043277261791305),(1679,14093884491596093440062),(1680,1044962122512015495),(1681,69218419646861845674139796),(1682,68915560935102388437680260),(1683,7674638263315883761800),(1684,13614192579538177277990),(1685,8892375604550803300525),(1686,9335119980314076512296),(1687,1153058409979633848),(1688,9187302805307445731481),(1689,1062977070912282788),(1690,1153058409979617464),(1691,1148554810352246968),(1692,6789108968389319204997),(1693,1121526065091354820),(1694,6457112614357020278920),(1695,9187519006128649724039),(1696,8892371076208741654664),(1697,1139547611097505976),(1699,69520245219352135872135336),(1700,1121527164602982497),(1701,1153058409308528824),(1702,1008927827197288604),(1703,633902377326298265033976938658),(1704,227054990180374),(1705,9445881505702812721327),(1706,1035925232349929606),(1707,15200585535083281694728),(1708,8191210144476133769351),(1709,67102393580122876247457927),(1710,8449437548707872874653),(1711,8449437547608159789189),(1712,6789226075724600041607),(1713,636377653938286083873711759529),(1714,1540278906014588953),(1715,77380144848956864486310063),(1716,70126220762165797121491079),(1717,10921224649951651635208),(1718,1135037410910355612),(1719,38387564200849228427763774),(1720,170434436251703),(1721,70126147096801536703266948),(1722,71335183677961894102401192),(1723,9150490359409638965264),(1724,70126220762173494038659208),(1725,1121523316177100897),(1726,13577871053491303743536),(1727,9335137994716412084412),(1728,188570405363734),(1729,1085497268072390852),(1730,9445881516150320652447),(1731,9445881505701805940886),(1732,74960817064825511073480744),(1733,9408924968812025708689),(1734,9335137992517187502225),(1735,1396163717401862163),(1736,1148557009375502556),(1737,8449455562006669271173),(1738,8781695141208057831625),(1739,9408884439714182586569),(1740,8449455563656138137748),(1741,8449455562006065258644),(1742,9445881521099398504670),(1743,544759511306613043529272934533),(1744,13909313446075121041416),(1745,9445881516150522241214),(1746,1040457421293019305),(1747,9445881514501254660255),(1748,9445881516149314142367),(1749,1697904892972556313),(1750,10604380257),(1751,76473265944715673285705885),(1752,206716307120201),(1753,9408979025201894645919),(1754,9335178538108174377117),(1755,981897982155882520),(1756,9187325324955051303060),(1757,9408839372927086542990),(1758,6789163011584847675537),(1759,549711271537546043973914738823),(1760,9408979025751650582687),(1761,1080990362527146057),(1762,210015244632119),(1763,1932092073595822105),(1764,9335097462319832539309),(1765,77380661434355418943291554),(1766,9335174030110970257577),(1767,8523395679382683246727),(1768,9335137996365948010660),(1769,70126147164359930502480004),(1770,76473118411324069437014148),(1771,1044962120431878255),(1772,257517825001475639486164705288),(1773,1396163717401862169),(1774,238052790689814),(1775,1860034479021023257),(1776,1153058409173942441),(1777,71335183677961894706487477),(1778,8191210140077684539527),(1779,3800421130838347161622),(1780,77380587633858430155210914),(1781,6789194545579405975685),(1782,8191322758109539254407),(1783,923346238124040346),(1784,76473302878739515617616004),(1785,77380144857966262831538351),(1786,1148557009174143198),(1787,8560329707622390735017),(1788,1441221703773904944),(1789,1396185709312139289),(1790,1135039063399170237),(1791,38387564205356126590017558),(1792,6789217068525815013509),(1793,8449626711987856973988),(1794,131957436235919),(1795,1540300898059345942),(1796,1153058409375260841),(1797,77380587593332631719485585),(1798,1153060607526084765),(1799,1139547611097137321),(1800,77380144857966264442233029),(1801,170980367065110),(1802,824258248953766021),(1803,1013429776952729733),(1804,31133566520765789206003734),(1805,8523251547150365376681),(1806,70124486754712069675851909),(1807,69824827088921),(1808,75262642858011976906588310),(1809,1153060606586691772),(1810,163286000001062),(1811,121509458256037),(1812,1400679964231917606),(1813,71335183677961896854094021),(1814,1121528813467394217),(1815,633900262407274883261902012568),(1816,75264081708555524902273188),(1817,10330568524683177787400),(1818,311734208680883386868466168640867996418172),(1819,1148557008368713906),(1820,9445872508950931742893),(1821,70124486763719268796407943),(1822,1540287703248609302),(1823,1396163716931960851),(1824,9408965504507206557855),(1825,1540300897387995167),(1826,1148557009912447198),(1827,215421516141055859897210675204),(1828,9335178530961348853917),(1829,9408852905719624155286),(1830,9445818456959444689053),(1831,1720444884026613847),(1832,77078245444448234050519202),(1833,65894058146388948185825332),(1834,77380587633869427217891501),(1835,1121524411662123108),(1836,136894969708568),(1837,1157562001754292308),(1838,1139547611097129129),(1839,71939646596753318401589398),(1840,111225344864159682557190192),(1841,1008926177124515936),(1842,5192923331761462132455273691259042),(1843,262470492037476332790507159556),(1844,9335047910074916995096),(1845,77077323039688356548247576),(1846,8560118009301034123397),(1847,1153060608667254963),(1848,1067474069576982676),(1849,824258249356419222),(1850,846777347407683748),(1851,163423802254450953630540414980),(1852,119687567288493311217205314),(1853,54709649410832983379918876),(1854,8449433044008532385925),(1855,72544293960510363820859540),(1856,2150158272886700121074969509773318),(1857,981897982156128310),(1858,111225861386504545709457449),(1859,1135026966690889852),(1860,1071983720075411495),(1861,963883583378350217),(1862,1035947774888738918),(1863,89464348029142593159110664),(1864,1071984270166999175),(1865,981897982156111924),(1866,3210048754887929675807),(1867,11474343214599618478088),(1868,1396172513494884393),(1869,1531332181376016404),(1870,101167217795220),(1871,1950072384023330824),(1872,631405037375529256173798940825),(1873,89464348038150891925479432),(1874,77380587633858429484122274),(1875,99135754595085519656919108),(1876,1860034478551121945),(1877,633902378359572659780545953951),(1878,5192928284428313593642551459725471),(1879,631425893485978620105233522836),(1880,999908531435200647),(1881,1950128464552452137),(1882,9408699767386824523935),(1883,5192928284426210489173364251574420),(1884,633902378470167533840254787742),(1885,6715425574331791884309),(1886,59243416400319521383055493),(1887,855785096552554662),(1888,623978001639660807331530440857),(1889,1040457421158686884),(1890,1121520016099434630),(1891,631425893117043759524246388760),(1892,77078356138432821441503394),(1893,1540278906215915527),(1894,9445881522747390419103),(1895,1697926885419704361),(1896,348491518001423304143981938470429096353940),(1897,70124486727690471777304711),(1898,1540287703248461831),(1899,8855247886883912065045),(1900,619027450555899340452879679642),(1901,69823103940122639177228424),(1902,77380661294707545201696918),(1903,631425893485965129097560735903),(1904,5192928284427612468744563471933590),(1905,1040457421158785193),(1906,83572547641368),(1907,567036991036003969187728384052),(1908,1085469776657326242),(1909,626464157218677831915835392145),(1910,1031427681043259561),(1911,860288145685758111),(1912,633902378470176560832933511326),(1913,633902378470253114877558464674),(1914,76470756885714495001133084),(1915,1153058409308160169),(1916,59848285192545700758487175),(1917,6678405983748827086872),(1918,6678482547141717557264),(1919,125354929463326),(1920,5172630999897042825448394121822358),(1921,8523224525001905586323),(1922,77078356093389130800840861),(1923,8523224525002711048342),(1924,42208039758155370701052577470511071382),(1925,9335137992517187502287),(1926,6789163014883583885447),(1927,76471347316702669704560802),(1928,8264965591174996852832),(1929,15089819494548301324294),(1933,824244503850426503),(1934,69823915520285844989608071),(1935,549700692219197857197899096214),(1936,31435539689719520391888904),(1937,60452526669359389095264328),(1938,1067455377946484898),(1939,824248351939559476),(1940,9150409306713055330424),(1941,616563963369094323334083297414),(1942,628946084066479763372562038950),(1943,9150287705672744869909),(1944,9408960999808268959913),(1945,5111761501465224958596606862622853),(1946,42372976196676532995588376372647837832),(1947,9371648634557662142485),(1949,55314223014629288371585052),(1951,123155906789406),(1952,8264843990133075779605),(1953,42374172858843148554837362301851435128),(1954,5829873772402676318229),(1955,42374193270012420156652062832135012504),(1956,72544367756494956485927066),(1957,125359358771229),(1958,125359359230037),(1959,1008923977698173077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751470,get4 s2751470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc454b86d3134d 0x2fec78049c98b8a 0x2bfc444897f0c7e 0x3d3a31fc9c912fa) (w 0x25fc54b8eb70b9e 0x18fc4be8aff1112 0x11941e183e89393 0x9ac15a85fd07da)) (q (w 0x834125822f152a 0x38740428035040a 0x12e478d8101000e 0x2c040a38e350c4e) (w 0x79c7768a97019a 0x18fc4e485c51206 0x2a5c1198766845f 0x74c4be8aff152a))) (q (q (w 0x92c0a68f468467 0xd344d3826b04ee 0x3bb418f8a9515f2 0x8cc2e2890303ce) (w 0x2c9c5f082fd03a6 0x292421482bb045e 0x19ac33386610912 0x3bb454d8a94845f)) (q (w 0x22644d1897b126e 0x1aa46bd88d08467 0x78c59443c396e6 0xbfc77786570853) (w 0x4340fc884505fa 0x234453987f90ac6 0x3b9c0828da5096a 0x1e2c246848f0742)))) (q (q (q (w 0x14141e187bf1502 0x1b4c36288cd11ba 0x39742e288d71c12 0x236443588db119e) (w 0x1984333866b045e 0xc2c18188d8845f 0x2472117c661045e 0x15d231fc11b0242)) (q (w 0x13a444846a98c1e 0x117423488908f17 0x97c568890e9393 0x29263ce8770921f) (w 0x359254dc2a50495 0x147464e4aff8dea 0x11a40534b738cfe 0x82406280bd1bd6))) (q (q (w 0x2a541a280ad0546 0x343628e8890993b 0x235436a8b731c5d 0x3c2a5b9c9a3068e) (w 0x36fc48e4d138a3a 0x22426a2c0f501fa 0x28e441c4deb8a4a 0x90270ec4db09c2)) (q (w 0x79c3f48efd0546 0x20c48e4e2f92f6 0x316271acf0d02a2 0xe8c6ab4c5980ea) (w 0x1b5420e4eb7884e 0x7e45c789869dcf 0x2a543f48e2f193a 0x15424f7c9ef1132))))) (q (q (q (q (w 0x261a64ec5e90b82 0x17cc7374e2f9c7a 0x146c288889109da 0x1b240f382d71da2) (w 0x9041688d529cdf 0x2a542f982071212 0x19f40f38a1d0d3a 0xd1c5b44d538d92)) (q (w 0x3b462fa825e96d3 0xb441dd8435034d 0x2a5410380b31df2 0x3be613f81a685a3) (w 0x97c10380b30482 0x1a8c35085f50a76 0x14dc6a288909e03 0x194c78084e709da))) (q (q (w 0x3c741688c3705a6 0x38d407e891d00f2 0x2da415b88990962 0x2ca412f42d183ce) (w 0x38d620a839a9a8b 0x27ba780c5bb1ad1 0x2f0c64e899d037a 0x18fc07e808305b6)) (q (w 0x20e424482d1020a 0x27be4bd81e716d2 0x27be4f787d310bd 0x26ca168c63f05a1) (w 0xb4475c82d3067e 0x1e46a984ed1212 0x1b2473780fd123a 0x122447a89ef134a)))) (q (q (q (w 0x22644bd82b703ce 0x30dc5df8d4485a3 0x91c125827d152a 0x79c04685c713df) (w 0x351416884b69a8b 0xb464bd84891132 0xd1c6a9c1bb1071 0x38ba785c8131cdf)) (q (w 0x154c39785af1582 0x17cc1aa839b05c6 0x194c15f81011c92 0x3c2c16d8bbf05a6) (w 0x25ec0f386671346 0x24dc40981130cd6 0xb6c7668a949c5f 0x1b0414781a89d9b))) (q (q (w 0x33c1698a9506d2 0x3b3408082bf019a 0x19f4364851f14be 0x268c44c8e2f134a) (w 0x19ac4bd81e70cce 0x16bc6ff8986819f 0xd464e8553133a 0x79c78582db177e)) (q (w 0x37fe33088130226 0x3ad278ac8991dc1 0x30dc5098c290bea 0x2694364851f1e2a) (w 0x14001813d1bfe 0x122444c88f5019e 0x19ac4bd86671346 0x38ba067c661126e)))))) (q (q (q (q (q (w 0x25ec33389a31bfe 0x37fe33089370cd6 0x38be52f81ad1071 0x37fc4d2867d0d92) (w 0x199c4d180cf10be 0x3b4a067c66111ea 0xd41be825f1b12 0xb4c2a98b29057e)) (q (w 0x88461b82db177e 0x30de2e381e71132 0x199c4d180cf1cde 0x1984409866b12f6) (w 0x268c24482d10976 0x8bc330866b0cce 0x46e08d87a4819f 0xe2a168c5cb1535))) (q (q (w 0x1de254dc5b90c32 0x345a6ffc08300f2 0x39be57c825f057a 0x35b2769cf0d10a9) (w 0x2f0c16b8551057a 0x35b60f385c51b36 0x154c78ac7f30aa1 0x3ec57c82da9e2f)) (q (w 0x4543738e789e33 0x38f42468387071a 0x1e3c5058ac1090e 0x26241d285650f12) (w 0x3f43bc803b1e3a 0x20ec6b684e101b6 0x7e413e896f1e32 0x37fc12582470966)))) (q (q (q (w 0x25f42e281e7056e 0x19ac47b889d1272 0x33c11783cf0cce 0x37fe3338afa9adb) (w 0x35b606784b51ad9 0xcfc74e8ecd1365 0x12cc7a54ecd85b6 0x25ca78ecb69105e)) (q (w 0x3c726b4ce571ad2 0x1e41244e578cd6 0x195c2ba8f2b0506 0xd1c7378d170412) (w 0x33ae1ce8cea9cdf 0x16e40ef81d11cdd 0x3c7630085749cdf 0xd6c7694f398d56))) (q (q (w 0x25cc4bf87611ade 0x345c7378ceb057e 0x7940ef8489068e 0x25e42598963125a) (w 0x6fc41780fb1c1e 0x23ac1adc4b312c6 0x33c1178e570cd6 0x1a5c2a84d179ada)) (q (w 0x27ba72bc2db1786 0xe6a4f7c1e714a2 0xe0c6ea4a519572 0xadc4f7808300f2) (w 0x33c68b85c503ce 0x345e06784b51ada 0x15e26b6c0831e45 0x172c5bc4dd58506))))) (q (q (q (q (w 0x38f454189c496f3 0x3a7e74f87749507 0x2e8e6da83471745 0x3b4e06d80e5104e) (w 0x36c0728ba3105d 0x3c8e70789789747 0x1b4c77b89730c06 0x3d1e1a782e29e7b)) (q (w 0x3cf44bf867d0d7a 0x1be43c685610c02 0x25cc71e87750ee2 0x3cf608986d31dee) (w 0x12e27a5c5050335 0x24b447588091e7a 0x8bc2448dff0cd6 0x15426ffcd17019e))) (q (q (w 0x37dc77b8871107e 0x20fe0f385c50a8e 0x9dc20b8b790bf9 0x2f0c16d85530aa2) (w 0x1fca79ec1e70b8a 0x1fce2a98551006a 0xd543c687c11389 0x202c40886030ac2)) (q (w 0x26227a7c7fb102e 0x199c47b4f518cce 0x91c02d81449ea7 0x1c3c3c6856503f2) (w 0x44c6b287750ee2 0x3d3c7a883a51ea6 0x24e27a7c0db03ce 0x3cf45bc8f4f0cce)))) (q (q (q (w 0x1b4c41f85c51e62 0x37fc2e28a4f0972 0x345c067822f0912 0xea41018acc907f) (w 0x33c257883e96f3 0x3c0603d8f009bff 0x90a798cd171559 0x62c54a8c670506)) (q (w 0x26d25e1cbc305b6 0x2bcc68483ed073e 0x29741d885790506 0x293a4dac07b041e) (w 0x77c12f4f3d8d8a 0x3d3e16a82db057a 0x199c4b74f5195f2 0x31661548c589eab))) (q (q (w 0x1eda7abc66b12c5 0xd1c4d78a33136a 0x173c70789b49eb3 0x3cc40e28f569eb7) (w 0xf944384dff9bfe 0x173c2a38df71e63 0x2a8c0e28f549ebb 0x33c41f8d17095e)) (q (w 0x24540de8efa9ebf 0xe627b0c7b50f8e 0x1edc48a8f6381ee 0x12bc7b081c51ecb) (w 0x27bc03d80850116 0x20fc2e78dff1ebe 0x38f2067cd17019e 0x231c4688925172a))))))) (q (q (q (q (q (q (w 0x13a42778012907f 0x3a0437c81069a2f 0x44c71e8b790eea 0x8243118572820f) (w 0x236a7afcf2b077a 0x3da60678f678cce 0x37847b5c66b119d 0x33c46c8f690da6)) (q (w 0x33c7b54f6d8cc2 0x3dc66a188d69edf 0x3dce21d843d13fd 0x352442282090c46) (w 0x249408281171702 0x2304550848f0742 0x198446c8f710c4e 0x15827bac8dd0a0a))) (q (q (w 0xf0a2b0c8d114e6 0x14147ba8ac10f86 0x198446c8f7111ba 0x3dbc2e28a4d096a) (w 0x8bc33088d90ff2 0x33c7b688cd1ed2 0x237444988c08787 0xf0c7b785c5149a)) (q (w 0x23647b48f6d119a 0x33e11780cf0cc2 0x39221e1c4f116e5 0x2dce16c86531cfe) (w 0x2dca73fc45d0149 0x55448e81e50142 0x3c4c0c681870076 0xcea7b4c4f101b6)))) (q (q (q (w 0x3db633080cf0622 0x12f27b7c34305b1 0x35927bac489078a 0x37027bbc145078e) (w 0x269442f8dc18cfa 0x3de61a7835506a6 0x9140c682a3136d 0xe5448e8d89040e)) (q (w 0xafc594855304be 0x13c416c8657057a 0x88406d8f2f068e 0x26de2e381e71132) (w 0x18041d08c05130d 0x1f143148d65138a 0x1cbc37c879d1582 0x102c20282e30e5a))) (q (q (w 0x26744d2850d09ca 0x5ac1a38d7f143a 0x19844b689a30226 0x354c26184db0b8e) (w 0x19847ba89371026 0x36266c0848e980b 0x37dc4c34f7b8226 0x1f1424389c5070a)) (q (w 0xb8c39486f91416 0x35fc50e899d134a 0x37de089834709e2 0x26dc7bd8c051aa6) (w 0x171c4b689a31026 0x3de43308f75126e 0x301633089a312da 0x1b0a5d7c547175d))))) (q (q (q (q (w 0x22442968f798c3a 0x12ea583c659160e 0x3db43338c050a66 0xf3c244831111ea) (w 0x19840678a11045e 0xe9c5ca4c058442 0xe8c6ec4b959d96 0xe8e5ca8f1307d6)) (q (w 0x193c33f800f1ebd 0x1f44239845d121a 0x21ac0e085451e0a 0x2e562dc88db0da6) (w 0x3d9a782cc051ed5 0x2374422851f198a 0x3c4e1a7835506a6 0x3c727b3c39b1521))) (q (q (w 0x3d7c3d08629041e 0x11742a38ad711ae 0x1f4441f83d51b1a 0x171424481c10286) (w 0x1a9c3698545078a 0x28443fc88d90226 0x2eba41fc2210cc2 0xf3431485610742)) (q (w 0x1cb43a9878d0f3a 0x102c6c688d71bb6 0x151427287d10882 0x1b4c26d81bb0382) (w 0x28443fc866711b6 0x13fc33088d9119a 0x130e241850d0986 0x3314722828d1bd1)))) (q (q (q (w 0x13fc26188dd0cfa 0x236c36984db10d6 0x198446c88cd0cce 0x147c6d98c128987) (w 0x23744f088450bea 0x21ac26189db0366 0x236c36984db0226 0x1fe478285c50cce)) (q (w 0xf3c06788c11422 0x23644668221045e 0x231a261c661180a 0x23342618baf895e) (w 0x130e3308c0511b2 0x2374422867d1719 0x130c1a7835506a6 0x230433388db0da6))) (q (q (w 0x301446c88cd045e 0x7a41cd44c38cc2 0x193c2a78551081a 0x301a6c6c5c50d3a) (w 0x27447408d6500ba 0x11046c685e3107e 0x3bc06f84f10a8a 0x14341e28f05079e)) (q (w 0x44c4ed84ff0a16 0x284411788c10ff2 0x236c3698221019e 0x301446c88cd0cce) (w 0x1be46ed405d8cc2 0x371a41fc4870ed6 0xb8c5c0872f0742 0x23442a385530462)))))) (q (q (q (q (q (w 0x17141e78385020e 0x142c28688d91e0a 0x23043fc811313b6 0x19840678a11045e) (w 0x17441f8c050442 0x23041108a110ff2 0x30140678661045e 0x2e04492405d8986)) (q (w 0xb9c6b281f90742 0x1dac3b286f91372 0x6cc42241078226 0x27ea3b5c51f0ecb) (w 0x30a46fa84f1051a 0x3bc3b5866711b6 0x88450887f910d6 0x198446c88dd0d9a))) (q (q (w 0x1c345608f768ed7 0x1dac24382e30e5e 0x23641e2805d020e 0x33c50887f90226) (w 0x8bc46082210cc2 0x130c7828c05119a 0x301446c88cd175e 0x23044668f130cc2)) (q (w 0x301433088d9045e 0x41e1e284b880bb 0x172117ccb51825 0x284460287f9038a) (w 0x1761108661019e 0x33e0828be11529 0xe0a261c5c5149d 0x27bc64e808300f2)))) (q (q (q (w 0x1c360f382b70b82 0x185c6fa476b8676 0x1e2e277878a907f 0x2eda4e8c2bd04bd) (w 0x14b46f54a11952a 0x301e26384f6980b 0x1aa264ec5cf0971 0x193c340825f15d2)) (q (w 0x36066c08e3c996b 0x371e27384ed1d25 0x18226edc66f00b9 0x8347844297852e) (w 0x37ae0e087e88c13 0x3a4e0d38e050d85 0x399a782c1551239 0x8347954f13874e))) (q (q (w 0x38827afc5471e3b 0x48408d4e219dde 0xbfc35a89c28237 0x158a7bbc20d185e) (w 0x2e441bf456396ee 0x3dee2dc8f7696ef 0x87a4ddc9bb0799 0x12043ea421f84fa)) (q (w 0x27361a989cc9efb 0x16bc6bc4f7f8a0e 0xe946a88d569f03 0x11344fe89a89aaf) (w 0x1ba61b086e893fb 0xc2407c824f1a31 0x34661b1830081f3 0x1d8a7c1c11d05f9))))) (q (q (q (q (w 0x3bda7c2c11d024e 0xd9c3984f878616 0x283c1ee82489f13 0x12bc4964f8b841a) (w 0x12bc4714f8d92c6 0xe846eb4f8f91d2 0x141c70988e09baf 0xaa4151825e9c27)) (q (w 0x139c27688909f23 0x80c1d48b2a9f27 0xea61de857a8407 0x3e5630c8369166d) (w 0x284a4fdc4f113f5 0x2acc12f8f978bea 0x359a7cccd870dd2 0xd061a08ab31dd2))) (q (q (w 0xd0464f8ee915e9 0x97a1a0c5c10bd2 0xc0432b82c10d52 0x4843be4af59dde) (w 0x182618586089f37 0x3bda7cec4b312c9 0x12d44974f9f862a 0x48c07c4fa19016)) (q (w 0x265c2738de881f3 0x1fd433e8c291d8e 0x17d42968c129d8f 0x2acc350869f1cd2) (w 0x312a734c7f50cfa 0x2eae28281171756 0x312e4748c9d1c11 0x32763fb84b31161)))) (q (q (q (w 0x3e8e4b28d4b12c5 0x3e964188d4b105d 0xe9e0fe83a71655 0x15cc0fc83a11655) (w 0x186c6db4b2b8aea 0x10b42a24fa784be 0x186c7b94fa9886a 0xa3c53a8b809ee7)) (q (w 0x3eae3118289051a 0x2f2a5e0c06b1781 0x16f44b94fad889e 0x16f44794faf8b62) (w 0x170c4754fb191d6 0x10ec6144fb391c6 0x3eba7dac67d0d7a 0x15345164faf8cd6))) (q (q (w 0x235a7dbc2db1b72 0x3ee646888cd1e96 0x13dc1fb84c719c5 0xe743508fb701f6) (w 0x3eee2d5867d0626 0x180427f8a050bb9 0xe9433e86bd1852 0x3eae7b98faa940b)) (q (w 0x153a43fc87f19b5 0x5542fa8b2918e2 0x10f421d81a11e3e 0x48c2a385ab0c36) (w 0xef41448b809f7b 0x3ef67de8fbf8c46 0x34fc17f83631725 0x3ef60918fbd042e)))))))) (q (q (q (q (q (q (q (w 0x3f0610e80cd05f9 0x2e027e1ce9f091d 0x38f27e2c3a103f2 0x139c3af4e9f9d3e) (w 0x4342878fc29f8f 0x3f2e1bc8e809f93 0x231a7e6c06d1d3d 0x3f3e46888c1138e)) (q (w 0x3f4608981ff0ee5 0x304a7e9c5b70971 0x30a41b48a951f2e 0x2c1660b8b049f2f) (w 0x15e27eac66b12e9 0x2ea412f4fd78c1a 0x1fdc25a88aa9753 0x3f6e059825e9fb3))) (q (q (w 0x1dca7eec4c71121 0x24727efc11903fa 0x37c42a94fe1842e 0x7c42a94df18a9e) (w 0x14c2bb4fe3872a 0x7c4711839a9fcb 0x151c2f485510a9e 0x166c2d0897b133a)) (q (w 0x15d27f3c3c50afa 0x7a47614fe98c32 0x3cb42bb4ec3872a 0xc041098ba89e5b) (w 0x224422c8bd49753 0x6340ac8155013a 0x38a41724feb830e 0x260e23689829c53)))) (q (q (q (w 0x1d8a7f6c047011d 0x1d8e0098009001e 0x234a7f7c4c90901 0x3f9c4c34ff18cde) (w 0xeb47eb4fe78b22 0x97c5748fe89faf 0x2ad61c88ab495d3 0x1a047f4c4eb0d41)) (q (w 0x183c306825f1122 0x2ea27f9ca3f1132 0x14dc50e4ba99dde 0x3fde2f8825e9feb) (w 0x193c3408c830d4a 0xd8412f4ff98d42 0x17c413586449ff7 0x2dc61538b709ffb))) (q (q (w 0x15e457a81330779 0x2bd655982131a26 0x3ffe31a860f1b5d 0x6340ac80a31121) (w 0x400e6489001830e 0x3652802c66f11b1 0x225c12f4d958c1a 0x401e2578970912f)) (q (w 0x12bc4b250099276 0xd243098dcaa017 0x402c497500d9566 0x403e30a8642a017) (w 0x292c3088fdd0d7d 0x1a842f885ef1b96 0x1b1c33e88991426 0x18ce3198dca9fbb))))) (q (q (q (q (w 0x15441ef82690c99 0x16f42a38d3b1aea 0x16f42a38d3b1c56 0x284c67c8ab287bf) (w 0x233267cc5e90cfa 0x231c3fc84af038a 0x4014715c66f1442 0x19fc27586a2a023)) (q (w 0x375e0fc8dd6a027 0x405633d830d0971 0x3ad2319c5f10c65 0xe9453f4eb586c2) (w 0x40662788a1ca02f 0x97a7cecf9d1015 0x320e32786811906 0x2acc1a4860f15e9))) (q (q (w 0x1544711889e95eb 0x1b445db864f0a9e 0x69a80dc5bd0bd2 0x9ac08288451dde) (w 0x193474f8fc9087a 0x1b449980ef0c86 0x13c46e3853d0a6e 0x40541868a6f0a66)) (q (w 0x189c345848905ba 0x21ac368867b078a 0xe14589878e9b8f 0x19342ab85dd0882) (w 0x3ff413582710c02 0x45c4228cf90696 0x28141a7831f159a 0x12cc466901711ba)))) (q (q (q (w 0x371c460831703fe 0x21ac46889250b22 0x19ec1ef901b0cde 0x152c2f485bd19ce) (w 0x1b4480883c51642 0x34ca587d005161e 0x1f1468f4b138b52 0x116405f4b219d66)) (q (w 0x347e0e2881699f3 0x2cee35285e31675 0x2e6a699c621166d 0xa041594dc783f2) (w 0x1f5a759c0c7017e 0x28945644fc99dde 0x3b421a8c35103f6 0x3bbc44b4a258d02))) (q (q (w 0x1a7244bc6a30bea 0x202a768c5f309e6 0x3ff630086031a92 0x35223b6c76d0449) (w 0x46e08d90119f56 0x179a6e3cdc70601 0xe8466d4407880e 0x288651087f88bcf)) (q (w 0x26ea80ac00310fd 0x27f41d289a9090a 0x2afc3184485889a 0x330c35085e309b6) (w 0x104448649bb8cfa 0x1f541cd8d72921b 0x2afe2d581d5000e 0x27ec5598fe91cc5)))))) (q (q (q (q (q (w 0x185c33e8ed1157e 0x16ac2a3838b0c32 0x1a8451286a49ae7 0x3ed46994a259566) (w 0x2436486869c9a67 0x217280ec5e306d5 0x272a80fc8f31efe 0x186c5c08fbf00aa)) (q (w 0x408e1098d18a043 0x3bbc1099021172d 0x1a8455f8e551566 0x2afe2d584f11da2) (w 0xc0430d81331f7d 0x16ac1098363172e 0x7445288df09f7f 0xe6c6f84a51800e))) (q (q (w 0x15cc10b83bca043 0x2602812c6230aea 0x9762ec8c3d04ba 0x1bca813c30d1f79) (w 0x409c80888f3020a 0x25ac6a488950912 0x97c1608730a04f 0x181c5ce50299dde)) (q (w 0x2e02303c443084e 0x31441d083c91ad6 0x2b9c540879d091a 0x393c3e287bf0f82) (w 0x2d4a1e4c29d0b42 0x1b1443589bb1566 0x13fc7cc8b528f83 0x1be447088450f82)))) (q (q (q (w 0x3144537814b0f46 0x180430c867b027e 0x12246a485ab0972 0x14cc362829d10d6) (w 0x1e7480e89e08f83 0x12344fe877109b6 0xf14492844d0b42 0x294c2ee49bb91a2)) (q (w 0xd9c62888c10f32 0x391466288450c02 0x24944dd84ff0a0e 0x16841e2868b11a2) (w 0x3daa4ddc44d11ba 0x11342d083c50f82 0x237a3e0c8dd1376 0x1b47e78e9f05ba))) (q (q (w 0x1fe246fc8d1078a 0x233434588df0966 0x12cc0dd87f891bf 0x19ac4678d731042) (w 0xf143e088cd11be 0x237436288a311ae 0x237e5878e2b0cde 0x281a3e0c7c111ad)) (q (w 0xd9c0918b370ad6 0x27ec6d987649377 0x12cc43587f901de 0x237446f87c1119a) (w 0x38ac587866f1146 0x6fc7de88208ecb 0x21141aa88c114de 0x352430081b70dfa))))) (q (q (q (q (w 0x7143fc866b119e 0xa7443583c50912 0x14cc7dc85050d4e 0x309a3e0c8d70b42) (w 0x13c451248df95b2 0x20860dd882096a7 0x2afc5a986531f7d 0x6cc4228821157f)) (q (w 0x19ec25983170ff2 0x122433588cf0b56 0x1b4c353886b078a 0x19bc45187c1119a) (w 0xf443aa8560973b 0x3a7c08881091d02 0x168446188d300da 0xf1449288d111ae))) (q (q (w 0x110411f8c508ac3 0x158407784f10a8a 0x13fc28584b30ff2 0x29cc46889250336) (w 0x1f0446686d3173a 0x168414e87650c0e 0xf1433788d71146 0x2e5a11fcb0f1c56)) (q (w 0x27421045618c32 0x17cc1c884f308ca 0x1d560d989f28843 0x1fa23b2c23f2009) (w 0x1f066028421038e 0x39241b185e31b8d 0x13c43278657112e 0x230e0db885e9147)))) (q (q (q (w 0x9cc04f839b0aa9 0x134c0b440a38146 0x35c26a848084e7 0xb0455e832f01af) (w 0x1356039891c89a7 0x2dc059828f0751 0x24960188c468753 0x3c1a539c2bb1cf9)) (q (w 0x16cc7eb4b9d8606 0x311e1848e3a984f 0x2dba453c6c9114d 0x1b5463c4b6f8a5a) (w 0x35ae0458eda98f3 0x36524c1c6d51305 0x14ac63e45b38b66 0x3c61bb80f098fb))) (q (q (w 0x1b826b9c58f1d45 0xddc73b46e186ee 0xdee1bd874a9b2b 0x3a823a5c1d51665) (w 0x2be44874b338612 0x371e3638ef2921f 0x351271dc30b1ef5 0x3a747a84d45861e)) (q (w 0x2f062d08bc09c9f 0x3d3a386c30f0e19 0x1b1c8064e779992 0x18ce31e86329cfb) (w 0x236a31ece9d156d 0xaec75c49339266 0x36fe0058dbe956f 0x28d2119c3030465))))))) (q (q (q (q (q (q (w 0x185c7b94a358606 0x3a862dd8f8a9d03 0xea25bcc11916f1 0x3a745fa43a9850e) (w 0x2b163298ac49d47 0x288a584ce9d1611 0x110c75b4a23868e 0x2f0e1888bc29d6f)) (q (w 0xfa583c653160d 0x30f4020403f86f2 0xde61a38a328083 0x3b1a6dfc3f71b7d) (w 0x16e45e14eb98d92 0x2c1e1b48b069787 0xfa44bcab3112d 0x4cc1b7403f987a))) (q (q (w 0x93c10b8c0105fa 0x2e2c67d8ca30efa 0x33241bc8a790576 0x34fa61ec307068e) (w 0x16ac526877d1722 0xc1c53c8379187a 0x51c0804c3d8576 0x440038f2714c6)) (q (w 0xb741638b0319f6 0x25c2664cc3d060e 0x2934369883d037e 0xc1c66485ab152e) (w 0x200261ec23f187a 0x2ab2664c8270376 0x2a52763cf57038a 0x3e543f84edb9f2a)))) (q (q (q (w 0x1fbc3fa81af152a 0x6ec4034ef3838a 0x3b1a7a7c82d1e0f 0x9d46754f518626) (w 0x3dae1a38b691986 0x3d4433d85b71619 0x265c6f44f518d8a 0x12bc5864f739852)) (q (w 0x25c27a8cb031ea2 0x24ec25784b51a3e 0xaf46818cd49ef7 0x2a5412f839d0d42) (w 0x1b1433e85591596 0xdfc66d4acb910e 0x4c00483ff1f17 0x151c7068ed1001e))) (q (q (w 0xaf46818e829f33 0x2a5412f839d0d42 0x340e362867d10de 0x1f540ea832504bd) (w 0x13dc26384c91852 0x1b1433e839d0d42 0x16ac2a3838b0c32 0x3bcc4428a949f73)) (q (w 0xc4c3628dc91f72 0x151c1c58619149a 0x139c3b14ef38b56 0x21e454a8a1d073a) (w 0x18647cc8ef3095e 0x19f4362838b0c2e 0x3d442d585471ef6 0x30a44df8f469de7))))) (q (q (q (q (w 0x1fda614c4ff0e0e 0x3d464588f47838a 0x3e6645584af096a 0x2cc2719c06d1c65) (w 0x319c80d89a1053a 0xe845c0857303f2 0x1c2c4dc8b2f1aca 0x16ac1e28e330e0e)) (q (w 0x3e6c7d54fb98a8e 0x30e41bc8b6903e2 0x12cc4b88d490626 0x3ef60df883c9f37) (w 0x1be447088631f36 0x16843008c510f46 0x25c44d0844d1a92 0x205c18984b31872))) (q (q (w 0x122447c8b031f72 0x30a47e14fb99de6 0x30a603681131c66 0x3efe3628cd1155a) (w 0x3efc1898c391631 0x30a63628c289f7f 0x13fc28f89cd0fe1 0x3b1c6688c291d72)) (q (w 0x19ac0df882e9f87 0x12cc7b58f4c9f9f 0x3efc3138fc30626 0x35947e28b309ed7) (w 0x1c1c38589b9165e 0x2a547fa4fbf9c66 0xa747df87f51d72 0x186425c8acb1a06)))) (q (q (q (w 0x37241c583130c2e 0x152c2d58547149a 0xf142448fb91ed6 0xe747e34acb9de6) (w 0x186425c8a95143a 0x29341c583130c2e 0x19ac45985ab0a8e 0xf1456588bf10ce)) (q (w 0x8fc2448c3d1de6 0x30f62e488489597 0x40477780cd05f5 0x2b9458d82d503da) (w 0x1d2a681c2bb060e 0xb747938a63028e 0x292c2fa8cc28e97 0xd9c3a58cfb17f6))) (q (q (w 0xb1c3628bdf1a8e 0x340a3a5c2bb060e 0x2f844318a9516a6 0x3a7c3698105021a) (w 0x205c0e2806d12e2 0x40a275cc3071142 0x2a542848ae503da 0x29942708be113fa)) (q (w 0x12cc53989f912e2 0x2c0c6a189a11d72 0x262c45088bf1ef6 0x122416e83070e96) (w 0x401a284cacb047e 0x205a4fcc93b038a 0x2d740a84a65896a 0x16c7de831301f6)))))) (q (q (q (q (q (w 0xe940ff89710dee 0x205c1898d431342 0x12cc7bd8b03138e 0x23e47bd89c7102e) (w 0x23a24e3c98b117e 0x2d7647181c5095e 0x259275cc2c714de 0x18047224ef3838a)) (q (w 0x44c7e88e2909fe 0x184c5084f2783fe 0x13fc2c58e4512d6 0x221433e8fd11e4e) (w 0x26ca508c6c5038a 0x3dee27f8f6b9f2e 0x7143358a1112c5 0x19ac4b94a119de6))) (q (q (w 0x3ee6257892e9de7 0x12bc7dfc1bb104d 0x3ae433e8a111b6a 0x36dc54a839c9f87) (w 0x3f1e296852506d2 0xe441ce82cd0aad 0x14946db4fd18be6 0x3dfc3f88fd78a5a)) (q (w 0x3e5c7bf87f09feb 0x20245068fd11fea 0x1fd440086c50cd6 0x3ae47e1880113e2) (w 0x2d765ae87fa93e3 0x15f45088f271f71 0x19ac5064a11949a 0x27c45268b5d1422)))) (q (q (q (w 0x283633588b293e3 0x1fdc0e284af1161 0x14244e389f11156 0x329a4f8c23f1596) (w 0x6fc4134a1186c2 0x34dc7dd834716bb 0x29344f684b5161a 0x1b144f883130966)) (q (w 0x8fc5658509138e 0x3ae629984b893e3 0x3342793c13f1555 0x3c9c474851f1f2e) (w 0x1b474f810d108e 0x27f2793c86f0d8a 0x34dc7dd833f1ef6 0x33b433588eb1f62))) (q (q (w 0x29bc2598a4d11d2 0x23b44378f270ff6 0x3c9e362867d058e 0x6fc4184c299852) (w 0x34dc7dd83471ef7 0x12cc52689651de6 0x3ec6362880b0626 0x1fc44048fc71f2d)) (q (w 0x3ee6362866b0fea 0x222442a83691421 0x20727e1c5d10cfa 0x13fc4fe4fc7837e) (w 0xa341b48a8910ba 0x3f1e1a38fc7152a 0x207440c83691529 0x3eec1a38fc709c2))))) (q (q (q (q (w 0xc4c5268fc31a6e 0xd3c56681171f72 0xf143628533140a 0x7fc3358591074a) (w 0x12cc4b14acd9f62 0x147c7cb4fb99012 0x3a561a98e949f87 0x1fd44038fc30fe1)) (q (w 0x18043c685dc9f8f 0x26a459b87711fa3 0x3e5c54a84ff06d2 0x34dc44288531f76) (w 0x3f1c18984b3149a 0x19ac5668fb91d2a 0x3ec40ff83a50b22 0x271c3628f271852))) (q (q (w 0x6ec6da881e959b 0x2cde33e81c51162 0x6dc27f8f971085 0xd1c40f84e113fa) (w 0x22cc69b88b91f76 0x12cc52688b10cd6 0x219c59b87f70626 0x1b144f88acd116a)) (q (w 0x8fc5658509138e 0x271e7e98a968a13 0x27c655684b51619 0x1a0455e80d107e9) (w 0x2a64633825f1636 0x188c69f8b8103a6 0x35246e48bdd1726 0x7144f885ab0a8e)))) (q (q (q (w 0xc1c61c82bb0d4e 0x1f640578ad493e3 0x2e7c0dc81010ec6 0x14dc27884e709da) (w 0x2a5458d82d51856 0x16dc43c884d19fa 0xc1c15d8a97138e 0x3d8c3db49c7827e)) (q (w 0xb5478882fd042e 0x214c67e8a951636 0xaec4e386d3110a 0x3c447e449c7860e) (w 0x24ac44288531fc6 0x151c54b8dc90da6 0x12240d989c70b56 0x27c44f989f1060e))) (q (q (w 0x3f3a4e3c23f0a12 0x202a4f8caad131e 0x2df40624acb896a 0x300403b80ab1dde) (w 0x10848098efb1b6e 0x11041a38a471aba 0x18ac62887ef0bc6 0x71c3cc87c7037e)) (q (w 0x162c14e8ffd0bca 0x1a9c40087f51022 0x17961838d430a0a 0x179425a898f16b9) (w 0x17960e289f11f42 0x7640fc881b044d 0xd1c7888ae505fa 0x180c1cc82bb14f2))))))))) (q (q (q (q (q (q (q (q (w 0x25ac429858b053a 0x206e1838c3d095e 0x27c61a384f11855 0x404127800b1f81) (w 0xc1c58d82d51946 0x27c47df4acd8576 0x402c40d892b0da6 0x206e0d983070bca)) (q (w 0x35747888eef164d 0xe64442830714f2 0x15343524ad590a6 0xd1c2788ae5166f) (w 0x12bc54b8fbf16fb 0x6cc40d8ad50da6 0x17944f985e5060e 0x1796284823f138e))) (q (q (w 0x23a440dc1c50ff5 0x271e47184af096a 0x2b562f48de3176d 0x44c37984af1ead) (w 0x19fc1c88caa9853 0x2b542d98d3b1626 0x16dc3688d430bd2 0x14c7d54c2b8a8e)) (q (w 0xeb45fc8b8119b6 0x682651c5470b6e 0xec40548b8100a6 0x13ac0ac815d07f6) (w 0x10846518e630cfe 0xe64651c4af110a 0x7044ed87df09fe 0x30a42a38fe31856)))) (q (q (q (w 0x12242db84af10a6 0x1bcc0d983550d4e 0x3d5a655c9c70226 0x97a793c1130de6) (w 0x3d8e32686430506 0x11c47058347193e 0x1f7c41686d10bd2 0x27140e081bb12d6)) (q (w 0x7fc17386f90f8a 0x1bcc1aa8965110a 0x30a425785c30226 0x1d8a614c9c71956) (w 0x13fc2a2841108ba 0x1a940e089db0fb2 0x209c5cf83471c1a 0x1bcc49586d306aa))) (q (q (w 0x271c61481bb0226 0x35246158faa8ec7 0x45c3f8866b1012 0x12d440386f3020a) (w 0x209e3538489095e 0x193c22b8dc91ec5 0x1a7c64f8db7173f 0x1fd41a38cc11c1a)) (q (w 0x17a436885c9096a 0x7fc22989f29853 0x1d8c41384b51016 0x8fc28485e5138e) (w 0x209e335882e88a7 0x180c2c585050399 0x2e6e2f18b9a839b 0x30ae0ff81cd13e5))))) (q (q (q (q (w 0x20041898d431619 0x14242f2876308a6 0x16ac5864cab847e 0x24ba705c3130cf6) (w 0x20041aa8e0b1856 0x271c65589350ec6 0x114c11f85090bca 0x12248088b0c8ec7)) (q (w 0x24ac37981050d4e 0x30ae3e9884d0da6 0x30ac49781ff0399 0x24d43b186d31256) (w 0x271c1aa84531956 0x7367cc85090bca 0x4fc229c3c5154d 0x1b447d78a968bcb))) (q (q (w 0xbf40e98a948ec7 0x1d8c74f810517c2 0x30e46a189f1159a 0x1b4409f83070576) (w 0x406c1668b128ec7 0x6ec41149c78bd2 0x1d8c668877b159b 0x20ba3b1c06d0bca)) (q (w 0x16ac4f8866b0376 0x17943698a97060e 0x3a7c0678d02905f 0x4fc4c2889510ba) (w 0x6ec7d240cf860e 0x2b4a44ac54b060e 0xf440fc875715ce 0x4240888fcb05fa)))) (q (q (q (w 0x66c74f850b020a 0x3adc12e8895074a 0x17445be80cf053a 0xaec54b857d105e) (w 0x6cc03683c5060e 0x33e3b185e50da6 0x186c2a2842d0ae5 0x1a942f98e830a3a)) (q (w 0xd1c70684f116a6 0x2b34417c54710de 0x1d3244ac6d30b56 0x4447e583d1047a) (w 0x3a7c301850b0212 0x225447683a50336 0x168475b866b11d6 0x33c477884711e6))) (q (q (w 0x6cc03687630bca 0x44c4e08e32819f 0x3d32067c0cf06aa 0x122425c8109931e) (w 0x350c66883c51a86 0xbf470089768223 0xaec0918fc91d46 0x42455645e5910a)) (q (w 0x6fc41b4109819e 0x51c17d476392d6 0x34fc2bb834f1532 0x18045ee8b930dfa) (w 0xaec35385051a92 0x214a44ac5470b56 0x225441685e5035a 0x263c3b185a1053a)))))) (q (q (q (q (q (w 0x1a9c1e284890972 0x3d2c40845e58212 0x3dea44ac8071016 0x2bba4bbc7631e96) (w 0x1cc46988eef152a 0x22140cd850f10a6 0x263c3b189771f3a 0xaec08485e5112a)) (q (w 0x33c1638a6f0222 0x33440f8811a8213 0x66c476848916d2 0x1a9c47988e90a0a) (w 0x6fc411411b908e 0x23a408dc1b70236 0x29bc08881090ff6 0x2ab2084c0cf058e))) (q (q (w 0x16ac55641119a86 0x12cc06786d3152e 0x7e45c745e58212 0x3bbc5f082f9020a) (w 0x340c398c345152a 0x2df40cd850f0fe2 0x20442f285d11f3a 0x12cc54b87f50222)) (q (w 0xb1c53783c50576 0x4243698533019e 0x44425987fa8223 0x258a084c0cf0212) (w 0x21247d7866b202e 0x44622983131a86 0xa745ba8ffd1559 0x2044282844d0b42)))) (q (q (q (w 0x1a7a2f2c355100e 0xa433a81f504ea 0x41430081510316 0xd5428286f30dfa) (w 0x195c58c829d1eae 0x3ec5b48db90ca6 0x2bdc2f28313068e 0x225606781090222)) (q (w 0x11244bbc0651ccd 0x225644a8f4c9383 0x2a66353902710b9 0x1bf62828d7b0df9) (w 0x1edc0908bbb02a1 0x168414e86fd10a6 0x2da41bc81f11532 0x16ac18983c501f6))) (q (q (w 0x2b9c61641218a8e 0x285c30087c50aea 0x3f2c2a983c903b2 0x181c2a385ab070a) (w 0x45408c829d0b42 0x121a1e4c35513b6 0x1cf4505837502e2 0x2a6635787c50f7a)) (q (w 0x3c8427184dd12ed 0x18042b983a113ee 0x46408a83c91532 0x151c2d5835513b6) (w 0xf2614e85a10c0e 0x26e46c7803d1f95 0x1e8c3cc86f915ce 0x363c7658fca807b))))) (q (q (q (q (w 0x8b438b89bf1372 0x76401e836b0796 0xe142a785530bc6 0x18ba01ec29d0b42) (w 0x1da43ce862b080e 0xdd419c8171090e 0xf2c65d87368797 0x1be45a582e68797)) (q (w 0xf4455787de880f 0xa1420387571782 0x864216843904fa 0xe840fc8057077a) (w 0xf2c30085730aea 0x20b41e4850b007a 0x181c37e896710a6 0x4843b185a1053a))) (q (q (w 0x22542a585ab0a8e 0xddc1e284890d16 0x1a9c3e9835505ba 0x33c08481110bca) (w 0x25ac80b8984880f 0x138e80b8ef289bb 0x1cc3d946fd9eae 0x2da41bc815103e2)) (q (w 0x4143f18f7b01f6 0x1da680b86f3038e 0x1e641e58041090d 0x1e245298fcb1416) (w 0x2e3c2b3850b022a 0xe945bc8d1b0c06 0x1da44b287b383fe 0x1684303825d0a96)))) (q (q (q (w 0x101c26e829d0dfa 0x1a2c08885e50626 0x4241aa80cf06ee 0x19ac4e388088223) (w 0x9761e28c390966 0x33c08884b31559 0x136c3788788880f 0x193c1c2841d0aca)) (q (w 0x155c0ff83a50b22 0xc4c166880b0aa2 0x350c2de85e92036 0x33c1e2825d080e) (w 0x97608886d30212 0x15d42b982851395 0x1a9459d85f30c02 0x4141a384f116a6))) (q (q (w 0xddc1e489db0fde 0x1fd42a386d306aa 0x1fc414e85a1101a 0xf262d584b30fa6) (w 0x1ffc6db845d0f8d 0x1a942a285e30be6 0x13761a384f11c1a 0x2b9c11584fd00cd)) (q (w 0x2f0427e87c68bcb 0x10b405b85e50eae 0xef42ff821907da 0x15d42b981f900ae) (w 0x13743f783cb0c02 0xf2427f850b007a 0xa7430387d30fe2 0x372440688110b42))))))) (q (q (q (q (q (q (w 0x16ac2a3867b0966 0xddc1e284890d16 0x4241aa82dd019e 0x152c12e81110da6) (w 0x181c3d943c9880e 0x204440585a1053a 0x12cc1aa8377101a 0x974203854b0792)) (q (w 0x1a2c08481110a66 0x16444c240cf819e 0x6fc77a41098b42 0x2832088c8b108a6) (w 0x444369867b0b56 0x33c4528307058e 0x22e46a18a0c8223 0x22e212ec5050336))) (q (q (w 0x350c5be8d030e62 0x1fdc0d98843141a 0x22c436984b30cf6 0xaec08888b504ba) (w 0x33c43388a5060e 0x30e48088a0c8223 0x45c3fb88430626 0x22c437981c5020a)) (q (w 0xb7406786a70912 0x11743af43c98222 0x383435285450be6 0x207a1e5c34709e2) (w 0x13fc3e783cb0376 0x19ac4ed81c11166 0xf2436983550226 0x14cc64e80cf0222)))) (q (q (q (w 0x1fda1e4c0cf0792 0x22d412e81c50626 0x34b212ec0cf0792 0x19ac35288b31506) (w 0x6ec40f834709e2 0x22d408883550226 0x97445886d30792 0x12cc3fb4111819e)) (q (w 0x33c12e88b10222 0x33e11f8509039a 0x2c2a088c30b1645 0x24c46ed41cd949a) (w 0xf262be8dda84bb 0x714203c66f1199 0x137633787f888a7 0x1426067831508a6))) (q (q (w 0x9762be85cf04b9 0x73428484af1621 0x3fda284c0cf04ba 0x2acc35086a50d02) (w 0x1b4c7048f8e8b9f 0x97422985e58a66 0x1bc63378a2088a7 0x2332229c0cf08a6)) (q (w 0x44c379866f175e 0x114e28484530de2 0x1e9403d89ef1369 0x14261a38379135e) (w 0x79c34b83e50aad 0x3d5c1f2ceed13de 0x12e40e288e91896 0xc442f28489027e))))) (q (q (q (q (w 0xf9455645e584ba 0xf9618887fb1c12 0xf92378c57f00b9 0x5344f743e5896a) (w 0x38547c28b0d17ea 0xf9443c88e31002 0xc4412e8f3d0bca 0x27e21f2c0cf08a6)) (q (w 0x33c12e84531e7a 0x97479e893b14ca 0x3e322f2c0cf08a6 0x2147b246fd8cd6) (w 0x12bc79389ef00f6 0x44c379831104ba 0x1b4c26186fc8e63 0x44c37987311256))) (q (q (w 0x1ec0428f608dfb 0x1cc625a8aac810b 0x27bc045808d0109 0x216188825d0e62) (w 0x2c344f782b71ad9 0xc4412e80851002 0x114c1f285e50dfa 0x3f546ed4085819e)) (q (w 0x114e09f8aa887cb 0x27ec41045e5880e 0x162446885471536 0x376c337886b1266) (w 0x2c7c2f28b0b0d16 0x3fc41e2866b08a6 0xc5418587fa88a7 0x1bf62c98dda8bcb)))) (q (q (q (w 0x3d7a398c9991342 0x376a3afc609024e 0xc5426e478992ea 0x21422981cd0f4b) (w 0x17143c441cd819e 0x33c33581cd0afa 0x114e36984b8839b 0x1e266c682a50c99)) (q (w 0xa3443d8539034d 0x2e042ba8bbb00aa 0x151c10480ad1e56 0x12e4369867a8f67) (w 0x4fc1e284890222 0x15f42e283e48223 0x20860898d8087cb 0x2cac37c86011971))) (q (q (w 0x2084468854705c6 0x19bc3358355119e 0x4461f281110226 0x182409181b710a9) (w 0x14144bc819b12e6 0x222447589631cba 0x3dc2304c6a70912 0x343af48218cde)) (q (w 0x19bc468475f9ebe 0x182441085890ebe 0x179433584890972 0x2c8c35383c50222) (w 0x12cc70487fa8bcb 0x4441f285e50da6 0x1d7c7a589808bcb 0x12cc4ba898d12ce)))))) (q (q (q (q (q (w 0x2034477866b1cba 0xf1424485e51bb6 0x235a2f2c1110d4e 0x1e92410c8d11872) (w 0x33c04281cd0222 0x30e46a189728f4b 0x2614813876290f3 0x21e44bc896b203e)) (q (w 0x1d8e16e86a7078a 0x1aba43ccd43163d 0x1be43e18a710aba 0x141455087751582) (w 0x1d8c1d2887912d6 0x41c33585e506aa 0x35a43b0455d8912 0x123c08290108ec3))) (q (q (w 0x1abc42287bf1502 0x1d8e6a486011756 0x141458f866f11a2 0xd5416e86a70912) (w 0x15742c484070c4e 0x73433585e50f4a 0x376a203c0cf010a 0x101e06784071fe2)) (q (w 0x44420384b309b9 0x4460678085039a 0x114a0e6ce0f0e61 0x79c2618e57029a) (w 0x25fa203c31113de 0x182425c41cd839a 0x1d82229c3c50912 0x2f0c07e80f5029a)))) (q (q (q (w 0x2224188897306b6 0xd6c2c48f2286b7 0x25d46ed8453020e 0x101c0e6866b12c6) (w 0x3cf41888489078a 0x1b4c527445387ca 0x2141f2811108a6 0x105434e4085819e)) (q (w 0x4463298300819f 0x4012229c5131a19 0xd04648455d810a 0xd0644c8d910d8e) (w 0x179604284890975 0x263c3b0c1bf1071 0x1794042855d0f4b 0x179604288f512da))) (q (q (w 0x20e41e1c68b0785 0x204c0d981bb10be 0x308407a8fe090f3 0x39cc54a8ea305fa) (w 0x123c4d48105130e 0x222618282bb1132 0x21e62ae848910f1 0x285244ac0850bca)) (q (w 0xaec5db82d303da 0x25ce7398a949267 0xc1453988c51266 0x1b54335897b112a) (w 0x21447a855d1132 0x1a0426948958bca 0x372454a8eef04be 0x16b415d85472046))))) (q (q (q (q (w 0x3bbc5e98f1e9267 0x37241f1855492eb 0x228c4ba81ed0bea 0x24cc4c386030b16) (w 0x108422983471132 0xf8c6c98f2887c7 0x70441c87e9068e 0x217c14e82bb0376)) (q (w 0xf1411988bb0366 0x26942ae868b0912 0x22544ce85e511ea 0x214335897b1026) (w 0x8ce0428489097a 0xf8e11984b10bc9 0x196c07a82170701 0x23145628ea305fa))) (q (q (w 0x19ac4bd8a730a8e 0x66c56089870f86 0x267415d88991112 0x8cc18289a5112a) (w 0xf8c49b855d11ea 0x3bbc6ad43e3810a 0x2474335897b03da 0xb4c16a8c2101ea)) (q (w 0x217c091873f152a 0xc141f184ff0a1e 0x226447a82bb0466 0x8ce04289a50aba) (w 0x8cc40981811349 0x21e44b64181810a 0x204c4d281130de6 0x37521f1c0850466)))) (q (q (q (w 0x247415983b1042a 0x151c2d68fe31b92 0x180c2c58e288bcb 0x2f542f2898703fe) (w 0x6ec23788391466 0x22ec18c81c10fd2 0x25b40d9885f05ba 0x3c2c335897b0de6)) (q (w 0x15744d283e3133a 0x8cc04288130226 0x3594524862c8bcb 0xec2bc83ab0c02) (w 0x2f5448e8293046a 0x97c15e82d901ee 0x1e4c6e483d90e92 0x169c2a38ec31dc6))) (q (q (w 0x8841e28899130e 0x25ec61b81e70b8e 0x44c47e87a2846b 0x3fac07b8bd48b4f) (w 0x180c2d3862d0526 0x1394202840b046a 0x13c46fb846f10f6 0x70441c87e91aee)) (q (w 0x8846ed85c70376 0xf8c4ce8f0b0bca 0x1434285866b12f6 0x1bcc42f896d0302) (w 0x1a2c40981130366 0xd542ae891b1322 0x8d604289a50466 0x309c3f484211121)))))))) (q (q (q (q (q (q (w 0x7e40ff8987038e 0xd541a39013151a 0x22642ae8d451176 0x25ec2f48233046a) (w 0x2144d285050cd6 0xf144f980850ec2 0x2242202c235027e 0x15e470684211d02)) (q (w 0x6fc2d683a11072 0x7fc5408987091a 0x285c54687bf03f2 0x1bcc0e381050fd2) (w 0xd544b686dd0a0a 0x22ec20287d310be 0x1574335897b1a8a 0x269416e82351132))) (q (q (w 0x8d425880850466 0x3fcc6488ffe846b 0xd1c2bc8dc91d02 0x261c41c85a90a8e) (w 0x12344d481bf0742 0x25ec3df81f91502 0x4143358a17151a 0x22643e986f310be)) (q (w 0x8cc1aa82dd0aba 0x25b42828235126e 0xb62202c085134a 0x3ec1a38577166e) (w 0x136c70e88390ca6 0x123412a81bf0742 0x1f0c2a38a810f06 0x285c4bd81f90f7e)))) (q (q (q (w 0x6042ae866b151a 0x35bc4c386dd0a0a 0xd544b68405133a 0x269411a89370466) (w 0x2ae43b74405810a 0x151c0f38ee313de 0x190c3078a948817 0x7c41cd84671c46)) (q (w 0x16a42a38b130a9e 0x1592233c5e90daa 0x7fc17084e59962 0x22ec4c383a50b22) (w 0x19ac4bd870d08ce 0x157444c899d07c6 0x24dc4d2823306aa 0xb862028085046a))) (q (q (w 0x1bac116831d1069 0xe347e583c70eb2 0x295c48e43c78906 0x61c0c68155012e) (w 0x5c43f4883901f6 0xf1c2438bc109b6 0xdd424683310742 0x2b9c5058a81150e)) (q (w 0x1efc0fc81fb0e7a 0x41408a87c50f7a 0x276c7ef8a17151a 0x157448d89910302) (w 0x8cc3e9885f06aa 0xb842d0829d0c0e 0x2144d28235126e 0xdd40b880408303))))) (q (q (q (q (w 0x1e7439b8041890e 0x1ca439689bf1416 0xf344e083d0878f 0x1e8402043e38b42) (w 0x1d3c56b873d1416 0x122c7e583e30eae 0xa742d081150232 0x5b418e81528083)) (q (w 0xdd438180cb0e22 0xf1c39b83871f96 0xb8c1d3872f137e 0x181c0c0850b0082) (w 0x264434585a1053a 0x101429983551236 0x24dc11982e10fa6 0x10604289a5046a))) (q (q (w 0xac4f78a011ee9 0x151c7718ab90736 0x79c2be8589130e 0x25ec02088bb1bb6) (w 0x15744c882e10cd6 0x1060428235126e 0x372a065c70d0675 0x1b1c44c8fdd1d92)) (q (w 0x30147554153990a 0x15f47328c850303 0x8ce33e88990d8e 0x1040a98f7f11e9) (w 0x217a11ac0850aba 0x23d449b8233139a 0x2142ae804102a6 0x282c26d8e9a85c3)))) (q (q (q (w 0x25ec3948d911462 0x261c0ff8585166a 0x217c17084ff1b3a 0x23d4363867d0466) (w 0x24dc2ae804102a6 0x30146c24233810a 0x16fc5db8e65152a 0xb86363867d1132)) (q (w 0xe1e42f831d8676 0x1574020899d046a 0x27ca1d3c085126e 0x147c76f43c78226) (w 0x25ec170885e880b 0x1dd437c866b11c2 0x23d41d383c7091e 0x1574020899d02a6))) (q (q (w 0xe1a170c085126e 0x15740a988f5022e 0xe1e0428041126e 0x217c3008eb50d81) (w 0x321444c85071c52 0x261c2ae815311ea 0x19f436384ff1b3a 0x24da1d3c0850082)) (q (w 0x1d5442f431d863a 0x7fc1c383a7063a 0xb8427f8d9d130e 0x23d4363867d0466) (w 0x1574020899d02a6 0x3b6c4c34233810a 0xb8644c85911fce 0x19f47ca8a11187d)))))) (q (q (q (w 0x1bd44d4431d8d8e 0x261c1d281ff070f 0x1b1c44c82e1063a 0x1574020815311ea) (w 0x119c19d42e1810a 0x8d44de896d130e 0x2264170885f022e 0x1574020815311ea)) (q (w 0x2eda11ac3c5010a 0x3a544bd885f1d5a 0x261c1d281ff0cd6 0x8cc11a84ff1b3a) (w 0x23d4363867d1132 0x1574020899d02a6 0x19f40c04233810a 0x22646e38c850d8e))) (q (q (w 0x204c500876a8303 0x22ec0c0885f0366 0x1574020899d0466 0x31345094181810a) (w 0x30343f284ba8467 0x21447a855d0912 0x3fbc71b42358082 0x9d410b86a30a92)) (q (w 0x3d4169891d03da 0xbec5848a951c02 0x263c5428e7317da 0x217c0868813060a) (w 0x122447a82bb046a 0x19f42ae80851132 0x170c1050082 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(30,173623930751036303461828545029284177796806838667632681),(31,8276134276314787336632057165553712),(32,9372085466126713790484),(33,104465954168995),(46,6235476935654773530676),(51,900803498021822473),(66,9335173963580785205268),(73,900812294652559497),(74,131953274978448),(81,71335072983972358841933965),(92,68010157743384189075587206),(101,626472622171364414087347765333),(103,9445872513899808006341),(107,14363025563),(119,810733705034899477),(120,15717068780756244143063044),(121,55616823417928518548480145),(124,633902377990376540390238183577),(131,123159664853065),(132,1080990361453142057),(135,2150098843603716468584700197396484),(136,1130507972356915350),(141,189339823388921149989468750964964961377238104511422518),(144,1551071833202120174579727357842693949795378321321187680286),(151,968373436358566035),(169,77078356169959117942071416),(174,9224371956933029240979),(183,1441185968840482837),(191,8154397711225463095432),(192,9334592994830807900180),(197,9187550532977523703905),(202,67405731727066671241920652),(205,4685981958111276752969),(206,4685981958109129048112),(229,8265145769249180598430),(230,42208120932363857962313540318410743881),(231,1148554810352271544),(238,10773348927599370608644),(249,810742502202318980),(250,1026915284316102788),(251,1026919682631049348),(257,463918594066137095),(268,819750800968704134),(269,1035941177416278159),(270,1035923583082487942),(271,1035927981732978822),(279,77380661380303426583543967),(281,9445881522749269713084),(282,76470424695720524682543124),(283,4685936918815998140441),(286,15237506058024617959497),(287,76473745379914302614069333),(294,307041168527758110209454997532),(298,106390158108042179981795401),(300,99135754491495030840434713),(302,9187527980335105744968),(303,102266259734690),(306,10773389486384832880644),(313,1004404982089474194),(331,13577375657532561621039),(344,67103315980377507874783391),(347,1031423831812808851),(348,13208364209366676987945),(354,75262642718388286111776792),(360,75264524430412744175681672),(368,76468985701062886042034196),(372,1139534965237235890),(397,1396149423549374502),(398,77078356138428422857965727),(400,66498963570875804693971084),(405,124258908332187),(406,1153061707239088283),(409,1819512527668027438),(411,8264952076524132671509),(413,136354743648341),(416,631425893744305119469411475576),(424,4169419054460850004009),(429,2821383226738631892090087576791796735212707895),(437,13577312604388730732585),(443,548888),(444,1139511872942481555),(445,30830486416546749686530052),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(451,31435871762645741338148902),(453,9408961004756541432034),(455,11953940565911115702276),(460,123155772080153),(461,112163609419908),(462,1148557009912176828),(463,125358017388676),(465,9683608108583664595687784942796866563357586661384),(468,69823804974946434722029711),(469,12027736546106405347334),(477,1035945575865450695),(478,963883583378350214),(479,1035941177416278150),(480,1035945575462789254),(481,42041866001034779003776355094093824120),(483,4427650971088108052503),(484,1049431629024125013),(485,42540427881791580066766186007531495464),(487,1491011),(495,5192913425520880283349017613992104),(497,3657476037802967013552518815928230494878187526),(498,1121524411662000213),(499,1441214007326769193),(501,15053020595190753755202),(503,923326993851793540),(505,15089828501747556081668),(506,932334193106534532),(508,855784546662424726),(509,986377388634980484),(510,99135754586074471910154310),(511,119860593524899),(514,631425893485978639896442847391),(515,626472924070994121942149537961),(517,626467786099367263923082797225),(526,9445872513900143747292),(528,9335083938325132976273),(530,1540278906014588947),(531,15237582624165011775561),(532,9335097462319832473769),(533,33249297426092078395867158),(546,1148550411634647206),(549,6678428501746964791380),(553,9150598493085333971064),(554,1013429776953188487),(563,626470506182461410583694975138),(565,8892253978219175354504),(571,1860056472676524094),(576,119861130453138),(578,2292169807874229063816418748342293),(587,194072325898302),(591,122608969900183),(609,1153058409173917865),(610,1891563526716874778),(615,633901471333153050184327495884),(617,75566202618110426616389815),(618,74959046177398833338679416),(620,9408852908469007302810),(622,98966247743512),(623,89464347903039054343864345),(625,4665518747884772163887899471175721),(626,1400676665629655078),(636,138553499295900),(638,62871669684270893469147278),(644,2832539045850259093264637991884526325263999030),(676,15436906723),(686,9334863215206496641044),(688,9408884439714383716527),(689,4685968447862754230310),(695,15033409632),(696,131404995559591),(715,1026930674324283476),(729,1085494518957596873),(743,77380587593326032367927453),(749,633900261816965561004399460497),(750,108202919607636518030991401),(751,108203546837467972772610086),(752,207266465431607),(755,70126220951324128565051463),(765,1080994217999302828),(766,1135039063399170220),(767,833265998501306502),(770,111225344837137533896097839),(771,38387564205347329960124464),(772,344407132170302568384421095155600607223862),(783,1144046262788341934),(784,1080995317645164718),(785,1144046262788145326),(786,633902075796053850299794063534),(793,77078356138431724882682018),(798,6789226077373397647508),(799,9150301217023463555192),(836,1144052860663316666),(838,6789163013784072274053),(852,8892375605650314879142),(856,1148554810351878313),(859,28253823080),(880,21761550277852453192908804),(881,67708037108554362927185950),(882,14352044320389790793794),(883,1787965337157812228),(884,9408839379524156366998),(885,1823994134176776196),(886,1842008532686258180),(887,7748447747163028619411),(888,418457889344036316109309911092),(889,572010484828921878),(891,34155733401264832295256072),(892,3547447),(893,227057674412070),(894,51081285320315832667643977),(896,3350793),(898,9482775003198496850098),(900,3449113),(902,9335137994713458876569),(903,3547417),(908,3449129),(909,14362001461),(911,210015244443679),(912,119989097627488584571437060),(913,1080994217999442092),(914,1819512527466643500),(915,2548009),(917,3449143),(920,628946081741717063397290975305),(921,2031844),(922,4686017987458655248425),(926,3547457),(927,8191183131675536384150),(929,3252549),(930,2662693),(932,3187015),(933,5172640921855173097681158273302648),(936,3023177),(937,3481929),(941,14610298737421724516418),(942,31739152230397205680303013565392134277),(943,5152348603291004062470379106803865),(944,136349911810145),(945,12756597271474861916267818314405619869684315980627342914936884),(946,9334863241596990316629),(947,1121499673590669476),(948,2821357365444574881681483755176149151174287401),(950,12654682629889404993544),(953,423386197419933718),(955,80273342496852),(956,1134987379439861884),(957,9335137994716411764893),(958,1143994578694602878),(959,122406174453919455710953476),(960,257520848090887012944982867976),(961,3514721),(962,1080944183911415920),(963,2941225),(964,348491185613324434294361347722375872241833),(965,9150598491985956544632),(966,3481959),(970,846776247694557221),(971,963850593599782998),(974,3481969),(975,569509848836932697064733999257),(978,76473708499944103117520993),(980,3449209),(981,8855337958878606925848),(985,338959789750936135161337352107090964111505),(986,684627416702812184),(987,1008886589873487968),(988,14130714927699797540944),(989,810728206269186100),(992,42374274429361396038300830392501862497),(998,657604719426961424),(1001,69824827285535),(1002,1126026915805282482),(1003,8523251547150365327510),(1010,1148557008301383839),(1017,8560320698774136848533),(1022,138554573168781),(1023,4169450589554852831249),(1031,1148557008301703358),(1037,100065759469622),(1040,76473745397935297656569908),(1042,68009752131199995640766599),(1043,125354795245596),(1047,348491185268498710115618592476515913670710),(1055,9408979015306290381007),(1060,1139547611097530552),(1061,711649014467035166),(1069,69521425837986203972133014),(1074,77077802650529023699435670),(1076,9335178538108174434461),(1078,1148554809748234424),(1080,636377351706831180215142916232),(1081,1697914241036107814),(1082,68915560935102388437680265),(1083,6678482547142590365841),(1087,4848070369274782622717381442863238),(1089,70126220951341722898841734),(1091,1148554810352263394),(1093,72544293960510362747117716),(1094,6789226070776596316262),(1095,1116994424628510761),(1096,1117012568181407864),(1097,572010484828921881),(1099,5132068668962635871980456785469597),(1101,1148554810352263352),(1103,112163609419941),(1107,1148557009375469775),(1108,9408663734191356371094),(1115,631418941572030871145016451222),(1121,136350046027873),(1122,9150409303414520447096),(1130,9335178533710127866013),(1135,89766911538974567040581640),(1136,170430141227039),(1144,633894820027031418338370387996),(1149,846777347407683732),(1150,238048428613654),(1152,440756830163169145189180882972),(1153,1031424932129874068),(1154,623994626029900987564490457236),(1155,69822882502617717389164677),(1156,1148541615004549255),(1157,119860593524820),(1158,77380587633869427754893521),(1159,77075699505508196780597405),(1160,1080968925809049744),(1161,631422264494694302494345109649),(1162,8449437547607555735699),(1163,815235655193903188),(1164,77075810226508334890238102),(1166,1116972980930379896),(1168,1867897),(1169,8523364128893101547655),(1170,108313439338637),(1187,45943830283361617287807000),(1196,67704494910301063121977368),(1204,9408663735841026416790),(1209,76471531784143405994680470),(1210,549700692145365843257385468049),(1217,9335137994716411928752),(1223,1139511323186667673),(1225,6752323575429251383431),(1227,9408979015306290380975),(1229,49187358565167906820731697376048496644),(1236,1540287703718486089),(1237,828761848849604741),(1238,855785096552554646),(1239,6936804533563372576901),(1240,779213455781740692),(1241,77380661434346623051677854),(1242,42207857218949957472717436195311771780),(1243,344406966037087990426106987129150120828949),(1244,3383639),(1245,5192928284428018486267020108357785),(1246,31133308234815862091358230),(1247,3383607),(1249,1071984270166614182),(1250,1720444884228038718),(1252,9150598490336890331256),(1254,51682885427231),(1255,1148557009039925468),(1256,815249950523097250),(1257,3383679),(1258,6936791010669057171596),(1259,689133764974641182),(1260,76473745654672370307825840),(1261,572008835561537558),(1262,8560320698774472663204),(1263,1148557009912430812),(1264,71334740735372763992096820),(1265,8744567407048492089396),(1266,1067421288924741716),(1267,136899466002504),(1268,84120693276744),(1269,65976335400984),(1270,84120693375048),(1271,76473118411300978417803400),(1272,633901773084934034738583503005),(1273,65977140707352),(1274,3137913),(1277,9408979012004332454045),(1278,34155954870293305429254217),(1279,76774980719648479999344782),(1280,833265447134494760),(1281,84119082664008),(1282,42540468506021326801100732389665464361),(1283,9408668240539762811030),(1284,9408668240540568117398),(1285,3416405),(1286,125355600551976),(1287,8560329705973257527465),(1289,1153061709319864508),(1290,626473526762809314453939830934),(1291,210015244501047),(1292,707149264137011284),(1293,8560329705973257527431),(1294,1148557008301686972),(1295,9334908288592877338778),(1297,626470203544975451130223108244),(1298,77380587539282836839481501),(1299,202868419051582),(1300,10920940892388331790341),(1301,9445872508951536042172),(1302,1153060608666992819),(1303,262470492037476332793191841836),(1305,846777897163399315),(1306,631407152995754114171500994708),(1307,59848580340445931772117127),(1308,9445872513898734067869),(1309,689132662241525788),(1310,105015844151461),(1311,9445872508949925167261),(1312,110511187230806),(1313,84120693293128),(1314,8781695141206178586793),(1315,9334881264245931221140),(1317,1148522920622260386),(1318,1148557009912398008),(1319,1153058409375244457),(1320,626467786025566776829093937315),(1321,3383655),(1322,77380587593335931865440464),(1324,138550545711189),(1325,70126220762169645747732615),(1326,8523301086745796616327),(1327,9445872513899069612189),(1328,689133764974657566),(1329,101166009729078),(1331,8117553784115361456276),(1332,1474685),(1333,8707908162160278929492),(1334,1121498017678393368),(1335,1121498015665127448),(1336,170432825581606),(1337,1031424932129742981),(1338,628941247698974383220349649038),(1339,1017933926403367090),(1340,9334881264245931221125),(1341,10604445793),(1342,1044961022799618212),(1343,38387195238940657773371433),(1344,3449175),(1346,824258248752439446),(1347,3449161),(1348,1153061709319880926),(1349,210560637919270),(1350,572008833883758630),(1351,31434358953969869062979620),(1352,76171182117838041390874820),(1353,623994324093810174514053849224),(1354,1139514621721690274),(1355,1153058409375260853),(1358,227052842434582),(1359,828762948898160788),(1360,1540300898059345990),(1361,138548666343448),(1362,16912678936),(1363,123158725328983),(1365,83569393983561),(1366,125354526810136),(1368,1139531116677685405),(1369,1139514621251829917),(1370,9335097462319832735945),(1371,77380661434346622716108958),(1372,9335097462319832735908),(1373,7674768858908179153032),(1374,1126024165750956215),(1375,12857061558881265336346474192831124397608460992350717201342621),(1376,3514711),(1377,10201571352),(1379,12080619604),(1380,10920981453922841731110),(1381,1121522764542165016),(1383,15033172021),(1384,1148555905367113890),(1385,89464347903039054343880729),(1386,5192923331761462132468469508546741),(1387,3514697),(1388,2695465),(1389,257515709381291302889053274120),(1390,8412526029114077519893),(1391,1017933926738911410),(1392,824258248953725061),(1393,8301958157414907936913),(1394,846777897297813668),(1395,3547433),(1396,631419546256495266526410383522),(1397,99136086609449551411879944),(1398,9408979020804116619421),(1400,1121496924677243028),(1401,1144046262788145329),(1402,23112682195911747859280424135042123503594980499613),(1403,1080989261941514281),(1404,851279847053607069),(1405,138553766936661),(1406,59847953106111429574983815),(1407,31435871731111196889497625),(1408,1157562001888608368),(1409,139653278580821),(1410,75868507742891839291818125),(1411,5172628533689108663350128387793016),(1412,57732997103667068974366868),(1414,125357748035656),(1415,76473450232009123261243477),(1417,1085497268072390820),(1418,7379400237759766667285),(1419,8855139778500810186773),(1421,1121499673590669445),(1422,828761849185280148),(1424,38387564200847577482453033),(1426,756683907134595081),(1427,1121500773102297238),(1428,9335097462319832473764),(1429,71939646596776401702412310),(1430,136903627538528),(1431,3481897),(1432,89464679944432381115809817),(1433,77075773283475643096621209),(1434,1396163716931960863),(1436,6715326459403781218327),(1438,10957834394281592782856),(1439,6715317487940734992405),(1440,9445872477612233072813),(1441,138004615635100),(1442,15301845076),(1443,16912121909),(1444,89464237222577360865640456),(1445,628941247698974383220349583383),(1446,7674638263315883761806),(1447,8892267487367984693388),(1448,16912449589),(1449,77380587539285585618550941),(1450,99136086640974748803473425),(1451,12214837302),(1452,7674534665130284777605),(1453,138548935098465),(1454,109961632555080),(1455,9445872508950931800237),(1456,15301509173),(1457,828746454007996425),(1458,6494042135699504857224),(1459,1148550411634647238),(1460,9334881263145278742681),(1461,10469777492),(1462,136899466018900),(1463,1148531716178305178),(1464,8892267488468435869832),(1465,344405636788809801649828691879360600449172),(1466,314470926191642825358326612016),(1467,60150848751903525773131908),(1468,463918594536169479),(1469,1121528813870391480),(1471,139650795937950),(1472,1121523316177813670),(1473,963857191877664901),(1474,8117414164280441471121),(1475,631419243840446821342454792354),(1476,711616575517696023),(1477,8412562077158187901096),(1478,9445881521098324426911),(1479,38387564200843729929814038),(1480,896317493198864519),(1481,1144046262788087982),(1482,1526538434252983171482356641378410514022252646004735508505),(1483,8781695141208258961583),(1484,16913301625),(1485,71633024271780577488011302),(1486,1040432131384615062),(1487,2854839792876660764685637128709108665813475490),(1488,71937838568131166416920721),(1489,42041886251257940527222215030968885269),(1490,8523251547150365376687),(1491,4464580488032411901977),(1492,41543060570417834259477853543242899606),(1494,846777897163235461),(1496,626464157218722869561510830228),(1497,16912449657),(1498,2064505),(1499,9445872513900143747260),(1500,1080990362929848404),(1501,1044962122310688903),(1502,855771350442295391),(1503,1022420481855627428),(1505,5132066193685581301933579888132193),(1506,1067447680156934276),(1507,1085494519158849702),(1508,8449626707038779580580),(1509,99135754491495030840434705),(1510,8523224525002509566087),(1511,31133049917342388060471318),(1512,8855256897381701705751),(1515,628948804001783746175322800278),(1516,1135011021691650204),(1517,8449437547608159715461),(1518,1076461478293684399),(1519,77380661434325732129390767),(1520,828762948898250902),(1521,76167972019532010070442038),(1522,314470925933311835585707712529),(1523,1148555356684542047),(1524,131951059410985),(1525,1017928977191755954),(1526,77075810226509984157679766),(1527,13208332683068834390054),(1528,69824827088918),(1529,1080961229026295973),(1530,76773578771606326192816276),(1531,8855121781692070961176),(1532,71939277553794800009076881),(1533,633902378470018916152197423266),(1534,792725353370058887),(1535,85772108734599),(1536,1121500773102297223),(1537,8892375604550803497161),(1538,9408956492908697215096),(1539,1008928926910218396),(1540,77380661380303427791585442),(1541,1080973869852729385),(1542,1148518522441425049),(1543,9297978755151536250903),(1544,1130533264211607716),(1545,77380661294708645384437919),(1546,8486322015906839584791),(1547,125355601207437),(1548,15302295673),(1549,455617249381100916695742120071),(1550,532369834232725859626782916743),(1551,860283745827127432),(1552,846777897163571333),(1553,68916889132195395157598356),(1554,564567155771016743521914953876),(1555,1085494517682479270),(1556,626472924403035508120820621336),(1559,8523224525002509721750),(1560,13208364209916567019561),(1561,13208440776058034642985),(1562,1139540462862303411),(1564,1139547611097522360),(1565,16644866132),(1566,1139547611097276600),(1567,1148557009375518910),(1568,1080995314088083621),(1569,1153060607593251003),(1570,1026918033095172228),(1571,8560113501852780404871),(1572,175933739221052),(1575,9150589481488032718968),(1576,13577312605488242360361),(1577,1144034165945630846),(1578,136354743689336),(1579,490277453827749954677296398471),(1580,6383334645262242160775),(1581,227057674731582),(1582,16913301588),(1583,74960337607122626161082516),(1584,1148557009375576286),(1585,9445881522747390484639),(1586,1148557009375445182),(1587,1139542110049312935),(1588,9408979025201223557279),(1589,77380587498732848476881044),(1590,210015244607582),(1591,99135754491495030974652441),(1592,108312969494662),(1593,631425591586668718407550746814),(1594,22079807592),(1595,7932955736241568268447),(1596,9335137996365679403184),(1597,5192923329041194566386265514852509),(1598,77078356138419626764943519),(1599,8892262985418564313228),(1600,1148557009375428796),(1601,626473528865958842727098843298),(1602,1148557009375109293),(1603,981902380337037398),(1604,1148548762098712766),(1605,77078356138423475190014114),(1606,16643981413),(1607,227057674731575),(1608,9335169515514481582200),(1609,1139540462862303419),(1610,8302030215556687446044),(1611,8781690634858913194150),(1612,571990141716267030),(1613,9150670547930928717944),(1615,9445872508951535780027),(1616,16912261204),(1617,12756621798138937432288903503678250369651000802500388592844896),(1618,138553766740053),(1619,633901773896662832675353378978),(1620,12101951378659562012680),(1622,170432825581590),(1623,9408961006405741690977),(1625,197366498385958),(1626,626473528865958842726360621218),(1627,207262103035942),(1630,1004420922860011550),(1631,1035923583082487951),(1632,9335174030109158318237),(1633,1148557009912430780),(1634,1148557009912316094),(1635,16107044965),(1636,109961633005640),(1637,70126220933327874010955926),(1638,564557484106178380711255556244),(1639,8892267488467496321164),(1640,125356540076086),(1641,15302311990),(1642,1080983771162443888),(1643,16912449637),(1644,626461136084909589234153734276),(1645,70126220951332925597876358),(1646,10604224542),(1647,207266465112102),(1648,4685981958661636284457),(1649,77380661420845722727334094),(1650,77380661434356521609445582),(1651,76473745654667421699965096),(1652,15301845092),(1653,77078356174462170833584300),(1654,5192923331759285186911614091829302),(1655,1616826354777767958),(1656,17047519358),(1657,5192928280801425499380662037373073),(1658,8117490733720443977873),(1659,8892267488468435869836),(1660,7637857349764979458184),(1661,631425893781140035533712720034),(1662,8523224525002509770911),(1663,14362124374),(1664,66800826086393288456257672),(1666,7895918079571503816727),(1667,11474343210751126437896),(1668,1144046262788169902),(1669,170427993546777),(1671,1148557009375060127),(1672,936845489248256133),(1673,9335137992517053178015),(1674,119861130453143),(1675,1013431426018943123),(1676,6752310067929776644246),(1678,1860043277261791305),(1679,139648178307169),(1680,1044962122512015495),(1681,69218419646861845674139796),(1682,68915560935102388437680260),(1683,7674638263315883761800),(1684,13614192579538177277990),(1685,8892375604550803300525),(1687,1153058409979633848),(1689,77380661434356521609183406),(1690,1153058409979617464),(1691,1148554810352246968),(1692,6789108968389319204997),(1693,1121526065091354820),(1694,6457112614357020278920),(1695,9187519006128649724039),(1696,8892371076208741654664),(1697,1139547611097505976),(1698,76473007604734096521314457),(1699,69520245219352135872135336),(1700,1121527164602982497),(1701,1153058409308528824),(1702,1008927827197288604),(1703,633902377326298265033976938658),(1704,227054990180374),(1705,136349911810073),(1706,1035925232349929606),(1707,31435871731116695655464968),(1708,8191210144476133769351),(1710,8449437548707872874653),(1711,8449437547608159789189),(1712,6789226075724600041607),(1713,636377653938286083873711759529),(1714,1540278906014588953),(1715,77380144848956864486310063),(1717,8523328117690751852689),(1719,38387564200849228427763774),(1720,170434436251703),(1721,89464975227449398050234376),(1722,71335183677961894102401192),(1724,70126220762173494038659208),(1726,13577871053491303743536),(1727,9335137994716412084412),(1728,3800421132488084480022),(1729,1085497268072390852),(1730,9445881516150320652447),(1731,9445881505701805940886),(1732,423386197889835030),(1733,9408924968812025708689),(1735,1396163717401862163),(1738,15717068780757343856017412),(1739,9408884439714182586569),(1740,8449455563656138137748),(1741,8449455562006065258644),(1742,9445881521099398504670),(1743,544759511306613043529272934533),(1744,13909313446075121041416),(1745,9445881516150522241214),(1746,1040457421293019305),(1747,9445881514501254660255),(1748,9445881516149314142367),(1749,1697904892972556313),(1750,10604380257),(1751,76473265944715673285705885),(1752,206716307120201),(1753,9408979025201894645919),(1754,9335178538108174377117),(1755,981897982155882520),(1756,9187325324955051303060),(1757,9408839372927086542990),(1758,6789163011584847675537),(1759,8191286701271551254663),(1760,1148557008301441183),(1761,1080990362527146057),(1762,210015244632119),(1764,9335097462319832539309),(1765,77380661434355418943291554),(1766,9335174030110970257577),(1767,8523395679382683246727),(1768,9335137996365948010660),(1769,70126147164359930502480004),(1771,1044962114592628775),(1772,257517825001475639486164705288),(1773,761166618121920597),(1774,238052790689814),(1775,1860034479021023257),(1776,1153058409173942441),(1777,71335183677961894706487477),(1778,8191210140077684539527),(1779,3800421130838347161622),(1780,77380587633858430155210914),(1781,136349106503705),(1782,8191322758109539254407),(1783,923346238124040346),(1784,626467786025566774630070681732),(1785,77380144857966262831538351),(1786,1148557009174143198),(1788,1441221703773904944),(1789,1396185709312139289),(1790,1135039063399170237),(1791,4624845006277166691098761099911220),(1793,8449626711987856973988),(1794,131957436235919),(1795,1540300898059345942),(1796,1153058409375260841),(1798,1153060607526084765),(1800,77380144857966264442233029),(1801,436896996301987862),(1803,1013429776952729733),(1804,31133566520765789206003734),(1805,8523251547150365376681),(1807,69824827088921),(1808,75262384554053699334561942),(1809,1153060606586691772),(1810,163286000001062),(1811,121509458256037),(1813,1121495271315513416),(1814,1121528813467394217),(1815,633901773896694379313221271583),(1816,75264081708555524902273188),(1817,84628017435285879810891796),(1818,121509458256004),(1819,1148557008368713906),(1820,9445872508950931742893),(1821,77682892871240829436764310),(1822,1540287703248609302),(1823,1396163716931960851),(1824,9408965504507206557855),(1825,1540300897387995167),(1826,1148557009912447198),(1827,215421516141055859897210675204),(1828,9335178530961348853917),(1829,9408852905719624155286),(1830,9445818456959444689053),(1831,6789217066326523355284),(1832,77078245444448234050519202),(1833,65894058146388948185825332),(1834,77380587633869427217891501),(1835,636377653311096762276567613588),(1836,136894969708568),(1837,1157562001754292308),(1838,1139547611097129129),(1839,71939646596753318401589398),(1840,111225344864159682557190192),(1841,1008926177124515936),(1842,5192923331761462132455273691259042),(1844,5192928284427870655595506031591448),(1845,77077323039688356548247576),(1846,8560118009301034123397),(1847,344407132231125047764909442200208739115161),(1848,1067474069576982676),(1849,824258249356419222),(1850,846777347407683748),(1851,6936804533563708219540),(1852,119687567288493311217205314),(1853,54709649410832983379918876),(1854,77078356138405333248000157),(1855,68009789024702986265403524),(1856,8818584112558756847766),(1857,981897982156128310),(1858,111225861386504545709457449),(1859,1135026966690889852),(1860,1071983720075411495),(1861,963883583378350217),(1862,1035947774888738918),(1863,89464348029142593159110664),(1864,1071984270166999175),(1865,631424986754742959875395149974),(1866,391851654179504159),(1867,11474343214599618478088),(1868,1396172513494884393),(1870,101167217795220),(1872,69823804916390844010201257),(1873,9371774752393350267028),(1874,77380587633858429484122274),(1875,99135754595085519656919108),(1876,1860034478551121945),(1877,633902378359572659780545953951),(1879,631425893485978620105233522836),(1880,999908531435200647),(1881,72543223797123918272233608),(1882,1148522919883980959),(1883,38387564205347329960124424),(1884,117661167190113),(1885,6715425574331791884309),(1886,59243416400319521383055493),(1887,855785096552554662),(1888,623978001639660807331530440857),(1890,1121520016099434630),(1891,125359359197269),(1893,1540278906215915527),(1894,5192928284427612446227116366004372),(1895,1697926885419704361),(1896,9445872513899338244253),(1897,42041886243822744505137333702022602773),(1898,1540287703248461831),(1899,8855247886883912065045),(1900,619027450555899340452879679642),(1902,77380661294707545201696918),(1903,631425893485965129097560735903),(1904,5192928284427612468744563471933590),(1905,1040457421158785193),(1906,83572547641368),(1907,9335178533710396661980),(1908,1085469776657326242),(1909,626464157218677831915835392145),(1910,1031427681043259561),(1911,860288145685758111),(1912,633902378470176560832933511326),(1915,1153058409308160169),(1916,8191151602079024464014),(1917,6678405983748827086872),(1918,6678482547141717557264),(1919,125354929463326),(1920,8523301086745326813319),(1921,8523224525001905586323),(1922,74959267587872811111186552),(1923,123155503644701),(1924,42208039758155370701052577470511071382),(1926,6789163014883583885447),(1927,76471347316702669704560802),(1928,8264965591174996852832),(1929,17614096576439607659686152916426702852),(1930,70126147164357731277897860),(1931,8560320698774136848516),(1932,55617266207344130883035289),(1933,824244503850426503),(1934,616563963369094323335022846086),(1935,549700692219197857197899096214),(1936,31435539689719520391888904),(1938,1067455377946484898),(1940,9150409306713055330424),(1942,76775645027646455489609894),(1943,9150287705672744869909),(1944,5213203265182361028333447765467305),(1945,5111761501465224958596606862622853),(1946,42372976196676532995588376372647837832),(1947,9371648634557662142485),(1948,115460976102903057294024766),(1949,55314223014629288371585052),(1950,9408979025202364457129),(1951,123155906789406),(1952,8264843990133075779605),(1953,42374172858843148554837362301851435128),(1954,5829873772402676318229),(1955,92369178075176),(1956,72544367756494956485927066),(1957,4685981958111478079561),(1959,123155772538976),(1960,123156577845288),(1961,138550679609398),(1962,138553498271829),(1963,125359358738517),(1964,23204159863605322492090775281598636129896700813408),(1965,42208120932364766280135876856148713604),(1966,636377351706840189065007374505),(1971,623994323909329235074046558340),(1972,20540227949270132707675292128780419525620984548538931795402773),(1973,5192928284427870871783133230309538),(1974,564555368042947902978929631284),(1975,6678523090535292575892),(1977,5192928284428645675588068839227554),(1979,636378257774015576790543966358),(1980,9408965499558397722799),(1981,126454307012705),(1982,75566387153120553030008978),(1983,53332152868895),(1984,69823915520293541906776200),(1985,6789226075724599992467),(1987,1153058409308151977),(1988,9408960974516347199641),(1989,4706091024656361563805951980519556),(1991,1121496369216421942),(1992,837766848812695697),(1993,9335169517714511872120),(1994,9445881522747994398879),(1995,633902378470199081027878797471),(1997,2832539047345620301165233475211619776150577278),(1998,1121522757898338328),(1999,1153058409308037273),(2001,77380439942792452984569952),(2002,77380439762633074726961180),(2003,4848067889464883355353859535077400),(2004,1153045214430617799),(2006,99135754568056224505733137),(2009,9187527987482803634230),(2010,1153061709319626942),(2011,42540427931311599748106577288874893460),(2012,1121521658252492824),(2014,139648446742625),(2017,633902378470199082677146239135),(2018,1121523316176773159),(2020,69822255308817260636004502),(2021,262470492295739760873408970758),(2022,31133049917330841174982676),(2023,125354795343957),(2024,128457186346152573771636777),(2027,9408843892469632532504),(2028,1121488671024152600),(2029,6862963503626974257287),(2033,8560320698774204096645),(2034,8560329705973257265287),(2036,9445872513898667016349),(2037,41210530497153917227726117952742891640),(2038,7379382259649973657732),(2044,5192923329041046992433677113680034),(2045,9408699760789754757279),(2046,616563356175674532110252384280),(2048,5030582337589516297595148469174392),(2049,5132063710249974631010279076561016),(2050,136351522422869),(2052,1144051203006267464),(2053,1121522757898338376),(2055,77380144848956864553672879),(2056,345768261881392586779151757732700050604129),(2057,1139540462795194525),(2058,4848070369274782622717381442863237),(2059,38387195238940657974698025),(2060,1148557008301424797),(2061,9335174030110769086652),(2064,5132024103121443053809331965591684),(2065,8523220018653901873302),(2066,42207857218949957398989018792338055342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9e296861717f1 0x224448780b71b75 0x1a8c20f81590bea 0xd1c3e0818d030e) (w 0x136c270883901f6 0xcba241c67d1132 0xd861b082bd02c2 0x22447208a9504be)) (q (w 0x365c6e48ab5180a 0x15f42c589870a8e 0x1d822b2c67d1132 0x217c335897b0f82) (w 0x169e0428041022e 0x2a5412f83611121 0x39046cb8dc9156a 0x19f444c85ad0a8e))) (q (q (w 0x116468081a086c3 0x17960448c91015e 0x17d415982811b75 0x1fa42f286a31fd6) (w 0x20e407d8347038e 0x19ac4bd85a7037e 0x414313867d0aba 0x44c409811710be)) (q (w 0x10449b82e1078e 0x204a140c181010a 0x20e2170c0850366 0x1574170898f035e) (w 0x21411a885f11ea 0x284c5c58f24835f 0xc145ef8bfb05a6 0xb4c0f68bec878f)))) (q (q (q (w 0xc145398bfb118a 0x2264335897b05c2 0x1b242ae82bb010a 0x217c0d7896d0082) (w 0x6be04288f5046a 0xb642f98b07121d 0x3ec0f886a31ce2 0x120c41c863f068e)) (q (w 0x19f444c84db09c2 0x7fc1b08986846b 0x6fc41c87730f82 0x1042ae866b12f6) (w 0xb8604288c3010a 0x1c2241c58b044d 0xfc00d8701038e 0x1e74243822b044e))) (q (q (w 0x1ca43968a0b165e 0x261c0ff82e50406 0x25ec2b2823506c2 0x217c0e288130cd6) (w 0x13fc28385030a02 0x24dc020855d05c2 0x60404288bb053a 0x27ca01fc1af0502)) (q (w 0x19f452f88390376 0x10401f896d0d92 0xcea01fc0850aba 0x714038c8131a8a) (w 0x2142ae89371132 0x7144094181807e 0x22640dd8070835f 0x297c41c803f126e))))) (q (q (q (q (w 0x6044b686c90cfa 0xfe042855d0082 0xf142448533096d 0xfe042803f00e3) (w 0x1b2444c8fc30675 0xe940ff8e948303 0x6040d6885e8407 0x25b43648a5f1072)) (q (w 0x19f42ae8085007e 0xaf4574403f8082 0x25ec20589868083 0xf142be85930b12) (w 0x8d60ac81a2810b 0x1fba140c2bb078d 0x3d04170c1bf038a 0xfc06d8307148e))) (q (q (w 0x1bca1b0c3c51c56 0x314c74183c79c8e 0x102e07280e9079e 0x3a41e78e4719a1) (w 0x1bcc581448781ca 0x121e163848719a2 0xf3c41183c71079 0x97a1e3c0e501d2)) (q (w 0x190c6e484e18c2a 0x327c5cf45018c9e 0x121c2058bb70bd2 0xf1c1a38cc11c1a) (w 0xf1e2e486d1058e 0x30a4205c1bf0fdd 0x14021e3c3c7155a 0x3d5c2f48bb7193e)))) (q (q (q (w 0x33047068e6308ae 0x1b441e38f41068e 0x224c43743c78b92 0xf1c44288a10fea) (w 0xb943938226878f 0x2b2c2c58a2885cb 0x1f1480880f115ce 0x12247fe86af037e)) (q (w 0x1414408829d058e 0x464064810506aa 0x205c3e987f10de6 0x7143fb8aad0ff6) (w 0x7043ef40f1878e 0x201c2a38fe31946 0xdd413181dc88af 0x1c545978737044e))) (q (q (w 0xb9c375872d137e 0x25940ff858b16f2 0x19e47ab854b08ae 0xa741e782c70912) (w 0x1f4c429896b1162 0x44c1aa89db09fe 0x25c440383c51f1e 0x7f40ff837a88af)) (q (w 0x2b046b28143044a 0xb8c396872f165e 0x143422b82db03b2 0xd1c14e835513b6) (w 0x25ac07480df0226 0x3e3c7a088b112e2 0xd841e380f1100e 0xf1401f80db1c56)))))) (q (q (q (q (q (w 0x7fc6778c3281bf 0x96447e875681e3 0xf601e83a30892 0x37e24480df0971) (w 0x7641724143896a 0xcca0fec31316d2 0x8961a88ac90efe 0x48c4c781b71e7d)) (q (w 0x96618680db1d46 0x9643db8a731ead 0x8fc751811d024e 0x37c186803f01b6) (w 0xc4c6a18b0285cb 0xe940ff86f68667 0x3e6c6ca898b00ca 0xb1c09f848902d6))) (q (q (w 0x23e408b88630232 0xd4645f8b031f7a 0x262c7098f9b10c5 0x23e424481fd03fe) (w 0xa741a88b031f7a 0x24ec19989a10b42 0x138c58641fd917e 0xc4c6a18c3919a2)) (q (w 0xcce1898d43141a 0x1f9c05a807318ad 0x113c66a878517a2 0x136c2798781089a) (w 0x9d41d086a32026 0x194c0fa8f2104d2 0x305c00b838d00ca 0x2da45198d951b72)))) (q (q (q (w 0x4fc06d816b068e 0x4640828313058e 0xd544ed8fcf15ee 0xccc6688b0d0a0a) (w 0x46c47141f5941a 0x2c84497411b8626 0xd5442689352022 0x4848088f3e86a3)) (q (w 0x1f4c08283510ed2 0x122408d835513b6 0x22d208dc5050626 0x66c42181052022) (w 0x22e445287d30de6 0xccc0fa811b1156 0x46e24481fd0a0a 0x7d61898d431ead))) (q (q (w 0x7644b281ff151d 0xd541898b690242 0x4864b5829d0b42 0xa3c1468b4b0921) (w 0x2e042ba83a11726 0x395c0ec822703f2 0x15642a385ab1f46 0x25ac2d083130912)) (q (w 0x7fc2ef41fd8a96 0x7f44b28333874a 0x1ce44dc8a530e32 0x484416816f0e6e) (w 0xa743e988531eae 0xd540fa896b0b42 0x24ac458897111d2 0x50c11f82e50236))))) (q (q (q (q (w 0x37e01f80db01be 0xa4c3b6411b8676 0xeac32381f91542 0x1d242118e81184e) (w 0x169455a87931122 0x189c2a585590a8e 0x326c2df83c50bd2 0x156c54586ae8243)) (q (w 0x4844c381ff14fe 0xd544ed8119020a 0x23d43e9885f0a0a 0x2a32090c5e92026) (w 0x2ad44488c2703f2 0x16fc1aa85050a8e 0x8a20a1c5e92026 0x50c4c381ff1c4a))) (q (q (w 0x365400f80190242 0x4fc01f816b068e 0xd544ed8119058e 0x7e3d288f50a0a) (w 0xe6c27984190319 0x261c2d485470a9e 0x17a400f8937202e 0x5c41c834701b6)) (q (w 0xb1c09f81bf1b2a 0xd544ed803f0232 0x7e3d2850511ea 0x29d40cf80591e09) (w 0x26c159827f04fa 0x2bc22c80bf018a 0x48604484211122 0x16841ea8ad91451)))) (q (q (q (w 0x1fa40908937089a 0x1b7414e81c71c1a 0x8400c801f133a 0x6fc41c8d95002e) (w 0x41408c885f0236 0x23d41aa89db0fa6 0x4fc3b282c70f4a 0x25b44d28505035e)) (q (w 0xfc24480df1176 0x172454b8cd0803f 0x212a010c6c5154e 0x24009800f1826) (w 0x2a24308861307fe 0x3f5c75540df8d8a 0x45c3fa87f11cca 0x3214362867d0226))) (q (q (w 0x14b41ff411b8b92 0x63c68780df121e 0x33043628e0d190a 0x13fc28380de8243) (w 0x484778834f1b12 0x1b142448e0d1982 0x13dc64040df990a 0x39947558a950a4a)) (q (w 0x172464286c50cfa 0x39440e41219a1e 0x3dfc7a241438fea 0x46c06f81430242) (w 0x8624484b90042 0x33ac1288cfb1035 0x50c67d40df868e 0x2ab206fc0df167e))))))) (q (q (q (q (q (q (w 0x3c7c5411b8226 0x4862db8d970012 0x71440582b91011 0x1cb4544878d0c02) (w 0xd3c6c482e309fe 0xb7436281211a66 0x195c15f811b0972 0x93c128827505b2)) (q (w 0x3834509839d19d6 0x1b1406d8489068e 0xae2010c02101be 0x8417040df8c02) (w 0x12e43098e108043 0xb340a18ca70aae 0x34dc2de8aed067e 0x1b1433e85e9176e))) (q (q (w 0x1fc42968f968237 0x7143fa8db7036e 0x1b1433e8e0d1da2 0x1d9401f802105c2) (w 0xcfc5c54021803e 0x362408b8efe8243 0x26cc35e84ff069e 0x329c6878613033f)) (q (w 0x3a74140867d19a2 0xc4c09086c501b6 0x284c13a82da83eb 0x7f674e8a9504be) (w 0x7f47ca8619033d 0x4840fa85d119a2 0x1b1433d867d0502 0xc4c25a80db1d3a)))) (q (q (q (w 0x7d63628f6a833f 0x23cc7d989fd11d9 0x28147bd41fd99da 0x12145e842818d8a) (w 0x26f47bd42e5982a 0x2d74140836905ca 0x2fec0fa84ff03fa 0x16ac19f8347152a)) (q (w 0x67c2a58d371f6e 0x19ec74e857d096a 0xfc06d80210626 0x7c36287650cfa) (w 0x12120cfcf470043 0x2fec45a81f509fe 0x3edc2d588b9067e 0x15f47ec8a0d1a6e))) (q (q (w 0x67c09f83130cf6 0x36c362802110ce 0x8600f8765007e 0x237c116419f8676) (w 0x6be01081ae83fb 0xa0629683691ef1 0x13dc13f84c70d81 0x17a42df8e650c8a)) (q (w 0x2a543098aed083a 0xb96363867d176e 0xaec5398b1d1e85 0x33e21a8c899060a) (w 0x400c1b0c09b015e 0xe540f88ebc86f7 0xda405681a70c7e 0x1fa4044837b121e))))) (q (q (q (q (w 0xd1c44c87c1038e 0xd4447a8f7f10be 0x24dc01f80db0eca 0x7c0cf81af00e2) (w 0x8601087610042 0x16ac54b40719eae 0x46a044c6c50e96 0xe2a08dcd370626)) (q (w 0x67e2a385ab0c2e 0x7d411382bd0f29 0x1dcc39684ff165e 0x25940ff858b05ce) (w 0x398c7da834f033e 0x44c1a38e0d1da2 0x19f406d88071e82 0xa7447486c5110a))) (q (q (w 0x46e244811b12d6 0xda43b88fd10d79 0x3a5427f88531352 0xcfc54a83a503ea) (w 0x15f47db81ff13da 0x46c189867b1f46 0x1c42a5808911d2 0xfc06d84890eca)) (q (w 0x1b1445888850cfa 0x7e00f802112da 0xc1c2578ed31001 0x1c65d188088043) (w 0x13c41a38c2318d5 0x20020d7c6d30237 0x394413437b962a 0x12cc0d78aad071b)))) (q (q (q (w 0x39440f41af81b6 0x6bc01f43a38fee 0x23b20d7c23f003e 0x18ac4238603105e) (w 0x2b9c4e987a30e3e 0xa742d0822d0e2e 0x23e445288f300da 0x29bc2f1854d11c6)) (q (w 0x1a940ec84af060e 0xd1c635865305aa 0x1b4c2788db50ef6 0x1c5c11643ab858e) (w 0x20dc1d2829d1aa2 0xf1e072806d1f4a 0x142c1f1cfcb07c5 0x66c30382010e9a))) (q (q (w 0xe9414e8b8f1aa2 0x1fbc7ce881101c2 0x4141e38377101a 0x350c0ec857d0b56) (w 0x2bc454b802117ea 0x3cdc1d18b3f060e 0x14cc06d83ab0286 0x15ca010c54b0da6)) (q (w 0x336a100c61b1f52 0x804007801319b2 0x80627882dd0da6 0xeae0ff83a515fd) (w 0xf1e80488f10212 0xd5480580f11269 0x108e68382e681e3 0x13fc227c45d0a89)))))) (q (q (q (q (q (w 0x3a340e089db0fc6 0x1b4084842303fe 0x8041e3835501e2 0x5ac299868b0226) (w 0x19443278e0d09e2 0x1512078c6d31b6a 0x1fc428e818d1cfe 0x80640b8db70fa6)) (q (w 0x276c3e784ff0795 0x3c445f83550382 0x15345a982010226 0x7b40f884af0be6) (w 0x31ac35281d103b2 0x13c43bd83471c1a 0x7fc5e740f18da6 0x3adc285803c8403))) (q (q (w 0x16ac41b85a113b6 0x80441884670a8e 0x20cc257837b00da 0xb741e780e50226) (w 0x200201ec3550286 0x403c6db43c7895e 0x107427384ed0a7a 0x2a5416685510c9e)) (q (w 0x17a480d85bd1a86 0xea40d043cb8da6 0x139c29b825f02ce 0xb6463582bd057e) (w 0x2ef424641678da6 0xe845c9828d051e 0x89c0fc8b810aea 0x302211c5ab0a8e)))) (q (q (q (w 0xac1d485750bfe 0x180422087ab0006 0xdac492839b152a 0x154c55c81670c56) (w 0x122421181d904ca 0xa7416e854b058e 0x151c6e483cb1022 0x59e36985ab0cf6)) (q (w 0x4140b383331015 0x3b2c375871505c6 0x26e452987190f3a 0x1cdc39c873b137e) (w 0x16843e9816f1e8a 0xf141e58811053a 0x1fbc07680e1078e 0x3cdc1d18355007a))) (q (q (w 0xb741e780f10286 0x7c01f80db0042 0x7c25981af047e 0xf63358fb88043) (w 0xf433e8db50719 0x4c240403d8a66 0xe7415e84e70cb6 0x186454a825f143a)) (q (w 0x16ac0cf838b1b92 0x202a076c67d0a8e 0x80407688f101ca 0x3f0c7a28353022e) (w 0x50c1d18b3f06f6 0x1a9c299868b0912 0xf4257867d1b6a 0xf404484b30da6))))) (q (q (q (q (w 0xfc244823f0042 0x2c147244021803e 0xd1c278888b031a 0xcea01ec11b0daa) (w 0x3be44ff40898042 0x3c6229854481db 0x114c05b8f29034d 0xc6470f885f1dde)) (q (w 0x7c42f982d51122 0x31ac3528653134a 0xd1c51c8e0d2032 0x13c45a988d9049e) (w 0x36c4098f2f01d6 0x8444c801f007e 0x52c770411b8112 0x50e28f8eaf1426))) (q (q (w 0x2a5477385370e7d 0x231458e82d5142a 0x226418282bb14e6 0x7fc2728a708297) (w 0x50c4d2814b11ea 0x119c4c38591074a 0xfc06d8b0f0bd2 0xf1404488bb1132)) (q (w 0x8400f853313e6 0x7a0a1c11b027e 0x22420a5c0210302 0x17cc05280f108ba) (w 0x31ac352818d03e2 0x2d4c1a38e0d049e 0x66a052c89909e2 0x261c39f80f189fe)))) (q (q (q (w 0x2c7416a8fc9152a 0x226418282bb0246 0x142c24583e282cf 0x2a1c76582e30d5a) (w 0x1ce44df89b913a6 0x23d41aa816f0e6e 0x20e4070816782ce 0x52c4d28607014a)) (q (w 0x267414e85a10eca 0xfc06d89f30286 0x246c4c8801f0a66 0x4fc04480211176) (w 0x19f471740a58236 0x1d94052885f003e 0x23144b941438042 0xc1415d8a7305aa))) (q (q (w 0x50c4d287d311ea 0x22444c803f01b6 0x84052885f0236 0x209444840a58eca) (w 0x7043f484211fd6 0x55c48e825f08aa 0x22640c3815902aa 0x261a08dc34709e2)) (q (w 0x3bbc81181a701e2 0x3c644c82bb1e52 0x26fc0788dfb11e9 0x97c11680b30e2e) (w 0x55c03685a1123a 0x46c0c3893702aa 0x7b40f881b310be 0x13c41a38c5f03b2)))))))) (q (q (q (q (q (q (q (w 0xfc06d88131e5e 0x1b244d280891132 0x1b544ce88bb053a 0x1d94010801f014a) (w 0x28a462d871681e3 0x46e2d089db1c8e 0x1cb2051c5f50145 0x178c171836b0f3a)) (q (w 0x391c3f4855508a2 0x5c0f880970062 0x16840b582c71236 0x6459e8a288287) (w 0x324723848b1f96 0x1fa43a98b548033 0x12c24880c50ee2 0x16842a1857b0742))) (q (q (w 0x9fc00c86d5133a 0x2cc10a8de5051a 0x97c0a1891d0076 0x22444c85470146) (w 0x61c0ab8155031a 0x181c27880db068e 0x46c28584ff0b42 0x1f4c42f84b1126e)) (q (w 0x3c44c788f506aa 0xa743b282c702d6 0x246c45d86d5133a 0x1b244d2803f1322) (w 0xee010801f014a 0x261c5bc80190401 0x181c08d850b0076 0xd5425889370b42)))) (q (q (q (w 0xfc0b5898f11ea 0x1b244d2891b1322 0x1b544ce88bb053a 0xb1c010801f014a) (w 0x261a00cc0f10eca 0x181c0b3403b938a 0x36c25889370b42 0x1b244d2891b1322)) (q (w 0x1b544ce88bb053a 0x3c43b2801f014a 0x8400c883901c2 0x23147514019807e) (w 0x1f4c47a830514e6 0x36c078801910be 0x1b244d28089007e 0x1d94010801f014a))) (q (q (w 0x7e0aa81828033 0xfc19b81c509b9 0x2e52044c4af0043 0xa9430789d90a72) (w 0x23442e78c7b0bde 0x2b742c985831dae 0x3bc278868b0912 0x234c02e857d10d6)) (q (w 0x231c01086d30032 0x28e01f80eb0112 0x144448480131ca5 0x36cc4d985f30a36) (w 0x1b4c34588dd13c2 0x278c3c440a584ae 0x152c278868b1dae 0x1b4c077886b16a6))))) (q (q (q (q (w 0x21143d987d08167 0x162446887d30382 0x28c5a980a50166 0x382475d8089118e) (w 0x234c435805d0afa 0x1b4c00c848901d6 0xfc077802109e2 0x22625a802189ba)) (q (w 0x28e12e8a4d1275 0x141422687b918d9 0x175c2ec8967131a 0x1d7c46740a59bb6) (w 0x235c2c4859311a2 0x15f452688c71cba 0x160c46740b3862a 0x231c3138d431042))) (q (q (w 0x23443b188ce8193 0x32446b85890b26 0x141405988c106aa 0x231c2be8a4d11ba) (w 0x19bc46688d300ba 0x8418a84890112 0x8601084b30032 0x2c5a044c3111879)) (q (w 0x36c4798811148e 0xbe41b18a7a8167 0x291c54a8f41040a 0xc4474e88fb0576) (w 0x64010803f01b6 0x79c37888ea8193 0xd1c28482db11da 0x2cc0648b3f11de)))) (q (q (q (w 0x36c24484b90112 0x3cf418882c7007e 0x2ce00c802104ba 0x22600c80890041) (w 0x26d44bf857f1315 0x26bc16d877d03ce 0x26841a3837900ba 0xfc06d8f371332)) (q (w 0x8479e8311058e 0x224c4b540c98032 0xde420540e19022 0x3d6c3da40eb9126) (w 0x2f0c0f280eb03ce 0xc4474e88931016 0x97479e803f01b6 0x3d62075c0190042))) (q (q (w 0x3d044b283471b32 0xc4401f80db01d6 0x9740108f3d0192 0x3ae05980890032) (w 0x3be4b188931011 0x27bc1ca807b06f9 0x203203dcd23122a 0x15fc6ff8967046e)) (q (w 0x384075807b01de 0x3a7416380890192 0x97401f80db0622 0x22605980190042) (w 0x200449588930145 0x8418880b30112 0x22624481070032 0x24bc5e18e6f16b9)))))) (q (q (q (q (q (w 0x24b442489350afe 0x24ac498840700ba 0xb1c244825d096a 0x36c00c83111d3a) (w 0x28e0448021007e 0x164c479825912d5 0x182433d86d1014a 0x101c0e68089007e)) (q (w 0x3cf40518489078a 0x29600c80210622 0xd6a059c58300b9 0xf1420380a50cd6) (w 0x8404480a30912 0x2cc4bc40898032 0xb1c0448d6f131a 0x7346e680a506aa))) (q (q (w 0xc4424483c5080e 0x640108f3d0146 0x258c2c98f6c8113 0x3734044896712d6) (w 0x841638489080e 0xf9405183c50032 0x19ac03840898032 0x1b4c261803f0966)) (q (w 0x6401083110112 0x12ea038d0050043 0x6411084891402 0x23d2044c0710042) (w 0x204c7978893148e 0x28e010803f01b6 0x36c044807b0675 0x376c2be8899007e)))) (q (q (q (w 0x8449b89910032 0x2a5473b407b80e2 0x2694576833a8113 0x204c79788f51126) (w 0x88401f8a010606 0x19bc46c896d0032 0x32c05140a58042 0x19bc46c896d0032)) (q (w 0x3cba051c0a50042 0x19ac4bd870d0682 0x19bc46c80a3134a 0x28e0108019007e) (w 0xd1c4d2804105b1 0x23d44098f2f1126 0x2140f389031402 0x261c2a3842900e2))) (q (q (w 0x26742c9858912f6 0x36c4b6807b0146 0x15f444c8221007e 0x844c880191bb6) (w 0x1ee30d83bc8083 0x2dcc1d682310aed 0x261c200864f1122 0x222c2bf83eb1c92)) (q (w 0x246c4db897b1ed2 0x142c2868ddb0afa 0xd54409811313b6 0x56424483c3133a) (w 0x217c06d84f1030e 0xc0c47a89910fa6 0x1041a39019134a 0x8840388a011e5e))))) (q (q (q (q (w 0x12f4010803f0032 0x6411084891402 0x288a051c0710042 0x13c416a865311aa) (w 0x6401f80db068e 0x29605180710082 0x29479780cb0031 0x2ce0108071007e)) (q (w 0x2cc4ce808513e5 0x28c052883901ca 0x376c020853300e2 0x844c88019007e) (w 0x337c6eb86ae8033 0x274c4dc85051542 0x10341cd40218f4e 0x184c321403f87ae))) (q (q (w 0xb945db846d152a 0x1062f4867d0d8e 0x291a00cc6610031 0x97a038c7ef1df6) (w 0x212a042ca951886 0x144473540a38026 0x195c1608ae8814b 0x2ce1068a4b05f2)) (q (w 0x32649a8587125d 0x258a065c66d1191 0x2bd47fc40e18cda 0x24fc427882909e2) (w 0x24fa075c1b30376 0x217a077c94b095e 0x645b040f18366 0x249a083c0191192)))) (q (q (q (w 0xf7c673411b80da 0x52e36881438bd2 0x2afa0b3c3a11951 0x1b4c42788290fca) (w 0x151c472893f14a2 0x6cc0dd816f8b56 0x12240e280ef0296 0x252a083c1070032)) (q (w 0x200c083814b8032 0x183c32541078032 0x6be33188c88303 0x7360ea81d305f9) (w 0x6ba100c21304bd 0x41e08382318032 0x2fa11fc1cd1f91 0x6460ac81911c2e))) (q (q (w 0x147412cc0af034d 0x139c276890a84bb 0xb960e2893e84cb 0x223478443338032) (w 0x8342ac830b1c76 0x3c7402a8a0e866f 0x9fc12f43418b72 0xdee3698f8686b7)) (q (w 0xccc47280191296 0x20a2083c1070032 0xdfc507438d89e2 0x7846bc43a38706) (w 0x4b41d182ef1dde 0x11cc0c043c38266 0x60636a85cf055e 0x642083c231020d))))))) (q (q (q (q (q (q (w 0xce43924191812e 0x142c26243c7866a 0x1b2428f8f728797 0x41c40143d78cfa) (w 0x6446441078032 0x25043d98a2487bf 0x213c1c688290cda 0x16e436981b30376)) (q (w 0x1a44a5887d0fb6 0x8c40898489028a 0x1a61e281070032 0x1a438389bf1959) (w 0x2caa034c1070226 0x1aac4a086010a8e 0x25b43e285b90cda 0x32b40e283550df2))) (q (q (w 0x1a41f1c1130032 0x213a034c1070462 0xe3443e894f07ae 0xccc00c81b30376) (w 0x249a034c06907cb 0x102e4a58407895e 0x1a4118801907c6 0x6446483e5020e)) (q (w 0xf8e2d58b6080d3 0x24fa1f2c6d30cf6 0xf9419944238032 0x41c16e83170296) (w 0xf7c00c823100d2 0x41e00c880280d3 0x193c79c406980d2 0x8c6331894a8297)))) (q (q (q (w 0xe2478943338032 0x15da1c4c3d507a6 0x5543bb407b80f6 0xf960c3818d012e) (w 0x381a22ac33307bd 0xcdc70444578226 0xdec17243378b72 0x116622a801911ca)) (q (w 0x2bdc49a85951259 0x8b456c838888cf 0x25042a281db0882 0x13fc285850f02de) (w 0x1b4c4a288ff0912 0x249c2d0893f071a 0x22b44a4867101de 0x1684303848f0032))) (q (q (w 0x19c4077892700da 0x644a488ad053a 0x26e407180e701ba 0x8b40ed89408713) (w 0xe240d9871702de 0x249c03685a10282 0x38c338848901de 0x644a488ad053a)) (q (w 0x3bc0754141838a 0x71400c887d0912 0x23940a086d10b62 0x1a422a86710032) (w 0x52c48640eb88b2 0x3bac2a282090f66 0x390c247884f09fe 0x1be43ed8ac10f8a))))) (q (q (q (q (w 0xd5465681c10e5e 0x21f408984890b72 0x25020a0c0190da6 0x32642d58b2f044a) (w 0x32b414e867b0e5a 0x251416e83cf062e 0x1b4c1c68141115a 0x19c406d893f01de)) (q (w 0x44c06e80e708aa 0x1a4071882901d6 0x44c37980191292 0x7043ed40dd81d6) (w 0x21f416e83170302 0x3be414893f071a 0x3ba0a0cfe91215 0x37461c85b10de6))) (q (q (w 0x1a407184550032 0x3761ef80eb0226 0x28fa075c15d0025 0x44c59c40ef9cfa) (w 0x5762968e448297 0xfc4298416f8c2e 0xe740a0418187da 0x21f47ca816f1566)) (q (w 0x213a0a0c6c50cfa 0x20a40a0816f8366 0x3744a7806901c6 0xf7c034c0190666) (w 0x38e01580be81bb 0x37408341418062 0xc2408e8f0281bb 0x76e5bf8910820f)))) (q (q (q (w 0x1152112c0a9017d 0x37400c893f0966 0xe2622383fc8667 0x1fc21fec9bf11c1) (w 0x572223c1170226 0xda46f4415d8c22 0x41470c44558cfa 0x116617c82fb03f2)) (q (w 0x2d22236c64f176d 0x379a242cbef0f0e 0x14446ce4487874a 0x13160ff8bee891b) (w 0x13764b6865f12c5 0x97a271c52d1b09 0x1a042148ee91ace 0x13962e085e90c9e))) (q (q (w 0x378a064cdc30191 0x350c5158ce70c9e 0x14062de85e9083a 0x140e5f480670459) (w 0x24ba1c0c3ff0701 0x42608489350b16 0x22e445585891169 0x146c41f41098212)) (q (w 0x99471c808487ff 0x21f4283c60d0c1e 0x180427f842a8a13 0xeae2c883aa8857) (w 0x143634e85f31215 0x14c66f883ed0735 0x3fea2adc5ef1215 0x97a271cda909c6)))))) (q (q (q (q (q (w 0x1adc3cd455d854e 0xfce1f984908acb 0x174a248c1c51011 0x16562aa85570a8e) (w 0x8b41c285e303b2 0xa7c0358bcb0c62 0x1784339429f878a 0xc3c2d789ee8b4b)) (q (w 0x45439045a7810e 0x175e32f88548b6f 0x222ac4550d81 0x7403786ff084a) (w 0xe9476a83cd07a6 0x197c404400186ee 0x1044206854e803b 0x6b4416406f88ea))) (q (q (w 0x8f6301823c86ef 0x323a208c1330601 0xb7c2b344258a1e 0x377a2b3ca531aa2) (w 0xa7426f45d986aa 0x104610b84108bbf 0x178610683031d7d 0x1f222f2c1bb1025)) (q (w 0x902304c1bf038e 0x79478c82a316ca 0xc3c0438007012e 0x18b626684f48c2b) (w 0x16e41858e3b0cf5 0x190e14e862a8c7f 0x203425281c512cd 0x2512322c957095a)))) (q (q (q (w 0x191632289910cc2 0x153413a86330bf5 0x2fec3b38cc3073a 0x4145fa4633952e) (w 0x25bc36b899e8cf3 0x1abe2d08e608d5b 0x15d42b980570431 0x1bc63648ce48d6f)) (q (w 0x248237ac66b12a5 0x28e40d746ff9dce 0x2522380c67f09ce 0x249c2cb859d083a) (w 0x20ac0dd88048b2f 0x1c460dd88288e07 0x2522380c7011006 0x3b7c2f186010c52))) (q (q (w 0x198c464869d08aa 0x19cc3d6879d10fa 0x110433f84b10b2e 0x115627387010a8a) (w 0x178c1b585a71159 0x250c199869d121a 0xfdc313823d08f2 0x12c4273867f07e2)) (q (w 0x129c49e85331406 0x11043d6879d0f4e 0x1bfc4a445a7929e 0x19cc2a284550b4e) (w 0x139c38084b10b2e 0x395404244558cfe 0x250c46489971b3a 0x45c4a78e3d0cc6))))) (q (q (q (q (w 0x26e422a884f0fa6 0x280c1f886730f4e 0x12c42cb887d0a66 0x129c49e867f09ce) (w 0x6b441444558e02 0x169e0d78a5f0b2f 0xc14350873f1529 0x169c42781af0246)) (q (w 0x1c0443e845511ca 0xdb222ac4e70cfe 0x6cc3e545a7851a 0x6446546298382) (w 0x643bb46ff9192 0x39b404782488e03 0x1c8628c8544811f 0x151c2bd81d30401))) (q (q (w 0x2c9403388aa8403 0x220400c887c8e4b 0x321c00c890a8e53 0x1cfe234890a8e77) (w 0x3a9a0d7c661035d 0x12741e047498b12 0x185c1d985728783 0xaec79483008e97)) (q (w 0x1d5628b880e8e9f 0x1a94351867d0db9 0x151c2d585728eb3 0x2d9c02b84448ebf) (w 0x1d962da8cb48ec7 0x11f4161813101b1 0x1dae00c88e48ed3 0x114414f476d91ce)))) (q (q (q (w 0x1dbe2898454853f 0x24fa3b8c6c51f3d 0x24fa3b9c4b3036e 0x6dc42747758966) (w 0x24fc15d8f890efb 0x19e4249477f8966 0x1efc0df8a811476 0xe9428282c70e3e)) (q (w 0x27ac5b684b3127e 0x1dfc4a7813f0ce2 0x124e4a1887d061a 0x48c31e81bf1475) (w 0x24fc1638493109e 0x245a249c30d0966 0x48c17e863d042e 0x1dcc42746798576))) (q (q (w 0x124e18684930cf2 0x12cc33cc1bf127d 0xbf410b8a191052 0x124c065471f861a) (w 0x1dfe2d585528ee7 0x1dcc4a047818cae 0x40c01a80330f02 0x1c7c161849302d6)) (q (w 0x189c3348e5a8207 0x12b421b828d204a 0x352c25a8d3f1cbe 0xbfc3b989410b56) (w 0x40c4148a19042e 0x124c464830d0d4e 0x2d1a081c71f0cae 0xc3424988c9149a))))))))) (q (q (q (q (q (q (q (q (w 0x1e060818773929e 0x194c179856b0d79 0x1e16503877c85e7 0x24fc3c0867505e6) (w 0x1c7c081894f0966 0x2b1a081c147061a 0x1df2179c94d0926 0x19d4334894d1376)) (q (w 0x253c259893f0ee6 0x1c7e24988c9061a 0x232200fc01f0eed 0x1df21f1c49307c6) (w 0x1b6c33d47738246 0x189c1f1830d0f03 0x1a2c38f86a70a66 0x1f5c1468e5e8e3f))) (q (q (w 0x7a3c3c24f0426 0x8fc04d807300fa 0x71c0a8884f0fb6 0x6fc4148ab3036e) (w 0x40c43e871f129a 0xc341f187730f0e 0x30e4179401f8eea 0x7e186801f1292)) (q (w 0x23241868d4316c1 0x2324334894d0926 0x34a435741038926 0x1b145a342f38b16) (w 0xa7417986010d7a 0xbce7a5894f074a 0x92c332826f14d5 0x1ddc4a6808303c2)))) (q (q (q (w 0x2ccc10586c50cea 0xb0c17988ad01f2 0x3e241b386530cae 0x21f40fc81b7109e) (w 0x253c24988c9061a 0x7c4a18e591e96 0x252409f867113d6 0x1e14259893f0206)) (q (w 0x39647a5894f061a 0x40c4a4801f1286 0x24fc09f867113d6 0x67200fc7730966) (w 0x7c3ba40f9853a 0x372c2158cc4803f 0x20a44fd824f06ca 0x21f4332894d0356))) (q (q (w 0x200c1d285830d9a 0x1f946504103803e 0x40e4a08103109e 0xc2c456806d0909) (w 0x194c0fc88c905f6 0xd9c5c68111164e 0x40c082810d109e 0x1b344a0801f1006)) (q (w 0xb1c06e8b468207 0x33409d4111803e 0x2b4428f8b1d0357 0x84c2b586bd0d82) (w 0xaec5938c0105f2 0xbce3668a97060e 0x2324179836702dd 0x200c244887d0222))))) (q (q (q (q (w 0x12e40818943003e 0x40e24483c5003e 0x200a088c01f1555 0xf8e00f82f38376) (w 0x3084215ca330eed 0x300417c821315f2 0x121643e82bb060e 0x28cc3bb82171ac1)) (q (w 0x33f47778af91356 0xc1c24281b3109e 0xf8c41480cb0576 0x250400f880310fa) (w 0x4b44d5877687c7 0xbe417e8eef0266 0x33da242c2bb10fa 0x2b940be8af908e6))) (q (q (w 0x7644a487db15e2 0x2b4c114829d0536 0x7c401806d10fa 0x2b9c183848503f2) (w 0x12140fc8bef0f22 0x232438883070b36 0x250c0d9884f0cda 0x7c401894107c6)) (q (w 0x32821f1c111127e 0x121643e8205152a 0x2bc4242875d05f1 0xc2c43e8b1b03ca) (w 0x121457244938576 0x21f471082fd03be 0x1dda242c2bb0616 0x124c2428133025a)))) (q (q (q (w 0x25341bd8942890b 0x213c2878b450336 0x24fc7168949090a 0x25041f188ad0222) (w 0x35e2081c103129e 0x32a088c30b0b72 0x2a4a065c9410206 0x20c1d141038056)) (q (w 0xc241068247188e 0x75c2bb437b820e 0x129439443e383a6 0x7541288ec0890b) (w 0x245a128c25b03a2 0xc4c16b82510032 0x22040e8800d03aa 0x1b146994251895a))) (q (q (w 0x19a4380889c84b7 0x12b444082510f76 0x1c00887f51132 0x17a45894251801a) (w 0x74c00688828927 0x198443e470183ae 0x1ca632e889c8e3f 0x15523aec5171be9)) (q (w 0x1b1c5db47738be6 0x17cc44547758cfa 0x1e162798c810d46 0x69c21c843d10c9) (w 0x94638f82508f13 0x29f21dfc42d077d 0x9420ebc1d703a2 0xd64355478d838a)))))) (q (q (q (q (q (w 0x1e463418ce286b3 0x121443e86671139 0x2472242c78d110a 0x4400384850e3e) (w 0x3ea41de400d801a 0x1e3609b8974890b 0x12943c9c6611239 0x199c3bb47a18eee)) (q (w 0x12b43c987768f4b 0x1e8473181c51b6e 0x341f783f507f6 0x1e8629584a08f27) (w 0xb8a3bcc7a50ef1 0xa24311472b8e56 0x60a3d2c5770ae6 0x1cec3bc47ab8136))) (q (q (w 0xfec1f783f50f26 0x9a45e447b3801a 0x1eee28e8dbe8f73 0xecc32d84d70025) (w 0x2d0c2aa47bd8a8e 0x6433389a28f83 0x2264777874e8f87 0x1f463e1894a8e9f)) (q (w 0x1f5e181820b0481 0x1e5a3f1c1271325 0x1e5a3f3c11d024e 0x892407c0790106) (w 0x11a4629481f80ee 0x22436d482188ba 0x208e03a8a5a8113 0x93c13482750c49)))) (q (q (q (w 0x31c21980bc8c4b 0x120e14e84828867 0x336a413c24f0c45 0x34c0c1482f9fca) (w 0x13340b44835819a 0xec403b83e8907f 0x21162d184de87d3 0x6321c7c403071d)) (q (w 0x15541cd8031006a 0x1dfa201c6a30c9e 0xd540ce477f8a8e 0x1e461fb8790833b) (w 0x211e1f884ef1b3d 0xae205dc28f0175 0x236a15cc1ff1966 0x12b43fc43df87be))) (q (q (w 0xf7e1ef88cb038a 0x12743c38b931cbd 0x219614e8b748ff3 0x233446d84a50dfd) (w 0xa845f243df87be 0x154c20b81028dff 0xcaa081c1e90aa2 0x5640d2486781ae)) (q (w 0x15d402b848490d7 0x12bc2d585470ebe 0x15d402b85fe890b 0x17ac6c140578ae6) (w 0x17fe09b84a08bd7 0xef205dc43d0175 0x1b0a437cb670ec6 0x9a405948799e92))))) (q (q (q (q (w 0x220e33383de90f7 0x222635186350d41 0x1282445c1af11b1 0x1bc217ac65905ea) (w 0x149c63046f18a2e 0x1cc112488d8c22 0x228609a81a6912b 0xb0e161813105f9)) (q (w 0x892451c9f50ce5 0x37743d848ab8096 0x37a41468a88916b 0xd6a45cc67d0d7e) (w 0xa3431148bf864e 0x3d40f68a9e9183 0x10a2463c30512d2 0xe6a214c5470b5e))) (q (q (w 0x2052018c0310832 0x1dda465c8bd062a 0x23360838b9d024e 0x233e093811d0eed) (w 0x9ae18f826b06b5 0x30ea1adc65d1299 0xc0c03f81111f02 0x6e441448d183ca)) (q (w 0x1f6c07e80ff1006 0xb4a0dcc8d115c2 0xaec43e8f91063e 0x4b40b748d18606) (w 0x234412080750eee 0x2e7410685e10606 0x3fb2468c8cd1006 0x90612182410b76)))) (q (q (q (w 0x1ddc09981b1109d 0x90413582db019a 0xc0c43e88d10fb6 0x200c5ce820d0bc2) (w 0xe7a0d8c1b9119a 0x188c68483e907da 0x32c31d892703b6 0x4e45c8893d0af2)) (q (w 0x19ec73b80cd0eee 0x2e7410683030576 0x3bbc52581e703ca 0x9fc0d8823903be) (w 0x30ec43e85e104d6 0x207a0d8c1b103ce 0x168c33941b988ca 0x8ac3008e888473))) (q (q (w 0x512120c29d18a2 0xec450d43e98e4a 0x18ee33089a288cb 0x7b42a882770ece) (w 0x1c962d6894d0a8e 0x15d2466c47f14ed 0xb541768a4b1182 0x1bba468c2bb09a6)) (q (w 0x234e15d82d505e2 0x151c0f687251e2d 0x235614683008e4b 0x234246bc213172e) (w 0xc7c00983bd1806 0x151c2bb8301086e 0x94c008800b0576 0x354068847d0ca2))))))) (q (q (q (q (q (q (w 0xbb416a48d188fe 0x4a46cc2bb063e 0xe6c2d9c5fd0b66 0xb342a98551082e) (w 0x151c26989ad067e 0x11f43288253000a 0x15d223fc47f01aa 0x34423f88d911a2)) (q (w 0x300c1de447f8a8e 0x10dc5c981310026 0x2c2bb85750602 0x196c56883290d0e) (w 0x442a382bb08fe 0x16ca269c25304ae 0x1fcc2a98551082e 0x234c06689ad059e))) (q (q (w 0xc8c343832909a6 0x11fc32d832b0d02 0xcae15d854704a6 0x197423fc5e51071) (w 0x1d9c07a80f70e4a 0x37242a8827705b2 0x151c109825f03da 0xcac00880050576)) (q (w 0x15442f688c089a7 0x196c12f82cf0d72 0x34446b830105fa 0xcac00882bb019a) (w 0x134c2ba8577086e 0x9dc16c40d18a8e 0x4a2d9c1ed0aa2 0x252a2f2cab50cfe)))) (q (q (q (w 0x1c9632e86b98cce 0x1c94468cbb31345 0x3541de865b0bca 0x2f7446b83070262) (w 0x10dc06885b304be 0xcac26985770aea 0xaec2a3800b0022 0x3f8c3f98bda81a3)) (q (w 0x12045f5432b83e2 0x17b41fb82d904be 0x3f8c2a883bd0fe6 0x153a269c00303e2) (w 0x17a464188891c6a 0xedc46b8623152a 0x85c2bb857500aa 0x151c6e482bb08ca))) (q (q (w 0x1ddc00c87968bcb 0x217a2f2c0d10bca 0x222642785ed8cc2 0x2a54109807b172d) (w 0x7c47f187f305b2 0xaec2a385e50006 0x17f419f825e80f7 0x1fcc1cb85b305b2)) (q (w 0x3f8c26985530aa2 0x74c10b837f03e2 0x151c2ba8573172e 0x3b62269c0d10576) (w 0x186452580d7152a 0x372403d8e370cfa 0x1ee26982bb0a8e 0xd43f9846506f9))))) (q (q (q (q (w 0x151c0f685b30aa6 0x12f2269c0d10576 0x15dc5c88307060a 0xaec2a38465042e) (w 0x1ee03d80d10ef2 0x3f8c19583070979 0xaec2a3807b14e6 0x368411c407b801a)) (q (w 0x286a195c06d0b46 0x18342fe44658772 0xb642a88009067e 0xdf401a8c71072e) (w 0x7c43c9437d8a8e 0x97c56f837d0aa6 0x15cc1f1821309a6 0x119406882bb0aee))) (q (q (w 0x17f21bec54700f6 0x196c10986a90d26 0x2456f847b04be 0x15443f9839705b2) (w 0x134c1bf81f10aa6 0x151c23280d10576 0x1ec1be83b3075e 0x7440eb8dd281a3)) (q (w 0xdf41d780d1000e 0x1a2203dc54700f6 0xca42fb85f31496 0xb3c3b440d187e2) (w 0xdf6330899c83af 0xebe03d85a90b56 0x1dca174c47b05d1 0x25221f1c009072e)))) (q (q (q (w 0xebe03d85a9075e 0x20e21f1c1f107c5 0x6ec42f833113aa 0x1d5c39e81b306ea) (w 0x24dc14e806d07a2 0xc433088131176 0x3c440944d3870a 0x179623480c48b67)) (q (w 0x1a4e3fb829f0f8d 0xf4c22885df0f9d 0x21322efc693164a 0x17942ef87d9036a) (w 0x1eb45738ad70f3a 0x16cc33987b10f5e 0xa2c0b284f30eb2 0x28f4777825f0dde))) (q (q (w 0x7640f682cd059e 0xd3c19484d30aaa 0xc0432d85f30122 0x4c423e8013060a) (w 0xba41f187930586 0x16b42be82bb0a8e 0x16a400685af0b56 0xee403d856d0742)) (q (w 0x20020b2c3af0766 0x31d41e944d38382 0x1a4e22880670bbf 0x1a4c3fb8b250bbd) (w 0x204a269c4d308a2 0xe2269c4d30382 0x34432d45df81fe 0x1e4c098847d0602)))))) (q (q (q (q (q (w 0x7642aa87fd0bbe 0x1ec41c28ae7045a 0x19c14e86730656 0x1f643f487cf0f8e) (w 0xaec2a3809309a6 0x16bc2d585ad0afa 0x342b683b90742 0x3dba049c07b0b52)) (q (w 0x56c3448a4b03da 0x3dc37783010cb6 0xaec2a3813108fa 0x3bbc19040d1801a) (w 0xc820adc09d07e2 0xd0c20d815b18ee 0xe5c07f82d90aaa 0x274068837f03e2))) (q (q (w 0x3415d85470126 0xfc41dc807b0ada 0x346330847e8127 0x594049807b0b56) (w 0x37f42aa4093875e 0x2f6c610803502b7 0x151c1618b7703e2 0x15b42d4800d0576)) (q (w 0xf34664439780f6 0x11fc33987af15ae 0x1b641a185450882 0xf340c2834c879b) (w 0x135c26584d1097e 0xd432d82d90d06 0x2b7c23d83850062 0x151c0f880090aaa)))) (q (q (q (w 0x16a42d6857d0576 0xecc03d83a10b56 0x15521a6c1650126 0xe6c23e87bd03ae) (w 0xaec2a3834d0f26 0xe5c1dc807b0b5a 0x3420ebc1650126 0x3fc068434d81ee)) (q (w 0xb641a6837f072f 0x24c0eb854d1bfa 0x16a400685ab0576 0x24e0b283b900f6) (w 0x29cc18282c30f25 0x7743a2838e82cb 0x2114637802304c6 0x1cf45738ad706ea))) (q (q (w 0xcac33987b10f5e 0x4c4180834f053a 0xd6a0ebc2bb058e 0x1d0437284c107c6) (w 0x31bc1c784490886 0xcac33987af15ae 0x5c47f85470a96 0x200c4a581d706fe)) (q (w 0x59404988ad124e 0xee41d98645075e 0x16b42be854b0912 0xe8400685af0b56) (w 0x1d1a049c07b0ada 0x31bc011838f07e6 0x2b9c4dc8ad7108a 0x19cc3d887a70f5e))))) (q (q (q (q (w 0xe84401829d0656 0xbf20b2c93d11fe 0x5945398305119e 0x152c45689271296) (w 0x16ac2d6857d0576 0x24c03d856d0b5e 0xc147c18b7682cb 0x1c0a0ebc2bb14e6)) (q (w 0x292c3448a470032 0xca400682bb163a 0x308401a87c083bb 0x3341bf81f101fe) (w 0xfdc68a865b03ba 0xbe45c882fd077a 0x75c2d682bb0a8e 0x24c03d800d0ada))) (q (q (w 0x25401880e283bb 0x2be46fe82910aaa 0xe5c16c80d1068e 0xfb4006837f03e2) (w 0x1541de842d0872 0xb341a3815a81c7 0x98e2d585b282b7 0x38c09682c38cc2)) (q (w 0x16b415d854705de 0x75c2b485af0b56 0x1ec2d4800d0ada 0x38e0b281dd0126) (w 0x34407b815b05b1 0x2c1de83ed0736 0x2f43f4415b800a 0x1d3c0e0826f04f2)))) (q (q (q (w 0x16ac40981b310be 0x1ec006856d03ae 0x56428981a0869b 0x12c330834c872f) (w 0x34407f837f00a2 0x24c0b281dd02b6 0x16b42d5856d03ae 0x16a400685470576)) (q (w 0xcac494434d80f6 0xebe457880512ba 0x204c0d988a910bd 0xebc00c86610d12) (w 0xfc4240865b0652 0xd342aa83850736 0x38c18083a101fe 0x5940ee815b01a2))) (q (q (w 0x342b681d70126 0x16b42d485ab0b5e 0x24e2a382bb00f6 0xd0c77786610b65) (w 0x16ac068809305b2 0xc040b2800d03ae 0xaec03d856d01c6 0x7b477782c28127)) (q (w 0x59407183010126 0x342b681d70576 0xdf44a4409380f6 0x16ac2d4809301a3) (w 0xd1416c409380f6 0x84c46a40e383da 0x3415d825f0402 0x6ec3e4415b8126)))))))) (q (q (q (q (q (w 0x1a145c341658382 0x77632e886083af 0x20aa100c1ed1c05 0x6cc40c42c38376) (w 0xdf60938bcc869b 0x1eca1d7c6611291 0xaec539830506fa 0xcf41a1815a8773)) (q (w 0x2c7448c8ea2879b 0x3d41dc43f38576 0x130633088ac8887 0x1b442681371251) (w 0x1c3c08281450366 0x1eca265c6730f62 0x3a8a268c0f701fe 0x110e1dc88c70886))) (q (q (w 0x231422144d3860a 0x1ec2d58a73060a 0x7b43288ba88887 0xf340aa82d901b2) (w 0x11fc131800d0576 0x1ec2d58bb50886 0x85c3a785b281b3 0x110c0f881ed0f66)) (q (w 0x11fa131c07b0b56 0x36413182d9079a 0x16ac5da84430576 0x6542ed40d980f6) (w 0x1fa44b680970f16 0x4dc79481c1038a 0x186436c81b310be 0x15ec23f8af90c36)))) (q (q (q (w 0x151c54f82d905e2 0x16a4049800d0576 0x16ac5da84431026 0x3c20cac0d900f6) (w 0x3640ca81f11e52 0x16ac5da84431026 0xc42aa40d980f6 0x13431580bf0bc6)) (q (w 0x15ec2688601008e 0x7e422081d91072 0x90426f81bb0fd2 0x1d4c3ce829f15a6) (w 0x4140a2870b165e 0x1b44ce829d0a8e 0x65606d89371176 0xfb4061839b0f71))) (q (q (w 0x1d3c3118d090136 0x85c054857b1152 0x20e481180ff09a2 0x6cc0dd87e910be) (w 0x204c06c81950382 0xaec2a38bb50886 0x16ac2d485ad0afa 0x366049807b0b5e)) (q (w 0x188c2fa83ed0805 0x25b4454874f09e2 0xd1c0d981c510be 0x15ec15d8301051a) (w 0x3fc2688263042e 0x6ec42f8839025e 0x16a404985470366 0x204c06c801912ba))))) (q (q (q (q (w 0x16b42d5894b0886 0x11f4131419580f6 0xcfc34082d90cb6 0x151c0ca80e302b6) (w 0x252c00c895d0576 0x65603d85ab01b2 0x25740ca813701e1 0x252c22180191026)) (q (w 0x3c606c807b0b56 0x65610982f11e1d 0x15542fa8a1f04bd 0x134401a82ef02c6) (w 0x186c54a82d905a6 0x7c41f181950af6 0xba409c81370f66 0x24c00682bb0a8e))) (q (q (w 0x6408d403581b2 0x1c3c08284cb028a 0x201208dc6730f62 0x1e520cac8030032) (w 0x20ac14e8845068e 0x64072895b1252 0x13c41f2424181b6 0x20a449f8133068e)) (q (w 0x6ec0e287db109e 0x249c4a4829f0366 0xaec08d80db0482 0x1ebc56b87b115ce) (w 0x65433987ad0f3a 0x22b400c88ae8237 0xd408dc11b0483 0x16a42d6857d0772)))) (q (q (w 0x36403d85af0b56 0x47408d403581e2 0x16b42be80350262 0x1ec2d785ab0b52) (w 0x134c01ac0f101b2 0xd1471182008237 0x14ec28a815b0026 0x196c25084bf0d02)) (w 0x46c25e82e908fa 0x16b42d58093006a 0x151c15d80d900f6 0x403))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,465560778405296640293640415946263891214352),(4,119860593524869),(6,163),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16979255381),(14,125354527105048),(15,136901479833684),(16,933476915841682148304714448951),(24,13423386765),(26,1040457420286369943),(29,115461566394155387459608638),(30,76472970819332340091953300),(31,114912321380484),(32,631425893486010170042979098786),(33,104465954168995),(43,71939646596776408280121521),(46,6235476935654773530676),(51,900803498021822473),(52,76473081297118850762317849),(55,594281345004146902877802709192),(56,626453277218428258123119820824),(61,1044962122512392373),(66,77380587498728999716487330),(68,42706601690908675433420501925219287188),(71,4706014259679983407852216439144582),(73,1040457421360128181),(74,131953274978448),(81,65894058146376852752597022),(82,9408852910117267636248),(89,631419546256306113692793381026),(92,68010157743384189075587206),(93,131402243891334),(100,1080990367828877417),(101,9187505470033550278729),(103,9445872513899808006341),(104,16644964464),(107,14363025563),(108,1135034115059802293),(110,1139537711398584407),(111,13208945173718607781929),(112,125359358738485),(113,9335083925129450070164),(117,75566055071188231870718099),(118,76774980719650129266786446),(119,633902378470253114877692625053),(120,1040457420286369912),(121,55616823417928518548480145),(124,4685981958109129048105),(129,623994323909329235072704127109),(131,1040432130579177619),(132,1080990367829262441),(135,2150098843603716468584700197396484),(136,9187518980837935972488),(141,1040457420286369945),(144,9335079424828760301736),(151,968373436358566035),(160,936857034120347781),(161,633901773859769369270167175336),(165,819741999438700567),(169,77078356169959117942071416),(173,69823915529300741966889110),(174,9408979025202968649887),(178,10470162457),(179,12101960436988187844616),(183,10603888665),(191,8154397711225463095432),(192,1008928926440464542),(197,9187550532977523703905),(200,557121078272726585324201902213),(202,139102583455768),(205,4685981958111276752969),(206,4685981958108994789424),(207,1148554809681158351),(213,7895918115861831000198),(215,1474681),(216,8523220020303303614548),(220,7564070381166923972743),(229,8265145769249180598430),(230,101167352012950),(231,1148554810352271544),(235,631425288654138442612059979938),(237,9372026958370261155984),(238,138549069291550),(249,810742502202318980),(250,5172640921855136240223457207820450),(251,1026919682631049348),(254,2292169806059954773563903186337800),(256,1040457420286369939),(257,3800421132487614603295),(268,819750800968704134),(269,1035941177416278159),(270,1035923583082487942),(271,1035927981732978822),(274,7674561686727914750087),(279,77380661380303426583543967),(280,16643686453),(281,9445881522749269713084),(282,8191340761509711290518),(283,4685936918815998140441),(284,206716306792489),(286,124826276857169123924959305),(287,8523224525002106986646),(288,139102583586856),(294,307041168527758110209454997532),(296,1335320),(298,106390158108042179981795401),(300,8191286718314182787217),(301,77078356174462170967818414),(302,8301967182756440096913),(303,102266259734690),(306,1139534415615606868),(309,105016045478050),(313,1004404982089474194),(320,1148555357825917087),(331,13577375657532561621039),(335,4103783616181501405210665080128691321323200529),(344,67103315980377507874783391),(347,1031423831812808851),(348,4058747622507218919465),(353,117658213859353),(354,75262642718388286111776792),(360,75264524430412744175681672),(368,10470228065),(370,15033073689),(372,1139534965237276850),(377,10201235485),(378,8191322751510859112615),(397,1396149423549374502),(398,77078356138428422857965727),(400,66498963570875804693971084),(405,4464440867097980248089),(406,1153061707239088283),(409,1139537711398125655),(411,9187518997881305768086),(413,136354743648341),(416,616563963369094323335022846103),(422,86871887806489),(424,631424381885793091214239760504),(428,1720444884026351671),(429,16912425044),(432,62569327535384848277577864),(437,13577312604388730732585),(443,123155772080159),(444,1139511872942481555),(445,70126220757662197494333593),(446,8523224525002509590663),(447,896305396087570564),(448,65894242622850078675615876),(449,124804368744580),(451,31435871762645741338148902),(452,99135754586083817758990406),(453,9408961004756541432034),(454,1139534415614607388),(455,11953940565911451246596),(459,8302021208909404094606),(460,123155772080153),(461,112163609419908),(462,1148557009912176828),(463,125358017388676),(465,574474000446768720772995268740),(467,77077544328550300773507217),(468,69823804974946434722029711),(469,3800421132487614603289),(471,16107118704),(477,1035945575865450695),(478,963883583378350214),(479,1035942826683719814),(480,1035937878813892742),(481,4706091014078297540169694620868744),(483,1819512527667970077),(484,1049431629024125013),(485,15495837029652341907482),(487,1491011),(491,77078356093389130666623135),(495,136901278269492),(497,76473007717344430653874309),(498,544750442665860970481552769108),(499,1441214007326769193),(500,693306874489584320478529634324),(501,15053020595190753755202),(503,923326993851793540),(505,6789226077373598974100),(506,932334193106534532),(508,855784546662424726),(509,986377388634980484),(510,227054990057503),(511,1148557008704381135),(514,631425893485978639896442847391),(515,136904297840712),(517,123703111876680),(520,8523251546600273862791),(526,9445872513900143747292),(528,9335083938325132976273),(529,139103254085719),(530,1860056470931300383),(531,15237582624165011775561),(532,1139537714687090857),(533,56826302738944549536694356),(537,932341889620869256),(546,1148550411634647206),(547,711652309847171095),(549,6678428501746964791380),(551,9445746397716005118097),(553,9150598493085333971064),(554,77380587521269540861190228),(555,12618144956902162227225),(556,3854113441943198152676959230550089),(562,8560329705974398378119),(563,1080989268317118505),(565,8892253978219175354504),(566,9445872508951536099516),(571,1860056472676524094),(575,136349912072312),(576,119861130453138),(577,10920981455021548027940),(578,633900564528076347923328893142),(579,3800421132487614603286),(582,77380661420846272550281435),(584,125354526933089),(585,1139543212379906212),(587,194072325898302),(591,122608969900183),(608,11275280424),(609,1153058409173917865),(610,108202661339699891323461673),(615,633901471333153050184327495884),(616,99516339626118),(618,74959046177398833338679416),(620,9408852908469007302810),(622,136354744500320),(623,89464347903039054343864345),(624,8892407117650882560162),(625,77380661380295180246335647),(626,633901773933556344464017268898),(636,138553499295900),(638,62871669684270893469147278),(640,77380587629366377950445736),(641,732933046185504256289761730596),(643,5192923329041305246853457356537940),(644,633901773564612456891291181140),(646,633901773896608808174005895252),(664,5132024103121443067320130847703172),(676,15436906723),(685,9335137999113988718676),(686,8892168410377017901201),(688,9408884439714383716527),(689,4685968447862754230310),(690,24764162152),(691,1022571721747150195295640870967),(695,15033409632),(696,131404995559591),(714,614090803742620131170341683364),(715,10469670943),(722,572023680109625399),(723,1144045709810942134),(729,136350046290040),(731,14647106643980540108804),(743,77380587593326032367927453),(747,125354929758238),(748,1860056470931300377),(749,633900261816965561004399460497),(750,108202919607636518030991401),(752,1040435979809628329),(754,8301958167859664371848),(755,70126220951324128565051463),(757,1085494519158907076),(758,136350045741086),(765,1080994217999302828),(766,1135039063399170220),(767,8191322758108935544991),(770,111225344837137533896097839),(771,38387564205347329960124464),(772,10470162529),(778,6678482549341814923397),(783,1144046262788341934),(784,1080995317645164718),(785,1144046262788145326),(786,77380624486820780614983845),(788,10604380185),(790,1135030266232406171),(793,633902378470289132129839653026),(797,138555109113941),(798,6789226077373397647508),(799,9408961000904961892502),(801,13577312605488510992425),(802,876630),(828,15033073693),(836,1144052860663316666),(838,6789163013784072274053),(854,9482761497890326970464),(855,111225344864155832655675433),(856,1148554810351878313),(859,71939646596776408078729384),(860,16644022392),(880,21761550277852453192908804),(881,67708037108554362927185950),(883,1787965337157812228),(884,9408839379524156366998),(885,1823994134176776196),(886,1842008532686258180),(888,77078356133924276428005582),(889,572010484828921878),(890,125358687567957),(891,34155733401264832295256072),(892,3547447),(893,227057674412070),(894,51081285320315832667643977),(895,38387564200843729929707537),(896,1044962121505898659),(897,117658214400086),(898,9482775003198496850098),(900,3449113),(902,9335137994713458876569),(904,10469670937),(908,3449129),(909,14362001461),(911,1335417),(912,9445746396616157954207),(913,1080994217999442092),(914,2031741),(915,2548009),(916,16912769145),(917,231451358846998),(920,628946081741717063397290975305),(921,2031844),(922,4686017987458655248425),(925,1139530566855147724),(926,3547457),(927,8302016732800855711828),(929,3252549),(932,99136086636478846428848196),(933,9408884439714182652111),(936,3023177),(937,3481929),(938,1148557008301646014),(940,76473708756679523212951740),(941,14610298737421724516418),(942,1148557009174143191),(943,1121527164602982598),(944,136349911810145),(945,1148550411634647175),(946,76473819441644812828483746),(947,1121499673590669476),(949,139100435439670),(950,139102583701558),(951,77380587521267887567216724),(952,9408979025202297249945),(954,1148557009375502524),(955,80273342496852),(957,9335137994716411764893),(958,10603995220),(959,1121523316177797284),(960,76776087826070366389534904),(961,3514721),(962,77078356178946526322860180),(963,8560329682882506645654),(964,77077212323189069018554518),(965,9150598491985956544632),(966,549710363957796167558068674705),(968,9445881515601102094555),(969,118207298977924),(971,963850593599782998),(974,3481969),(975,569509848836932697064733999257),(976,9408807866973765755030),(978,76775645027646455489872070),(980,3449209),(981,6936754980772325261457),(985,9798992004),(986,684627416702812184),(987,1008886589873487968),(989,8301967165713808564359),(993,136347495620693),(998,657604719426961424),(1000,16643981399),(1001,69824827285535),(1002,1126026915805282482),(1003,55315034761450421757214855),(1009,824258248953766023),(1010,1148557008301383839),(1011,7896030706402270937174),(1017,8560320698774136848533),(1020,5152326320672602172008432993231014),(1023,4169450589554852831249),(1031,7895967656007152246870),(1037,100065759469622),(1039,7674750845609181282439),(1040,9371959419221404950654),(1041,70126220762169645747806343),(1042,68009752131199995640766599),(1043,1144046262788145325),(1047,70126220951332925597876375),(1050,846763051743076492),(1055,995397782834733202),(1059,68009641230048174714011781),(1060,1139547611097530552),(1061,711649014467035166),(1069,69521425837986203972133014),(1074,314470926191642825358326612009),(1075,124259176767643),(1076,9335178538108174434461),(1077,8191340761509711290510),(1078,1148554809748234424),(1079,77077913371533560258347208),(1080,636377351706831180215142916232),(1081,1697914241036107814),(1082,68915560935102388437680265),(1083,6678482547142590365841),(1084,631424986754742959875395149978),(1085,5172588922931659683374112156459170),(1087,4848070369274782622717381442863238),(1089,136901277950004),(1091,1148554810352263394),(1092,16644292638),(1093,16644472884),(1094,1148557009375387855),(1095,1116994424628510761),(1096,1117012568181407864),(1097,572010484828921881),(1098,7674561691126296838279),(1099,5132068668962635871980456785469597),(1101,1148554810352263352),(1103,112163609419941),(1104,8191322747111201685639),(1105,25703686248),(1107,1148557009375469775),(1108,9408663734191356371094),(1109,7674741838409926541447),(1114,207266465112086),(1115,631418941572030871145016451222),(1116,9445881522747390787746),(1119,860284847150874779),(1120,1144046262788145343),(1121,136350046027873),(1125,9298280511169976664088),(1126,1017933924859789459),(1128,16913465468),(1136,170430141227039),(1149,846777347407683732),(1152,440756830163169145189180882972),(1154,623994626029900987564490457236),(1155,69822882502617717389164677),(1156,1148541615004549255),(1157,119860593524820),(1159,77075699505508196780597405),(1161,631422264494694302494345109649),(1163,815235655193903188),(1164,77075810226508334890238102),(1166,1116972980930379896),(1168,1867897),(1169,8523364128893101547655),(1187,45943830283361617287807000),(1196,67704494910301063121977368),(1210,549700692145365843257385468049),(1217,9335137994716411928752),(1223,1139511323186667673),(1229,49187358565167906820731697376048496644),(1236,1540287703718486089),(1237,828761848849604741),(1238,855785096552554646),(1239,6936804533563372576901),(1240,779213455781740692),(1241,77380661434346623051677854),(1244,3383639),(1247,3383607),(1249,1071984270166614182),(1250,1720444884228038718),(1252,9150598490336890331256),(1254,51682885427231),(1255,1148557009039925468),(1256,815249950523097250),(1257,3383679),(1258,6936791010669057171596),(1259,689133764974641182),(1261,572008835561537558),(1262,8560320698774472663204),(1263,1148557009912430812),(1266,1067421288924741716),(1267,136899466002504),(1268,84120693276744),(1269,65976335400984),(1271,76473118411300978417803400),(1272,633901773084934034738583503005),(1273,65977140707352),(1279,76774980719648479999344782),(1281,84119082664008),(1284,9408668240540568117398),(1287,8560329705973257527465),(1289,1153061709319864508),(1290,626473526762809314453939830934),(1291,210015244501047),(1294,1148557008301686972),(1299,202868419051582),(1301,9445872508951536042172),(1302,1153060608666992819),(1303,262470492037476332793191841836),(1305,846777897163399315),(1306,631407152995754114171500994708),(1307,59848580340445931772117127),(1308,9445872513898734067869),(1309,689132662241525788),(1310,105015844151461),(1311,9445872508949925167261),(1312,110511187230806),(1313,84120693293128),(1314,8781695141206178586793),(1317,1148522920622260386),(1318,1148557009912398008),(1319,1153058409375244457),(1321,3383655),(1322,77380587593335931865440464),(1324,138550545711189),(1326,8523301086745796616327),(1327,9445872513899069612189),(1328,689133764974657566),(1329,101166009729078),(1331,8117553784115361456276),(1332,1474685),(1334,1121498017678393368),(1336,170432825581606),(1337,1031424932129742981),(1338,628941247698974383220349649038),(1340,9334881264245931221125),(1341,10604445793),(1344,3449175),(1346,824258248752439446),(1347,3449161),(1348,1153061709319880926),(1350,572008833883758630),(1352,76171182117838041390874820),(1354,1139514621721690274),(1355,1153058409375260853),(1358,227052842434582),(1359,828762948898160788),(1361,138548666343448),(1362,16912678936),(1366,125354526810136),(1368,1139531116677685405),(1369,1139514621251829917),(1370,9335097462319832735945),(1371,77380661434346622716108958),(1372,9335097462319832735908),(1373,7674768858908179153032),(1374,1126024165750956215),(1376,3514711),(1377,10201571352),(1383,15033172021),(1384,1148555905367113890),(1385,89464347903039054343880729),(1386,5192923331761462132468469508546741),(1387,3514697),(1389,257515709381291302889053274120),(1391,1017933926738911410),(1392,824258248953725061),(1393,8301958157414907936913),(1394,846777897297813668),(1395,3547433),(1397,99136086609449551411879944),(1400,1121496924677243028),(1401,1144046262788145329),(1404,851279847053607069),(1405,138553766936661),(1406,59847953106111429574983815),(1408,1157562001888608368),(1412,57732997103667068974366868),(1417,1085497268072390820),(1421,1121499673590669445),(1422,828761849185280148),(1427,1121500773102297238),(1428,9335097462319832473764),(1430,136903627538528),(1432,89464679944432381115809817),(1434,1396163716931960863),(1440,9445872477612233072813),(1442,15301845076),(1446,7674638263315883761806),(1447,8892267487367984693388),(1448,16912449589),(1449,77380587539285585618550941),(1451,12214837302),(1452,7674534665130284777605),(1453,138548935098465),(1455,9445872508950931800237),(1457,828746454007996425),(1458,6494042135699504857224),(1460,9334881263145278742681),(1461,10469777492),(1462,136899466018900),(1463,1148531716178305178),(1464,8892267488468435869832),(1466,314470926191642825358326612016),(1467,60150848751903525773131908),(1469,1121528813870391480),(1471,139650795937950),(1472,1121523316177813670),(1473,963857191877664901),(1474,8117414164280441471121),(1476,711616575517696023),(1477,8412562077158187901096),(1481,1144046262788087982),(1484,16913301625),(1485,71633024271780577488011302),(1488,71937838568131166416920721),(1490,8523251547150365376687),(1491,4464580488032411901977),(1494,846777897163235461),(1496,626464157218722869561510830228),(1497,16912449657),(1498,2064505),(1499,9445872513900143747260),(1500,1080990362929848404),(1501,1044962122310688903),(1503,1022420481855627428),(1506,1067447680156934276),(1507,1085494519158849702),(1510,8523224525002509566087),(1515,628948804001783746175322800278),(1516,1135011021691650204),(1517,8449437547608159715461),(1518,1076461478293684399),(1520,828762948898250902),(1521,76167972019532010070442038),(1523,1148555356684542047),(1524,131951059410985),(1526,77075810226509984157679766),(1527,13208332683068834390054),(1528,69824827088918),(1529,1080961229026295973),(1531,8855121781692070961176),(1533,633902378470018916152197423266),(1534,792725353370058887),(1535,85772108734599),(1536,1121500773102297223),(1539,1008928926910218396),(1540,77380661380303427791585442),(1541,1080973869852729385),(1542,1148518522441425049),(1543,9297978755151536250903),(1544,1130533264211607716),(1547,125355601207437),(1548,15302295673),(1549,455617249381100916695742120071),(1550,532369834232725859626782916743),(1551,860283745827127432),(1552,846777897163571333),(1554,564567155771016743521914953876),(1555,1085494517682479270),(1559,8523224525002509721750),(1560,13208364209916567019561),(1562,1139540462862303411),(1564,1139547611097522360),(1567,1148557009375518910),(1568,1080995314088083621),(1570,1026918033095172228),(1572,175933739221052),(1575,9150589481488032718968),(1576,13577312605488242360361),(1578,136354743689336),(1580,6383334645262242160775),(1582,16913301588),(1583,74960337607122626161082516),(1584,1148557009375576286),(1585,9445881522747390484639),(1586,1148557009375445182),(1587,1139542110049312935),(1588,9408979025201223557279),(1592,108312969494662),(1593,631425591586668718407550746814),(1596,9335137996365679403184),(1598,77078356138419626764943519),(1599,8892262985418564313228),(1600,1148557009375428796),(1602,1148557009375109293),(1603,981902380337037398),(1604,1148548762098712766),(1605,77078356138423475190014114),(1606,16643981413),(1608,9335169515514481582200),(1609,1139540462862303419),(1610,8302030215556687446044),(1611,8781690634858913194150),(1615,9445872508951535780027),(1618,138553766740053),(1619,633901773896662832675353378978),(1623,9408961006405741690977),(1627,207262103035942),(1630,1004420922860011550),(1631,1035923583082487951),(1633,1148557009912430780),(1634,1148557009912316094),(1635,16107044965),(1637,70126220933327874010955926),(1638,564557484106178380711255556244),(1639,8892267488467496321164),(1641,15302311990),(1643,16912449637),(1645,70126220951332925597876358),(1646,10604224542),(1648,4685981958661636284457),(1649,77380661420845722727334094),(1650,77380661434356521609445582),(1651,76473745654667421699965096),(1652,15301845092),(1656,17047519358),(1657,5192928280801425499380662037373073),(1658,8117490733720443977873),(1659,8892267488468435869836),(1663,14362124374),(1666,7895918079571503816727),(1668,1144046262788169902),(1669,170427993546777),(1671,1148557009375060127),(1672,936845489248256133),(1673,9335137992517053178015),(1675,1013431426018943123),(1676,6752310067929776644246),(1678,1860043277261791305),(1679,139648178307169),(1680,1044962122512015495),(1682,68915560935102388437680260),(1683,7674638263315883761800),(1685,8892375604550803300525),(1687,1153058409979633848),(1690,1153058409979617464),(1691,1148554810352246968),(1692,6789108968389319204997),(1693,1121526065091354820),(1694,6457112614357020278920),(1696,8892371076208741654664),(1697,1139547611097505976),(1699,69520245219352135872135336),(1700,1121527164602982497),(1701,1153058409308528824),(1702,1008927827197288604),(1703,633902377326298265033976938658),(1704,227054990180374),(1705,136349911810073),(1706,1035925232349929606),(1707,31435871731116695655464968),(1708,8191210144476133769351),(1710,8449437548707872874653),(1711,8449437547608159789189),(1713,636377653938286083873711759529),(1714,1540278906014588953),(1717,8523328117690751852689),(1720,170434436251703),(1721,89464975227449398050234376),(1722,71335183677961894102401192),(1726,13577871053491303743536),(1727,9335137994716412084412),(1728,3800421132488084480022),(1729,1085497268072390852),(1730,9445881516150320652447),(1731,9445881505701805940886),(1733,9408924968812025708689),(1735,1396163717401862163),(1741,8449455562006065258644),(1742,9445881521099398504670),(1745,9445881516150522241214),(1746,1040457421293019305),(1747,9445881514501254660255),(1749,1697904892972556313),(1750,10604380257),(1751,76473265944715673285705885),(1752,206716307120201),(1755,981897982155882520),(1758,6789163011584847675537),(1759,8191286701271551254663),(1760,1148557008301441183),(1762,210015244632119),(1764,9335097462319832539309),(1767,8523395679382683246727),(1768,9335137996365948010660),(1772,257517825001475639486164705288),(1773,761166618121920597),(1775,1860034479021023257),(1776,1153058409173942441),(1778,8191210140077684539527),(1781,136349106503705),(1782,8191322758109539254407),(1783,923346238124040346),(1784,626467786025566774630070681732),(1785,77380144857966262831538351),(1786,1148557009174143198),(1788,1441221703773904944),(1794,131957436235919),(1796,1153058409375260841),(1798,1153060607526084765),(1803,1013429776952729733),(1805,8523251547150365376681),(1807,69824827088921),(1809,1153060606586691772),(1811,121509458256037),(1814,1121528813467394217),(1816,75264081708555524902273188),(1817,84628017435285879810891796),(1822,1540287703248609302),(1823,1396163716931960851),(1828,9335178530961348853917),(1829,9408852905719624155286),(1830,9445818456959444689053),(1831,6789217066326523355284),(1832,77078245444448234050519202),(1836,136894969708568),(1837,1157562001754292308),(1838,1139547611097129129),(1839,71939646596753318401589398),(1840,111225344864159682557190192),(1844,5192928284427870655595506031591448),(1846,8560118009301034123397),(1848,1067474069576982676),(1849,824258249356419222),(1850,846777347407683748),(1851,6936804533563708219540),(1852,119687567288493311217205314),(1853,54709649410832983379918876),(1854,77078356138405333248000157),(1856,8818584112558756847766),(1858,111225861386504545709457449),(1859,1135026966690889852),(1861,963883583378350217),(1862,1035947774888738918),(1863,89464348029142593159110664),(1864,1071984270166999175),(1865,631424986754742959875395149974),(1867,11474343214599618478088),(1868,1396172513494884393),(1870,101167217795220),(1872,69823804916390844010201257),(1873,9371774752393350267028),(1874,77380587633858429484122274),(1876,1860034478551121945),(1880,999908531435200647),(1881,72543223797123918272233608),(1882,1148522919883980959),(1883,38387564205347329960124424),(1884,117661167190113),(1890,1121520016099434630),(1891,125359359197269),(1893,1540278906215915527),(1894,5192928284427612446227116366004372),(1895,1697926885419704361),(1896,9445872513899338244253),(1898,1540287703248461831),(1902,77380661294707545201696918),(1905,1040457421158785193),(1906,83572547641368),(1907,9335178533710396661980),(1908,1085469776657326242),(1909,626464157218677831915835392145),(1910,1031427681043259561),(1911,860288145685758111),(1915,1153058409308160169),(1917,6678405983748827086872),(1918,6678482547141717557264),(1919,125354929463326),(1920,8523301086745326813319),(1922,74959267587872811111186552),(1923,123155503644701),(1926,6789163014883583885447),(1928,8264965591174996852832),(1930,70126147164357731277897860),(1932,55617266207344130883035289),(1933,824244503850426503),(1935,549700692219197857197899096214),(1940,9150409306713055330424),(1942,76775645027646455489609894),(1944,5213203265182361028333447765467305),(1945,5111761501465224958596606862622853),(1946,42372976196676532995588376372647837832),(1949,55314223014629288371585052),(1957,4685981958111478079561),(1959,123155772538976),(1960,123156577845288),(1961,138550679609398),(1962,138553498271829),(1963,125359358738517),(1966,636377351706840189065007374505),(1971,623994323909329235074046558340),(1979,636378257774015576790543966358),(1982,75566387153120553030008978),(1983,53332152868895),(1991,1121496369216421942),(1993,9335169517714511872120),(1994,9445881522747994398879),(2003,4848067889464883355353859535077400),(2006,99135754568056224505733137),(2010,1153061709319626942),(2014,139648446742625),(2017,633902378470199082677146239135),(2018,1121523316176773159),(2022,31133049917330841174982676),(2029,6862963503626974257287),(2033,8560320698774204096645),(2048,5030582337589516297595148469174392),(2055,77380144848956864553672879),(2057,1139540462795194525),(2058,4848070369274782622717381442863237),(2059,38387195238940657974698025),(2060,1148557008301424797),(2061,9335174030110769086652),(2064,5132024103121443053809331965591684),(2065,8523220018653901873302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751470 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c2bd88c10601 0x12f417483e30f66 0x16ac04980350236 0x36403d85ad0b52) (w 0x98e10085470576 0xee635586431341 0xf3634f853f0d45 0xf342f183b90981)) (q (w 0x186c1808a95069e 0x3415d86010ad6 0x1e9c4e984a10ca2 0x145433987ad0f3a) (w 0xd408d84bd04c6 0x16b42d485ab01b2 0x1ec2d7857d0126 0x2fa411543b981e2))) (q (q (w 0x1174060440380ce 0x7043e74443815e 0x58c22184030fee 0x13440168027065e) (w 0xb64176815b0566 0xf340f88c210bea 0x84c10b8a950f66 0x2b9c1dc857b03f2)) (q (w 0x128432886730f62 0x12f4174800d0a2a 0x24c07880350236 0x16b42d485ab0b5e) (w 0xaec06c807b0afa 0x12fc13182010a8e 0x1ec2d685ab0236 0xf8c08080e2805b)))) (q (q (q (w 0xffc3648a5f1496 0xb433e84bf0eaa 0x46c25e82e90402 0x16b42d5800d01b2) (w 0xb62a382bb00f6 0x252c01ac7c312b9 0x252c00c895c80f7 0x107c20c8d3a8127)) (q (w 0x2bac3a886ae81b3 0x2004408806717ee 0x19c62080c080cf 0x1a22033c6010fee) (w 0x242a078cb9304ae 0xe341a38d13147e 0x213c0dd876f1052 0x37436a80191c3e))) (q (q (w 0x156c34e411b827e 0xffc35d82650a22 0x142408d894f0cfa 0x1b5400c813f01ba) (w 0xfb41f8852e8237 0x360c713849282b7 0x82457c41638bd2 0x1fcc6cd89050aea)) (q (w 0x16d4187854703ce 0x26bc786842a8403 0x1eca131c30f01f6 0xb6c0f882d5057e) (w 0xf360ab81a48773 0xf021f1c6610f85 0x4ac3f343c180aa 0x106600684e48807))))) (q (q (q (q (w 0x1e2220fc6c50c65 0x117439f442b8a5a 0x134e00288468997 0x3b720ebc64f03ad) (w 0x16fc02044e5801a 0x8f62c4823c8083 0xfca284c67d0f09 0x16246ab43f39d3a)) (q (w 0xfa609f83e88a2b 0xf8a14fc221053d 0xe442f5455b8ce2 0x15d413e86b68723) (w 0x1a0c24645698c8e 0x144c2a2448d8d9e 0x292c604456b89d2 0x15ee0068a4a8adb))) (q (q (w 0x5542d6c0090f65 0x79c78a45b582b2 0x92a2efc5471dc6 0x8042a8802b0c6e) (w 0x151c77181e70bbe 0x163c4564201861e 0x93c5ec45eb9286 0x18de00c89408c67)) (q (w 0xd1c0c6464392a6 0x2c048464789e2 0x2740dc4689800a 0x1a4e33389268373) (w 0x7c40f3803f0ad1 0x360c58985470ae6 0x3a40a2403f8b52 0x1994475406180c2)))) (q (q (q (w 0x15a62398cce81d3 0x187a354c0191285 0xed40d3843f051a 0x25c323461f826a) (w 0x1abe09787b309a2 0x1294372c6a912a9 0x1c2e33089428ddf 0xf42377c6ef130e)) (q (w 0x8d21c7c3d3071e 0x335c4be42358a4a 0xf0c1858e1a87a7 0x4f60028b83027a) (w 0x2052387c5891bb5 0x2654387473f8966 0x177c52c47419272 0x164c4be85470206))) (q (q (w 0x1d044c485b91bb6 0x24e445e89950c4e 0x1d064af894d095e 0x160c4be84c314b1) (w 0x26246ed8939129a 0x1d044cf86ad16f6 0x14cc4ca894d095e 0x36023a0c95f117a)) (q (w 0x12943a0474586aa 0xc445a888da8e83 0x21823a0c8bd0e82 0x1d1e27f851f139a) (w 0x30a3a7c59b1d1d 0x6340cc83311892 0x11a404e8ae309de 0x6ec74387eb1076)))))) (q (q (q (q (q (w 0x144c28e80db0382 0x1cdc38388611c66 0x12cc40a8ddf0366 0x1d043a389a706aa) (w 0x3b2c03086ec8e8f 0x26e438483eb1b1e 0x1cdc39c850b137e 0x3adc4a6837513b6)) (q (w 0x151435685a1053a 0x1d1c299891f132a 0x1b41aa81130802 0x7043f540618e82) (w 0x18603083eb88d2 0x106c4a68d3b15f5 0x1d041d58989082a 0x1b341f585448803))) (q (q (w 0x10043a38061134e 0x34844be4061902a 0x634268866b044a 0x20ec33a809d129a) (w 0x7040dd85450fd6 0x1d1c0d983eb10c2 0x10043a083ab1312 0x12cc0308331102a)) (q (w 0x376400185e680c3 0xfae54883850736 0x2e04054821513fd 0xe843f58cdb105e) (w 0xb745608d650382 0xb8a200c5ab0a8e 0xd5435384010e5e 0x2bec0d988610226)))) (q (q (q (w 0x20544a683ab1312 0x1d1c3a082210966 0x179e30c8ad08803 0x267c03085a107d5) (w 0x16ac6a5886f062e 0x1b44c4819f0a8e 0x1d04110813f0756 0x1b341e282dd0912)) (q (w 0x19ac4be8401134e 0x162c67040618e7e 0x2cc439382e687d7 0x184252895e8803) (w 0x1864a684af1272 0x18f47778d5d17fd 0x2f8417e8861043a 0x2274082810d135a))) (q (q (w 0x43601682bb102a 0x6cc3f58ba110c1 0x2f74149829b03f2 0x76457c822d0452) (w 0x39457882d51076 0x1c1c38b814501b6 0x16440868e3d1372 0xaec1e9802d1312)) (q (w 0x88444e83df060e 0x24e4036806111ee 0x257c25988150e82 0x19bc030c94d094a) (w 0x43625780e5929a 0x1faa1e9c1c30fd5 0x43431d463d838e 0x19d625a88148c77))))) (q (q (q (q (w 0x25bc1f186ed838a 0x71440a47278c76 0x1cfe0168a588e6f 0x16843a0c7271271) (w 0x25bc6a4860b133e 0x1d1e1f188bd0c76 0x166c3a8c6ed1271 0x18ec4b7874712fa)) (q (w 0x25ba2cdc8bd07c6 0x1d023a3c63b038a 0x22f42cd89890b22 0x22f42c887508b37) (w 0x1d061f1863b12de 0x1d044c4873f12f9 0x37ba39fc66b11ee 0x6fc41d8af902ae))) (q (q (w 0x34ec58980370736 0x34ac31a84b504be 0x35242a38d2f0c1e 0xb743798c0f113a) (w 0x25bc44988150626 0x24e23a0c3e30c76 0x26242c88751896a 0xf8c44988150e82)) (q (w 0x296431d896f0afa 0x22f44cf866b12fa 0x1d5e39f859b134e 0x18ec4b788930ce9) (w 0x168449c89a707c6 0x22f42cd873f0eae 0xef402a8a748b37 0x2e4c21b83a9051a)))) (q (q (q (w 0xfb40018f668753 0x19d62a387a519b6 0x336a39fc79918a1 0x1d0457d4757877a) (w 0x2964189889b134e 0x1d064c483e30b62 0x18ec4b788931601 0x133a3b4c62707c6)) (q (w 0x182c2a38cf30302 0x11c44d38887195e 0x1fac3b484b91126 0x16c43a088150386) (w 0x18ec4b78489113a 0x2bea0c0c3e31312 0x71440a83131a96 0x25bc1f1898914b2))) (q (q (w 0x7b478c44718c76 0x21845ad84cf921e 0x227436d8f7f0c32 0xc4c57d8d4908e2) (w 0x25bc1f18a591312 0x25bc39b81810c76 0x56443c41818c76 0x3ec5ad44718d06)) (q (w 0x1da631d896f0e83 0x1c9c49c83a5070d 0x22f40c081ff0b36 0x166e0828486870f) (w 0x16c2cd874102a1 0x24e41d283130dee 0x7fc3a388150e4e 0xf8c45e8a590302))))))) (q (q (q (q (q (q (w 0x2bea0c0c63b12de 0xc4c0c0899f1a6e 0x29641f18747102a 0x25bc1c38505134e) (w 0x6dc43041818c76 0x12e43b483f30246 0x23dc1ef83070912 0x18ec4b783e30302)) (q (w 0xf8c31d896f0dda 0x1a0c29286be8303 0x6063378180870f 0x25f42a381030bbd) (w 0x24e42c485931312 0x25f22cdc99f0afa 0x166c77b866b1eba 0xf7c4ca805d0622))) (q (q (w 0x1bb60c083e30cde 0x2efc25a8af905c1 0x18ec4b7889d10e2 0x92c123827d0b36) (w 0x15fc4be81e70622 0xf7c4cf86ed1312 0x19bc02e857d07c6 0xf7a2bfc9950302)) (q (w 0x1742be83e3149e 0x1bb64ca81810cde 0x23404583d31029 0x1742cd86ed0afe) (w 0xc4431d896f132a 0xf8c0c0866f07be 0x2054043863c87a7 0xf4c35889a71126)))) (q (q (q (w 0x19bc0c083df0622 0x15fe31d896f07c6 0x1cdc0a4814d07e5 0xf7c188857f11ee) (w 0x25bc1f1866f0302 0x4745f1414d8c76 0x1da416e8ea315c2 0xf4c3588747102a)) (q (w 0x19bc0c083df0622 0x1da440a457f87c6 0x269c2bf88f71126 0xf7c18883d30d62) (w 0x25bc1f1866f0302 0x160c3a8459b8c76 0x35040f3898912fa 0x2bea168c31105a2))) (q (q (w 0x166c1688e4f120a 0x15fc47b8893102a 0xf4c35889a7029a 0x19bc1ef805d0622) (w 0x18ec4b783e30302 0x12b44d1414d932a 0x2ecc4a6814d12be 0xb46333814c8303)) (q (w 0x1e0c29a8be70c5d 0xf4e3d6879d0f5e 0x1dfa1efc8831191 0x7e40ec8b8102ce) (w 0x2a1c38c822b09be 0xe843d2416780da 0x14d65ee8d4689bf 0x13d22aec2ad0ab9))))) (q (q (q (q (w 0x336a2bfc3ed07ee 0x1e6a2cdce8b1776 0x35243008c5102ce 0x18be2d0829d089a) (w 0x18ee31f849d1b49 0x2d3a31ec1e1120d 0xf7c445463f8136 0x97c5688abc87bf)) (q (w 0x1bb604e80c28d63 0x1e9a37bc2791789 0x10e410d47279d52 0x11d42178dbe8437) (w 0x1cc06280bd0826 0x1b5452a44138152 0x1b041358648885f 0x321c28d861108b6))) (q (q (w 0x17a45db84e709da 0x184633e88811dce 0x1d0627384ed190d 0x321a22ac51108a9) (w 0x25723a3c5110a36 0x19b41ef47518cbe 0x151c2d48d2a8ed3 0x6940bb8cf68ee7)) (q (w 0x19844a04177815a 0x1e0e18283f28ef3 0x1e1622e88250189 0x1e264a980191949) (w 0x2502079c31501e5 0x3d43d947958cde 0x5344a647b99a4a 0x14843c847bd92be)))) (q (q (q (w 0x1f0e00c89488f83 0x1f2609c81310f65 0x156e401855b1009 0x20a23e7c661129d) (w 0x329c1ef47d98cc2 0x1ff60c088148fcf 0x2542412c661127d 0x2d5c47b48458846)) (q (w 0x218631788a4908f 0x10a43b281630839 0x1d9633783de8853 0x2184479486f91ca) (w 0x1fec2a386d11ac6 0x21bc471876d095a 0x21e631788f290c3 0x21e4441c1630a01))) (q (q (w 0x21bc4308a4f114a 0x238c3b684ad0ff6 0x12a43b648618b56 0x23a4252876c90df) (w 0x23947a9886f10c2 0x192e02b864a90c3 0xe6c2a881f11ae9 0xef41f68a910bfa)) (q (w 0x15d42b9824f042a 0x177a10ac5470d6e 0x16ac2a38ee31e62 0x222e25687bc90f3) (w 0xb4534489d8e6e 0x22f64668012914b 0x2272462c01f1005 0x222c40a489d914a)))))) (q (q (q (q (q (w 0xd061a083369117 0x1afa463c6690f79 0x126424a82fb0cee 0x1ac45688a4b0cb2) (w 0x12562d585470ac2 0x11d22b0c6671291 0x12a438d44758862 0xb41ef889d01ba)) (q (w 0xd0431d87f88d63 0x151c185820d1b4a 0x15c43fc463b8b56 0x126411f8a7a8ae3) (w 0x2ca4347c68f0faa 0x11946a58c710aa2 0x408400285330972 0x16ac44e863b005a))) (q (q (w 0x17d434740058a8e 0x10ec17a80051a76 0x15c42bb87a507da 0x62c2998d4b0972) (w 0x18ec44e85ab0a8e 0xb8478f8a7a800b 0x3469d85f505eb 0x2ca417a4571913a)) (q (w 0x128423e857118e2 0x1e9410982f10876 0x2274006818b0aee 0x16ac2a38465000a) (w 0x126c0d38a7a8427 0x408400482e905d6 0x93c1478d750be6 0x84c1d98b931182)))) (q (q (q (w 0x22742d585470316 0x16002802d0c76 0x9040ca862f1251 0x17d41388cc28427) (w 0x84c00284951652 0x16ac2a386b10c76 0xb444e80dd001a 0x25240168764800b)) (q (w 0x14c2002c861000a 0x1e1c594862303de 0x6dc4288123047e 0x7c526863b0032) (w 0x1418684b5095a 0x16ac2a3818b005a 0x50a002c861113a 0x227400286d11cba))) (q (q (w 0x249a002c861005a 0x22b44a487db0ffe 0x140168b2c8287 0x37436d418b90c2) (w 0x4344b7421392a2 0x9c621b8ec4847f 0x218400288a5047d 0x7c00c895085d7)) (q (w 0x37438d42f58966 0xf7c0c582eb05ea 0x164308005005a 0x62e34384c90fa9) (w 0x442175c669047d 0x10dc1ee8af310f6 0x3450785751d42 0xbd6106830b0b72))))) (q (q (q (q (w 0x2dfc780812d0705 0x386c106863d04d2 0xe7c6b5430d8cae 0xc3477782b51706) (w 0x1ad431183ed001a 0xad632b8bdd1c36 0x226006808903ed 0xe0c09680cd16fe)) (q (w 0xad4736824314ba 0x12d41068bdd0d6a 0x12a419b8e09095e 0x16e417a86571c36) (w 0x2cc04442b58616 0x924066826904fe 0xf7409e83a30222 0x386c15a8a450762))) (q (q (w 0x12a419b82f50cae 0x3470484b5095e 0x226106830b0b72 0x195c507849d0681) (w 0x3ddc35a82f90167 0x16e4704820d0616 0xbe405982fe827b 0x2ce2dc820d0616)) (q (w 0x13dc01780330305 0xc9c2fd86a30222 0xdbc5bf86db00fe 0x1f24736826b03b6) (w 0x83400684a50562 0x10ec1fb83ed1c12 0x195c617864f1182 0x2cc1468b93141e)))) (q (q (q (w 0x16e40028089027a 0x71440240338616 0x25fc70f88548223 0xad633282b192a6) (w 0x204440686fd1009 0x3bbc15a89f31012 0x19c40d882d304d2 0x12e4369810d0a66)) (q (w 0x195c019800d04d6 0x4f41468b93141e 0x224704830b0166 0x249a0d8c5b9000a) (w 0x19a408642b58196 0xf7c2dc8e090da6 0x22425c81b105eb 0x39da019c033000a))) (q (q (w 0x2dfc12f81f7063e 0x11c1d1812d019a 0xcc73682430492 0x195c617820d001a) (w 0x2cc1468b93141e 0x16e40028089027a 0xbc5ac40338616 0x49c12483a303b6)) (q (w 0xdec08381230292 0x283c32b8c2f0066 0x23045c98d09087a 0xc2c006813d051a) (w 0x22405985b9041a 0x2fc0ed4033800a 0x5245bb8249005e 0x341bd81070246)))))))) (q (q (q (q (q (q (q (w 0x29ec109413d841a 0x23ec2dc8e0905ea 0x34135813b019a 0x84a09dc0890166) (w 0x2c740c182f50c12 0x2ddc013807f004a 0x4b40c983c31dde 0x3824006826b0276)) (q (w 0xef42168439027a 0x2240598055093a 0x24f2012c5b90616 0x2fc4398413b8cce) (w 0x24ea0d8c13b0196 0x20220edc92917e2 0x33740ed81b10562 0x13f41bc86db00c2))) (q (q (w 0x2dfc0fb82c70616 0x90c047837f025a 0x3409e80251cda 0x2cc704820d0616) (w 0x10e421683ed020a 0x2242dc849d077a 0x41c25c402580aa 0x186044800d06fe)) (q (w 0x1845c181e106f5 0x94728886d06ce 0x127c02a849d0c9e 0x29142ba8e5f1386) (w 0x83404480b30066 0x16e400680050616 0x23dc00280e8804b 0x376c4734033804a)))) (q (q (q (w 0x18647784ad11ca 0x164c03080251035 0x23a4019886f11c6 0x94479800511d6) (w 0x239437e88e68067 0xcc29984a51f1e 0x23cc00288eb11de 0x146694025804a)) (q (w 0x18616383168067 0x2312044c01905a1 0x2f343d9408f8cce 0xaec07e80f50806) (w 0x3a604780328167 0x22b2083caad1189 0x307c281413d8cce 0xd3c1f387390e32))) (q (q (w 0x305c1988af9174a 0x2bc416a887503b2 0x12bc233800d0576 0x307c1f441b1860e) (w 0x5f606d817d15f2 0x305c51e80bd0a05 0x5f45728b8b03b2 0xf9c39c87190e12)) (q (w 0xd3c233813f001a 0x28f405e862882fb 0xcc45728b8b182e 0x1344600830702fa) (w 0x4cc0268105008e 0x4f40d884d1179a 0xf7c18382bb095e 0x9401980050cd2))))) (q (q (q (q (w 0x32a0bec0e9027e 0x4fc38186930cd6 0x5f425784a519d2 0x32e019800501d2) (w 0x3743b484a512a5 0x32c08680050966 0x20a400c882a81d3 0xc1c25289f102fb)) (q (w 0xcc012800501d2 0x3a6065810d0da6 0x12940d8c1bb0329 0x32c08680e90966) (w 0x32c66389788197 0xd945d240cb800a 0x76e183876881d3 0x7861d985290941))) (q (q (w 0x143ca81db0065 0x836019830707be 0x3962109c5e31985 0x122400284ad155a) (w 0x644624249838a 0xc360e288c485eb 0x19b43c4431f8066 0xc7e0028249063e)) (q (w 0xfcc09181b710a1 0x2ce0e288050166 0x4fc00f82f505a1 0x71408340b38166) (w 0x92418f83df0166 0x2ce0198005041a 0x1ee2083c66512c5 0x25ba106c2bb06fa)))) (q (q (q (w 0x41e4a881070846 0x20b45f0812b1e0d 0x3458d8a79152a 0x201c26883988493) (w 0x1f24692820d179a 0x41e08382bb0492 0x258c0838665047d 0x41c07083de820f)) (q (w 0x32c00280250066 0x20fc0c140258166 0x258c0ed8024820f 0x1401980cb0166) (w 0x2ce00280e0804b 0x2a5c61c86650d59 0x258c05983df060e 0x16c4313800511d2))) (q (q (w 0xad449e40b3804a 0x13bc27480088197 0x76e3338b4481c3 0xf7c002866f0195) (w 0x16c405986d7152e 0x129405984af004a 0x2ce0028cd30166 0x1d92106c76b11ed)) (q (w 0x942d88033152e 0x13ac279890a8493 0x2cc124830c856b 0x199c4f542498066) (w 0xc7e0e280b285eb 0xc9e3338033118a 0x1b444af84ad0e6d 0xc9c05980250492)))))) (q (q (q (q (q (w 0x1b4418f888a864f 0x2ca18fc0250492 0x4fc04740b39d72 0x12240598033063e) (w 0x3fc2254033864e 0x76c3de40b39052 0x92436880050952 0x60a002c033004a)) (q (w 0x2244b040258c5a 0x92636888828067 0xca18fc4a50065 0xc7c4b88d1f095a) (w 0x358c01588708067 0x151c52785df1dc6 0xcc4a7431f8b56 0x151c08188788067))) (q (q (w 0x37472c41038b72 0xc9c33488ca864f 0x88418883df062a 0x76c1008102864f) (w 0x1a2c12883271006 0x27ac1e285b9149e 0x806338866907be 0x7da131c34704c5)) (q (w 0x91c1db8af31a92 0x83c57e882318b2 0x1bcc082868d0eee 0x1f6c131808701e6) (w 0x6fc0e3884f02fa 0xcc49f8e59036e 0x30e43b884b3095a 0x141008803129a)))) (q (q (q (w 0x199c079c3270b72 0x27bc15b880e8403 0x16e43b280190dea 0x3cc10087bd062a) (w 0x8040ca8aa28403 0xc7c556420181e6 0x3cc10084ad0952 0x98e4e98dc48403)) (q (w 0x3ce07982010ec9 0xb74325853d0909 0x352c2d58547000a 0x2a9425281948403) (w 0x6442742b7900e 0xcde333823e864f 0xd064a8893f0032 0xade15b84b3095a))) (q (q (w 0x3c00987930e75 0x213a1b7c4ed0012 0xf1417a437b8cd6 0x14cc25c82f58ce2) (w 0xeb41d3437f856e 0x20a4267884e8707 0x1b6c30c81bf036e 0x352434582510a66)) (q (w 0xe7e1898d4b056e 0xc43ed8895109d 0xcc69d81c70fa6 0xe7c44d86350c72) (w 0x16ac6a48d4b10fe 0xc4c25a89410a8e 0xb74333866907be 0xdfc15b80f3000a))))) (q (q (q (q (w 0x18644e88704873f 0x1f5419481a28747 0x183c12f82bd10ce 0x12041d186db02b6) (w 0x3cc0f983131a96 0x35242a382510a66 0x1dfa0adc3f1056e 0x21fc1c5432993ba)) (q (w 0xada1c5c00505ba 0x56c1cd43a3836e 0x1dcc31a8d3b0aa2 0x21fc001800b1a96) (w 0x35240798313096a 0xb742a385ab056e 0x133c415415b800a 0x56c36d8619037e))) (q (q (w 0xc1d1885114c2 0xc4c25a8d4b10fe 0x1a2c128853305ba 0x151c00280f306fe) (w 0xe7c4a98d490b56 0x56e3328a69056e 0x56e0ad84ad1585 0x33a1bfc4ad1021)) (q (w 0xc4c8108df10be6 0xc33e86c5149a 0x16ac25a838b0f7a 0x33e0ad80f30a8e) (w 0x12b4067864312f9 0x62c6db40cf82b6 0x3a9412f839d057a 0x186418b8dc9152a)))) (q (q (q (w 0x67c33e86c5149a 0x20542a385ab1a92 0x1416e80cf1012 0x56c12882b701e6) (w 0x10ec24c89fe819f 0x36dc0ca861b087a 0x12740d4418b8992 0x1e940ca8523099a)) (q (w 0x97c30d828f1b6e 0x62c3ea82bd0b4e 0x6dc3f88dc904a2 0xb7418b854715aa) (w 0x16ac0ad88151a96 0xadc6a4800501e6 0x62c51c82e08317 0xc5c15b815b102a))) (q (q (w 0x3cc00282dd1a96 0x19fc3408fa68317 0xadc6a482510316 0xb746a583171b92) (w 0x56c40a80f3000a 0x388a0c5c5470b56 0x17cc55c8d3b059a 0xb746a583170316)) (q (w 0x56c40a80f3000a 0x19a0c5c5ab0a8e 0xe142d081fd00b6 0x1bc0ec828f0742) (w 0x188c3d28d3b1002 0x17cc55a8ab901b2 0x16ac2a3853307da 0x204414e82b71a92))))))) (q (q (q (q (q (q (w 0x56c40a818b0da2 0x3a02033c0f30fee 0x67e21b806f905e 0x2dd417084ff10d5) (w 0x6a614e844d0b42 0x20040fec4a90329 0x188c460828f0352 0x6dc3f8835507ee)) (q (w 0xcc3fb86d11022 0x3524300800501e6 0x56c40a818b056e 0x62c0cf8db68317) (w 0x35240db87f100ce 0xb7440485470b56 0x1406780f3056e 0x16845138e6080cf))) (q (q (w 0xcc15b829d06aa 0x62e3008005019e 0x21342a385ab00dd 0xb740db818b125a) (w 0x10dc15b800501e6 0xb742a3806e8317 0x22cc2d58437000a 0x6dc421406f81e6)) (q (w 0xadc079818b00de 0x6dc740885c80df 0x25e42a385ab105e 0xb74306843700de) (w 0x1be15b800501e6 0x62e4be84ad0c85 0xadc0ad806f1a92 0x56c0c5406f80ce)))) (q (q (q (w 0x12b4033418b80ce 0x6a60e387da833f 0xc5e6ba8ce7104d 0xa3c75880c11b59) (w 0x188c4608af30f4a 0x105418b83131872 0x17cc06c8d3b081a 0x1d5c2cd87bd0e76)) (q (w 0x3cc29982dd0a5e 0x19c00280cf02b6 0x35242d5854700de 0x12d40cf82b70316) (w 0x12d4033406f80ce 0x3141d48dac833f 0x1e94579847500a2 0x1ef41cd8d3b0bd2))) (q (q (w 0x67c3ab859b0006 0x56c079853305ba 0xfc41fb8005019e 0x35242d5854700de) (w 0x19c25682b70316 0x1be36288b880cf 0x33e18983471849 0x19a0c5c66b00cd)) (q (w 0x19ac72c419f8cda 0x95218bc067051f 0x28ec06784db092e 0x30e43e181bf02fa) (w 0x249c0cf83df14da 0xd5418b80190a0a 0x19c2a58005056e 0x3cc0ad84ad0f7a))))) (q (q (q (q (w 0x67e0df817c819f 0x97c661827516d2 0x6dc1938f95152a 0xadc1ef8a6d0242) (w 0xcc362854b04a2 0x12b43de8019019e 0x19b403380f302b6 0x33e033828f00ce)) (q (w 0x33e067818b1005 0x335a079c66b1005 0x7f2033c06702b6 0x33c0338121896a) (w 0x2b41b481a480cf 0x243c57c87aa819f 0x56e07b8155019e 0x33c0c1809b121d))) (q (q (w 0x7f60898d048317 0x29a12ac0090701 0x29e06280bf04da 0x24fa136c00f0b59) (w 0xf40be42759eae 0xa3e24480db0376 0xd3c1aa8cc50065 0x44c24784ff05c6)) (q (w 0x26fc4dc8067000a 0x8fc1478e330e0e 0x13a4136428f83b6 0x254a15bc4ef1a2e) (w 0x4c136431799fe 0x85480a8f6684db 0x25c23c43818a8e 0xe2e00185b5030a)))) (q (q (q (w 0x35921cfc1db047d 0x1be454082e71f8a 0xd546e287c50f7e 0xb9e00280670226) (w 0xb9c16143a38276 0xcc30083a28587 0x802173c547110e 0x220c11f82e70dae)) (q (w 0xf7c5bd86d70622 0x806033813f0972 0xb9e2d585470651 0x1f542f380f10ce9) (w 0x120417381ed0592 0x2c380838107e2 0x16ac2a3831110fe 0x1a92194c00505ba))) (q (q (w 0x2ae42f984ed059a 0x186c33f873a8747 0x3df2042c0850d42 0xb3404284e70d22) (w 0xe6c3bf8d3b0592 0xc1948dc90746 0x1416e887f0016 0xc442d587010a8e)) (q (w 0x35c0d28628810b 0x13c434880a70faa 0xafc69d848500ce 0xe8c3d980910736) (w 0x1adc2ba8287050a 0x3a447628435085a 0x21410a875f0a8e 0x19c09f84b90cee)))))) (q (q (q (q (q (w 0x1416e85ab0622 0x1ffc3ee40a787be 0x50c00c895b1252 0xe14018802b0182) (w 0x7c42a8877f0bc6 0x3b14143842d014e 0x1adc2ba80570482 0x21410a875f1d22)) (q (w 0x1416e83110cee 0x12e42d5854707be 0xb0a02bc067027e 0x12043ea82cb0642) (w 0xb9c00581a701e2 0x180446083f101b2 0x9c402a843700a2 0x40c33a82150702))) (q (q (w 0x1b4c29f853b0066 0x80402b8d4b10da 0x4fc00282dd0972 0xce2d583df00ce) (w 0x211425782d1127d 0xce01984af12a2 0x14611f84a50add 0x2b5c4ef84df07a1)) (q (w 0xe6c38e83ed082a 0xe140ec81f1045a 0x151c1ef8d3b0aa2 0x156033806d0b56) (w 0x6cc14282870dc5 0x15d435b849d0936 0x178c31586010ebe 0xa740b3879b00aa)))) (q (q (q (w 0x144124896b0b42 0x12a418f892b1162 0x151c2d58033094a 0xf7c033800505ba) (w 0xcc25282748067 0x640ed814c80a3 0xcc335878880ab 0x884147405780a2)) (q (w 0x19c002893d07be 0x1649f84af124e 0x16e452786d3073d 0x15c49f8005115a) (w 0x161ef803300a2 0xce30b85271511 0x14028c1c500cd 0x15e18d824c800b))) (q (q (w 0x21645e800f04a9 0xe7435084c704d9 0x1c6a053c67d0d8a 0x4fc00282c700d2) (w 0x13cc136406780ce 0x144567406989d6 0x19e0028067094a 0x8fa002c6690009)) (q (w 0x16033800500a2 0xf7a028c1c5047d 0x1a4c08640678622 0x129449489270032) (w 0x35e33389428183 0x432060c4af0181 0x7fc24140d98cca 0x40e2ae8d1081e3))))) (q (q (q (q (w 0x50e00285110f21 0xf7a0b3c2831a21 0x14b412c42019842 0x18c0738144842b) (w 0x314688809080c7 0x184c6f986bc81cf 0x8be295822e828b 0xf7a120c0fb07bd)) (q (w 0xafc1ef4249964e 0x69413580bc849b 0x9c658d83de84ab 0xd9c32c831905a5) (w 0x1944351428f9c96 0xa3c1b686d90bfe 0x157c393428f897a 0x2e9c3d389d31b8a))) (q (q (w 0xafe00c89430ce6 0x3ba464f833f035d 0x8dc42286d51306 0x16044a487790912) (w 0x250c15f85870bd6 0x2ec20d7c01910fa 0x8240be838d09a2 0x167c45681bb041e)) (q (w 0x180408d85791292 0x35946e288450742 0x2b043e28dc908ae 0x248439786f90a8e) (w 0x12242be835505c6 0x1f4c427811310fa 0x4fc0d780dd0032 0x19cc2ec87a681bb)))) (q (q (q (w 0x33dc55940dd81ba 0x15ac4858a3f013a 0x21f423986d51a26 0x239208dc16b071a) (w 0x3bbc0ca84bd01ba 0x6240c3809b1476 0x252c33183df068e 0x24f436486d3129e)) (q (w 0xe340ac8ab10ad6 0xa3a0d7c87d02d6 0x9fc51e88bf0bf2 0x89406180750096) (w 0x65c0ab8193103e 0x191c0c484d11476 0x5ac1c683df068e 0x14ec369809d10fa))) (q (q (w 0x83e36982308327 0x3bac04d881f09a1 0x37447283631dde 0x128c258855b127a) (w 0xafe0b5838d10fa 0x61c1f280730f09 0xe3443e80fb1dd6 0x3ee057834702d6)) (q (w 0x85c01685d51995 0x187c21f89231d02 0x12f435783b5026a 0x242c05782bf01f6) (w 0x252c10783df0326 0x1b4c2a1853b129e 0x4d40d380fb8d92 0x132c35785450152))))))))) (q (q (q (q (q (q (q (q (w 0x5ac1c685191562 0x379425e41938236 0x12f2107c6d30a76 0x250c04e8005112a) (w 0x13fc28e819b04da 0x132c493893d1292 0x151407d820e842f 0x5ac1c684cb042e)) (q (w 0xd1c80c894f0236 0xb0e05483df0326 0x38340d28543035d 0x2a4161851302b2) (w 0x13441f242c387be 0x9741cb826c8593 0xafc06e88e50266 0x12c40dc894b1006))) (q (q (w 0x2a416184af08de 0x253c0c9893d0592 0xe341ef83472032 0x12bc118419382d6) (w 0x85c4a742318326 0x15ac2a2851f042f 0x46c0b5838d041e 0x2282107c2310152)) (q (w 0x83e054820f0a32 0x151428f8519042d 0xe3410781af01f6 0x3ee118811b02d6) (w 0xccc4728d811285 0x24f40828133069e 0x5645588397034a 0x249c07d85390996)))) (q (q (q (w 0xb1c29980a90462 0x2b412a40fb8326 0x25c1c58ab3004e 0x3ac4a587b310d2) (w 0x132c2da867f0ede 0x150c22e846f0a72 0x5ac1c6887d08d2 0x64a075c0fb0236)) (q (w 0x1514369894b0cc6 0x3ae075816b071a 0x12bc2108c191295 0xccc4a1819b124e) (w 0x14644a7826d127a 0x13fc28f851d0a26 0x14cc0c982c701d6 0xf7a075c11b1292))) (q (q (w 0x7ac1ef40fb8686 0x64e0ef83de8237 0xf7a0d7c31307bd 0xb5c1ef41df85a6) (w 0x83e4d583de83d7 0xf7a10bc9ad07bd 0xc1c1ef423185aa 0xafe16c83de84ab)) (q (w 0xf7a161c2db07bd 0x26bc1ef42c993aa 0x3fe07f83de8597 0xf7a07bc0f707bd) (w 0x3f41ef40f581ea 0xb3e16783de81fb 0xf7a168c30f07bd 0xc0c1ef41e583ca))))) (q (q (q (q (w 0xb5618283de85a7 0xd2a15dc2bb07bd 0xaf41ef42d7858e 0xb6619e83de857b) (w 0xf7a16dc33f07bd 0x7b41ef41e783ce 0x7c60f883de83db 0x7da0f9c2c703e5)) (q (w 0xb341ef41f7858e 0xb9e1a383de859b 0xf7a181c34507bd 0x1d9c1ef430595ca) (w 0xc3e53c83de860f 0xf7a188caf907bd 0x2a5c1ef431395e2 0xc6e5d683de8633))) (q (q (w 0xf7a18fcc0d07bd 0x2c741ef43299682 0xcfe54a83de867b 0xf7a1a1cea307bd) (w 0x2fb41ef434597f6 0xd2e5f083de868f 0xf7a1b6cbdb07bd 0x4bc1ef4381977e)) (q (w 0xe7657083de825f 0xf7a1cfc87507bd 0x32141ef43a39916 0xea663e83de874f) (w 0xf7a1d6cc5f07bd 0x297c1ef43b198ce 0xef660083de876f 0xf7a1e1cbd707bd)))) (q (q (q (w 0x33341ef43dd984a 0xfa66ae83de87cb 0xf7a1f8cd5f07bd 0x2a7c1ef43f7922e) (w 0x103648983de8807 0xf7a211c87707bd 0x38341ef44358ef6 0x10ee73a83de8873)) (q (w 0xf7a21ece7307bd 0xfe41ef444b94e6 0x115e50a83de87f3 0xf7a232c98f07bd) (w 0x2adc1ef4467950a 0x11e677d83de88eb 0xf7a23ecee307bd 0x2c241ef4481921e))) (q (q (w 0x121651983de8907 0xf7a247ceed07bd 0x39ec1ef4495946a 0x126677e83de892f) (w 0xf7a24dcf1907bd 0x2da41ef449d9d9a 0x130e26183de893f 0xf7a263c70d07bd)) (q (w 0xf41ef415382a6 0x13267e183de807b 0xf7a202c40507bd 0xde41ef41f583ea) (w 0xd461a883de86f3 0xf7a18ec31d07bd 0x1041ef44cd9fc6 0x1c603883de8083)))))) (q (q (q (q (q (w 0xf7a163c2c70665 0x18541ef43338bc2 0x107e20f83de899f 0xf7a26fc7e307bd) (w 0xfcc1ef44f78fae 0x13f62ef83de87e7 0xf7a071c0e307bd 0xee41ef44d189a2)) (q (w 0xb601683de8773 0xf7a01fc03f07bd 0x1abc1ef45038c8e 0x14be3c183de8a47) (w 0xf7a059c0b307bd 0x56c1ef45318ee6 0x62e0c583de82b7 0xf7a283c50707bd))) (q (q (w 0x144a1428f851e 0x1e5a29dc94b07bf 0x1e4229ec133025a 0x28a2afc16904e6) (w 0x190a051c00f0012 0x6442845718cda 0xaf432d4577909e 0x2e1424045798d0a)) (q (w 0x20405f45818622 0x166e24a83328b27 0xb2c06980530f65 0xaec16983f905f2) (w 0xafa029c00d092a 0x3122d3c2bd05b2 0x16ae188827d050e 0x33e0c580cf0621)))) (q (q (q (w 0x62e28884e91b15 0x3e4c2d6c88d0125 0x16d600e88128b63 0x249a2dcc0dd06b5) (w 0x5543d940dd81ba 0x1786259894a8bbf 0x7fc2c78cb70ce5 0x253c6e0884e8bcf)) (q (w 0x17ee1a7835506a6 0x182607e82d10585 0x183634185210d75 0x53230ac58d0ce5) (w 0x7fc65b414d8032 0x187e3ec88388c37 0x39a083c1070319 0x12cc4ae462388e6))) (q (q (w 0x127c0f386f48c5b 0x257418a81bf1056 0x18be337862d12a2 0x1a7c03482811565) (w 0x257a31ac67d0d3a 0x4fc72c813b0c5e 0x19bc72c462f92ba 0xc5a31cc95d027e)) (q (w 0x257431c81af1a86 0x18ee09d895b12be 0x254423281bf1055 0x4ec4af86390c5a) (w 0xb9c12082308c7b 0x18b40df89508c8f 0xdac10989608c97 0x2b9c4df87a314e2))))) (q (q (q (q (w 0x127c0ec80f10e2e 0x162c31c81af05ce 0x254431d8a43089a 0x7fc09d895f0c5a) (w 0x25740028955115e 0x4ee317863d11ce 0x4ee09d864b1055 0x4ec109c6611279)) (q (w 0x155413c80388c5b 0xa5430241ef83de 0xa5632e896e84f3 0x52e0a581fd11cd) (w 0xa520fec65d0fd5 0x403c19f4295908a 0x95420f46058d32 0xc4408d83ac883f))) (q (q (w 0x18e63678da28c5f 0xafa31dc11b057d 0x12b47a8463d83da 0x22bc26088bb094a) (w 0x4f609e88ad029a 0xa64315826706e9 0xa66368850084cf 0x130604b80ff0319)) (q (w 0x1406039812902a1 0x13e401884150049 0x1b5417386a4804b 0x192e332814c89f3) (w 0x1f046728d4d00dd 0x21233ac0050d8a 0x15242bc8adf09da 0x11d430589b31172)))) (q (q (q (w 0x229c3ae83a30752 0x139c1b740858a2e 0x113e28e844e86df 0x3a32273c3ab124d) (w 0xafa2bcc891000a 0xfd408081d503a2 0x7460dd838c8203 0x1f4c4a781d5943a)) (q (w 0x1c4233bccff0032 0x640e087db01d6 0x19dc2bb8cff0cff 0x1a0625981948cef) (w 0x24a33bc6430cee 0x19de33b86430cbe 0x5f20b7c67f02dd 0x6c633b82e70362))) (q (q (w 0x24840d884b30125 0x1c6c00c816e8363 0x6c404984b3032a 0x28720b7c1b10cc6) (w 0x5f20d8c3ff04ca 0x15dc3ed81bb01d6 0x19de00c81b30382 0x11cc32485070dc9)) (q (w 0x1f0c4f285e70daa 0x1a2c149829d06e2 0xb8a283c01910fa 0x8e43d886f90bf6) (w 0xa7c4a442e38032 0x640de817d086a 0xf542248a2e853f 0x253c01184270796))))))) (q (q (q (q (q (q (w 0xce419a81b10dd6 0xcc41e3817102da 0xb7c24983751292 0x8ac0ec86e503f6) (w 0xb741e7822d1ae6 0x1e9c2d1894502de 0x1ec4573873d0f52 0x6411c87af15ae)) (q (w 0x4561718119022a 0x5f408a86630a0d 0x640b7854b01d6 0x45617181170aee) (w 0x4543ed8663053d 0x2b9c2d1867102de 0x1e743d78ad70f62 0x45600c82390f5a))) (q (q (w 0x16a437283a50bb9 0x11cc324864d0c02 0x1f0c4f287db0daa 0x1a2c149829d0536) (w 0x294c2d1816f0a96 0x45e00c82390f4e 0x266a08cc0190bf5 0x7241e3833903f6)) (q (w 0xb1c38a8713084a 0x6c437586e7129e 0x1b94035806500be 0xdd42f381150662) (w 0x19dc08b81191b1e 0x1e9c39e86f915ce 0xf3c2d182390f62 0x5bc2a5853305ba)))) (q (q (q (w 0x65202fc019128a 0x17640f384fd0c12 0xcc40d8894f058e 0x14cc2d785fb06ea) (w 0x19cc3d8873d0f4e 0x106413241158032 0x45e36a8d7f176e 0x147c50985f509c9)) (q (w 0x252423b87cf0d92 0x38f41988105022e 0x23842bb873d06ea 0x17c09e81150dca) (w 0x1e9c4dc83c502de 0x6433987b10df2 0x18043648da6822f 0xd3c1aa85670f9e))) (q (q (w 0xe944708577022e 0x1e9c37c81150dca 0x5bc1e286730f62 0x10a208ac05f027a) (w 0x167437287c30daa 0x6443e83c50b1a 0xffc132850c822f 0x1cea08cc67d08aa)) (q (w 0xc4015876f0886 0x11f427e85771572 0x253c163842503ce 0x252415087db0232) (w 0x14cc2a385af0852 0x466149801910fa 0x132c06280a907ed 0xa843ed84991b7a))))) (q (q (q (q (w 0x198c26382d11292 0x15dc08281950ede 0xe944708e3d1b56 0x152c1e281190dca) (w 0x45414987a71372 0x45c33987b10df2 0x640b7805f027a 0x654168824a8233)) (q (w 0x17640f3847d0056 0x1b942d782c709fa 0x1b244a4894f047a 0x45414981190daa) (w 0x19cc3d383c50a66 0x5bc02f813d022e 0x44c3a2405f8032 0x152419282e88227))) (q (q (w 0x31941178d9d1366 0x32444488093180e 0x1a5444c85b10b5a 0x17c42f4841b0d22) (w 0x1c8c350411585ba 0x125417c41178d3e 0x198440141198576 0x5c6244855a82db)) (q (w 0xb8200ec02d0039 0x84468c41b185ce 0x19c44f541c98272 0x8ae331802c83f7) (w 0x60a116c48f0279 0x5a4013864904ee 0x11434480910176 0x11cc04d8b4d018e)))) (q (q (q (w 0x6b440387ef0316 0x1fd42ae818f14f6 0x63e32e87bc8317 0x8be4a7801912c1) (w 0x14ea13bc66111c9 0x2fc44ae429f8cce 0x3c6c08042a1894e 0x115c2788741019a)) (q (w 0x153425c869f0d4a 0x9c444083190b86 0xc140f682bb0462 0x3bbc17d410184aa) (w 0x21140db85770a7a 0x9c40f681010da6 0x95444082bb060a 0xb9c0dd817c8203))) (q (q (w 0x1a7a080c13f0202 0x16f436885510c9e 0x350c32142c78bd2 0x88416e866d00c2) (w 0x1d0422d860485bf 0x17a416385bd0532 0x12bc49442c79102 0xb7c163816e85c7)) (q (w 0xb1e11086710276 0x144aa83eb12b5 0xc962de816e85f7 0x18942178c9f09c1) (w 0xb7c163845b0c0a 0x5bc2f482990e82 0x19c409d88810d4e 0x1411083250da2)))))) (q (q (q (q (q (w 0x2584308816e8533 0x130a14cc6d10532 0x4f40b7893d0cde 0xc6214cc6d10532) (w 0xa6447386d10e36 0xa642de83168533 0x19c409d81108533 0xa64163c9510223)) (q (w 0x12bc08085d08533 0x4ec40280050632 0x254436982990ce2 0x2142080c71b0222) (w 0x2204037851f0366 0x2584338813b100a 0x239c09e829905f6 0x100417141118202))) (q (q (w 0xd3c4ad829d0296 0xbec4b086c51f6a 0xa64002895503fe 0x40447381110e82) (w 0x4f4338813b100a 0x132415c89528297 0x1aec1a786010296 0x24f43a38fb50cde)) (q (w 0x220408884ed0e82 0xbec4b086c50cfa 0x4f414c800512aa 0x2542080c10111ce) (w 0x4ec4028101038a 0x3b4416b41018ce2 0x93c12b80a704da 0x96c7da8cc5070e)))) (q (q (q (w 0x29e362867d000a 0xc5a088c1e71c61 0x40608080671bc2 0x1c6c08086d3058d) (w 0x52e109895c8203 0x92c09e425b8202 0xae632b82308533 0x7aa0f3c1e70279)) (q (w 0x2472126c0f5049a 0xcba08fc11f0252 0x199c0c042c7857a 0x320408a8a1285af) (w 0x230a08ac1810d8e 0x54c47a42df8a56 0x224208ac181022a 0x1ae408a415388be))) (q (q (w 0x89420784f4822b 0x33c04d858102b2 0x1cc46184e51b0e 0x6fc0e388390fd2) (w 0x4fc128868b0dbe 0x33e4b682df0252 0x19645fe8bf3057d 0x3ad425080590136)) (q (w 0x22440d383b50502 0x2ac421180730152 0x20e442f87e90a12 0x9440df81b7038e) (w 0x60433e8129027e 0x25b416f8115019e 0x120202cc13b094e 0x1ce5b8840d1a4e))))) (q (q (q (q (w 0x4f2067c6530461 0x7fc56d407980f2 0x4a6123813c822b 0x3c12123c1930875) (w 0xb7e0d381a30152 0xc42171c00512a9 0xaec02182f9040a 0x1f405e42fb85a6)) (q (w 0x474143884b012e 0xbec3cf82f9024e 0x3ec188857b068e 0x8c416a831f0576) (w 0xc7c3e582d50576 0x1a9c16e84970482 0xa469e431784a2 0xcf43da8481012e))) (q (q (w 0xbe423c812d0626 0xaec12a83bd0492 0xe7c05e432586ce 0xce60b68812866b) (w 0x29ec3e382e1064a 0x6fc0db81c7062e 0x1974409431784a2 0x15f46ed8534864b)) (q (w 0x954366886d1b4e 0x203415d86611026 0x18cc6a343c786ce 0x200a1e5c2bb0402) (w 0x201c09b8805078e 0x216c18043c7862e 0x147c1b383c707f2 0xf1e18b88070576)))) (q (q (q (w 0xc921eac4690dd9 0xbf2162c2dd058a 0x197410e881304aa 0xb1615d82c506ca) (w 0xc1c12a82691835 0x197407d809b1026 0x1b0a192c2bb1496 0x3c484818909ae)) (q (w 0x117423482b70c42 0x26c5fe80bf055a 0x3a200c04f0092 0x103631c84731576) (w 0x1794062845d001d 0xb1c0af840d0566 0xc442008ad104be 0xc04024804f0422))) (q (q (w 0x94415d82c5064a 0xfa42e8415f8fde 0x12bc525835f0316 0x95436683bd10da) (w 0x94440186611026 0x6b40da87c70fde 0xc5c40383c70fe2 0x26c41a81068317)) (q (w 0x16aa083c25301f6 0xbe41188d4f0a72 0x292c15d82550d9a 0x27ca108c2510672) (w 0x24409883c50ab6 0x165440442c58f6a 0xc442b485fd0cbe 0xc4c409868b057e)))))))) (q (q (q (q (q (q (w 0x134c04080290056 0xaec10882c5012e 0x8461288107100e 0x1a0c56880b11b6d) (w 0x134c28b8e51058b 0x29472843259706 0x1ed40698ae3058a 0x41c10880bb064a)) (q (w 0x9440af818b08f2 0xc5c3538947100e 0x6d43e381ad0fde 0xb1a052c3c70fe2) (w 0x33c12f87b501a6 0xbec10281070596 0x11e424a8119042e 0x13da08cc2d30fde))) (q (q (w 0xbe452582a90326 0xb4c08c820b00ea 0x6b40da87c7014a 0x94415d83c70fe2) (w 0x174253882a814b 0x4664148833105a 0x213c02e84a710a1 0x4640d6885310b2)) (q (w 0x64c125849b0afa 0x21c16a824f0552 0x57e1bd88548233 0x137c0d6884b0896) (w 0xc7c08c8347023a 0x29412882d5062e 0x794189861e8317 0x62c3d980fd099e)))) (q (q (q (w 0x94408c8347023a 0x137c16a831f062e 0xbec30f4119814a 0x5441898f3505ee) (w 0x3f40f280830c12 0x212a0c5c2d50576 0x14ba108c7cd036a 0x62c108811d01ea)) (q (w 0x1f2a0c5c4df063e 0x4640c581bd035a 0x466052831f04a2 0x214c18f84b31111) (w 0xc7c18b81ad0317 0xc7c0c54211814a 0x252c1a8833a8317 0x187c23287fd0cba))) (q (q (w 0x29410881470966 0xbe45b28d468497 0x41c03e8a4b0f3e 0x1f7c3db8241012e) (w 0x49c08e824b105a 0xb5418f82510576 0x464108818b036a 0x187a0c5c317014a)) (q (w 0x544120882d0966 0x10f4233821d0092 0xb5408c82110316 0x32fa052c317014a) (w 0xd9c0d383f9015a 0x59440c89010a3e 0x6cc35382bb05ba 0x77208cc0a50376))))) (q (q (q (q (w 0xf54051418b9bea 0x217c0c585110a36 0xd9414382890492 0xaec45b821d1aaa) (w 0x776330884e8317 0x62c17e82551111 0xaec08c88b70c52 0x21520c5c0a50366)) (q (w 0xc1c2e9866b0aae 0x28f413782ad0736 0x2ac0bf80c300ee 0x3c427818308ba) (w 0x2c27484ef107e 0x3e04d80fb0006 0x362c3c886cd0bd9 0x624427827302d2))) (q (q (w 0xd7c07d809b001e 0xaec45b88411496 0x924444400b8016 0x22dc314818b0016) (w 0x46405281b30576 0x83c07b884a8017 0xbf41a384950416 0xb4c1fc8a09039a)) (q (w 0x6cc15d81190016 0x20944b6400b814a 0x214c1b38249001f 0x2940d981c50016) (w 0x1de27f84588017 0x8741f880ad0669 0x4cc15d82f11aaa 0x466788809701fe)))) (q (q (q (w 0x5a624083110c75 0xbe4007c255001d 0x4661b382bb0232 0x46416982fb0595) (w 0x1f7c4298f1106ce 0x91c2404119905a 0xbec02182f9040a 0x10e1b382bb05a6)) (q (w 0x18e472683870011 0x12f20bfc51f0d9e 0x24070854508c2 0x62c30e81688317) (w 0x3fc003851f1b4e 0xa440c8809482d3 0x7c424083e5016e 0x1c15f811b0052))) (q (q (w 0x2041e0411b81fe 0x25470b8191087e 0xc4405b829116de 0x1c28f86b30236) (w 0xa043178480812b 0x5a407f8007012a 0x4fc28f817f08e2 0x1fa433087da800f)) (q (w 0xe4c01c8081012b 0x2840c682cd097a 0xbc4003800901c2 0x3fc02182bb04aa) (w 0x4b43d9817f08e2 0x46428f81370266 0x7140d981bb0016 0xd9c052813f0382)))))) (q (q (q (q (w 0xe7c0c88094800f 0x369c14386cd034a 0xbe429a8d4707e2 0x10c3d980ff000e) (w 0x147c1b38133025a 0x6ec00581190576 0x2940e081c50366 0x15143668888800f)) (q (w 0x1364051851b08ba 0x6ac06980d515c6 0x2222004cb831096 0x217a01cc009077a) (w 0x2f43308a3d060e 0xd7c07d809b109e 0xe402680471496 0x3252004c8410012))) (q (q (w 0x59a004c00919ba 0x1a0c36185430176 0xc8418882d90abe 0x145c2608d8b030a) (w 0x215201cc09701fe 0x3224014866b0aaa 0x2c430e8141017e 0x10e4208a4b0a2e)) (q (w 0x14c05d82b31a21 0xc4456881830d86 0x385c31c85fd0086 0x292c01c84e901c2) (w 0x25c08384d30a06 0x4e4427884b01fe 0x210400485170262 0x2c08c80070c52)))) (q (q (q (w 0x7040e281b30376 0xf2a003c0a5027e 0x187c12a886d0792 0x5441588331052) (w 0x1f9409b8133025a 0x464003881906ce 0x7140d981bb0016 0x20ea003c0a50382)) (q (w 0x1f940dd88390cba 0x1ff2004c007000a 0x1f9400488130cba 0x3152004c007000a) (w 0x1f9401680051732 0x1c09b87e50f7a 0x21441938b988017 0xb400281b310be))) (q (q (w 0x251a01cc00b000e 0xe4021c8130cba 0x14cc00380050d4e 0x14fc196403982d6) (w 0xf740c1825f0a6e 0x126c188820f005e 0xdf412080e90f66 0xaec006803905aa)) (w 0x1cc007005a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,465560778405296640293640415946263891214352),(2,2040039),(3,140203169079348),(4,77077322859511932639182900),(5,9408852888124015173684),(6,163),(7,1008908033638268980),(9,119860593524883),(10,702641815212294172),(12,16979255381),(14,8523220004356625956888),(15,136901479833684),(16,933476915841682148304714448951),(18,76170591772472141919256724),(22,127008962437172),(24,13423386765),(25,9445881522747994726607),(26,136353804124245),(28,5172571586633137993634951422165044),(29,115461566394155387459608638),(30,76472970819325192528101428),(31,72846562344937014544482356),(32,77078356138427324688515124),(33,74959009193811749632180248),(40,138555176222745),(42,15301533781),(43,51510100117918069358780894998945906716),(44,5172628524015820398903995317010484),(46,6235476935654773530676),(47,76472860089295311148228663),(48,833265997897203765),(49,10330505473188882989061),(51,136901614182452),(52,139103053660317),(55,9408979025201693687970),(56,626453277218297643832818499608),(57,5172611198900231592598311581843508),(59,4523447814446590961345983735849033),(60,84121834545192),(61,16644751480),(66,5192928284428313620683942714949684),(68,712789),(71,136901479604248),(73,139104865665144),(74,16644177936),(83,631425893781194104018612510773),(89,671110017394835484),(92,68010157743384189075587206),(96,16711950408),(100,1080990367828877417),(101,9187505487083564621908),(103,1130506872912248884),(104,16644964464),(107,15436062822),(108,138555177050213),(110,626436047737679108764867158041),(111,13208945173718607781929),(112,1013431426018943109),(113,9335083923479846879284),(114,1135044010396156028),(115,515043509127709528072547057798),(116,9408879910273146044591),(117,9335065898634903167060),(118,76774980719650129266786446),(119,633902378470253114877692625053),(120,10920981455022487576612),(121,10201374744),(122,84122639949876),(123,86321663205428),(124,4685981958109129048105),(125,103915459944500),(126,84122639835188),(127,86321663090740),(128,139104932773974),(129,72845455315074671814230149),(131,52291871576608168582717492),(132,1080990367829262441),(134,138555177050236),(135,2150098843603716468584700197396484),(136,75264081708555524902273076),(137,4685936913317500477465),(138,2109625638609076444636702149255176),(139,77380587633869427754631340),(143,9150553418602596302968),(144,139104932667416),(148,8560118003803140194344),(151,968361341596360756),(157,117658012811350),(158,1376296),(161,9445881520549575532763),(162,77380661420846272885686447),(165,16644751446),(166,8322211925),(169,74962293128650168258928760),(173,631416521395993790661925150772),(174,9408979025202968649887),(175,15302115358),(177,9335137995816192155848),(178,10470162457),(182,10201538584),(183,1139536065151549495),(184,83571004596248),(187,4888610422728648514998616997470353),(190,139102583488540),(192,16912687228),(199,16913186937),(200,557121078272726585324201902213),(201,95119098552372),(202,139102583455768),(205,4685981958111276752969),(206,4685981958108994789424),(207,139102583488609),(212,9664471124),(215,136901614051380),(216,1139514619774902324),(220,7564070381167729320071),(228,7932924208295196221575),(229,8265145769249180598430),(230,101167352012950),(231,1148554810352271544),(232,1139534415614607385),(234,9408979012005271339033),(235,77078282306397989200248994),(237,1867901),(238,10604191774),(239,846777896962129972),(240,8523364151436311257238),(242,92919806599220),(243,125905154768936),(245,828760198978109492),(246,125905692565556),(247,69219341984059481622904965),(248,125905155432500),(249,774711505958502453),(250,5172640921855136240223457207664692),(251,1026915284114505781),(253,136894835392536),(254,138548129767440),(256,846777896961876020),(257,3800421132487614603295),(262,100063880339510),(263,828757449729155124),(265,14362288214),(266,9408771827179013193873),(267,855785096552300596),(268,819750800968704134),(269,126457260597391),(270,1035923583082487942),(271,1035927981732978822),(274,7674561686727914750087),(277,127008962437241),(278,1031427681042202664),(279,139654957023358),(280,846777896961998900),(281,9445881522749269713084),(282,9408825870374541697174),(283,4685936918815998140441),(284,206716306792489),(286,15237582624166085582921),(287,138555176222816),(288,86321931657268),(292,1121500773102043188),(294,828752501658509364),(296,1335320),(298,136901614297140),(300,8191286718314182787217),(301,16980295766),(302,8301967182756440096913),(303,102266259734690),(305,227057674862647),(306,1139534415615606868),(307,111232981829720296198225965),(309,105016045478050),(310,14631420108),(312,1121499673590276148),(314,15302656096),(315,12214804534),(316,111225344837137533896089641),(320,1148555357825917087),(327,7095831101589507230077463285752162324491618167149864906182234079644270644),(330,123159664599136),(331,13577375657532561621039),(332,8560118009300698333224),(335,8389591142),(336,74961702540060748159377430),(344,9371972927817840885785),(346,1139532215585316948),(347,123709890871453),(348,1022420481855356980),(349,12282388532),(350,12550823988),(351,846774597487591476),(353,846777896022474804),(356,6936691930377072246836),(358,103916265316404),(359,101715899752500),(360,101716168220724),(361,101717107875892),(362,101717107744820),(363,16912687189),(365,139100906020916),(367,5030587284512900177438913567162488),(368,10470228065),(369,136903559790678),(370,15033073689),(371,139100905775156),(372,1139534965237276850),(373,138555175993397),(377,10201235485),(378,136902687563800),(381,7010614028955859263540),(385,139100905906228),(386,846777897297674292),(387,1121499673590530100),(390,136901479374932),(391,9334881264244320411700),(392,851275997957562420),(393,1121496923536261172),(396,1153058409375260724),(397,846777894210412596),(398,77078356138428421582872628),(399,1148518520964980788),(404,9445872477611964604468),(405,4464440867097980248089),(409,1040435979809529908),(411,138555175993429),(412,16644243480),(414,828760199582089268),(415,1139514621251829812),(416,136904231796832),(417,9371774752391269875764),(418,633902378470018916152197267508),(421,828762948495392820),(422,86871887806489),(428,1720444884026351671),(429,16912425044),(432,62569327535384848277577864),(437,13577312604388730732585),(438,8449437545956878884916),(439,139103322218702),(443,123155772080159),(444,1139511871331786804),(446,8523224525002509590663),(447,1121528263039909912),(448,1022420481855488052),(449,9408879922918737567889),(452,99135754586083817758990406),(453,39881302521181483182778977934707425413),(454,1139534415614607388),(455,6653432566578965862610439078215684),(456,1085494519158907081),(459,8302021208909404094606),(460,123155772080153),(461,112163609419908),(462,824251650474549300),(465,77078356138423475189858356),(467,1148557009375043636),(468,77078356138419625489850420),(469,3800421132487614603289),(470,74960337548573631176671284),(471,16107118704),(472,1139542110049198132),(475,9445872513899069415476),(476,8449455563653923258420),(477,1035945575865450695),(478,1121500773101920308),(479,1035942826683719814),(481,628948804001783739027826065460),(485,5111736729969057879526273090363444),(486,8191210155471250104462),(487,1491011),(489,62645041934840539475104434952243642416),(491,77078356093389130666623135),(494,564567155771016736374351102004),(495,16710942804),(497,16643711061),(498,564557483995452874225209212980),(499,1441214007326769193),(500,8449437548707335872564),(501,572019281995685929),(503,923326993851793540),(505,828762946817654836),(506,932334193106534532),(507,689132665597231156),(509,986377388634980484),(510,227054990057503),(511,1148557008704381135),(513,828762947757178932),(514,631425893485978639895167754292),(515,136904297840712),(517,123703111876680),(520,8523251546600273862791),(521,4868332962466785702914012541493383),(526,9445872513900143747292),(527,9408979025199075967028),(528,9335083938325132976273),(533,9408807865323961442454),(537,932341889620869256),(538,9335137994716411568180),(540,1153060607525888052),(542,824254949345116212),(546,1148550411634647206),(547,711652309847171095),(549,1031424930250530868),(551,9445746396615620681873),(553,9150598493085333971064),(562,1139511321576022068),(563,824250001542791220),(565,8892253978219175354504),(566,9445872508951536099516),(570,77380661434346622581719092),(571,1860056472676524094),(572,5608481308422950846488),(575,136349912072312),(576,77075441242078467832651828),(577,57732997090154069860974644),(578,846777895552704564),(579,3800421132487614603286),(582,1148550411634614491),(583,1031427681043161140),(584,125354526933089),(585,1139543212379906212),(586,631407152995700067127346233396),(589,55617007907890002828402740),(590,5192928284427612446227115225022516),(591,9334881253798960111668),(608,8117414155483543019572),(610,108202661339699891323461673),(612,633902378470199082675871146036),(614,8560320698774203703348),(616,86321663098932),(617,8301958157964865077381),(618,74959046177398833338679416),(622,136354744500320),(625,77380661380295180246335647),(626,9445881505701604614294),(627,60450091401869993663864857),(636,76473450484242045186842676),(640,7932928698149116190855),(641,9335065897534787518516),(644,9408979001010155659412),(650,34155954825249611298553864),(657,626465669888571852347287846964),(663,824242854515867700),(664,1085494519158644788),(669,8053899348),(676,15436906723),(685,117657945710616),(686,1085469776657268881),(688,16107151472),(689,4685968447862754230310),(690,24764162152),(692,8892344049661161619596),(693,9445746396065931976861),(694,77380661380303427321823394),(695,15033409632),(696,139103523487797),(700,981897982155620454),(701,140200551833772),(703,138553499295951),(713,7674750837912398561413),(715,10469670943),(717,631419242253896213419093295156),(722,572023680109625399),(723,842263300809064500),(729,136350046290040),(730,136354743910424),(731,14647106643980540108804),(732,60753208453613227560329241),(743,77380587593326032367927453),(747,125354929758238),(749,633900261816965561004399460497),(751,716158662817661060),(752,123705326764116),(757,1035920281392980052),(767,8191322758108935544991),(770,42041724011790268927789950927698673716),(771,38387564205347329960124464),(774,1153061708313092311),(778,206716307038281),(781,1697913688528707625),(783,16644276252),(785,4888617847950515984628706677211270),(786,77380624486820780614983845),(788,10604380185),(790,14362550358),(793,138551150108828),(794,77380661434354318022271133),(795,139103522553943),(797,6936777507566152359988),(798,8449455560357066211380),(799,8892267487368790024334),(801,139103523487844),(802,876630),(803,9334881261495541506100),(805,6778708053),(826,5172640921855542077620071496433820),(828,15033073693),(832,1139547610023641112),(852,139103656788055),(860,16644022392),(880,21761550277852453192908804),(882,139103657705574),(883,1787965337157812228),(884,9408839379524156366998),(887,139103657795686),(888,77078356133924276428005582),(889,572010484828921878),(891,130302598029444),(892,3547447),(893,227057674412070),(895,38387564200843729929707537),(901,15436030054),(903,51081285320316932179271753),(904,10469670937),(909,14362001461),(911,1335417),(912,9445746396616157954207),(914,2031741),(916,16912769145),(917,231451358846998),(921,2031844),(922,4686017987458655248425),(925,1139530566855147724),(926,3547457),(927,15200626083974682902569),(929,3252549),(932,99136086636478846428848196),(933,9408884439714182652111),(935,89464237222577361335427080),(936,136353803968598),(937,3481929),(938,1148557008301646014),(940,76473708756679523212951740),(941,14610298737421724516418),(942,1148557009174143191),(944,136349911810145),(945,1148550411634647175),(950,139102583701558),(954,1148557009375502524),(956,15301812324),(958,10603995220),(960,76776087826070366389534904),(965,9150598491985956544632),(966,549710363957796167558068674705),(974,3481969),(976,9408807866973765755030),(985,9798992004),(986,684627416702812184),(987,1008886589873487968),(989,8301967165713808564359),(990,16913186940),(993,139104327958615),(996,118209782145156),(998,657604719426961424),(999,17046683769),(1000,16643981399),(1004,10469974044),(1010,1148557008301383839),(1011,633901773896662832674883518516),(1017,8560320698774136848533),(1022,16912449560),(1039,7674750845609181282439),(1040,9371959419221404950654),(1042,15033376864),(1050,846763051743076492),(1055,995397782834733202),(1058,139103255052384),(1059,16912924726),(1060,1139547611097530552),(1061,711649014467035166),(1074,314470926191642825358326612009),(1078,1148554809748234424),(1081,1697914241036107814),(1092,16644292638),(1094,1148557009375387855),(1095,1116994424628510761),(1096,1117012568181407864),(1097,572010484828921881),(1099,5132068668962635871980456785469597),(1103,112163609419941),(1105,25703686248),(1107,1148557009375469775),(1108,9408663734191356371094),(1109,7674741838409926541447),(1114,207266465112086),(1116,9445881522747390787746),(1121,136350046027873),(1122,136901479268376),(1123,16913186869),(1128,16913465468),(1164,77075810226508334890238102),(1166,1116972980930379896),(1168,1867897),(1196,67704494910301063121977368),(1210,549700692145365843257385468049),(1236,1540287703718486089),(1240,779213455781740692),(1241,77380661434346623051677854),(1244,3383639),(1250,1720444884228038718),(1252,9150598490336890331256),(1255,1148557009039925468),(1257,3383679),(1259,689133764974641182),(1267,136899466002504),(1268,84120693276744),(1269,65976335400984),(1279,76774980719648479999344782),(1281,84119082664008),(1289,1153061709319864508),(1291,210015244501047),(1301,9445872508951536042172),(1302,1153060608666992819),(1307,59848580340445931772117127),(1309,689132662241525788),(1310,105015844151461),(1312,110511187230806),(1317,1148522920622260386),(1318,1148557009912398008),(1321,3383655),(1329,101166009729078),(1331,8117553784115361456276),(1334,1121498017678393368),(1336,170432825581606),(1341,10604445793),(1350,572008833883758630),(1358,227052842434582),(1366,125354526810136),(1368,1139531116677685405),(1372,9335097462319832735908),(1376,3514711),(1377,10201571352),(1385,89464347903039054343880729),(1387,3514697),(1391,1017933926738911410),(1393,8301958157414907936913),(1395,3547433),(1406,59847953106111429574983815),(1417,1085497268072390820),(1428,9335097462319832473764),(1434,1396163716931960863),(1446,7674638263315883761806),(1449,77380587539285585618550941),(1455,9445872508950931800237),(1457,828746454007996425),(1461,10469777492),(1462,136899466018900),(1464,8892267488468435869832),(1473,963857191877664901),(1476,711616575517696023),(1481,1144046262788087982),(1485,71633024271780577488011302),(1498,2064505),(1500,1080990362929848404),(1507,1085494519158849702),(1510,8523224525002509566087),(1527,13208332683068834390054),(1528,69824827088918),(1529,1080961229026295973),(1534,792725353370058887),(1535,85772108734599),(1541,1080973869852729385),(1544,1130533264211607716),(1547,125355601207437),(1550,532369834232725859626782916743),(1551,860283745827127432),(1555,1085494517682479270),(1560,13208364209916567019561),(1562,1139540462862303411),(1567,1148557009375518910),(1570,1026918033095172228),(1575,9150589481488032718968),(1580,6383334645262242160775),(1582,16913301588),(1584,1148557009375576286),(1585,9445881522747390484639),(1588,9408979025201223557279),(1593,631425591586668718407550746814),(1596,9335137996365679403184),(1599,8892262985418564313228),(1604,1148548762098712766),(1606,16643981413),(1608,9335169515514481582200),(1609,1139540462862303419),(1611,8781690634858913194150),(1615,9445872508951535780027),(1618,138553766740053),(1630,1004420922860011550),(1649,77380661420845722727334094),(1652,15301845092),(1656,17047519358),(1658,8117490733720443977873),(1659,8892267488468435869836),(1669,170427993546777),(1671,1148557009375060127),(1672,936845489248256133),(1678,1860043277261791305),(1690,1153058409979617464),(1691,1148554810352246968),(1692,6789108968389319204997),(1694,6457112614357020278920),(1697,1139547611097505976),(1703,633902377326298265033976938658),(1704,227054990180374),(1705,136349911810073),(1708,8191210144476133769351),(1720,170434436251703),(1721,89464975227449398050234376),(1726,13577871053491303743536),(1729,1085497268072390852),(1730,9445881516150320652447),(1731,9445881505701805940886),(1749,1697904892972556313),(1751,76473265944715673285705885),(1752,206716307120201),(1767,8523395679382683246727),(1768,9335137996365948010660),(1781,136349106503705),(1782,8191322758109539254407),(1788,1441221703773904944),(1794,131957436235919),(1814,1121528813467394217),(1823,1396163716931960851),(1828,9335178530961348853917),(1836,136894969708568),(1837,1157562001754292308),(1840,111225344864159682557190192),(1844,5192928284427870655595506031591448),(1848,1067474069576982676),(1852,119687567288493311217205314),(1854,77078356138405333248000157),(1858,111225861386504545709457449),(1864,1071984270166999175),(1865,631424986754742959875395149974),(1867,11474343214599618478088),(1868,1396172513494884393),(1881,72543223797123918272233608),(1882,1148522919883980959),(1891,125359359197269),(1895,1697926885419704361),(1898,1540287703248461831),(1906,83572547641368),(1909,626464157218677831915835392145),(1911,860288145685758111),(1919,125354929463326),(1920,8523301086745326813319),(1928,8264965591174996852832),(1935,549700692219197857197899096214),(1940,9150409306713055330424),(1942,76775645027646455489609894),(1945,5111761501465224958596606862622853),(1949,55314223014629288371585052),(1957,4685981958111478079561),(1959,123155772538976),(1961,138550679609398),(1962,138553498271829),(1963,125359358738517),(2006,99135754568056224505733137),(2014,139648446742625),(2022,31133049917330841174982676),(2029,6862963503626974257287),(2048,5030582337589516297595148469174392),(2057,1139540462795194525),(2059,38387195238940657974698025),(2061,9335174030110769086652),(2065,8523220018653901873302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751470 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9040c98f010979 0x3424a8a4b09a2 0x1401c82d30666 0x26c41614039800e) (w 0xbbc1b28a4b0622 0x20d460b82c280a7 0xb415d80e90622 0x28600880cd0b36)) (q (w 0x15d436783db0ba9 0x1b0c64486c103ae 0x1fc2051c011000a 0x4c57186291dca) (w 0x186405185110a36 0xbc41f280fb0622 0x34c2cd80530142 0xe400880cd023a))) (q (q (w 0x2c003802d0576 0x6ec0d687f08027 0xe41a687ee8073 0x140d6861e80a7) (w 0x144448013000e 0x3aca009c00b000e 0x1b3c1ee831b0a82 0xaec0748d4f0622)) (q (w 0x28604b859b005a 0x20fc30b86850d85 0x25c260818301c2 0x75c1d9826c8147) (w 0xc4430c86c30d06 0x28605082f10146 0x1435381b30085 0x4ac01c8533000e)))) (q (q (q (w 0x28201cc00b0026 0x3fc26981071496 0x1fc4420884b0c52 0x4c409c80530072) (w 0x2c009812b0a2e 0x6cc403400b800e 0xe653d88530027 0x1372021c12b026e)) (q (w 0x2c0168005038a 0xb400285b5000e 0xd7c41f40a1800e 0x305c0e5818318e6) (w 0x126c06783dd0afe 0x904074859b0622 0xb54006811d08ca 0x1415d80a1063e))) (q (q (w 0x2c0218007005a 0x6fc0db88188087 0x2841bb89588143 0x1a9c16e813f063e) (w 0x3d3a050c0430016 0x10c05080a385c2 0x24051400b8016 0x18ec3d9400980a6)) (q (w 0x3c7c18884d102aa 0x22a428f81d30346 0xaec1b384112046 0x10c016815e8087) (w 0x10e00381b30016 0x10c002801d1025 0x1ed200ec009000e 0x1f1c04d82c90c76))))) (q (q (q (q (w 0x5ac4038479038e 0x10e18880390902 0xb243db80ff0c75 0x7040e287df0136) (w 0x74c24083110086 0xd9c20890231152 0xaec004801d0072 0xfca004c0070016)) (q (w 0x212a00ec2d50482 0x3f407a8015035a 0xb541be801d07e6 0x1c0058009063e) (w 0x6b444440098576 0xbf2005c4b30c3e 0x2c09182bb0092 0x198401a401585aa))) (q (q (w 0x19cc1d28872806b 0x252c4a185eb124e 0x28dc0fc8035127a 0x6f404a80a915fa) (w 0xeec00a84b30c3e 0x1eec5e684b1094e 0x2c09182d50576 0x12cc3308890802b)) (q (w 0xfdc1f783f507f6 0x4fc12880fd01ea 0x2c09180150a5e 0x5632e81808017) (w 0x14ba01ac00b08ca 0x10e00582410246 0x760a4801d0015 0xd442f82a11349)))) (q (q (q (w 0x740a881050966 0x2400582410086 0x2fc44b8400b85aa 0x760058009036e) (w 0x212c2258eff1189 0x41409f801d10be 0x4ec08e81270246 0x6dc425401d8256)) (q (w 0x211400a40358f6e 0x2c00e812b036e 0xd4225801d0bae 0x2c0918127023a) (w 0x24fc42282d6802b 0xd6330896c803b 0x2c49f801d095a 0x10e3308a3a803b))) (q (q (w 0x20e425680891055 0x6fc1208a3b0086 0xb5400a801d0686 0x6cc0b680158012) (w 0x6440c1401d83ba 0x63a021c0970636 0x12411240a181d6 0x25433080a0814b)) (q (w 0x156c0e0801d0ce2 0xfa449040a1802a 0x4dc0e682171dde 0x1f7a050c01d0142) (w 0x201a05bc7c7038a 0xca205dc1c1038e 0x30743fe82ad0dba 0x19c415d87b50cba)))))) (q (q (q (q (q (w 0x33c0e28824819f 0x85c777820f0136 0x2409b812f039a 0x28405d80b70072) (w 0x71414a40cf802a 0x28400a80cf0ab6 0xc1c51e8bfc8143 0x3dc188809b0f6e)) (q (w 0xd2c777835d01fe 0x25b4124834305fa 0xc1a067c2bb110a 0x26c62c8bfd188a) (w 0x3fc23c831107d2 0xd0c17e834b1dde 0x71412888130492 0x5ac00482bb019e))) (q (q (w 0x2ec05b80390142 0x34f417c40cf802a 0x25c77783110052 0xa619e823103d6) (w 0xaec12884790f6a 0x3fc01440d382d6 0x34c0e288851e22 0x2dc0678133025a)) (q (w 0x5415d80390176 0x11bc15b838a8053 0x34442b4845d08d2 0x1ecc05680ff012e) (w 0xbe4096813304fa 0x10a05bc2bb06c6 0x4cc18887b301fe 0x10e05b800d025a)))) (q (q (q (w 0x2de3fa81b31081 0x4f42578fcd1099 0x8c406d800510ae 0x19ac15840bb8576) (w 0x4e442880bb091e 0x217c42784851096 0xa405080090366 0x5405b8311020a)) (q (w 0x4e45f88804819f 0x1fc440b823108f2 0xaec082816b019e 0xa402180b70622) (w 0x2132069c0150012 0x11bc05d885d0e1e 0x28f442880c508e6 0x13402383bd109e))) (q (q (w 0x33c42582570272 0x4141388307090a 0x140d9885710b2 0x28401480430b66) (w 0x44442a40bb802a 0x11c07340cf8cca 0x217423984af018a 0x9fc067813d01f2)) (q (w 0x541a782850516 0x1442b800910c6 0x21742208514819f 0x213431180e700da) (w 0x212c0988851095e 0x4f40028857020a 0x3542528b8281ab 0xbe417d827d050e))))) (q (q (q (q (w 0xb9c08680cf077a 0x6cc05d83310622 0x10c2d980b70576 0x2de00a80a10052) (w 0x204436b8d3503b5 0x8c4086833101f2 0x5ac15d847900e2 0x4f41ab80051016)) (q (w 0x424301886480e3 0x1104239846f1022 0x2ee09e880b102e 0x143c05d827f0189) (w 0x11c1de80d3100a 0x1c40018139009a 0x205c1ab85b3000a 0xa402180b70fe2))) (q (q (w 0x11e00480150142 0x14405850f0335 0x1f2423c839c809b 0x204402688050272) (w 0x205c02380c11c5a 0x10c2d980b70fe2 0x2840b580150012 0x2fbc40040438052)) (q (w 0x89c38b84af14a6 0xbe42c2829b03f2 0x3bbc0ec8809027a 0xcf4189836d073a) (w 0x4b440284790f6a 0x202c3f881370266 0x204c3e38005036a 0x5ac00a82bb04a2)))) (q (q (q (w 0x11e02180290142 0xdb418780d90fc1 0x4cc09687cd01fe 0x11c0e086290fd2) (w 0xa405082bb0086 0x129432587dc8087 0x3bbc1f487db0fc2 0x18a43f48249039a)) (q (w 0x10c01480a10382 0x3bbc1f48aac808f 0x9240da87f1118a 0x11c12888130f8e) (w 0x11e02180a1002a 0x1b5c0628d351889 0x1c5c113404d88e6 0x20442c5829d08ee))) (q (q (w 0xc1c09e81d9009a 0xc44024804f0416 0xd3c07f847903f2 0xd0c40582fd0696) (w 0x204c40b80050492 0x5400482bb04a2 0x10c01480a102d6 0x180c39f404d808e)) (q (w 0x215c42e8851047a 0x1294084884d10c6 0x26c220846f1dde 0x4f45f980bd018a) (w 0x1ecc024804f0416 0x3dc07f80050012 0x292027c311060e 0x34d410e83c3182e))))))) (q (q (q (q (q (q (w 0x13c23986d71c5a 0xbf41a58311060e 0x141248343039a 0x10c01480090576) (w 0x13e02681b3008e 0xc4410784851239 0x85c44c83631dde 0x2d3462281de80e3)) (q (w 0x3bbc18883e918b2 0xe5c4e4821706c6 0x226403880030152 0x1340d9804f10be) (w 0x2840148043008e 0x11dc3d340038576 0x245ff83428053 0x5400180530266))) (q (q (w 0x6ec00187d88087 0xc140f68920808f 0x3bbc32e87fd067e 0x156c09b834b042e) (w 0xc029804704a2 0x23c0724047802a 0x28c25284af032a 0x54001804708fe)) (q (w 0x31c2398836809b 0x9ac07c8099004e 0x18cc1a78eef0906 0xaec10083cb0662) (w 0x9e09e8831103a 0xaec17e834b0439 0x3cec0028026809f 0x20a2013c005009e)))) (q (q (q (w 0x38b441b858900ba 0x20ac0be80270182 0x129400288311066 0x1340dd8165107a) (w 0x28c021804708fe 0x54004800300a6 0x11fc0dd87d88007 0x5b400a800304aa)) (q (w 0x54001825508fe 0x13c42f884f8804f 0x95400a83388087 0xed421f40478006) (w 0x13442208601016a 0x39c41b5862b04da 0x2ac414e85e30bf2 0x15d401685d4809b))) (q (q (w 0xb4c4e284a30dde 0x193c176834f04aa 0x148c04d88aa809f 0x14e55887ed1042) (w 0x2e4c02988a3009d 0x11c0e086510bfe 0x9c0218519049e 0xb4c09e859f0012)) (q (w 0x1594026404f8006 0x4f42cf804f1c92 0xc27882e705a6 0xa3a026c0270a32) (w 0xb3c0258b4d04de 0x26c2a282250152 0x272429184a31dd6 0x1464558804d0fd2))))) (q (q (q (q (w 0x70412a82d3002a 0x93c27882e7008e 0xbbc013804304a6 0x1984075404b8006) (w 0x12c026c093012a 0x11c0e0800304aa 0xc12a80d1004e 0xc02025c0270086)) (q (w 0x13409985191ab2 0xf615d803d09a2 0xf8404a809b103d 0x193c2688b290ba6) (w 0x7b42fa80e31822 0x12c01e8897005a 0xb4c15d824f0086 0x11c0e0800304aa))) (q (q (w 0x177a01ec02709e2 0x140c1d68187005e 0xbe27882e709a2 0x13428c81c91e3d) (w 0xf415d802f0266 0xc12a82d3002a 0x3401380470382 0xf638f8898805f)) (q (w 0x3fc3c6809b0309 0x13a40ac83fb0172 0x10e28c812f026e 0x2a404880e10981) (w 0x3ec31f80c718fe 0x1e3404d8473055a 0xf404a84a30a32 0xc1698255002a)))) (q (q (q (w 0xf602381c1004e 0xb7c4ba80fb0981 0x1304052891c8097 0x114c04e8cf70622) (w 0xc0412e878b0096 0x622025c4730576 0x18fc63f81970f16 0x3bbc188809b055a)) (q (w 0x12a026c47306c6 0x12e02684c11e52 0x2b42b4809d08a5 0x13e239831102ee) (w 0x2bc79483cd0205 0x13bc3c5845304ba 0x3dc0c3405388e6 0x13c029804b02aa))) (q (q (w 0x682025c7e9009a 0x63a026c1a505de 0x11c0e0804b005e 0xf40018255004e) (w 0xf43948898807b 0xf6017800304aa 0x176c02680a90085 0x10e12a81590a26)) (q (w 0x9b423487210979 0x3412a82b70086 0x1e3413483ac8087 0x5e40ba84bd0186) (w 0x113c22e804d02f6 0x54021851d015e 0x1b64006802705a6 0x954017803d0012)))))) (q (q (q (q (q (w 0x2041fa40438006 0x5540bc80bf103e 0x1474057844f009a 0x164c1f7404b88de) (w 0x13440c281550332 0x9b42a2809d0372 0x11bc2b5804b056e 0x1b6400680270086)) (q (w 0xbc0018255007a 0x7f43f440098012 0xc12a802f0012 0x71400780470382) (w 0x16ca004c003008e 0xc12a8009003a 0x19844934003802a 0x3e33e82328013))) (q (q (w 0x4f200ac66111e9 0x4943d0401d8b9a 0xbe3668142804f 0x9e201ec00519c5) (w 0x1b2426440438b16 0x46008815a808f 0x18d2025c41f03e9 0x1a6c302404d801a)) (q (w 0x14e3648084809f 0xaec16e8a631231 0x1c618a813c80bb 0x4f2040c5cb0279) (w 0xaac09e40858552 0x2460c9813c811f 0x4f204ac5c50279 0x16bc09e40998b82)))) (q (q (q (w 0x2962e3813c8143 0x4f205ac5bb0279 0xabc09e40b78616 0x2ee152813c8173) (w 0x4f205ec2a30279 0x22c09e4087810e 0x236046813c8117 0x4f2041c0830279)) (q (w 0x1d409e407f80fe 0x3060f2813c80eb 0x4f2067c3090279 0x81409e40d185a6) (w 0x356103813c81a7 0x4f206cc2090279 0x7a409e40db83c6 0x39611d813c81c3))) (q (q (w 0x4f2073c20b0279 0x19c09e40e985a2 0x3de121813c80cf 0x86207cc2450279) (w 0x8840f940ff8442 0x41e11085d48207 0x154a030c22100c1 0x4fc128410983ce)) (q (w 0x422080728223 0xa1407f4073810e 0x122402f884481ff 0x46e07387b28233) (w 0x97a091c3d90941 0x252a047c08f0176 0xe5479941278cde 0x1b1c07740e181c2))))) (q (q (q (q (w 0x31c02280c281df 0x31e04a8f56808b 0x193432480df0039 0x3f406082c2803b) (w 0x37e044893e8183 0x4b614c821f0251 0xb0417f80d304bd 0x73a098c9191496)) (q (w 0x3f6c3d941338102 0x68c0d3815502ae 0x4e60f38402826f 0x20c072824d0f65) (w 0x20442440e580f2 0xcfc2078144827b 0x19f42f7800f0d3a 0x50e3ba85488283))) (q (q (w 0x12412f80910531 0x294c618404981aa 0x31e444f41458f4e 0x193c047854f1ba2) (w 0x34515841d0646 0x22e2047c0990bd2 0x15b2019c03306de 0x11b46e8414996be)) (q (w 0x2640f3804f02af 0xdc081415b801a 0x17a4016803e806f 0x12602480f68207) (w 0x9ea0afc51b04d9 0x59e06d809b010a 0x36e2fa80db0aa1 0xc120b4c0830f65)))) (q (q (q (w 0x17419f81758122 0x176074812b087a 0x3d608e80f507e5 0xfcc23380fd0235) (w 0x5d207ac0e901ea 0x1eca07ec0d10606 0x39c1008231019a 0x15ec17c80d3067e)) (q (w 0x34415d80fd0262 0x19c436f82770cc6 0x37c4a840cd801a 0x3f4116811681cf) (w 0x344006867d068a 0x9dc3318bb5022f 0xb9c40c40cd819a 0x136c36187590a56))) (q (q (w 0x18c41e986010bc6 0x19c41a783711cc2 0x113433e87ad0f3a 0x24424d411b837e) (w 0x3ad40428412823b 0x544749824107ee 0x19f40e387db010e 0x216074800d129a)) (q (w 0x13946c3811d1051 0x21434586df037e 0x1a9c3388cbd024a 0x6dc42780e9001a) (w 0x2042c6630cc2 0x1134042893d038e 0x198449389431292 0x1e9c3d789b915ae)))))))) (q (q (q (q (q (q (q (w 0x4fc06680c90ce6 0x633884bf104a 0x26cc32d82db0285 0x9b4290847b08ea) (w 0x17436383a90282 0x176088867d111a 0x33c09c814701e9 0x10ac11a826c810b)) (q (w 0x33e0a0826c819b 0x176000866300b9 0x2ec02481690531 0x264120849b0b4e) (w 0x1260f380e9049a 0x1de202ec05d1769 0xe8c15d8a4b00ee 0x1de1d380e9010a))) (q (q (w 0x6fc3ed80731051 0xff456b884f038e 0x19cc3d387af1372 0x21f4331807711ca) (w 0x2ed449e813f0b1a 0x249c4a1800100ba 0x71440140018cc2 0x2094330800100bb)) (q (w 0x30c68886f68003 0xcfc0b282930d3e 0x3814146843106ea 0x1d543ae83b7069e) (w 0x34364867d0de2 0x274055826c80e7 0x9b2022c045018a 0x11404ec46908ba)))) (q (q (q (w 0x2ae2538000808b 0x1ec439e80731769 0x32405588030ce6 0x1ce00086610cc6) (w 0x200c32e81d51299 0x40398331094e 0x45c47240738cc2 0x2ed449e86c900be)) (q (w 0x198449380730cc6 0x229c1b740738002 0xdbc04740ab9172 0x14e3678053111a) (w 0x2ae28b86cf0155 0x1cc5da866300a5 0x14e330887d0002 0x24f443e866300ed))) (q (q (w 0xd6a03bcbb511ca 0x120207ac93d00be 0x1da088c0e9023a 0x2e246a8407781ea) (w 0x1e9c4728bb50fca 0x1dc40186151b56 0x250c029893d074a 0x40398661124e)) (q (w 0x14e0fc80f68003 0x9b429084eb0291 0x1b1c44680ef1cfa 0x8d410a826c80e7) (w 0x3be2fa816680ef 0xcfa07ac52104d9 0x1f2417c820101a6 0x34407e89190af6))))) (q (q (q (q (w 0xa0413640d18576 0x10840778ab10902 0xba2069c67d05ce 0x1524136852108ea) (w 0x223436380410282 0xd8475a40ef8752 0x3de00686bf19c6 0x133409181350f65)) (q (w 0x3dc32786510212 0x22c29580a5025e 0x3f6251800081ef 0x26c06280bd0901) (w 0x2f6045881f0152 0x4b208bc67d076d 0x3a424d812901aa 0x2ec14c408d811a))) (q (q (w 0x71c06987da8177 0x70c3ed40d390fa 0x213c06986df01ee 0x19cc3d886f91a16) (w 0x2940f3808d1006 0x21f433180010ce2 0x24fc4a189490b0e 0x34e490866111ca)) (q (w 0x198c06980d11769 0x24fc5b5866110fa 0x2ed2068c0fd0cc2 0x198c00080d101de) (w 0x232068c66110fa 0x248405281e7010a 0x198443e86630002 0x21606886710976)))) (q (q (q (w 0x2cc00880e10f65 0x22c07580bd0a3e 0x6cc3ed884f08de 0x200c0b5887d0382) (w 0x21449080a50962 0x4633086630002 0x198400886791051 0x20a417980010962)) (q (w 0x2ed2008c6610022 0x44490887d0082 0x600086630cc2 0x1d2c1d98655004d) (w 0x1fcc34b82c28023 0x2162a381e70aa2 0x1ecc12f86191d21 0x30415c82bd0122))) (q (q (w 0x9043238379093e 0x9b2045c0e905ce 0x223436381410c1a 0x2ae407a849c811b) (w 0x79c042874b0fe6 0x77a042c5470142 0x1b240194091857a 0x229c06740338a2e)) (q (w 0x17c50140a58d9e 0x401689208167 0x214490402d8cc6 0x4255866301d2) (w 0x24fc02e8bb5005a 0x19c425b402d8cc2 0x20a4045805c810b 0x1984331800d037e)))))) (q (q (q (q (q (w 0xb40428001016a 0xb65da8661127e 0xf5c30f81ad109d 0x1b241ff836f022e) (w 0x198c000800d0ce2 0x65da8661005a 0x2ed2016c08d1769 0x2161fe884f063a)) (q (w 0x38a045c5f3139d 0x4401381070cb2 0x7642d340118766 0x7e4142825f044e) (w 0x1204008826c816b 0x461208ab10a12 0x4205ecc9700d1 0x3ec31e4011867e))) (q (q (w 0x3461c087f2819f 0x2b7a069c4d10771 0x1b2408b40e1857a 0x3be533826c81c7) (w 0x239407ac6630005 0x10c02b40f78cc2 0x44130894303fe 0x46c1b48eb507ce)) (q (w 0x14244938077089a 0x20a451d82e70956 0x213c3ed8125037e 0x1be43ce81b7038e) (w 0x19cc3d887ad0e7a 0x167c4a2800d0ce2 0x2534000894901ee 0x174330893f0cc6)))) (q (q (q (w 0x4632e8661127e 0xcfc0ff8b9b1425 0xa74300828d1286 0x1b243ae87550066) (w 0x25242cf800d129a 0x4400080f70cc2 0x39e2008c65d0cc6 0x34743a4836b0812)) (q (w 0x6c37086e7089a 0x3b540788d731c7e 0x2b9c37c829d03fe 0x2b5c3d389b90f62) (w 0x19cc3d6879d0f5e 0xf1425b401b8b3e 0x3ba019c0110ce2 0xcc4938383056a))) (q (q (w 0xb9c284801b1286 0x6fc42788291476 0x1f6c07a88e5036e 0x23fc4a2894d038e) (w 0x198c09f893f127a 0x433089490022 0xb94401401b8cba 0x2a00dc6610036)) (q (w 0x2392005c01b0cc6 0x4449e800b0166 0x2e330801b0a66 0x200c33180e30e21) (w 0x198400d894d0016 0x1d8c07f400b8cba 0x184c19f4011888a 0x213a00dc775011a))))) (q (q (q (q (w 0x1b1c63180730b2e 0x23940058bb5001a 0x198c0a040338cc2 0x2c006894d0d8e) (w 0x1484136865d0cc2 0x512019c0330a4e 0x2c5da8c610c02 0x186a021c0010ce6)) (q (w 0x19cc0218cbd06a6 0xcc00086610d4e 0x1df2019c6611286 0x198c003404386ce) (w 0x9b2003c66111ca 0xaf4197800f02c2 0x1f9c19f8eb509c6 0x1b1c6c28663074e))) (q (q (w 0x213c005800d0cfa 0x19cc3d3800707fa 0x2ed43308033127a 0xb6c2ae81a880af) (w 0x1044a0800f003a 0x3436385ef0cc6 0x1e9c5298661127e 0x249c5da800b08c6)) (q (w 0x14942968d1d04da 0xff4427805709fe 0x24f433987a7000e 0x1e33089430066) (w 0x24fc5da8043187d 0x1984472800b000e 0x34016893c801f 0x2c003860b0cc2)))) (q (q (q (w 0x1e9c33180850cc6 0x1984005800d0ce6 0xe8a003c00f000e 0x198c5da80a50a22) (w 0x2394003800b001a 0x138c132400f8cc2 0x24f459a884f080a 0x7fc33183a70156)) (q (w 0x2c3678001001a 0x19844a687b10df2 0x123433180a4803b 0x344a6801d1286) (w 0x19cc00580070cc2 0x2502003c65d001e 0x163c4a185990456 0x3e3308001000e))) (q (q (w 0x3c0088c3f1769 0x250c00585991282 0x198400080070b1e 0x1e09a8dec8003) (w 0x2e03a807f0f65 0xcc41b98d7d0d49 0x462268e84801f 0x25c04d8eb5026d)) (q (w 0x71472c401d801a 0xb6093866f0912 0xce40585891001 0x19ea020c0a10aa1) (w 0x34dc4a04043812a 0xdc2a740578cda 0x17a420e864f1ba2 0x17618688e4806f))))))) (q (q (q (q (q (q (w 0xde36885bd006d 0x24fa039c6ef12c9 0x11da016c02d094a 0x19bc016407586aa) (w 0x1d603a8798805b 0x252a03bc3eb0a75 0x2fa016c66f005a 0x97a03fc21b077e)) (q (w 0x3419f4085801a 0x26e0068dae811b 0x11a052c00d0935 0x340254047801a) (w 0x2ae0068b528097 0x25d2059c00d0b9d 0x3420f40ef801a 0x3d60068eb481e3))) (q (q (w 0x13a037c00d00dd 0x3433a404f801a 0x126006804881ef 0x2d207ec00d0221) (w 0x3400d40b5801a 0x10b457e891c801b 0x55460f80c5012e 0x9640d089ff01da)) (q (w 0x6e0928529015e 0x25e4bd85e92025 0x39a207fc5f501e9 0x19a44c4410798d2) (w 0x7e00f88e48223 0x7da020c5470081 0x1f426a41178c4a 0x2b40b0808480fb)))) (q (q (q (w 0x9640d381a31122 0x16441d28114815b 0x46e74b8e98822b 0x27a44a48f4b1285) (w 0xb40cf411d800a 0x231a091c02d01ce 0x1c6a091c123005a 0x4ec402412b805a)) (q (w 0x2dc02180ca8263 0x1a0411f41378da6 0x19a40168533024e 0x252209cc1bb0246) (w 0x5f411f413b8112 0x48c093802d0a66 0x257a091c6690272 0x1d0c1c741398202))) (q (q (w 0x1d343ad80630e9e 0x142c22487070e2e 0x66c30385151aa2 0x18e03683a50b16) (w 0x49c09c814d05c9 0x10c2b84141805a 0x1c408e822f0d8a 0x4e40a6894d032a)) (q (w 0x29a08ec127005a 0x134336864301fe 0x6dc117884f0d8a 0x65400f811d07d6) (w 0x2534372893f0282 0x4e40a68123000a 0x5344a4802d024e 0x13601681270272))))) (q (q (q (q (w 0xbc037808b02bd 0x44c0b7806f845e 0x12bc493813711ca 0x14299807309e2) (w 0x534026810d0246 0x22e01681270272 0x13fc3ed80ef109d 0x66c37f81b3020a)) (q (w 0xa7447f894500c6 0x32c055824f00de 0x13c449383ab0eda 0x48c002853300e6) (w 0x2524026810d0da6 0xb40938139029a 0x13409384af0116 0xb4026810d0d02))) (q (q (w 0x2244a7404d824e 0x7e00f880280c7 0x19ea026c6690099 0x193c6e8406f816e) (w 0xad4059408b883a 0x23a053c15d1a1e 0x134016816f03a2 0x14cc09382eb078a)) (q (w 0x101c093408f85ca 0x239404780ab85ca 0x49c026808100de 0x23e044812a80df) (w 0x1b44028406f80de 0x19a4093804d00de 0x714039811080a3 0x832037c127000a)))) (q (q (q (w 0x4ac03783ab0cd2 0x1b94088406f80a2 0x1ce0938005005a 0x4ac11b866f11c9) (w 0x101c422407380e6 0x1cc334814d047e 0xb4093812b00de 0x18c337805680df)) (q (w 0x134030806f0256 0x15e09f8051024e 0xda030c76d108d 0x49c414838d0692) (w 0x13480d81bb009a 0x15c01680cb00a2 0x71449f8127078a 0x2ac337802d118e))) (q (q (w 0x49a01bc12b0112 0x45c14c405187be 0x1f6c0438d390172 0x396c4a68d43038e) (w 0x6fc33481051052 0x200c00f80710de6 0x4c43138005129e 0x134040802d006e)) (q (w 0x405c00f4057824e 0x49c037c0051286 0xb401b813100ae 0x1c40994057929e) (w 0x13401b80571006 0x29c5b54071824e 0x80c42788c70d96 0x15c0388051003e)))))) (q (q (q (q (q (w 0xdc098804d024e 0x7e01b89eb005a 0x7c07385e11005 0x4c200fc02d006e) (w 0x23c00f402d8112 0x3ac3ed401f8cc6 0x269a01bc829109e 0xe845e3404d8002)) (q (w 0xe14114832b03f2 0x17a42498d8303b2 0x1ec4573806d0b46 0x443140518472) (w 0x1b6000897080af 0x1eca038c09902ad 0x5344934007800e 0x411740739252))) (q (q (w 0x21e000893a8103 0x253a047c0011079 0x96c4af40a78002 0x39e424583888157) (w 0x4603a80108167 0x38203ac5a30e69 0xa205bc085003e 0xa05cc67306aa)) (q (w 0x2640454003803e 0x22e00f81e70daa 0x38600f82db193d 0x10e00f80670085) (w 0x5645b8846b02a5 0x3ae0d089ff01da 0xf42077c60104c5 0x1c5c03282290046)))) (q (q (q (w 0x3a419c40238e9a 0x20c0964065803e 0x24404240ff8f66 0x4a419480d5011a) (w 0x24600f80790532 0x30409480d90119 0x2443d980ff0106 0x2daa041c01f049a)) (q (w 0x1ff424f87610cc2 0x1c9400f806503ce 0x252c33387fc8123 0x246048833881ab) (w 0x253c49380751285 0x1ff45da86b880eb 0x40c07787a68223 0x253c49380750472))) (q (q (w 0x324c04240ef803e 0x14c430782cd022f 0x17a40b181030926 0x1984077411d803e) (w 0x1fa2077c4ab04ee 0x1d4c7d6802b0866 0x1cb41c280310736 0x155432084f31922)) (q (w 0x28b461a8a711ba2 0x90417382bf0cae 0x1d8400f89370bd2 0xc649b859103fe) (w 0x2c422f814f0189 0x33d404d826d054e 0x13cc62780ea8137 0x1ecc04d807d0152))))) (q (q (q (q (w 0x25c0db885f025e 0xb3c0f685e90a96 0xc40f8811f059a 0x4744c381c70fd2) (w 0x1d8400f88f5134a 0x24408880ef0956 0x400680d48063 0x1d2018c01f0062)) (q (w 0x17a458980758cc2 0x403a40978002 0x183c046811680eb 0x7b403a81630206) (w 0x12ac5da85e9012e 0x35403ac277003e 0x14043f440978122 0xde40f887b3038e))) (q (q (w 0x1d8400f8241093e 0x2440188075012e 0x5b2018c3390296 0x3a03ac2130956) (w 0x11342a38829017a 0x18045dc81bf07ce 0x1aac493894903f2 0x1be439e866114e2)) (q (w 0x1e743d389d30f62 0xd5460586730f5a 0x2ed429980010dba 0x3e048803100ea) (w 0x194429481f1000d 0x28b434f8069057e 0x904173812f0eb2 0x178c7de8007803e)))) (q (q (q (w 0x11340db836b00ae 0x3c40b89a1010e 0x1e7429980010dba 0x2ed460586730f5a) (w 0x84c048803100ea 0x2904409400f84ee 0x2b9c05a4057801e 0x9b43d180ad0036)) (q (w 0x17d42f9836b189e 0x1c21c807d0bc6 0x6fc41c8241025e 0x267414e81c70fd2) (w 0x49429986a70dba 0x217c33387fd003e 0x252c2d08813036e 0x4002003c99d089a))) (q (q (w 0x53c21b81ef004a 0x16435d80270f66 0x29432986570cb2 0x361c0f680cf01f6) (w 0x14ac092812f09ca 0x230c00f824112ba 0x14cc36f81bf1072 0x1f403f401b9026)) (q (w 0x19643f4802703c2 0x3d415f81c7013e 0x1ecc13680cd03e2 0x2ac409780590a12) (w 0x2574092824105ce 0x6dc42f8761003e 0x24dc00389a50036 0x3c409895d00ae))))))))) (q (q (q (q (q (q (q (w 0x232003c0910062 0x3fc1c080790176 0x93404c84931ba2 0x3e5da801f03ce) (w 0x84354401b80ca 0x861aa86731d9e 0x37e40be83312025 0x309c39e873b037e)) (q (w 0x285c0fc82230f8a 0x163c3548391151a 0xd5428285bf0042 0x122432e87bd0bd2) (w 0x1aa42d48020804b 0x9403990170b46 0x9dc244865d0f7a 0x840408bb48043))) (q (q (w 0x6e00384890036 0x1ef40a6849f16d5 0x7c07481e70912 0x167c2d240218cba) (w 0x122432e87bd0f86 0x8413b87cf0a0a 0x5c400080070036 0x71400387d1000e)) (q (w 0x268c006895c800f 0x3600f894b029a 0x1ff200dc4b51005 0x29b46a140218242) (w 0x9600f87fd1292 0x7c80d84ad0361 0x4c401087fd06fe 0x1c3388025029a)))) (q (q (q (w 0x9417a8006804b 0x1bc0248b6a804f 0x12b43168927129e 0x199c00f81af1a6e) (w 0x2b0c0038025004e 0x960128561004a 0x92013c0d10585 0x3d2c5b64025838a)) (q (w 0xc64f386710a76 0x213c13e80fd16d5 0x1e40db82990252 0x79c04a824d01fe) (w 0x1c4018a6d000a 0x2d8c08a4049803e 0x28ec2568131090e 0x1134024829d037e))) (q (q (w 0xc44a784b5124e 0x19c429d8a6d1006 0xc600f8007004a 0x82013c01f004d) (w 0x8601880070cce 0x9a024c4ad000d 0x7c0f38067012a 0x205c362810680af)) (q (w 0xb8417380570022 0x202c01988010072 0x1ff40a681310092 0x1c33880050a66) (w 0x7c0108031004a 0x1fea008c0310cce 0x19c401680110092 0x1e00888e5000e))))) (q (q (q (q (w 0x1a008c14d0271 0x3a40074007838a 0x1cd2007c01f1006 0x29c00780218b1e) (w 0x962598802801f 0x384042860f0205 0x7c29887fd0daa 0x252c00789430cba)) (q (w 0x1c4a4893f004a 0xb600f8230801f 0xaf2018c01f057d 0x7c0f64039803e) (w 0x16600f82e68093 0x4ba032c01f0631 0x7c1d84069803e 0x1e600f843480eb))) (q (q (w 0x12a023c01f008d 0x7c078404b803e 0xfe00f803e80fb 0x90203fc01f0a61) (w 0x7c2604081803e 0x13e00f804e810f 0x19a046c01f0211 0x7c0f34067803e)) (q (w 0x25e00f80e88123 0x30204dc01f01c9 0x7c0ad409f803e 0x2b600f80d2814b) (w 0xd200fc01f01c5 0x53405584ad094e 0x204a055c007001e 0x201c0ca84a50cc2)))) (q (q (q (w 0x3c3fe80070156 0x2c6252899c8157 0x3e00786670155 0xd64b280050069) (w 0x1fc01f860f0109 0x20c34b8026807f 0x24404b80410142 0x1060038824804f)) (q (w 0x12a480d80590145 0x1c49f8f55027e 0x3c4b5804112da 0x1c2b7407f800e) (w 0x1044b6807f0022 0x29203fc007127e 0x1b54045826508b6 0x116c0274083929a))) (q (q (w 0x1b54045807106de 0x129446880990122 0x42c395404f80fe 0x1294392407186aa) (w 0xda027c04f00fe 0x11fa01bc94d0376 0x129401089a300f2 0x1444934021827e)) (q (w 0x128c330894d1286 0x38401f40518042 0x261c4d185e90daa 0x86252802100a2) (w 0x13403c81bb011d 0xfc00689a4807f 0x1974006c4a50042 0x1ae4007807f009e)))))) (q (q (q (q (q (w 0x1fc027800d094a 0x198406e400d801e 0x43e7825b00be 0x34007807f176a) (w 0x14ec1d584068003 0x96c04980190106 0x1b5c02140198f7a 0x3400080190d72)) (q (w 0x252a010c00f00fe 0x400c8667095e 0xfe007807f001a 0x199c021c4e71279) (w 0xfc14f800f009b 0x3400080190042 0xebc000c00f00fe 0x36000807f0162))) (q (q (w 0x4006813b12b5 0x3625280148003 0x4472800711d2 0x3c3b68f52801f) (w 0x2592000c00111ca 0x24ac0138db10052 0x425684ab12da 0xd2007c00706aa)) (q (w 0x1ff4007801587d6 0x1c4038001127e 0x3e003893f0cce 0x24ac02084a912d9) (w 0x1641cc4019800e 0xf14020896d00ae 0x3e00780070032 0x25b400283eb12c9)))) (q (q (q (w 0x5400040198082 0x1c4b7800f127e 0x2540338780801f 0x1a9c313804112da) (w 0x400780070d16 0x3e00380010032 0x1c4a8800701bd 0x200c253800f801e)) (q (w 0x129c40940158cc2 0x3c00a84a50033 0x86251800e802b 0x189c06480b90001) (w 0x8638580210002 0x12941aa803b0001 0x3b2013c021001e 0x2c3d980450152))) (q (q (w 0x2ac403480871ae2 0x11fc28c84f100b2 0x7043f4807110be 0x9c3e287bf0df2) (w 0x4fc35389a306aa 0x3c2528021002a 0x3c25280210d72 0x21401c80308017)) (q (w 0x15d40fc86fa804f 0xd6408740298c02 0xa5c0148267116a 0x274c3d8873d06aa) (w 0x19143d6879d0f4e 0xf3c004859d1b62 0x5c2f180150912 0x2442a884170736))))) (q (q (q (q (w 0x234000800f0946 0x2600585470142 0xecc06c80b70af1 0x5e2ac85730aea) (w 0x9e03a80d9004d 0x9c796828301f1 0x244d180db002e 0xe6c01587f3094a)) (q (w 0x128c0488551082e 0x4313800f0d4e 0x2c2a380a1011a 0x2600784a50e4a) (w 0x2e40084b3126d 0x200bc4a5130d 0x3c00b800907d6 0x8fc4d140178042))) (q (q (w 0x30c0b9802c8043 0x4d432c81a101da 0x2b404e8dcf0152 0xda013c5191562) (w 0x3c0d981c10cc2 0x9c6f54029802a 0x217c09f888f00b2 0x1400486a70366)) (q (w 0xa4010847f001e 0x140038015027e 0xa7c32e8015802e 0x400a800907d6) (w 0x249c258855a8013 0x198449e89270b72 0x24a00ac009001e 0x2433387bd0022)))) (q (q (q (w 0x5600780150816 0x257200bc29300a5 0x24109402785c6 0xa408c8bb48053) (w 0x2403d8015000e 0xd5400b85628053 0x202c3018017833a 0x162400b402b8066)) (q (w 0x19c33880270c06 0x224089853a802f 0xcc4259802b002e 0x19c404a806700ae) (w 0x40488029000a 0x541e28009001e 0x1ef41f586e4801f 0x240078029000a))) (q (q (w 0x19c403b40098002 0x400780290cce 0x29c4a540098012 0x56036896c801f) (w 0x3a00bc667001d 0x52013c0090cc2 0x9c4ae80070032 0x5c01040198012)) (q (w 0x2400a89a5003e 0x646a98007004e 0x2400783e3004e 0x25c45268f54802b) (w 0x19c04a8007127e 0x258200bc009002a 0x5c252886d00c6 0x2400a809500ce))))))) (q (q (q (q (q (q (w 0x1ac2288114802f 0x7e25680148033 0x52009c0070026 0x12c7aa40218952) (w 0x214c29581050dd2 0x5400489710026 0x1c5c54e8007127e 0x7fc010892b15a6)) (q (w 0x5400289650b16 0x1c14e801f100e 0x3d5200fc0170002 0x4313801f01ee) (w 0x214c295893f002a 0x1c00489710026 0x205a009c015094a 0x39c00a80090966))) (q (q (w 0x46a00fc0070026 0x97405f834f00b6 0x7fc15b801d015e 0x304401e401d8a3e) (w 0x13ec1f685f7082a 0x13942a28049003a 0xa7400c87c7013a 0x121c08284470a3e)) (q (w 0x202c0ca800b0066 0x1b3401784b3095e 0x1c0738131003e 0x1400b80010c4e) (w 0x600980150ce2 0x4c00a80070681 0x8bc19b894e8017 0x4c00a8009000e)))) (q (q (q (w 0x21441d5884c8013 0x6cc42b40198366 0x13411f40198032 0x42578019008e) (w 0x2400b80050026 0x35c00a80070016 0x1c00c8047047e 0x2425780010026)) (q (w 0x5400280170016 0x23a400688e48003 0x403080070002 0x197c4a540018006) (w 0x1e0008732800b 0x3292004c00118b9 0x24005c66b0002 0x3600081da8013))) (q (q (w 0x4e00084ad0921 0x4c25681c501e5 0x2600380090202 0x26004800104e9) (w 0x4e000877912f5 0x24009814d0009 0x2482002c0130cca 0x19c09e40138002)) (q (w 0x1400887fd1292 0x560e280090912 0x5200bc8930011 0x8dc4724015801a) (w 0x396c2e4801b00ca 0x1224008853b1292 0xeac47240198ce2 0x6403980cb00de))))) (q (q (q (q (w 0x19c424480110a76 0x54002800d0002 0x5c4f540158012 0x19c4008853b1e96) (w 0x242448015000a 0x5400188e4802b 0x2424480050022 0x160008275001a)) (q (w 0x254c00984a512f5 0x25f431b8001000a 0x260008ce90002 0x129464640138cbe) (w 0x5600280130012 0x2600480131919 0x434000816f0ed9 0x254c09c87508027))) (q (q (w 0x254c3328001002a 0x1200ac001002a 0x3400a84890026 0x542002c0030012) (w 0x1467840098102 0x12b409840138002 0x2daa00ac0070ce2 0x19c25980df0012)) (q (w 0x52004c015000e 0x26000800900aa 0x5e2448059033d 0x27c00b86650ff9) (w 0x24fc4a081b713ae 0x1c03384b3002a 0x1a004c0010012 0x76c0084015895a)))) (q (q (q (w 0x1c0048015002f 0x343fe40098002 0x4c004809b149a 0x200c004c00700ce) (w 0x340008aac801b 0x5ba004c1c50012 0x2534004893f094a 0x76c000800711ca)) (q (w 0x31c526400d8002 0x4411f84a512e2 0x24006800700ce 0x260068667000a) (w 0x253a006c07d18b9 0x24003800d000a 0x25fc335800d8002 0x2a008c001000a))) (q (q (w 0x24006801100fa 0x7ec0074009800e 0x12bc172400b800a 0x14005800f124e) (w 0x16dc05989a88017 0x294c56b8ac10046 0x121c26283a50f1e 0x23fc4a2800f1cb2)) (q (w 0x14ec0ff89410b06 0x40028009014e 0x3c49f805d038a 0x3a006c0050016) (w 0x460068005004a 0x14ec47284a50085 0x2c1e2800f014e 0x14004800d0022)))))) (q (w 0x476380038006 0x5c00384a5002a 0x8003000e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h64 h106 h108 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s2751470 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,Z1905,Z2806⟩,⟨⟨Z180,Z3998,Z180,Z180⟩,(R u85 Z1158 85),(R Z2112 u106 106),(R u121 Z3138 121)⟩,⟨⟨(R Z507 u106 106),(R Z4082 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,(R Z1393 u123 123),Z2383,Z3359⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,(R u101 (R u65 Z1703 65) 101),Z2649,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,Z1957,Z2855⟩,⟨⟨Z291,Z4016,Z291,Z291⟩,(R u32 Z1202 32),(R Z2222 u123 123),(R Z3207 u122 122)⟩,⟨⟨Z543,Z4100,Z543,Z543⟩,(R u85 Z1481 85),Z2420,Z3521⟩,⟨⟨(R Z772 u80 80),Z4164,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1765,Z2666,Z3831⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3962,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1036,Z2011,Z2903⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,(R u121 Z1274 121),Z2276,(R Z3262 u123 123)⟩,⟨⟨(R u16 Z566 16),(R Z4116 u106 106),(R u16 Z566 16),(R u16 Z566 16)⟩,Z1536,Z2475,Z3632⟩,⟨(R u32 (R u16 Z794 16) 32),Z1815,Z2686,Z3884⟩⟩,⟨⟨⟨Z155,Z3979,Z155,Z155⟩,Z1076,Z2048,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z466,Z4052,Z466,Z466⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2342,Z3317⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,Z1595,(R (R Z2615 u49 49) u59 59),Z3670⟩,⟨Z921,Z1856,(R u101 (R u85 Z2746 85) 101),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u37 Z1911 37),Z2815⟩,⟨⟨Z185,Z4002,Z185,Z185⟩,(R u85 Z1168 85),Z2170,Z3155⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,Z1428,Z2392,Z3434⟩,⟨⟨(R Z721 u80 80),Z4152,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1724,Z2653,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3950 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1013 u28 28),(R u37 Z1972 37),(R Z2880 u64 64)⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,Z1220,(R u108 Z2257 108),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,(R u85 Z1488 85),Z2426,Z3574⟩,⟨Z776,Z1785,Z2674,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3967,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1040,Z2023,Z2909⟩,⟨⟨(R u1 Z408 1),(R Z4039 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1316,(R u101 Z2307 101),Z3293⟩,⟨⟨(R u108 Z600 108),(R Z4120 u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1546,Z2537,Z3642⟩,⟨(R u16 Z799 16),Z1825,Z2690,Z3896⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,(R u85 Z1103 85),Z2052,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z474,Z4056,Z474,Z474⟩,Z1369,Z2359,Z3322⟩,⟨⟨(R Z670 u69 69),Z4136,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1599,Z2626,Z3712⟩,⟨Z925,Z1867,Z2790,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,(R u101 Z1934 101),Z2840⟩,⟨⟨Z191,Z4008,Z191,Z191⟩,Z1180,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3192⟩,⟨⟨Z521,Z4090,Z521,Z521⟩,Z1435,Z2411,Z3446⟩,⟨⟨Z761,Z4156,Z761,Z761⟩,Z1750,Z2657,Z3792⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,(R u101 Z1987 101),(R Z2885 u64 64)⟩,⟨⟨Z336,Z4025,Z336,Z336⟩,(R Z1229 u96 96),(R u108 Z2267 108),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z554,Z4108,Z554,Z554⟩,Z1500,Z2430,Z3579⟩,⟨(R u16 Z782 16),Z1801,Z2678,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3971,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1061 85),Z2030,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z441 65),Z4043,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1331,(R u101 Z2316 101),Z3301⟩,⟨⟨(R Z612 u80 80),Z4124,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u32 Z1558 32),(R Z2589 u122 122),Z3654⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1842 u44 44),Z2696,Z3901⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,(R u85 Z1107 85),Z2056,Z3052⟩,⟨⟨Z480,Z4060,Z480,Z480⟩,Z1375,Z2371,Z3331⟩,⟨⟨(R u16 Z687 16),Z4140,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u32 (R u16 Z1614 16) 32),Z2639,Z3721⟩,⟨Z929,(R u101 Z1891 101),Z2794,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3940,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u101 Z1938 101),Z2850⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,(R u32 Z1197 32),(R u108 Z2200 108),Z3200⟩,⟨⟨Z532,Z4096,Z532,Z532⟩,(R Z1445 u96 96),Z2415,Z3510⟩,⟨⟨Z765,Z4160,Z765,Z765⟩,(R Z1759 u106 106),Z2662,Z3826⟩⟩,⟨⟨⟨Z87,Z3958,Z87,Z87⟩,Z1028,(R u101 Z1997 101),Z2893⟩,⟨⟨(R Z349 u69 69),Z4030,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1234 u96 96),(R u108 (R Z2271 u106 106) 108),Z3252⟩,⟨⟨Z558,Z4112,Z558,Z558⟩,(R u32 Z1514 32),(R u108 Z2466 108),Z3616⟩,⟨(R u16 Z788 16),Z1811,Z2682,Z3880⟩⟩,⟨⟨⟨Z139,Z3975,Z139,Z139⟩,(R u85 Z1068 85),Z2044,(R u121 Z2944 121)⟩,⟨⟨Z455,Z4047,Z455,Z455⟩,(R Z1339 u122 122),Z2325,(R Z3312 u96 96)⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,Z1566,Z2594,Z3661⟩,⟨Z883,(R u108 Z1846 108),(R u37 (R u21 Z2716 21) 37),Z3906⟩⟩,⟨⟨⟨Z175,Z3994,Z175,Z175⟩,(R u85 Z1112 85),Z2060,(R u108 Z3098 108)⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,(R Z1389 u123 123),(R Z2378 u106 106),Z3339⟩,⟨⟨Z706,Z4144,Z706,Z706⟩,(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3737⟩,⟨Z936,(R u101 Z1896 101),Z2799,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3929 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R u37 Z1906 37),Z2811⟩,⟨⟨Z181,Z3999,Z181,Z181⟩,(R u85 Z1159 85),(R u58 Z2134 58),(R u121 Z3143 121)⟩,⟨⟨(R Z510 u106 106),Z4083,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1422,Z2387,Z3408⟩,⟨⟨(R Z718 u80 80),Z4149,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2650,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3945,(R u1 Z45 1),(R u1 Z45 1)⟩,Z996,Z1958,Z2856⟩,⟨⟨Z293,Z4017,Z293,Z293⟩,Z1214,(R u108 Z2254 108),(R Z3209 u122 122)⟩,⟨⟨Z544,Z4101,Z544,Z544⟩,(R u85 Z1482 85),Z2421,Z3522⟩,⟨⟨(R Z773 u80 80),Z4165,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1770,Z2667,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,Z2017,Z2906⟩,⟨⟨(R Z403 u80 80),Z4036,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R Z3263 u123 123)⟩,⟨⟨(R u16 Z576 16),(R Z4117 u106 106),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1543,(R u108 Z2478 108),Z3635⟩,⟨(R u16 Z795 16),Z1817,Z2687,Z3885⟩⟩,⟨⟨⟨Z156,Z3980,Z156,Z156⟩,(R u21 Z1081 21),Z2049,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z471,Z4053,Z471,Z471⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2347,Z3318⟩,⟨⟨(R Z666 u69 69),Z4133,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1596,(R (R Z2616 u49 49) u59 59),Z3680⟩,⟨Z922,(R u108 Z1858 108),Z2753,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u37 Z1913 37),Z2837⟩,⟨⟨Z186,Z4003,Z186,Z186⟩,(R u85 Z1169 85),Z2188,Z3158⟩,⟨⟨Z518,Z4087,Z518,Z518⟩,Z1429,Z2394,Z3436⟩,⟨⟨Z722,Z4153,Z722,Z722⟩,Z1726,Z2654,Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1014 u28 28),Z1983,(R Z2881 u64 64)⟩,⟨⟨Z333,Z4022,Z333,Z333⟩,Z1221,(R u108 Z2258 108),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z548,Z4105,Z548,Z548⟩,(R u85 Z1490 85),Z2427,Z3575⟩,⟨(R u16 Z778 16),Z1788,Z2675,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3968,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,Z2025,Z2910⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4040,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1322,(R u101 Z2310 101),Z3295⟩,⟨⟨(R u108 Z601 108),(R Z4121 u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,(R Z1547 u96 96),Z2541,Z3651⟩,⟨Z830,Z1831,Z2691,Z3897⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,(R u85 Z1104 85),Z2053,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z475,Z4057,Z475,Z475⟩,Z1370,Z2365,Z3325⟩,⟨⟨Z671,Z4137,Z671,Z671⟩,(R Z1600 u96 96),Z2627,Z3715⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),Z2791,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u101 Z1935 101),Z2841⟩,⟨⟨Z192,Z4009,Z192,Z192⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3193⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,Z1436,Z2412,Z3471⟩,⟨⟨Z762,Z4157,Z762,Z762⟩,Z1751,Z2659,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,(R u101 Z1988 101),Z2886⟩,⟨⟨Z343,Z4026,Z343,Z343⟩,(R Z1230 u96 96),(R u108 Z2268 108),Z3239⟩,⟨⟨Z555,Z4109,Z555,Z555⟩,(R u32 Z1501 32),Z2435,Z3602⟩,⟨(R u32 (R u16 Z783 16) 32),Z1808,Z2679,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),Z2031,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1336 u122 122),(R u101 Z2317 101),Z3302⟩,⟨⟨(R Z642 u5 5),Z4125,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u32 Z1559 32),(R Z2591 u122 122),Z3656⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1843 u44 44),Z2698,Z3902⟩⟩,⟨⟨⟨Z172,Z3991,Z172,Z172⟩,(R u85 Z1108 85),Z2057,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z486,Z4061,Z486,Z486⟩,Z1378,Z2375,Z3333⟩,⟨⟨Z702,Z4141,Z702,Z702⟩,(R u32 (R u16 Z1620 16) 32),(R Z2641 u123 123),Z3722⟩,⟨Z930,(R u101 Z1892 101),Z2796,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3941,(R u1 Z38 1),(R u1 Z38 1)⟩,Z984,(R u101 Z1939 101),Z2851⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u32 Z1199 32),(R u108 Z2201 108),Z3204⟩,⟨⟨Z539,Z4097,Z539,Z539⟩,(R u21 Z1449 21),Z2416,Z3512⟩,⟨⟨Z769,Z4161,Z769,Z769⟩,(R Z1760 u106 106),Z2663,Z3828⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z1031,(R u101 Z1998 101),Z2894⟩,⟨⟨(R Z352 u69 69),Z4031,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1265 121),(R u108 (R Z2272 u106 106) 108),(R Z3258 u123 123)⟩,⟨⟨Z560,Z4113,Z560,Z560⟩,Z1525,(R u108 Z2467 108),Z3617⟩,⟨(R u32 (R u16 Z789 16) 32),Z1812,Z2683,Z3881⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,(R u85 Z1069 85),Z2045,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,(R Z1340 u122 122),Z2329,(R Z3314 u96 96)⟩,⟨⟨Z650,Z4129,Z650,Z650⟩,Z1572,Z2600,Z3665⟩,⟨Z898,(R u108 Z1852 108),(R u101 (R u85 Z2736 85) 101),(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z177,(R Z3995 u106 106),Z177,Z177⟩,Z1128,(R u121 Z2102 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,(R Z1390 u123 123),(R Z2380 u106 106),Z3341⟩,⟨⟨Z707,Z4145,Z707,Z707⟩,(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3746⟩,⟨Z941,(R u101 Z1898 101),Z2802,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z967,(R u37 Z1907 37),Z2813⟩,⟨⟨Z183,Z4000,Z183,Z183⟩,(R u85 Z1166 85),Z2135,(R u121 Z3144 121)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,Z1423,Z2388,Z3412⟩,⟨⟨(R Z719 u80 80),Z4150,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1712,Z2651,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3948,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1010 u28 28),(R u37 Z1960 37),Z2858⟩,⟨⟨(R Z296 u69 69),Z4018,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1215,(R u108 Z2255 108),(R Z3210 u122 122)⟩,⟨⟨Z545,Z4102,Z545,Z545⟩,(R u85 Z1484 85),Z2424,Z3524⟩,⟨⟨(R Z774 u80 80),Z4166,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1773,Z2668,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3964,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,Z2019,Z2907⟩,⟨⟨(R Z404 u80 80),Z4037,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1280 121),(R (R Z2299 u41 41) u61 61),Z3291⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4118 u106 106),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1544,(R Z2485 u80 80),Z3639⟩,⟨(R u32 (R u16 Z796 16) 32),Z1818,Z2688,Z3886⟩⟩,⟨⟨⟨Z157,Z3981,Z157,Z157⟩,(R u21 Z1083 21),Z2050,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z472,(R Z4054 u106 106),Z472,Z472⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2353,Z3319⟩,⟨⟨(R Z668 u69 69),Z4134,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1597,(R (R Z2618 u49 49) u59 59),Z3707⟩,⟨Z923,(R u108 Z1859 108),Z2764,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,(R u101 Z1932 101),Z2838⟩,⟨⟨Z187,Z4004,Z187,Z187⟩,(R u85 Z1170 85),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u58 Z3176 58)⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,Z1430,Z2399,Z3437⟩,⟨⟨(R Z723 u80 80),Z4154,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1727,Z2655,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1015 u28 28),(R u101 Z1985 101),(R Z2883 u64 64)⟩,⟨⟨Z334,(R Z4023 u106 106),Z334,Z334⟩,Z1224,(R u108 Z2259 108),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z550,Z4106,Z550,Z550⟩,(R u85 Z1493 85),Z2428,Z3577⟩,⟨(R u32 (R u16 Z780 16) 32),Z1797,Z2676,Z3862⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3969,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2028,Z2911⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1325,(R u101 Z2311 101),Z3296⟩,⟨⟨(R u108 Z606 108),(R Z4122 u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1550 u96 96),Z2580,Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1839 u44 44),Z2692,Z3899⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,(R u85 Z1105 85),Z2054,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z477,Z4058,Z477,Z477⟩,Z1372,Z2369,Z3327⟩,⟨⟨(R u16 Z674 16),Z4138,(R u16 Z674 16),(R u16 Z674 16)⟩,(R Z1601 u96 96),Z2630,Z3716⟩,⟨Z927,(R u101 Z1889 101),Z2792,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,(R u101 Z1936 101),Z2842⟩,⟨⟨Z193,Z4010,Z193,Z193⟩,Z1189,(R u108 Z2197 108),Z3198⟩,⟨⟨Z528,Z4094,Z528,Z528⟩,Z1440,Z2413,Z3495⟩,⟨⟨Z763,Z4158,Z763,Z763⟩,Z1754,Z2660,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3956,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1020,(R u101 Z1995 101),Z2887⟩,⟨⟨Z344,Z4027,Z344,Z344⟩,(R Z1232 u96 96),(R u108 Z2269 108),Z3246⟩,⟨⟨Z556,Z4110,Z556,Z556⟩,(R u32 Z1503 32),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨(R u32 (R u16 Z785 16) 32),Z1809,Z2680,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3973,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),Z2042,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1337 u122 122),(R u101 Z2320 101),Z3304⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,(R u32 Z1560 32),(R Z2592 u122 122),Z3658⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1844 u44 44),Z2699,Z3904⟩⟩,⟨⟨⟨Z173,Z3992,Z173,Z173⟩,(R u85 Z1109 85),Z2058,(R u108 Z3095 108)⟩,⟨⟨Z488,Z4062,Z488,Z488⟩,Z1381,(R Z2376 u106 106),Z3335⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2642 u123 123),Z3724⟩,⟨Z932,(R u101 Z1894 101),Z2797,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3942,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,(R u101 Z1940 101),Z2852⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R u32 Z1200 32),(R u108 Z2205 108),(R Z3205 u122 122)⟩,⟨⟨Z541,Z4098,Z541,Z541⟩,(R u21 Z1455 21),Z2417,Z3514⟩,⟨⟨Z770,Z4162,Z770,Z770⟩,(R Z1762 u106 106),Z2664,Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3960,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1033,(R u101 Z2000 101),Z2896⟩,⟨⟨(R Z400 u80 80),Z4032,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1268 121),(R u108 (R Z2273 u106 106) 108),(R Z3259 u123 123)⟩,⟨⟨Z562,(R Z4114 u106 106),Z562,Z562⟩,Z1532,(R u108 Z2472 108),Z3619⟩,⟨(R u32 (R u16 Z791 16) 32),Z1813,Z2684,Z3882⟩⟩,⟨⟨⟨Z150,Z3977,Z150,Z150⟩,(R u85 Z1073 85),Z2046,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z462,Z4049,Z462,Z462⟩,Z1341,Z2336,(R Z3315 u96 96)⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,Z1591,Z2601,Z3666⟩,⟨Z908,(R u108 Z1853 108),(R u101 (R u85 Z2742 85) 101),Z3908⟩⟩,⟨⟨⟨Z178,(R Z3996 u106 106),Z178,Z178⟩,(R u85 Z1156 85),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,(R Z1391 u123 123),(R Z2381 u106 106),Z3351⟩,⟨⟨Z714,Z4146,Z714,Z714⟩,(R u101 (R u65 Z1692 65) 101),Z2647,Z3756⟩,⟨Z944,(R u101 Z1901 101),Z2803,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u37 Z1908 37),Z2814⟩,⟨⟨Z184,Z4001,Z184,Z184⟩,(R u85 Z1167 85),(R (R Z2139 u41 41) u44 44),(R u121 Z3150 121)⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,Z1424,Z2389,Z3432⟩,⟨⟨(R Z720 u80 80),Z4151,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1723,Z2652,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3949,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1011 u28 28),(R u37 Z1971 37),Z2859⟩,⟨⟨(R Z298 u69 69),Z4020,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1218,(R u108 Z2256 108),Z3211⟩,⟨⟨Z546,(R Z4103 u106 106),Z546,Z546⟩,(R u85 Z1487 85),Z2425,Z3572⟩,⟨⟨(R Z775 u80 80),Z4167,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1774,Z2671,Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3965,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,Z2022,Z2908⟩,⟨⟨(R Z405 u80 80),Z4038,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1288,(R u101 Z2304 101),Z3292⟩,⟨⟨(R u108 Z595 108),(R Z4119 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1545,(R u121 Z2516 121),Z3641⟩,⟨(R u32 (R u16 Z797 16) 32),Z1822,Z2689,Z3895⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,(R u21 Z1085 21),Z2051,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z473,Z4055,Z473,Z473⟩,(R (R Z1366 u28 28) u59 59),Z2358,Z3321⟩,⟨⟨(R Z669 u69 69),Z4135,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1598,(R Z2619 u59 59),Z3708⟩,⟨Z924,(R u108 Z1861 108),Z2778,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R u101 Z1933 101),Z2839⟩,⟨⟨Z189,Z4006,Z189,Z189⟩,(R u85 Z1171 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3186⟩,⟨⟨Z520,Z4089,Z520,Z520⟩,Z1434,Z2401,Z3439⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,Z1737,Z2656,Z3791⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,(R u101 Z1986 101),(R Z2884 u64 64)⟩,⟨⟨Z335,Z4024,Z335,Z335⟩,Z1227,(R u108 Z2266 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,Z1496,Z2429,Z3578⟩,⟨(R u16 Z781 16),Z1799,Z2677,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3970 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),Z2029,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,(R u101 Z2313 101),Z3298⟩,⟨⟨(R u108 Z611 108),(R Z4123 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1553,(R Z2588 u122 122),Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1840 u44 44),Z2693,Z3900⟩⟩,⟨⟨⟨Z162,Z3986,Z162,Z162⟩,(R u85 Z1106 85),Z2055,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z478,Z4059,Z478,Z478⟩,Z1373,Z2370,Z3328⟩,⟨⟨(R u16 Z683 16),Z4139,(R u16 Z683 16),(R u16 Z683 16)⟩,(R Z1603 u96 96),Z2636,Z3719⟩,⟨Z928,(R u101 Z1890 101),Z2793,Z3918⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,Z982,(R u101 Z1937 101),Z2849⟩,⟨⟨Z284,Z4011,Z284,Z284⟩,(R u32 Z1191 32),(R u108 Z2198 108),Z3199⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,(R Z1441 u96 96),Z2414,Z3508⟩,⟨⟨Z764,Z4159,Z764,Z764⟩,Z1757,Z2661,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,(R u101 Z1996 101),Z2889⟩,⟨⟨Z346,Z4029,Z346,Z346⟩,(R Z1233 u96 96),(R u108 (R Z2270 u106 106) 108),Z3247⟩,⟨⟨Z557,Z4111,Z557,Z557⟩,(R u32 Z1511 32),(R u108 Z2462 108),Z3614⟩,⟨(R u32 (R u16 Z787 16) 32),Z1810,Z2681,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),Z2043,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),Z4046,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1338 u122 122),(R u101 Z2322 101),Z3307⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,(R u32 Z1563 32),(R Z2593 u122 122),Z3660⟩,⟨(R u85 (R u65 Z875 65) 85),Z1845,(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩,⟨⟨⟨Z174,Z3993,Z174,Z174⟩,(R u85 Z1111 85),Z2059,(R u108 Z3097 108)⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,Z1384,(R Z2377 u106 106),Z3337⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,Z1659,(R Z2644 u123 123),Z3735⟩,⟨Z934,(R u101 Z1895 101),Z2798,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3943,(R u1 Z43 1),(R u1 Z43 1)⟩,Z988,(R u101 Z1941 101),Z2854⟩,⟨⟨Z290,Z4015,Z290,Z290⟩,Z1201,Z2214,(R Z3206 u122 122)⟩,⟨⟨Z542,Z4099,Z542,Z542⟩,(R u85 Z1475 85),Z2418,Z3515⟩,⟨⟨(R Z771 u80 80),Z4163,(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1763 u106 106),Z2665,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3961,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1034,Z2009,Z2900⟩,⟨⟨(R Z401 u80 80),Z4033,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1271 121),(R u108 (R Z2275 u106 106) 108),(R Z3260 u123 123)⟩,⟨⟨Z565,(R Z4115 u106 106),Z565,Z565⟩,Z1533,(R u108 Z2473 108),Z3620⟩,⟨(R u32 (R u16 Z793 16) 32),Z1814,Z2685,Z3883⟩⟩,⟨⟨⟨Z151,Z3978,Z151,Z151⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z463,Z4051,Z463,Z463⟩,Z1358,Z2341,(R Z3316 u96 96)⟩,⟨⟨Z654,Z4131,Z654,Z654⟩,Z1592,Z2613,Z3668⟩,⟨Z920,(R u108 Z1855 108),(R u101 (R u85 Z2745 85) 101),Z3909⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,(R u85 Z1157 85),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨Z502,(R Z4081 u106 106),Z502,Z502⟩,(R Z1392 u123 123),Z2382,Z3352⟩,⟨⟨Z715,Z4147,Z715,Z715⟩,(R u101 (R u65 Z1698 65) 101),Z2648,Z3758⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z2804,Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
