import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 53330676293657) (lf 139649252048936) (lf 53330676293657) (lf 53330676293657)) (lf 7121298999747529801888) (lf 139103322218709)) (node (node (lf 110510650499207) (lf 3424553) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 139654620758136) (lf 97318121808009) (lf 97318121808009)) (lf 119310502125765) (lf 9003074085041039229124)) (node (node (lf 46731190509587) (lf 3211601) (lf 46731190509587) (lf 46731190509587)) (lf 11879702673) (lf 12396644407632502292496) (lf 139104127590573)) (node (node (lf 7969822186296669536392) (lf 3277179) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026805) (lf 123709622509781) (lf 17114783975))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 1835104) (lf 55528357437477) (lf 55528357437477)) (lf 125907571875973) (lf 6510338127)) (node (node (lf 42333143965709) (lf 3227955) (lf 42333143965709) (lf 42333143965709)) (lf 12483674284) (lf 1794255) (lf 127008828350631)) (node (node (lf 99516071190675) (lf 3391835) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 1728595) (lf 1144045712428351662)) (node (node (lf 51129505521685) (lf 85771570872336) (lf 51129505521685) (lf 51129505521685)) (lf 95507501207548606221221916) (lf 136903761928345) (lf 8389615707))) (node (node (node (lf 4764852231) (lf 3195157) (lf 4764852231) (lf 4764852231)) (node (lf 810742502202318980) (lf 117661166649416) (lf 810742502202318980) (lf 810742502202318980)) (lf 12027664488512367419398) (lf 1843297)) (node (node (lf 44533509398543) (lf 3244351) (lf 44533509398543) (lf 44533509398543)) (lf 1433647) (lf 15906611405) (lf 66527500738601)) (node (node (lf 7822230220957683957892) (lf 3309923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973625493) (lf 46734814781461) (lf 811091)) (node (node (lf 4228128795) (lf 116558433779736) (lf 4228128795) (lf 4228128795)) (lf 139100905906333) (lf 14832853147) (lf 1711436586065690716))) (node (node (node (lf 22541666164743) (lf 3522845) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786663461) (lf 136353804124246) (lf 26940786663461) (lf 26940786663461)) (lf 1035945575865442438) (lf 194620404039779)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 14027448463) (lf 136904835899593)) (node (node (lf 18143619751945) (lf 3285391) (lf 18143619751945) (lf 18143619751945)) (lf 136901614182553) (lf 52232641470535) (lf 1859795)) (node (node (lf 4362346525) (lf 125354795368476) (lf 4362346525) (lf 4362346525)) (lf 35738356260897) (lf 68725987057741) (lf 2089209)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 116560312827956) (lf 106113677893785) (lf 106113677893785)) (lf 55531042054213) (lf 121510330736797)) (node (node (lf 84122371432581) (lf 3195179) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 9003074083391570215076)) (node (node (lf 46731190542357) (lf 3162451) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 123709085573265) (lf 69826438291535)) (node (node (lf 3959660571) (lf 3391869) (lf 3959660571) (lf 3959660571)) (lf 68723570860085) (lf 123709622509769) (lf 2039929))) (node (node (node (lf 10000375941) (lf 3244301) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 2064508) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182341) (lf 8523604059)) (node (node (lf 95118293082253) (lf 3391797) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 6241787981) (lf 8781695141208057757862)) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 6107619411) (lf 1958097)) (node (node (lf 85837127663781805736280076) (lf 116557896908816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115557187741) (lf 9150593986187843141784) (lf 13946306041455445753914))) (node (node (node (lf 10134560903) (lf 3326229) (lf 10134560903) (lf 10134560903)) (node (lf 25841275035655) (lf 136352864600136) (lf 25841275035655) (lf 25841275035655)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 82209907429036952849072140) (lf 3408193) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7449485359) (lf 6376005711) (lf 136904835916005)) (node (node (lf 1677910023) (lf 3457381) (lf 1677910023) (lf 1677910023)) (lf 9002839869819446395028) (lf 1531270608053633044) (lf 2023669)) (node (node (lf 6375612431) (lf 126454038577176) (lf 6375612431) (lf 6375612431)) (lf 4362592315) (lf 16846119067) (lf 1711436585126035516))) (node (node (node (lf 22541666164741) (lf 3178789) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727649128457) (lf 126458870415456) (lf 57727649128457) (lf 57727649128457)) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 82814444134824463330082835) (lf 3408201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622121) (lf 16040845519) (lf 16712016041)) (node (node (lf 1261025489527685128) (lf 3359091) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228358203) (lf 1540278906820018198) (lf 16712114405)) (node (node (lf 6509830169) (lf 139648446742556) (lf 6509830169) (lf 6509830169)) (lf 1441187619047702576) (lf 51132995575837) (lf 17114603713)))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 126455917625396) (lf 106113677861009) (lf 106113677861009)) (lf 55531042021381) (lf 1826911)) (node (node (lf 110512261111941) (lf 3326251) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 61029808365639)) (node (node (lf 29139004465157) (lf 3424597) (lf 29139004465157) (lf 29139004465157)) (lf 12953460881) (lf 114912724066449) (lf 1648378493358686254)) (node (node (lf 120407060603027) (lf 3539325) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311925) (lf 136903762043033) (lf 25233924200))) (node (node (node (lf 13221666949) (lf 3211535) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608644) (lf 117660629778496) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1630279) (lf 8523604047)) (node (node (lf 918828892453707908) (lf 3522869) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686309) (lf 5167947789) (lf 1908841)) (node (node (lf 99516071190661) (lf 3375457) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136125460) (lf 14698586323) (lf 15906513073)) (node (node (lf 103914386137229) (lf 138548129792016) (lf 103914386137229) (lf 103914386137229)) (lf 106115557138605) (lf 8255152219) (lf 17114816699))) (node (node (node (lf 11208351879) (lf 3490073) (lf 11208351879) (lf 11208351879)) (node (lf 1324114368627269638) (lf 123159530176596) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 127007083520135) (lf 12986944728738600452128)) (node (node (lf 7674638247921714299016) (lf 3547567) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 7449731143) (lf 15638257865)) (node (node (lf 5838659591) (lf 3178861) (lf 5838659591) (lf 5838659591)) (lf 106115288703129) (lf 121510330671253) (lf 2007219)) (node (node (lf 10551816850932691550222) (lf 92369446043676) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 8523358271) (lf 68725987057755) (lf 1720444884832075838))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940892388331929608) (lf 126459138850916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 1712209) (lf 68726792429645)) (node (node (lf 119307817394327) (lf 3408249) (lf 119307817394327) (lf 119307817394327)) (lf 4228341811) (lf 135804653068487) (lf 16980549845)) (node (node (lf 18143888220177) (lf 109962437656616) (lf 18143888220177) (lf 18143888220177)) (lf 1441187618913386528) (lf 105181121531399715726917660) (lf 16980385985)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453062800) (lf 1572928) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 117111747322053) (lf 53332690001999)) (node (node (lf 110512261243017) (lf 3244337) (lf 110512261243017) (lf 110512261243017)) (lf 163831125229612) (lf 745551) (lf 13208364209916567371814)) (node (node (lf 83417800140907063963435012) (lf 3359063) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840787) (lf 123709085524113) (lf 16040911023)) (node (node (lf 33537319477275) (lf 3441023) (lf 33537319477275) (lf 33537319477275)) (lf 33538661785629) (lf 119311307448473) (lf 16711884985))) (node (node (node (lf 1543577607) (lf 3326223) (lf 1543577607) (lf 1543577607)) (node (lf 125906229469349) (lf 136352327729216) (lf 125906229469349) (lf 125906229469349)) (lf 47833655336967) (lf 140202699612375)) (node (node (lf 113809185431687) (lf 3195197) (lf 113809185431687) (lf 113809185431687)) (lf 15906218149) (lf 15906513101) (lf 66527500755017)) (node (node (lf 117108525670533) (lf 3514795) (lf 117108525670533) (lf 117108525670533)) (lf 103916265447603) (lf 14698569875) (lf 1071986469257216176)) (node (node (lf 8117414157133615939732) (lf 98966247473176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 6376087579) (lf 68727732019293))) (node (node (node (lf 13356032135) (lf 3293467) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 138552693194836) (lf 127005338427527) (lf 127005338427527)) (lf 127008023044231) (lf 15101206689)) (node (node (lf 1204243) (lf 3260741) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 100949364644900102929432590) (lf 128108608430249)) (node (node (lf 117657878806662) (lf 3342701) (lf 117657878806662) (lf 117657878806662)) (lf 136901614280857) (lf 9002984002601856041108) (lf 2023603)) (node (node (lf 10551960982613844475918) (lf 109961632350236) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 105565935583406) (lf 68725718605853) (lf 9408965512754617893054))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 136354877866086) (lf 92919941079177) (lf 92919941079177)) (lf 12101532526851584983048) (lf 13134568224772871192612)) (node (node (lf 15944596496403) (lf 3293515) (lf 15944596496403) (lf 15944596496403)) (lf 11215908654132681342992) (lf 53331750395921) (lf 16980484325)) (node (node (lf 119307817394313) (lf 3506553) (lf 119307817394313) (lf 119307817394313)) (lf 12685107355) (lf 9076798002144061571222) (lf 16443416757)) (node (node (lf 53328528777233) (lf 125355600674856) (lf 53328528777233) (lf 53328528777233)) (lf 12953559201) (lf 139103053766869) (lf 1843393))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 53330676293649) (lf 1474612) (lf 53330676293649) (lf 53330676293649)) (lf 1613893) (lf 123709890928797)) (node (node (lf 92919001325703) (lf 3457321) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 139654889193596) (lf 101716168319113) (lf 101716168319113)) (lf 110514274869385) (lf 9003074085041039229092)) (node (node (lf 46732801122323) (lf 3244369) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 123709085573321) (lf 130307497500845)) (node (node (lf 7969822190145161576584) (lf 3309947) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026781) (lf 119311441764553) (lf 17114783959))) (node (node (node (lf 10000343173) (lf 3227913) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902597) (lf 1867876) (lf 29139809902597) (lf 29139809902597)) (lf 125908377247941) (lf 8523620447)) (node (node (lf 9887797121270329483268) (lf 3309875) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 14631420108) (lf 131407143297191)) (node (node (lf 117108257235091) (lf 3440987) (lf 117108257235091) (lf 117108257235091)) (lf 102266662445202) (lf 5839167571) (lf 1958125)) (node (node (lf 51131384602653) (lf 1179664) (lf 51131384602653) (lf 51131384602653)) (lf 95509714830349899919622172) (lf 9150593986187843240136) (lf 8389615675))) (node (node (node (lf 2617434119) (lf 3227925) (lf 2617434119) (lf 2617434119)) (node (lf 1026915284316102788) (lf 123158724870216) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12027736546106405347334) (lf 53332690051153)) (node (node (lf 44533509398541) (lf 3277119) (lf 44533509398541) (lf 44533509398541)) (lf 3288719399) (lf 15906480269) (lf 57731139051561)) (node (node (lf 1237015) (lf 3342691) (lf 1237015) (lf 1237015)) (lf 6936804533563976614036) (lf 51132995510293) (lf 811059)) (node (node (lf 6375612443) (lf 117657945423896) (lf 6375612443) (lf 6375612443)) (lf 9298023808194401697964) (lf 14967070931) (lf 1711436586065690684))) (node (node (node (lf 40133852209159) (lf 3359007) (lf 40133852209159) (lf 40133852209159)) (node (lf 22542605918217) (lf 138552827412566) (lf 22542605918217) (lf 22542605918217)) (lf 1646665) (lf 15504023779)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (lf 16040452239) (lf 14966972615) (lf 136904835899561)) (node (node (lf 10330320810210796666888) (lf 3309935) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864792845361676440) (lf 52232641372183) (lf 1859763)) (node (node (lf 6509830173) (lf 126454307012636) (lf 6509830173) (lf 6509830173)) (lf 35738356162593) (lf 53332555702301) (lf 17114800321)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 117659824472116) (lf 123705863938201) (lf 123705863938201)) (lf 46734143692805) (lf 139103053717661)) (node (node (lf 92918464454789) (lf 3244331) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 9003074085041038983332)) (node (node (lf 29138736029701) (lf 3277139) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 14027448465) (lf 69826438291503)) (node (node (lf 6107144219) (lf 3416479) (lf 6107144219) (lf 6107144219)) (lf 68723570860061) (lf 123709622509721) (lf 25233924200))) (node (node (node (lf 11074117765) (lf 3260685) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 2080894) (lf 55528894275589) (lf 55528894275589)) (lf 954875284611965060) (lf 69825364418639)) (node (node (lf 112710479126669) (lf 3424565) (lf 112710479126669) (lf 112710479126669)) (lf 4094009381) (lf 7315529805) (lf 9076843046387410583718)) (node (node (lf 86321931657349) (lf 3293533) (lf 86321931657349) (lf 86321931657349)) (lf 29140480991253) (lf 5839151123) (lf 1958065)) (node (node (lf 85837127663781805736230924) (lf 123154966773776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399665309) (lf 1794139) (lf 16980599003))) (node (node (node (lf 11208302727) (lf 3375385) (lf 11208302727) (lf 11208302727)) (node (lf 56628003282983) (lf 138551887888456) (lf 56628003282983) (lf 56628003282983)) (lf 113812943986823) (lf 1585320401457348688)) (node (node (lf 97317584773257) (lf 3440961) (lf 97317584773257) (lf 97317584773257)) (lf 4228243495) (lf 7449747535) (lf 128108608659657)) (node (node (lf 5838675991) (lf 3359079) (lf 5838675991) (lf 5838675991)) (lf 9002857884217955877012) (lf 12544200348022960848916) (lf 2056437)) (node (node (lf 6375858209) (lf 136349643374616) (lf 6375858209) (lf 6375858209)) (lf 69823350956091) (lf 9224371956933029675162) (lf 9335178535360133824700))) (node (node (node (lf 40133852209157) (lf 3195173) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920688686960707141640) (lf 136354475212896) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 57729796874311) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3424585) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 14966972559) (lf 15638012073)) (node (node (lf 1261025489527668744) (lf 3391859) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4094124083) (lf 1540282755446259734) (lf 16712114389)) (node (node (lf 4362346513) (lf 98967321215016) (lf 4362346513) (lf 4362346513)) (lf 1441187619047702560) (lf 68725718556701) (lf 2072825)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 136351522422836) (lf 123705863905425) (lf 123705863905425)) (lf 11953868503918762827780) (lf 53332690034775)) (node (node (lf 92919001391241) (lf 3522863) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 8560262142083443753096) (lf 56631493189671)) (node (node (lf 46731190509573) (lf 3473749) (lf 46731190509573) (lf 46731190509573)) (lf 1466419) (lf 123709085556881) (lf 1648386740299874350)) (node (node (lf 119859250954395) (lf 3359103) (lf 119859250954395) (lf 119859250954395)) (lf 35738221912093) (lf 123709622493385) (lf 25233924200))) (node (node (node (lf 13221798021) (lf 3244303) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 5301739535) (lf 3359035) (lf 5301739535) (lf 5301739535)) (lf 12685025453) (lf 7315628109) (lf 66527500755045)) (node (node (lf 117108257235077) (lf 3408225) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 14295916691) (lf 1908945)) (node (node (lf 121508719730829) (lf 139647641436176) (lf 121508719730829) (lf 121508719730829)) (lf 106115557138589) (lf 6241869851) (lf 16846119099))) (node (node (node (lf 13355835527) (lf 3522841) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 125358553464916) (lf 96218610196615) (lf 96218610196615)) (lf 127008023109831) (lf 1585320401457250336)) (node (node (lf 7674638256168252850316) (lf 3178821) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468943) (lf 5302181903) (lf 15638257833)) (node (node (lf 118207768879251) (lf 3195245) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184565) (lf 9003002018649834406084) (lf 2056439)) (node (node (lf 10551960966120767406094) (lf 98966515908636) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 8523341883) (lf 53332555816989) (lf 1720444884831944766))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331913224) (lf 136354743648356) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 57729796874249) (lf 13134568226422340206660)) (node (node (lf 12013723795) (lf 3195211) (lf 12013723795) (lf 12013723795)) (lf 35737416605713) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 101715094462601) (lf 3424633) (lf 101715094462601) (lf 101715094462601)) (lf 8254906427) (lf 135804653068439) (lf 16980549813)) (node (node (lf 35736342732825) (lf 116559507521576) (lf 35736342732825) (lf 35736342732825)) (lf 12953575613) (lf 105181121517887267174711324) (lf 2040033)))) (node (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1638472) (lf 1351717) (lf 1351717)) (lf 125907840344261) (lf 69825498701911)) (node (node (lf 6198790635083801870468) (lf 3260721) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433773) (lf 181425459019852) (lf 13208337187768711561254)) (node (node (lf 83418980732527781374738436) (lf 3424599) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1378133375302656018) (lf 14027399313) (lf 17114718415)) (node (node (lf 33537051025429) (lf 3506559) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810925) (lf 136903762026649) (lf 9187586568371679461560))) (node (node (node (lf 2617319431) (lf 3522833) (lf 2617319431) (lf 2617319431)) (node (lf 125905424130181) (lf 138551351017536) (lf 125905424130181) (lf 125905424130181)) (lf 56629748359175) (lf 140202699579599)) (node (node (lf 113811198713999) (lf 3244349) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 14832738501) (lf 66527500754985)) (node (node (lf 117110136348821) (lf 3539297) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740197) (lf 1744981) (lf 1007715)) (node (node (lf 8117414157133615939724) (lf 1245208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 104576584825608357357961242) (lf 68727732019261))) (node (node (node (lf 7305658333200028598407) (lf 3326235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95668787273862) (lf 139652204838996) (lf 95668787273862) (lf 95668787273862)) (lf 1035945575865450695) (lf 8302034753247350751392)) (node (node (lf 1543675923) (lf 3293509) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 14027448519) (lf 16712016101)) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 9003002017000365523092) (lf 2056419)) (node (node (lf 1318945) (lf 116558702215196) (lf 1318945) (lf 1318945)) (lf 139650796044462) (lf 53332555767885) (lf 2089213))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 138553901154406) (lf 101716705222823) (lf 101716705222823)) (lf 12101532530700077023240) (lf 13134568226422339960868)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 53331750363153) (lf 15906676941)) (node (node (lf 6789122479188201341064) (lf 3539321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16845873339) (lf 9076770979996205891734) (lf 17114800375)) (node (node (lf 53330676293661) (lf 126455112319016) (lf 53330676293661) (lf 53330676293661)) (lf 12953526449) (lf 121510733455517) (lf 1144052860462039232))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 87046201075363972785569808) (lf 105565196386356) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 46734412161093) (lf 123709890863261)) (node (node (lf 110511187370119) (lf 3522857) (lf 110511187370119) (lf 110511187370119)) (lf 128104447385737) (lf 114912455614601) (lf 8707908163813707907236)) (node (node (lf 15944596496389) (lf 3293521) (lf 15944596496389) (lf 15944596496389)) (lf 11879686313) (lf 14027448521) (lf 1135037413527748780)) (node (node (lf 7969822190145161560200) (lf 3342715) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311931) (lf 136903762043093) (lf 16577781975))) (node (node (node (lf 11074084997) (lf 3293449) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 1884262) (lf 55528894308389) (lf 55528894308389)) (lf 117111747289221) (lf 69825364451415)) (node (node (lf 9887797121271134789636) (lf 3326259) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 1679437) (lf 9076870068535266394310)) (node (node (lf 99516339626131) (lf 3178845) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 6107603027) (lf 16040960177)) (node (node (lf 51131384569877) (lf 105562780467216) (lf 51131384569877) (lf 51131384569877)) (lf 95509714816837451367415836) (lf 8265118743802991411352) (lf 8523833435))) (node (node (node (lf 4764917767) (lf 3277077) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682631049348) (lf 125357748158536) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12027736550504854511622) (lf 53332690051105)) (node (node (lf 44533509529617) (lf 3350935) (lf 44533509529617) (lf 44533509529617)) (lf 4228259887) (lf 1695823) (lf 66527500509225)) (node (node (lf 1677910035) (lf 3391845) (lf 1677910035) (lf 1677910035)) (lf 9002857885867424759972) (lf 1531274456545771588) (lf 679987)) (node (node (lf 4228128791) (lf 123155503644696) (lf 4228128791) (lf 4228128791)) (lf 9298023808194401632412) (lf 16846151899) (lf 1711436586065559612))) (node (node (node (lf 40134925950983) (lf 3522847) (lf 40134925950983) (lf 40134925950983)) (node (lf 26940786663433) (lf 139652339056726) (lf 26940786663433) (lf 26940786663433)) (lf 44535120453701) (lf 15436906723)) (node (node (lf 3422740499) (lf 3293511) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715618958) (lf 16040714439) (lf 128108474212521)) (node (node (lf 1261025489527685140) (lf 3342703) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1116998273120764072) (lf 1540282755446358086) (lf 1728691)) (node (node (lf 2214797329) (lf 136349911810076) (lf 2214797329) (lf 2214797329)) (lf 35738221944865) (lf 68725987057693) (lf 2089185)))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 123157382692916) (lf 106113677893777) (lf 106113677893777)) (lf 55530236715013) (lf 139103053652125)) (node (node (lf 92919001325701) (lf 3260715) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 46730922074117) (lf 3375445) (lf 46730922074117) (lf 46730922074117)) (lf 12953460905) (lf 123709085556937) (lf 69826438094895)) (node (node (lf 10404369013426366930962) (lf 3441021) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221977645) (lf 136903762043081) (lf 25233924200))) (node (node (node (lf 13221601413) (lf 3326221) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418941878276) (lf 109964048269376) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1026932878649892996) (lf 6376054863)) (node (node (lf 918828891648401540) (lf 3473717) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 6241755205) (lf 9076870068535266164902)) (node (node (lf 99516339658901) (lf 3342685) (lf 99516339658901) (lf 99516339658901)) (lf 33538661720085) (lf 12470404365078758055954) (lf 1941713)) (node (node (lf 88521223397525) (lf 125353990062096) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021045) (lf 6376104027) (lf 16980598971))) (node (node (node (lf 13355786375) (lf 3408153) (lf 13355786375) (lf 13355786375)) (node (lf 56627600613383) (lf 139651399532616) (lf 56627600613383) (lf 56627600613383)) (lf 127008023060679) (lf 12986944728738600452128)) (node (node (lf 6493974569610265067656) (lf 3506497) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154436111) (lf 5436465167) (lf 128108608659625)) (node (node (lf 47830433718279) (lf 3424615) (lf 47830433718279) (lf 47830433718279)) (lf 9002857885867424645268) (lf 1531274456545656852) (lf 2007267)) (node (node (lf 4228079639) (lf 138548666662936) (lf 4228079639) (lf 4228079639)) (lf 4362592303) (lf 1810525) (lf 2089087))) (node (node (node (lf 40134925950981) (lf 3227941) (lf 40134925950981) (lf 40134925950981)) (node (lf 10920940892388331929636) (lf 138553498501216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 10403094675) (lf 3457353) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 16040714383) (lf 136904835670185)) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (lf 4094124059) (lf 119311441748167) (lf 16712114357)) (node (node (lf 6509830161) (lf 1376296) (lf 6509830161) (lf 6509830161)) (lf 11806208975238779502624) (lf 68725718491165) (lf 2072801)))) (node (node (node (node (lf 4630585349) (lf 3457285) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 138550545711156) (lf 123708011454617) (lf 123708011454617)) (lf 11953940561512800755716) (lf 69825498701915)) (node (node (lf 110511187435657) (lf 3178801) (lf 110511187435657) (lf 110511187435657)) (lf 483373) (lf 647245) (lf 61029808136231)) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 14027432081) (lf 17114718439)) (node (node (lf 119859250946194) (lf 3383707) (lf 119859250946194) (lf 119859250946194)) (lf 68723839311917) (lf 123709622493337) (lf 16712114361))) (node (node (node (lf 7231862348606289805445) (lf 3260687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 56630151028807) (lf 123710025162959)) (node (node (lf 3154239495) (lf 3522875) (lf 3154239495) (lf 3154239495)) (lf 12684992677) (lf 14027432133) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 3440993) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 14698602707) (lf 1908913)) (node (node (lf 6936696433977169445004) (lf 85772107743256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472885) (lf 6376087635) (lf 1144052860663316666))) (node (node (node (lf 11208417415) (lf 3244315) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (lf 118211393151111) (lf 1585320401323032608)) (node (node (lf 7674638256168252850312) (lf 3195205) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91277957943850287122137102) (lf 7449862223) (lf 136904835915977)) (node (node (lf 118207768879239) (lf 3244397) (lf 118207768879239) (lf 118207768879239)) (lf 101716973658265) (lf 8117540287063797563540) (lf 2023651)) (node (node (lf 10551960982613844508694) (lf 1277980) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 8523341871) (lf 68725718605909) (lf 1720444884026638398))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 138553766936676) (lf 97318121824421) (lf 97318121824421)) (lf 12101532530700077023300) (lf 13134568226422340206628)) (node (node (lf 7748434236364146507923) (lf 3244363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 53331750412305) (lf 1639370194458083372)) (node (node (lf 119307280507017) (lf 3449251) (lf 119307280507017) (lf 119307280507017)) (lf 8254873627) (lf 9076798002144061571270) (lf 16443547861)) (node (node (lf 53328528777241) (lf 117659019165736) (lf 53328528777241) (lf 53328528777241)) (lf 12953559225) (lf 123709890978005) (lf 2040001)))) (node (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 1736788) (lf 29140078370853) (lf 29140078370853)) (lf 125908377215173) (lf 6510338135)) (node (node (lf 7379454313395251101828) (lf 3326257) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532077) (lf 1695949) (lf 13208364209916567142438)) (node (node (lf 83418980840616371454885892) (lf 3490135) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550840499) (lf 15101206673) (lf 16040714415)) (node (node (lf 51129237069845) (lf 3539327) (lf 51129237069845) (lf 51129237069845)) (lf 68723570810909) (lf 123709622395033) (lf 2056315))) (node (node (node (lf 4764803079) (lf 3490067) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 139650862661696) (lf 125906229502117) (lf 125906229502117)) (lf 56630687948871) (lf 9371954918371161194702)) (node (node (lf 113261375774854) (lf 3277117) (lf 113261375774854) (lf 113261375774854)) (lf 15906349229) (lf 15906480325) (lf 57731273269289)) (node (node (lf 117110136283269) (lf 3162467) (lf 117110136283269) (lf 117110136283269)) (lf 103915996995749) (lf 51132995625029) (lf 1007699)) (node (node (lf 8117414155484147122316) (lf 105563317338136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 14967087323) (lf 68727731888189))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 126455515504774) (lf 123159664394326) (lf 126455515504774) (lf 126455515504774)) (lf 963883583378350214) (lf 1859683)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 14966989007) (lf 15638241481)) (node (node (lf 18143619768341) (lf 3211631) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184553) (lf 9003002018649834291348) (lf 2056403)) (node (node (lf 2214830105) (lf 117658213859356) (lf 2214830105) (lf 2214830105)) (lf 1581121) (lf 68725987057749) (lf 17114833121))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824393) (lf 139653412798566) (lf 97318121824393) (lf 97318121824393)) (lf 12101532530700077006856) (lf 128108474179749)) (node (node (lf 46730922074131) (lf 3359055) (lf 46730922074131) (lf 46730922074131)) (lf 11879702697) (lf 12396644407632502292552) (lf 15906676909)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819325083) (lf 9076798002144061472918) (lf 16712130791)) (node (node (lf 35736342700049) (lf 136350717116456) (lf 35736342700049) (lf 35736342700049)) (lf 12953526433) (lf 139103053766813) (lf 3162371))))) (node (node (node (node (node (lf 141838207991812) (lf 3260675) (lf 141838207991812) (lf 141838207991812)) (node (lf 88521223381137) (lf 109963242962996) (lf 88521223381137) (lf 88521223381137)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 110512261111943) (lf 3162411) (lf 110512261111943) (lf 110512261111943)) (lf 6789194545579406164104) (lf 114912455598217) (lf 9003056068993060733092)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 15101206735) (lf 1957999)) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 119311441764505) (lf 1144050661371723990))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 2031736) (lf 55528088969221) (lf 55528088969221)) (lf 125907840311429) (lf 6376087639)) (node (node (lf 86321394720901) (lf 3375413) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 5436448837) (lf 9076870068535266394278)) (node (node (lf 117108525670547) (lf 3244381) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834789) (lf 5704933395) (lf 1958121)) (node (node (lf 85837127663781805736280084) (lf 109960827043856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187765) (lf 9150593986187843240088) (lf 8523833403))) (node (node (node (lf 4765048839) (lf 3293461) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 82209907356971112272592904) (lf 3375425) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288719375) (lf 5436465223) (lf 15638257893)) (node (node (lf 47830433718291) (lf 3424613) (lf 47830433718291) (lf 47830433718291)) (lf 9002857885867424759956) (lf 1531274456545771540) (lf 1666398938913718322)) (node (node (lf 6375612439) (lf 125354526933016) (lf 6375612439) (lf 6375612439)) (lf 1564735) (lf 14967070875) (lf 14020088513050138345532))) (node (node (node (lf 13745036271621) (lf 3326241) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786647049) (lf 125359358771296) (lf 26940786647049) (lf 26940786647049)) (lf 57729259987013) (lf 1876069)) (node (node (lf 5570224147) (lf 3342663) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 13893165199) (lf 16712016073)) (node (node (lf 1261021641035644936) (lf 3482023) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1116998273120665752) (lf 1540282755446358038) (lf 9224480056518695862450)) (node (node (lf 4362346521) (lf 138548935098396) (lf 4362346521) (lf 4362346521)) (lf 11806208975238779502624) (lf 68725718556749) (lf 2089153)))) (node (node (node (node (lf 9798992004) (lf 3350935) (lf 9798992004) (lf 9798992004)) (node (lf 123705863938193) (lf 125356405981236) (lf 123705863938193) (lf 123705863938193)) (lf 55531042086981) (lf 9298167940976811278492)) (node (node (lf 110511187370117) (lf 3309867) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 61029942616135)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (lf 11879653521) (lf 14027432137) (lf 1648386740300070990)) (node (node (lf 102814874558611) (lf 3506557) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977629) (lf 119311441666201) (lf 3080313))) (node (node (node (lf 11074183301) (lf 3162383) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923201055662084) (lf 116561118134336) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1026937276964839556) (lf 8523604055)) (node (node (lf 918828892453732493) (lf 3506485) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315365933) (lf 7315497029) (lf 9076870067985174806694)) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136125476) (lf 14430150867) (lf 1941681)) (node (node (lf 121508719763613) (lf 136349106503696) (lf 121508719763613) (lf 121508719763613)) (lf 139100906021021) (lf 6241869907) (lf 17114816731))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 1324083581899038726) (lf 117661971955796) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 118210990497927) (lf 1585320401457348640)) (node (node (lf 7674566190327676371080) (lf 3522881) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 6375989319) (lf 16712016103)) (node (node (lf 5838659603) (lf 3457383) (lf 5838659603) (lf 5838659603)) (lf 106115288703145) (lf 119311307530437) (lf 2007251)) (node (node (lf 6375858199) (lf 139648178307096) (lf 6375858199) (lf 6375858199)) (lf 69823350956079) (lf 53332555817045) (lf 1720444884832075870))) (node (node (node (lf 22541666230281) (lf 3260709) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940888539839889416) (lf 139653010145376) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 57729796874309) (lf 59930430971973)) (node (node (lf 12013707411) (lf 3490121) (lf 12013707411) (lf 12013707411)) (lf 35737416605737) (lf 8781650092566125265038) (lf 1941613)) (node (node (lf 88520954929289) (lf 3375481) (lf 88520954929289) (lf 88520954929289)) (lf 8254890043) (lf 119311441649815) (lf 16980549861)) (node (node (lf 6510092321) (lf 105564391079976) (lf 6510092321) (lf 6510092321)) (lf 1441187619047604256) (lf 105180088500219139439820828) (lf 2072769)))) (node (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 864779649611399312) (lf 139650057355316) (lf 864779649611399312) (lf 864779649611399312)) (lf 11953940565911115702276) (lf 6510338139)) (node (node (lf 110512261177481) (lf 3211569) (lf 110512261177481) (lf 110512261177481)) (lf 483375) (lf 745549) (lf 13208364209916567371846)) (node (node (lf 46732801122309) (lf 3539285) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 15101206729) (lf 16040911055)) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 136903762026697) (lf 16712016057))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 99517145063557) (lf 126456722931776) (lf 99517145063557) (lf 99517145063557)) (lf 56630687899719) (lf 140202833862871)) (node (node (lf 9961593105863934074886) (lf 3178813) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 14832771277) (lf 57731273498665)) (node (node (lf 99516339626117) (lf 3490145) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 14430134419) (lf 1712305)) (node (node (lf 8117288054694580748428) (lf 92369177608216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557073053) (lf 8255168603) (lf 2072701))) (node (node (node (lf 13355901063) (lf 3277083) (lf 13355901063) (lf 13355901063)) (node (lf 127004935774343) (lf 136353669906516) (lf 127004935774343) (lf 127004935774343)) (lf 127007486173319) (lf 15101304993)) (node (node (lf 7674638256168252833928) (lf 3227973) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 7449731087) (lf 136904835915945)) (node (node (lf 83573018345606) (lf 3309933) (lf 83573018345606) (lf 83573018345606)) (lf 136901614280873) (lf 9003002018649834406036) (lf 2023635)) (node (node (lf 10551960982613844508686) (lf 105563585773596) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 11732696719620923932718) (lf 51133398294557) (lf 14093884496544365527102))) (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 139653278580836) (lf 101716168335525) (lf 101716168335525)) (lf 12101424440460528091144) (lf 13134550210374361710628)) (node (node (lf 1220629) (lf 3260747) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 53331750395977) (lf 1639378441399271468)) (node (node (lf 88520954912905) (lf 3473785) (lf 88520954912905) (lf 88520954912905)) (lf 94905178124558541550665754) (lf 8191327264458147414166) (lf 16443547829)) (node (node (lf 35736342732817) (lf 123156577386536) (lf 35736342732817) (lf 35736342732817)) (lf 106115557105825) (lf 123709890977949) (lf 16711950529)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3178761) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 24741763391493) (lf 1753174) (lf 24741763391493) (lf 24741763391493)) (lf 117111478853765) (lf 69825498701903)) (node (node (lf 24740957921293) (lf 3162419) (lf 24740957921293) (lf 24740957921293)) (lf 1532079) (lf 1794253) (lf 128108608413863)) (node (node (lf 86321931657363) (lf 3359067) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 8265082710607389065360) (lf 131407143362735)) (node (node (lf 33537319477269) (lf 83572547584016) (lf 33537319477269) (lf 33537319477269)) (lf 68723570745373) (lf 136904298930329) (lf 8523849851))) (node (node (node (lf 1543626759) (lf 3178773) (lf 1543626759) (lf 1543626759)) (node (lf 125906229436549) (lf 116561655005256) (lf 125906229436549) (lf 125906229436549)) (lf 56630687883271) (lf 1144037465621479630)) (node (node (lf 1187857) (lf 3326269) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 13758931085) (lf 66527500738633)) (node (node (lf 6641530511650192507012) (lf 3228003) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447589) (lf 51132995624981) (lf 1007667)) (node (node (lf 8117414157133615890572) (lf 109961363914776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 16846135515) (lf 68726792364093))) (node (node (node (lf 13745036271623) (lf 3490077) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 125358687682646) (lf 1384489) (lf 1384489)) (lf 1035941177416278150) (lf 6913040483)) (node (node (lf 3422724115) (lf 3162439) (lf 3422724115) (lf 3422724115)) (lf 12819226767) (lf 16040730831) (lf 15638241449)) (node (node (lf 13745439023113) (lf 3244399) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184537) (lf 1761367) (lf 2056371)) (node (node (lf 2214830097) (lf 123155772080156) (lf 2214830097) (lf 2214830097)) (lf 35738356260913) (lf 53332555767837) (lf 17114833089))) (node (node (node (lf 92918464454791) (lf 3408169) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 138555109113976) (lf 101716168335497) (lf 101716168335497)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 29139004465171) (lf 3178833) (lf 29139004465171) (lf 29139004465171)) (lf 12953460911) (lf 12396576851988690042896) (lf 139104127590605)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1548349) (lf 9076798001593970114710) (lf 16712130775)) (node (node (lf 53328528744465) (lf 138549740404776) (lf 53328528744465) (lf 53328528744465)) (lf 12953460897) (lf 123709890928845) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1592542c4370ac9 0x24d2543c43d0c32 0xd32544c84f12ea 0x8dc1a1c3430ea2) (w 0x1e7c3e94a8b826e 0x2a3e2918566951b 0x2a463e0873d0a89 0x2512549c73d0fa5)) (q (w 0x24642b54a959316 0x2a5e0b4884b103a 0x12fc0564a998c3a 0x2a7630e856a9537) (w 0xd1a54fc10f0661 0x2a8e1d98aa186a2 0x2a963c1863b0ae9 0x2622553c9951231))) (q (q (w 0x2aae4998aa99316 0x1784556c64f0f82 0x1d343454aaf8de2 0x1d8c35346858d0a) (w 0xde40ca468b8eb2 0x212a558c1b7037e 0x1d142b3484b954e 0x2ad6093800e9567)) (q (w 0x2ade2a985570062 0x15562ae874f0aa9 0x15e22aec5230a8d 0x4c40074ab98f06) (w 0x1e1422f4abb8242 0x264a55ec5770af2 0x1d5c2be4abf932a 0x18d422385778aee)))) (q (q (q (w 0x2b0620f85588afb 0x41c1984ac3827a 0x2a760a58a9c958b 0x27be1aa835113dd) (w 0x28fa563c65f0d2d 0x295a564c59b0b42 0x2b265648a490b32 0x2b2e4c9899512dd)) (q (w 0x4d42ab4acd8f1e 0x2b464c588c8959f 0x24c2569c97f11e5 0x2b5e4c98ad5932a) (w 0x25a43a34ad98ca6 0x16645284969903a 0x165451f4adb9486 0x22aa56dcadb0b3a))) (q (q (w 0x163c52e4add92ea 0x16745204adf9486 0x19da56fcadf0b16 0x262c4874ae18e82) (w 0x1a02572c93315c7 0xd6c4f64ae78dca 0x26ec575ca1915d3 0x2b5656a891895db)) (q (w 0x24e449b4aef8aca 0x2bce56888a895e3 0x15ea57ac9330ca1 0x25d44884af7889a) (w 0x2bee39e87ce95f3 0x262c4994afd8aca 0x1534572864c95ff 0x26dc1a789bc9603))))) (q (q (q (q (w 0x10642a94b0393de 0x28b42ce8a32960b 0x29342ce8a6e960f 0x2b3e3bc8ace9613) (w 0x15da585c2330541 0x166450e4b0d889e 0x202441a4b0f9436 0x20d64ca88c69013)) (q (w 0x276a588c6b314cd 0xd1a4e9c9d3026a 0xc0c1504b138eb2 0x2c5620c85548607) (w 0x2c5e4ec859d13bd 0x2c6651f8135140d 0x2c6e50181351439 0x284e509813514ad))) (q (q (w 0x217a58ec73b0ced 0xd6c4f5485f9032 0x296a4f5c9ef140a 0x25e24f7ca17026a) (w 0x2c7e49b878f1032 0x126c447892f11f1 0xc7c1a34b218532 0x3a592c1291647)) (q (w 0x135c57e4b278252 0x1bb43cd44d789a6 0x2ca6227800e95fb 0x224614c880f1121) (w 0x2cae454898b12e1 0x14bc2ab4b2d8f1e 0x2cc63a18676965f 0x274c096812f1411)))) (q (q (q (w 0x182c3b8855693a7 0x17ec30484a29667 0x280c1aa89ec966b 0x123c25a8490966f) (w 0x2cee4c588a89673 0x15244a489671225 0x2b9432a4b3d8cee 0x18240938554967f)) (q (w 0x171c31f4b418832 0x20d641a89929687 0x24524c9cb3f0a99 0x17744e64b3f9272) (w 0x2d1e1868290968b 0x2d2610582091465 0x232c5a5c97512e5 0xfbc5a7c78d169b))) (q (q (w 0x2d4e571897096a3 0x148c3c78b558a92 0x2c363198b0c96af 0x1f4a4a5c9951295) (w 0x17f42514b598f4a 0x2d763a2854896b7 0xa3a447c88f0531 0x12ec2514b5f84ae)) (q (w 0x6442e54b618b7a 0x2d4c3c541918a72 0x5540a9800e96c7 0x824096818496cb) (w 0x1bac186828e96cf 0x96c14f832296d3 0x26325b5c35d06a6 0x2cd455b4b6d95ba)))))) (q (q (q (q (q (w 0x2dbe4ba898c956f 0x2c9a5b8cb6d0f89 0x17943e24b73827a 0x124c012834a96eb) (w 0x155430384b7078a 0x14cc251800f0832 0x1d9a5bbc7650a62 0x128c18f8b798b7e)) (q (w 0x155c20f8419001e 0x2dde5b98b770ab2 0x128c5bdc6091629 0x1c1439c4b7d8a62) (w 0x2e06091800e96ff 0x2540be4b838266 0x13c402e8492812b 0x2e1e3fa8a30970b))) (q (q (w 0x183a5c4c6ef0e71 0x155c55b84250b7e 0x2d9419187670ab2 0x155a0b6c16d02a6) (w 0x2e0c191c55916c2 0x280a212c52f0af2 0x2e2e4dd8b6186b2 0x96c212829f02d9)) (q (w 0x1fd4517416d8a5e 0xb6416b8400884b 0x2e3e1918abc971b 0xfac568cad11311) (w 0x2e4e09581849723 0x220644089751195 0x1d9a5cac41d0d0d 0x143c2494b978f66)))) (q (q (q (w 0x2df25cdc4191733 0xa7c5bb8ab70276 0xcba5bbc25b0536 0x2df61ce85e516e2) (w 0x1e6c1a9835716ed 0x3a5bbc76b0b2e 0x15e40188b9d81d6 0x16fc2e285530aae)) (q (w 0x3bc5c74b9f8a5e 0x1dac1b18b6b01e6 0xa7c3da4b6b8a5e 0x1f8e1b1825b0fc6) (w 0x25725c7c1ef0c9d 0x1c44569c49b15a6 0x2e8e3fa83629743 0xfba5d2c9751235))) (q (q (w 0x2ea60f78ba787a2 0x2eae49a897511d5 0x2ebe3298bad88f6 0x222c5d8c96d1005) (w 0xef41504bb3800e 0x2ec447a43ad875a 0x1f121dec49b000e 0x2ed632a8bb19556)) (q (w 0xd225dbc9870f85 0x25b447a4bb99616 0x2ef639d86749777 0x15925dfc37f0f85) (w 0x262c4744bc18c36 0xc741504bc3921e 0x1bfe37f8680978b 0xebe1d783c10541))))) (q (q (q (q (w 0x19da306c60d16b5 0x2b5c3e94b5b844a 0x2036407880c978f 0xa42407c31f01e9) (w 0xd5c11c86830e5e 0x1d9c1bd83449793 0xa4418282a1063a 0x15143a086729797)) (q (w 0x2f36408890f128a 0x193a5e7c05904b5 0x2f4631188111266 0x2c8a48ec9391239) (w 0xf845464b23824a 0x261c4cc864f0f8a 0x246c40e88131262 0x1e7c29185651232))) (q (q (w 0x4542a34bd38bba 0x1e7c3e24bd58bbe 0x2bfe57f88a897af 0x280a577caef0c9d) (w 0x10245164bd98eda 0x2e443e24bdb946a 0xcc457983ea9723 0x2ec65d8864e95e7)) (q (w 0x2a745eecad50c9d 0x9ec12d4bdf83d2 0x1ec4150427b85ae 0x7a40a58a9897c3) (w 0x23be49c88ee9533 0x5a2429c81b10a5 0xb5c12d4be38286 0x2f9e204854497cb)))) (q (q (q (w 0x26325f4c4f10ca9 0x1f042a68beb95f2 0x1a0c34386ef0806 0x1f1439e854697db) (w 0x204c40c898d122a 0x1a455c8ab115e 0x151a401c8051006 0x26343a288131222)) (q (w 0x201645587c50662 0x151a48ac7690d01 0x3d25f7c3330e8a 0x1d9c00787b50b92) (w 0xa7c19d8341047e 0x2fce361847897e3 0x5a25fac6230c9d 0x12d42154bf780de))) (q (q (w 0x1a0c39c823f17f3 0x2f8a5fdc7c10dde 0x14d44088bf1109a 0x1bec3e084a31312) (w 0x1edc34086870dde 0x2af25f8c79f0f9a 0x15140a186110a42 0x24cc48881690c9e)) (q (w 0x26344088813109a 0x100c5fd8abd9312 0x27b450d807517e2 0x14ec3cf825b06c6) (w 0x2fc610083dd0bba 0x1a0c39c803317f1 0x2e5e29a8b9697f7 0x1bf437d82a10946))))))) (q (q (q (q (q (q (w 0x1df45f28bf097fb 0x2fca3cac7950f32 0x10245074be580ea 0xe444024a07940e) (w 0x24d45f44a0f821e 0x23ac37788130e72 0x1b0c55e84790f82 0x2af62ee843100ea)) (q (w 0x288a5f4c89112c9 0x8043cf89ed157a 0x2e262788b8897e3 0x26345f9c6550f82) (w 0x244440888131266 0x286a488c5dd121e 0x102450d4bf197e2 0xb5c5f88bff9446))) (q (q (w 0x1a7c02c879504b6 0x114c22686a10d46 0x280a3cac7991376 0x283c3ca8bf186ae) (w 0x1e564dd85dd0f3e 0x2fca600c4af0f81 0x204440c8989126e 0x20662ee88c9119a)) (q (w 0x11bc238826f13d9 0x19545018a1b0472 0x2624408887f1266 0x1a1c377821b0f82) (w 0x1a7c1238769122a 0x100c2ee844d0d42 0x11343cf8a0f17fe 0x280a238c2010bba)))) (q (q (q (w 0x153418e887f821e 0x1bf45fe89110542 0x2fea5f9c5dd0e5e 0x2fcc48a868304ea) (w 0x1da429d877d04aa 0x1da45fd891497e7 0x1f045e8898897f7 0x96c16b8bfb0dde)) (q (w 0x1a8c34f805917e6 0x114c226879f0d42 0x11c410085dd0a76 0x2fce07b854c97a3) (w 0x280a442c81b1109 0x2fee3cf85dd141e 0x9f613a827d1795 0x2f2e32a8bab08ed))) (q (q (w 0x2a2c5fec31f001d 0x1f141bf8c03868e 0x275449988111312 0x13c407b81090caa) (w 0x9f448887390a9a 0x8043cf82550bba 0x286c03a847684fb 0x27b449a881311d6)) (q (w 0xb5c39c84f10caa 0x1e6c2b6827d04b6 0x1df42188bfb0eda 0x1a84351869f00b2) (w 0x11c410085dd089a 0x11de12a82a084fb 0x27b42b6c3bb0756 0x19cc10d86c3069a))))) (q (q (q (q (w 0x286c51189d50cf2 0x251c501844d0eda 0x204c3a080f70212 0x24444c685450a9a) (w 0x9f4377872f0f82 0x1e542388bd1141e 0x26ec351869f0402 0x281213ec5dd0f3e)) (q (w 0x1fd450c44718fea 0x1cbe40d88b08cf3 0x1e56208840b1489 0x19e2409cbb30531) (w 0x1bbc3e0427d84fa 0x22c625e842a9037 0x2f243418687004e 0x96a475c76d0472))) (q (q (w 0x127c3b387b5053e 0x3c2158537063e 0x16448a86830066 0x2eac32a4bb38ed2) (w 0x8e43f08bb297a3 0x3d25d9c7690d06 0x5ac0b480f70286 0x28f425182010b92)) (q (w 0x280403a87f50df6 0x204442687e1149a 0x1d9c3ce87c11312 0x8fc0078537063e) (w 0x1726377876900b2 0x1d44d984fb1795 0x293450080d10402 0x1fd43f0872d147a)))) (q (q (q (w 0xb412d82db05ae 0x100c25e842b004e 0x2ecc47585c90d0e 0x1da43db80590862) (w 0x23ae3fa8a3c8b93 0x2ece39f88ab0661 0x283e5078391021e 0x283c5e5c7e11479)) (q (w 0x1f8450b4bfb8bba 0x17243fa8bfb180b 0x1a8434f877d04fa 0x114c226853b1376) (w 0x1fd45e545c98bba 0x26ec507827d1797 0x222c14c4bfb8bba 0x301e5f585469117))) (q (q (w 0x30262a3873d0f81 0x1bbc605c73b0ce5 0x280418787391222 0x25240b5807508e6) (w 0x204440b89b3109a 0x243c48984f109f6 0x29dc204854d1326 0x2f2c10087e1149a)) (q (w 0x177422686a30d3e 0x205e03a847888e7 0xa8247ac8f50935 0x9f42394911874e) (w 0xa82239c5c91376 0x300c5e5c3bb0756 0x8dc5fe4c0386ae 0x27a21a6c34d068e)))))) (q (q (q (q (q (w 0x2ee25fecbcb0fc2 0xd321bdc75f06f6 0x16412a835717fa 0x1cf43e24bb98eda) (w 0x204448789890a8a 0x1d423c88e917fb 0x29dc50084090d86 0x10c41bf87e1149a)) (q (w 0xb5c55e4c0d8bba 0x19e43cc825b0402 0x1d0433b821b0686 0x243c4a285450e7a) (w 0x1d423c88e91022 0x29dc50084090d86 0x2ee460687e1149a 0x1a8c34f80590862))) (q (q (w 0x3dc2ee8453089a 0x11cc13e8c050212 0x9f64dd85c917f6 0x1a0a1ecc29d07b1) (w 0x262c42644738df2 0xad41a345c99152 0x2af60878332928b 0x1532476c96711d9)) (q (w 0x19525dcc811121e 0x1c043414bfb9512 0x303e39f87d2981b 0x1a608cae31099) (w 0x28a23fec7ff0ffa 0x9f613e87ff8fd6 0x220a609cb8d04b5 0x246454e488392ce)))) (q (q (q (w 0x177c327481d903a 0x305e0fa864e982b 0x2f7a5e9c61b17a5 0x287c2ee84310c3a) (w 0x9f64dd827d1452 0x213a5efcc0304b5 0x2f745e0484f92ea 0x1fac13e4bdd8c36)) (q (w 0x300e2918bc084fb 0x2fa260cc5df13a9 0x1f4c16887110796 0x17241994c1b8f9e) (w 0x11245bb45c982d6 0x1a8434f80590efa 0x30762cb879a96ef 0xc7c2ad8027001d))) (q (q (w 0xacc1a482910eca 0xace5b9834d0466 0x8dc60fc533001d 0x2f145b983490ece) (w 0x12845ef860f0566 0x16142cb845d093a 0xd5c1a6879b06f6 0x1a8434f877d04aa)) (q (w 0xace02c8b730eda 0x1fac1bdc7e10f69 0x2f1602c845d0942 0x2dfc5efc4290d0d) (w 0x1d9c2998c21801e 0x1df419c833f178a 0x1db435086a30d3e 0xb5c14f829b0fd6))))) (q (q (q (q (w 0x2ddc22e84db093a 0xc7c610433980b2 0x12745b98349067f 0x2f163b6845d09b6) (w 0x3c610c23f16fd 0x12743b385331847 0xcf43b6845d09b6 0xb5c5bb8339178a)) (q (w 0x1a8c35087eb0536 0xdec3be80590d3e 0x1174250829f0fd6 0xf1219cc05916ee) (w 0x14bc55b879b06a6 0x1df419c84530b0a 0x1db43f5869f00b2 0x55a19cc29f0536))) (q (q (w 0x128c2df8767063e 0x155c2ac85790976 0x114c2c2852f0646 0x2dcc3b686a10efa) (w 0xc7c611432380b2 0xdee3b683470686 0x1ce219dc33b067d 0x90c29985590cfe)) (q (w 0xcec1a58c21001e 0x1a8c34f837b0f32 0xacc5b9876d0d42 0xb5c14d86410fd6) (w 0x117426d849d0672 0xc8e02c8b770646 0x96a19cc07502d1 0x16432082b30646)))) (q (q (q (w 0xace13e8a1d0fd6 0x1f0213ec27d1439 0x5aa191c8111312 0xb9c5c4433b8216) (w 0x261c1f886530f86 0x9ba19fc8c71262 0x1f8a1bdc2250d86 0xd745b58767173e)) (q (w 0x16143b580591432 0x18442bc47998a5e 0x24cc0b2864f0286 0x1f144c48811109a) (w 0x2adc4ea81070bca 0x8042978a290722 0x16143b580590f32 0x1e643cf8a288f33))) (q (q (w 0x113422985850f36 0x26ec350869f0efa 0x9f43b582b30fd6 0xe4440e833e84fb) (w 0x186c3fa8a190402 0x9f4514879f143e 0x26ec351869f0862 0x1cfc3e2427d8fd6)) (q (w 0x26243f1c3310f33 0x28aa408c8111152 0x9f613e881d8fc2 0x194a454c6111571) (w 0x34a4c4c56b15aa 0x10a42aa43098612 0xdee03a837a956f 0x27d64fa861b1401)))))))) (q (q (q (q (q (q (q (w 0x9f6159827d1405 0xace4c788af0fc5 0x1e6a067c089019d 0x3523f1c59b0ed6) (w 0x182c2ab4ab98126 0xe440f78bb096d7 0x1e7c2ee86230cf2 0x1dac3ff8a1d1456)) (q (w 0xe740f18bb096ef 0x2e7e5f487109713 0xe245e2c4cb05a2 0x192c3e78a8d055e) (w 0x24c44cc87c10f8a 0x246c4ca8975130e 0x17743cf8c031232 0x30861b087e29237))) (q (q (w 0x7bc3e98abf067d 0xd7c50c839107a2 0x287219fc6230f3e 0xcfc3f18a1f1236) (w 0x1a7c218877d0d1a 0x188c3ff827d0d46 0x287440c83ea867f 0x5b41c883d103de)) (q (w 0xd841af827b1432 0xcfc2c884530f36 0x1a7c02c877d0f3e 0x9f432086a30d42) (w 0x2ddc19287ff0f6e 0x2e942b2416d9456 0x33e05380ce867f 0xfc21bcc3790785)))) (q (q (q (w 0xe744eb43c385ea 0x5b63f0816c8d47 0x20661ac876d0f35 0x266c4878a930a89) (w 0x24dc49989391316 0x188c1e881ef0c9e 0x2d843cd8769140e 0x164440c8a170bba)) (q (w 0x164440c87e108e2 0x28245c587e2921f 0x11342c88819121e 0x9f40ad869f0efa) (w 0x9f2487c16d0ffe 0x301248dc16d16c2 0x28243ff843117a6 0x1a7c13e891b0fc6))) (q (q (w 0x5b44878a0b0efa 0x2f6a0b6c16d08e2 0x100c1a689151826 0x1f042a2837f0dde) (w 0x26544c3890d0f8a 0x2f045ee891903b6 0x10c429188eb0f3e 0x16843b680591576)) (q (w 0x24421a6c5dd1032 0xd345c344718762 0x1a7c0b6891b0d42 0x1ffc487827d0efa) (w 0x246c3f184250fc2 0x5b613e877d0d3e 0x1a7c48d87e31439 0x28aa13ec27d0efa))))) (q (q (q (q (w 0x10c43f08a1f17a6 0x1ffc487816d04fa 0x9f61878ab882db 0x15521a6c59f1031) (w 0x1fcc53744258806 0x2fac2a2469f82da 0x23ae20486a18f92 0xfc2487c52f0ab1)) (q (w 0x1a7a488c39703e6 0xf443e9469f8fc2 0x1d0c33a49198c5e 0x1dac60e491b8666) (w 0x281e1af87e2926f 0x28263b585850f35 0x1e6a505c2db0179 0x18bc2b54ab98dce))) (q (q (w 0x1d0434b4abb886e 0x4244ea4b778ad2 0x2f6e2f5855c970f 0x2c82602c5eb0a8d) (w 0x1aaa0c4c1890316 0x62e3be86c90cc6 0x251a5e1cbc308f9 0x304e3e1894796de)) (q (w 0x15d260ec6350ae9 0xa82611c5350c66 0x23521d4c3a9076e 0x235648083b792fe) (w 0x17ac603cc070f89 0x1c243858b20984b 0x30a63a0869a984f 0x19d2615c5170925)))) (q (q (q (w 0x1bcc11087c7128e 0x253e4b3894e985b 0x1f1a616c39f1859 0x25224a3c67b128e) (w 0x1da43cd494992ce 0x30c63be86c9185f 0x1f144b9cb6f12e5 0x1e7c619c78b16df)) (q (w 0x30de553896e986b 0x30e621b878b0ad6 0x1e2a61dc5eb1869 0x30dc2b34acb9596) (w 0x2a3261ec5230f16 0x100c33b4c3f9596 0x1e2c5a985469883 0x1b1435d8a4696a7))) (q (q (w 0xb6402a825a9887 0x311602686aa85b3 0x30f2623c1350ab1 0x1d8c1a24c498c5e) (w 0x1d8c1a44c4b8e9a 0x14bc6234c4d8e9a 0x20340034c4f8ef2 0x6ac04f8188901b)) (q (w 0x15da04fc1df034e 0x1e1435541898c66 0x11f2628c6630d8e 0x17ac3e24c5380e6) (w 0x315e32f869898ab 0x31662918b631809 0x5624a2c9450691 0x28ea62dc00b0012)))))) (q (q (q (q (q (w 0x1f9451e4c5d8fda 0x195e32b818498bf 0x35a467c8d1119d 0x197c34d4c618a3a) (w 0x1f2a632c43718c7 0x1b442484c678f3a 0x25d44a64c698a2e 0x25d63008556929b)) (q (w 0x1a92635c1151809 0x9c2ac4c6d8cc6 0x2664317833e98df 0x21964688864867f) (w 0x31a2638c79f0fa1 0x1e7c48c4c6988a2 0x1e3c5a683ee98e7 0x275263bc3d118eb))) (q (q (w 0x235a63cca29072e 0x2eee20a849b1776 0x31ee525840914e9 0x90a63ec31f02b1) (w 0x2a6a015c02b056e 0x1445054a9b805a 0x15f62c4857c80a3 0x313a504c77f1411)) (q (w 0x4b45514a0b8b0e 0x2d9e1a88b669547 0x30325cac7751729 0x81c0674c0d8ede) (w 0x2f7e3ba8bde819f 0x3192623c779188d 0x52c55d4c4f8d6a 0x135e31584d69577)))) (q (q (q (w 0x2f225c4c5e51711 0x202c0034bc98eda 0x200640080069017 0x7a003c807000d) (w 0x20f4074401f902a 0x201e443829881d3 0xa6240ac8890531 0x224c16a4299911a)) (q (w 0x20f6450831a85ab 0xc6a443c8a30635 0x229418d4889913e 0x223645983768637) (w 0x126a1bbc8b506ed 0x23cc24d489391e2 0x228647b849a913f 0x126a451c8f90935))) (q (q (w 0x23f426c449b91f6 0x2296485852c89b3 0x16ea296c9090a59 0x24842dd48b3923e) (w 0x16ee49185ba916b 0x1982478c93f0cc1 0x250433048f39286 0x198649e866091ef)) (q (w 0x1ea23a3c96b0e8d 0x26143d448f99302 0x1ea64c187a891f7 0x2232431c99510c5) (w 0x265426c488d932a 0x22ce4ca88b289b3 0x1d1a45ac98b1169 0x259c00f47479316))))) (q (q (q (q (w 0x214649c8850803f 0x2182074c93901d1 0x234441d486191a2 0xb5646882d49077) (w 0x20ba1bbc8d106ed 0x25f443a482f92fa 0x23464be88de90eb 0x201a46fc97d12b5)) (q (w 0x25f4444480792fa 0x224e4be88929113 0x1982296c97d0a59 0x25fc420466192fa) (w 0x21ae4bf886a9083 0x254a45cc97f1171 0x25fc40048fd92fe 0x20564bf88149003))) (q (q (w 0x208a44fc97f113d 0x25b4421482392da 0x21b64b6886c9087 0x235a43cc96d10f1) (w 0x25b447148d792da 0x20f64b6883c91c7 0x21ba478c96d11e1 0x258446c486f92c2)) (q (w 0x20ae4b0882a91b3 0x1a44dc9611135 0x258414c400792c2 0x22864b088a08533) (w 0x20da412c92f1049 0x24bc4234837925e 0x21664978858908f 0x239246dc92f11b5)))) (q (q (q (w 0x24bc48248e5925e 0x2426497892a920b 0x228a405c92f1015 0x231441c48a3925e) (w 0x21ce46288729073 0x21f242dc8c510b5 0x2314413487d918a 0x21264628848904f)) (q (w 0x20b245fc8c5117d 0x2314433482d918a 0x2276462889c90cf 0x30e218dc8c50635) (w 0x1b8c5e448c58d72 0x246e112891a9217 0x19ea48fcb4f07e1 0x2cc41974921844a))) (q (q (w 0xf445a84923844a 0x24be20f800e9257 0x24e61c7839113cd 0x24f636286c11489) (w 0x24fe18b83151025 0x250619b83310446 0x250e36e841d0925 0x9412149538a2e)) (q (w 0x248a4adc349128a 0x124a491cb3b152a 0x258636e85170842 0x1a0c18e86fd0789) (w 0x1ddc62683430692 0xcc24b3c6df0472 0xd224b5c78d1656 0xfaa4b6c239063e))))))) (q (q (q (q (q (q (w 0x25fe3c7897d969a 0x2d543c8498187a2 0x25f64be878c9307 0x4cc007498587a2) (w 0x145c37584909317 0x2d561c78980932b 0x14ac5e4c4391005 0x228a61cc5670ad6)) (q (w 0x2932632c62d0c4e 0x28aa63fca770812 0x8dc1a44c8187a2 0x293435f8a769907) (w 0x288c35f8a1a990b 0x294c35f8a3e990f 0x322e60f8ace9913 0x156a5a6cb4d0f1d))) (q (q (w 0xbc1a24c8d8806 0x324601581be991f 0x1cec3e04c938686 0x325654a8aa90cea) (w 0x325e29385250779 0x30460b58c110a99 0x19da5e8cbd108f9 0x3dc3a083430436)) (q (w 0x2b8c54a854d0a8a 0x326e0308c969933 0xcc264ec6110afd 0x2d7659d8ae316ba) (w 0x204a402cbb31009 0x10025d9c24b049a 0x18545ac4c9f878e 0x3286082816a96b3)))) (q (q (q (w 0x326a651c6170c9d 0x4240b5854700d2 0x8344ea4c9b8bbe 0x2b5c3274ca59346) (w 0x220e4418976994f 0x173c2a24ca98f26 0x32b630a864e9957 0x9441364caf8b9e)) (q (w 0x32ce2e78ca29963 0x3f465ac14502c9 0x32e63348968996f 0xe9465dc2991179) (w 0x32fe0038844997b 0x90a656c5d31959 0x12fc0584cc18562 0x19d411384129987))) (q (q (w 0x4ec2ab4cc58ce6 0x33263b9860b198f 0x2c12665c4471549 0x102423e4ccd8c0e) (w 0xf4c3e94ccf80ea 0x434208801e99a3 0x5a200fc22700d2 0x1952669c0610292)) (q (w 0x22dc1d04cd58bba 0x336632f825099af 0x156c25f802d0859 0x336e3bc813b037e) (w 0x104a66ec5830aad 0x337e139867b00d2 0xe2c670c7a30f89 0x339620f849299c7))))) (q (q (q (q (w 0x1f42561c7791585 0x1f52673c2c50592 0xef2674c2c50592 0x3f46598ceb8292) (w 0x33be44f890099db 0x9ba678c3670685 0x214c03081690086 0x254437b4cf3910a)) (q (w 0x1a41374cf59126 0x33d61548cf499ef 0x225267cc7110f9d 0x19ea67dc2f9100e) (w 0x33bc27f4cfd8036 0x1e14226857499ff 0x340e15486f69a03 0x2372682c4470945))) (q (q (w 0x6c683c413101a 0x342e3ed8a2a9a13 0x342a686c01b02d5 0x2bc40f4864f0c46) (w 0x222a687c79312f2 0x1f42688c371107a 0x343c5144d138e22 0x345632f87469a1f)) (q (w 0x1bcc68bc2a70f91 0x1bc42078bcc9a33 0x10241d08bfc9a37 0x23fc17c84ff052e) (w 0x32cc4498895116e 0x34644bd88531936 0x2bc432a84c91552 0x25c468d8ae312f2)))) (q (q (q (w 0xe146704c9b8f26 0x13246598b209a3b 0x326c1748d1d0caa 0x25e45788aa91a32) (w 0x326e3c989711a36 0x5ac0b4801f19d9 0x346c64d806f0186 0x25c44bd885312ee)) (q (w 0x25e457886550992 0x185c44f401f8f26 0x225c3d187c10de2 0x2aa468c82f919f6) (w 0x2bc432a84c912e2 0x200a061c79312f2 0x9bc0a28149044e 0x23fc27f807502d2))) (q (q (w 0x214c30b889311ea 0x1954264897b110a 0x326e3c9897915e2 0x1bc42538c0b0f81) (w 0x30c1618c9a99db 0x2bc40f4865519da 0x25c454a8aa912f2 0x185c59040c38f26)) (q (w 0x195467684c91937 0x347454a897915e2 0x347e3c989711552 0x347a46ac8d509fd) (w 0x7a468c80c305d2 0x30e3c989711552 0x47268cc66b12d1 0x336433b4cbf997e)))))) (q (q (q (q (q (w 0x33ac43d822704de 0x185c0a48d091146 0xbac0b5816901b6 0x33b4061806f09f6) (w 0x7a432a84c9003e 0x25ec4428853064a 0x343c4bc8af1152a 0x7e3c989711552)) (q (w 0x193a061c21b19e1 0x2bc400f8cd983d2 0x1a6a00fc79312f2 0xb0c62b4d0f808a) (w 0x4340b54d1f8592 0x25244bb4d2180d2 0x197c3c886751a47 0x15342078c969a4b))) (q (q (w 0x135434b4d278a8e 0x3432695c4cf1a53 0x36c4064d0d80d2 0x99c113816b02d2) (w 0xed41d989e69a5b 0x343e0218d0e9a5f 0x5a4698c85312f5 0x129c2094d338f22)) (q (w 0x34de32f86729a6b 0x33f269cc18d03ad 0x34b467b4cfd844e 0x33de4a889590ffa) (w 0x200269dc4f311e9 0x334c0b48d3d828a 0x34b66698d2c9a7f 0x7646a0c4cd016d)))) (q (q (q (w 0x226417c829507ae 0xf5a460c8c11066 0x225446182f9052a 0x133405b882f1012) (w 0x200c06e81d503a6 0x5a40b280691182 0x1fbc50c43d799a6 0x19ea417ca291013)) (q (w 0x17ca460c4ad0966 0x24a4461c0fd01f2 0x350e47a88a11006 0x14fc2d780e10a59) (w 0x16be2978cdc8a7f 0x331666285430ce5 0x344a6a2c4b319e9 0x2c8444f83cb12ba))) (q (q (w 0x230433a8d250e76 0x25bc55f8971152a 0x22444ac4d138f26 0x4726a4cd031a8f) (w 0x1f3a6a5c5cf0ba6 0x13cc2658cc50e76 0x211446e8d4b1642 0xf2c6a482991122)) (q (w 0x36c678837f07d6 0x89c0b4816b01ee 0xc940ad821b04ce 0x25ec42988cf04be) (w 0xba41ee8971152a 0x2bc432984a905de 0x25bc55f820112f2 0xf2c5ac42998f26))))) (q (q (q (q (w 0x306a662cd491a8a 0x331433a8d250e76 0x25bc55f8971152a 0x352433a4cc58f26) (w 0x1f543e783cb0e76 0x25c454a8cc50996 0x12a43c9896f157e 0x7c31186530532)) (q (w 0x8043c9897915e2 0xa6641782ef05d2 0x33161e587a70fa5 0x35263ed87ef1479) (w 0x178c6a6c149197d 0x33aa6a7c0db0bb6 0x36c2d68d4519fa 0x35462a18d089a8b))) (q (q (w 0x126c6a18cb51019 0x1f9c5414d538b5a 0x19ca6a4cd491476 0x34c43c94d558966) (w 0x235c49385f29aaf 0x150c6a8841301f2 0x35663bc85ae9aa3 0x5aa14cc2991a91)) (q (w 0x1a926a2c1691a8a 0x1c543688d5b889a 0x357e32f8d0e9abb 0x2a5400f86211a89) (w 0x25ec429826712e2 0x351614c82010f26 0x24044208d4b113d 0x14bc2ad484189fe)))) (q (q (q (w 0x21146a5849a9ac3 0xc946698d2d000e 0x5a40b580db044e 0x1e4c4bd885304ce) (w 0xdb40eb4d2d8402 0x200c44583c907d6 0x34b42668d4b99a6 0xba400f8d450ca6)) (q (w 0x2bc443288cf05de 0x5ac06d822712f2 0x25ec429826702d2 0x353c14c82010f26) (w 0x99c113816902d6 0x214c100801f064a 0x34b614c879312f6 0x19ea6a2c8c11aa5))) (q (q (w 0xedc47e84131a06 0x210427f80fd1202 0x25e45788d450ca6 0x25c454a88c119e6) (w 0x5a4034807502ca 0x21063c9897b10a6 0x255c67b89091185 0x12646a8867b1a06)) (q (w 0x1d403482651082 0x2214429816902ca 0x2a54460897b19e6 0x227a132c79312e2) (w 0x340c33d8d350b9e 0x13fc48083b711fa 0x349412843b79182 0x20044ac88771a06))))))))) (q (q (q (q (q (q (q (q (w 0x9bc0b580db101a 0x35141db86529083 0x230e0a28d4a876f 0xedc3108653099a) (w 0x233c177884100ea 0x2bc4432888510a6 0x23044bd8cf312f2 0x9943c98971152a)) (q (w 0xc9410082f505d2 0x254443a825084cb 0x19ec33b8d030cbe 0x9940348d0d04de) (w 0x7c6968cf31182 0x221442982e90402 0x1e4c4b88a9512f6 0x39c0b342658532))) (q (q (w 0x19ac3a3852d0a7e 0x33ec1b883690f86 0x191417c8c3f112a 0x214c2e885dd03fe) (w 0x339c4b88aa912f6 0x1e4c4b78abf0f3e 0x13d467c4299854a 0x29417c80c70c86)) (q (w 0x211446f882b1136 0x47401f8d5f107e 0x5a40b580db197e 0xa9413382270532) (w 0x214c2f285e10bba 0x339c4a5897b1076 0x1e4c4b78abf0f3e 0xede03a847a8533)))) (q (q (q (w 0x205430f83d3187d 0x197c1288877113e 0x343467e86770552 0x5a40b580db197e) (w 0x2a54442885304de 0x2afc3cf8ce712e2 0x1e4c4bd8cf312de 0x104c379867a8a7f)) (q (w 0x19ae44a88d305f2 0x187c32984cb0f9d 0x1bcc15387c29083 0xbe4037853e91bf) (w 0x7a44208893112a 0x17842ee83250532 0x25e457885e50ba2 0x237c4b78abf19ce))) (q (q (w 0x1e4c4b88aa90f3e 0x14fe449883e8533 0x5a40b580db023a 0xfaa67bc267044e) (w 0x2c843df8cf98796 0x8044208cf71a26 0x17842ee83250532 0x214c46785e50ba2)) (q (w 0x339c4bc8af112f6 0x1e7c46f896f157e 0xa663c989711552 0x33de06384f51125) (w 0x1f0a689c7b91a31 0x104c6898c0b9816 0x3464279847a9a33 0xa5c44988890742))))) (q (q (q (q (w 0x22ec0528cf705f2 0x14b446c882b1136 0x21144218045007e 0x36c08e8cbf107e) (w 0xc940f4816902d6 0x20ec42985d10bc2 0x2a544b78aa912f6 0x1e4c4bc88ef12e2)) (q (w 0x99c15285dd0bca 0x36c6a6411d844e 0x474100816902d6 0x214c1928267044e) (w 0x17742f2879312f6 0x14b606d8cbe823b 0x18846a584cd0ca5 0x20ae100880d0936))) (q (q (w 0x19ea44dc033001d 0x197c4b44cf78f7e 0x17840a2882a9a33 0x219442988cf0ba2) (w 0x804679897915e2 0x2052415c79312f6 0x9441f588770792 0x19dc33d865f0f7e)) (q (w 0x20ac0348d0d04de 0x2a544428853119e 0x25ec1008cf312e2 0x356450d482b8f26) (w 0xf241f54d2d943a 0x13340e94d45870a 0x351459086210ca6 0x1a465f80dd03a7)))) (q (q (q (w 0xc94415816902ca 0x214c46785d10bc2 0x17944bc8af110ca 0x25ec1008cf30bba) (w 0x47417482ef0f26 0x34e2415c01f04ca 0x188414b82c5058e 0x1ff442b849b0cd6)) (q (w 0x1d40a28007101a 0x215e192852d02d6 0x94417c88791131 0x19ec161865f0552) (w 0x1a4686826f0cee 0x2cc063485790ae 0x94443b889f09ea 0x5c68686770cbe))) (q (q (w 0x9bc0b580db197e 0xc9442b806f05d6 0x18841eb8652802f 0x1a403a866b1126) (w 0x742063c16900de 0x31c1ebc2c5058e 0x5940348cbf01ba 0x7a4679801702d2)) (q (w 0x21944428853064a 0x13ec23e40179076 0x1bcc5de88de818f 0x47441580168cd7) (w 0x25e454a8af10532 0x17943c9897b12e2 0x9942ee85e10ba2 0x2c9a00bca23003e)))))) (q (q (q (q (q (w 0x15ec5618557089e 0x291200fc52f0b06 0x59403a80f719ba 0x9ba08ec52f02d2) (w 0x39c2a342658032 0xaa468b429981fa 0x337c11388c29057 0x73c32984f3099a)) (q (w 0x214c590880711a6 0x2bc44b88a9510ca 0xfbc1b4888512f2 0x1e4c4bd88cf07e2) (w 0x215e38a87d8899b 0x233c1f783cd0999 0x74a266c79312f6 0x2bc44bd8865119e))) (q (q (w 0x3741e6879312f2 0x5940348061197e 0x214c19284cd02d2 0x233c1f8839507de) (w 0x17943df879312f6 0x233c1f885e10ba2 0x23720e9c79312f6 0x133666f825110fa)) (q (w 0x230e113806904e5 0x202c1d280f91969 0x237e403888f116e 0x230469280750999) (w 0x884157826d04e6 0x2a544298cd311be 0xfc41f7836912e2 0x25ec44288c3119e)))) (q (q (q (w 0x160c57b44cd8f26 0xf341f748df8a5e 0x1e4c4bd88cf164f 0x74e19281d3099a) (w 0x33cc1288d3d10ed 0x19ec692854302ca 0x32f411082af04da 0xda44b88a9510a6)) (q (w 0x1e4c4bd88851186 0xf3419285df0bba 0x25ec46783f107de 0x74e00b81d30f26) (w 0x5a40b580430a59 0x4ec69644cd84e2 0x30fa65ac9d5143a 0x1d465a4cbd8c46))) (q (q (w 0x214c44288c3099a 0xc942f2879312f6 0x355c0b24cdd8b9a 0x32a6654827099bf) (w 0x9ca66eccdd105d 0x25e2441c7931106 0x5c66e4cf391de 0x1c543564cdd83a6)) (q (w 0x3dc0614d0d8f06 0x20ba061c16b04e6 0x74e66e85dd03a6 0x3376297813b0ab5) (w 0x74a648cc9119e1 0x221406141d383d2 0x30e12f815b10a6 0x20a42dc80a30351))))) (q (q (q (q (w 0x13ec401880d0936 0x36c11084f709e6 0x9c432a864f0086 0x5a40b588c304e6) (w 0x214c442886115e2 0x1d43c9897b12f2 0x3f440189028147 0x1840378d2709fe)) (q (w 0x1f143d08cea8353 0x5ac0b4837f01b6 0x2aa468d81a90186 0x2b8c4bd88531a42) (w 0x16e6264879312e2 0x20a625384ab1799 0x247c4eb83bf1475 0x34840d480c306fe))) (q (q (w 0x240c27f486190a6 0x149c030806f1006 0x2184084854702d6 0x193c26485b91052) (w 0x2b8c5788d210caa 0x25ec4b8897910a6 0x19c43e045b98f26 0x325c47a85450b6e)) (q (w 0x9c414c80431006 0x34840d4816904e6 0x10c64b41a98992 0x2b8c0b482710a8a) (w 0x20a42798853110a 0x1e4c5e8897b12e2 0x1d42048c11021a 0x34d425388d48533)))) (q (q (q (w 0x235643c825090c3 0x19dc165888b0cbe 0x233c1f7888504da 0x33c410d867b055e) (w 0x59403780f710c2 0xf241bf81cf0186 0x97c0ad891f07de 0x230c4b88a95119e)) (q (w 0x214c66984c9110a 0x5c50c879312f6 0x25e4578864f0caa 0x28a430c1d30f26) (w 0x1d406184cd06fe 0x214c0e9832510c2 0x1e4c4bd88851186 0x1bc67f40a3802e))) (q (q (w 0x13360a28cea8187 0x33b430b80c302d2 0x25c45548a9510a6 0x13244bd88851186) (w 0x25e457886550c9e 0x1e9c3e840c38f26 0x30c3118d4890c3 0x1e4c4bc8af10c9e)) (q (w 0x185c24d40c387ba 0x9c402180db101a 0x1d427b816902d6 0x193c26480a30186) (w 0x221457888c30caa 0x1e4c4bd897910a6 0x183a051c1d3002e 0x16e2061c5590976))))))) (q (q (q (q (q (q (w 0x253c4bb45b98532 0x74c00b85b89207 0xf746a445b98146 0x20a40d48623129f) (w 0x2aa457886550c9e 0x25e4429888515c6 0x1e4c14c897b12e2 0x16e405181d3002e)) (q (w 0x50c00f401783d2 0x2a42051c779023a 0x1bd208ec4a70956 0x12ac0d4c8a312ae) (w 0xa662e68bf483a7 0x124200bc0171445 0x12432985b989e2 0x3ac00789350c22))) (q (q (w 0x213c56185570aea 0x14bc0518583003e 0x32dc409401f8ef2 0x3514051cd2119a6) (w 0xbbc17488cf10a6 0x4742648b2092ef 0x19543278cb31a3a 0x25dc48b893b1322)) (q (w 0x245e2ee82ef05d2 0xb663ec82d90afd 0x25de3ed891714e9 0x1fee32087b70ff5) (w 0x75c32988311a81 0x188c1e88cd31a7e 0x33c401581bd030e 0x27843fd8a75077e)))) (q (q (q (w 0x34840b580f70212 0x25e4429886515e2 0x25dc53b878f12f6 0x56c13482f505d2) (w 0x28d400f8a5304be 0x1aec5388785089a 0x61e36086b1127a 0xf340dec3951025)) (q (w 0x35146908cd3196e 0x233c42983ef07e2 0x1fee2ee864f1276 0x18443fd87db14e9) (w 0x1a943ad876105b2 0x1e1412f8d0d0e2a 0xb6463b8a7685b3 0x7c529818705b3))) (q (q (w 0x29c422687850d62 0x1b0451a893d0d76 0x2a240b44187802e 0x15ec30881430c9e) (w 0x20c629785830aea 0x1e3c4bc8af117e9 0x294c4bb8a8994ee 0x11343c282691062)) (q (w 0x24f436086bb14e2 0x124428d89ac84d3 0x160c418805d00de 0x20c416c8a529063) (w 0x28d40c385cd04d2 0x29c422687850d62 0x5c49e86c10d76 0x17743f78a74830f))))) (q (q (q (q (w 0xb663f38a8884d3 0x1e1400f8a5304d2 0x173416c401f889a 0x29c43588187003e) (w 0x5c49e86c10d76 0xe1467c401783d2 0xba4177888e803f 0x4ec1df8cf0830f)) (q (w 0x5e00b8a1e84d3 0x1e4c4bc8af10531 0x5e00b8a268533 0xb663298bab08f9) (w 0x1f4a418c8cf003d 0x2f5a4bbc8c7157e 0x1d6c3ec4a8986fe 0x2f3646783ea9757))) (q (q (w 0x19525e8c52f0afd 0x25dc1f54bad975a 0x30466628b2092ef 0x1512675c19b1165) (w 0x20d43ea4ced8a4a 0x1eb43e54cf187de 0x33e620684788f5b 0x34362c1852f1a01)) (q (w 0x2f268bc1570afd 0x11342484d2d801a 0x128a69ec6d11a73 0x1fea69fc5050a1e) (w 0x245e31187fb922e 0x155c2ac84bb0859 0x352e00581291a83 0x15e42ba805702ae)))) (q (q (q (w 0x1dfc3b6852f0b0a 0x329e6538a8c9a9b 0x1ab26a7c4c90c9d 0x245c5154d518e32) (w 0x354e3f587e11452 0x334c65b8d211005 0x354e6a98a1c99a7 0x353600b815b1a9a)) (q (w 0x251a6acc40308f1 0x251e11083950de6 0x188c6b1c79f1761 0x35366a68a189acb) (w 0x275463c85e51761 0x4ec63c8bb09acf 0x28a42a985590b9a 0x359e6b38a289ad3))) (q (q (w 0x138c00481570af5 0x16f425d863f085a 0x35a46b3813b0aae 0x18443208a290f3e) (w 0x1fac515852f1a96 0x1dfc3b6815b0fc2 0x1ffa6b3c5851432 0x359c50e86110ff6)) (q (w 0x1fee00b8d4d1432 0x2e462f283971721 0x353630f86151145 0x359e30f861511e9) (w 0x155a655c5251955 0x2e426b4c52f0b0a 0x73c0b44d6b8f3e 0x35be2ee864e9adb)))))) (q (q (q (q (q (w 0x193a6b8c4f90ca9 0xbfc1504d738bca 0x13ec4d442ff860e 0x5c3fa87fa860f) (w 0x50c218857e8ff7 0x35de2ee8a289aeb 0x35e664c837f17f9 0x1c123fdc1e90ff5)) (q (w 0x32c39c834b0572 0xac0da40cb835e 0xc040694d7b8696 0x32c6bd8bcb0366) (w 0x5a065c31f01e2 0x32c00740d3903a 0x18fc27484eb0102 0x34142ba857b0922))) (q (q (w 0x32d409d85fb0c12 0x2b0c29d846313aa 0x97c320851b0a5e 0x268c2c6877f0eda) (w 0x287448b8a288197 0x1f8406980cb1432 0x5c3fd87970fd6 0x275459a8cb48197)) (q (w 0x32046b540d38a76 0x20740d9ca191452 0x5c06587eb0fc2 0xc062978ac28197) (w 0x5a275cad107e1 0x10bc24749178fc2 0x24ec32a4ad19672 0x1a9416e825a9ad7)))) (q (q (q (w 0x146c2484d7b8d56 0x12404d40818102 0x111c282857b0922 0x1dfc12f815b01a6) (w 0x1634180852f08c6 0x34c3f581b281a7 0x286448b8d531456 0x2fc00b87970ff6)) (q (w 0x9c24440bf8196 0x10bc24440cb8922 0x6ce094855881a7 0x193c3cbcae50a8d) (w 0x323e6478346922f 0x1dfc3b680bf1571 0x2fe00b87fb0b1a 0x3a3fdc0490915))) (q (q (w 0x2b5c3e74ab98a6e 0x1e7c3e74d538c9e 0x5c3fa80be9afb 0x2ac0df401783d2) (w 0x5e00b8a1e817f 0x35fe09d8bcb068d 0x2a326c0c31f0695 0x188c6534ad795ae)) (q (w 0x1c40634d83878e 0x36161768b26818f 0x19526c3cb1f0c9d 0x347c1f74d89963e) (w 0x101c37886729b17 0x13cc3108652880f 0x111622284749b1b 0x255a695cd2b0ca5))))) (q (q (q (q (w 0x363e37a841511b6 0x36462a382af0036 0x2b8c378840f1521 0x353c32a4a919552) (w 0x132c26386969a9f 0x1c4a695cd2b1b27 0x1c5439c4d9592ba 0x366617983f09b2f)) (q (w 0x1f226cdc6b31449 0x18e42ba4d9d8dde 0x35763c18d5c9b3f 0x2b8c6d0c9710f1d) (w 0x1044086854c9b47 0x30ce39e8c329b4b 0x24d649a8b4b0f15 0x1a7c3534da78c9e))) (q (q (w 0x1a7e3bd87cd0d4a 0x25e26d4c3910f85 0x36b63278dab95e2 0x36be0ff84fb0ca5) (w 0xd1a6d8c1fb1829 0x1dac2ac4db3825a 0x36de2918b529b6b 0x4846dcc085001d)) (q (w 0x6126ddc17f0306 0x1e2a6dec08f0262 0x25c43c54dbf8d72 0x12c6224dc19af2) (w 0x2aae5558650988b 0x159a6e1c73d0acd 0x369a56ac64f15aa 0x1e7c5c44dc58bca)))) (q (q (q (w 0x2240c24b898c46 0x30ba6e4c12b1b8f 0x24d460a46e18dc2 0x27c435c89fa985f) (w 0x5fc02481849b97 0x373e1fc83429b9b 0x37460138033030a 0x374e5d8873d15a9)) (q (w 0x37563fe88d30829 0x375e1a489450485 0x2a126ecc779068d 0x8f43414c299852) (w 0x5b43534ddb8dfa 0x1874329416d8d4a 0x198c3414ddd83de 0x14fe279853e9bbf))) (q (q (w 0x193a6f0c52f0af5 0x5344064bc7978e 0x126c61c8de3828e 0x135c26c4de591ea) (w 0x13663738a0889af 0x379e2c6844d0911 0x154a6f4c52f0aa5 0x2cba6f5c593083a)) (q (w 0x252c5bb4ded8b02 0x10242a64b77954e 0x184c2948ad49bdf 0x20ac1f84df18ba2) (w 0x2b343e84df3872a 0x16d42a34df58f3e 0x30dc3c74df78b5a 0x37ee691878a9bf3)))))))) (q (q (q (q (q (q (q (w 0x1d9a6fecda30a89 0xc42ab4dff8cc6 0x380e3b58e018aa6 0x1952702cae30a89) (w 0xc7c44d4e0783ea 0x592704c343068e 0x177c2a64e0b820e 0x186c6d84e0d8212)) (q (w 0x38464b7878e9c1f 0x1552709c595159d 0x258270ac139083e 0x1e0442b4961811e) (w 0x385e6fc856890af 0xd0a70cc4490d49 0x11e270dc3550472 0x1b043c64cf399e6))) (q (q (w 0x387e08a83309c3b 0x19da4b6c77712d9 0x1e3a691c7911a46 0x1e142bd4e2192f2) (w 0x389615c82409c47 0x2bda713c0990301 0xd3c1a14af78f0a 0x10742ac4e298472)) (q (w 0x113428b80ca9c57 0x1dc430587ca9c5b 0x34e06580d29c5f 0x25d2718cda31809) (w 0xd8457e49758ee2 0x6fc010817c95fb 0x138c2bd40218256 0x16142bc4e338af2)))) (q (q (q (w 0xd4c1a34e358efe 0x155c25d85589c6f 0x30e06185569c73 0xfba552c4531549) (w 0x1c1c34b4e3b85ea 0x38fe2ff85549c7b 0x15e2720c1e702d1 0x15da721c57500ae)) (q (w 0x7bc1f7445588aa 0x14bc2c28e429c8b 0x14d42514e478efe 0x2ce42bd857709ba) (w 0x1543bf858d0922 0x1542bd4b398096 0x1c0e38182409c93 0x38da34fc7150d3d))) (q (q (w 0x10743404e378eda 0x2bf62d08afc9c97 0x3936041835b051d 0x3332715c7751c55) (w 0x333629785830ee2 0x161c3b8812f16d5 0xff40c04b6b8a5e 0x141424943fd82fa)) (q (w 0x1e42728c42f1c9f 0x13c43254e538d8a 0x1e3448186969cab 0x395e286865a9207) (w 0x3966286841b0915 0xfaa710c8511c41 0x10742aa4e5b83ce 0x3d272fc1351cbb))))) (q (q (q (q (w 0x54c090831f0a6e 0x15f458684a29cc3 0x398e2998556961b 0x11525a6cb4d07e1) (w 0x3964586445582aa 0x2c360428155089e 0x1a1a72cc5331c55 0x11343564e658cc6)) (q (w 0x14d47214e678f0a 0x1b5e36b879a9cd3 0x2bda735c391065d 0x2ce43554e6d8a6e) (w 0x1b54226877f1af6 0x2644ad4b398cc6 0x145405580d692b7 0x107433186809cdf))) (q (q (w 0x1b7420e84889ce3 0x1a12739c4470a0a 0x11242484e758436 0x39e60fd83ea9cef) (w 0x15dc04284dd0915 0x18743274e7b82aa 0x39fe22f85749cfb 0x38e430784a10b7a)) (q (w 0x397e2cc8e5e9d03 0x1774741cb630a89 0x4d42c38b2e9d0b 0x3a1e35f878a965f) (w 0x15e26f4c41d1bd1 0x78c6e24e898a6a 0x3a363b086809d17 0x1d843438e250d01)))) (q (q (q (w 0x48c72c4e258e9e 0x3a46101891e9d1f 0x1c4a749c6fd0d09 0xe3c4c24e95859e) (w 0x4d43bc83489d2f 0x3a6e24f863e9d33 0x1e7c74ecabf1231 0x2d560f08b549d3f)) (q (w 0xd22750c5cd0f95 0x3a8e3bb82390242 0x3a962ce80990305 0xfa24adc95b0301) (w 0x1bf43414ea786e6 0x3aae1c883ea9d53 0x15dc2bc84591571 0xc741a24ab98f0a))) (q (q (w 0xbec1814ead8472 0x95417e828e85f7 0x385e2918e168607 0x3abe25985ad0935) (w 0x1ab246fc78511bd 0x2ab2758c7150f02 0x902759c5dd0f3e 0xefc4eb4eb58066)) (q (w 0x1a6c167824e9d6f 0x1e7c6a94eb98d2e 0xebc3d64ebb8bba 0x45c40643af8542) (w 0x17745fe47ad8206 0x14cc094880e9d7b 0x140c28684a2901f 0x382e0ee8e0a8a07)))))) (q (q (q (q (q (w 0x37a249fc93f0661 0x14d46cf4de98eea 0xe745ba4d9f8f06 0xe6c3e24b758f3e) (w 0x3b060f686529d7f 0x17fc5824ec389f6 0xcbc15687c8960b 0x3b165548b3b0736)) (q (w 0x2a4a763c4c70885 0xf446fc8567159a 0xe5c5d84acd8c5e 0x1cf448c4df98bca) (w 0x1d421b8a989d93 0x3b2e2cd8c469533 0x320a766c5cd1869 0x25f2641c779027a))) (q (q (w 0xc02767c39703c2 0xf441f543018b06 0x7cc1cb897e9da3 0x1e3c698816a92ff) (w 0x3b4e71081649a63 0x2b0a566c14b1599 0x11346284ed58b32 0x2bee57d85669daf)) (q (w 0x5aa76cc6631ab9 0x18045974edb80de 0x1d941a44edd8ee6 0x14bc2c18e2a9dbf) (w 0x356e3318d5a9dc3 0x2292771c4af08e9 0x1d6474c4ee59142 0x186c3e74ee78fc6)))) (q (q (q (w 0x17742ae4ee98f3e 0x3bae37a87c28abb 0x370620486bf1b81 0x3542776c4fb0ca9) (w 0xe9c7564d5184aa 0x5aa777c34f0eee 0x11943254ef183e2 0x39f60f48e7c9de7)) (q (w 0x3bd63be86cf0fc5 0x168a77bc30d0801 0x3be60bf817b0132 0xe8c20a88d91179) (w 0x109607b84249df7 0x5f277ecb2d065d 0x12a42f94eff8132 0x3c0e0f486529e03))) (q (q (w 0x2104263873d1781 0x1a7e367869e9e0b 0x10aa736c1531cd9 0x1dac6b44f078066) (w 0x38d62978e349ad3 0x3a3a6f4c5831bd1 0x1de45974e8f8b32 0x39b62c78e6c965f)) (q (w 0x33724a9c59312a5 0x1acc6314cdd8ef2 0x3c263598c5698c7 0x5b2785c6b31abd) (w 0x1dd46f5416d8efa 0x25862ce89609bd7 0x39ca181c6d30605 0x1ddc7564e738b06))))) (q (q (q (q (w 0x3a8e1aa8ea29d5b 0x35421acc3591dcd 0x1acc6924d518da6 0x352e3bc8d4a9a4b) (w 0x3612548c5e71521 0x163c5864d8583d6 0x333e3618cce961b 0x35fa5c8c1fb1721)) (q (w 0xc46e84d7f8ef2 0x19ae152866a9ba3 0x1aa635487550d59 0x352a356c31f1d45) (w 0x179c68d4d4b8a66 0x20a625488289a37 0x4726e8c3511ba1 0xc4568411d8bce))) (q (q (w 0x1b045384ea3891e 0x21c0074ee78d76 0x176c24d49fd93fa 0x197c5ad4f0d8b9e) (w 0x372e6218dca96b7 0x37ee3598dfb16b5 0x1512787c22b0665 0x1841374bc39786)) (q (w 0x19943b34f11849a 0x3c1e25d8f069e27 0x10dc29581470ad1 0x5944258a8e9e2b) (w 0xcc33e842c9097 0x3a78bce390cfb 0x10dc34b4f198106 0x323278ec65f1e37)))) (q (q (q (w 0x2a9c2b284750a42 0x32364bc88ef12de 0x36ca78fc74116a5 0x51c2b34db386aa) (w 0x15e42718b429e43 0x36ac32a4b438af6 0x240a04dab8f16 0x10f41de4141801a)) (q (w 0x2a3c2b281471e47 0x3c9e21b85689e4b 0x2dcc2ad84810aad 0x126c2ea85449e53) (w 0x179c60085449e57 0x6f2796caa915c6 0x151c2a287c50036 0x4620decaa915c6))) (q (q (w 0x3be2797c7fd107e 0xa941184f3186aa 0x371e0988dc69e67 0x3cd60a9812102fd) (w 0xa1c23882551d01 0x38040c083f718b6 0x2340048779030a 0xd0c1d983b50eb2)) (q (w 0x1d9476a8135046e 0x3592641c3511906 0x292c4ec8a4d0bca 0x4d411b8dce9d03) (w 0x186c4624dcf86a2 0x29fc5258a6314f6 0x13ec0fc8daa9dab 0x316c0bd4f378bca))))))) (q (q (q (q (q (q (w 0x23464185871b9e 0xa1a641c351026a 0xc7c0078055061a 0x156a6e7c7790692) (w 0x127c2df8f39885a 0xed43bc87e70f6a 0x187453247b5874e 0x9545384f3b8c46)) (q (w 0x3cf635f86b91616 0x27643f381e31d01 0x1ac41478f3d1d03 0xecc1d383b506fe) (w 0xed41bf8e809e7b 0x1f9c79d4e818766 0x231418189e29e7f 0x3a2c1d989dd08e2))) (q (q (w 0x1e1c7894e8b9e7e 0x1e1e23887e70606 0x3a2e7408f3d1d15 0x78c2f28d651501) (w 0x1e1a789c9e50fce 0xcf42c387790f6a 0x16642cd81751b9e 0xcf609a83511906)) (q (w 0xed41bf8f1314fd 0x3cfc46247878766 0x1e1c7458a6314f6 0xc347268e810da6) (w 0xcf4299800f00aa 0x320c1a881351b9e 0xed42cd85870b32 0xa1a19ec1750286)))) (q (q (q (w 0x8e4007805505f6 0xd440ba833d0d5a 0x11c20bac3a71906 0x5ec1fb828704a6) (w 0x1ab411c800f0106 0x5d46418351026a 0x11c62f289d4867b 0xb8c38e845b00b5)) (q (w 0xd441fc817a80b7 0x3ce222dc13502ea 0x203c0c9849f0b82 0x26c23c3c7790a66) (w 0x3a3dac9a10bca 0xcf422d80830f0e 0x4d41d383b302ea 0xa3a0bac5991906))) (q (q (w 0x9f6049827d0e66 0xf1c5158c3f1da9 0x262219ec3510802 0x26bc21b84fb03da) (w 0xcf45648a6114f2 0xc0c0bd86b10286 0x9f400780831c9a 0x14ec2008b8d05be)) (q (w 0xd441a3831f0b32 0xc342cd8779026a 0x161c3f38f3b0fde 0x292c2f289d884fb) (w 0x25e4578865309f6 0x289c6d3878b0f6a 0x3c1298e4d0d62 0x9f40ed82090422))))) (q (q (q (q (w 0x320c3f787e71e76 0x161c2cd831f0b32 0xc341a3831d0542 0x1de409a83430466) (w 0x5d6510835102ea 0x3a13ec253050d 0x61216fcc831c9a 0x352a19ec3f70502)) (q (w 0x8e414782df0132 0x4d41a88175067a 0xbec13e82a085bf 0xe9c18f800f0106) (w 0x1de41a183490762 0x9f66418351026a 0x9e419ec3f90309 0x5d41a8813504fa))) (q (q (w 0x38245058c7c87ef 0x60402a83f7068e 0xd4409a877904f2 0x2da21fbc27d02ea) (w 0x1564007842d0106 0xd1c3b2831f1c72 0x320c1a881350ef2 0xfdc13e823902ea)) (q (w 0xb7c142833c88b7 0x4d413e83f708b6 0x26820bac17506a2 0x1bda13ec1e303da) (w 0x1d0433b8673055a 0xcf654a891a85bf 0x1e444bd89710e5e 0x16d445243f7821e)))) (q (q (q (w 0x16d65b7878e88b7 0x36623c3c3950f89 0x1342bb480f83fa 0x113461148a58092) (w 0x18943e749898f0a 0x18bc57d4a638f4a 0x189c2b34a798296 0x239c2214ac98296)) (q (w 0x18943158b2096df 0x2a7e18a8a9e9847 0x142628985090945 0x320e3a687610ab5) (w 0x193a6ccc14b1c81 0x2c826e7c6530952 0xf4472d4e4189e6 0x396e0a185669c9b))) (q (q (w 0x188c60781ef15e5 0x366c5114e8187a2 0x3a2e45089289b37 0xfc4064ed59e02) (w 0x67407f81d503ae 0xfc0eb40ff8222 0x40c3d6818d03aa 0x216c49280ff1e02)) (q (w 0x373c265849b1126 0x231c431864f0ca6 0x18fa01fc8cd15e2 0x1b2c6ad40ff8b7a) (w 0x33fc1798b208223 0x75a0cec6531b9e 0xfc1f541d5816e 0x2d643e987a71d02)))))) (q (q (q (q (q (w 0xf443ea81ef151a 0x264148403f8c46 0x2f344ce48638dda 0x7bc1e8803f179b) (w 0xae415887389ab7 0x3a063fe881e8563 0x3c4e117880b10e1 0x93e4458879049d)) (q (w 0x1f5279cc62b0fa9 0x2afc4b488f90c36 0x3cf6041818291f3 0x3cfe3bd877d14f9) (w 0x11d27a0c4c70779 0x35ca7a1c4f30866 0x8941994d7383f6 0x3d1e3788b209e8b))) (q (q (w 0x5f27a4c4770d51 0x17ba7a5c155114a 0x3c4a2f7c893124a 0x3c4e19783310032) (w 0x15926dec3511b79 0x23ca7a6c62b0866 0x3d3e21b84390f5a 0x1aaa7a8c1491005)) (q (w 0x3d4e3c2825708b2 0x3cba04ac58f0129 0x184c47a4f5581b6 0xb243884f578c32) (w 0xafe15f80ae9eb3 0xef270fc38f1c3d 0x17745c74f5b880a 0x3d7e2cc85549ebb)))) (q (q (q (w 0x159a7b0c41f0266 0x2fba7b1c62f0296 0x25ec4b8872f15c6 0x11727b2c79117df) (w 0x1b1c3534f67809a 0x38243b28c469ed3 0x1de409a8dcd068e 0x1a9c02c86a49ed7)) (q (w 0x23d447184429edb 0x2a343148c269edf 0x43c0b34f718fa2 0x391c2978e7e9ee7) (w 0x20345b74e7f8efe 0x3dd63cf87c096df 0x3ad63418eb50d01 0x31527bbc12b02f5))) (q (q (w 0x48c0c04c558f3e 0x3b40074f7982a6 0x79c49540ed8062 0x3df603a8d989ef7) (w 0x2032620cc410ab5 0xabc33a4f7f829e 0xc5c5d94f818556 0x17745074f83862a)) (q (w 0x3e1640688e6941f 0x9ca7c3c3951641 0x10dc6144f898446 0x3a0674080789853) (w 0xfba7c5c2ab123d 0x17543e04f8d8402 0x52c5474f8f8f42 0x3e4e03a82729f23))))) (q (q (q (q (w 0x30a2724c0591c91 0x972614caa71296 0x16422f4f9580b2 0x3e663cf87c29f2f) (w 0x21ea7cdc3911ab5 0x309a7ceceb91016 0x1d0478d4f9f8ba2 0x26645d2894d150a)) (q (w 0x192a4a6c61b1dd2 0x148c2a24fa18c36 0x3e963a28a849f47 0x2f9a7d3c12f02fd) (w 0x3ea63e08beb97d6 0xcba7d5c07d0305 0x22041394fad844a 0xf1c65e488187e2))) (q (q (w 0x3ec62ee8dc09f5f 0xcba7d9c0fb0779 0x1c243e74fb5862a 0x17546764fb78c3e) (w 0x15927ddc4091f73 0x3ef621b85290c4a 0x9ca7dfc69504dd 0x14027e0c22105de)) (q (w 0x104433b4cef99de 0x10fc6314fc3844e 0x1dc42d74fc5849a 0x3f1e1e588608b5f) (w 0x11f27e4c3691be9 0x146432d4fcb80ea 0x3f3e29588029f9b 0x3f463d085ad0f81)))) (q (q (q (w 0x3f4e3d183890f85 0x305a755c2011d55 0x176c32a4c178bca 0xf3c1e5888e9fab) (w 0x3f662918f2c9faf 0x25ba7edc0270aa9 0x126a74fc78d1d3e 0x4e455b4fdd89a2)) (q (w 0x3f7e01681be956f 0x3cc27f0c0991329 0x1cec34c4fe3825a 0x3f9e2658b209fcb) (w 0x1a626b8c5e11ae1 0x25f27f4c2cb05a2 0x78c60a4feb83de 0x389e2c78e269fdb))) (q (q (w 0x3fbe6c284f51641 0x36b2122c6df0489 0x122a6d6c79303c6 0x8247d34ff189e2) (w 0x2b862048ae09f4f 0x80c71d4ff397ce 0x387c3a28bd49feb 0x1840a681669fef)) (q (w 0x3fee02382709ff3 0x3f5a7fec443007a 0x3d527ffc91f0726 0x30f42b29001808a) (w 0x1e444b78aa70a46 0x3ff406d8e16a007 0x23d442488e30232 0x1e444bd88850936)))))))))) (q (q (q (q (w 0x401e0a58cdea00b 0x67c1f4500983ce 0x3e14763500b98ea 0x4036155888e9f0b) (w 0x9cc40582cb06d2 0x53463a891f04e2 0x8c2807c15d02be 0x9c413681611f16)) (q (w 0x203421f85689f17 0xe470b50119bc6 0x2214126843f04e2 0x3ce2809c79112f6) (w 0x10545dd88db1fae 0xdc41b583e8a02b 0x3abc3395017910e 0x16dc47a840f0a8a))) (q (q (w 0x403c5478569099e 0x2b8c4bd88850a46 0x25bc5538971152a 0x25a407e810d0f22) (w 0x40444058803202e 0x2a9c4bd88cf0a46 0x3f4086879112de 0x1512809c65f2026)) (q (w 0x1c4a6aac40f1aaa 0x98462b8c6309a2 0x25644b28d031a4a 0x189466250199a3e) (w 0x315c384888f0936 0x40646818d2504c2 0xbbc808880b12b2 0x2a9c681cfc505d2)))) (q (q (w 0x4344b78abf1296 0x2a5432f8d5501fa 0x148c3c8897115c6 0x98426a8c56a037) (w 0x175433b88f51e4a 0x148c4478d1d0a86 0x202c32f82e905de 0x2a9c07e810d1006)) (w 0x355480d901d9296 0x2b8c291865f1f8a 0x252c4b88aa9152a 0x80dc79112de))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,8412530502476195242009),(15,11806488233050628382752),(16,544758906216522944908151144581),(21,125355601207437),(31,14093884482797450002485),(40,13825794191),(45,4848065412375731341483195644313735),(64,8560262138234951311495),(74,64987179116064012466552977),(79,5760432131981160568197341918691345),(81,693272113813509267138646638617),(95,66498484090639526938181777),(97,5111771402567281864138860839272596),(99,99135754568056224505602065),(101,8560262142083443769477),(103,7674552683927042113669),(105,574473094970082798742581878982),(116,129660319644891343849947155),(118,108312298430598),(127,1144037465621504206),(136,9076870067985376272585),(142,14021056788617746849869),(160,954862087519248519),(182,9187550532977523703905),(186,8265100717857529208985),(195,1819489987478298665),(196,8302021240249378193558),(197,1121523316177813670),(200,9224371956933029240979),(206,479133691420899604188428900622806991355936),(212,4021840617514677665836),(217,73752444949314404689027219),(222,567611759686241274672854494478475385257990),(233,4021840617514879008812),(234,47525377332660032134062993429586116614),(290,8596993480850920480900),(295,2140029502325107515398),(306,89464347758918367367462917),(308,5132063712365742425322215099834520),(317,101716705206406),(318,85771571437601),(332,8154032904259731464224),(344,1071984268623061157),(345,15790975927630359339028),(351,1067465272343003277),(362,130870278536229392593764366),(364,257520848090832965900827885576),(367,901327947572963502295234478148),(381,106115355779241),(383,12953534641),(384,968391031363379333),(385,1040432680737775752),(387,7822068058931142991945),(388,7674624745369370738828),(397,1842004136921817106),(401,1878069772278399068),(412,10330505466592283009046),(413,10330415389651463372805),(414,1032535084037082625523725967380),(415,1724948482110406726),(417,846777897163456660),(422,9187586561774139646105),(428,9187523500931043066009),(443,130870721258093759498174490),(444,9298023808193998979227),(445,89464237222577360865640473),(468,106115557081245),(470,139100905971886),(471,76473561164703735578198173),(475,99135754491495030974652441),(478,3320765255821304053764),(481,11806208974137992675345),(491,10551758312384275628054),(492,105565935485101),(507,299614134341569299140057571353),(510,7969862718693315870856),(515,107599010100150317097787465),(530,990910679572062229),(546,54504960150234700186573878032471719942),(554,8191327264457945718919),(557,14757823148216879308818),(568,85770296369245),(569,9335151507164830122148),(571,1040433780048076967),(589,224306412503116),(614,3320765255821773955076),(619,68629144009654251201440942259461283910),(620,1121514519011074232),(629,1715907196182986784),(641,123709689569481),(644,123709689569425),(662,25389360799404313821626372),(671,10219933115482406223945),(682,990910679573102740),(686,12544348973408069525524),(694,8523247041900530950301),(699,999917878962077846),(702,1013428127551529110),(727,9335043411426850447508),(730,563017031751532604),(732,8560262138234951237713),(733,126941712488478997090025498),(740,16020111946448387969286152),(759,29017651170518961356374044),(774,139103053660317),(811,68010231787082155549687944),(816,213861857525859),(821,114861087508177387602190381),(828,2039872),(830,1049450876786745509),(834,1062977070777794724),(837,1071984270166614182),(847,140204444541154),(848,37782916774054983438467132),(849,7084252354570109820981),(852,1071984270166769830),(854,1031423831812808851),(875,75264709168100248393285801),(880,9187586560124268388536),(895,76473561146694288360972484),(897,71637304344289428509073540),(919,3547445),(931,1878068121400131634),(963,14020088513049064382509),(970,1026930671908069381),(971,1589821251701587988),(972,1711436584052031539),(980,14905536733288342437946),(982,1842018980395655174),(986,9297861653862831333392),(1009,9187586561773334364313),(1021,65289669010057028514799751),(1022,213856219611140),(1023,2039932),(1024,216055242866692),(1025,218254266122244),(1026,4612100396326377136148),(1027,213858904293420),(1028,2072640),(1029,222652312633348),(1030,224851335888900),(1031,11806208974138261053457),(1032,15385147558008749203476),(1033,2140029502323630850052),(1034,216057927548972),(1035,99135754459968184181399577),(1036,9187586561773535666329),(1037,1711498158918287452),(1038,2039934),(1041,3252489),(1042,3318025),(1043,3350793),(1044,15385052987366054699085),(1045,1711436584051941421),(1046,3350797),(1047,1015872),(1048,15975452393708987047968),(1050,3137857),(1051,3318031),(1052,3350799),(1053,3547409),(1054,1787960941393371154),(1056,115465402853049207104331808),(1057,3252501),(1059,3318037),(1060,3350805),(1061,28412966877236173258014740),(1063,3449113),(1064,3514649),(1065,3547417),(1067,1148555359436914878),(1068,3318043),(1069,3350811),(1071,3514653),(1072,1720444884026376251),(1073,75263048690887397167366297),(1074,3547423),(1075,3350817),(1077,3219749),(1078,3252517),(1079,3285285),(1081,3350821),(1082,3186983),(1084,3252519),(1086,3350823),(1087,98961750958101),(1088,257511175429753319072771342344),(1089,4464580466589988847624),(1090,3547433),(1091,1819486138784964626),(1092,1751932144374407186),(1093,217707194990636),(1094,124826092160020613624643610),(1095,222105241501740),(1096,224854020571180),(1097,213861052039244),(1101,108312969494662),(1102,3350833),(1103,216060075294796),(1104,220458121805900),(1105,222657145061452),(1106,999917878961578119),(1108,9408812373322977427551),(1109,11400650838089163833364),(1112,1067469673342738564),(1113,124826092304153396034289690),(1114,126035018123768025208995866),(1116,3219773),(1119,3350845),(1120,13134550210374026240036),(1121,89464348029139843910148101),(1122,4464575988282216226838),(1127,3547457),(1128,3187015),(1130,1787985130246430726),(1131,3252549),(1132,3285317),(1133,3318085),(1135,1040449725718405270),(1137,3252551),(1138,3318087),(1141,309517654545131344502293340220),(1142,3481929),(1143,3514697),(1144,218259904036963),(1145,224307217989731),(1146,217709342736460),(1147,222108194734179),(1148,4605648355888912422656832408295401269263548466),(1149,15053110685878018850874),(1150,3219821),(1153,4464607518978239905862),(1154,3318097),(1156,3318109),(1157,9187509997278986576008),(1159,9002984003701568995476),(1160,11806479192864883712025),(1162,9187541525778134745284),(1163,29319919527918515347783700),(1164,1720444884831887425),(1165,881506399244266231986032812052),(1166,3514711),(1167,4464580475937112850464),(1168,107598382910851808959569961),(1169,126034354072493372836585513),(1173,4686017987456105054240),(1175,959377234770149510),(1178,23690420328),(1179,9187586561773334503608),(1180,1134992872366907445),(1182,1026930674324283433),(1183,762589200042650530362150666244),(1184,762589200042650530363560067078),(1185,8449581680390435315848),(1186,9002839869819446468756),(1187,2535603289261842402432283144724521),(1188,3481957),(1189,3383655),(1190,314474552969101674194794111049),(1191,12953043068),(1193,1031448024021803144),(1197,40546078795680418987359757708767182996),(1200,1031448023216103557),(1203,623990997887383082222459519124),(1204,1860053722890649650),(1205,4464580473187864035348),(1206,8449437547607555735699),(1209,3121529),(1210,9335065929974743187604),(1211,38387896201692564689485856),(1214,4464580475937247166496),(1215,4612230989720588623897),(1216,572023677492101152),(1217,4464580486933705687060),(1218,4686017987456105152544),(1220,8523409192380991725769),(1221,959350843269857414),(1225,29319845709414273399390228),(1226,8302007721203017785480),(1257,689132662241525788),(1269,833250047998459944),(1271,9371635122109512581172),(1274,9371909852130196578344),(1278,74960817064825511073480744),(1283,9187586561773334438041),(1284,1121523864994226360),(1285,968391031027835033),(1287,4612122914324849532953),(1289,9150274193224595308596),(1329,1720444884026613847),(1340,14094852773213029195801),(1346,12618036868861838114889),(1347,12618036870511105556559),(1348,1711471770773463132),(1349,6936804533563372576901),(1350,1720444885033271358),(1351,1540282755446382614),(1352,1878069770868924493),(1353,1720444882952806462),(1354,3416421),(1355,28412966809682178847457288),(1356,3800466176181677662233),(1357,108313439240333),(1358,1540284404713701401),(1359,11363577188362718978073),(1360,73751596286481079238598804),(1361,9002880402216092672153),(1362,9408879927867479834831),(1363,3383639),(1364,3416445),(1365,14056855885013754445856),(1366,37783433354953239219109920),(1367,37783433323428041827393568),(1368,66498963579883003948712076),(1369,1540282755446104086),(1370,959353042293014660),(1371,8449599696438547423365),(1372,8523395679932774531204),(1373,12618144960200697258009),(1374,11363577184513824161817),(1375,3383679),(1376,73752444949314405024301189),(1377,7969952822025367494789),(1378,11363464594523139842073),(1379,13208364209916567396422),(1380,1540281106178916377),(1381,25703686248),(1382,572023678968537113),(1383,8117540287063797440665),(1384,574473094970082794893887996036),(1385,201766424133708),(1386,29319919527919614859411478),(1387,1589840495839526974),(1388,1724931989905735712),(1389,977365238222061640),(1390,3449141),(1391,977365238222078024),(1392,107598235323379625314820132),(1393,3416405),(1394,2892117),(1395,73753182891143743537709225),(1396,106115288473640),(1397,101715093749800),(1398,101709120864280),(1399,29319919527919614859722784),(1400,3514721),(1401,19647332235247982129446932),(1402,15348127970173423058976),(1403,8523368657784919367830),(1404,3449173),(1405,115465033918161135642271766),(1406,9187586568369598701721),(1407,2892085),(1408,240188780772708476631948460052),(1409,833265441161150488),(1410,73752777004220180550230217),(1411,8006751703237483102272),(1412,9371923354684687646792),(1413,837769048171552933),(1414,8449622213886123122823),(1415,119307279958088),(1416,8412724170455587283040),(1417,9113790554088039424148),(1418,8117540287063462060180),(1419,8006589573650897764380),(1420,7379386762146062336052),(1421,84122639433780),(1422,13134635780416750518308),(1423,2891897),(1424,3320765255823988736044),(1425,9002857885867424587923),(1426,9002970478057333629075),(1427,1441187618108071968),(1428,968384434159108228),(1429,3088693),(1430,2531449),(1431,990910129817165977),(1432,13134550210372348305444),(1433,9335025395928627650708),(1434,121510330744989),(1435,101715093651496),(1436,9187519006129790722216),(1437,3416373),(1438,257522057164249056065618214932),(1439,3514709),(1440,7969952819276588228755),(1441,628947897159993720095984803990),(1442,9297843613625530097688),(1443,8560158546095726952584),(1444,725165861937872960),(1445,3449209),(1446,544971293066657824),(1447,21542936680),(1448,4464580475937247068192),(1449,4464580490782197825556),(1450,572023677492043805),(1451,544983389372448788),(1452,1720444883154198590),(1453,107598235332395619655786537),(1454,15384967400829514850324),(1455,70126220762169645747732615),(1456,136901614051380),(1457,22885113960),(1458,118207768879236),(1459,7969862734086948462728),(1460,7416460413525734768776),(1461,1139528917520195737),(1462,3121461),(1463,30830486416546749686530052),(1464,1391681012522254396),(1465,117110136283270),(1466,14020097521897922011165),(1467,124825649627337670324174870),(1468,74357940935342691024781490),(1469,7969952819276588228756),(1470,37783433305389451108974621),(1471,623993719446414914264226988204),(1472,959350843269759108),(1473,117108257235078),(1474,8560262138234816569353),(1475,85767611424789),(1476,572025878662783005),(1477,136901613223960),(1478,7121289990348647751840),(1479,1585320401457348673),(1480,4612235510912603635741),(1481,65288783381671362859958405),(1482,8560320698775009566884),(1483,74357940935341591244529842),(1484,8560262140434176311432),(1485,8560262144832491298952),(1486,83023128215684),(1487,4095636594410358423596),(1488,4095636601008770613294),(1489,1121498024121794712),(1490,3449175),(1491,1441221704109391904),(1492,1441221706257014832),(1493,9408947493957323702462),(1494,257520848017045989606123896840),(1495,257520848090832965900962103304),(1496,37783433305411993916112928),(1497,31131979875570177766735876),(1498,37783433305410893599178784),(1499,1855551774141546556),(1500,1878051627853185044),(1501,30226466255621554296102916),(1502,13134635782615975370788),(1503,1711471770639220844),(1504,12618144956902162448454),(1505,257519336601526065335468851208),(1506,4095636596059961507884),(1507,38387896215219308503482400),(1508,14647106647829904506884),(1509,103915996954781),(1510,1724914395572043808),(1511,109413085282471),(1512,9076798001594171441302),(1513,38388006895679902000398401),(1514,12544222866021097578525),(1515,1711437685778513980),(1516,16712114228),(1517,12544348967910376710164),(1518,38386973855493775927328800),(1519,8560320698775009263749),(1520,140204578291884),(1521,1261090910939324424),(1522,99135643779503741924089881),(1523,12544240884268099321929),(1524,201764276387884),(1525,14056873898312282554441),(1526,40546159957512829663711936759556907028),(1527,13909259409475521249300),(1528,136901614182452),(1529,1531305793096949828),(1530,1585336894333091872),(1531,10330361346455935041553),(1532,954878033391034500),(1533,1265564827779727392),(1534,15385147558010427047996),(1535,125357748035653),(1536,14020088513049064480837),(1537,12618144956902162473030),(1538,12544348966810663755796),(1539,37783433282889047305846804),(1540,114860497212369227316109332),(1541,940942028867007175288410374204),(1542,9335097462319832473764),(1543,1720444882952634419),(1544,7748194933777994114737284432904236),(1545,1607853794636169276),(1546,12986944728738130296861),(1547,12987070831177568067609),(1548,85768417288277),(1549,945824577910268267328631742508),(1550,74357239914028594649227462),(1551,117112149426308),(1552,9187586561773334241433),(1553,38386900045993434027507756),(1554,37783433251362199170162708),(1555,38387490413869084560539692),(1556,124825428261900238379884582),(1557,8560302678878136598664),(1558,2535603289261842429467073706270749),(1559,36573843403010710727557149),(1560,1121523316177961144),(1561,4612231011163079073852),(1562,4686036011203080978492),(1563,3088727),(1564,119998505593084561550655492),(1565,38388007003775638906044445),(1566,4464580491881843695638),(1567,4686036011203080994878),(1568,59155595265130047685563758155202838564),(1569,1035937873579024425),(1570,9076843046387410083975),(1571,7969952822025031950489),(1572,4686017987457581752342),(1573,1022420481855627428),(1574,1022418282630906004),(1575,13208332683068834390054),(1576,1040457422433992870),(1577,99135754491495030840434705),(1578,14020097521897116762141),(1579,13208364209916567396390),(1580,37783396443445195127889940),(1581,14362534021),(1582,123707944042560),(1583,123707944058944),(1584,8301827554674377588872),(1585,13208413748962578186278),(1586,222657480679500),(1587,9335151509363249086587),(1588,8523409190730717003911),(1589,12544348966810663952413),(1590,9076870068535266418886),(1591,73752444949314401467441285),(1592,1720444885033402430),(1593,1720444885033214017),(1594,544971293200875552),(1595,572023677492002848),(1596,138548934615101),(1597,9298185943824139460677),(1598,963869838073323654),(1599,9371972920119111884869),(1600,17046183999),(1601,1022438075987951764),(1602,9371972920119112179817),(1603,125357748330601),(1604,8412670170691841892436),(1605,66498890031610683836121220),(1606,513186355233304162831088211282757472034886),(1607,9002857885867424759941),(1608,337597995446056364462690448302451536887956),(1609,4624934140076169162931527503552660),(1610,126035128867289459990429732),(1611,3136320334185749331972),(1612,8458230325794783761826883509592132),(1613,29319956358351318570876972),(1614,9076766473646993752159),(1615,7121289990348714803263),(1616,10330320812410021150725),(1617,1585320401323122720),(1618,106113676836880),(1619,38388006895683750760792096),(1620,4464580466589988864008),(1621,1531277205727518788),(1622,12987079838376621506589),(1623,12987079838376621940768),(1624,6004321182859828911059495989575686),(1625,1585320401255964704),(1626,8117535765863527415836),(1627,1261054627055607827),(1628,124826092371712337643085874),(1629,174276485693484),(1630,4686036011203081019454),(1631,25389360799403214108672004),(1632,1026918033095172228),(1633,887303695062114436),(1634,1720444882952659003),(1635,73752592536779443454517405),(1636,9335025395928627847325),(1637,9408812373322977894601),(1638,1139528917520589001),(1639,99135643833552435346219033),(1640,1720444884831944763),(1641,14647975849153043628057),(1642,12987070831176964505632),(1643,117268165960611931365933084),(1644,1585320401457348633),(1645,4624934147632914851794182187778205),(1646,8117535783463230546077),(1647,4464580457792821968916),(1648,1711436584052031547),(1649,1711436584052023325),(1650,70125667490469417988456581),(1651,1720444884831576111),(1652,1720444882952527919),(1653,8376937252090876889603288491859989),(1654,1531274456948449348),(1655,3542180230654153293840),(1656,38387453479834795660148768),(1657,13909313446075121041416),(1658,4575283472122610548785),(1659,881451090740431394915691765796),(1660,99135754586070623149162501),(1661,2361444477154332344336),(1662,107598382910851807147368453),(1663,3320778767723590647824),(1664,8523395679932775022793),(1665,157163664940092023253759916512220039631588017580603088862223417348),(1666,981902929958609095),(1667,25390246441303524050518020),(1668,25390246441303524251942918),(1669,2072702),(1670,1040453574143418569),(1671,13208337187768711176199),(1672,2324523968508660645906),(1673,1022576255403432186992226877477),(1674,15385134053259932745778),(1675,609133602644441523648273203334),(1676,15237560100670256332850),(1677,15385147564608570695757),(1678,1711436584052072507),(1679,13208337187768912715823),(1680,10330559509787811454981),(1681,4464580495730872451108),(1682,544994935452770340),(1683,841829755485587614731245502468),(1684,108202698242201286787850310),(1685,886471457437845056170932953120),(1686,113261375807631),(1687,869298644079050780),(1688,544953148775759880),(1689,4464580457792821968904),(1690,11953868506667541897220),(1691,13134568226422474448964),(1692,70126220906306276918108296),(1693,14610258205025279508553),(1694,8523368657784785150088),(1695,14631444681),(1696,604183655912936430039030988932),(1697,2515249074903823188992562502352900),(1698,1441220604597854240),(1699,200664764760108),(1700,8456732736),(1701,8412688192242479177875),(1702,1824027674583752780),(1703,1585320401323024416),(1704,1108012515215138985),(1705,38387896273767753061204000),(1706,881516070503235683983752314957),(1707,18858582120),(1708,12101951378659562012680),(1709,572010483352567861),(1710,1148544913740849353),(1711,13208337187768912502791),(1712,9003002018100078477460),(1713,38388006895683750760775712),(1714,4686035998008135876640),(1715,1783495277937418316),(1716,1121517267924459668),(1717,1945608371512672288),(1718,10330604557878713065480),(1719,12987070831177568526368),(1720,12987070831176427241489),(1721,12987070831177568362525),(1722,9076798001593969074199),(1723,138544975421525),(1724,8458220421365709078737456965787716),(1725,74357498236005667501834374),(1726,1720444885033402462),(1727,7859141737249454276765),(1728,9002857884217016221843),(1729,7047228262035711819808),(1730,175926222905361),(1731,544988887534764064),(1732,544988887400448032),(1733,7261894951168312449307894763348000),(1734,1585320400450560032),(1735,32946918275626545650696196),(1736,56494400851121538917731031249490321469),(1737,13208337187768711651407),(1738,1765480330611507246),(1739,9408902454662783434928),(1740,1261055728781828104),(1741,126459139006569),(1742,1711498158918041660),(1743,1148538315999994054),(1744,3407993),(1745,2793593),(1746,12544240884268098854917),(1747,4464580493531580956704),(1748,14020088513050138124341),(1749,4464580493531446640672),(1750,4464580493531580956701),(1751,12986944728737324933137),(1752,12986944728738130567197),(1753,73751411787513494880100505),(1754,9187451443338951557268),(1755,4464580490782332067860),(1756,905307647540011140),(1757,534850852282936972501318811780),(1758,65289410719601851297374341),(1759,206716307038281),(1760,455616642962588512646844817481),(1761,1540298698834763798),(1762,37783396443450693290033181),(1763,65288783476248604302254213),(1764,65288783381671362860032133),(1765,1035937876733272169),(1766,7969822190145161560199),(1767,1585320401457225760),(1768,7969880755084138324101),(1769,309514329740872988338164072470),(1770,30225949719762040749342724),(1771,604183654732200676539210301572),(1772,7859159753297432559764),(1773,9003056068993060610221),(1774,1585320400987488321),(1775,9003074085041173471396),(1776,9076770979996407218326),(1777,1842020078028251140),(1778,6936816844380297962602180143947780),(1779,75264192600710592740270276),(1780,1031445275377049801),(1781,8449622216635707965641),(1782,9003024538847128756372),(1783,12544240884268099248148),(1784,4612122917624860639254),(1785,114859759342597481028755488),(1786,572025880273862718),(1787,1531276106215890964),(1788,37783433305411992103944221),(1789,4464575992129231691817),(1790,544986138151632964),(1791,75566940623003906559590578),(1792,9003002018649834406021),(1793,9187469459386929922181),(1794,1878051627853299780),(1795,12986944727638283100185),(1796,73751743860435318383739014),(1797,1261037034668236822),(1798,12544222866020157857817),(1799,106390158035979087915786269),(1800,3375225),(1801,8302025742199402438809),(1802,8117540287063193264261),(1803,544983389372465174),(1804,74357719601440902302261449),(1805,8449455562006065258644),(1806,206716307021865),(1807,11363577191111095369757),(1808,2302073),(1809,8523368657784919343254),(1810,70126147096801536703266948),(1811,64987179224159199817810068),(1812,8449478083853298245780),(1813,8449581680390569533588),(1814,70126220946839223790018693),(1815,9335178530960543547549),(1816,4612231000717047078932),(1817,9076770979996205965462),(1818,1121518367436087446),(1819,9187347846801680384148),(1820,9002984002601856114836),(1821,11806208975237504303121),(1822,13208945174268498165830),(1823,8302007727800557535380),(1824,240187571441019956135555612716),(1825,9076798002144061571207),(1826,1441205211435089968),(1827,1121518367436087431),(1828,9076770979996205637767),(1829,73753182904656193365123273),(1830,1441221704109490201),(1831,8560262141533687939208),(1832,4706083593994918282795631124742276),(1833,206716306792489),(1834,1585381974309847132),(1835,68010268698602297154412704),(1836,8449581680389965119635),(1837,1540314091997552722),(1838,8449599696438547783828),(1839,8449599694788474871961),(1840,968373436022988947),(1841,9003002018649833898131),(1842,9003056070092773687460),(1843,8781695141207319584934),(1844,9076798003793396162695),(1845,11363757335096190189604),(1846,1040449724912705683),(1847,7563957791726800871560),(1848,73753182904657293078077641),(1849,1031442526463713481),(1850,1062977070777794597),(1851,70126220906302428560302216),(1852,11806353092076257116189),(1853,534855084371945943980223701127),(1854,1585320401323089945),(1855,616563660990074482535658275016),(1856,21761550277852453192908804),(1857,4464580490782197825604),(1858,37783396443450692686463044),(1859,206716307021897),(1860,9076798003793396162710),(1861,191870819483724),(1862,9003074085041039106244),(1863,1031441426146336915),(1864,36573843402994766131363857),(1865,1044961020786090148),(1866,1648386740299874343),(1867,38387859353240412939878429),(1868,7859141737249454194841),(1869,1144037465621381325),(1870,1860056473280372801),(1871,4686036011203080937537),(1872,9335178535360133562461),(1873,574473094970082794893888102536),(1874,68009493773195773224362134),(1875,11806470185666434523184),(1876,9003056068993060544676),(1877,96718677692073663508422681),(1878,8449455565305607004329),(1879,1837528577726980174),(1880,1148545463832068262),(1881,38388006945224996063715360),(1882,604186074354943536044875022504),(1883,9334917296341484306460),(1884,886453928013460644046087454726),(1885,38388006954232195318456352),(1886,15385147560759206117436),(1887,14020088513049064284205),(1888,1585320401457250321),(1889,1585320401457192977),(1890,15385147558008279416877),(1891,12027736547755672788998),(1892,1720444882483044417),(1893,9187437930889862357145),(1894,8154032906459895627836),(1895,4612231011161266962461),(1896,1441221704109490208),(1897,544953148775776276),(1898,307037240588872628475169177628),(1899,1040457422434017446),(1900,1148544913942175945),(1901,10330361346455935025169),(1902,9335065929424987136153),(1903,9002961468658854166676),(1904,1031442526463664276),(1905,99135939067026007887781958),(1906,27204004159657838140555282),(1907,1035953266741813289),(1908,14093884498193632993367),(1909,940944446718709452740841930796),(1910,12986944727637813362705),(1911,1031430430090764457),(1912,10330307299411780313096),(1913,106389051217826614434390085),(1914,1121523315103957145),(1915,7121298999747529744544),(1916,41210611658986026705938331489403060372),(1917,168796670884374203425760996199241254928388),(1918,544968543817842724),(1919,65289410611503914898604180),(1920,105181121517887267174752284),(1921,1585320401457250329),(1922,7748752081750438496603893685411872),(1923,995412079304810661),(1924,13208413752811003355174),(1925,13208413748962577801223),(1926,1837521980522930254),(1927,11363649242107861958661),(1928,89464348038143194538647559),(1929,6247229764068414440926157362839558),(1930,12618036865012607426579),(1931,4949484888639168088682494141178004),(1932,761192459464155268),(1933,108202919607636519910301769),(1934,108202919607636520111628361),(1935,4464580494630958309396),(1936,12617996332616565071891),(1937,255042852133805447216663412740),(1938,465523393665058907057361380230751223595012),(1939,12618036865013211799574),(1940,604181237950603220591672991878),(1941,1010261835363606417278461640772),(1942,15385147574503101579341),(1943,15717068780756244143063044),(1944,41210611658986026595257867047145750676),(1945,10773348927599706152964),(1946,65289927187903518518485139),(1947,37783396443450691880722449),(1948,14093884489945752133694),(1949,139652338819167),(1950,65288783422205408773849223),(1951,136905774579814),(1952,27203819656181702929203204),(1953,99135754568063921825587268),(1954,11363649242107862130708),(1955,309517956776577237110430744620),(1956,71939646596761015184359593),(1957,67103352950413652806238343),(1958,12618144951404268740681),(1959,247617931981227831982626873365),(1960,1787942797505085444),(1961,8560329705974398263431),(1962,15717068780757343856017412),(1963,1783478785128718412),(1964,1648378493358686257),(1965,222854899623056136557652131844),(1966,12987070831177568526401),(1967,8117526769666905809044),(1968,990909029500002437),(1969,1540300897388216345),(1970,36573843380487762640928788),(1971,963883583378350217),(1972,9076870067985376362662),(1973,65289853418943272866545817),(1974,9076870068535266394247),(1975,30830929165428868883472390),(1976,7748194943148349920961368431214636),(1977,10330559516384411435016),(1978,1711437685778645084),(1979,55616491367525793297137797),(1980,65289927318509556509859976),(1981,4686017987456105054233),(1982,10330568534581466963993),(1983,1842020077893894148),(1984,13134550210374361653293),(1985,31131795439656287464644612),(1986,30830597097011191943839748),(1987,309512213530320782689804173358),(1988,89464347812967061796225029),(1989,27041036364134637039828162130820970933368607907844),(1990,11806353092076257017881),(1991,1711436585126027349),(1992,1540282755446382617),(1993,89464347903039054343864345),(1994,126457193283751),(1995,1035941177416278183),(1996,1711437685778645052),(1997,572025878662881333),(1998,7261360160768925103059408655532036),(1999,2576175538225075449395465706487852),(2000,12987079838376689066064),(2001,1531274456680013892),(2002,12618036868861838041139),(2003,65289853441461269392728214),(2004,309521886043794948981476966473),(2005,65288783381669163635449991),(2006,11363649245956354228265),(2007,7047228262037322530913),(2008,455616642962588512647180361801),(2009,222852783928994738480156295172),(2010,1387141674538803236),(2011,14093884496543895789647),(2012,1531292598890307652),(2013,12544348975607361216585),(2014,12618144960200965808201),(2015,732894054785826105828500078600),(2016,89464348029149190027550728),(2017,107598235323386772274356229),(2018,108203325431501441642864647),(2019,1720444884026400827),(2020,4686036011203483377723),(2021,99135754491495030840434713),(2022,68010268698602296885641361),(2023,1787976886391980036),(2024,1711436585126060123),(2025,1711436585125765173),(2026,12986944723789992796192),(2027,1819524072808636460),(2028,15385147574503235821645),(2029,8117540287059636330629),(2030,1837529676902924359),(2031,66498188942734347585355909),(2032,8302007721203017785497),(2033,41210611658986026595257867047414210710),(2034,13208422760010325221414),(2035,33551012273072582468943916),(2036,13208337187768711503919),(2037,4464580493529634553916),(2038,1585320401457291293),(2039,6490611260739975555614857920610321),(2040,7969898772232433369169),(2041,881516070503235680685217357860),(2042,11806353092076256960529),(2043,102770058298488782395449373),(2044,10330568516986596392967),(2045,89464347894031855088893959),(2046,6612798422729536300421297610293289),(2047,8194407953219096596742991635546141),(2048,21460351885657318893985796),(2049,20106683039604657009802977272479784964),(2050,6076872074332990614035306665562274096638702789126175422849028),(2051,4464580488029861519380),(2052,4464580488032076111892),(2053,96718529974004235548991509),(2054,1819487788455018533),(2055,3300675003329850634949740350418757640849080324),(2056,1012738319093439253095324467204),(2057,1349336659091600994991731309315173916482936853),(2058,4259615214640658262631224016020618170805354500),(2059,122113313990047287262707730),(2060,555400308323673603121236482456278089998377),(2061,164713947643017699583951575842487703642133),(2062,20741873793341954975677100769661963325042736029969514087227398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cae46e84151e55 0x34a6792843d1a51 0x315c1368221184d 0x407e2688d7c9e4b) (w 0x23d2810c62b0aca 0x2a9c29188031a52 0x24a42f84d299296 0x24b42f848a19142)) (q (w 0x15a42b28de31bee 0x1524256896f154e 0x25c457185230a8e 0x409624c85f0a047) (w 0x4022813cec70ac9 0x402480d83252026 0x15a40308ffaa037 0xf9a7fdcde3101a))) (q (q (w 0x94414b82cb074a 0x5740af8fc104e2 0x15a4267844287cf 0x15a42678ffca053) (w 0x239c8078523151e 0x25ec44285231ff6 0x4343c8896f154e 0xf9c547500f81fa)) (q (w 0x22ec43b85d50b5a 0x10cc40188010936 0x2f9c4148be50872 0x3fec8078ccf0812) (w 0x221446783250a46 0x2a9c4b88ae312f6 0x1e444bc88ef12de 0xf9e07e810d0212)))) (q (q (q (w 0x40a245dc14b1879 0x203447388bb0296 0x1e444b78aa70a46 0x3662807c0fd021a) (w 0x25ec429900f00c2 0x1e842da500f8f22 0x241c28050298baa 0x2f9421c8433101a)) (q (w 0x403c66784091052 0x1e444bc88ef12e2 0xf9c17a80fd021a 0x20a42d68d4287cf) (w 0x148c6678be70872 0x25e4477897115c6 0xf9a5f2c4cf021a 0x340a1f3d0092036))) (q (q (w 0x3f148098d55203a 0x2a5457185230cbe 0x252c55389711552 0x4343c8896f157e) (w 0x173c47a4d0381fa 0x15946e7864f098e 0x36aa807c5230ca6 0x18647ab8f0d1052)) (q (w 0x5346f18803201e 0x2dba809c201154e 0x5a430c806100ea 0x148c8098a8f0ad2) (w 0x2a9c4bd885312e2 0x1e444bc8af112de 0xc941f38d030402 0xf9e80480fd021a))))) (q (q (q (q (w 0x15a421e8ac90935 0x197c8088d550296 0x25c454a8ae30a46 0x340e3c8896f154e) (w 0x239c24d8fbb0885 0x40765668a00a037 0x203480d502b8fba 0x40be37987c2a05b)) (q (w 0x346c816803d1b31 0x15a4267902b13fe 0x27dc681814b151e 0x2b8c4bd88530a46) (w 0x1e444b78aa712e2 0xf9c80480fd021a 0x126c207854487cf 0x1864309880d1e1a))) (q (q (w 0x5a45478569007a 0x3f41f382012026 0x214c2919009021a 0x2a9c4b88ae312f6) (w 0x1e444bc8af112de 0x2f94414902c87cf 0x25c45718b6f199e 0x434267897911de)) (q (w 0xed475b482981fa 0x2f961b8888693ff 0x9bc13982c304a1 0x17dc30284a2999f) (w 0x28cc6248c5e9a07 0x28ac3f48a2098bf 0x317c3228c491d6f 0x34a40a38cdf0c8a)))) (q (q (q (w 0x22ec1f385471bee 0x3f0c4b7894b1f8a 0x2b8c54a865f1aaa 0x3126291879112e2) (w 0x312407e8ac91a51 0x197c7e28fc31aaa 0x25c454a8ae30a46 0x1e444b7894b154e)) (q (w 0x249426788929893 0x12b46fb85f12046 0x2b8c29185470a92 0x378c7864c5f92e2) (w 0x203403081669a53 0x142214d559bc6 0x378c6aa88e10ad2 0x214c316849b113e))) (q (q (w 0x37dc4b78aa712f6 0x10442048547095a 0x25c457185230a92 0x11c13750138f22) (w 0x53403085692047 0x21dc0af8ccea057 0x40ac41488010ad2 0x2a9c4bd88850a46)) (q (w 0x20a607e810d12de 0x25a41b5888919ad 0x1514338866d0f8e 0x2b8c4b785ad0b6e) (w 0x1f0a444c9711552 0x21845f283691a26 0x1e7c673888f0e22 0x2862816c221157e)))))) (q (q (q (q (q (w 0x1874510503187ce 0x17c281ac7f12067 0x3fec492895d205a 0x126c449889f1146) (w 0x148c312862b154e 0x2aa44bd888512de 0x3f4086810912e2 0x3dd2816c7911052)) (q (w 0x148c81685450ce2 0x346c4148aa915c6 0x28aa816c79112e2 0x40b475b50378fd2) (w 0xc9480990351452 0x1f043d183a0a05b 0x126c33888bf0f92 0x40b42ee86190a8a))) (q (q (w 0x40d45148d1b1112 0x3f441482212062 0x22ec62490130212 0x2b8c1f383250a46) (w 0x27b43c889711552 0x20a649285f087cf 0x22263e5879d0f9d 0x3baa624c7ed14dd)) (q (w 0x2c844a890138f46 0x1f0a816c5d51126 0xa4c12850318f46 0x333c799823104e2) (w 0x126c43e8ccea06b 0x126a81cc69509a2 0x378c6ea83b70992 0x20a281dc563028e)))) (q (q (q (w 0x123281ec893205a 0x2eea81fc5190dba 0x59c267807500d2 0x37dc256814b0ad2) (w 0xf9c29185470a92 0x25c4571897b10a6 0x22ec3c8896f154e 0x404e1c29012a083)) (q (w 0x3fec4068f332055 0xdac4b44ffb90e6 0x28ec3ee8a3ca087 0xdb40e850459466) (w 0x61c05b83c907d6 0x1ea44b4436d85d2 0x405c1b48693208f 0xdb448f8c751f16))) (q (q (w 0x20cc4058b6f10e2 0x3664669806100de 0x12a47e5904503ce 0x214c467849b0bce) (w 0x15a44bc88ef10ca 0x2a9c08680fd1ff6 0x1e444bd888512de 0x18bc2a18523064a)) (q (w 0x15a426785ad0c3a 0x2a9c820814b1176 0x148c1f3879112de 0x21dc4389034a093) (w 0x9ca825c8011016 0x1e8c1d082ab054e 0x3ff2826cf2d0f92 0x21bc21f902b1e66))))) (q (q (q (q (w 0x239c45b88bd0ffa 0x221482648bd9ff6 0x15142578aa912f6 0x148c3c8897115c6) (w 0x1bc81f89a4a057 0x22f4822902b00ba 0x28cc24d8405145a 0x3fec2b48431146a)) (q (w 0x100c192897b110a 0x2b244b88ae30a8a 0x148c3c8896f154e 0x25a46f988fa917b) (w 0x405c1b486931766 0xdb448f8c751f16 0x2b245548865119e 0x79c669883300de))) (q (q (w 0x21c44428ffb12e2 0x15a40308b6f1016 0x434291896f154e 0x366403a832501fa) (w 0x22f43c8897b10a6 0xf9c824861d0c5e 0x410407e810d0212 0x2a9c0a58569099e)) (q (w 0x22ec291879112de 0x9bc799827087cf 0x22f6202849a9067 0x28a26ccc62f1d6d) (w 0x18746cc4f339a16 0x37521f3c8bb07ce 0x2eea6ccc01508d2 0x59c267801508d2)))) (q (q (q (w 0xf9c4f64f8b8ad2 0x8943df833687cf 0xb3c1384ffb87ee 0x61c7ff8c74a057) (w 0xcda81fccc51fff 0x32ec1d15041871e 0x411634a87d49977 0x412619b82af0ded)) (q (w 0x41366be84d11641 0x401a827c43d1641 0x89419b8c5f0346 0x148c2a3897b0e5e) (w 0x317e3c8897115c6 0x317c803d0091409 0x2a9c81d8f8a98bf 0x25bc62f8f8b9ff2))) (q (q (w 0x25ec429897911de 0x151c2a484ad1bee 0x1e444b88ae30a46 0x1cbc7fd900698bf) (w 0x317c291854712f6 0x1e444b88ae31176 0x37dc7c54c5f87ce 0x148c2a38549095a)) (q (w 0x28343f88a149f17 0x35544ac86f69ff3 0x2af419b83171f02 0x3fe41fb82250cd2) (w 0x15242568a950e5e 0x23bc7c585230a8e 0x214c4b88ae312f2 0xfde3c8896f12f6))))))) (q (q (q (q (q (q (w 0xfdc7fd87f91419 0x148c2a38f8b18be 0x2b8c4bd872f10a6 0x25e4477896f12e2) (w 0xfde45d83e70f22 0x126a443c80b110d 0x1894315879f1fb2 0x1e1e3c386f498bf)) (q (w 0xf9e1fb83e710fd 0x135443b8697199d 0x9cc1618b21102a 0x71c0b343f784de) (w 0xf9c08680691a42 0x1e444bd88531176 0x21fe1008daa87cf 0xf9e1f3861d1175))) (q (q (w 0x35561c68229066d 0x1f4c3ea85b11fb9 0x3f764058f8b9fae 0x35f461f82d12099) (w 0x3fee1f389ec9ff3 0x401e55f89191379 0x2140158d81001d 0x27fc010817d037e)) (q (w 0x2c1c105812d0ee6 0x28cc51689d71476 0x401c74e8a0513ff 0x3fec2d885d70baa) (w 0x1e4461e814312de 0x281620486670b9a 0x1e41f48fc11fad 0x61c81f81f70346)))) (q (q (q (w 0x331424d88a3104e 0x36061ca902e960f 0x20a64498b071051 0x61c128822104d9) (w 0x2c1e662887b1f16 0x20a426883d11e71 0x22144678ffb1432 0x1142568abf12f6)) (q (w 0x1e444b78aa70aca 0x10242088c3d0a46 0x39468c84429053 0x126c47a880d11c6) (w 0x2afc6be879f09a2 0x28144148f8b808a 0x2a9c2b28547095a 0x10242088c3d12de))) (q (q (w 0x1e444b88ae30a92 0x1f744e648298a46 0x405a502c9c5139e 0x394405880d2032) (w 0x401e4a5865f12d2 0xa4c16583a507d1 0xbd41368251052e 0x209c3368ccf00f2)) (q (w 0x239c4b488b910fa 0x2dbc22180e511c2 0x15941d2c045200e 0x50c4ff84ad154e) (w 0x22e650286670b9a 0x283450a87dd142d 0x16c42eb85d51172 0x30f47fd85230932))))) (q (q (q (q (w 0x25ec44288cf12de 0x22e620484110f22 0x26ea4ffcf7f0935 0x98462b4a059ff6) (w 0x349667a87131a4a 0x1142a384ad13fd 0x25c457185490822 0x1222803c5230f22)) (q (w 0x405e36890098a2e 0x100c5ff8a250b3a 0x25bc55385650862 0x10f433385230f22) (w 0x152445c8a05200e 0x20a44b88ae30a8e 0x25bc5538565187a 0x20a651085230f22))) (q (q (w 0x29f245cc6d10911 0x100c5848c7f202e 0x36ea502c4090cce 0x1fc463d859d1b7a) (w 0x29b2584c351042a 0x50c5848c7f8fde 0x2852584c667187a 0x26ec5848a0d0fda)) (q (w 0xecc6494b099ff6 0x36ee1a88c93825a 0x406610a900793aa 0x40644ef8b491925) (w 0x285a649c3dd06a2 0x26ec6498a0d0fd2 0x2c245ed85d51f16 0x159461e8ffb1052)))) (q (q (q (w 0x12b42e6896f154e 0x102420886670a8e 0x1e444b88ae30a92 0x1a444b447e98a46) (w 0x12642d88a630886 0x7dc03c4829957e 0x17c421e903f206a 0x209c49388291776)) (q (w 0x235c43a88d110e6 0x39446988dd11b6 0x12b455f8dd5082a 0x23465538565008a) (w 0x23d443488792069 0x53c6ea49279126 0x324e43e90349613 0x10cc2348437124d))) (q (q (w 0x11a421b90349f17 0x126c43e88731776 0x747df8f6ea033 0x134480c840b002a) (w 0x324a817c5d51afa 0x324e33088f310d2 0x3a742d88f8b11a1 0x2a9c2b28045095a)) (q (w 0x25ec4428c3d1432 0x2346291879112de 0x20f41288829209d 0x239440a88771116) (w 0x286466282ef030e 0x74139826f0586 0x2344001840b002a 0x12b455f897b110a)))))) (q (q (q (q (q (w 0x25bc5538565008a 0x40bc61e85230f22 0x12b455f897b110a 0x25bc5538565008a) (w 0x20a661e85230f22 0x20f602284ad1611 0x324c4b485b1124d 0x10dc468d04b01ca)) (q (w 0x20f641e843308d2 0x40f2414c8291e65 0x249e2ea8b21070a 0x2052649c3852061) (w 0x333c43b88fd2026 0xb0c1778927087a 0x5400e827304de 0x148c50c883d095a))) (q (q (w 0x2aa44bd888512de 0x114256879112e2 0x102c21983bc907b 0x20a45ed883c91fb) (w 0x25c457185470a92 0x1e444b78aa70aca 0x3fec3f48c3d0a46 0x20f63fc8c7e9053)) (q (w 0x102c00e8fbf0885 0x134447a901911c6 0x2afc4bd88851afa 0x25bc5538565008a) (w 0x3adc61e85230f22 0x31fe41e85d5095a 0x2eec2688d7d1d6d 0x175463f801508d2)))) (q (q (q (w 0x12b455f8829107a 0x25c457185470a92 0x1e444b78aa70aca 0x3f723f4c7e90a46) (w 0xf8c79c4829901a 0x2c8426384d10ca6 0x2c821f1ccc505d2 0x222a63fc43d0496)) (q (w 0x134479c83cf11aa 0xf8c1388c7f1ede 0x221450c8cc51f82 0x25e45788abf12f6) (w 0x25bc5538565008a 0x173c61e85230f22 0xf8e17783e291ab 0x209c7c08e9100f1))) (q (q (w 0x10f47928f0d18fe 0x2a544bd88850cbe 0x1e444b7894b12e2 0x20945834e918b9e) (w 0x80c1e78079104e 0x131c26886531e72 0x33141f18e911ede 0x2afc4bd88851432)) (q (w 0x1594022897915e2 0x148c3c8896f154e 0x12b446a85cf187a 0x3492412c4090822) (w 0xba44518f6f12c6 0x23562638ddc904f 0xdbc7534827904e 0x235445183a50f52))))) (q (q (q (q (w 0x1144a58a19104e 0x1ea61b78968874b 0x25ec44288cf0749 0x1594256897915e2) (w 0x148c3c8896f154e 0x177c2ee85cf187a 0x3fec41284090822 0x10cc23488d0874b)) (q (w 0x2a9c2918a850816 0x2ea2412c045095a 0x25e457888cf07c6 0x2a9c2b284ad0b9e) (w 0x25ec4b78abf0a46 0x28f21f1ca190f22 0x13fa413ca3b0fb6 0x746ee827305ea))) (q (q (w 0x224c5dd88ff002a 0x2354468c5cf095a 0xe9441283e3104e 0x25e4578897b110a) (w 0x1e444b78aa70aca 0xe962ee8c3d0a46 0xf8e0228f7f1e19 0x131c32981db200d)) (q (w 0x148c553856507c6 0x280c33385df0b9a 0x25e45788ffb1376 0xf8e61e879112de) (w 0xf8a413c2091b75 0x2c221f1c3a50822 0x2752583c565008a 0x3dba584c4010412)))) (q (q (q (w 0xf1c3ea84d10d2a 0x9cc13782e71612 0xd445838015003a 0x159402289bb1a5e) (w 0x2c1e5538abf1406 0x209458385dd129d 0x30f47fd83a507c6 0x2a9c2b2897b110a)) (q (w 0x12b4291879112de 0x1fa42ef85dd0b9e 0x25c457185470a92 0x22221d2c5230f22) (w 0x203478643e389a2 0x175c2f483bc8fd3 0x4413245e98226 0x4400c827284cb))) (q (q (w 0x333c1e89044904b 0xba4177888b10f2 0x4400c882504de 0x6944c2494f808a) (w 0x33144a78f550342 0x22141d28ffb1432 0x15940228abf12f6 0x148c3c8896f154e)) (q (w 0x1f74510494f987a 0x11f2584ca2b160f 0x28825d4c43319de 0x34be5158d258fca) (w 0x34ba6ddc6d11d61 0x1fc4510494f929e 0x3a7643b8cce9d23 0x179c2ea90391af9)))))))) (q (q (q (q (q (q (q (w 0x6413780451452 0xc941d290030022 0x2afc2918aa70aca 0x1e444bd888512de) (w 0x253c7488ffb187a 0x16745254ea7864a 0xd442f4817f0866 0x1fbc53689cd042a)) (q (w 0x15940228ea70bd6 0x25bc0a180db154e 0x148c3c88c3d129e 0xc941d280f71ff6) (w 0x28640f0903e929f 0x1594022880b157e 0x6c7aa80db154e 0x253c4b88ae30a8a))) (q (q (w 0x148c5538565008a 0xe9461e879112de 0x222a753cffb064a 0x338c1cf8f2585a2) (w 0x3ce661d8d7d187e 0x3a9a7bfc2eb1115 0x3ce44e64e919d22 0x1a546be8a4a9f17)) (q (w 0x9861308ccf086e 0x199c3388f7518f5 0x174130826f1066 0x8540bf817b0b3a) (w 0x2aa44bd88850286 0x25c45718545157e 0x25bc5538565008a 0x98661e85230f22)))) (q (q (q (w 0x30fc671882b1e49 0x2aa41308a6d1afa 0x1e444b78abf12e2 0xdfc61d8a2884c3) (w 0x174139821b0686 0x22140a1821502f6 0x31ee1a8879112f6 0x98463d8f3914d9)) (q (w 0x21c44008877064a 0x200c7c583511016 0x148c5538565008a 0x2aa44b78abf187a) (w 0x3a9c748879112e2 0x159400d80451eaa 0x36c5718aa70a8a 0x1e4461e897112de))) (q (q (w 0xe9407b8ffb0a46 0xcda130c94f064a 0x303a4a7c21d071a 0xccc19b827307be) (w 0x12b44148015003a 0x2712414c549129e 0xa9c19b4c7b8fda 0x1e9c6684e91843a)) (q (w 0x3a44674888a99a3 0x13443d2849a9d4f 0x3662792c7d50fa6 0xcdc13987431f02) (w 0xf54445821d0666 0x3a9e6688ea71e4a 0x3a9a79cc2a904e5 0x2a544bd872f110a))))) (q (q (q (q (w 0x151c2a484ad157e 0x2034401897115c6 0x25bc5538565008a 0x3a9e61e85230f22) (w 0xba41ef88911e49 0x1e9426888a09f17 0x9c27dfc7d30faa 0x1054234843704a2)) (q (w 0x3f5c44588db10f2 0x387c7c58fbf079e 0x1e944b44f8b998a 0x102420288fd1e9e) (w 0x412a7a7c1030a46 0x12227e0c01b0812 0x3f762ce85170dba 0x246a130c2611405))) (q (q (w 0x40aa803c2252092 0x222c1ea87d70592 0x16c410e8969062a 0x10dc47e8ccf11e6) (w 0x22148038dd51b32 0x2afc54a897b0e5e 0x2b8c2a38549095a 0x20344ac880312e2)) (q (w 0x1594022880110ee 0x148c3c8896f154e 0x10dc66747d7987a 0xc5c3eb48f388d2) (w 0x1cbc11284110666 0x2b8c291854912f6 0x28823ebc79112e2 0x3e2c51d50138fda)))) (q (q (q (w 0x2a9c2b28045110a 0x151c2a484ad187a 0x2afc4b88ae30a46 0x25ec397833112de) (w 0xe247fc4f8b8f22 0xc5c1988f8b0baa 0x88c112821d1d4e 0x2a9c2b2897b0e5e)) (q (w 0x148c2a38549095a 0x25bc55f897115c6 0xe6c7fc4f8b8f22 0xc544148a3b0baa) (w 0x3e2c1998337062e 0x2afc4bd872f110a 0x25bc5538565008a 0x151c2a484ad187a))) (q (q (w 0x1e444b88ae30a46 0x3fe60a78c3c9f17 0x31fc6be85d70745 0x21e445b8ccf0d2a) (w 0xb0c748888b100e 0xcdc1378273062a 0x221411180150666 0x11455f897b0e5e)) (q (w 0x30f44b78aa70aca 0x148c2a38549095a 0x22de3c8897115c6 0xf7445b8ff91d4d) (w 0x175445a4f8b9f16 0x3cb40e684d111ea 0x28a43cf8c3f1afa 0x3e2c08b81031006)))))) (q (q (q (q (q (w 0x2a9c2b2804512e2 0x25bc55f8c3d0a46 0x98680982610f22 0x1f3c5f284d11145) (w 0x333a5f2c73f181e 0x9bc4458c7f10f2 0x3fe60e286529f17 0x2a1434a8cff0faa)) (q (w 0x131c7fc5019950e 0x21f444f8ff99e4a 0xbc480c8ccf10ee 0x33a42ed8cd11f16) (w 0x209413785451956 0x400c008801b0032 0x2b8c4bd88851fda 0x2afc4bc8af112e2))) (q (q (w 0x25bc5538565008a 0xe9461e85230f16 0x2eea7f6c2611ff6 0x1f4a80cca87150a) (w 0x1f52815c7a706d2 0xe8c1388fd7059e 0x2c8445f846919d2 0x173c7868f6f1146)) (q (w 0x40be81585dd0bb6 0x134421990151df5 0xcc480c902b205e 0x88c10e8ea7062e) (w 0x1144bd872f110a 0x2f5461e8aa70aca 0x1f5c2ed85cf0a92 0x2b8c29185470bba)))) (q (q (q (w 0x1e2c4b78abf12e2 0x20a445b8ea68faf 0x151c3eb8333062e 0x2b8c4bd872f110a) (w 0x15940228abf12e2 0x148c3c5896f154e 0x3fe478647d7987a 0x129c79248298bb6)) (q (w 0x1514327864b038a 0x2b8c3eb87ad1052 0x2afc4bc8af112e2 0x25bc5538565008a) (w 0x3fb461e85230f16 0xf341f4426184c2 0xc54193888b030e 0x23f447b85b112d2))) (q (q (w 0x200c4058dd5086e 0x12b42918223044a 0x3a0413947d7808a 0x21dc0c38d8511e6) (w 0x200c400880b1116 0x16cc0ea4829808a 0xf947c588370932 0xb0c0c382f507be)) (q (w 0x20a400a826f04e6 0x1f5c1998337062a 0x75602284ad129e 0x224c46c84330829) (w 0x12b42f889251252 0x126645188f687bf 0x19822d9c433086e 0x10545dd88d3087a))))) (q (q (q (q (w 0xf7c3de89690b66 0x228c82343df895a 0x28622f8c4330b66 0x23d21dcc9d50772) (w 0x3dfa3ebc5e70baa 0x1b7434242f185e2 0x3a0413748298df2 0x200c44582f10586)) (q (w 0x22de1c48fb4906f 0xa5c1b78d1904a1 0x24a67408cce91e7 0x34661e483cd1115) (w 0x26f451a8fdd1459 0x3f745114ea79466 0x11a47e04efb9436 0x12548124f7f886e))) (q (q (w 0xb2c16681d69f6b 0xb1c16281d69f83 0x21944428fc104da 0x2ecc41b826c9f83) (w 0x3fb61308d2e9fbb 0x10dc24d887d04a1 0x3adc50c4ff98866 0x15242568dd49d6f)) (q (w 0x22f42a250158a8e 0x409625787c8917b 0x33aa502ca05139d 0x17ac29190290f42) (w 0x3bce779854499d7 0xc5c2f887a90661 0x152429185b311fa 0x173c2ed8f0d0f5a)))) (q (q (q (w 0x1cbc77984330a46 0x2b8c4bc8af112f6 0x30f42b2804512e2 0x148c3c8896f154e) (w 0x17c42ee8ef28be3 0x25e4578897115c6 0x1e444b78aa70aca 0x198447c45f18a46)) (q (w 0x234c46c838107c2 0x134420a83310ca6 0xc18b8a87098e 0x221446781d511a2) (w 0x2bc44bd872f10ca 0x25bc553856512f2 0x173c61e85230f22 0x7562f885430bb6))) (q (q (w 0x19866ea8d991f11 0xdbc4b4901911ed 0x236c10e88bf0746 0x1054198833311ba) (w 0xe5538003062e 0x9bc18a82c31f15 0x19841118e910666 0x7540018dd51b32)) (q (w 0x25ec39788850a86 0x1144b88ae317aa 0x1e444b78aa70aca 0x173c2f88c3d0a46) (w 0x7bc80740038bb6 0x200c4bc8af103ab 0x45c40181d486df 0x148c2b2804501b6))))))) (q (q (q (q (q (q (w 0x25bc5538c3d03ab 0xc2a4897915e2 0x1e444b88ae30a46 0x9b47e082508cc3) (w 0x221418a832b031a 0xdd41b981d68f53 0x21943d4896911f6 0xcac14b88f88f53)) (q (w 0x3a04138827304a2 0x22143d481c503da 0x21dc4018855000e 0x134c47b80db1002) (w 0x36c4058a8709a2 0x1ea65538565008a 0xc5419582f11251 0xbc640088771006))) (q (q (w 0xa5c0eb81ed05f1 0x23ec1ba8373052a 0x200c44c82f112d2 0x1ea406d880b11ee) (w 0x19847868a8709a6 0xc2a481170f5a 0x25ec43288850b9e 0x1144b88ae317aa)) (q (w 0x1e444b78aa70aca 0xe2f88c3d0a46 0x45c6ea84a70c95 0xc2a3854501b6) (w 0x25c4571897915e2 0x25bc5538565008a 0x17c461e85230f22 0xe7fd82611fda)))) (q (q (q (w 0x1eb426384a71e55 0x151c2a2864b022e 0x1142f880030bba 0x2b8c5538af10aca) (w 0x30f44b8896f12f2 0x3fb413085230f22 0x285c3ed8a148007 0xdce1308f3285e3)) (q (w 0x19321bacfed0bba 0x3dfc6ea81e3094e 0x400c022801b01b6 0x2bc42a285650036) (w 0x25e44428ae3154e 0x30f44bd897112de 0x3fb47fd85230f22 0xe1ba8003074a))) (q (q (w 0x15142b2801b2001 0x25c44b78ae3154e 0xdd6291878b187a 0xc5c4068959200d) (w 0xccc2ed85dd0822 0x134e11285470a92 0x2a9c2b2804506dd 0x30f4291879112de)) (q (w 0xdbc1308d4886df 0x11426981170206 0x25bc5538565187a 0x3fb454a897b0e5e) (w 0x148c3c8897115c6 0xe2481442618006 0x131c7638fdd0936 0x32545f3864b0de6))))) (q (q (q (q (w 0x239c13085dd1522 0x134c08b87ad0206 0x2a9c5788565008a 0x22143978ae3152a) (w 0x25ec4b8896f12f2 0x148c1128791187a 0x9860018fed1ff6 0x3d021b7c3510685)) (q (w 0xdd4325841119d6 0xdcc2ee8a910a8a 0x2a9c5788565008a 0x25bc4bc80db15c6) (w 0x148c3c88c3d12e2 0xe940018fed1ff6 0x10e447e400384c2 0x5443d64261880a))) (q (q (w 0x1014130849b0ad2 0x18b431381030a46 0x1f9430e8a6c86e7 0x29ba1d2c0030fb6) (w 0xe9454187ed1e76 0x408a1d2c0030abe 0x134e0a88569007a 0x18b4313849b0f5a)) (q (w 0x18bc00145f18a46 0x1fbc51943a5874a 0x5442b4464d8fda 0x8741cc83368cc3) (w 0x3abc18b880c8f53 0x152448d83330822 0x148c31682250a8e 0x2266316849a90ab)))) (q (q (q (w 0xb52468c317101a 0x27fa131c26704c6 0xcc41ef85690c5a 0x179c2ee8c6b11a2) (w 0x2b8c2a48df70a8e 0x1cbc4b8896f154e 0x99e291879112f6 0x11ec13882eb0a01)) (q (w 0x10e403289010492 0xb565dd889f1642 0x105446d89571dd5 0x13242b4803908f6) (w 0xc5419382d5099e 0xc9e269821d0e7e 0x1a7420a88db11ed 0x135401c804308f6))) (q (q (w 0xb544b485690992 0xcc41c487bd07be 0x99c269821d064e 0x31ac4bc88ef1296) (w 0x37dc2a385e70bba 0x25bc5538ae30a92 0x221439789711552 0x99e291879112f6)) (q (w 0xe6c1618f8b07ed 0x9bc1398743062a 0x88c00a8333066e 0x37dc2f382670002) (w 0x1cbc44285470a92 0x2b8c4b7894b12f6 0x99e291879112e2 0x150c3e384af0be1)))))) (q (q (q (q (q (w 0xb5619583290e7e 0x1514193c5e70be1 0x25ec442832b05aa 0x2b8c4b78aa71552) (w 0x99c291879112e2 0x1f2425786f485ab 0xfde55383728657 0x1e0433187151ed1)) (q (w 0x234619687c88f8f 0x15a416681c70191 0x333c221826d00f2 0xe6c4478fdd106e) (w 0x202c468832f0712 0x200443b87fd103e 0x125425384af0962 0x237447383f7082a))) (q (q (w 0x20ec39788850f5a 0x25c45538aa912f6 0x25bc16a8103022e 0x99c2a185230f22) (w 0x45c1b98bba87ef 0x255c37a87c886e7 0xe423d841511b6 0xdcc26784c90ad2)) (q (w 0xcb410e8543022e 0x40942918aa709a6 0x25e44778aa92052 0x2a9c269832d12e2) (w 0x150c1fb897b110a 0x99c291879112de 0xdce7fd8003074a 0x40b21fbc7ad1131)))) (q (q (q (w 0x247a221c5e705d2 0x110c258c3e90396 0x25ec467862d0887 0x207e3c889711552) (w 0xbac162820503a1 0x25a43d18b21031a 0x10fc020827111e2 0x5442b4803d008e)) (q (w 0x126c433885b154e 0x25ec43288850fae 0x1774291879112de 0x207c31685e70b5a) (w 0xc9c10e832d07ee 0xdcc2a285ad0bce 0x3fec133810305aa 0x2a9c4bd88850006))) (q (q (w 0x2b8c1d28c6b12de 0x106291879112e2 0x346c26985f110a9 0xc2918041044a) (w 0x2b8c4bd872f110a 0x25bc5538971152a 0x1f5a020c3a50f22 0x11a481a42678c5a)) (q (w 0x39416ac5691e4e 0x1982175c415101a 0x236c43843278872 0x10c23d8833082a) (w 0x133c26485690072 0x10c2b443738002 0x21c421c80651066 0x41b988a31776))))) (q (q (q (q (w 0x189c31683bd06e7 0x21c443d82d487ef 0x31941b98bbb01b6 0x189c316801b07ee) (w 0x11a608085e885ab 0x11f22f4c6c70d01 0x6841f545f18022 0x198c2f441a5834a)) (q (w 0x17c625485f08bd3 0x189e12f861d0005 0x15a402180391065 0x66c0cf81d08cc3) (w 0x21bc26786608337 0x46441f88451126 0x198655380050002 0xc31786271d6d))) (q (q (w 0x8544ef481f84be 0x17746db48338412 0x21563bb8aa2908b 0x15143e484af05a9) (w 0xc29185eb072e 0x2b8c4bd88850082 0x25bc55389711552 0x97c3c8897911de)) (q (w 0x5447aa486f903e 0x26ec77d8a209133 0x22642b484310806 0x10400182d5080a) (w 0x2a9c4bd888507ce 0x189c4bc88ef12de 0x2b8c2a2801b10de 0x148c12f879112e2)))) (q (q (q (w 0x110c17784b085ab 0x9b434988f68887 0x1ef40c3823112d2 0x21b42218385072a) (w 0x15a426787d71146 0x148c7978f5501be 0x221446783e70082 0x2a9c4b88aa912f6)) (q (w 0x16b440f879112de 0x8c62f3825f0006 0xba4177862d124d 0x198411888250963) (w 0x148c16a85ad0bce 0x22141f380410006 0x25bc4b88aa912f6 0x189c40f825f0f22))) (q (q (w 0xf7c2b4423190de 0x21ec0a788d705d6 0xfdc47a849b10e2 0x2a9c1b9862d18ca) (w 0xb54316844285ab 0x2214467896f0082 0x25e44778aa912f6 0x21140018df70a92)) (q (w 0x8c42a385e717b6 0x1e444b88ae30a46 0x9ca16ac25f103e 0x2aa400e80150962) (w 0x179c2a48bdb108a 0x25c457182310a8e 0x207c3c8897b110a 0xb54291825f0006))))))))) (q (q (q (q (q (q (q (q (w 0x15a2118c25f074a 0x3ff216ac2710072 0x5440cd8569058a 0x238c40180b51f8a) (w 0x25a205ac8f51642 0x19c433484d3110e 0x66e55385b71fa2 0x88433880b50f91)) (q (w 0x221447a880309a6 0x252c553897b10ca 0x25c45548ce312de 0x1040cd862d0f16) (w 0x44c080825f0006 0x25bc68d897b110a 0x2b8c2a2823117ce 0x25c45548ce30a46))) (q (q (w 0x3e041d040b58f16 0xbae68f826c8337 0xbaa1b9cc7f1642 0xdcc7b742eb98fe) (w 0x134c7aa8569099e 0x1f243d186710de6 0x10400190290f8a 0x25ec442825f07ce)) (q (w 0x252c5538d1b1552 0x15142088be712de 0x148c3c5897115c6 0x1e8c0cd43738462) (w 0x37c7b7865f12d2 0x22fc2b48119000a 0x23d424d88991086 0x37c79743a5954e)))) (q (q (q (w 0x19c433484d312d2 0xf7e55385b71fa2 0xdcc1ef862d0749 0x97c001804107ce) (w 0x2a544bd8885016a 0x2f9c4b78d1b1552 0x25c457185450822 0x2d4c11885230f16)) (q (w 0x209c4ef40b58a46 0xe964e28a0d1466 0x9b416682cb03a1 0xbe465842cd87ae) (w 0x3dbc0398205059a 0x25a4689865f199e 0x46400280df01ba 0x21e4433889d0ad2))) (q (q (w 0x23d424d88991086 0x1bcc3dc8aa70b5a 0x319443d42cd8c5a 0x647e1865f199e) (w 0x302c16680010022 0x25bc2f380030a46 0x2a544bd8865110a 0x17ac3c889711552)) (q (w 0xf9c02082310bba 0xb3605a854304be 0x2de10280b703a1 0x9c406080c503a1) (w 0x23cc05b8c5300e6 0x219c1d0829706d2 0x3dbc41c887d117e 0x3742b484cf2036))))) (q (q (q (q (w 0x16b4291800501b6 0x219444285e70006 0x25bc5538ae312f6 0x197c3a1897911de) (w 0x1efc33d82210ce6 0x1e444b88a950a86 0x10405a85dd0bd6 0x2de118825f07ce)) (q (w 0x46441f862d1125 0xb343df8cfd016e 0x2a542f380030b5a 0x8c42f5879112e2) (w 0x2d412f83e70082 0xb3c1658df4816f 0x3163cf8ce704da 0x647e1865f199d))) (q (q (w 0x74608c80010022 0x25a418c82eb111d 0x252c33a87b90de6 0x70c06442058cbe) (w 0xb4c39f84fd01d2 0x9c462b87c300f2 0xa5c68f824b0336 0x40c2064c65f000a)) (q (w 0x32459087a32086 0x8141108671014a 0x23fc2b48f6f0cbe 0x53c41188bf105a) (w 0x23d424d88a31126 0x144a58aa70b5a 0x3263dc8cb8814b 0x292074c80719ad)))) (q (q (q (w 0x25e42f380030c5a 0x2a544bd883b110a 0x1024208896f1552 0x2b8c29180b70a92) (w 0x17742f5879112e2 0x97c1f38041016a 0x1f9450240a58462 0x15a42188667074a)) (q (w 0x23d44018fc502a2 0x25bc4a58aa70a46 0x97c1f380410f22 0x29431682310822) (w 0x15242f380030b5a 0x25c45718523016e 0x17342ee85eb0f22 0x812052c25f016a))) (q (q (w 0x66c2b487c30ce2 0x197c4b4831901ca 0x3f24447419b954e 0x944136866b1eb2) (w 0x25a43e1866d018a 0x3dbc2b480e50192 0x2afc55380050336 0x31645189630f3e)) (q (w 0x25a43e1836b0635 0x2034269866d0ce2 0x317c43e88bf018a 0x1024052862b0f3e) (w 0x2a9c05b85490822 0x22145718a951552 0x1e444bd897112de 0x2d42d685eb0bce)))))) (q (q (q (q (q (w 0x97c02080030a46 0x3fd403c40a58462 0x92c62b827105a2 0x4648028891000a) (w 0x208c4218187072a 0x2f9c68e841106e6 0x21147ab849b1146 0x186430985dd1d0a)) (q (w 0xf9c02080030a46 0x2b8c4bd8885119e 0x8c44b88d1b1552 0x97c3c8896f1296) (w 0x361403c8270816b 0x228c5908823030e 0x1e67b78c7f11ea 0x1406d8569099e))) (q (q (w 0x133c12482d4816f 0x211c4498807030e 0x2dc08c8f2f107e 0xdcc208839507be) (w 0x36dc5f385451a3a 0x10400183e70a46 0x2b8c4bd8885119e 0x8c44b88d1b1552)) (q (w 0x97c3c8896f154e 0x19c46498078816f 0x15a47b782050442 0x16b455388a3029e) (w 0xf9c291862d000a 0x25ec44288cf0006 0x25c468d8aa9152a 0x2dc12f879112de)))) (q (q (q (w 0x8c42048411014a 0x3ff4649818680f3 0x3f1426985690ce2 0x228c471880302a2) (w 0x102403c862d11ea 0x25ec44285230822 0x8c44b88d1b1552 0x1e444b7894b154e)) (q (w 0xc05280b70b5a 0x344c339407984be 0x3fe2062c65f040a 0x66e13683e90596) (w 0xdb40c381cb1119 0x1ee43df80730336 0x21e4451867b199e 0x3dbc24d883911ea))) (q (q (w 0x98a0cdc5ad099e 0x31d40e48ba90e1e 0x2c840c383cd1b0a 0x8846898c0b070a) (w 0x258c0628f6f0336 0x3742b484cf1146 0x233c00280db01be 0x16b45538865110a)) (q (w 0x210c43c81d0800b 0x1e42a4800504ce 0x22141f380410a46 0x2aa454a8ae312f6) (w 0x25bc11889711a36 0x2d43c8897911de 0x97c00180a5016e 0x1612f80030c5e))))) (q (q (q (q (w 0x402c13682cb1115 0x1bcc26988371006 0x1f2408081130ce2 0x338c62c8be70a8a) (w 0x148c00285eb072e 0x2214467823107ce 0x25c45548ae312f6 0x2943c8896f154e)) (q (w 0x1cfc3e1400584be 0x1e641e8a188083 0x28a2052c4690a91 0x189c5834005800a) (w 0xc31780051456 0x1f9c50c400384be 0x2d60878b52800b 0x30aa05bc00313d9))) (q (q (w 0x3aa2062c0990dd6 0x3a4a06ec6df046a 0x3cea06fc6df046a 0xe423d419b8abe) (w 0x74632f86748393 0x26ea102c7491625 0x3ae2118ca03021e 0x19c411742499a1e)) (q (w 0x99e1c887c884c7 0x269a14bc73f065d 0x1b3473242cd8126 0xb562ce8efe85a7) (w 0xbae1c0838d111d 0x3f8218cc2970f89 0x3a54631431b8b3a 0x1be4342436b958e)))) (q (q (q (w 0x1674062436d8dbe 0xdce32f8676818b 0xb4a1d0cf3113ed 0x40ca169c7770472) (w 0x16740c043a58fca 0x17c0b443d78132 0x28643ef8a2887bf 0xfde32f8eb887cf)) (q (w 0x2e3a1d2c3a51455 0x110e3c5897915e2 0xe94258c8bb1375 0x194c02e8ff089fb) (w 0x7ec1ba45b782d6 0xdd629185470c9e 0x3be2313c87707ed 0x2bc4327862d83b6))) (q (q (w 0x1e2c6db897901ee 0x19043c4855f0a76 0x30f40a180b70cc3 0x19a60ad800315da) (w 0xf9a336c1431879 0xe9427e86690bba 0x30f40a186608cd3 0x119448384fe8cc3)) (q (w 0x80c3d684a7098e 0x36dc325854506ea 0x2bc44b88ae30c9e 0x2a9c2b2804512f2) (w 0x30f4291878b12de 0x1c3e3ed8a2886eb 0x56c33483750bba 0x26ea1d2c3a509fa))))))) (q (q (q (q (q (q (w 0x1e8445a44fd970e 0x26b4356800e8cd3 0x1ee60418093011a 0x3121d2c3a51a49) (w 0x98405240c58806 0x2962eb85230866 0x247c1f582f31a31 0x84c4d042f383d6)) (q (w 0xbac17945d78416 0x177433042f39b0a 0xe961d28a2a8f7b 0x131c24d481f8c5e) (w 0x194c6578dcf1bc6 0x208e30d815d021a 0x23da412c81f0961 0xdc406489690d22))) (q (q (w 0x2afc3e7902b2062 0x1a447b740c98f3e 0x53c5f2826112d2 0x2afc3e784d1008a) (w 0x15242918aa70aca 0x25bc2f385d515c6 0x1e2c6db8c3d12e2 0xdc61d285230f3e)) (q (w 0x11a6234880d1179 0xa422d9c5b312d1 0x8e477786e505f6 0x44c080846885f7) (w 0x82460c86608203 0x27ac05b82151442 0x11a640f88250006 0x3f8c416c7ef13cd)))) (q (q (q (w 0x1ef461e85df0286 0x157c29d86410cc2 0xa0420047bd8f12 0x10dc5d048378686) (w 0x30ec61a8b170baa 0xb4441b837f0766 0x5fc2b28d7d09a2 0x3f645538abf02f6)) (q (w 0xf1c4b8896f0286 0x1e7c61f878b187a 0x11a43de83a50a46 0x209400189eb103e) (w 0x19b41d04837816e 0xc3c4855f0a76 0x19b63f88a288743 0x11a43de88370742))) (q (q (w 0x209400189eb103e 0x1ef451043a1816e 0xe8407b83710cda 0x20944f580b708d2) (w 0x280c50c881f0006 0xa1c122828e86e3 0xe862058f5a848b 0x102e07e810d1019)) (q (w 0x11a612b86cd0519 0x1c42336ce9f0749 0x12a423e471185a2 0x3d542f88fbe8f7b) (w 0x1e941d081010a8a 0x25c4571891907a2 0x1144bc88ef157e 0x30f406d866d0aca))))) (q (q (q (q (w 0x25bc55385231e9a 0x207c0ad83a50f16 0x2c743dc410186e2 0x6416c84fb1232) (w 0x150c0c081db0022 0xdd42d18ef91eaa 0x14ec08086411c1e 0x25c454a87890abe)) (q (w 0x50c4bc8af1157e 0x207c61e8565008a 0x118c05b835502b6 0x1e2c4b78aa70a46) (w 0x16ca080c3a506e2 0xb66291879f0baa 0xf440a780a51f7d 0x16ce02280a598e6))) (q (q (w 0x16cc320862d0ca5 0x36dc2a484ad08ca 0x1e242af853b0202 0x2bc455f897115c6) (w 0x2a9c291856512f2 0x30f40a1878b12de 0xd541d28371103e 0x2afc0524101816e)) (q (w 0x25bc5538565008a 0x148c2a484ad187a 0x36dc3c5897115c6 0x11946ee83a501ee) (w 0x2b8c08080f70a92 0x15944bc8af112e2 0x25bc5538523103e 0x286a052c3710f16)))) (q (q (q (w 0x4061aa8a2107ae 0x30f40528143016e 0x386c51145b3903e 0x3042f8c3ed06fe) (w 0x13fc39d81d70cee 0x240448c83d1031a 0x131c786889f10b6 0x150c0ed80190ca6)) (q (w 0x176c2e78ef91eaa 0x16cc3208e0f06ea 0x1e242af853b01b6 0x2a544bd8865119e) (w 0x33144bc8af112e2 0x15940228143157e 0x1e2c4b78aa70a46 0xe941b8881f187a))) (q (q (w 0x29405b835502b6 0x4060a181008183 0x309c0ce8f8107d9 0xdd632f87d50e16) (w 0xdd4385819d0be1 0x131c7b783d10faa 0x173c77c81db0ca6 0x152425681010c82)) (q (w 0x157c29d80c11b6e 0x2b8c4bd88cf0f12 0x25e45788971152a 0x1140a18abf198a) (w 0x25bc55385230aca 0xdc440f8c3d0f16 0x29405b8355074a 0x2de7528a1a814b)))))) (q (q (q (q (q (w 0x2884060c7ed1451 0x25bc55f8c730203 0x27520cec3a50f16 0x294096819d1c1e) (w 0xdc43c5897915e2 0x2b344dd40a5874a 0x280c0528371074a 0x676156832e814b)) (q (w 0xdc63e88f5907d1 0x3172118c2311305 0x339c1f443758ff2 0x98418b82d887db) (w 0x7413142d98812 0xe443e18337055a 0x45c40187d684c7 0x16ce2a485450206))) (q (q (w 0x26ec41980b71441 0x1f0c57686f31d4e 0x98c447839b0296 0x228c16c886d0192) (w 0x150c2ea87d70bba 0x1e7c7ec8aa90286 0x100c168843118d6 0x2afc6be84d10b66)) (q (w 0x2b8c5538565008a 0x45c40940b78a46 0x151c75f902b0206 0x11416880b7186a) (w 0x2a9c55f85651afa 0x25bc3978ae31552 0x1e2c61e897b12e2 0xc291879f187e)))) (q (q (q (w 0x2de40f80a5074a 0x12a40bd847d0599 0xbcc79280770bae 0x25ec467815b07a2) (w 0x25e4477896f157e 0x2862064c3d70f16 0x32606482638fe2 0xbcc79280770f79)) (q (w 0x286c0648aeb07a2 0x2034105882105aa 0x2754400880b1006 0x40c08a8117008a) (w 0x23bc2a4856501ee 0x233c5718aa7157e 0x25c44b789790286 0x148c3c58c3d12f6))) (q (q (w 0x207c05283a50006 0x1de05b8a2902b6 0x2bb450c82091df1 0x2bc42a481d501ee) (w 0x25e40a18ae3154e 0x30f44ea897112de 0x1dc51085df0f16 0x148c2af853b02b6)) (q (w 0x207c05280030f12 0x29419285230462 0x2d541e88fbe80ef 0x159455f83a5095a) (w 0x148c3c5896f154e 0x2bc46ee80a5103e 0x2a9c2b2846512f2 0x207c291878b12de))))) (q (q (q (q (w 0x3f5c61387d48193 0x7541c6803e83ab 0xfe25688a11146 0xfa0eac7a51231) (w 0x23547b7403f887a 0x324131403f807e 0x8c605b8a2900ee 0x8240108f3d001d)) (q (w 0x9844ea83b901b2 0x2a9c2e785df0aca 0x2bac50c8a210b46 0x324118896f0286) (w 0x14ec231878b187a 0xc3c485230abe 0x28a403b85cd103e 0x31403b4021816e))) (q (q (w 0xfa062c0211436 0x177c2e784ad198a 0x2bc42b2882f008a 0x25bc4bc8aa7157e) (w 0x314510878b187a 0x2941d285230042 0x12c403b80b7103e 0x7344594021903e)) (q (w 0x3d3c1d08f250e7e 0x40c2a284051e9a 0x159402287ad157e 0xfe2918547154e) (w 0x26ac401880b05e5 0x15941038b49008a 0x233c5538ef913be 0x3dc0818115022e)))) (q (q (q (w 0x19844bd896f0286 0x14ec3c58c3d1b6e 0x148c05287890abe 0x2de10582d480ef) (w 0x288403b844315d5 0x275401f8a1b016e 0x50c07b811515c6 0x30f46db897112de)) (q (w 0x207c1d280030f16 0x29401080b51376 0xe00189ed0a46 0x8619882ab045d) (w 0x5fa01fc4a908e9 0x159203bc20b0b3e 0x24745788a8f1046 0x78c6b240a58a46))) (q (q (w 0x2de15780e8816b 0x1f041b480c585a2 0x17745468d7d0f8a 0x177c3cb40c98f3e) (w 0x3092074c5231c1e 0x31ca118c79f072e 0x19745f64261867e 0x2f5a131c69b0e76)) (q (w 0xb361cb85eb17d6 0x3bb216ac7190d4d 0x1b7c34142d98406 0x303415042f38df2) (w 0xe960018a26867f 0xeb47568c4b067d 0xcfe146829105ae 0x1f121ebc20d0801)))))))) (q (q (q (q (w 0x373463e444397d6 0x4b410580770692 0xe9203bc59f0eda 0x1bcc7a344658fe6) (w 0x23ac16087a10f46 0xd0c1bf8bcb0886 0x76c77b44b1825a 0x193c50c837f078e)) (q (w 0x186c1668443151a 0xb362ee85230f3e 0x28ac30d8c1b0191 0x1cec32f86f30fc2) (w 0x12c410d86770cf6 0x3d0c4cb83a5032e 0x2cfc4c78d7911d2 0x148c5f389131292))) (q (q (w 0xb3440e40c98bba 0x24cc4cb80c913aa 0x2ffc51085dd1af2 0x199c1d28a291436) (w 0x23478c40c988ca 0x100c37786a0859b 0x288434386830bba 0x386c03b8c4d06fe)) (q (w 0x157c51186e30472 0xe94096876d0a46 0x1fd41e240778192 0xd24341831d057a) (w 0x1b8c3b68e1b189a 0x10dc13142bd8472 0x11a41468a25048e 0x3c48680831296)))) (q (w 0xaf407b8131180a 0x1b8c11c86ad0bd6 0x148c50d8a2313aa 0x22c434142638eda) (w 0x887 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,2089024),(3,220453289377796),(11,8412530502476195242009),(15,11806488233050628382752),(16,6247705145132758223095811149037572),(21,125355601207437),(31,99135754550044025355288644),(32,1711436585125773363),(40,13825794191),(45,4848065412375731341483195644313735),(59,2810166151484310704266786493319036603252514868),(60,8322285632),(64,8560262138234951311495),(74,64987179116064012466552977),(79,5760432131981160568197341918691345),(81,693272113813509267138646638617),(82,1062190940680720776838831611925),(90,4686035998008135876637),(91,32945590042491546430193692),(95,66498484090639526938181777),(96,1843324),(97,5111771402567281864138860839272596),(98,274855634311405921422960656412),(99,99135754568056224505602065),(100,343037860288612146516793915968067262390324),(101,8560262142083443769477),(103,7674552683927042113669),(105,574473094970082798742581878982),(110,1099004218327802025),(111,125907236135081),(116,38386973832974677137661972),(118,108312298430598),(127,1144037465621504206),(128,1015904),(136,9076870067985376272585),(142,14021056788617746849869),(160,954862087519248519),(182,9187550532977523703905),(186,8265100717857529208985),(195,1819489987478298665),(196,8302021240249378193558),(197,1121523316177813670),(200,9224371956933029240979),(205,139644487065687),(206,11363685274753373192237),(210,11806335077677747380245),(212,4021840617514677665836),(217,73752444949314404689027219),(222,567611759686241274672854494478475385257990),(228,99135754491495030974504967),(232,13134568226422474448932),(233,4021840617514879008812),(234,1720444882751512641),(258,1112492474403037332),(280,38388006841633956350369812),(290,455616342612931225477283119236),(292,886453928013460644046087454743),(295,2140029502325107515398),(304,4686035992509906731073),(305,23021427502995407476477590295965912719985509851221),(306,10920940888539839766533),(307,14020088505352482988085),(308,5132063712365742425322215099834520),(317,101716705206406),(318,85771571437601),(331,1387176309222187044),(332,8154032904259731464224),(344,1071984268623061157),(345,15790975927630359339028),(350,5111783783477577456212704211706004),(351,1067465272343003277),(358,92919001399433),(361,1040457421158785193),(362,9076843046387410395302),(364,12986944727637813633041),(367,901327947572963502295234478148),(373,1819489987679658030),(376,98964503232564),(377,9335151505515360886948),(381,69218419633351046792028296),(383,12953534641),(384,968391031363379333),(385,1040432680737775752),(387,7822068058931142991945),(388,7674624745369370738828),(396,114859316620739711664037924),(397,1013420430365892761),(401,1878069772278399068),(403,1540278906820042759),(405,940944446718610369150523506732),(412,10330505466592283009046),(413,10330415389651463372805),(414,1032535084037082625523725967380),(415,626467786025377615198645682312),(417,846777897163456660),(422,9187586561774139646105),(428,9187523500931043066009),(437,7424248318090267605799171332358214),(438,1139536612960837796),(439,7121289988698641997972),(440,63478060952964682481413056266532012092),(441,13134550211474074664996),(442,15100510272),(443,130870721258093759498174490),(444,9298023808193998979227),(445,89464237222577360865640473),(464,27203967239142594794635270),(466,136346421878869),(468,106115557081245),(470,139100905971886),(471,76473561164703735578198173),(475,99135754491495030974652441),(476,139100905013276),(478,3320765255821304053764),(481,11806208974137992675345),(491,58337681405931764137042065),(492,105565935485101),(495,10330320810210796642311),(497,63475768852545530715811022042487709767),(499,17113776192),(502,945882908765622169971961856047),(507,886453928013460645695354896390),(510,7969862718693315870856),(515,107599010100150317097787465),(517,1842018978516606982),(530,990910679572062229),(545,4949482416688578056022604863799428),(546,54504960150234700186573878032471719942),(554,8191327264457945718919),(557,14757823148216879308818),(562,123702038159445),(564,69823915520285844989608071),(568,85770296369245),(569,9335151507164830122148),(571,1040433780048076967),(588,3763586205431351590988),(589,224306412503116),(614,3320765255821773955076),(617,846840451219166216171825692679),(619,68629144009654251201440942259461283910),(620,1121514519011074232),(629,1715907196182986784),(638,85772108210197),(641,123709689569481),(644,123709689569425),(662,25389360799404313821626372),(671,10219933115482406223945),(682,990910679573102740),(686,12544348973408069525524),(694,8523247041900530950301),(699,999917878962077846),(702,1013428127551529110),(727,9335043411426850447508),(730,563017031751532604),(731,479164099986032014745596246456036520828948),(732,8560262138234951237713),(733,126941712488478997090025498),(740,16020111946448387969286152),(747,1013398437112283152),(756,1099008066954502340),(759,29017651170518961356374044),(774,139103053660317),(787,970653193497980338455290642438),(806,16979329088),(811,68010231787082155549687944),(820,126035128804232467466305562),(821,114861087508177387602190381),(828,2039872),(830,1049450876786745509),(834,1062977070777794724),(837,1071984270166614182),(847,140204444541154),(849,7084252354570109820981),(852,1071984270166769830),(854,1031423831812808851),(875,75264709168100248393285801),(880,9187586560124268388536),(895,76473561146694288360972484),(897,71637304344289428509073540),(903,2089084),(904,1648378493358686271),(919,3547445),(931,1878068121400131634),(963,7708216907519667877398570030694465),(970,1026930671908069381),(972,1711436584052031539),(980,11363433064927097757716),(982,1842018980395655174),(986,9297861653862831333392),(995,140203236565158),(1003,1783494178157273166),(1009,9187586561773334364313),(1012,29319882602901317951209476),(1021,65289669010057028514799751),(1022,213856219611140),(1023,2039932),(1024,216055242866692),(1025,218254266122244),(1026,4612100396326377136148),(1027,213858904293420),(1028,2072640),(1029,222652312633348),(1030,224851335888900),(1031,11806208974138261053457),(1032,15385147558008749203476),(1034,216057927548972),(1035,99135754459968184181399577),(1036,9187586561773535666329),(1037,1711498158918287452),(1038,2039934),(1043,68916889154720540321357977),(1044,1139536613296603300),(1045,1711436584051941421),(1046,106113342079004),(1047,1015872),(1048,15975452393708987047968),(1050,3137857),(1056,115465402853049207104331808),(1060,3350805),(1061,28412966877236173258014740),(1063,3449113),(1064,3514649),(1065,3547417),(1066,8449478080004806123673),(1067,1148555359436914878),(1068,3318043),(1069,3350811),(1071,3514653),(1072,1720444884026376251),(1073,75263048690887397167366297),(1074,3547423),(1077,3219749),(1078,3252517),(1081,3350821),(1082,3186983),(1086,3350823),(1087,36573843403009610880655385),(1088,257511175429753319072771342344),(1089,4464580466589988847624),(1090,3547433),(1092,7748506940007999354957400151801950),(1093,217707194990636),(1095,222105241501740),(1096,224854020571180),(1097,213861052039244),(1101,108312969494662),(1102,3350833),(1103,216060075294796),(1105,222657145061452),(1106,999917878961578119),(1108,9408812373322977427551),(1109,11400650838089163833364),(1112,1067469673342738564),(1115,1387177408666705956),(1116,8523368653936024666308),(1119,3350845),(1120,13134550210374026240036),(1121,89464348029139843910148101),(1122,4464575988282216226838),(1127,3547457),(1130,12986944724889437265985),(1131,3252549),(1133,3318085),(1135,1040449725718405270),(1137,3252551),(1138,3318087),(1142,3481929),(1143,3514697),(1146,217709342736460),(1153,4464607518978239905862),(1154,3318097),(1156,3318109),(1157,9187509997278986576008),(1159,9002984003701568995476),(1160,11806479192864883712025),(1162,9187541525778134745284),(1163,29319919527918515347783700),(1164,1720444884831887425),(1167,4464580475937112850464),(1168,107598382910851808959569961),(1169,126034354072493372836585513),(1173,4686017987456105054240),(1175,959377234770149510),(1178,23690420328),(1179,9187586561773334503608),(1180,1134992872366907445),(1182,1026930674324283433),(1183,762589200042650530362150666244),(1184,762589200042650530363560067078),(1185,8449581680390435315848),(1186,9002839869819446468756),(1187,2535603289261842402432283144724521),(1188,3481957),(1189,3383655),(1190,314474552969101674194794111049),(1191,11363487112520941248532),(1193,1031448024021803144),(1197,40546078795680418987359757708767182996),(1200,1031448023216103557),(1203,623990997887383082222459519124),(1205,4464580473187864035348),(1206,8449437547607555735699),(1209,3121529),(1210,9335065929974743187604),(1211,38387896201692564689485856),(1214,4464580475937247166496),(1215,4612230989720588623897),(1216,572023677492101152),(1218,4686017987456105152544),(1220,8523409192380991725769),(1221,959350843269857414),(1225,29319845709414273399390228),(1226,8302007721203017785480),(1257,689132662241525788),(1271,9371635122109512581172),(1274,9371909852130196578344),(1278,74960817064825511073480744),(1283,9187586561773334438041),(1284,1121523864994226360),(1285,968391031027835033),(1287,4612122914324849532953),(1289,9150274193224595308596),(1329,1720444884026613847),(1340,14094852773213029195801),(1346,12618036868861838114889),(1348,1711471770773463132),(1349,6936804533563372576901),(1350,1720444885033271358),(1351,1540282755446382614),(1352,1878069770868924493),(1353,1720444882952806462),(1354,3416421),(1355,28412966809682178847457288),(1356,3800466176181677662233),(1357,108313439240333),(1358,1540284404713701401),(1359,11363577188362718978073),(1360,73751596286481079238598804),(1361,9002880402216092672153),(1362,9408879927867479834831),(1363,3383639),(1364,3416445),(1365,14056855885013754445856),(1366,37783433354953239219109920),(1367,37783433323428041827393568),(1368,66498963579883003948712076),(1369,1540282755446104086),(1370,959353042293014660),(1371,8449599696438547423365),(1372,8523395679932774531204),(1373,12618144960200697258009),(1374,11363577184513824161817),(1375,3383679),(1376,73752444949314405024301189),(1377,7969952822025367494789),(1378,11363464594523139842073),(1379,13208364209916567396422),(1380,1540281106178916377),(1381,25703686248),(1382,572023678968537113),(1383,8117540287063797440665),(1384,574473094970082794893887996036),(1385,201766424133708),(1386,29319919527919614859411478),(1387,1589840495839526974),(1388,1724931989905735712),(1389,977365238222061640),(1390,3449141),(1391,977365238222078024),(1392,107598235323379625314820132),(1393,3416405),(1394,2892117),(1395,73753182891143743537709225),(1396,106115288473640),(1398,101709120864280),(1399,29319919527919614859722784),(1400,3514721),(1401,19647332235247982129446932),(1402,15348127970173423058976),(1403,8523368657784919367830),(1404,3449173),(1405,115465033918161135642271766),(1406,9187586568369598701721),(1407,2892085),(1408,240188780772708476631948460052),(1409,833265441161150488),(1410,73752777004220180550230217),(1412,16979574880),(1413,837769048171552933),(1414,8449622213886123122823),(1415,119307279958088),(1416,8412724170455587283040),(1418,8117540287063462060180),(1420,7379386762146062336052),(1421,84122639433780),(1423,2891897),(1424,3320765255823988736044),(1425,9002857885867424587923),(1426,9002970478057333629075),(1427,1441187618108071968),(1428,968384434159108228),(1429,3088693),(1430,2531449),(1431,990910129817165977),(1432,13134550210372348305444),(1433,9335025395928627650708),(1434,121510330744989),(1435,101715093651496),(1436,9187519006129790722216),(1437,3416373),(1438,257522057164249056065618214932),(1439,3514709),(1440,7969952819276588228755),(1441,628947897159993720095984803990),(1442,9297843613625530097688),(1443,8560158546095726952584),(1445,3449209),(1446,544971293066657824),(1447,21542936680),(1448,4464580475937247068192),(1451,544983389372448788),(1452,1720444883154198590),(1453,107598235332395619655786537),(1454,15384967400829514850324),(1455,70126220762169645747732615),(1456,136901614051380),(1457,22885113960),(1458,118207768879236),(1459,7969862734086948462728),(1460,7416460413525734768776),(1461,1139528917520195737),(1462,3121461),(1463,30830486416546749686530052),(1464,1391681012522254396),(1465,117110136283270),(1466,14020097521897922011165),(1467,124825649627337670324174870),(1468,74357940935342691024781490),(1469,7969952819276588228756),(1470,37783433305389451108974621),(1471,623993719446414914264226988204),(1472,959350843269759108),(1473,117108257235078),(1474,8560262138234816569353),(1476,572025878662783005),(1477,136901613223960),(1478,7121289990348647751840),(1479,1585320401457348673),(1480,4612235510912603635741),(1481,65288783381671362859958405),(1482,8560320698775009566884),(1483,74357940935341591244529842),(1484,8560262140434176311432),(1485,8560262144832491298952),(1486,83023128215684),(1487,4095636594410358423596),(1488,4095636601008770613294),(1489,1121498024121794712),(1490,3449175),(1491,1441221704109391904),(1493,9408947493957323702462),(1494,257520848017045989606123896840),(1495,257520848090832965900962103304),(1496,37783433305411993916112928),(1497,31131979875570177766735876),(1498,37783433305410893599178784),(1499,1855551774141546556),(1500,1878051627853185044),(1501,30226466255621554296102916),(1502,13134635782615975370788),(1503,1711471770639220844),(1504,12618144956902162448454),(1505,257519336601526065335468851208),(1506,4095636596059961507884),(1507,38387896215219308503482400),(1508,14647106647829904506884),(1509,103915996954781),(1510,1724914395572043808),(1511,109413085282471),(1512,9076798001594171441302),(1513,38388006895679902000398401),(1514,12544222866021097578525),(1515,1711437685778513980),(1516,16712114228),(1518,38386973855493775927328800),(1519,8560320698775009263749),(1520,140204578291884),(1521,1261090910939324424),(1523,12544240884268099321929),(1524,201764276387884),(1527,13909259409475521249300),(1528,136901614182452),(1529,1531305793096949828),(1530,1585336894333091872),(1531,10330361346455935041553),(1532,954878033391034500),(1533,1265564827779727392),(1534,15385147558010427047996),(1535,125357748035653),(1536,14020088513049064480837),(1537,12618144956902162473030),(1539,37783433282889047305846804),(1540,114860497212369227316109332),(1543,1720444882952634419),(1544,7748194933777994114737284432904236),(1545,1607853794636169276),(1546,12986944728738130296861),(1547,12987070831177568067609),(1548,85768417288277),(1549,945824577910268267328631742508),(1550,74357239914028594649227462),(1551,117112149426308),(1552,9187586561773334241433),(1553,38386900045993434027507756),(1555,38387490413869084560539692),(1556,124825428261900238379884582),(1557,8560302678878136598664),(1558,2535603289261842429467073706270749),(1559,36573843403010710727557149),(1560,1121523316177961144),(1561,4612231011163079073852),(1562,4686036011203080978492),(1563,3088727),(1564,119998505593084561550655492),(1567,4686036011203080994878),(1568,59155595265130047685563758155202838564),(1569,1035937873579024425),(1570,9076843046387410083975),(1571,7969952822025031950489),(1572,139654956302432),(1573,1022420481855627428),(1574,1022418282630906004),(1575,13208332683068834390054),(1576,1040457422433992870),(1578,14020097521897116762141),(1581,14362534021),(1584,8301827554674377588872),(1585,13208413748962578186278),(1586,222657480679500),(1587,9335151509363249086587),(1588,8523409190730717003911),(1590,9076870068535266418886),(1591,73752444949314401467441285),(1592,1720444885033402430),(1593,1720444885033214017),(1594,544971293200875552),(1595,572023677492002848),(1596,138548934615101),(1597,139098422247448),(1598,963869838073323654),(1600,17046183999),(1601,1022438075987951764),(1602,9371972920119112179817),(1603,125357748330601),(1604,8412670170691841892436),(1605,66498890031610683836121220),(1606,513186355233304162831088211282757472034886),(1607,9002857885867424759941),(1608,337597995446056364462690448302451536887956),(1610,126035128867289459990429732),(1611,3136320334185749331972),(1612,8458230325794783761826883509592132),(1613,29319956358351318570876972),(1614,9076766473646993752159),(1615,7121289990348714803263),(1616,10330320812410021150725),(1617,1585320401323122720),(1618,106113676836880),(1619,38388006895683750760792096),(1620,4464580466589988864008),(1621,1531277205727518788),(1622,12987079838376621506589),(1623,12987079838376621940768),(1625,1585320401255964704),(1626,8117535765863527415836),(1627,1261054627055607827),(1629,37479061866046405432672284),(1630,4686036011203081019454),(1631,25389360799403214108672004),(1632,1026918033095172228),(1633,887303695062114436),(1634,1720444882952659003),(1635,73752592536779443454517405),(1636,9335025395928627847325),(1637,9408812373322977894601),(1638,1139528917520589001),(1639,732949363142068955020605325318),(1640,210015244501051),(1641,14647975849153043628057),(1642,12987070831176964505632),(1644,1585320401457348633),(1645,4624934147632914851794182187778205),(1646,8117535783463230546077),(1647,4464580457792821968916),(1648,1711436584052031547),(1649,1711436584052023325),(1650,70125667490469417988456581),(1651,1720444884831576111),(1652,1720444882952527919),(1654,1531274456948449348),(1655,3542180230654153293840),(1656,38387453479834795660148768),(1657,13909313446075121041416),(1658,4575283472122610548785),(1659,881451090740431394915691765796),(1660,99135754586070623149162501),(1661,2361444477154332344336),(1662,107598382910851807147368453),(1663,3320778767723590647824),(1664,8523395679932775022793),(1665,123709890871453),(1666,981902929958609095),(1667,25390246441303524050518020),(1668,25390246441303524251942918),(1669,2072702),(1670,1040453574143418569),(1671,13208337187768711176199),(1672,2324523968508660645906),(1673,1022576255403432186992226877477),(1674,15385134053259932745778),(1675,609133602644441523648273203334),(1676,217707664891948),(1677,15385147564608570695757),(1678,1711436584052072507),(1680,10330559509787811454981),(1681,4464580495730872451108),(1682,2089056),(1683,841829755485587614731245502468),(1684,240188478356786131135161884676),(1685,886471457437845056170932953120),(1686,113261375807631),(1687,1032288),(1688,544953148775759880),(1689,4464580457792821968904),(1690,11953868506667541897220),(1691,13134568226422474448964),(1692,70126220906306276918108296),(1693,14610258205025279508553),(1694,8523368657784785150088),(1695,14631444681),(1696,604183655912936430039030988932),(1697,2515249074903823188992562502352900),(1698,1441220604597854240),(1699,200664764760108),(1700,8456732736),(1701,8412688192242479177875),(1702,1824027674583752780),(1703,1585320401323024416),(1704,1108012515215138985),(1705,38387896273767753061204000),(1706,11363649248705133256724),(1707,18858582120),(1708,12101951378659562012680),(1709,572010483352567861),(1710,1148544913740849353),(1711,13208337187768912502791),(1712,9003002018100078477460),(1713,38388006895683750760775712),(1714,4686035998008135876640),(1715,1783495277937418316),(1716,1121517267924459668),(1717,1945608371512672288),(1718,10330604557878713065480),(1719,12987070831177568526368),(1720,12987070831176427241489),(1721,12987070831177568362525),(1722,9076798001593969074199),(1723,138544975421525),(1725,74357498236005667501834374),(1726,1720444885033402462),(1727,7859141737249454276765),(1728,14020088513049668362285),(1729,7047228262035711819808),(1730,175926222905361),(1731,544988887534764064),(1732,544988887400448032),(1733,7261894951168312449307894763348000),(1734,1585320400450560032),(1735,32946918275626545650696196),(1736,56494400851121538917731031249490321469),(1737,13208337187768711651407),(1738,1765480330611507246),(1739,9408902454662783434928),(1740,30225949715258441121996806),(1741,126459139006569),(1742,1711498158918041660),(1743,1148538315999994054),(1744,3407993),(1745,2793593),(1746,12544240884268098854917),(1747,4464580493531580956704),(1748,14020088513050138124341),(1749,4464580493531446640672),(1750,4464580493531580956701),(1751,12986944728737324933137),(1752,12986944728738130567197),(1753,73751411787513494880100505),(1754,9187451443338951557268),(1756,905307647540011140),(1757,1148544912062988454),(1758,65289410719601851297374341),(1759,206716307038281),(1760,455616642962588512646844817481),(1761,1540298698834763798),(1762,37783396443450693290033181),(1763,65288783476248604302254213),(1764,65288783381671362860032133),(1765,1035937876733272169),(1766,7969822190145161560199),(1767,1585320401457225760),(1768,7969880755084138324101),(1769,309514329740872988338164072470),(1770,30225949719762040749342724),(1771,604183654732200676539210301572),(1772,7859159753297432559764),(1773,9003056068993060610221),(1774,1585320400987488321),(1775,9003074085041173471396),(1776,9076770979996407218326),(1777,1842020078028251140),(1778,6936816844380297962602180143947780),(1779,75264192600710592740270276),(1780,1031445275377049801),(1781,8449622216635707965641),(1782,9003024538847128756372),(1783,12544240884268099248148),(1784,4612122917624860639254),(1785,114859759342597481028755488),(1786,572025880273862718),(1788,37783433305411992103944221),(1789,4464575992129231691817),(1790,544986138151632964),(1791,75566940623003906559590578),(1792,9003002018649834406021),(1793,9187469459386929922181),(1794,1878051627853299780),(1795,12986944727638283100185),(1796,73751743860435318383739014),(1797,1261037034668236822),(1798,12544222866020157857817),(1800,3375225),(1801,8302025742199402438809),(1802,8117540287063193264261),(1803,544983389372465174),(1804,74357719601440902302261449),(1805,8449455562006065258644),(1806,206716307021865),(1807,11363577191111095369757),(1808,2302073),(1809,8523368657784919343254),(1810,70126147096801536703266948),(1811,64987179224159199817810068),(1812,8449478083853298245780),(1813,8449581680390569533588),(1814,70126220946839223790018693),(1815,9335178530960543547549),(1816,4612231000717047078932),(1817,9076770979996205965462),(1818,1121518367436087446),(1819,9187347846801680384148),(1820,9002984002601856114836),(1821,11806208975237504303121),(1822,13208945174268498165830),(1823,8302007727800557535380),(1824,240187571441019956135555612716),(1825,9076798002144061571207),(1826,1441205211435089968),(1827,1121518367436087431),(1828,9076770979996205637767),(1829,73753182904656193365123273),(1830,1441221704109490201),(1831,8560262141533687939208),(1832,4706083593994918282795631124742276),(1833,206716306792489),(1834,1585381974309847132),(1835,68010268698602297154412704),(1836,8449581680389965119635),(1837,1540314091997552722),(1838,8449599696438547783828),(1839,8449599694788474871961),(1840,968373436022988947),(1841,9003002018649833898131),(1843,8781695141207319584934),(1844,9076798003793396162695),(1845,11363757335096190189604),(1846,1040449724912705683),(1847,7563957791726800871560),(1848,73753182904657293078077641),(1849,1031442526463713481),(1850,1062977070777794597),(1851,70126220906302428560302216),(1852,11806353092076257116189),(1853,534855084371945943980223701127),(1854,1585320401323089945),(1855,616563660990074482535658275016),(1857,4464580490782197825604),(1859,206716307021897),(1860,9076798003793396162710),(1861,191870819483724),(1862,9003074085041039106244),(1863,1031441426146336915),(1867,38387859353240412939878429),(1868,7859141737249454194841),(1869,1144037465621381325),(1870,970634455147771775115824529414),(1871,4686036011203080937537),(1872,9335178535360133562461),(1873,574473094970082794893888102536),(1877,96718677692073663508422681),(1880,1148545463832068262),(1881,38388006945224996063715360),(1882,604186074354943536044875022504),(1884,886453928013460644046087454726),(1885,38388006954232195318456352),(1886,15385147560759206117436),(1887,14020088513049064284205),(1888,1585320401457250321),(1889,1585320401457192977),(1890,15385147558008279416877),(1892,1720444882483044417),(1893,9187437930889862357145),(1894,8154032906459895627836),(1895,4612231011161266962461),(1896,1441221704109490208),(1897,544953148775776276),(1898,307037240588872628475169177628),(1899,1040457422434017446),(1900,1148544913942175945),(1901,10330361346455935025169),(1902,9335065929424987136153),(1903,9002961468658854166676),(1904,1031442526463664276),(1905,99135939067026007887781958),(1906,27204004159657838140555282),(1907,1035953266741813289),(1908,14093884498193632993367),(1911,1031430430090764457),(1912,10330307299411780313096),(1914,1121523315103957145),(1918,544968543817842724),(1920,105181121517887267174752284),(1921,1585320401457250329),(1922,7748752081750438496603893685411872),(1923,995412079304810661),(1924,13208413752811003355174),(1925,13208413748962577801223),(1926,1837521980522930254),(1927,11363649242107861958661),(1928,89464348038143194538647559),(1929,6247229764068414440926157362839558),(1930,12618036865012607426579),(1931,4949484888639168088682494141178004),(1933,108202919607636519910301769),(1934,108202919607636520111628361),(1935,4464580494630958309396),(1936,12617996332616565071891),(1937,255042852133805447216663412740),(1939,12618036865013211799574),(1940,604181237950603220591672991878),(1942,15385147574503101579341),(1943,15717068780756244143063044),(1944,41210611658986026595257867047145750676),(1946,65289927187903518518485139),(1947,37783396443450691880722449),(1948,89464532510089730620424200),(1949,139652338819167),(1951,136905774579814),(1954,11363649242107862130708),(1956,71939646596761015184359593),(1957,67103352950413652806238343),(1960,1787942797505085444),(1961,8560329705974398263431),(1963,1783478785128718412),(1964,1648378493358686257),(1966,12987070831177568526401),(1967,8117526769666905809044),(1968,990909029500002437),(1969,1540300897388216345),(1970,36573843380487762640928788),(1971,963883583378350217),(1973,65289853418943272866545817),(1974,9076870068535266394247),(1975,30830929165428868883472390),(1976,7748194943148349920961368431214636),(1977,10330559516384411435016),(1978,1711437685778645084),(1979,55616491367525793297137797),(1980,65289927318509556509859976),(1981,4686017987456105054233),(1982,10330568534581466963993),(1984,13134550210374361653293),(1985,31131795439656287464644612),(1986,30830597097011191943839748),(1987,309512213530320782689804173358),(1990,11806353092076257017881),(1991,1711436585126027349),(1992,1540282755446382617),(1993,89464347903039054343864345),(1994,126457193283751),(1995,1035941177416278183),(1996,1711437685778645052),(1997,572025878662881333),(1998,7261360160768925103059408655532036),(1999,2576175538225075449395465706487852),(2000,12987079838376689066064),(2001,1531274456680013892),(2002,12618036868861838041139),(2003,65289853441461269392728214),(2004,309521886043794948981476966473),(2005,65288783381669163635449991),(2006,11363649245956354228265),(2007,7047228262037322530913),(2008,455616642962588512647180361801),(2009,222852783928994738480156295172),(2010,12839492374438441771036),(2011,14093884496543895789647),(2012,1531292598890307652),(2013,12544348975607361216585),(2014,12618144960200965808201),(2019,1720444884026400827),(2021,99135754491495030840434713),(2022,68010268698602296885641361),(2023,1787976886391980036),(2025,1711436585125765173),(2026,12986944723789992796192),(2027,1819524072808636460),(2028,15385147574503235821645),(2029,8117540287059636330629),(2031,66498188942734347585355909),(2034,13208422760010325221414),(2035,33551012273072582468943916),(2036,13208337187768711503919),(2037,4464580493529634553916),(2039,6490611260739975555614857920610321),(2041,881516070503235680685217357860),(2042,11806353092076256960529),(2043,102770058298488782395449373),(2044,222855504012178968678792224774),(2047,8194407953219096596740242386714653),(2052,8560302678878136615108),(2054,1819487788455018533),(2056,1012738319093439253095324467204),(2057,2072672),(2058,6896266878942124277306173086023684),(2059,8523409190730717511876),(2062,76772988196521107033227289),(2063,14093884498192559104071),(2064,115465033918169381509677135),(2066,14020088496555383365692),(2067,6937391252185562132846348513902598),(2068,563016479982395452),(2069,1720444882952626235),(2075,15101075582),(2080,11363487112520337170452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3241d2807704c5 0x4b45e5834280ef 0xd343aa890a84c7 0x1974485434d8dc6) (w 0x151c486894b0d36 0x10dc1a68a6d0bbe 0x4c4007846914f6 0x98c4f382bd01ee)) (q (w 0xa44146824705ae 0x1b8c11c86ad059a 0x32403b8a4b14ea 0x394203bc3a50a46) (w 0x16423080c9893a 0x8dc17e8ad1051e 0x4b46d983491796 0x3e5475142bd8132))) (q (q (w 0x218c146834905ae 0x1d642d080990dda 0xd363b68afd0efa 0x100c59e865f1449) (w 0x168429186590926 0x17745ee44698efa 0x2cf432f8a691e7e 0x11a439b84930806)) (q (w 0x76c3be85a10a46 0x28d41188a7688d3 0x1dec291846913c2 0x100c249423187fe) (w 0x197c5368b3d0cb2 0x29d45418a7b01d2 0x3dc11889e71476 0xa3c4ad818307fe)))) (q (q (q (w 0x324230805900ae 0x86c11b8ad10862 0x1df448582bd069a 0x16843aa87590ef6) (w 0x1dc3768afd0132 0x1db4291855f0a76 0x1de1d287eb074a 0xcfa064cae517cd)) (q (w 0x1b5a118c2cd0472 0x1fac1d242bd8efa 0x1a0c01888b0859b 0x1d641a480318d0e) (w 0x1dc4dd433f8eaa 0x6f41e78a8c80ef 0x5340a38385157e 0x2b545d889331262))) (q (q (w 0x177429182011ade 0x288433c861b0f3e 0xc7458541bd9452 0x2f2c1a6c3470686) (w 0x11940de83a487ff 0x1fac1d2881d00ee 0x4944ea4077874a 0x1dc5014125801e)) (q (w 0x1dc1ab8a2680ef 0x8c203bca030006 0x1a120dec6ad0dbe 0xc2118c6fb0836) (w 0x1a7a234ce291896 0x11dc16a44b18cc6 0xf3c1f6459f8542 0x124c26d846087db))))) (q (q (q (q (w 0x745ae45b3891e 0x1d243aa86868be3 0x196610184fe8c5b 0x1a6a330c61d171d) (w 0x2882336c4790076 0xb5c12e446588ca 0x1f847cd8a2a84bb 0xe9423280770d43)) (q (w 0x100c702899688cb 0x11962328a288d5b 0x1b5e2f385d51641 0x1bd2371c37f193d) (w 0x119450c477b9a8e 0x34621d2c3a50fea 0x409c32544659006 0x1e8e0f381648f2f))) (q (q (w 0x3c8a3dcc7f31441 0xe34117443f887e 0x34a23dec3310666 0x148c2a485470822) (w 0x16de21885b69027 0xe9226fc4df0945 0x52c3d142cd859a 0x1e8e08a89e8874b)) (q (w 0x280a064c0c90c95 0x7fc5fb481f876a 0x20960ff8eda9047 0xcda419c3531405) (w 0x1c5c35448378e5e 0x20ee0478f769073 0x20f6210823f0d0d 0x239a421c0550d55)))) (q (q (q (w 0x148c2a387970f5a 0x288c36089ec8f2f 0x11ce3b78472908b 0x36c08980451f09) (w 0x151c5e08a8f0c96 0x25e45718aa715e2 0x186c291897112de 0x28404f48478bbe)) (q (w 0x1ae4001409f8356 0x6ae18b90148143 0x11a61a7823908d1 0x1bfa41cc4491071) (w 0x1c5c70c46ff8836 0x219e28284a290c7 0x303a0e8c6b703a1 0x1fac513486f906a))) (q (q (w 0x221e0f989de90f3 0x17f63d585fd0f95 0x2434553861d1509 0x22663638dde911b) (w 0x2bca450c06102d1 0x194138486f90de 0xb60168cc29163 0x262215fc4c3057d)) (q (w 0x1e1408848b38b12 0x8c636e82308223 0x2d6a41cc6d11071 0x161c7bc48b58d6e) (w 0xbce3b782f29177 0x218a41ec7771079 0x14a456448638da2 0x23462c28e7e917b)))))) (q (q (q (q (q (w 0x6f217dc34f05f5 0x1de479441bd86aa 0xcfe3a4833e91b3 0x16a234c77708d1) (w 0x10e47fc405b8e32 0x23a635a8f1c91cf 0x16a475c03d1b31 0x1a7c515405b85ba)) (q (w 0xd844dd42dd8cc6 0x7f4038816a91e3 0x17343ad87ca91e7 0x23e6291891691ef) (w 0xcca47dc80b2019 0x21bc1f548fd8446 0x7ec10089b490df 0x9ae0c3826a9203))) (q (q (w 0x241e0b4805d0919 0x2752485c08902f9 0x1e8c50b491b822a 0xd361d6834c8f47) (w 0x27ea48ec93d13e1 0x249e77389f90d66 0x24a64fb86bb14d1 0x256e4db86bb1391)) (q (w 0x186c5e082010b6d 0x29630d80a48b6f 0x24f448e86bf13f1 0x280435d8a7c923b) (w 0x25e457888d492d3 0x1e3c4b78aa71782 0x173c7b748d58a46 0x159c02287970bb6)))) (q (q (q (w 0x2f0446a87978a46 0x25c457185230c36 0x25e4578896f154e 0x1e8c5ab48d58f1e) (w 0x218c37f84a30bfa 0x100c50086c5149a 0x1ac475a82b50d02 0x226433188790006)) (q (w 0x306a2fec76f0df2 0x186c5e0888909a2 0x1f2c3ce88090a46 0x218c37f84a28f47) (w 0x128a4c1c6630ede 0x218e3a987ab10c6 0x1dbc3e585cd1bf9 0x11fc5fc49898df2))) (q (q (w 0x269e1e887d488ff 0x26b643c88450005 0x26222fec7db0bf9 0x3ad42fe82b50ea6) (w 0x1a0420188990a46 0x26b437c876f0cc6 0x17f643c80030d62 0x29ba4f5c6c51485)) (q (w 0x1bfc43149f98fb6 0x1b141df8a4d1312 0x177c3ed8a0113d2 0x1e3c4b88ae30a8a) (w 0x1a0420185fd13f2 0xc35885230cc6 0x26b437c876f10f2 0x1bfe2538dd48bfb))))) (q (q (q (q (w 0xc2fe87db12d1 0x260c4f545fd90f2 0x1e8c3a987ab13ee 0x2a9c15182b51312) (w 0x2264346896f157e 0x1a0420185450b9a 0x26b437c876f0cc6 0x2b8c29180030d62)) (q (w 0x21e42fe878f12e2 0x3dbc1df83e28547 0x176c2b3804513aa 0x186c5e088471956) (w 0x1a344b78abf154e 0x2b8c29185450b9a 0xf8e43c878f12e2 0x1a0420184631442))) (q (q (w 0x198c1518eb50bfa 0x1ac44d686f90ede 0x27b23d1c8790006 0x100c1f187ab8d8a) (w 0x1be43b786630d02 0x21e400186b1135a 0xf8c4f589f687c7 0x198c1518eb50f46)) (q (w 0x1dbc43c80030d62 0xa8e2fe89ad0df2 0x134434787971421 0x1aec4f643e38006) (w 0x21e400182a3144a 0x114400742a38fda 0x1e5e5888a688bfb 0x1e8e34688d51441)))) (q (q (q (w 0x2a9c5e0846b1bb9 0x28844bc8af112de 0xc291878f0f46 0x21e44048d0b1406) (w 0x11ac1f147a38fda 0x2f041e88ddd0faa 0x2b8c00185230c36 0x25bc55f8aa712e2)) (q (w 0x20243c7897915e2 0x1a3c2b243e390f2 0xf4431787d5108f 0xc29183e314d2) (w 0x1e3c4b78abf154e 0x342c3d188791012 0x4b41ff43e38fda 0x1dcc1a647a38606))) (q (q (w 0x271c35989c8869b 0x2bc42db89ba90c7 0x100c5ff8853154e 0x2d5c4bd896f12f2) (w 0x14ec2af85a70f1e 0x1e8a2d3c7890a46 0x2d5c5ff89d50132 0x28842d3835501d2)) (q (w 0x342c1f187730546 0x26ea074c8791012 0x169e3c78979014a 0xd341818099190d) (w 0xa8c00185a706aa 0x169e07b887907c6 0xd3604c83030699 0x342c07485a71441))))))) (q (q (q (q (q (q (w 0x23ac263881281d3 0x2bc40b58bc10ca6 0x176c4298ae3154e 0x25c44b78979028e) (w 0x2d5c425891712f6 0x186c29182010f1e 0x16de35989e08b4f 0x21e400180e91b35)) (q (w 0xefc27e8b5681d3 0xdb43ad84031312 0x3a40de823905e6 0xf8c15188790a46) (w 0x1afc3598a4681d3 0x291435c8a708547 0x3d9c7a442a38546 0xa7e14f87190606))) (q (q (w 0x356a074c7ed01d1 0x11b432942f3871e 0xf8e11285c88607 0x24fa2e4c8411835) (w 0x1e8e6aa83370456 0x128a19ecb3b0679 0x2cca303c5f90c0e 0x1552409c1270a66)) (q (w 0x212e2148bdf005e 0x1b1446acd5702d5 0x14a45e0498380ea 0x1ac279846d1bca) (w 0x26b61c081869313 0x23ea4f5c4d116dd 0x294247dc3690026 0x1b2c5ca49f98fda)))) (q (q (q (w 0x13cc6f246cb8cc6 0x27fe429833a93f7 0x2816331823b17bd 0xe0e1c18393111d) (w 0x189429487a50b75 0xe1c1cc888e8b77 0x3c3c2068b308733 0x5433b47a58456)) (q (w 0x214c1d28a188cef 0x283643c878f12f6 0xcc419982d111f5 0x2bec2958a93007a) (w 0x186c2b3856b1566 0x52c0b387df1456 0x2afc50687f11442 0x25bc429872f154e))) (q (q (w 0x21e4501878f12f6 0x24643178dc28fbf 0x23ee18a83308fe3 0xfc23efc7df1375) (w 0x28361c68337054a 0x3972508c6d5126d 0x108c2514a158b26 0x2a1e5668a189507)) (q (w 0x8044be4ab3944e 0x18c21c8a969593 0x2b964008e9c8873 0x105a0b0c16108f9) (w 0x1fbc5594aeb91a6 0x2bf625384789567 0x10e2583c14d1141 0x14a467f4439829a))))) (q (q (q (q (w 0x208c2b38afb09a2 0x2aca57dc61b0ad6 0x6442514ab38fd6 0x2ace5598b089617) (w 0x373c01e84c71a85 0x22f473e81690ca6 0x3cec0a581e9153a 0x2a9c57887db0abe)) (q (w 0x25ec4b7897910a6 0x1f7c08587b70f1e 0x1f7e3f58a271566 0x20fc08d4ab39406) (w 0x54461c483f8ffa 0x32b469d41519006 0x26ea584cdcf0ca6 0x178c5904b119566))) (q (q (w 0xf440f08c749627 0x137e25a84de962f 0x10964918425066d 0x226258ec3610579) (w 0x48c2ab4b318ede 0x1b747468e2a9667 0x2cf63b886f9083a 0x2d2619b83171a11)) (q (w 0x1dc42fc85310aa5 0x2d563a0856496a7 0x2d6e29087411881 0xa7614d829d07b5) (w 0x33ea1ecc29b07b1 0x13ec4d14b5d8586 0x2e3e2018920970f 0x1242550c1351541)))) (q (q (q (w 0x115c3574ba98a0a 0x4fa22bc71f04b2 0x12bc209471f81d6 0x13dc279849a8827) (w 0x27c47648a8497b7 0x2fae0ee816897cb 0x13dc5f6c5e30ca9 0x2fe617483ee97ef)) (q (w 0x301665688a31ffd 0x36e2082c1051bc5 0x3d842ab817d0a66 0x4144124c0b8b32) (w 0x247c7f48382820b 0x228c67f82f51fea 0x25bc4a5897b119e 0xe4c4074c0d83f6))) (q (q (w 0x3c14607ccff1642 0x30ee0ea8ed4984b 0x194c6e78cad1849 0x25ec4bc88cf15e2) (w 0x186c55f8cc5154e 0x2fe61e78bf8984b 0x275a61ec1e31b0d 0x2bc43304c4183c6)) (q (w 0x267a629c78f12f2 0x396a62bc9b503f2 0x16642a94c598a42 0x3c144514c5d883a) (w 0x2bc43298dcf195a 0x25bc4bc8aa7157e 0x25f43c982ef1fae 0x38aa62fc61b123e)))))) (q (q (q (q (q (w 0x1f6c4fa4c6b8b32 0x26246508de498ff 0xf3c6748f8c9313 0x194c7828989184a) (w 0x28044fa8cad1b9e 0x214c467855f0fb6 0x25bc55f8aa712f6 0x30960fd897915e2)) (q (w 0x53c0a84c93936e 0x3a2c2f9414f9872 0x33fa2f9c8c102a3 0x262424d8afb020a) (w 0x32b46e786531e0a 0x302a082c61b03ea 0x26262cc855718b2 0x8947d68b491245))) (q (q (w 0x2bee0348de29247 0x337c0b480611a85 0x1a46504b499bc6 0x30e6034833a9817) (w 0x2afc5538f050ca5 0x25e4578896f18b3 0x1b046628c05193f 0x7ec6e7896f157e)) (q (w 0x30163c7897915e2 0x32864f688091a16 0x3a43db81510cc1 0x1e3c4bc8af11012) (w 0x7546854cab9942 0x25bc55f88091956 0x7bc6e741d58f1e 0x1cec32f8c1a9957)))) (q (q (q (w 0x230425686730442 0x32ac0ea42218966 0x1e3c4bc8af11012 0x26cc10389888ce7) (w 0x377427984f5149a 0x1dc44f4860b025e 0x25e4578896f154e 0x26240f78c9e9313)) (q (w 0x1e3c3398ca10fb6 0x1f6c79d46739012 0x126a339c6730abe 0x34d416f49899692) (w 0x15ac6f188dd12b2 0x262426384f30aca 0x194c4e785d31816 0x1b046028dcf0c9e))) (q (q (w 0x25c454a897b10a6 0x25e4578896f154e 0x13fa16fc1fb0f1e 0x1954411816900ea) (w 0x126c4c488ff1bc6 0x25ec42986c11126 0x208e3c7897915e2 0x1edc3ed8f3b05bd)) (q (w 0x19cc4f680e90abe 0x2a744e742df9012 0x2afc3298f05098e 0x1f6c339897915e2) (w 0x7543c7896f154e 0x4ec1df8c9083ab 0x26d458888ff8c16 0x1e240ea81db0402))))) (q (q (q (q (w 0xb7c339880907ba 0x12ac253892083ab 0x88447f864b1372 0x76c10089cf136a) (w 0x1e240ea84951b9e 0x27b4360880907ba 0x25bc55f8971152a 0x19cc3c7897915e2)) (q (w 0x33f20eac7db05be 0x1a4461816b19ea 0x221442986c11046 0x1e3c4b88a9512f6) (w 0x8941348a168443 0x129c33d42698436 0x9a42f986550956 0x273c4f482010442))) (q (q (w 0x75430d86190c26 0x1e2407487b70fb6 0x27b4360880907ba 0x25e45788971152a) (w 0x75616f86730f1e 0x2bc45fc8cad1821 0x327c1c988cf157e 0x317c4bd896f12f2)) (q (w 0x8860fd861b0f26 0x4120eac1d51445 0x232c5538abf109e 0xf2c1e78c0f118e) (w 0x194c67f82f518ea 0x2c7c100861b195a 0x26645d28bc0820b 0x1e3a134c841098e)))) (q (q (q (w 0xfc216fc61b193e 0x373a1c9c39305de 0x125630d81fb163e 0x1f3a2f9c7070e71) (w 0x1cf454986738e22 0x159c0228f6e8e23 0x40445b748238aca 0x5940b480f900c2)) (q (w 0x25bc5538de30ad2 0x1864bd88531816 0x4bc2aa45698936 0x228c4b18710909f) (w 0x1664305884e8e23 0x232e52689e9083a 0x1a5c47fc24b0e25 0x2a1421b8c290e82))) (q (q (w 0x1f52490c94b154e 0x2f941e88b171eb2 0x262655f8aa71402 0x29f4667821b1131) (w 0x2624110892100da 0x21ec4b1814f0002 0x1f6c37c88a311ea 0x19846ee85d309e6)) (q (w 0x2a9c4bd88850c3a 0x25e45788bf712de 0x20240ea87710f26 0x184c2e9864e80db) (w 0x21ee3ed8a4c829f 0x25e45788dcf0442 0x186c43d49218f26 0x202403689f11242)))))))) (q (q (q (q (q (q (q (w 0x397c36e8e2480db 0x193c2e68f6118ba 0x21ee20e897915e2 0x86c07b904113dd) (w 0x166420e8829167a 0x1b443d861b0fb6 0x20240ea877101d2 0x1b63c9897b0e5e)) (q (w 0x16c455f89191455 0x3a43db84f31daa 0x193c4b78dcf00da 0x25e457886531012) (w 0x18743ed8a1b0f26 0x186c3ed88ca8b63 0x1b42d8846310f6 0x1b63c981d50ee2))) (q (q (w 0x273c60589fb1241 0x214c3ed8c930442 0x373c329814f12f6 0x25bc553897915e2) (w 0x34ac60645b18f26 0x88432e866314fa 0x1be436e8c930d02 0x16c4231841d0fb6)) (q (w 0x7543b886531b9e 0x53c036896f1296 0x20243c9897915e2 0x126c6f181688443) (w 0x273c5fb80751816 0x214c3ed8c93149a 0x25e4578814f12f6 0x3d5a2d8c6190c36)))) (q (q (q (w 0x302c30c85691f9e 0x23fa2b4c97b10a6 0x203434b869b12ca 0x241a2b0c52b0ac2) (w 0x1a6a465c4310ac6 0x2594465869711fe 0x1954278856100c2 0x29f478885690bc6)) (q (w 0x86c605865d0cc6 0x20a464989cf0d02 0x214c3ed86f90dba 0x25bc4a5897b110a) (w 0x186c4bc8af1029e 0x1e4c2d884630c32 0x1dc411085b1083a 0x20243c9806d03aa))) (q (q (w 0x26dc3ed901c80c3 0x1a4667414f9012 0x5346f1821b1a56 0x15ac20e88290e82) (w 0x21d44e78a4d0aca 0x24b464f84f3098e 0x1edc7808151124a 0x252c4bd888501d2)) (q (w 0x25e45788dcf0ca6 0x5463c9896f154e 0xefc664875d1c5d 0x54445e89ba8443) (w 0x2a9c4bc8af10c9e 0x53c3ed879312de 0x53e030806d03aa 0x5460a7855f18fd))))) (q (q (q (q (w 0x3dc2b18d590aa9 0x293403a898302d2 0x19043c4855f0b52 0x25e4477897b10a6) (w 0x158630d89cf0f26 0x4ec1bf833705e1 0x1d6c6418e2f01ee 0x1b7441486810436)) (q (w 0x27a43058561083a 0x1dc43db87db0df2 0x186c3c9897b0e5e 0x1b4030814f02a2) (w 0x18640481ef03aa 0x1e3a036c41d1ebd 0x1b1450d414f90f6 0x7543b8814e82a3))) (q (q (w 0x53e03089ed02a2 0x7ec4f18e7113b1 0x27b435d86c5029e 0x18435888090ee2) (w 0x286a0a7c1d50df2 0x1b14305812f00da 0x7540a7806113da 0x2744612878e80db)) (q (w 0x53e0368809136e 0x41624a82df0209 0xbc64df89d9149a 0x25a44e4810513c5) (w 0xbc420e86810cc6 0x240436286bb0d62 0x1844048771029e 0x75437c87db00da)))) (q (q (q (w 0x16a41108b10820b 0x9020a7c7890abe 0x38bc09c813b0782 0x20a4340875b1906) (w 0x414305814f083a 0x75432087710df2 0x1b603680610d62 0x1b143318e4b1499)) (q (w 0x1f6c37c89f512d2 0x1b430d86b10ee2 0x1862af81d500c2 0x1c42036c3d50fa9) (w 0x33a41c141058a52 0x32b44518ed11256 0x25bc55f897b119e 0x25e45788dcf193e))) (q (q (w 0x193c6e78c3b0f26 0x25e45788c9f0ca6 0x7bc3c9896f157e 0x3a43db8d0b1432) (w 0x1b94249414f8fde 0x286c20e85990132 0x36520eac65309e2 0x23a4627889f059e)) (q (w 0x11d400a84168443 0x235c7ab42f188f6 0x18740a743c185e2 0x42c07d880c829f) (w 0x194c236856a892b 0x350a2b0cbf71eae 0x373c2b584c70ba6 0x2fb22b1c6530c9e)))))) (q (q (q (q (q (w 0x1ec2b18f5709f2 0x200c40088210ac2 0x1d1a03dc01101f2 0x107424640f98d22) (w 0x14ac65f448d8dca 0x15ac008803d00f6 0x1ee0b481650ace 0x8ae19d822b0ced)) (q (w 0x123a19dcb530945 0x264747841d0bfa 0x366a27cca050b32 0x75403045618d1a) (w 0x25e457885610336 0x26ec0a786b90f1e 0x14c4599419b8fb6 0x114422484a3001e))) (q (q (w 0x124c2488f610832 0x194c32784f10b9a 0x321c30d85990132 0x1843b88a251456) (w 0x2c443ed814f0d62 0x1e3c4bc8af10336 0x11ac082856483ab 0x186c16f86531b9e)) (q (w 0x289427c8a2b1436 0x2a9c55f8af103aa 0x1843c7896f12f2 0x2c443ed814f0d62) (w 0x56c55941058336 0x10741b64105820a 0x1ae46cd8a1b0472 0x4140a780610d1a)))) (q (q (q (w 0xd5409a834c8337 0x26ec51281bd190e 0x66c082814f00c2 0x214c578807a829f) (w 0x38444bd8979154e 0x1edc30e814b0f1e 0xc94030825f01d2 0x28d2030c105029e)) (q (w 0x28b203dca370d66 0x2022082ca350d7e 0x28b2030c06103de 0x26fa0a7ca370d72) (w 0x404a0cdc9c90d72 0x10dc40b406180c2 0x7562cc884e837b 0x389216fcde311b9))) (q (q (w 0x134244434d8266 0x18bc462436d8926 0x41c66f44f99436 0x158e0358cf88ac3) (w 0x3c822b4c01b08f1 0x3c547ce45a98a56 0x83c7e645b1886e 0x182e14184928bfb)) (q (w 0xfa232ec14b17d5 0x36c41f4677879e 0x197603a865c8d23 0x16c2388c061144d) (w 0x24c42d8caa71296 0x2ebc329806300d6 0xf2c590475d886e 0x113436c86aa8fab))))) (q (q (q (q (w 0x20866cf8d3e902f 0x260a427c9730f19 0x1aec481487583d2 0x232e4b98da890f7) (w 0x15d247fc71718d9 0x32c007474f8e9e 0x240e08781648197 0x241e2f2839d1761)) (q (w 0x127428787210561 0x1bbc6d447218536 0x1f5c2ec883e9233 0x154a2ecc80311ea) (w 0x20721a6c555069a 0x1ee45b089391ab6 0x364c2648b548faf 0x24861018652907f))) (q (q (w 0x24963538bcf0d49 0x23bc0b48d7508f5 0x24b64bd897910a6 0x1be03781f111a9) (w 0x7c60f381e51349 0x18d42c484470ae9 0x6e401480ac92e7 0x1d8435740298376)) (q (w 0x128a357c7850aea 0x624251498989b6 0x1d3e3a4874e8313 0x18fa4dbc00902ad) (w 0x170e2bb857b0b86 0x26e620e86e50d09 0x27460b4801102c9 0x80417783951101)))) (q (q (q (w 0x37cc68e888a9103 0x5ac01c8d2693df 0x38e24f8cda502ca 0x2f7a4fac7510eca) (w 0x126a4fdc23f189a 0x5464b4a018ba2 0x5ac2a685470072 0xf434d4a1782ca)) (q (w 0x2a4e78581690076 0x2ace3bc813b1bd9 0x2c5e50f80e91439 0x1a1a599c0031461) (w 0x24643424b498d92 0xcdc198821b0e7e 0x18452849198722 0xe4477e4b5381d2))) (q (q (w 0x163c72480ca96ab 0x32e22687851cda 0x2f3e22088e31115 0x1f42598c6f91661) (w 0xfa5f2c79f1596 0x12cc2f7403f895a 0x2fb671c842c97d7 0x2c82602c6051cad)) (q (w 0x149c2a34c0d899e 0x2dd2612c103181f 0x72c6d54b6d96da 0x30cc2a34c298c96) (w 0x313e310864a9877 0x3022565cacb1af9 0x1e3c4b88ae31552 0x317e30185549813))))))) (q (q (q (q (q (q (w 0x2aca40bc785102d 0xec0b34ab38c06 0x31fe2ea87c498db 0x320e07e810d1015) (w 0x154a648c5851b69 0x165c2a94c938ef2 0x328639f85b4993f 0x390a62fc59518bd)) (q (w 0x18cc7214cab8c6a 0x32e609985589963 0x3a661c1351bb1 0x3ec4004cc980fa) (w 0x197c7f48d8a9003 0x232455487c8999f 0x1b5422480d299af 0x38e433e8db499d7))) (q (q (w 0xc6233ec76d0686 0x1d1460343199552 0xcd645583350e7e 0x2cec55487991f59) (w 0xf0e10183c28f33 0x151218ccb3b0631 0x22ae5718a9515c2 0x166c3b58bed1d95)) (q (w 0x1ac03185b095c3 0x2d7e03f8b5e8b63 0x1952508c77d1421 0x23fa5f6c4f70bc2) (w 0x3c5c2ac4c0788a6 0x33e620e8e2499eb 0x83406b84e10199 0x138667c8e2a819b)))) (q (q (q (w 0x324267ccd3f0925 0x32462978033005e 0x2a0a67ec1dd1305 0x2ae42bd85bd09c6) (w 0x15d2271c7850a5e 0x342e3c286a509d2 0x1b1c421c8431af5 0x1e142298c1c9a3f)) (q (w 0x17fc2fa84a2983b 0x348e32f8d229a4f 0x2d320d9c7790365 0xcda694c2af0552) (w 0x65269ac107073a 0x14cc0d941958b82 0x5341ef82f68367 0x223c40a880b112e))) (q (q (w 0xf7e1f883eb058a 0x3e4a50ac6031429 0x132427f4d3b8d8a 0xb26a1c6550c9e) (w 0x3cec327402d856e 0x6dc1bc81be9a8f 0xde62538416836f 0x7de1cb81f707e1)) (q (w 0x2d226abc6331d11 0x24625a4c7690cc6 0x25ec4b8872f1552 0x35662c888189233) (w 0x356e1a7830d0511 0x32e26bac44d202d 0x17ec2ab4cb9883e 0x317e0978c5e9af3))))) (q (q (q (q (w 0x1de429981290aad 0xa9c15283369b17 0xbc077800e9b27 0x155c0138c1e9b2b) (w 0x180c62f8dcd030a 0x7ac71d4c1f8416 0x2c840c38b269b33 0x32cc27b84f31146)) (q (w 0x24ec68e8df30caa 0x21444298aa9119a 0x1f02426c5dd109a 0x23d47dd87a10f0e) (w 0x25542ee84f709e6 0xfba3c3caa915c6 0x24ec4678df31a32 0x34740c387870caa))) (q (q (w 0x2f6a3c3c5dd1552 0x1e1c49986551966 0xce40a4880b101a 0x21346698cb71a42) (w 0x36223c3c5dd0402 0x223a426c5dd023a 0x128430749559a9a 0x186c6b14b27893a)) (q (w 0x348625b84a297b7 0x17342f289d30aad 0x108c71f49d38a76 0x2f617180bc9ac7) (w 0x2c72067c4e7019d 0x2409f42e38b22 0x2e9e0f38ba6963b 0x23e26d9c1c7187d)))) (q (q (q (w 0x73c6be48f98bba 0xc8407a41cf9bea 0x15e42e2876681eb 0x1d9a077c0eb01de) (w 0x15642df84e301e6 0x1dd429780ef0aae 0x301a077c6630f0a 0x1bec2f440f38f0a)) (q (w 0x117a2e2ca8309c7 0x3dd2603cd9f1cd2 0x13b405e4db7909e 0x1ac0318802817b) (w 0x370e3ba842c89db 0x15542ab84b5090e 0x14bc2c38574890f 0x37563cf85b4896b))) (q (q (w 0x188c1e88ad70ca1 0x2b5e4298f7c8ca3 0x269a61dcb631875 0x188c60a49a78c46) (w 0x37663c9897915e2 0x36b26efc01b1775 0x188c7814dad8c46 0x37de0478db89bdb)) (q (w 0x3ca702c49d1d35 0x19cc3e940f38d8e 0x1f3c26884748ce7 0x247a707c61f09e6) (w 0x3146be4e118402 0xda45548abf0f82 0x30fc61a897112de 0x2c2062c79f0f16)))))) (q (q (q (q (q (w 0x24d476140b18576 0x24d622c8e228577 0x1232584c8031611 0x31ba246c0870896) (w 0x4cc7ed4c6f8266 0x38663c285788267 0x2e767238b9d1c69 0x312155c2ab0cf5)) (q (w 0x188c66c467b83ea 0x3362711c5cd19b3 0x19ea717c97915e2 0x25e4578864f0402) (w 0x38d62f2867b8f16 0x172a58ec00d1639 0x128a076c55301da 0xfba71dc6330c6a))) (q (q (w 0x1dac64f4e3f854e 0xfc41e68f86993f 0x391e1008d451f1a 0x16147018b9d1ad1) (w 0x83c32d4d698a5e 0x241e3cf89069c07 0x20fa400c10b1001 0x186c62c483f898e)) (q (w 0x270c08389dc98b3 0x40ac1688be89c93 0x18945318a8d0ce6 0x7ec6fc4a638f3e) (w 0x127426d8b7e97d3 0x35fc17e8d51053e 0x1ba4504816d0ec6 0xa7e3be83571422)))) (q (q (q (w 0x15ac2b287410491 0x1192124c94b154e 0x5a417781450292 0x25ec467885307e2) (w 0x1b140f38e5312fa 0x136e0a28f5088cb 0x28461e683c9100d 0x376a29cc53916f1)) (q (w 0x33cc7294b798eee 0x1a225bfc0750d8a 0x109e3bb823f084e 0x1a263ba8a830d01) (w 0x15642a985fb1639 0x1c0c5a44cf38a62 0x1b243318a830d12 0x14942ea86688e07))) (q (q (w 0x13542d68ba08cd3 0xfa43e987d10592 0x25bc55f897b119e 0x2f5c3cf8da90966) (w 0x2d264b88aa90722 0x2c826a8c2f503ed 0xfac3e482c50956 0x376e6f98d1d07e2)) (q (w 0x3bc205bc369016d 0x127c31e4df9820e 0x3c1c5984e4b893a 0x1a9a728c6f90bd2) (w 0xcfc70d89670ada 0x198c3bb82390062 0x2b4a1aac6d306aa 0x30d43e183710966))))) (q (q (q (q (w 0x1e7c3e285ad0f3e 0x25c4554897b119e 0x13543c6896f157e 0x37fa1b8cbe5187e) (w 0x1744720456d8eea 0x259e6e7864f0ca6 0x1e7439d8e3d0fb1 0xfa415487c28fb3)) (q (w 0x103423a43e9872a 0x103645184cb0dea 0xfc7ba84ab1dc5 0x25e447789711552) (w 0x7244014ad38f16 0x14ac590840d0996 0x35f42b585650a52 0x22444458c2312b2))) (q (q (w 0x72655f8aa7111e 0x103654682d11af9 0x281216dc2db04b5 0x1dfc6ac45658d9a) (w 0x2c963bc8b24940b 0x3172550c7791541 0x4f44fd4c5d8eea 0x2c162c98b0493f7)) (q (w 0x32c247fc6c711fd 0x16246ba4cb18a6a 0x342e2298d0a9ab3 0x2b820dec6bd0379) (w 0x12746754ae1826a 0x22ae20488aa99d7 0x16c21a6c7750699 0x77c04f45b180ea)))) (q (q (q (w 0x77e59d8922813f 0x1192328c1ef0ca1 0x1acc549446580ea 0x292c35c8a7a9247) (w 0x29ec3598a749527 0x286c35c8a2494f7 0x37fe0748a289aeb 0x99c18c86ef1ce9)) (q (w 0xe4455484030a86 0x3bbc23b8d5a9c37 0x11de3318b790472 0x28626adc7e51455) (w 0x377c2a34e3d8ff2 0x18bc4114ddf8a8a 0x138e20d84e29c83 0x3f6434684631c81))) (q (q (w 0x2afc81089710f3e 0x148c3c7896f154e 0x3e3c1578a629caf 0x2afc8108e572052) (w 0x25c44b78aa9154e 0x1a342918dff0f1e 0x3e3c6c88cec94c7 0x148c24b85d52052)) (q (w 0x1e3c4b88aa915c6 0x1a9c16b8924892f 0x298c6ad42d78e72 0x2afc8108dde924b) (w 0x298e7ec8ae3154e 0xc6c50c843104c1 0x289435d89ed0ff2 0x3a400189bb1452))))))))) (q (q (q (q (q (q (q (q (w 0x3e42130c9250a46 0x1e3c4b78aa70c5e 0x25c2130ca2b04c2 0x1f94130431b97fa) (w 0x211e4238d7c84c3 0x2892407c395101d 0x19bc67649258d76 0xc2ea8f8f092e)) (q (w 0x1e3c4b88aa915c6 0x40847ec8e4097fb 0x141c2774ced8f3e 0x126624c87468a0f) (w 0x1ddc16982390885 0x1eac50d44438cc6 0x3dd475f86f48f57 0x40c3d685d912b2))) (q (q (w 0xe82081c79f022e 0x175470b849901ca 0x148c5ab854708ce 0xc35f8fd915c6) (w 0x126c312867281cb 0x321c00143a192ca 0xc9a24cc26108cf 0x1e3c4b78aa70a46)) (q (w 0x293424b8cec864f 0x2a9c55f8327092f 0x148c3c7897112de 0x199c34682610fca) (w 0x148c24b43278932 0x1264333868d0fca 0x25bc55f8aa704c2 0x25c22ecc78f12e2)))) (q (q (q (w 0x2a9c810879f01ca 0x148c3c7896f157e 0x39420583a081cb 0x2afc55390210d1a) (w 0x1e7c7ec852312de 0x1764193878f12e2 0xa421d0c7e51456 0xd5434180270e4a)) (q (w 0x1ddc16982390886 0x26ec5018b370cc6 0x14ec07281030f56 0x199c34686b101d2) (w 0x408400186c51552 0x148c4b78abf154e 0x1e3c4b8879f1fb2 0x1eac23b8a0285a7))) (q (q (w 0x1a3435880e50206 0x40840018aa90cce 0x148c4b78abf154e 0x1e3c4b8879f1fb2) (w 0xe841938d5b05a6 0x2afc24b82610932 0x1e3c4b8896f154e 0x1a3413087e50a46)) (q (w 0x3a451484990cce 0x39613080031aea 0x3cc459841b0945 0x1aec4f941039ab2) (w 0x16b43e2426194aa 0x3a452942d38f42 0x13dc7ea432794be 0xe86152867486ab))))) (q (q (q (q (w 0x28e451780e51461 0x192c6138bc48887 0x2b1223bcc3f1afa 0x4c41b74497873a) (w 0x16b60938e628933 0x8fc11c847f05ad 0x226433187850d4a 0xb5e3bb86c70bd2)) (q (w 0x25da23fc1e71301 0x133c80f45d987a2 0x67c0d08c34899f 0x132c2648d7c8343) (w 0x18961c88b4c8997 0xb2e16582d10d39 0xde623d837908f1 0x3412352c6031c29))) (q (q (w 0x17d46f54725980a 0x11746bd47ab8a62 0x1aa402982e488bb 0x384a029c6c704b2) (w 0x36624c0c5310bea 0x122a4f9c3d1169e 0x9476f4ac59a7e 0x2d3e3bc813518de)) (q (w 0x23d25abc6211145 0x179c6774bc58c42 0x2bec0b54c058baa 0x335c1f84afb82ca) (w 0x31be17783950de6 0x3e6266bc12f0309 0x2aa454a86f31f02 0x30d40cc80c499db)))) (q (q (q (w 0x2d2c2e885bb0c9e 0x31630d897915e2 0x11ea0ccc61b0819 0x257c44f84ed15fa) (w 0x379a2ddc71312ba 0x80466a46d58daa 0x1bc42f38fa88e27 0x257e0a5856a92bb)) (q (w 0x2f1a57ec6211641 0x2d2e1e881ef0c46 0x2fe40514cd58f3e 0x38940128b948147) (w 0x344468a4b958ec2 0x51c49984d1173e 0x193c5778385079e 0x31bc5ed8bc715aa))) (q (q (w 0x186c3cf82011aa6 0x36048108c1098df 0x2aa45538abf17f2 0x24ec4998931119e) (w 0x20c44ce493b8f3e 0x194a418cc111642 0x3602134c61b04d2 0x13ae1ca82ef09d6)) (q (w 0x20d65fc88350331 0x231c4668af118b1 0x87e10f8880918f 0x9aa440c5dd1f45) (w 0x20d400f801904a2 0x443e820115f6 0x13cc2198bae84a3 0x2d2a466c83104d7)))))) (q (q (q (q (q (w 0x14a45774d118bba 0xe5461346138c26 0x1bd47c74d15870a 0x19ca6bdc9590936) (w 0x1dd444c4d9192c6 0xede36283b69bbf 0x306a054c0a90611 0x177466c43099b02)) (q (w 0x37ae3cf8d109bcf 0x3d72703c5e51c0d 0x32cc6a2884d15fa 0x361467f4afd83de) (w 0x3d7457e87130c42 0x2bc46f9884d1966 0x25e44678ae31552 0x2bf63c7897b12e2))) (q (q (w 0x5ac0b481490815 0x32dc24d88f509da 0x385e27986528817 0xb0c1648fe50f81) (w 0xf346678c750dea 0x255c6a28df31642 0x36342054e419146 0x242a205ccb306aa)) (q (w 0x17345eb490b8256 0x376e6ed86549caf 0x2aa44bd88cf1c81 0x1e4c4b7894b12e2) (w 0xb0c164869c9c83 0x252c1658c750d3b 0x1f6272dc79312de 0x274421f4e5d878e)))) (q (q (q (w 0x36fc61b8f26887f 0x192c25587c0986f 0x16a421f4e638bc2 0x18740f48a9d0296) (w 0x102e0f4840a887f 0x220e00a801d1105 0x167a732c5d11741 0x198c3a587b301ba)) (q (w 0x1c40f28d328f67 0x1c962c487249a67 0x373c32982a71fcd 0x269c6748b5919a2) (w 0x233c55f8af11da2 0x31d44bd896f12f2 0x26224d3c3d103de 0x12b460044b98972))) (q (q (w 0x2d660308a289313 0x30066588cab0945 0x32ae33186c716f1 0x10b2658c5df14b1) (w 0x1dac2ab855b0b2e 0x156e1008b4c885b 0x208a734c1551269 0x1cf45da4823a042)) (q (w 0x24cc571839d17aa 0x151a5dac5dd0caa 0x4e45604bd58bba 0x39c658b8a288273) (w 0x23e273ec53b162d 0x2db469a48f98c36 0x18e40c88b2896db 0x12bc6c741918f5e))))) (q (q (q (q (w 0x1efc5c785549b1f 0x18e47444b8f8b9a 0x17ac5b84e7f8f06 0x17fc58a4b71873a) (w 0x3a062ce8135162b 0x27c2742c44b0911 0x38244874d4f9a9e 0x54c7134e8b8ef2)) (q (w 0x26417d4e278242 0xe742f28ca09d1b 0x10fc5b74497892e 0x194c6e784c7007a) (w 0x2a9c30e8df1153a 0x5a44bc8af112de 0x7a44bd885313a2 0x2dbe7108df8898f))) (q (q (w 0x125e3c78b2b092d 0x1c12427c84f1f31 0x112480b44c18982 0x32860878bee9657) (w 0x1bbc6f8c4031ce9 0x39d614d87049c43 0x19a258ac5931629 0x193c73184770382)) (q (w 0x1e7c3118c3f2056 0x25e4578896f157e 0x25c45548f75055e 0x2d2748c5dd0f16) (w 0x38bc3c740b58bca 0x3a4e3ba8d609c5f 0x3e64156c2ad066d 0x398c23b4e958736)))) (q (q (q (w 0x3145548abf15e2 0xe2c4b8896f12f2 0x1e7c61a878b073e 0x1b8c61a40c58bca) (w 0x17944ed438b987e 0x8c00744778bba 0x29765a98a5c8dc7 0x37274dc5e11f3d)) (q (w 0x287a06ec6630ed2 0x116455f8e9d9dd2 0xc84197800f114e 0x14c40c587670626) (w 0x159410d82770f66 0x1c5c50e86830d12 0x5b450787070e46 0x28ac5148a210722))) (q (q (w 0x1f843f587f30b3e 0x23c45018a1901ba 0x1da43be835706ba 0x37661886c90cc6) (w 0x374618815b1745 0xd7c3508a188317 0x30c4510818b1376 0x62e3f98a291406)) (q (w 0xd042ab85310d11 0x3aec34185cd143a 0x1c1c39187171aa6 0x1e7c30d816d0402) (w 0x1f843f98a2b1442 0xc941a98b8b1432 0x198c3b48a1f0316 0x62e5148c310d92))))))) (q (q (q (q (q (q (w 0xc8622c88431269 0x128c54181b30e05 0xc84685800f01de 0x198c36480dd0a5e) (w 0x32445ef40ef8efa 0x3be364866301de 0x1fcc391816d1441 0x27b2190c6c90cc6)) (q (w 0x2e2a1a9ca190f0e 0x28ac51083531f36 0x1fd43f087f31432 0x2ce450d80ef143a) (w 0x3746188a290316 0x131425140dd8fd6 0xb8c4cb8e9c81df 0x283c1c889bb1d7a))) (q (q (w 0x1a0c20182391406 0x1fd43918a19122a 0x28a43b4869f1456 0x1ee40b687070fd6) (w 0x26ea0c5c6c90cc6 0x62c50e42e3941e 0x280c1898e6a8317 0x86c11c87b30ada)) (q (w 0x1a0c344872f0a9e 0x1c5c391899d122a 0x1da43be8a2b1dd2 0x5b438387eb1452) (w 0x287c36486630f72 0x286406e818b0b0a 0x3eca0c5c7e10fea 0x3e6c50c43138216)))) (q (q (q (w 0x12c45158a0306a7 0x1fd43dc87eb1452 0x1fd43c38a1886bb 0x16144dd8a1b143a) (w 0x28a406e85910b1a 0x62c4f687b90fd6 0x3ba4356891486bf 0x5b4383881d0642)) (q (w 0x28a436486630f72 0x287c50e85230fd6 0x186c6a9432186be 0x26ec100869f1456) (w 0x37450c83210b36 0x198c3dc816d0e0e 0xc861af8a1f0d92 0x1fd4190879f05b9))) (q (q (w 0x126a16ec7eb1452 0x13cc65f88a304a2 0x2864100865302d6 0xa8401b831d1c6e) (w 0x1c645bc845d1796 0x2e9457885a90e2e 0x266c4678853110a 0x3ba430d899d1332)) (q (w 0x287c03a84b11456 0x161409d89bb1436 0x28744ea859b0b2e 0x17742f285d10bc2) (w 0x3743be868d05ba 0x5b438387eb1452 0x27b436486630f72 0x3761ae83250316))))) (q (q (q (q (w 0x36a20b6c381153d 0xb3450f418b8e7e 0x9466108591143a 0x325419e80f7171d) (w 0x2242166c225152a 0x62c19842dd872a 0x89459d84248317 0xc842e687988643)) (q (w 0xed46b28a288643 0xba44b3435d86fe 0x7bc6a283f105de 0x17747f9435f8c3a) (w 0x22bc59f88ad1292 0x109600b8a02876b 0x32222ecbcb037d 0x1112258c5230c36))) (q (q (w 0x359c03288ed11c6 0x3245e189130c3e 0x1024361895d0a8a 0x1962ee84b10f3e) (w 0x287c50280171375 0xe441da832e802f 0x148c00b8a03044a 0x32651186c30e8a)) (q (w 0x280c00b861b1835 0x2afc4c787c50722 0x1944868b3f09e6 0x28644a380c90a8a) (w 0x1b3c346879f0fea 0x10243dc85dd0d86 0x207406e8a23143a 0x1fd41a98a2a80cb)))) (q (q (q (w 0x280a064c7b90fc2 0x24ec1344353802e 0x13ac55785d11062 0x1e7c30d8c6f106a) (w 0x3bd2134ca190402 0x9a41dac9bb1716 0xd4c3fa87e11456 0x288c3dc86cf0192)) (q (w 0x2332064c06501ba 0x1b0c30d8835155e 0x1d4100881d09d6 0x1fd42948a19076a) (w 0x288c3dc86cf06a6 0x32439e806501ba 0x9ac08583bc84d3 0x1b0c1f18aaf0872))) (q (q (w 0x14a430d81e900ea 0x1d143dc881d0a56 0x37451180c90e7a 0x2e8c504426b84d2) (w 0x1b3c0ad826b143e 0x9a4192806504be 0x264472b8b5a84d7 0x22b4397812f1292)) (q (w 0xe445be8fad13aa 0x281c3f08a191456 0x9a4112826b1376 0x1dac06487450e7a) (w 0x1b3c3be86c300ca 0x19606e8a230f72 0x944258846b17a5 0x280c5028819143e)))))) (q (q (q (q (q (w 0x308450e85dd1f36 0x1df44dd881d0cf2 0x37451187b90d9e 0x259a064c06513da) (w 0xf3c1e587a315fe 0x3aaa128c39110de 0x202c24d8fd7118e 0x94408580fb101a)) (q (w 0x186c21c879f155e 0xe441008bdb0ba2 0x3ba44208ba084a3 0x261c4c78abf15e2) (w 0x174412882931b02 0x287c30d8bdb155e 0xe445078a1d1412 0x3992128c79f0402))) (q (q (w 0x66462c864f155e 0x2afc3cf861b1dd2 0x9a64c78af1130e 0x287c5048de71439) (w 0x8044c78af104d2 0x2e1c4c94269903a 0xd1c39580f716be 0x3d4c22c87630d52)) (q (w 0x2a2c591800f04ae 0x10243e2837f18f2 0x1edc5048a1d0bba 0x280c3b6879f0402) (w 0x2864134881d04a2 0x1944f680c90fea 0x1b3c3dc80dd1446 0x1c6414f42698d1a)))) (q (q (q (w 0x275409d83ff0536 0x287c2d2861b17d2 0x280c3b682bd04d2 0x1a3440e879f04a2) (w 0x288c3db86410d9e 0x1944f6846301ba 0x28643dc80c902b6 0x2fa44ea40c98fea)) (q (w 0x280a134c12704a3 0x286406483570d42 0x1ee403289ed0fea 0x27b400b836280cb) (w 0x5cc251883904fe 0x34fc36a8d3d0832 0x16343fa87b901ba 0x237c3be86cf126e))) (q (q (w 0x280a00bca1f1436 0x32047cd8b91196a 0x14ec68680170b7a 0x1e7c3fa8a190f72) (w 0x286c50f87e11456 0x13c4328401780ca 0x1774226849f01a6 0x33ac31f40c9943a)) (q (w 0x1b3c06e80c91a7e 0x1fd450c87b90c82 0x287c2c687e11456 0x5e00b80651436) (w 0x205c69f827f1a79 0x1e6c3b085351086 0x5c2bb874f0aea 0x1df450f858d089a))))) (q (q (q (q (w 0x5e0328a1b0d9e 0x2f4c25184191439 0x124c24884310892 0x263c81083088193) (w 0x243459f8aa7157e 0x1e7c2ee85230a8a 0x12c16d41738c36 0x1c5c41c84ef04fe)) (q (w 0x287449b84190946 0x1a34244840302e6 0x32406e8a230efa 0x5c3f08a2b1a7e) (w 0x19450d87f51432 0x2bba135c6cf0f72 0x14cc6fb85cd1202 0x15642aa8b7b0a42))) (q (q (w 0x9a4007429f8c36 0x28743b5829f0046 0x11242418bd30946 0x3241358431009a) (w 0x1e7c3fa8a190d9e 0x5c3f08a2b0c36 0x19450d8d3f0f72 0x51c0a689ea84d3)) (q (w 0x80456a84111d76 0x17742918bd302e6 0x165c2d08a1d1376 0x186c3fa8a191436) (w 0x2a9c55f8822828f 0x34c2788fa11262 0x2f4c0b98431081e 0x288c50e85dd0a46)))) (q (q (q (w 0x1aa20b9c61b1436 0x21c12b84910e52 0x4ec097845106c6 0x4e42d6842d001e) (w 0x127c3fa80dd0bf6 0x1df436789370ed6 0x4e612885311436 0x9a42d5849f02e6)) (q (w 0x28ac3cf861b028e 0x288c367868d0fc2 0x1943fa8a1901ba 0x2862134c0170f72) (w 0x18443dc87f50272 0x28ac3cf859704d2 0x4e60328a1b0fc2 0x9ec12d8e750e71))) (q (q (w 0x20e4064804b04fe 0x4e431e8d3f0e2e 0x165c3f08a2b1c96 0x1b3c06e877d126e) (w 0x286c3db87b90c82 0x157c03287f51432 0x18f2064c269002e 0x190406e87e119d6)) (q (w 0x51c40e41398f72 0x1a3469f8139028f 0x19450d80dd1446 0x9a400b855f0f72) (w 0x1a340a341398192 0x1ee403280dd1446 0x5cc5154147802e 0x16ac24f81470fc2)))))))) (q (q (q (q (q (q (q (w 0x286400b80c90272 0x37434680650fea 0x5e3ff87b90d9e 0x19660d84330391) (w 0x2e7a064cb351c01 0x283c21240dd89a2 0x3a42ae8a288273 0xc7c094834a828f)) (q (w 0x5f44858cc882e7 0x9a66e88a028393 0x1242135c0c91a81 0x9ee24786a909be) (w 0x280a13fcaa904cd 0x2bc4761429f9d16 0xb6e2988d78857b 0x3af2184cbbd1b51))) (q (q (w 0xd4e2ee8c9906fe 0x9ee024805504f5 0xd5e6a087651bad 0x28a21b1c5131c05) (w 0x177c6a743b59cfa 0x1fd451643bd83ea 0xffe4498aea87c7 0x6761cd819d0f85)) (q (w 0x124a208c6030b59 0x10b620e87ab0a06 0x143c20d860b0461 0x2a9c55f88468873) (w 0xece1d98a02888b 0x25ca005c00b136d 0x280a241c77f0a5e 0x18746c344b19ed6)))) (q (q (q (w 0x30f226fc5e503c6 0x4bc5bd44eb8bbe 0x1e3c0a584c68a07 0x1e3c4b78aa70b52) (w 0x144e6478a02898f 0x14ae2ee8e911869 0x132c2a7c6691641 0x398c15783d50382)) (q (w 0x2a342da864f0c96 0x2aa42ee879f1eea 0x33444bc8af112e2 0x188c3c7896f157e) (w 0x15763688e668383 0x39ea2b2cb031405 0x136c7054591888e 0x169631189a68b43))) (q (q (w 0x922263c61d098d 0x10741a645a9886e 0x1314220434d8b32 0x18f65598a028c17) (w 0x17a2328c13b1405 0x19a63ba86f91506 0x385a309c5d10c25 0x4b450146198c32)) (q (w 0x1a261c88804825b 0x1a7e2508639180d 0x2ec218fc31f1405 0x672350c7a10ba2) (w 0x4ec22e419d8e8a 0x7ec39f8af28277 0x171222ec38f1722 0xd4450145c58eea))))) (q (q (q (q (w 0x7cc0838a0c86a3 0x36a415282968d5b 0xa5e1c68d2907e2 0xa3a361c15511bd) (w 0x280a364c28b0682 0x8cc50143bb8776 0x1b3e5518a028467 0x280a1a2c3451405)) (q (w 0xd1c50143498692 0xe9e1d38a02868f 0x280a1d8c3b11405 0xd2c5014135826a) (w 0xd0e1a18a028697 0x280a09fc325027d 0x4845014137826e 0x4a60948a028243))) (q (q (w 0x280a098c1311405 0xd04501413d827a 0x1b563b98a028683 0x280a381c7791405) (w 0xd3c50147238eee 0x8de11b8a02869f 0x280a18ec31d1405 0x8e450143ab8756)) (q (w 0x8f611e8a028473 0xd9211fc23f1405 0xc941204365864a 0xefe1df8a028483) (w 0x280a394cacf1405 0x2f2c501472b96ce 0x1dae40c8a028ed3 0x280a3b6cc471405)))) (q (q (q (w 0x251450147739416 0xeb61d68a028eef 0x280a3bccc4b1405 0x322c501477d989a) (w 0x1e8e63e8a028f0f 0x280a3d9c96d1405 0x336c501480599ba 0x205e6a58a02901b)) (q (w 0x280a40ccac31405 0x35fc501482396e6 0x20d672f8a029063 0x280a421ce291405) (w 0x384c501486f9c12 0x22b67308a02914f 0x280a463cedd1405 0xc9471248cd9d32))) (q (q (w 0xc061808a0291c7 0x280a476cb2f1405 0xd6450148d991b2 0x23c67988a0286b3) (w 0x280a0bac1751405 0x371c501490b9e6a 0x244e6e08a02921b 0x280a0a0c3250281)) (q (w 0x3ec4501493b9b7a 0x209e4138a02928b 0x280a42ac8551405 0xc9412242fb85f6) (w 0x8161028a02848b 0x280a131c2631405 0x494501433f867e 0x251e5918a02824b)))))) (q (q (q (q (q (w 0x280a234c4691405 0x2a84501483d907a 0x1f7e19287de9293 0x2c424aec9fb1405) (w 0xc9438f496d864a 0xdbe1b78a028e3f 0x280a4c3ca051405 0x2b84501498f9986)) (q (w 0x269e6c58a029327 0x280a0dbc325036d 0x19f450149b79926 0x6ce0d98a028cfb) (w 0x280a4f5cb251405 0x2de45014427884e 0x28161928cf293f7 0x280a503c3251639))) (q (q (w 0xb5c50149819302 0x282e1928b9485af 0x280a24cc4991405 0x5cc5014a0f969e) (w 0x138619284e082e7 0x280a545ce271405 0x3a045014a9f9d1a 0xd761ae8a029543)) (q (w 0x280a551ccab1405 0xd5c501435386a6 0x2ace6638a0286af 0x280a192c3250699) (w 0x1b24501413b8276 0x15243a28abc869b 0x5600a80130d93 0x280e26584cf08f5)))) (q (q (q (w 0x25c408b85f1066d 0xcda08bc97b0e5e 0x1c46fc45f1843a 0x23f608588fc80e3) (w 0x1d9e3d8831d0ecd 0xd2a3d8c5891a71 0x64a1d5c31d0756 0x165460f4ac38b82)) (q (w 0x2b863c18bd0959f 0x2dd216ec38505b9 0x2ad2555c5e51556 0x160c6654aeb9c2a) (w 0x2aa40c54af38a5e 0x1e3c513418b9676 0xe3c083818b12e2 0x2c0e6f48a2295ff))) (q (q (w 0x2892459c8b31449 0x2c462978589183a 0x22ce58888b30945 0x22cc20c8d591449) (w 0x1fee3fd8de09167 0x1bac4f64b1d889e 0x77474b8e3c9647 0x1acc51589d51376)) (q (w 0x2cbe7b08b80964b 0x1d2458e8aeb1629 0x143420c852f160a 0x2c944db4b398b12) (w 0x2c745978b030fca 0x10642978b050e92 0x22cc58a85890a1a 0x14bc64f8a271672))))) (q (q (q (q (w 0x3b4251450d8832 0x1d4c700871f0afa 0x143429785890e92 0x2c4016834481db) (w 0x13c1b3873501a2 0x1d642bb89950102 0x1624600844f114a 0x15ea016c7f90a2e)) (q (w 0x30040ab8d571a0a 0x15f40c440b18b12 0x85a0c4c44f0b12 0x145c32d87f9005a) (w 0x14bc2a98e010a1a 0x3c0c485730b12 0x1d243bf8e01027e 0x143429785890162))) (q (q (w 0x18cc0768e88805b 0x269c075857d0946 0xb42868589001a 0x3c0aa8188801b) (w 0xb62868f610246 0x1c9c2e585070945 0x145c32d8491035a 0x6242b98049009e)) (q (w 0x14342978589089e 0x3c3a9802d001a 0x3409385891c2a 0x3409380b1005a) (w 0x36286852f005a 0x1d24600892f0aa9 0x1434297800d0aae 0x3c42e5402d8b12)))) (q (q (q (w 0xb425186331d12 0x155c3a4874b12e6 0x14bc2c4850d001a 0x1e344088970801b) (w 0x28a4083839d005b 0x289c6cd89d51376 0x3b63cf8f708163 0x17d42518483144d)) (q (w 0x348a093c00d0bfe 0x62620181730436 0x28644678c8107d5 0xdfc3e287f91322) (w 0x28a43cf81dd0312 0x288c6cd89d51376 0x173405881271456 0x2bcc24186030c02))) (q (q (w 0x15647708153183a 0x162468286350e9e 0x17d4251857d01d6 0x2894297800d0bfe) (w 0x17d42518589183a 0x2c6297800d0bfe 0x154424588a50dc5 0xf545e7887a81d7)) (q (w 0x1e7c5f28c2d07a6 0x275451489ed0cbe 0x118c5158a271446 0x1244ca84910d62) (w 0x17342af8157006e 0x2c400686030c02 0x2bcc26287f30a2e 0x1624223857d1ce6))))))) (q (q (q (q (q (w 0x2b0400740499622 0x111c3a7852f01d6 0x141c027815681d7 0x15f405880490e0e) (w 0x3aa024c4470c6a 0x162431a804908aa 0x349c28b80b1001a 0xaa41d0400d801a)) (q (w 0xafc21380ae8093 0x1df410482110762 0x23c210836f006a 0xd61a8823f1276) (w 0xe743c6831912e1 0x9b41548f98809f 0x23d2057c21d0736 0x42c0ae88031b9e))) (q (q (w 0x34145d484a28163 0x49e0f18bf481d7 0x22aa0abc21d1e71 0x5762048a9519ee) (w 0x106c37d86dd0d01 0x163c0aa817c8313 0x22fc4ac41ad810a 0x90210bc6f70746)) (q (w 0x24546da802f0572 0x9b63aa87570c5a 0x1a1215cc4b30de9 0x33e215fc6e50472) (w 0x386c75e43678dba 0xe862ee86890722 0x39e45fc83930fa9 0x16943c7439383f6)))) (q (q (q (w 0xec618f83468747 0xae2213c12d0309 0xa5445b8fd3044a 0x25c4554897b0e5e) (w 0x11562f285b48573 0x250a241c12f18d5 0x141e7478df70b32 0xc92286c4b70c1d)) (q (w 0x12dc43343258dba 0x15f629885070ae7 0x172e1ce85e51021 0xc922e9c5d31625) (w 0x12e424743258afa 0x10743ba86e515ce 0x37dc29887610b32 0xc9619285071d1e))) (q (q (w 0x141c19285731069 0x187457a43258a62 0x279453f85cb03c6 0x36e424944b994d6) (w 0x32e4747800e8a0f 0x15ce3ba8599064a 0x37c1b087370489 0x1e6c3eb8a1881bf)) (q (w 0x1db43fa80df04da 0x12dc25185f90906 0x1dd465c85070a0a 0x1641928c5d1d1e) (w 0x1b742cc8085091e 0x3dc25c40df883a 0x17e422780df143e 0x15cc04284a3091e))))) (q (q (q (q (w 0x173471584830eda 0x145c62e84b709e2 0x32e436e85070a0a 0x3a3c2cc8775064a) (w 0x9f46c440df883a 0x17342418a21048b 0x141c28d851709e2 0x317474787751972)) (q (w 0x10742cc86dd064a 0x7fc6c440df81be 0x2732136c9b51342 0x2b9a192c9b116de) (w 0xd8620e87750e5a 0x26e414186e1144d 0x2dbc4e242838e5a 0x3622241c9df1356))) (q (q (w 0xc9406f849718ae 0x120c136805d01be 0x26c1b087550506 0x14c42fc8e2b0046) (w 0x145c28d85050946 0x122402e84f1096e 0x1b7406f841d091e 0x172c4ea409b8b9a)) (q (w 0x3dc3c789711452 0x138c30785311c56 0x157c0308b2708c2 0x9b6320809b0eea) (w 0x1e3c4bc8af11c45 0x5aa141c0df136a 0x25ec4298d89170a 0x1f9c4f443258f1e)))) (q (q (w 0x1e3c48c89d70506 0x1b7420e860713ce 0xa0e77080f71ce6 0xd8607b85cb1b41) (w 0x39cc20e8ccd0675 0xc960fa83248677 0xa0c1b0833b139a 0x37c20e8ee101ee)) (w 0x270a141c5cd0dba 0xa0c72489dd064a 0x1b7406f841d04da 0x26d8b9a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,2089024),(3,220453289377796),(5,10201784453),(6,123709488275657),(10,841892317138354110433968857093),(11,2040039),(15,11806488233050628382752),(16,6247705145132758223095811149037572),(20,544755279439118145865691381904),(21,125355601207437),(22,37783396443447942229434388),(24,604184865318429938479321612437),(26,567041827403423752361128009780),(31,12101532537847171063878),(32,1711436585125773363),(36,13134550210374361554989),(39,37783396443447941759533085),(40,13825794191),(41,71939609694261269792940167),(45,72241213829253783685759111),(48,139102516093015),(50,169917530377047059266768872554211765282637287006277461991085162540),(54,1720444884026638383),(55,36573843150773393440276497),(56,10330505473189151449105),(59,761165517469425716),(60,8322285632),(61,8486529200182671515712),(64,8560262138234951311495),(74,64987179116064012466552977),(77,4645219034023450142663188883226677),(79,703177750485909449380766842897),(80,544992185599828041),(81,53174799220548119434362350888550662169),(82,129661980063560699528552469),(84,7674624745370176069774),(87,7708048548278898633409100779954214),(88,479133691420899604187727744184777600811014),(90,572025878662840349),(91,32945590051500394952376348),(94,16040190086),(95,66498484090639526938181777),(96,1843324),(97,5111771402567281864138860839272596),(98,21104030033898921098614673870168686621),(99,99135754568056224505602065),(100,73752444949314405359919237),(101,574474001627545014367587459225),(102,62569032400989367489888392),(103,62871780468309880617443461),(105,574473094970082798742581878982),(110,4095636590562067726380),(111,125908377215129),(114,123703179010133),(116,16979255381),(117,70125741290960360201330824),(118,945824578020953225473837973548),(119,14631403599),(121,127008962699471),(122,7748474768760792842387),(124,126035018200335265584177202),(127,1144037465621504206),(128,1015904),(129,1040457423105220809),(130,8412616123098266935360),(136,1071983720276877513),(139,1697903792789823493),(142,14021056788617746849869),(144,84122639949876),(146,671110020616060956),(147,1585336894333091869),(148,117107988783156),(150,86321931657268),(152,84122639835188),(153,8117540287059971874949),(154,117108257234996),(155,86321663090740),(156,564538440425052069116923682841),(157,66498779175494311507755060),(158,117107988668468),(159,5756068780064155664437),(160,954848892909838389),(163,1531277205459083284),(167,8486403099393105141824),(168,109959283810345),(171,89464532510094128935411720),(174,1032479775533247784055673954340),(176,812120100794327292644304298005),(182,11363577191111498047513),(185,9002970478055991173172),(186,8265100717856723771444),(195,1819489987478298665),(196,1099004218328064201),(197,126035128867268016761905172),(200,631415919036265033522105000068),(202,121508518387858),(204,14093884498192760496175),(205,8486403077402872586264),(206,114859316620756205881958445),(208,38388007003775635416129557),(210,11806335077677747380245),(212,4021840617514677665836),(213,56494218272293882079840806851290644484),(214,7933005263191407755399),(217,972894630654926900),(219,5111711971772292256281481385705525),(222,99135717629532080812924953),(224,572025880273756245),(228,534838459797035636284502196369),(231,14093884498194371297303),(232,13134568225872583925796),(233,4021840617514879008812),(234,8117526769666905841817),(239,69288118900976797830923147639467089926),(248,105562780213273),(251,11806479192864883712017),(258,1112492474402766900),(267,307042075775552169938994429980),(271,2535558721303479567159450054754309),(272,7261414630130764430353781572075593),(277,7221231096757792477544315527307269),(280,125907840344228),(281,95119098552372),(283,92919806599220),(284,125905424130100),(286,125905692565556),(287,125905155432500),(288,774711505958502453),(290,5756032735870685249616),(292,1022627332334852472087108960296),(295,2140029502325107515398),(296,5755947168027521040449),(302,126455716831366),(304,8486457129394494054484),(305,6789185535630768283700),(306,10920940888539839766533),(307,14020088505352482988085),(308,7969880755082259111988),(309,4949472509238775234883043886080148),(310,38053634326720103568507680051543416885),(317,574474001738252496559116836999),(318,85771571437601),(319,15385147566806989807669),(331,7708108024104677745792057365340192),(332,8154032904259731464224),(334,17047216301),(335,534855084593248318369779728436),(337,1035953272043544681),(341,107598382910851808959635501),(342,11363685274753373151252),(344,1071984268623061157),(345,15790975927630359339028),(348,113954688291365544941494313),(349,4464580493531580801041),(350,1932097572764721169),(351,8707894637619649519668),(357,13208337187766832455727),(358,69290390808163368288322619704068186153),(361,1711436584253612092),(362,9076843046387410395302),(363,71939794170730649237487668),(364,12986944727637813633041),(365,9002997515050206601364),(366,1842040971433844782),(367,1463717709329129476),(369,5608373201693143736373),(373,1819489987679658030),(376,6653432566578965862614287772098630),(377,572010483352510493),(381,8449514115398290702388),(383,12953534641),(384,968391031362986036),(385,106389051217816168939388937),(387,7822068058931142991945),(388,7708197100478522779962657584095268),(393,27203708975707365537128454),(396,15385147558008749203492),(397,13909408032113662918716),(398,12550823988),(399,12013690932),(400,8458299659199629899992081759641641),(401,1878069772278399068),(403,1139536064413335652),(405,940944446718610369150523506732),(410,37782326446705681499455508),(412,10330505466592283009046),(413,9335083944373386911945),(414,126034501659974902867107860),(415,611612505554079163135789662260),(416,101715899752500),(417,846777896022474804),(418,9002857885867223318580),(419,9002857885867223187508),(420,9002839868169239298100),(421,9002857882567748780084),(422,70124191552762044386181172),(423,106115288604724),(424,106115288473652),(425,8458220404439972827368554343465012),(426,12986944723789791436832),(427,40546078795684046355127917255985233972),(428,9187523500929902125108),(430,58337644237676205054525472),(431,7140200499893041555766133372977193),(433,68010268698602297154052241),(434,1116998273120665653),(435,8449590689238487695496),(437,7424248318090267605799171332358214),(438,8560262142083443753095),(439,7121289979352054923316),(440,314474553374930043264500744252),(441,13134550211474074664996),(442,15100510272),(443,130870721258093759498174490),(444,6653432566578965862610439078215684),(445,89464237222577360865640473),(449,1819489987679600669),(453,32071357797481422888436804758060908636),(457,53171695937603870008635611007513075741),(460,1819487788119474205),(464,1032512118910716586802417246261),(465,69827109331009),(466,1261055728781828116),(467,106115557187636),(468,106115557081245),(469,9002853371271070253108),(470,139100905914420),(471,76473561164703735578198173),(472,9002857885865209913396),(473,106115556941876),(474,14362312789),(475,99136381680793537099407385),(476,139100905013276),(477,103915459944500),(478,7140250064340636100039190461489172),(479,139100905775156),(480,446467747392697617418281968272941722968134),(481,11806353092076122742801),(491,58337681405931764137042065),(492,12886466733),(495,3568500362472524113080327141714204949563457540),(497,136902620020800),(499,17113776192),(500,114859759342613973703311405),(502,115464222261428487545389103),(507,886453928013460645695354896390),(510,7969862718693315870856),(511,30226466282644251840389124),(515,107599010100150317097787465),(517,12987768889119206875161),(518,1720444885033271343),(520,9003024536647970824339),(521,11953981098307493601284),(530,8412152194057900466201),(531,65288783381671362859958324),(534,70126147159862928817594504),(540,70126147119324484051869865),(543,846835615479039309905115316249),(545,9150598488138068787264),(546,1022576860456655824562393112658),(554,4612235524108890636317),(555,9076838540037728886919),(557,14757823148216879308818),(558,37782510824075525559132180),(562,36572699560744258008981508),(563,1026930674324136021),(564,574473397053909698367259484212),(568,85770296369245),(569,1139538264443338916),(571,954848891298914397),(575,572023677492101145),(579,544758907139085357161963921540),(582,69218862422775455957721223),(586,1842001386330562566),(587,4612231007312170688537),(588,7121289979352054800436),(589,224306412503116),(600,65289853418943271457202228),(602,9076798001594171441305),(608,1135037413527888044),(611,4612231007314452742169),(613,1720444885033164879),(614,3320765255821773955076),(615,1720444885033148487),(617,846840451219166216171825692679),(619,68629144009654251201440942259461283910),(620,1121514519011074232),(621,218254736023556),(623,563016480385064989),(624,4706086069875033720002935811768373),(625,1099005318041018569),(629,544988887534706717),(630,1787969185918369801),(636,7379269653163863105558),(638,85772108210197),(641,7969952819276588228761),(644,123709689569425),(646,9298167940976811319452),(649,9002857885867223064628),(661,4686036011203081019477),(662,25389360799404313821626372),(668,74357940935342691024519315),(671,10219933115482406223945),(679,69288544814247616271266619933816356890),(682,990910679573102740),(685,4464548950739721256985),(686,1071983719337238694),(688,36573843204818238504640534),(689,99135754586070623149301765),(690,833201118925619224),(692,99135754459968181027012613),(694,75566940564456010818404530),(699,999917878962077846),(712,65289927291497307480203399),(719,74357498236005666696560809),(720,14647975831560052219908),(722,1697926886628008001),(723,314473343563590142557753122836),(724,1022627332334852472087108984872),(726,9003002018649833971859),(727,9335043411426850447508),(728,1022569908321504767206523871241),(729,574473699433001609407595872390),(730,563017031751532604),(731,8412417925680926089244),(732,8560262138234951237713),(733,446471402992809861226161458272917132615698),(737,628947897159993720095716720790),(738,8523427206229543993549),(740,63477776521383864298703544457057632288),(745,29319882571365127322697757),(747,1013398437112283152),(748,4686022485558174384160),(756,1099008066954502340),(759,29017651170518961356374044),(760,11363464594522804396052),(761,1062977069368344687),(766,68010268698602296885616785),(771,139103053717710),(773,12028209428465325760518),(774,139103053660317),(777,4612122917624860950560),(780,12986944724889437282336),(786,4612230989719984799776),(787,970653193497980338455290642438),(798,1013428127953821748),(806,16979329088),(808,117108525670452),(811,68010231787082155549687944),(812,831925025839625061987854589985),(814,10330568534579856252953),(816,1585320401323089985),(820,9335092958719668560078),(821,114861087508177387602190381),(822,7261914758208941001885892850778119),(825,115465919361883271307444302),(827,11806488200064943915055),(828,2039872),(829,2576175541247426891920736891863065),(830,41376947705097637403051866470678167604),(834,1062977070777794724),(837,1071984270166614182),(840,25388475337674377253666820),(846,13208337187766832341039),(847,77078097834465200302645448),(848,4612122919274396745760),(849,7084252354570109820981),(850,8302007727800288780421),(852,1071984270166769830),(854,96725429056282854917644313),(855,71939609662750368669941926),(865,8523364153085175996551),(868,841892317138421679822616076308),(869,1040457422299799716),(871,9002880400565415911476),(874,16980549684),(875,37782363340203724858834988),(895,30226134187202777844858884),(897,16443416628),(903,2089084),(904,139104865656919),(905,106390084249001693230407705),(911,5756068781163868618805),(912,76775349870719781553152165),(913,16443547700),(914,557140121105158536195325821085),(916,8117540287063797211188),(917,7969862720892540354612),(919,3547445),(931,1878068121400131634),(942,141574580437472461531079393268393857777689),(947,77078097897519442973646900),(948,103915527053364),(949,9187586561773535436852),(953,968391031027605556),(955,9002839868169843277876),(956,1022420481855488052),(957,4021840609816753848364),(958,1022418281489924148),(963,66498890031595289398247476),(970,1026930671908069381),(971,8486529217774857560160),(972,126035128835757662777286697),(977,963868736682508340),(978,881506399096678753204311326725),(980,11363433064927097757716),(981,1031448024424554697),(982,1842018980395655174),(984,70126220946838673564442760),(985,8449437541009076674612),(986,9297861653862831333392),(988,2039904),(990,6247705145133200958469876819853316),(995,140203236565158),(1004,7261734061884462672133291944763462),(1007,1139494274447351833),(1009,9187586561773334364313),(1012,29319882602901317951209476),(1016,14094852773211485511702),(1021,4990007617582904262690735348285575),(1022,213856219611140),(1023,2039932),(1024,1769943792292634630),(1025,218254266122244),(1026,8117535783463230349364),(1027,213858904293420),(1028,2072640),(1029,222652312633348),(1030,4624934147632914851794180778467380),(1031,11806479192864682352657),(1032,15385147558008749203476),(1033,1139529467276009619),(1034,216057927548972),(1035,8412688192242478899252),(1036,7969952822025367101492),(1037,1711498158918287452),(1038,2039934),(1039,139101174472756),(1040,9408812373322910736582),(1041,117107988676660),(1042,10330613552982870097937),(1043,68916889154713392757547060),(1044,1139536613296603300),(1045,1711436584051941421),(1046,106113342079004),(1047,1015872),(1048,7859141735599918260276),(1049,136902151184436),(1051,1950091627557322772),(1052,127007486189734),(1053,60755311558116503454924933),(1054,8560320698774203703348),(1055,108211478896886720404004943),(1056,115465402853049207104331808),(1057,8449478083852492767284),(1058,125355600846953),(1059,7748727257969816233773376708730962),(1060,3350805),(1061,70126147164368727669645445),(1062,940937193163787259717503000608),(1063,4686036011203349512252),(1064,3514649),(1065,3547417),(1066,8449478078354129362996),(1067,1148555359436914878),(1068,3318043),(1069,3350811),(1071,3514653),(1072,1720444884026376251),(1073,8486529178192438960152),(1074,3547423),(1077,3219749),(1078,3252517),(1079,73751743860435316169031732),(1081,3350821),(1082,4464548955136492511252),(1084,2072696),(1085,4464607518428148318249),(1086,3350823),(1087,36573843403009610880655385),(1088,12544348973408069525572),(1089,4464580478135330742277),(1090,3547433),(1091,8264843959344669401113),(1092,7748506940007999354957400151801950),(1093,217707194990636),(1094,12581143382363686453321),(1095,222105241501740),(1096,224854020571180),(1097,213861052039244),(1100,1099008066954502308),(1101,108312969494662),(1102,3350833),(1103,216060075294796),(1104,10330361346455935041543),(1105,222657145061452),(1106,999917878961578119),(1107,8302025742199402209332),(1108,9408812373322977427551),(1109,126034354072506568654004260),(1110,968358592548855860),(1112,89464347903039054343880711),(1114,13134545706772720951337),(1115,1387177408666705956),(1116,8523368653936024666308),(1117,7933059319581075726472),(1118,188022595969049),(1120,13134550210374026240036),(1121,89464348029139843910148101),(1122,4464575988282216226838),(1123,9335065929424986906676),(1125,13909408048607880814645),(1126,7859141735599247138868),(1127,3547457),(1128,75264118773201901591314632),(1130,4464580457792821952520),(1131,3252549),(1132,66498779337646440899985460),(1133,3318085),(1135,1040449725718405270),(1137,70126147096801535897665589),(1138,3318087),(1139,27204041017111690512547879),(1140,13208364209366677250121),(1141,3689691127350883926025),(1142,990910129816936500),(1143,3514697),(1144,41210611658986026152495473032978137140),(1145,10330505479785952739345),(1146,217709342736460),(1147,9335151509363718848605),(1148,38388006895679902000087060),(1149,1387141674538803220),(1150,11363433067675876794373),(1151,1108012517295775942),(1152,702645111263600673),(1153,10330559516384881221654),(1154,3318097),(1155,38388006895683748143300637),(1156,3318109),(1157,65289927187891973176582196),(1158,65288783381669163299807284),(1159,9002984003701568995476),(1160,11806479192864883712025),(1161,455599717853449878307902922804),(1163,29319919527918515347783700),(1164,933476915768205935775851126804),(1165,85767611654165),(1166,1026930677478531177),(1167,4464580475937112850464),(1168,12986944728737795022865),(1169,7261795921103104352266216754323463),(1170,126451958226985),(1171,1035953269896061033),(1172,8486511172590022500448),(1173,4686017987456105054240),(1174,513186687580872898765867060572174262935560),(1175,959377234770149510),(1178,8523368657784918950023),(1179,9187586561773334503608),(1180,1134992872366907445),(1182,1026930674324283433),(1183,762589200042650530362150666244),(1184,762589200042650530363560067078),(1186,455599717853449881056681992244),(1187,9002857885865813893172),(1188,7859182273494391136308),(1189,3383655),(1190,314474552969101674194794111049),(1191,11363487112520941248532),(1193,1031448024021803144),(1194,38386973868998525884678188),(1197,8486258962214796730392),(1198,8560320691626237272116),(1199,1540282755446259737),(1200,1031448023216103557),(1203,7139717694815128776633433838682144),(1204,9371981909726180876393),(1205,4464580473187864035348),(1206,139098422173749),(1210,9335065929974743187604),(1211,38387896201692564689485856),(1214,4464580475937247166496),(1215,4612230989720588623897),(1216,1013430326977044532),(1217,4464440851152645595156),(1218,4686017987456105152544),(1219,1121523864993734708),(1220,1711436586065436741),(1221,959350843269857414),(1223,7859159753297231028276),(1225,616563056195096252046170423348),(1235,990910679572701236),(1238,14905261979071758606377),(1243,8117540287063797563444),(1256,1261025489527685125),(1257,4949442797771027083831316274978868),(1269,959370087072161844),(1271,980563370873363775201135149088),(1272,6896712542192339286123809593303060),(1273,4686017987456104996881),(1274,972894631259168916),(1276,139102448779348),(1277,1044961022799355956),(1278,74960817064825511073480744),(1279,15975119076206586167301),(1280,15053106167432971141196),(1281,945885326617274931470811078664),(1282,604180935829842289423585173557),(1283,702645114753835061),(1284,1121523864994226360),(1285,4706086068968265568331063597539381),(1286,96725429056282854917668884),(1287,65289853400911828973822004),(1288,213859374194732),(1289,9150274193224595308596),(1290,8449622212786611527828),(1291,6896712539471997906047565113270292),(1326,1139533865389334624),(1329,4650267541467818351725430821579025311679004744),(1340,14094852773213029195801),(1341,9298194966416557285481),(1345,1031444175731146949),(1346,12618036868861838114889),(1347,864760955564384281),(1348,1711471770773463132),(1349,64987179224159199817785396),(1350,1720444885033271358),(1351,1540282755446382614),(1352,1878069770868924493),(1353,9298194951023394496617),(1354,3416421),(1355,28412966809682178847457288),(1356,3800466176181677662233),(1357,108313439240333),(1358,1540284404713701401),(1359,8449514115398290841652),(1360,8301994212603360124980),(1361,127008962355252),(1362,9408879927867479834831),(1363,3383639),(1364,3416445),(1365,314474552489441279634735104029),(1366,37783433354953239219109920),(1367,37783433323428041827393568),(1368,66498963579883003948712076),(1369,73752592536779443454320692),(1370,959353042293014660),(1371,8449599696438547423365),(1372,8523395679932774531204),(1373,12618144960200697258009),(1374,11363577184513824161817),(1375,3383679),(1377,121508518396059),(1378,8043753304171084284040),(1379,13208364209916567396422),(1380,36573843402994766265679897),(1381,4686036011203483730014),(1382,572023678968537113),(1383,73752776990693435192320148),(1384,574473094970082794893887996036),(1385,38388007003775638369280070),(1386,29319919527919614859411478),(1387,15975272221136589758489),(1388,1724931989905735712),(1389,977365238222061640),(1390,3449141),(1391,977365238222078024),(1392,9408839394920943370390),(1393,3416405),(1394,6003850765038186999912136263647236),(1396,106115288473640),(1397,66498890031621679220957318),(1398,101709120864280),(1399,29319919527919614859722784),(1400,3514721),(1401,1148536116775346377),(1403,8523368657784919367830),(1404,3449173),(1405,123622995624112820179902484),(1406,2535600811265811574429807150366745),(1407,74958012988549933660610585),(1408,240188780772708476631948460052),(1411,10330568516987066195975),(1412,58488607920744742241404834963081183236),(1413,75566055071188231870718099),(1414,8449622213886123122823),(1415,119307279958088),(1419,16980295892),(1420,7379386762146062336052),(1421,84122639433780),(1423,2891897),(1424,3320765255823988736044),(1425,15638011944),(1427,1135030266232430748),(1428,968384434159108228),(1429,8523409190731120189636),(1430,2531449),(1432,139103724937380),(1433,7896071221203576725568),(1434,121510330744989),(1435,101715093651496),(1438,9335083944373252595860),(1439,3514709),(1440,7969952819276588228755),(1441,628947897159993720095984803990),(1442,9297843613625530097688),(1443,8560158546095726952584),(1444,113945944534679554819080245),(1445,572024229395660865),(1446,544971293066657824),(1448,4464580475937247068192),(1449,1139533859148005463),(1450,4612230989719984816164),(1451,1824011181775077452),(1452,117106310848599),(1454,2361444477154198085648),(1456,136901614051380),(1457,22885113960),(1458,118207768879236),(1460,7416460413525734768776),(1461,1139528917520195737),(1462,38388006895661207014055961),(1464,11400650854581838192669),(1466,14020097521897922011165),(1467,124825649627337670324174870),(1469,7969952819276588228756),(1471,4464440867097980248089),(1473,117108257235078),(1476,572025878662783005),(1477,136901613223960),(1478,7121289990348647751840),(1481,65288783381671362859958405),(1483,74357940935341591244529842),(1484,8560262140434176311432),(1485,8560262144832491298952),(1486,9187478466036428349572),(1487,4095636594410358423596),(1488,4095636601008770613294),(1490,3449175),(1491,1441221704109391897),(1493,9408947493957323702462),(1494,257520848017045989606123896840),(1495,257520848090832965900962103304),(1496,37783433305411993916112928),(1497,31131979875570177766735876),(1498,37782510914157413711216669),(1499,1855551774141546556),(1500,1878051627853185044),(1501,30226466255621554296102916),(1503,1711471770639220844),(1504,12618144956902162448454),(1506,1783478785128742988),(1507,38387896215219308503482400),(1508,14647106647829904506884),(1510,1724914395572043808),(1514,12544348973407935283220),(1515,1711437685778513980),(1516,16712114228),(1517,38388006895682650913603616),(1518,38386973855493775927328800),(1519,8560320698775009263749),(1520,140204578291884),(1521,1261090910939324424),(1522,4686036011203483729982),(1523,12544240884268099321929),(1524,4612235510914549817373),(1525,32946770778245046251143196),(1526,12987070831176427577376),(1527,13909259409475521249300),(1528,136901614182452),(1529,1531305793096949828),(1531,12986944719391476154397),(1532,11806488200064071442464),(1533,1265564827779727392),(1534,4612231004015917965384),(1535,125357748035653),(1537,12618144956902162473030),(1538,37782474056700813969571856),(1540,4612231013362102345748),(1541,10330361346456203501573),(1542,28715308972093318854197292),(1543,1531274456545263635),(1544,7748194933777994114737284432904236),(1545,1607853794636169276),(1546,12986944728738130296861),(1547,12987070831177568067609),(1548,85768417288277),(1549,945824577910268267328631742508),(1553,38386900045993434027507756),(1554,1531274456545533971),(1555,38387490413869084560539692),(1556,106389936706580898820784191),(1557,8560302678878136598664),(1559,36573843403010710727557149),(1561,4612231011163079073852),(1562,4686036011203080978492),(1563,4464575984433589985302),(1564,10330415394599735599109),(1565,37783396443447943907213332),(1567,4686036011203080994878),(1568,864776896872185889),(1569,1035937873579024425),(1570,9076843046387410083975),(1572,139654956302432),(1575,1585320401323032655),(1576,1040457422433992870),(1577,544988887400505409),(1578,14020097521897116762141),(1579,5756068777312087449624),(1581,14362534021),(1583,1013427027301343385),(1584,8301827554674377588872),(1585,13208413748962578186278),(1586,222657480679500),(1587,9335151509363249086587),(1588,8523409190730717003911),(1590,10330352335408188260359),(1592,1720444885033402430),(1593,1720444885033214017),(1594,544971293200875552),(1595,572023677492002848),(1596,138548934615101),(1597,139098422247448),(1599,14020088513048997437500),(1600,17046183999),(1601,1824004580007124998),(1602,9371972920119112179817),(1603,125357748330601),(1604,8412670170691841892436),(1606,513186355233304162831088211282757472034886),(1610,126035128867289459990429732),(1611,3136320334185749331972),(1613,29319956358351318570876972),(1614,9076766473646993752159),(1616,13909259409475521249305),(1617,1585320401323122720),(1618,106113676836880),(1619,38388006895683750760792096),(1620,4464580466589988864008),(1622,12987079838376621506589),(1623,12987079838376621940768),(1624,9298113844446847803421),(1625,1585320401255964704),(1627,1261054627055607827),(1628,73752444949314405024342149),(1629,37479061866046405432672284),(1630,4686036011203081019454),(1631,25389360799403214108672004),(1632,1026918033095172228),(1634,1720444882952659003),(1638,1139528917520589001),(1639,886461786031288140784654999584),(1640,210015244501051),(1641,14647975849153043628057),(1642,572025878663102529),(1643,65289853400915678606860424),(1644,1585336894333091865),(1647,4464580457792821968916),(1648,1711436584052031547),(1649,1711436584052023325),(1650,70125667490469417988456581),(1651,1720444884831576111),(1652,1720444882952527919),(1654,126035202730826948493983789),(1655,3542180230654153293840),(1656,38387453479834795660148768),(1658,604185167070210948325499510932),(1661,2361444477154332344336),(1662,4464440851152444268564),(1663,3320778767723590647824),(1664,8523395679932775022793),(1665,123709890871453),(1666,981902929958609095),(1667,25390246441303524050518020),(1668,25390246441303524251942918),(1670,1040453574143418569),(1671,13208337187768711176199),(1672,4686036011752366972993),(1673,1022576255403432186992226877477),(1674,314474553005990651594350796861),(1675,609133602644441523648273203334),(1676,217707664891948),(1677,15385147564608570695757),(1678,1711436584052072507),(1679,74357461333510320827990167),(1680,121510666313934),(1682,2089056),(1683,123709890928846),(1684,544995482657988640),(1685,886471457437845056170932953120),(1686,113261375807631),(1687,1032288),(1688,544953148775759880),(1689,4464580480332810338321),(1690,11363757328497979400217),(1691,13134568226422474448964),(1693,89464975092337560468619289),(1694,8523368657784785150088),(1695,14631444681),(1696,604183655912936430039030988932),(1697,871611341004838065631303827472),(1698,1441220604597854240),(1699,12987651859851130929184),(1700,8456732736),(1702,1824027674583752780),(1704,11806479192864413949969),(1705,38387896273767753061204000),(1706,11363649248705133256724),(1709,1843326),(1710,1148544913740849353),(1711,13208337187768912502791),(1712,9003002018100078477460),(1713,8449622214436684669076),(1714,4686035998008135876640),(1716,1121518367771648213),(1717,1945608371512672288),(1718,10330604557878713065480),(1719,12987070831177568526368),(1720,12987070831176427241489),(1721,12987070831177568362525),(1722,126457259958377),(1723,138544975421525),(1725,1010273924621870119213886701612),(1726,1720444885033402462),(1728,14020088513049668362285),(1729,7047228262035711819808),(1730,175926222905361),(1731,544988887534764064),(1732,544988887400448032),(1734,1585320400450560032),(1735,4021840607618468773892),(1736,122115601665574090473979982),(1737,1387137825576951828),(1738,98417364869254),(1739,9408902454662783434928),(1740,1441187619047546897),(1741,126459139006569),(1742,1711498158918041660),(1743,1148538315999994054),(1744,3407993),(1745,2793593),(1746,12544240884268098854917),(1747,4464580493531580956704),(1748,14020088513050138124341),(1749,4464580493531446640672),(1750,4686017987458252898333),(1751,12986944728737324933137),(1752,12986944728738130567197),(1753,38388007003775637362319383),(1755,4686036011203349512284),(1757,1148544912062988454),(1759,206716307038281),(1761,9039863975001919627396),(1762,37783396443450693290033181),(1764,65288783381671362860032133),(1765,1035937876733272169),(1766,7969822190145161560199),(1767,1585320401457225760),(1769,309514329740872988338164072470),(1770,572025880273715260),(1772,38387859353258007273406493),(1773,517287690242321588260938783469957032673312),(1774,1585320400987488321),(1775,1062976521022120100),(1776,9076770979996407218326),(1777,1842020078028251140),(1778,6936816844380297962602180143947780),(1780,1031445275377049801),(1781,572025878663045185),(1782,1585336894332993561),(1783,12544240884268099248148),(1784,1062977070776754213),(1785,114859759342597481028755488),(1786,572025880273862718),(1789,4464575992129231691817),(1790,544986138151632964),(1791,8322211925),(1794,139653010940109),(1795,12987070831176628543513),(1798,12544222866020157857817),(1799,7748692595648605558154338106941508),(1800,36573843402994766131363865),(1802,8117540287063193264261),(1803,12986944728737727979552),(1804,8523395679932775022742),(1806,206716307021865),(1807,11363577191111095369757),(1808,1044961014946766885),(1813,8449581680390569533588),(1814,70126220946839223790018693),(1815,572023679639846937),(1816,4612231000717047078932),(1817,9076770979996205965462),(1818,2576175541247426891920734207320089),(1820,9002984002601856114836),(1821,123710025162956),(1822,1843264),(1823,11806208975238846586912),(1824,20771641863224013772063733229627645984),(1825,9076798002144061571207),(1826,1441205211435089968),(1827,6490680587498127771642427137720345),(1830,1441221704109490201),(1831,8560262141533687939208),(1832,76473561142190688398115016),(1833,206716306792489),(1834,1585381974309847132),(1836,8449581680389965119635),(1837,36573843430019113010192416),(1838,7261734061884462370381671483097151),(1841,114860939934234693262360653),(1844,8523368657784918974599),(1846,1040449724912705683),(1847,7563957791726800871560),(1848,14363033724),(1851,70126220906302428560302216),(1855,1148538315999994006),(1857,4464580490782197825604),(1858,70125667467950870096281735),(1859,206716307021897),(1865,8449599695888791928980),(1866,114859316629765052390809620),(1867,38387859353240412939878429),(1869,314474553005990655443782287404),(1871,4686036011203080937537),(1872,9335178535360133562461),(1873,574473094970082794893888102536),(1880,1148545463832068262),(1881,38388006945224996063715360),(1884,886453928013460644046087454726),(1885,38388006954232195318456352),(1886,15385147560759206117436),(1887,14020088513049064284205),(1888,1585320401457250321),(1889,1585320401457192977),(1890,15385147558008279416877),(1894,8154032906459895627836),(1895,4612231011161266962461),(1897,544953148775776276),(1899,1040457422434017446),(1900,1148544913942175945),(1904,1031442526463664276),(1906,27204004159657838140555282),(1907,1035953266741813289),(1908,14093884498193632993367),(1924,13208413752811003355174),(1925,13208413748962577801223),(1926,1837521980522930254),(1928,89464348038143194538647559),(1929,6247229764068414440926157362839558),(1930,12618036865012607426579),(1933,108202919607636519910301769),(1935,4464580494630958309396),(1942,15385147574503101579341),(1943,15717068780756244143063044),(1947,37783396443450691880722449),(1949,139652338819167),(1954,11363649242107862130708),(1957,67103352950413652806238343),(1966,12987070831177568526401),(1968,990909029500002437),(1969,1540300897388216345),(1970,36573843380487762640928788),(1971,963883583378350217),(1974,9076870068535266394247),(1977,10330559516384411435016),(1978,1711437685778645084),(1981,4686017987456105054233),(1984,13134550210374361653293),(1985,31131795439656287464644612),(1991,1711436585126027349),(1993,89464347903039054343864345),(1995,1035941177416278183),(1996,1711437685778645052),(1997,572025878662881333),(2000,12987079838376689066064),(2002,12618036868861838041139),(2003,65289853441461269392728214),(2005,65288783381669163635449991),(2006,11363649245956354228265),(2007,7047228262037322530913),(2010,12839492374438441771036),(2011,14093884496543895789647),(2012,1531292598890307652),(2013,12544348975607361216585),(2014,12618144960200965808201),(2019,1720444884026400827),(2021,99135754491495030840434713),(2025,1711436585125765173),(2027,1819524072808636460),(2031,66498188942734347585355909),(2034,13208422760010325221414),(2036,13208337187768711503919),(2037,4464580493529634553916),(2039,6490611260739975555614857920610321),(2043,102770058298488782395449373),(2052,8560302678878136615108),(2056,1012738319093439253095324467204),(2057,2072672),(2066,14020088496555383365692),(2069,1720444882952626235),(2075,15101075582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34d2141c60114b9 0x1184365821b165a 0x29b44ef89c5164e 0x9b4141809b01be) (w 0x27540f98a18864b 0x396407b805d1a62 0xc944a987f9001e 0x8c5058e2a86c3)) (q (w 0x27a241c41d0122 0x25c4cf81f705da 0x1e3442f88c912b6 0x26f448c82b31022) (w 0x1314595839d0ff2 0x128c4e689b501ee 0x120c00783611cb2 0xc944a987ab0bfe))) (q (q (w 0x1b7406f841d0506 0x288204fc26d0b9a 0x27e136809f001a 0x1a120fbc6231555) (w 0x8c01784930e5a 0xbe77086dd083a 0x3b840178b9d144d 0x8c410d8b6c805f)) (q (w 0x11740e6816284db 0x217451c8851034e 0x34d456e87e7115e 0x7d41368a2b0fc2) (w 0x86c77080f70b9a 0x124c02e860f0462 0x3419d85bd0a1a 0x58e1ce841d0dba)))) (q (q (q (w 0x1e6c39084390481 0x69e11886dd0fc2 0x29fc4f2816314d5 0x124c01281a71396) (w 0x15c4307850d0462 0x113419d802f0b7a 0x37c20e8775001a 0xbe04f809b0dba)) (q (w 0x58e24e84e308c1 0x1ce44c886ef04cd 0x90469a82810e5e 0x13943fc82b11472) (w 0x11842428483164e 0x173436e841d0b66 0x37c4e5802f0136 0x27c53f821b13ca))) (q (q (w 0x8c63c0856c834f 0x38ac5ed8d951456 0x29ac29885bf03ea 0x69c2248d270946) (w 0x58c2e68a7f073a 0x37c4e587750136 0xbc04f8a6113ca 0x298406f89cb0fbe)) (q (w 0x28e20b1c02f013e 0x1bbc59387f915fe 0x20a4342846114fe 0x272c4f281630d96) (w 0x26c36e80df083a 0x2c9a04fc02f013e 0x5c23087f30fd6 0xbe04d802f013e))))) (q (q (q (q (w 0x21c0c489530c1d 0x38ac59e84e10ec2 0xbc0048a07140a 0x1b7406f841d0eea) (w 0x14cc425813e805f 0xbc2a985550ec2 0x1b7406f841d0eea 0x21c72784a2805f)) (q (w 0x14c4471800f0312 0x154c55b85ad0ec2 0xbc36e841d0eea 0x3c282848c8137) (w 0x107429984a311c6 0x1414742409f8dba 0x2ad4715413f8946 0x18242fd813f013e))) (q (q (w 0x107436e802f0136 0x27c2418366813f 0x1074017809b0bf6 0x20f4007402f8dba) (w 0x38ac16d8761027e 0x1b743ba865116f6 0x26e20e802f0366 0x107401781b3001d)) (q (w 0x4fc287836c813f 0x20f43b08818827f 0x107409f809e82c7 0x27e36e802f02c6) (w 0x27144ad8c571b55 0x27dc494806e827f 0x4fc12289df1356 0x26c06f8a2709e2)))) (q (q (q (w 0x173471580f70f56 0x3c331836d0a36 0x26dc0d986dd02c6 0x27c298841d005e) (w 0x1cb41a0868480df 0x1cc41a641898f36 0x13402c806f057e 0x3c1b687550312)) (q (w 0x14c471581b302c6 0x107436e802f013e 0x9f44d5406f8eea 0x35ac49441a783ca) (w 0x69c0b588d510a6 0x209209fc4f1027e 0x29ac4d781a717f6 0x21c09f89fd1396))) (q (q (w 0x624037848f00ba 0x37c3ba87550cc6 0x38ac07b87ab0136 0x13c429889b70b9a) (w 0x27c007836d0a36 0x1b7401781b302c6 0x1cb4340406f883a 0x58c007836d00de)) (q (w 0x10743ba802f0366 0x14c4251402f8dba 0xbc2c98a2080df 0x27e12c82d48137) (w 0x1a1209fc7551755 0x28a20b1caa91b3a 0x287c4dd8061098e 0x26c2c180df08c6)))))) (q (q (q (q (q (w 0x16943c9409b805e 0x165c04d8a268313 0x1c7439c402f805e 0x2bec58384948137) (w 0x90645e843e834f 0x2482122c23d0695 0x13d417b425989f6 0x284416288951642)) (q (w 0xfac6e786a11a8a 0x9b66ee82970c4a 0xa0630e839103de 0xa0e30a85d10c9d) (w 0x2fa158c62319a1 0x173409342bf8c12 0x31cc1e88bcc85db 0x11e023824e864b))) (q (q (w 0x368219dc38111f5 0x86c36443418742 0x43c34086830806 0xd8671f897c869b) (w 0x6a43bd84d51f8d 0x18a4318849a86cf 0x339c1618fe486db 0x10e60f78e40883b)) (q (w 0x10e221fc73f1d89 0x102a22ec6170c42 0x25ec4bc885315e2 0x129c0868bba88c3) (w 0x285a241c5450a8e 0xd2a242c54d094e 0x19c418c448d97e6 0x17741c882671d7a)))) (q (q (q (w 0xabc15542679552 0x1cf45b88e1e8557 0xacc59f854b0e8a 0x12e636288b08567) (w 0x27b435884691911 0xd0a234ca3f0d8a 0x25ea270c34f046e 0x64a271ce5315ae)) (q (w 0x235c17841939cfe 0x135a178c8f519de 0x2a9c26587090c56 0x8c48744d7957e) (w 0x271c35f89be8047 0x141e3d08c7e89cb 0x326a298c5dd18a5 0x3cba2a5c9671b1a))) (q (q (w 0x11f423a8011007a 0x11f62ee8c088023 0x2d1a2a9cd771439 0x32c44f3435b86b6) (w 0x306450e457188ee 0x296c0748a648ae7 0x28a47ba8a2a81d3 0x7e60fc8bb48afb)) (q (w 0x1e3c39e832312e1 0x39450f43239bfa 0x16ce51085ad943a 0xaca18dc31b0f1d) (w 0x2cc0eb42b3822a 0x21944ce45bf8c62 0x25ec4678dda8b97 0x25e457889711552))))) (q (q (q (q (w 0xe9c56188ac8beb 0x1c0c437800f0766 0x4d41a8877311da 0x81440f860e8bff) (w 0x1344528de10b7a 0x37340c08fa7042a 0x161c09a835102aa 0x16f647687730976)) (q (w 0x30d2300c29113d9 0xecc1a146178d8a 0x1b5440f83468c43 0x1d343b183468c5b) (w 0x19c618689ec8c6b 0x310a340c23913d9 0x2882344c93d18a2 0x283c2ff46a18ff2))) (q (q (w 0xecc1b746c986a2 0x17fc21546cb825a 0x226434386fb004e 0x1c8c3318785188a) (w 0x10ae358893d1886 0xd2236ace6d001d 0x1c8c370c121063e 0x21436a8927001e)) (q (w 0x27b41a8842b011e 0xe9c0c989688857 0x21541a381db06ba 0x48418f88ad1216) (w 0x3c2ee872302a6 0x1b2436a8261124e 0x941a8858f010a 0x1c8c1a341938856)))) (q (q (q (w 0x251461a8a2306fe 0x1f9c090831f1456 0x17fc0078553143a 0x27b40a887b706a2) (w 0x3cdc4ea42619436 0x9404486cb1346 0x27b40a88a1b04c2 0x286c4898a2284c3)) (q (w 0x8143b28c9c874f 0x2bc409688550c96 0x36fc79b897913aa 0x2752215c4fb06a2) (w 0x28942158f370766 0x28744d183a718a2 0x12c0268a1b0aa6 0x9840aa85bd00fa))) (q (q (w 0x1edc4f6835102a2 0x30bc4548a2a84c3 0x76c10489d50a56 0x64c0a985371216) (w 0x163c1a8800f143a 0x984042808f0bfe 0x24920c9c6a1143e 0x245c2908c2f126a)) (q (w 0x3c22785770c22 0x3dc09881211636 0x28aa130c58f0302 0x10ae29583a78fce) (w 0xc0401a8a1d108a 0x54c0aa800f0262 0x27542f281e304c2 0xd442c7872b13da))))))) (q (q (q (q (q (q (w 0xd63508a1f0326 0x296a0c9c5bd1439 0x9a42ff4261997a 0x28742c387730326) (w 0x8441838daa8327 0x14ac515426983b6 0x64c0a8842a860f 0x27b43508a1f006a)) (q (w 0x27842ef8126806b 0x1fbc514419394ee 0x276201ac0350857 0x8fc24c45bd824e) (w 0x8dc5948ad0847f 0x264375835b05f6 0xbee1a88a8b0b1e 0x29dc52d8be71499))) (q (q (w 0x30d45b184999866 0xdfc35886df08ee 0x8dc270835b0d96 0x138632081750262) (w 0x309a24ccc350931 0x101434c8ce3073e 0x278453b8a710a4a 0x244c2a3854d1e3e)) (q (w 0x252c4b88aa915c6 0xe2a2ffc78b12de 0x3c24378870b12aa 0x9a47ba8ce3073e) (w 0x296c4ed8a5314aa 0x25bc4a583510bfe 0x11dc3c589711552 0xdc3ca8c9684d3)))) (q (q (q (w 0x15343cf8d1b1f6e 0x2914523800f0a8e 0x4841348b19149a 0x12641bf834301ee) (w 0x25c44b78ae3157e 0x1b4c36f82470f16 0xc341a8835b050e 0x1f9c50f82fb09c2)) (q (w 0x190401a817508ee 0x16f452642698d42 0x28744898192850f 0x1e2c4bc8af1050e) (w 0x8e40c9c47706a2 0x19040ba82fb04d2 0x1a8401a87e7143e 0xa4411c8c8684d3))) (q (q (w 0xc341a882690d62 0xd40ba8a1f05f6 0x5ea134c6a10c82 0x9a4096820916ca) (w 0xbec3f3835109c2 0xd4350864102ea 0x22b2134c42b143e 0x81400785371686)) (q (w 0x5dc0b7817907f2 0x234041864106a2 0x64c2cf82a282df 0x1004119828506fa) (w 0xc34102836f0c6a 0x22b4320817505f6 0x5de1a881210f66 0x5dc0c9835d1909))))) (q (q (q (q (w 0x5bc320817505f6 0x5de1a881210f66 0x130438284c3037d 0xa8c6d584f10e72) (w 0xa14150859f05c2 0x1d243a684010466 0x1b3c1d986cb031e 0xc7c45687b302ee)) (q (w 0xc341a8800f0242 0x234041817505f6 0x287c01a826902de 0x28a435086410fce) (w 0xa8c183826082ef 0x8cc142859f078e 0x63c10286350802 0x22b43d983b30d96))) (q (q (w 0x5dc007827d0242 0xbec18683511452 0x234041864102ea 0x1f9c134816f0126) (w 0x1fbc50f86a1006a 0x11a47d7840082df 0x17741d9820914b6 0x5bc3f78a290ae2)) (q (w 0x287c1a8830d05f6 0x1a84320803502ea 0xec201aca270fce 0x1fd401a416f8242) (w 0x5de1088faa806b 0x153a0c9c143151d 0xf4c0e684d105a2 0x2f6c5578933055e)))) (q (q (q (w 0x2f1c6a98ad515de 0x17740ed8d6f1d66 0x2a0430d879f0a46 0x98630d8c3e839b) (w 0x6560da8195104d 0x9a653384df13c1 0x29442b8827d1b0d 0xac0ca42858f6e)) (q (w 0x16ca015c20906de 0x289a0cac6410abe 0x286c51286bd04c2 0xa1c36382d4850f) (w 0xf6c1218b8d1442 0xbfc20083c7053a 0x252451589ed063a 0x8142af85a302ea))) (q (q (w 0x1fbc51487e70c6a 0xd41b7802506a2 0xb862338a1c8523 0x3c0b78723144e) (w 0xd414884b11b9a 0x5be1b7802506a2 0xa741438d1f0485 0xbfc02b8401078e)) (q (w 0xc743d18c5b1442 0x5d44a48a2b13da 0x5bc0bd81850b46 0x157c3f78a290fea) (w 0xd4431a8205006a 0x17ca02bc7e706de 0x128433f8d530a3e 0x15644fa89d319ea)))))) (q (q (q (q (q (w 0x1edc3b287510186 0xa1452b416f8f3e 0x157c5108f3b02de 0x15c108820903b6) (w 0x28ac18e82ff006a 0x295a0b7c36f0fce 0x316c0b78d4105c2 0xd402b855f02e2)) (q (w 0x27620b8c7650ea2 0x17943da8979057a 0x1edc48e8da70f16 0x14c62180c4850b) (w 0x2ec455683c7016e 0x11c4160879f178e 0x8f400782a100b6 0x3cec5138285047e))) (q (q (w 0x168c0ba89ed1442 0xf7451581710302 0x8240ed855f06a2 0xd43f380570422) (w 0xdbc18e82ff063e 0x1e8c04f82a080a7 0x210c11e86b11b96 0x168c23380030302)) (q (w 0x157c029853b144e 0xd4431a8205006a 0x14e215831d06de 0x29ac52b81cd14e5) (w 0x28a439182e100b7 0x14c316898f068e 0xd43f3805706a2 0x1c0c0ba835680a7)))) (q (q (q (w 0x31146e5409f86a2 0x2740b780030d62 0xd43918843068e 0x8441a88635040a) (w 0x14c012805702f2 0x27c170409d86de 0xdbc0128035013a 0x289c02b805302f2)) (q (w 0x23c2012c7f50856 0x26640ed8ba50326 0x1e7c2af87d3194e 0x1a3c5cf40538bba) (w 0x369c157836909a2 0x2f6c5ee83d500b6 0x10040ed8eb31d76 0x148c2ee8053078e))) (q (q (w 0x210c1868175143a 0xd42af8f3b06a2 0x14e3f387f51442 0x13440018445173d) (w 0xabc168893106d2 0x35bc5ed8bdd144e 0x76c6538eb31d76 0x200a02bc5dd0a46)) (q (w 0x2dc022888b0226 0x36c15782d106d2 0x3aec5ed8bdd15aa 0x148c65388f91d66) (w 0x316c41d405b8bba 0xc7413e88551982 0x157c1a882ff0622 0x114797409d806a))))) (q (q (q (q (w 0x300c06d801b033e 0x51c44087c5151e 0x26645718aa9174a 0x10041e387d3132e) (w 0x177402b805b013a 0xd4401a815b07ba 0x369a02bc79f0fea 0x289c0ed82690d82)) (q (w 0xc7401584b113a6 0x252406f85990eca 0x15c50e870313d6 0xdbc1a8805313da) (w 0x943fa8a211e76 0x28ac01a855f0fce 0x963fc842b0fce 0x289a015c0e5144d))) (q (q (w 0x2d44ea40538fea 0x15c26f89e880af 0xd435087e700a6 0x207c51483b306fe) (w 0x132c6464025804a 0x15e4b78abf0c56 0x9409a81950069 0x1fdc0158a1280b7)) (q (w 0x16e02d8025006a 0xd402986bb0005 0x9409a8a1d13da 0x27e58d8024813b) (w 0x27c0298d9b00ed 0x27454f868d006a 0x1de446814680a7 0x372c041823906b5)))) (q (q (q (w 0x3c00186b10546 0x48409880351492 0x27c029868d004a 0x3dc03b40538fea) (w 0xd404f8523004a 0x284535407780a6 0x27c3fa805300ee 0x51a029c03500b6)) (q (w 0x38c44ef405b9b46 0x9409680f700b6 0xd407285231bfe 0x16e04189ec806b) (w 0x4d450e8035144d 0x5c5124025804a 0x27b2012c053004a 0x37c50d40358dd2))) (q (q (w 0x2e244ea40539446 0x20e0978ace80ef 0x268c50d8f370e1d 0x289c6ba8a2113aa) (w 0x1fd43c18de11652 0x286a04ec00f02aa 0x10aa04fcd750576 0x27544b88aa916ea)) (q (w 0x85451080251f4e 0x22ec00781550306 0x27c06f8d9b0f1a 0x289c51089a30c46) (w 0x5dc10a809d1456 0x3c0aa8fa70306 0x3c73488bb0fea 0xa344f6409d9176)))))))) (q (q (q (q (q (q (q (w 0x2865b489ec813f 0x348205ac2250611 0x6d406680d70b82 0x29c1fa83fb037e) (w 0x33626a8b9e818b 0xfac35682c5127d 0x25ec01c88cf0e5e 0x1e3c6988ed3169a)) (q (w 0x1a42089c107071e 0x164c35241478032 0x7bc0f389c482df 0x240444389c482e3) (w 0x15e219805682eb 0x5de50f8061162d 0x28620bcc87f1375 0xa0c60841938746))) (q (q (w 0x27446f241959082 0x7a40a5861d117a 0x6d601289ba833f 0x23420b9c70302e5) (w 0x12742e241bf802e 0x8463818ab2839b 0x1a7a11cc58f0b21 0x18141b1423d8f06)) (q (w 0x9a62cc8cb8847f 0x274a141c76f1ca1 0x2ff46ff42858e06 0xa360f08e96850f) (w 0x62a148c2c90839 0xabc10b418b8722 0xa7624b8e34842f 0x3012151c6b306d5)))) (q (q (q (w 0x1e7c1f642bb8bba 0x72610381c8857b 0x6a2170c43d09ad 0x43400a42a98552) (w 0xace1ce82b2802b 0xc8217dc65f1245 0xc144f642cd859a 0x8ce11989ec85ff)) (q (w 0x27b2182c30b13d9 0x1b7c4f643078dda 0xc2e36689ec8613 0x27b2186c6e513d9) (w 0x1b644f643118da6 0xd3e1a789ec86a3 0x27b2187c30f13d9 0xbf44f6427584ea))) (q (q (w 0x24e04989ec85fb 0x27b204bc09713d9 0x2344f640998132 0x22e04589ec811b) (w 0x27b203fc07f13d9 0x8dc4f64087810e 0x94e12989ec846f 0x27b212ac25513d9)) (q (w 0x8d44f6425784ae 0x8ee11d89ec846b 0x27b2048c09113d9 0x9e44f6427784ee) (w 0xd5e5f889ec84f3 0x27b2144c28913d9 0xa2c4f6428f851e 0x96e12f825a8517))))) (q (q (q (q (w 0xd92121c25f0485 0x4241de425f84be 0xe6c0ab8f988213 0xd762e88ca286b7) (w 0x1a1a1b1c5892011 0x13b21b2c7230d02 0x2642474369828a 0x1094116436b8b1e)) (q (w 0x36946f78873021e 0x177424d815d0556 0x199c7dc8d1b1d7a 0x57654a8ae30d7e) (w 0x28d451680df145d 0x1e3c39f88ca845b 0x17347d042ab96aa 0x1e44190897086df))) (q (q (w 0xd96184836486fb 0xe5c08c853f0021 0x2f9c75e822701c2 0x10244558fbb1bde) (w 0x3865488ae30bba 0x9cc137866b16b9 0x67c0f48d8c8233 0x2a9c4bd8853098e)) (q (w 0x1e3c4bc8af112de 0x77c3a284d2833f 0x17840cf4227865e 0x67e731819e84e7) (w 0x25c455482d30be9 0x25e457886550992 0x333c40189ee873f 0x40444b243b185f6)))) (q (q (q (w 0x252c11082a30a52 0xa8e5538f15086e 0x29c187820f18c1 0x6ae3a281aa877b) (w 0xf6e2a484ad0829 0x3dca1f6c5170f61 0xd2a1facf0b0076 0x4c41b43f98e06)) (q (w 0x1e3c0898d3112f6 0x4e0f98107071e 0x44e6418c0f1015 0xe3e2bf84810af1) (w 0x2fba1fdc3090e71 0x1e446fd853d0a82 0x180220ac2250d6e 0xbf4150441d85fe))) (q (q (w 0x2c8c24842ff85fe 0x194431044338132 0x273403089c0887b 0xcc400c822e888b) (w 0x20541c48315116e 0xf445a4401990d6 0x11a602d809c88cf 0xc5c7c1804315c9)) (q (w 0x8947a287a502ce 0x25c454a872f10a6 0x25ec442837b00ea 0x34ec4618d0688e3) (w 0xc5c19944778d82 0x1140b3448181f6 0x2cd470a403d807a 0x367c2fd8190808b)))))) (q (q (q (q (q (w 0xdf20c8caf3008a 0x3d21bec6c10722 0x3b8452840f5831e 0x15520c7c0f7021e) (w 0x1aa2211c6090846 0x342228c45104ae 0xa3c2498051097e 0x144424e8b23061e)) (q (w 0x180224cc21901a3 0x8ec5ef44b1861e 0x370a11dc30b0cc6 0x3fc2ab85550266) (w 0x2ba423441339c0a 0x2e62234c0090a5e 0x8a20dc41b0dba 0x1a041a44023804e))) (q (q (w 0x1c0c59b8817063e 0x12fe0178a42804f 0x976300825d013d 0x1e3a261c4a719dd) (w 0xe2447d44d188ce 0xc1e183893689a7 0x31c2045c08b0961 0x13b21e7c3cf0e16)) (q (w 0x3fa460644b19e2a 0x309c3e88ac71afa 0x19d226bc79f0cbe 0x1bcc60986f30452) (w 0x1ae425f42298736 0x3d9225fca690f2e 0x89436081150bbe 0x2c8c38a8450822b)))) (q (q (q (w 0xa84119860089bf 0x2a4a270c2530096 0xb52288ca7b005e 0xb5a16ac31104aa) (w 0x1a0434242d78df2 0x2c34007451f8612 0x20fc151453792c2 0x23bc203856308f6)) (q (w 0x2a54553894b0b62 0x10dc4b8896f12f2 0x147a151c65f0d72 0xa2229eca830df6) (w 0x1384144453f84ae 0x14a447e8de489c3 0x377a2a0ca850e8a 0x1a0a2a7c2350dfa))) (q (q (w 0x8d63b78701046a 0x16c2b1c08d001d 0x295420589c88b23 0x2ccc517440b948e) (w 0x28740018a1e8b3f 0xc3c04986008b47 0x288c4d183090d02 0x17741cf8da68b63)) (q (w 0x1f6c51487930722 0x16c659b85b08b7b 0xb642d8840906a5 0x291a204c5dd166e) (w 0x2134327840908ba 0x16f43ed8a290bba 0x25e45718aa915e2 0x35d40f7879312e2))))) (q (q (q (q (w 0x214c22e840a8813 0x193c554884d12f6 0x2b8c2ee897915e2 0x26ea205c79312e2) (w 0x28a4205845d8402 0x4341d88d8e8817 0x3f67dc8f8f01fa 0x35d420487db0815)) (q (w 0x158c300410d943a 0x98c1d582fd09c2 0x1c8c3708309025a 0x2862131c681166e) (w 0x13cc627410d821a 0x11f4710854c8763 0x43451044099942 0x273400989e6821b))) (q (q (w 0x117c5858d168817 0x128424f87af0a6a 0x1f94086445f8f06 0x93e167824e821b) (w 0x2e4a086c7e70219 0xe84511447d8412 0x2c8c38783a184ce 0x2864510879312e2)) (q (w 0x3fdc4ea449f821a 0x366c1a0870e89c3 0x127c3588a191442 0x16c600a84da893f) (w 0x62a24fc7e5093d 0xaaa0c5c4d30ef6 0x34643bd886d045e 0x2aa439782971a8a)))) (q (q (q (w 0x1e3c4bd88cf12e2 0xbdc6b8818b0216 0xfac1628019112e 0xa5c4bc8af10ab6) (w 0x25c4554872f0402 0xe443c7897b119e 0x62e24f8a1c8033 0x377433084a90481)) (q (w 0x25bc553897b10a6 0x9063c6897915e2 0x197c17d84411d71 0x97411b800e8557) (w 0x127e59b815502a6 0x3dc0968c791875 0x163c59b849f0302 0x10e2254c7b70132))) (q (q (w 0x4746f9848501fa 0x5e41008d6f0992 0x28842a984a91376 0x25ec42988cf08c6) (w 0x252c4b88aa915c6 0x1e2c4bc8af112de 0x8cc20e40fd8f6e 0x1c3c59180fc883b)) (q (w 0x2864512818b021a 0x2cdc24f818281fb 0x3aa21cc0990b1e 0x60473f812d0932) (w 0x2642c78439093e 0x3ae59189bd0aca 0x3f600180fd143d 0x83c24885f70e49))))))) (q (q (q (q (q (q (w 0x162428c80970bfa 0x100c3b1848c841f 0x121639186850d06 0x109a07ec7e501f9) (w 0x127c0c044278416 0x2642c78b37025a 0x43407e86b11376 0x3414219448d8316)) (q (w 0x39fc10c851b01a2 0x163c59b8439093e 0x2bc46d840d18132 0xe5c3c7839f12f2) (w 0x27140ba89b50bba 0x3f4358848d01a2 0x62c08687db1452 0x3460c5810d01d6))) (q (q (w 0x28842a9820115f9 0x1f6c514810d08c6 0x3463f28a1901a2 0xc6c4b8840302c5) (w 0x98c4dd40eb8f1e 0x35bc264848282c7 0x8043898523050e 0x2bc45108a1f0bba)) (q (w 0x5d64b8897915c6 0x366c33381630f1e 0xbf4300416388c6 0x1f6c0b18a288637) (w 0x34407e818b021a 0xd141bf80ea82c7 0x18042b882ff063a 0x28a404c8a21166e)))) (q (q (q (w 0x26ea1a2c7230d02 0x199c1a2878f02ea 0x366c51486b108c6 0x62c08681630fb6) (w 0x16b450c80d101fa 0x109a068ca1d01a2 0x3f62ce8099166e 0x16604f805904b9)) (q (w 0x2b8c51485530811 0xc141eb409f92e2 0xc1404b8600821b 0x3463f380d082c7) (w 0x1a9c35584590179 0x108436a405180a2 0x95c226835106d6 0xd0451040bd9dae))) (q (q (w 0x3443ed83111452 0x154c6198e8282eb 0x1edc6438a2117fe 0x28640ba870f0722) (w 0x163c41080ca82eb 0x113438a855d0622 0x2882065cd5d0ec2 0x5d4065870f05c6)) (q (w 0x36820baca1901a2 0xed451083110742 0x1f9450c817501a2 0x100c19141758fce) (w 0x1c8c34186870dde 0xd220c5c6630d02 0xb5401882a1063a 0x198c55186810e46))))) (q (q (q (q (w 0x251451142e38622 0x32c5108a1b05c6 0x1e043ed8a29166e 0x25c2065c0d102ea) (w 0x5e43c984f302ba 0x62c6438bff1446 0x28844dd8a1b0aa6 0x144c092415d9432)) (q (w 0x4dc0924179868e 0x1da40bc82770696 0x215c1e3897f13aa 0x1d8c58f8d6f0c22) (w 0x357412a875b0e9a 0x57410084df0aba 0x32c50c8a211376 0x1c5418887db1452))) (q (q (w 0x32e2af817501a2 0x3460438091001d 0xc4417e8255051d 0x4de0bb8a28824b) (w 0x14c450f415d8196 0x28640ae80cb02eb 0x28743f287e71442 0x2d444d6897c8197)) (q (w 0x5e612684b882bb 0x1cbc1998df10a99 0x62e4b88ae312f6 0x57205fc207017d) (w 0x200c4058a0d1a32 0x52403488cf0e5e 0x337c46a897b028a 0x268a034c1e90f26)))) (q (q (q (w 0x57612f89d51b92 0x912126c7670541 0x2e5a122c7230776 0x2fb42a54305863a) (w 0xd163ed8a4a8647 0x2d5a1d0ced91445 0x223c4268f5d06ba 0xe545718aa915e2)) (q (w 0x1e4c48f897112f2 0xe8451243d783de 0x1b1436083a19436 0xf341eb84098d76) (w 0x5d438780cb0792 0x6a20baca210e1e 0x12bc10e8d8f0762 0x3af428387c90632))) (q (q (w 0x25c455485dd022e 0x2f121d8c97915e2 0x334c6b7884d06ba 0x6d450c43d783d2) (w 0x2aa457883d7036b 0x25c44bc885315c6 0xf5e065879312f6 0x3af20bac1750009)) (q (w 0xcae2ee8aa90656 0x28920bac7e502e9 0x391451044399e12 0x5d43c9897b119e) (w 0x1f020bac7e71432 0x5d2157c5b5055e 0x5d606584090fca 0x288450f855318a5)))))) (q (q (q (q (q (w 0x5d41da84838f6e 0xed620480ca82eb 0x12204c9250195 0x35ea0bac7e502ea) (w 0x213432a8d4309e6 0x24144a8832b07ca 0x347444788071122 0xcae5548ae30bba)) (q (w 0x25e4578870f1442 0xba4177879312e2 0x199c0ba80cb05ea 0x12661c48ce0891b) (w 0x151419688eb04dd 0x1a743a08bd51e5a 0x25ec44286991fca 0x2b8c612896f1296))) (q (q (w 0xb0c2ee879312e2 0x13d4451449f8592 0x7b442686551966 0xec424f888f19f6) (w 0x2b8c4bc8af1144a 0x2aa424c81751056 0x1774065879312e2 0xf9c33383d70763)) (q (w 0x350a1ebca21091a 0x3840c3890503de 0xcac68e82671522 0xbd400185dd0272) (w 0x25c455482ef05d2 0x1e4c4bc8af111de 0x32c3878a2101c3 0x1d1a09cc3d702ea)))) (q (q (q (w 0xca4512865f082a 0x325418c8bef0f76 0xec43c9822512e2 0x6d2133c5dd0196) (w 0xc0658267084a 0xf5c09c83e71442 0x99e58f832a8273 0x38209cc4090271)) (q (w 0x1e4c4b882670cce 0x1417a82e905de 0x288406581750e1e 0x1b1434683a081c3) (w 0x37fc50f80cb0d82 0x382065c0e10272 0x120c06540e1876a 0x163f2800501c2))) (q (q (w 0x2d32065c2c50645 0x2872070c2ef072a 0xf242a54005800a 0x5d611282268273) (w 0xce46c68bed0999 0x7a41ae897b10a6 0x27fc113c97915e2 0x99e0f4897b00ea)) (q (w 0x10c42368be315c1 0x202c175893e85eb 0x34c40a4814500d6 0x1cbc4678a0d19be) (w 0x4e20a2c79312f6 0xfac50d82c517da 0x1cbc4678625052e 0x2bc44b88aa912f6))))) (q (q (q (q (w 0x4e61c8878f12f2 0xb163ed8a2903de 0x3c0d780230309 0x9c25d860f053e) (w 0x4d459b823d1c86 0x1e0c2c3877311da 0xe7a11ec7030a5e 0x2bc41cb8d730bca)) (q (w 0x8f44dd429f92f2 0x288400287db058a 0x4e451442c59432 0xb143ed8a210402) (w 0x3e5c02a857e8273 0x1a04184828a80ab 0x333c335854a8517 0xa2a194cd4517da))) (q (q (w 0x2a0c22f807f00aa 0x156402852f0f06 0xd843e184311cb9 0x2ec2a582dd09de) (w 0xfec37e82a10582 0xeac02a871b0a16 0xca451182a90d02 0x201420180c71346)) (q (w 0x391c72082e70b9a 0xd746a286510936 0x286c4ea8bed1b1a 0x56c3c18a251aea) (w 0x80414f80050e06 0x2aa454a897b119e 0x23bc4b7894b12e2 0x1563c7897915e2)))) (q (q (q (w 0x24b429682f50ad1 0x1e0c29d816911aa 0x25ec42980050a5e 0x1c3a03fc97911de) (w 0x288409c82c500aa 0x288424b89d48177 0xa2e0fd829e818f 0xc8a14fc4ed08f1)) (q (w 0x2ec50c42a9852e 0x2ca45a08d048177 0x2bcc2c180450322 0x1f143ec8a248323) (w 0x25bc1e38aa91296 0x7bc3c6897d12e2 0x275450c85e5073a 0x644162ca291442))) (q (q (w 0x2ec2c185750862 0x143ed852f0f06 0xbd606389ba85cf 0xb9a191c39d08a9) (w 0x2bc415442e78fce 0xf34467872f1552 0x25ec4b889790792 0xe440f787931fd6)) (q (w 0x28a4154ca1b1432 0x34343f3832b8fb6 0xb9e1738a21000a 0x236418f85390185) (w 0x199459488230322 0xbc1808e430aea 0x14bc3c185830187 0x2ec1b0c7030fb6))))))))) (q (q (q (q (q (q (q (q (w 0x2ee3f3800505ce 0x23404582190309 0x128c007889b05b6 0x2cdc5528e39004e) (w 0x161c7348773026a 0x1f9c18887030a5e 0x4fc16a8be0804f 0x3502045c71510ae)) (q (w 0x116400780f50ade 0xd1c11b82771d62 0xa8418e83ab0ada 0xdfc16e82c117c2) (w 0x1e0c04583c707d6 0x343418887030a5e 0x1d7c42b408b8ca2 0x8cc1ec83bb07f2))) (q (q (w 0x2fb4328849b0116 0x2bc44ea8d8d06ba 0x25ec4bc828b119e 0x286c50c845d0f26) (w 0x9c3ed87e71452 0x1405d8d0d05ce 0x4e40a740279442 0xbc6cd408b804e)) (q (w 0x1f9c00280270116 0x1543f3814e8117 0x22c1b0823d0336 0x9c25f87db0a22) (w 0x16dc4f14055800a 0x321a045c191092e 0x15e40a9800f0476 0x14bc3c185871cd2)))) (q (q (q (w 0x6205dc0051a1a 0x34340138a1b0d7e 0x2ec4dd800500aa 0x286401380550e1e) (w 0x93200cca210fce 0x1f1c3318aa304aa 0x343400c8703190e 0x14bc3c1802700aa)) (q (w 0x6a47e94019800a 0x1f9400c4027852a 0x64362832a8033 0xb1202aca1b0fce) (w 0x3b9c21881910fce 0x160c686802f0aea 0x64297878300aa 0x200a02ac0050fb6))) (q (q (w 0x3ec42984db1142 0x25ec1778d190216 0x1e4c7088ac900d2 0xdf44eb40698402) (w 0xdf44e340bb93c2 0x2ec24b89bd01eb 0x15602a8a208273 0x268c06484f1019d)) (q (w 0x27540a9800f08ea 0x390c218840305b2 0x1dcc142828b0af2 0x26ec0da8587096a) (w 0x2bc447787030a5e 0x143c1879312f2 0x64362870f00aa 0x33e42488dc8193))))) (q (q (q (q (w 0x89c0008c0b00fd 0x25ec429807503d2 0x32400c86c50f26 0x6650d870f00aa) (w 0x1e0c2c18d0d0185 0xb7203fc7030a5e 0x61c48f83ef079a 0x35146c6849b1146)) (q (w 0x25ec46786c506ba 0x394c4bc8af117da 0x1edc03f80188187 0x288402a80050e1e) (w 0x4bc05f40198fca 0x22ec4c5818480ab 0x2fe5418e9280ff 0xaa464381cd1ae9))) (q (q (w 0x128c31b80051442 0x118c00c863b0c72 0x24c03f40c98e1e 0x1fe2c381db04fa) (w 0x152a064c7e70191 0x1cbc5548af1052e 0x25e41e683c9119e 0x1e4c7f5897b12e2)) (q (w 0x734272413f8722 0x37144eb414f8336 0x524058413f827e 0x7a40b5816901f6) (w 0x161c09a8e388163 0x365a0cdc7030a5e 0xb7448f42198622 0x8644e48329199e)))) (q (q (q (w 0x13c46b0830f097a 0x1944304899f0936 0x3b0c6c6835d0ca6 0x2aa44a58af1136a) (w 0x25e414588cf152a 0x1e4c4bd897112de 0x26f40a789c703de 0x1c3c23184a50c22)) (q (w 0x32429e819b0e06 0x6431d86390946 0xb2421c414f800a 0x12f444782190586) (w 0x228c18788050cd6 0x268c51189d51c8e 0x128c29e84a51a8a 0x233c002863b0c72))) (q (q (w 0x25c45548a9512f6 0xd7460b896f1296 0x193c2e6865309e2 0x7a43c9897915e2) (w 0x363450c80190c22 0x1e4c4bc8af11b5e 0x64064870f0c22 0x321a0a7c14f03d2)) (q (w 0x18ec31c84a30a7a 0x118c0a780050032 0x6431b8a210192 0xecc15f40c98fce) (w 0x53e4cf89b50ca2 0x2fc1bf83211469 0x4fc4d2812f00aa 0x194c27d84a50186)))))) (q (q (q (q (q (w 0x25e4578864f0b9a 0x1b143c989710c22 0x18ec31c84a30192 0x15600285870032) (w 0x4fe1c88187123d 0xae409f80551379 0x129444988a312a2 0x13cc31d86390946)) (q (w 0x2bc432785d10ca6 0x324362879312f2 0x1f9c38780190c22 0xa6c69680a880ab) (w 0x182409781b71562 0x26944eb85150156 0x128c76181e303de 0x26f2054c61103b6))) (q (q (w 0x1f9c05480ab82e2 0x1e4c4bc8af100aa 0x1f6c06486c50c6e 0x1400c863b0c72) (w 0x2a606189bc80ab 0x2fc4cf820d1019 0x2bc432883b31d86 0x17342f28979136a)) (q (w 0x14bc0548d870f16 0x32436284630c22 0x1f6c02a8a290336 0x6431d86390946) (w 0x53c4de40a9800a 0x76c0b881ed03c6 0x1402a819b0152 0x18ec31c84a30c6e)))) (q (q (q (w 0x89c38740558032 0x1e4c4bd88531872 0x2a606486c500aa 0x3dc2e680bf0849) (w 0x7a44c1864f0152 0x1543c9897915e2 0x18ec30880050abe 0x32436280190c72)) (q (w 0x15600c86371442 0x2a64e68ccd137d 0x2fe59180991735 0x3260548a4b0b0e) (w 0x2fc09fc0551435 0x18ec31c84a30b0e 0xbd20a7c0050032 0x106428784890322))) (q (q (w 0x53c4df8b230b06 0x18dc00287db0192 0x6431d86390946 0xdf452240c980aa) (w 0x27620a7c12f0846 0x128c308814f1b8a 0x15400c863b0c72 0x24f20a7c0050b0e)) (q (w 0x53c0b8cc43039a 0x18e42518005145a 0x1c3c02a80190c76 0x61e1c886a2829f) (w 0xbbc4b8877b04fd 0x247c3c683cd0792 0x2ec2f2837d12fa 0x140c0c380df094a))))) (q (q (q (q (w 0x18e42518587029e 0x1c3c00280190c76 0x61e22688b88177 0x275c11285e5009d) (w 0x15429d80bb045a 0x128c2c3814f0a06 0x1400c863b0c72 0x143c0c3404f8e1e)) (q (w 0x106406f804f1dce 0x128c0028587029e 0x13e00c863b0c72 0x160c054802f01e9) (w 0x18e42518055137e 0x26f400280190c76 0x13e3f380c9009e 0x28b2054c1ef1881))) (q (q (w 0x140c05540bb83de 0x1f9c05480bb0b06 0x128c31b8005009e 0x15400c863b0c72) (w 0x2ca428687fa809f 0x6cc4db86511046 0xc0466684191c72 0x66c4df80a98b06)) (q (w 0x14bc3c1804f0e06 0x18e42518637000a 0x13e02a80190c76 0x235402e8b230925) (w 0x1734278855501ee 0x25e4578864f0ca6 0x160c02786110f26 0x18ec31c84a30832)))) (q (q (q (w 0x1c7a055c0050032 0x24425b848715d6 0x237c247848904f6 0x10642c1852f089a) (w 0x144404584888177 0x1ac405d850f005e 0x160c66684190156 0x18e42518005027e)) (q (w 0x13c0ad80190c76 0x1a41c883448117 0x18e42518a2d02e2 0x6402780550c76) (w 0x102c51d4055800a 0x50c2bd81910272 0x37a42aa80f719be 0x25e4578864f0b9a))) (q (q (w 0x184429787830f26 0x33342c1804f02b6 0x128c04580550832 0x1400c863b0c72) (w 0xbc0c38ee680d3 0x160c20c80690a1e 0x128c002808b00aa 0x1f9c00c863b0c72)) (q (w 0x1c0c054813e80ab 0x1e0c02781e900aa 0x128c31b80050a5e 0x288400c863b0c72) (w 0x63200cc0190c6e 0x7640eb804f81c6 0x1a600c8a2a80ab 0x33a45a8408b8c46))))))) (q (q (q (q (q (q (w 0x25bc55f8c111fae 0x19b2054c8a30f16 0x1cfc3a186730876 0x1eb42a182a5065e) (w 0x2a41c68a0d07e2 0x252c4bd872f119e 0x193c477896f157e 0x13cc45189630936)) (q (w 0x2bc41aa8caf0ca6 0x20bc054c78b12f2 0x193c27d84f30576 0x25e4578808b0ca6) (w 0x5ea055c0690f16 0xf1c5b2810d0362 0x2ba43f78a59151a 0x35c05385a5145e))) (q (q (w 0x26a40498207061e 0x188c32984f109f6 0x2afc57880ab1382 0x1a43c5896f12f2) (w 0x28742308792814f 0x275a053ca1b014e 0x13ec27982bb105a 0x194c60a864f0152)) (q (w 0x1e444bc8af10116 0x276a045c0a700d2 0x2a600c8a5b05e6 0x296405487ef145d) (w 0x1e2c4b88aa916ea 0x22c4ed801914b6 0x37644ec408b814e 0x29c0458a3f149a)))) (q (q (q (w 0x29e0f7808b8032 0x2a650c87ef0aa5 0xe2c41740ab814e 0x2bb43118a190ce2) (w 0x22c055806903b6 0x22e04581e9014e 0x1002053c3a300d1 0x28a416a83a91b06)) (q (w 0x1fbc3c286630412 0x321c6ba8a190ce2 0x2bb44dd808b0152 0x3952053c069014e) (w 0x266c04980d515e2 0x188c0f68a8d1346 0x1e140ed86b100a2 0x321c6ba866301e6))) (q (q (w 0xb541d48401078e 0x1fbc3c286631452 0x321c6ba8a190ce2 0x7bc57680a903b6) (w 0x26ec053808b00d2 0x8d416a83ae80a3 0x198c141876f0df2 0x321c6ba8a290f0a)) (q (w 0x1edc04f40a78d62 0x1ac464380a70f1e 0x146028810f0116 0x25c43978ae309c1) (w 0x268a04fc78f12f6 0x1804237809303f2 0x263410d8af90a9a 0x20bc5ba839d066a))))) (q (q (q (q (w 0x26ec2b98a190ce2 0x1ac450d89d51236 0x14404f806915da 0x31c417408b8116) (w 0x1904028809f0116 0x14ac4174051943a 0x21ea045c0690312 0x3edc38484350e76)) (q (w 0x309c0368b20813f 0x236c20b8e0e814f 0x3eb44ab82230352 0x3f4c1c482b9116e) (w 0x25ec3978295062a 0x25bc55f89711552 0x17843cf897911de 0x13c0ec40a98ba2))) (q (q (w 0xb1c4328054809f 0x1c2c0538cf1133a 0xc2c34140558526 0x3e6c40e8a268157) (w 0x25205dc8791452 0x2ec3dc4095840e 0x270205dc679144e 0xe6c2f840c7968a)) (q (w 0x10d421d83128193 0x2ee05d8a2681af 0x3eda071c01d082d 0x289a07ac4f315b2) (w 0x111c56241398fe6 0x114048841f0942 0x24667d8270808b 0x1f0429284050351)))) (q (q (q (w 0x2b8c55485470a9a 0x48e0918590827f 0x16420a7c1e303ed 0x5c60c1817f023e) (w 0x54c5b2859108f9 0x111c219417182e2 0x34a0c3c58f0a0a 0x1b4424e88ff0a0a)) (q (w 0x92c148827081a7 0x198c3ba80aa831b 0x2f5c5f587c28157 0x166466b41918f3e) (w 0x10dc35e8bae8337 0x6c6101807309f6 0xc920dbc5eb0565 0x37c53841cd83c2))) (q (q (w 0x13dc5d641d79392 0x14c4dd41d98bc2 0x7e630f80f483ef 0x1a6a106c2bd1281) (w 0x190c1e04219859e 0x193c32c864a8447 0x10ec031847a845b 0x8f63c28a24846b)) (q (w 0x5ac0b283691115 0x936397885309a6 0x33441e981c306ed 0x2afc4bd8389062a) (w 0x1a620e1c79f12de 0x11e2023c697008e 0x9de1ff88f51792 0x288a13dc2df06f1)))))) (q (q (q (q (q (w 0xcc2055ca250156 0x57c13d427f8082 0x4e00980ba82bf 0x59c0e2c1c51b65) (w 0xa440a2427b82d6 0x2c841658df4828b 0x3ef45698e95184e 0x252c55386b905c2)) (q (w 0xa4e05d84d3086e 0x1d1424c8ec509ad 0x12c480885ef04ee 0x23d424d810b020e) (w 0xb847de8ad30526 0x2aa44bd872f0d72 0x23bc55f894b12e2 0x2a9c78a843712f2))) (q (q (w 0x9de05d8dbf12de 0x28a405d87ef0325 0xa6e0608a21052b 0xa6c034c069143d) (w 0x25b4514429b8176 0x10c4628429b8536 0x100c1378b7f048e 0x1be459885e90436)) (q (w 0x221403a86c50ede 0x2e8210dce5312f6 0x2a342e884cb05a2 0x33646f68e631afa) (w 0x25c4554879f0c46 0x25e4578896f157e 0x344a123c0bb0f1e 0x1bcc7cc42a59dca)))) (q (q (q (w 0x91c51042a98736 0x22c50e42b38536 0x1fe42338a188573 0xacc05d878f0536) (w 0xace0668a8c8537 0xaee7e98beb0931 0xaf651e80191461 0xa6c15fc0690175)) (q (w 0x7a418181688587 0xb160a58a9d0c3a 0x214c14d8a2b1a4a 0x2bc44b78aa712f6) (w 0x2ec161878f12f2 0x46611281188537 0x188c1ae8bed014d 0xb0e3cf8fb703d2))) (q (q (w 0x25bc55f897915e2 0x25c45548e9509a6 0xb1e6df897b0e5e 0xb2e05d882f0536) (w 0x13dc5f6898902c1 0x1744152802682c3 0xc5445b8fd30932 0x23d41ff829e854b)) (q (w 0xaa475f85d101ae 0x43c4b78abf1f6e 0x1e7c0b080fb0216 0x2aa44bc88ef15e2) (w 0x2ec35c8dbf12e2 0x25ec39782a50586 0x43c4b78abf1f6e 0x2bc43cf816101f6))))) (q (q (q (q (w 0x25c4554897911de 0x35e05d86b91b7e 0x58614d882f0596 0xa7e38583d51be9) (w 0x34cc56984cb0a01 0x202c26d843b046a 0x1ae4447888b120a 0x25e4477896f157e)) (q (w 0x8d605d829f1b7e 0x334416986310575 0x58451042a58712 0xb1c05d41618ff2) (w 0x128c2d584d68577 0x8bc05c865f080e 0x120473780d5001e 0xc3c28e83bd01b2))) (q (q (w 0x7c443684ed13ae 0x17403581db03ba 0xa7c13d824d1116 0x134c74a82bb1466) (w 0x25ec39788530d72 0x252c4b88aa9152a 0x2ec6df896f157e 0x28d415482348173)) (q (w 0x180c2ab8775054a 0x275c51985810a5e 0x41c07d80d7145e 0x2e407b810f0216) (w 0x25c455481611462 0xa6c6df896f157e 0x2e615f882f0176 0x2ec1c0831512d5)))) (q (q (q (w 0x79c0a28f7a81ab 0x25bc55f894b0d72 0xa6c05c80bb1b7e 0x10ec17d837881af) (w 0x222c46d880b09da 0x202c21d837881b3 0x364447414591b6 0x252c4bd88530d72)) (q (w 0x36fc4bc88ef12de 0xa441ea8c7481b3 0x2afc4a586b901b2 0xe0405d8dbf12de) (w 0x25ec46781e71c9a 0x42c08780bb1b7e 0xe34726416181f6 0x25ec467816103bb))) (q (q (w 0x2e406b80bb1b7e 0x29b205cc2bf0536 0x2d6450e40d796a6 0x2a9c55d41618176) (w 0x8d605d8dbf12de 0x1ff446d806306f1 0x93a031c86910e2 0x3c6c34d8c370086)) (q (w 0x8bc19987430e8a 0x10e05d84370d72 0x2ec35c800302c1 0x3c6c127869a82c3) (w 0xcdc199839b0e86 0x40358479003a 0x10dc4bc88ef0d72 0x1cbc269896f1296)))))))) (q (q (q (q (q (w 0x1ae05d8dbf12f6 0x10c1cd82ad04fd 0x134c151806b00c6 0x25c4554897b0e5e) (w 0x10dc4bc88ef1296 0x2a9c78a86b90006 0x58405d8dbf12de 0x8642dd4043846a)) (q (w 0x2ddc3a0852909aa 0x252c35c88c5186e 0x3c5421b897911de 0x2ec6df896f154e) (w 0x57c400862680c7 0x10c0858063029a 0x23bc4b7894b046a 0xc21b8dbf12f2))) (q (q (w 0xa6c05c80bb0d72 0x8746c98f928087 0x2e643a80ba80d7 0x40aa0a6ccfd0175) (w 0x5340afccbb038e 0x250442981671306 0x634397806b0876 0x25bc4a58abf00ea)) (q (w 0x1ae46df897b110a 0x2ec4c181e70176 0x25ac3a18d0e829b 0x38a0b0c0bb1282) (w 0x34ec0bc88830226 0xe640d18cfb11b6 0x25c45718071070e 0x221403581611306)))) (q (q (q (w 0x252c03a885302ce 0x1ae44bd872f12de 0x25e447783b7094e 0x57c05d8b7f1b7e) (w 0x6340b084711306 0x59c442806b157e 0x25bc4a5807510a6 0x36fc35c897b0e5e)) (q (w 0x3092038c0bb029a 0x200c1bc85011f6a 0x241448481791106 0xbac1f2888b11b6) (w 0x1c400988f301aa 0x5341db8b7f094e 0x25e4477897115c6 0x58405c84711306))) (q (q (w 0x22140358abf031a 0x252c03a885302ce 0x36fc4bd872f12de 0x214c13d80bb0d72) (w 0x1ae46df897b00ea 0xa6c05d80690176 0xac406c40138086 0x22144a58075031a)) (q (w 0x25bc55f86b912f6 0x242035c0bb1b7e 0x116c3a340719766 0x32a434a86930f9e) (w 0x2004003889705f2 0xc5408789710876 0x2afc0c680710f4e 0x42c07d896f1296))))) (q (q (q (q (w 0x36fc4bd888500ea 0x5e2048c0bb0d72 0x23743fe889d05f2 0x40ac7d6837911a6) (w 0xc5404883b70c8e 0x1cbc03581ff00e2 0x42c087897911de 0x2afc03a818d01f6)) (q (w 0x25ec442896f1296 0x1ae05d86b91b7e 0x3344430845b01f1 0xc5421d800707a6) (w 0x12541b640078f4e 0x2dfc253814919a2 0x5a406c8007076e 0x25e4477885312e2))) (q (q (w 0x63407d810b021e 0x25bc4a58abf00ea 0x1ae46df897b110a 0xdec0a240078176) (w 0x221435c8bb3111e 0x36fc4bc88ef12f6 0x42c08780750176 0x130c5bf407181f6)) (q (w 0x2443148631076e 0x23bc00381e519a2 0x634038806b12f2 0x25bc4a58abf00ea) (w 0x1ae46df897b110a 0x72c6b640078176 0xde434a87d10f9e 0x125419788dd0e7e)))) (q (q (q (w 0x3c4413781d1054e 0x1c10e81571f26 0x25c454a872f10a6 0x42c087897911de) (w 0x22144b78abf00ea 0x2ec35c8dbf12f6 0x1ae1c08e4c800f 0x1c410e82ef1f25)) (q (w 0x1ae40c6800700d6 0x252c4bd8885119e 0x2ec6df896f157e 0x99c6a4400780ea) (w 0xaf400c87f914de 0x2ec0038dbf143e 0x2ecc174827080d7 0x25ec44286b900e2))) (q (q (w 0x42c03a80bb1b7e 0xe04232407181f6 0x2ec085806b00e2 0x3524020832e80d7) (w 0x55c7c982ef054e 0x4c003806b043a 0x25ec39788850d72 0xa6c6df89711552)) (q (w 0x1e02180750176 0x69c06b81fd06e9 0x186c24d827719de 0x150400188531f7a) (w 0x25ec39781bd094e 0x25e447783b7107e 0x252c21b8aa70d72 0x4e05d8dbf12de))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,17114497145),(3,684594427259691033),(5,10201784453),(6,123709488275657),(8,54500457395872802253640387551821996050),(9,38387195193896963777306649),(10,102770058244427991996243973),(11,2040039),(12,17114521721),(15,11806488233050628382752),(16,6247705145132758223095811149037572),(17,9002984003701568512133),(18,12953264180),(19,940872212478506147679471886389),(20,544755279439118145865691381904),(21,136354542051413),(22,37783396443447942229434388),(23,15369674953),(24,604184865318429938479321612437),(26,16712015912),(30,1261046930004410375),(31,12101532537847171063878),(33,684587279091826713),(34,65289927318518902627016744),(35,7261375016351812576077788884598824),(36,13134550210374361554989),(39,47525620721578902731620967879788421134),(40,64987585124560023427915816),(41,117108256833608),(42,25760382595489226053896558349919545527977566797852),(43,513186355233304162831936901131082878541897),(44,70126183936239890450153512),(45,84121834545192),(48,139102516093015),(49,38084963738993306483499030),(50,169917530377047059266768872554211765282637287006277461991085162540),(52,8456708182),(54,1720444884026638383),(55,117112150016204),(59,702631369247563829),(60,8322285632),(61,8486529200182671515712),(63,4361245482858188488694122246635553),(64,8560262138234951311495),(65,9003024534996757225625),(67,110510113611816),(69,968340447318253653),(70,84121834528808),(73,84122371432488),(74,64987179102553213584441489),(75,110510650499112),(76,110511187370024),(77,8707908152267560583343),(78,4381532852988701921376667887009924),(79,945824577873379284430174625833),(80,7416460413525533196328),(81,53174799220548119434362350888550662169),(82,129661980063560699528552469),(83,7748194936498224836867085530775596),(84,513166913346767009746764016429746138554409),(85,8707822559678337679400),(87,7708048548278898633409100779954214),(88,7140101456227307321090841818374152),(90,7708197100478522779962657584095273),(91,32945590051500394952376348),(93,983093),(94,8523427204579470811176),(95,7969952819276588195880),(96,1843324),(97,37783396411912299812823072),(98,477900773886979212812538151045),(99,9298113859840010592280),(100,11363757328498583478292),(101,7139717694814353968346341965135904),(102,4095636603756207259692),(103,2662677),(104,110510717607976),(105,74357461274955829695029446),(110,4095636590562067726380),(111,125908377215129),(112,4612230989719447871520),(114,123703179010133),(116,1144053407936053374),(117,574473395282684457730228002876),(118,945824578020953225473837973548),(119,14631403599),(121,127008962699471),(122,314473646016451016044577366048),(126,8301940143016330559528),(127,1144037465621504206),(128,1015904),(129,1040457423105220809),(130,8412616123098266935360),(132,871612556682206555180565241881),(134,58337681405931762861875240),(136,1071983720276877513),(137,122416283436329223074136068),(138,36573732722541318520512541),(139,1697903792789823493),(140,4237626198995285216028157983236872079551889416),(142,14021056788617746849869),(144,84122639949876),(145,959350843269783592),(146,1040432680737505320),(147,1585336894333091869),(148,117107988783156),(150,86321931657268),(152,84122639835188),(153,345764107699067652617572151408804045684873),(154,117108257234996),(155,14362312825),(156,1843320),(157,66498779175494311507755060),(158,117107988668468),(159,69288544883576792459620847645014458388),(160,954848892909838389),(163,25388807397082652425232390),(167,4686035998007330512925),(168,109959283810345),(174,41210449345224118584502896648593309712),(177,70125113998062017532010536),(182,11363577191111498047513),(183,1013427027636887685),(184,534855083855360527829352783912),(185,959370085729984564),(186,38094200269642665634301656399613049128538710908969),(187,16980295801),(195,968387732828266536),(196,572023680109649985),(197,7647052798401369010130015748505620),(198,7748766923128263027132948168384520),(199,567044245771607813137906212885),(200,7707630123940087290879244996411420),(201,105561640083553),(202,4259921471596003737762564067762668464809279520),(204,14093884498192760496175),(205,64382716314346937696592008),(206,114859316620756205881958445),(207,7708187196958725082313518847025177),(208,38388007003775635416129557),(210,11806335077677747380245),(212,4021840617514677665836),(213,6896266878941755256873348539400196),(214,7933005263191407755399),(216,255044968012293730548219977745),(217,972894630654926900),(218,4295393304),(219,4612068861783472250909),(223,9187478466036428816584),(224,572025880273756245),(225,13909417057453114564641),(226,4686036011203080495127),(228,65287787225962336526418065),(230,4686035992508765798429),(231,14093884498194371297303),(232,13134568225872583925796),(233,4021840617514879008812),(234,8117526769666905841817),(235,8486461651134788173848),(236,309516445471670216691156254728),(238,11806488200064474128409),(239,69288118900976797830923147639467089926),(248,105562780213273),(251,117104699834392),(252,38387896242242554662821920),(258,1112492474402766900),(262,4259877945526861834510137258275573098933813254),(263,574472188497092523602652307496),(264,8117540287063797243956),(267,37480722140570333244506140),(269,626467483794062290138008199193),(271,2535558721303479567159450054754309),(272,7261414630130764430353781572075593),(273,446467747392697617418503342714824142954566),(275,113945870621586525884981252),(276,37783433336941040000999469),(277,7221231096757792477544315527307269),(278,7140240105511707292688831318917185),(280,77078245412926886963200178),(281,95118829191208),(283,90718635196456),(284,7933032307332046069895),(285,1040457422299242536),(286,16577650790),(287,8302034751047588880529),(288,36573843430033957893709849),(289,1026915284114505769),(290,8449410521610939695156),(291,4686036000757250433049),(292,1022627332334852472087108960296),(296,5755947168027521040449),(297,96218475716648),(298,127005338427432),(299,127004801294376),(300,12986944728737325260817),(301,95668719894569),(302,70126183868674899044253736),(303,1116998273119723561),(304,38388007003775639711572030),(305,1031410636598706216),(306,10920940888539839766533),(308,9002970490153102155909),(309,4949472509238775234883043886080148),(310,284381915163660232042497546842434538065020285939417120),(313,4612231007314855518233),(314,97317987590184),(316,91820295004200),(318,85771571437601),(320,517287690242774682778867912639394682937384),(321,9335092958719869878472),(322,534854480019500388186961190964),(323,544985588530061384),(324,8560118009300832780328),(325,1697925785505505309),(326,4686017987456105095197),(327,8560118009300832550952),(328,115465624213968196416708655),(329,68629103360655121780137090279281172500),(330,69827310657589),(331,7708108024104677745792057365340192),(332,8154032904259731464224),(333,684603223352713241),(334,314474553374930040517667561497),(335,572025880273805359),(340,14020097521898190446637),(341,267917185490656478983657129952668966596091373634715673),(343,14020088513051010760749),(344,210015244525627),(345,7748194943147944088080450343780396),(348,968390476238225505),(351,8456421429),(354,106398090960095012524204057),(358,8458299659199629918008132288028713),(362,1108012517094187048),(363,76473339781261803480842292),(365,9002997515050206601364),(366,1842040971433844782),(368,15237582630763155349583),(369,609136323244053498928696819752),(373,1819489987679658030),(374,1585388573392904221),(376,446467747392695140026935415505866210197520),(382,11879702568),(383,12483698728),(384,968391031362986036),(386,74357940935341591244529716),(387,9187586551327168593960),(388,15638241320),(390,128108474212392),(391,11879456808),(392,15638257704),(396,15385147558008749203492),(397,8560118008750942519336),(398,12550823988),(399,12013690932),(401,4612235524108890578973),(403,1139536064413335652),(412,10330505466592283009046),(413,1387144423317872660),(414,126034501659974902867107860),(415,611612505554079163135789662260),(416,574473393843820392387764035637),(417,846777896022474804),(419,9002857885867223187508),(420,9002839868169239298100),(421,9002857882567748780084),(422,56498437407202923667845911853809442841),(423,106115287646248),(424,128108608430120),(425,8458220404439972827368554343465012),(427,136901613223976),(428,9187523500929902125108),(429,7708048548278898633409100779954184),(430,1585335794821455904),(431,7140200499893041555766133372977193),(433,8560302678328380801220),(434,1031448572635545640),(435,63473212934650551908290633843758972972),(437,70125630542932577147363368),(438,224308895670348),(439,12987503193234671853648),(440,314474553374930043264500744252),(441,13134550211474074664996),(442,15100510272),(444,6653432566578965862610439078215684),(446,534854476883409767271974215721),(449,1819489987679600669),(455,74357129229057803381416086),(457,53171695937603870008635611007513075741),(465,69827109331009),(466,1261055728781828116),(467,1581182),(468,106115557081245),(469,9002853371271070253108),(470,139100905914420),(473,106115556941876),(476,139100905013276),(479,139100905775156),(481,11806353092076122742801),(487,14093884498193162969135),(493,6896821480613601838174692549230596),(495,3568500362472524113080327141714204949563457540),(497,136902620020800),(500,114859759342613973703311405),(502,8560329705424642711688),(506,59488632185676630853706312402073755655),(507,886453928013460645695354896390),(508,7859159749997756579892),(510,7969862718693315870856),(515,107599010100150317097787465),(518,1720444885033271343),(520,9003024536647970824339),(521,11953981098307493601284),(525,1031443075682607240),(526,8560118007649551155240),(530,8412152194057900466201),(531,68010047175511386971242548),(533,1581180),(534,70126147159862928817594504),(537,7969930299079226761256),(542,7859182271294428389428),(543,15385147575053326917677),(545,9150598488138068787264),(546,5608368711287790272536),(552,8781695141206379520040),(555,9076838540037728886919),(558,83569393803297),(564,65289927318514504312086568),(569,1139538264443338916),(571,3300675002831329316542613926226382775503699974),(574,65289115531151080688779397),(575,572023677492101145),(576,1387137824704372755),(578,6896603643066257636832965005320244),(586,1842001386330562566),(588,1711436584052023349),(589,224306412503116),(607,8486511197329034125408),(608,1135037413527888044),(611,4612231007314452742169),(613,1720444885033164879),(615,1720444885033148487),(616,4686036011202946539573),(617,1387177408666705940),(619,520010942184180883266804128604303265316908),(620,1121514519011074232),(623,1148544912062472232),(625,4464503919141829550105),(626,8412616101108034379800),(629,544988887534706717),(636,7379269653163863105558),(638,85772108210197),(641,7969952819276588228761),(643,1711436583985127484),(644,123709689569425),(655,1062975419294580776),(661,4686036011203081019477),(667,8449622213886123122834),(671,70126220762169645412180008),(679,1040457422299570216),(681,138552692973661),(688,36573843204818238504640534),(689,689131016531525672),(696,1135023664799686749),(697,116558702321757),(699,999917878962077846),(702,1711507513289834588),(712,84122438541352),(719,7896161332229927927872),(720,14647975831560052219908),(721,117661972242536),(722,1697926886628008001),(723,314473343563590142557753122836),(724,1022627332334852472087108984872),(727,9335043411426850447508),(728,983027161250836366261900992521),(729,117661972242528),(730,563017031751532604),(732,8560262138234951237713),(735,86442881931259165788028945),(737,628947897159993720095716720790),(740,63477776521383864298703544457057632288),(741,3137823),(745,29319882571365127322697757),(747,1013398437112283152),(748,4686022485558174384160),(768,8560118009300698333224),(771,139103053717710),(773,12028209428465325760518),(774,139103053660317),(777,4612122917624860950560),(779,38388007003769041030971433),(780,12986944724889437282336),(786,4612230989719984799776),(798,1013428127953821748),(806,16979329088),(808,117108525670452),(811,68010231787082155549687944),(814,10330568534579856252953),(820,9335092958719668560078),(824,12953460776),(827,11806488200064943915055),(828,2039872),(829,2576175541247426891920736891863065),(830,41376947705097637403051866470678167604),(832,125905154768936),(836,64987142393719795766599721),(837,1071984270166614182),(848,1581152),(852,1071984270166769830),(855,71939609662750368669941926),(865,8523364153085175996551),(874,8523364146484884848772),(875,37782363340203724858834988),(880,9002839860471919697972),(895,30226134187202777844858884),(897,16443416628),(904,139104865656919),(913,16443547700),(916,8117540287063797211188),(919,3547445),(942,141574580437472461531079393268393857777689),(949,9187586561773535436852),(955,9002839868169843277876),(956,1022420481855488052),(957,4021840609816753848364),(958,1022418281489924148),(963,66498890031595289398247476),(972,126035128835757662777286697),(980,11363433064927097757716),(984,70126220946838673564442760),(988,2039904),(990,6247705145133200958469876819853316),(1009,9187586561773334364313),(1012,29319882602901317951209476),(1016,14094852773211485511702),(1022,213856219611140),(1023,2039932),(1024,1769943792292634630),(1027,213858904293420),(1028,2072640),(1029,222652312633348),(1031,11806479192864682352657),(1033,1139529467276009619),(1034,216057927548972),(1035,8412688192242478899252),(1036,7969952822025367101492),(1037,1711498158918287452),(1038,2039934),(1039,139101174472756),(1042,10330613552982870097937),(1047,1015872),(1048,7859141735599918260276),(1049,136902151184436),(1052,127007486189734),(1056,115465402853049207104331808),(1059,7748727257969816233773376708730962),(1063,4686036011203349512252),(1065,3547417),(1068,3318043),(1069,3350811),(1073,8486529178192438960152),(1079,73751743860435316169031732),(1084,2072696),(1086,3350823),(1090,3547433),(1092,7748506940007999354957400151801950),(1093,217707194990636),(1095,222105241501740),(1096,224854020571180),(1101,108312969494662),(1103,216060075294796),(1105,222657145061452),(1107,8302025742199402209332),(1114,13134545706772720951337),(1115,1387177408666705956),(1118,188022595969049),(1120,13134550210374026240036),(1122,4464575988282216226838),(1123,9335065929424986906676),(1126,7859141735599247138868),(1127,3547457),(1130,4464580457792821952520),(1132,66498779337646440899985460),(1133,3318085),(1135,1040449725718405270),(1138,3318087),(1139,27204041017111690512547879),(1140,13208364209366677250121),(1142,990910129816936500),(1143,3514697),(1146,217709342736460),(1147,9335151509363718848605),(1153,10330559516384881221654),(1154,3318097),(1155,38388006895683748143300637),(1157,65289927187891973176582196),(1158,65288783381669163299807284),(1159,9002984003701568995476),(1160,11806479192864883712025),(1165,85767611654165),(1167,4464580475937112850464),(1170,126451958226985),(1173,4686017987456105054240),(1175,959377234770149510),(1178,8523368657784918950023),(1180,1134992872366907445),(1182,1026930674324283433),(1184,762589200042650530363560067078),(1187,9002857885865813893172),(1189,3383655),(1190,314474552969101674194794111049),(1191,11363487112520941248532),(1198,8560320691626237272116),(1199,1540282755446259737),(1203,7139717694815128776633433838682144),(1205,4464580473187864035348),(1210,9335065929974743187604),(1211,38387896201692564689485856),(1216,1013430326977044532),(1217,4464440851152645595156),(1218,4686017987456105152544),(1219,1121523864993734708),(1220,1711436586065436741),(1225,616563056195096252046170423348),(1235,990910679572701236),(1269,959370087072161844),(1272,6896712542192339286123809593303060),(1273,4686017987456104996881),(1276,139102448779348),(1277,1044961022799355956),(1280,15053106167432971141196),(1281,945885326617274931470811078664),(1284,1121523864994226360),(1290,8449622212786611527828),(1326,1139533865389334624),(1329,4650267541467818351725430821579025311679004744),(1340,14094852773213029195801),(1345,1031444175731146949),(1347,864760955564384281),(1348,1711471770773463132),(1350,1720444885033271358),(1354,3416421),(1355,28412966809682178847457288),(1356,3800466176181677662233),(1357,108313439240333),(1360,8301994212603360124980),(1361,127008962355252),(1363,3383639),(1364,3416445),(1366,37783433354953239219109920),(1367,37783433323428041827393568),(1368,66498963579883003948712076),(1372,8523395679932774531204),(1374,11363577184513824161817),(1375,3383679),(1381,4686036011203483730014),(1382,572023678968537113),(1384,574473094970082794893887996036),(1385,38388007003775638369280070),(1389,977365238222061640),(1391,977365238222078024),(1393,3416405),(1396,106115288473640),(1398,101709120864280),(1400,3514721),(1403,8523368657784919367830),(1408,240188780772708476631948460052),(1412,58488607920744742241404834963081183236),(1413,75566055071188231870718099),(1415,119307279958088),(1419,16980295892),(1421,84122639433780),(1424,3320765255823988736044),(1425,15638011944),(1427,1135030266232430748),(1428,968384434159108228),(1432,139103724937380),(1434,121510330744989),(1435,101715093651496),(1444,113945944534679554819080245),(1445,572024229395660865),(1456,136901614051380),(1458,118207768879236),(1461,1139528917520195737),(1466,14020097521897922011165),(1469,7969952819276588228756),(1471,4464440867097980248089),(1473,117108257235078),(1476,572025878662783005),(1477,136901613223960),(1487,4095636594410358423596),(1488,4095636601008770613294),(1490,3449175),(1491,1441221704109391897),(1499,1855551774141546556),(1500,1878051627853185044),(1501,30226466255621554296102916),(1503,1711471770639220844),(1504,12618144956902162448454),(1507,38387896215219308503482400),(1516,16712114228),(1517,38388006895682650913603616),(1522,4686036011203483729982),(1524,4612235510914549817373),(1526,12987070831176427577376),(1527,13909259409475521249300),(1531,12986944719391476154397),(1532,11806488200064071442464),(1535,125357748035653),(1541,10330361346456203501573),(1544,7748194933777994114737284432904236),(1549,945824577910268267328631742508),(1553,38386900045993434027507756),(1554,1531274456545533971),(1555,38387490413869084560539692),(1556,106389936706580898820784191),(1557,8560302678878136598664),(1559,36573843403010710727557149),(1561,4612231011163079073852),(1562,4686036011203080978492),(1563,4464575984433589985302),(1567,4686036011203080994878),(1569,1035937873579024425),(1572,139654956302432),(1578,14020097521897116762141),(1583,1013427027301343385),(1585,13208413748962578186278),(1586,222657480679500),(1587,9335151509363249086587),(1588,8523409190730717003911),(1590,10330352335408188260359),(1592,1720444885033402430),(1593,1720444885033214017),(1595,572023677492002848),(1596,138548934615101),(1597,139098422247448),(1600,17046183999),(1603,125357748330601),(1604,8412670170691841892436),(1618,106113676836880),(1622,12987079838376621506589),(1623,12987079838376621940768),(1627,1261054627055607827),(1630,4686036011203081019454),(1631,25389360799403214108672004),(1634,1720444882952659003),(1639,886461786031288140784654999584),(1640,210015244501051),(1642,572025878663102529),(1644,1585336894333091865),(1650,70125667490469417988456581),(1651,1720444884831576111),(1654,126035202730826948493983789),(1661,2361444477154332344336),(1663,3320778767723590647824),(1664,8523395679932775022793),(1665,123709890871453),(1668,25390246441303524251942918),(1670,1040453574143418569),(1671,13208337187768711176199),(1672,4686036011752366972993),(1674,314474553005990651594350796861),(1678,1711436584052072507),(1682,2089056),(1683,123709890928846),(1684,544995482657988640),(1685,886471457437845056170932953120),(1687,1032288),(1691,13134568226422474448964),(1694,8523368657784785150088),(1695,14631444681),(1696,604183655912936430039030988932),(1698,1441220604597854240),(1699,12987651859851130929184),(1702,1824027674583752780),(1704,11806479192864413949969),(1705,38387896273767753061204000),(1706,11363649248705133256724),(1709,1843326),(1711,13208337187768912502791),(1713,8449622214436684669076),(1714,4686035998008135876640),(1716,1121518367771648213),(1720,12987070831176427241489),(1722,126457259958377),(1725,1010273924621870119213886701612),(1726,1720444885033402462),(1728,14020088513049668362285),(1730,175926222905361),(1732,544988887400448032),(1734,1585320400450560032),(1736,122115601665574090473979982),(1737,1387137825576951828),(1740,1441187619047546897),(1741,126459139006569),(1748,14020088513050138124341),(1749,4464580493531446640672),(1750,4686017987458252898333),(1755,4686036011203349512284),(1757,1148544912062988454),(1759,206716307038281),(1766,7969822190145161560199),(1767,1585320401457225760),(1769,309514329740872988338164072470),(1770,572025880273715260),(1774,1585320400987488321),(1777,1842020078028251140),(1781,572025878663045185),(1782,1585336894332993561),(1786,572025880273862718),(1791,8322211925),(1794,139653010940109),(1795,12987070831176628543513),(1798,12544222866020157857817),(1803,12986944728737727979552),(1804,8523395679932775022742),(1806,206716307021865),(1814,70126220946839223790018693),(1815,572023679639846937),(1817,9076770979996205965462),(1821,123710025162956),(1822,1843264),(1830,1441221704109490201),(1833,206716306792489),(1837,36573843430019113010192416),(1841,114860939934234693262360653),(1844,8523368657784918974599),(1846,1040449724912705683),(1848,14363033724),(1851,70126220906302428560302216),(1859,206716307021897),(1865,8449599695888791928980),(1866,114859316629765052390809620),(1869,314474553005990655443782287404),(1871,4686036011203080937537),(1872,9335178535360133562461),(1873,574473094970082794893888102536),(1884,886453928013460644046087454726),(1887,14020088513049064284205),(1888,1585320401457250321),(1889,1585320401457192977),(1894,8154032906459895627836),(1895,4612231011161266962461),(1908,14093884498193632993367),(1926,1837521980522930254),(1928,89464348038143194538647559),(1929,6247229764068414440926157362839558),(1942,15385147574503101579341),(1947,37783396443450691880722449),(1954,11363649242107862130708),(1957,67103352950413652806238343),(1968,990909029500002437),(1969,1540300897388216345),(1971,963883583378350217),(1974,9076870068535266394247),(1977,10330559516384411435016),(1978,1711437685778645084),(1981,4686017987456105054233),(1984,13134550210374361653293),(1996,1711437685778645052),(2002,12618036868861838041139),(2011,14093884496543895789647),(2014,12618144960200965808201),(2021,99135754491495030840434713),(2027,1819524072808636460),(2031,66498188942734347585355909),(2034,13208422760010325221414),(2039,6490611260739975555614857920610321),(2057,2072672),(2066,14020088496555383365692),(2075,15101075582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749861 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c009814b00c5 0x228a003c29b0086 0x2fdc6568d4d1c2e 0x1e00389ba8027) (w 0x192009c1fb0025 0x2afc3bd8c230d7e 0x191400f40418f3e 0x3edc2e88c111642)) (q (w 0x197c11440438f3e 0x3f5c0d2819080c7 0xf3c14988a30086 0xb845698fbd186a) (w 0x1cbc4678003086e 0x2a9c4b88aa912f6 0x1ae43c8896f157e 0x88a021c3910176))) (q (q (w 0x231461b8c33007e 0x25e44778003086e 0xfe05d86b90f22 0xcc4032c2231f49) (w 0x1cbc0018437005a 0x23bc4b78aa712f6 0x2ec35c879112f2 0x3c4c0328318805b)) (q (w 0x25c40018437028e 0x25bc553897b0e5e 0x1ae43c8897911de 0xfc01680db0176) (w 0x1784812847480d7 0x6745e0407189ee 0x6840c840918f3e 0xc1708fbd0526)))) (q (q (q (w 0x25c4554897b0e5e 0x1ae43c8896f154e 0x19a205cc3910176 0x2a424c40d581e6) (w 0x1b143c689711552 0x7142b540a98176 0x2a44b38b9f099e 0xc0cc861b1dd2)) (q (w 0x2bc44b78abf154e 0x2ec362879112f2 0x664054888e81af 0x1e444b78abf0006) (w 0x2c82054c0bb0d8a 0xbc40138073031a 0x9e05d86c515a6 0x9c11288b709ad))) (q (q (w 0xb8456988a30152 0x1cbc44280031f7a 0x2a9c4b88aa912f6 0x23bc4b78abf1296) (w 0x2ec362879112f2 0x1cc1784027886e 0x9c031835b0122 0x1e7c7de82e115a6)) (q (w 0x25ec39788850006 0x25bc55389711552 0x1b143c8897911de 0x1b2013c4370176) (w 0xe446a40638c46 0x41c05d856100db 0x214c036816480e7 0x297a036c79312f6))))) (q (q (q (q (w 0x286a054ca770032 0x16bc50d40d991be 0x33640b285cd01ee 0x287c06c814303d2) (w 0x25e4578897b10a6 0x289405d80070f26 0x1bfa06cca29143a 0x2fbc6c48c25003a)) (q (w 0x4242ef8e0d00e6 0x2b8c4bd885303ea 0x1e4c4bc8af112e2 0x222a00ec10f0176) (w 0xac40b288d50b62 0x25ec397885303d2 0x25bc55f897115c6 0x1ce08780bb0f26))) (q (q (w 0x1b438680150fd1 0x336465b806311aa 0x1cbc429807303d2 0x2afc4b88ae312f6) (w 0x1e4c4bc8af112de 0x1e406c80bb021e 0x2ea031c0bb00d2 0xafc03181010312)) (q (w 0x3dcc0a18af680c7 0x1ec42a4805d0a42 0xd8c28b810f0806 0x29b42c4800d143a) (w 0x25ec42986b12026 0x2ec3c7897115c6 0x289414a8a1b089a 0x2ec034800700c6)))) (q (q (q (w 0x157c09b4063943e 0x18e05d806300db 0x25ec46781dd1011 0x1a405d80630f1e) (w 0x18e51480bb0abe 0x4da039c47f0175 0x28fa031c0bb00c6 0x79c05140798116)) (q (w 0x28e0b6894f0117 0x33642d085e311e9 0x34ac11581f5195a 0x2a544bd885303ea) (w 0x2bc44b7894b12e2 0x197c359878f12f2 0x36605d802f1446 0x34459485b91bd9))) (q (q (w 0x3644ea8813008a 0x1e3c4bc8af11646 0x18c50d85830176 0x11605d8069000e) (w 0x25ac0c5837f1d41 0x1cbc1a6875b021e 0x2b8c3b780bb12f6 0xdfc08b40d992e2)) (q (w 0x17342e78bbb0f96 0x3edc2a48547095a 0x1d6c06c873f0e8a 0x288c3b786f9069a) (w 0x25c4571897b0e5e 0x2ec3c7896f157e 0x238415540d9821e 0x176c786889f10fa)))))) (q (q (q (q (q (w 0x197c6578d2b13e2 0x2b8c4bd885301b2 0x2bc44b7894b12e2 0x43c05d878f12f2) (w 0xd341bf88f681c7 0x1dbc37c83310316 0x38c359807b0356 0x240c0b580150072)) (q (w 0x2c8c08787ef03d2 0x1cbc429868d143a 0x1140038a1b12f6 0x18c3c7897115c6) (w 0x287c05d80690176 0x37fc0308a1c808b 0x33ea022c0bb008a 0x20947a28291062a))) (q (q (w 0x77c68484771f02 0x3c4424081d1095e 0x288c11288b50cbe 0x22144298a1b005e) (w 0x25c454a897b0e5e 0x1e3c4b78abf1296 0x18c022853b0d76 0x18403480bb000e)) (q (w 0x1e405d40e38176 0x36436e8a2280f3 0x103c18a821681b3 0x22d47a2833d066e) (w 0x43c00e80d9044a 0x25ec3978079143a 0x1aec3c78971152a 0x18c02280e30176)))) (q (q (q (w 0x2ec2af8069000e 0x2ea00ec0bb026e 0x1a400e80458746 0x2ea00ec0bb0abe) (w 0x140744079826e 0x7600e807881b3 0x43c0d580211579 0x44c07383da8043)) (q (w 0x21a443887fd11b6 0x318a010c10f0042 0x2ec087803d07ea 0x38e14680ba80f3) (w 0x5ac03382f7174d 0x3ae4384844080cf 0x79c0334047808e 0x205444b8853119e))) (q (q (w 0x1e344bd872f0676 0x31b434d40678176 0xc5c405803d1a1e 0x21a403387bd0e86) (w 0x252c429888f100e 0x25ec397833b12de 0x3dea033c0bb0f1a 0x25ec39780671b26)) (q (w 0x11a033c0bb0f1a 0x205443b888f11ca 0x39e033864c808f 0x1fb4521818f14cd) (w 0xec63140e781ce 0x25ec429803d02ce 0x11c6af896f1296 0x25ec397833b1aaa))))) (q (q (q (q (w 0x1e344b7855f1296 0xee32f80bb0c9a 0x236c1b984130ce9 0x393432f82eb065a) (w 0x233c073803b0216 0x1e344b88a9512f6 0x18c00e864d0176 0xa447bd403b800e)) (q (w 0x1e344b78abf1296 0x3554023403d8176 0x19c32f8079008f 0xf401d810f02da) (w 0x1c00e864d0abe 0x252c4bd872f10a6 0x2ec031878d12de 0x164c186842c8077))) (q (q (w 0x1cbc19d804681cf 0x1e344b7894b12f6 0xfda023c65f0176 0x21dc470806f0c16) (w 0x3dc400897516f6 0xdc0738a5f008e 0x204c0b780d1001e 0x38c52789dd0b26)) (q (w 0x1e344b7894b1482 0x2b3432680bb14ba 0x193401e80bb0c9a 0x19c03c804681cf) (w 0x39c072810f007a 0x214c4a5803b14ba 0x2ec3c6897b12de 0x1c031801d0c9a)))) (q (q (q (w 0x1fb425f8a508077 0x2ec01d801d0d1a 0xe4010403d80c6 0x43c0b2816b002a) (w 0x214c3978ae303ce 0xf43c7897b12e2 0x1acc003801d0c9a 0x5603180bb0076)) (q (w 0x288450d800d13f1 0x233c39780a28043 0x25ec010810f10a6 0x2ec35d878d0c9a) (w 0x845668a1e8043 0x7400a80bb0c9a 0x296a00ac00700c6 0x645268a6f001a))) (q (q (w 0x1843ee8a648043 0x2ec01080d914ba 0x14ec0028c488043 0x1c00e80150042) (w 0x3f943e740158176 0x28a200ec70b0496 0x861238015802a 0xee52080191499)) (q (w 0x8605d802100d1 0x131a01ec00514b5 0x2ec0108015000e 0x3a5402f84948043) (w 0x29c058849b19fe 0x37b4158835d0bc2 0x3edc0f48e2f0c46 0x25ec39788530f3e))))))) (q (q (q (q (q (q (w 0x25bc55f89711552 0x2ec3c7897915e2 0x1a400380150042 0x131c05d40218176) (w 0x17e2f08a00808f 0x18e554843f1d7d 0x1c00a80470041 0x26243788d368043)) (q (w 0x287c0068a1c808f 0x1e671e8a2080cf 0x40dc50c40218042 0x351414b83de8147) (w 0x214c467839103ce 0x25c4554897b0e5e 0x3ec08580bb0f1e 0x214c1d280150042))) (q (q (w 0x8405d878f12f6 0x841c880728163 0x1ce15f8021802a 0xe4410640b18162) (w 0x164c1be80a281b3 0x28e05d80e5007a 0xf401787e514ed 0x28e05180bb01ca)) (q (w 0x2d43cc84b302e9 0x1cc0518a1a816b 0x1c00a80b10042 0x221436080b48043) (w 0x2aa454a897b0e5e 0x1e3c4b78aa712e2 0x5d2051c3910176 0x1cbc44287991182)))) (q (q (q (w 0x2a9c4b88a9512f6 0x1b04112878f12de 0x131c51040b18176 0x8400a8007016b) (w 0x1e4dd80bb00e6 0x25c107841b1c75 0x24ba00ac5891646 0x2c8c0688c2b18d2)) (q (w 0x148c42340218b26 0x1112039cdff0006 0xf446cc40979bfe 0x1e3c6408b4881cf) (w 0x1a471e80bb0032 0x40450f8a210176 0x3e66818b0a81d3 0x3ee188809907d9))) (q (q (w 0x41e0038ae902e1 0x2ec2af84d1026d 0x1e6697807901d2 0x1c0bf81230305) (w 0x42e02280688213 0x43e34680790176 0x44e0f7861d04d9 0x233c2af8281026d)) (q (w 0x25e4578897b0e5e 0x1e43c789711552 0x43e05d810f0d1a 0x56c19781470661) (w 0x14bc70c4117800e 0x8240cd41238b0e 0x51e0878a18828b 0xdbc0dc414b874e))))) (q (q (q (q (w 0x5642b580f108d6 0xa3c0bd82570286 0x2bc476189a30126 0x30fc4cc899b174a) (w 0x157c20083c7151a 0x1e40a5861b0176 0x56c0878aed0d1a 0x4bc50d86710622)) (q (w 0x3c60a380070412 0x3d9c27383f305c9 0x49438c82550d52 0x157c4ea80f10752) (w 0x1c0ad810f15da 0x2e240a386710622 0x3c634680790296 0x3c404c814500ed))) (q (q (w 0x2bb434680790296 0x51c003815b021e 0x3c605d80611452 0x287a083c209020d) (w 0x41c4ea40f181e2 0x1e407885871712 0x43c50c814b0d1a 0x226c3004147800e)) (q (w 0x54c18886710b22 0x15642ab86071c66 0x8f45c18a290ee2 0x3c42c3852f08d2) (w 0x56c576868d028e 0x3c6003810f1432 0x287451481c10175 0x1a3403c810f962e)))) (q (q (q (w 0x2ea0a3c14b01e2 0x246c580414b8326 0x58c23e827d0ae6 0x13c4311814b15d2) (w 0xdac24884030066 0x11345688a1d00d2 0x163c05e809906a2 0x3c40a3855f00a2)) (q (w 0x1c05d868d00f2 0x189406583ea8067 0x2bc40f78d45052e 0x25e4467872f1552) (w 0x291c3c7897b12e2 0xe4405d803300f2 0xde4067811a817b 0x606d80010072))) (q (q (w 0x1ac08b806500c5 0xfc038802d0002 0x1cbc003815b086e 0x2a9c4b88aa912f6) (w 0x1e3c4bc88ef12de 0x2bc408940018176 0x25e4467872f1552 0x2ec3c7897b12e2)) (q (w 0x4dc6978a190722 0xb650f83a70176 0xb843798fbd1641 0x33146ba8a1b0002) (w 0x28641c880bd1b52 0x2afc57881991cc6 0x25bc4bc8aa9154e 0x186c3c7832312e2)))))) (q (q (q (q (q (w 0x1e7c05d853b0066 0x2e46944001805a 0x35d450d884f0086 0x403c8a190722) (w 0x28a405d802d0066 0x227a000c0bb00c2 0x92455388771f7a 0x10dc4b7870915a6)) (q (w 0x35d450d878b1596 0xcc05d861b144a 0x4240a184f88073 0x1e451082150b2a) (w 0x2ba405d802d0072 0x18451480070002 0x366c74f40018176 0xb405d80331432))) (q (q (w 0xe6003800101be 0x2ba40a280770d41 0x404c802d0072 0x287c05d8137000e) (w 0x28940398a1c8003 0x1e3c4b78aa7157e 0x2ec00080330c36 0x2ec00085b3005a)) (q (w 0x70c1f488908003 0x1e7c1e8898506da 0x25ec46783910176 0x287a016c9711552) (w 0x169450c40018002 0xf440168c3e8073 0xe446d48c350966 0x2aa43cf83cf005b)))) (q (q (q (w 0x25bc55f80e912e2 0x2ec000855f0f1a 0x2ec3cf802c807f 0x42a016c9711552) (w 0x286405d80010abe 0x2862031c1010087 0x1a40318043007e 0xfe05d80010abe)) (q (w 0x286451480452025 0x1d4c07c89d48087 0x54c201838f036e 0x288429b8c2b0c66) (w 0x287425183410a6a 0x26406f841b030e 0x1c6ba8d9b0b1e 0x1ac405d80330002))) (q (q (w 0x1a450c8043007e 0xfe05d80010abe 0x10e0008107000d 0x14bc3b882690139) (w 0x78c3118c2f143a 0x163c04c804313aa 0x28ac003803f15d2 0x11605d80010032)) (q (w 0x2e0c03f82990aad 0x14bc234877116d6 0x2ba402280510b0e 0x645158007007e) (w 0x272022c0bb0002 0x28742978b2319ca 0x27540a7852b09e2 0x2ba42c780990086))))) (q (q (q (q (w 0x645158007007e 0x11451480bb0002 0x2754311890680c7 0x161c234804300fe) (w 0x114514806300a2 0x28ac003803f15d2 0x11605d80010032 0x10c4ea8b89105d)) (q (w 0xf740228d750b1e 0x645158007007e 0x1a8401980bb0002 0x137407f4001807e) (w 0x343420f8f610916 0x52c0344033889a 0xfe51080bb0abe 0x10e00082e90ced))) (q (q (w 0x1e2400389f302b9 0x3c03480bb0002 0x97c0bf8dcd02a6 0x2ec2af80010f12) (w 0xfc10581970b16 0x3640604045800e 0x233c4a7800f006e 0x25ec397896f157e)) (q (w 0x4ac05d80010f1a 0x11407b8007023e 0x2ec2af8069007e 0x38c01689e6807f) (w 0x25ec46789390086 0x2752016c0bb0f1a 0x64515803f01c6 0x1a2201fca190176)))) (q (q (q (w 0x2ec02680850096 0x286a021c001000e 0x436280070b1e 0xe8c53e40458176) (w 0x170c3c2804d94d2 0x113c2bb849109ba 0x2ec35d86b10032 0x10c00381550002)) (q (w 0x116407985c280a3 0x144621893d0f0a 0x55405d80190002 0x75c6214051800e) (w 0x1b040ad852f126a 0x55400080bb0d76 0x82c0284063800e 0x60c0c080630282))) (q (q (w 0x1c0aa8043008a 0x11602680ba8087 0x108405483a314cd 0x157c022844d091e) (w 0x1aec36086b10032 0x13601f80010176 0x290c01dc3a30075 0x1b142af804d00a3)) (q (w 0x13605d8001007e 0x23c0078e6d0089 0x2ec35d8019000e 0x1b142af80510002) (w 0x1b52031c0010176 0x1b540284065811e 0x157c0318045009a 0x10c35d86c50032)))))))) (q (q (q (q (q (q (q (w 0x405d878904be 0x1b52022c007007e 0x249405d404d9c5a 0x13450d40518002) (w 0x1ac4003804500a2 0x1e2412f80430d8a 0x10e01f80010176 0x10c2c7803b15bd)) (q (w 0xfc362855f000e 0xee50c80bb0002 0xa437782b70d05 0x3a6c1bf8db70376) (w 0x35f426980c91282 0x25ec39780bb0002 0x3dc215896f157e 0xdc01d8209035a))) (q (q (w 0x2afc00e86dd0102 0x43c6896f1296 0x113c0aa85770c22 0xa605d80070b1e) (w 0xde003814107f9 0xfe00c8ec11365 0xdc01f80291449 0x38144bc8af10076)) (q (w 0x20406f878d0c22 0x1d543a480ff09e2 0x137431f85c70b86 0x6404286dd0922) (w 0x113c0aa85770176 0xa651080070b1e 0x2b4421787330915 0xec10481ad025e)))) (q (q (q (w 0x15dc70280850012 0x1c2c7844f02aa 0xa601480bb0032 0xf744ea8b75105d) (w 0x28844b88aa90076 0x1a401480bb0f1a 0x10aa014c0bb0abe 0xec01bca1d0a56)) (q (w 0x10e00380df0176 0x38cc245808f16c9 0x2cd43a484470a0a 0x14bc5c181d5121e) (w 0xec01b80070b1e 0x2e0c48740378176 0x4545148a1d0ee2 0x100c01b89d516ea))) (q (q (w 0x163c0218a23116a 0x25c45548a95000e 0x1a405d80010f1a 0xa451280bb0abe) (w 0x44421740299442 0x170c70284e90472 0x240aa86c31572 0x2622687850b1e)) (q (w 0x34c247860d1fbd 0xee4104812b0da2 0x14ac2758a2913aa 0xf745108a1d0c46) (w 0xcc22687850076 0x240328e6d001e 0x2ec00c858f0052 0x18446804033800e))))) (q (q (q (q (w 0x146c69f803f0a6a 0xcc5378d3d09e2 0x163c014800900ca 0x1e344bc8af1000e) (w 0xec3fc80bb0032 0x2ec00089250053 0x123c2108a228067 0x1134004800f00ca)) (q (w 0x163c00c80331cda 0xa436086b1000e 0xec3fc80bb0002 0x155c07b87a88013) (w 0x275409385cd0ba6 0x1c2978b6b0ee2 0x2ec00c8a2b0002 0xce15c80ba8053))) (q (q (w 0x7401985870051 0x288404f86230562 0xf7400383751452 0x252c4bd872f0076) (w 0x25e4578896f157e 0x6451580010f1a 0x28940048a1b0176 0x3a6c3bd857c803b)) (q (w 0xec1ee835b0232 0x1edc54a897b110a 0x35f4512829f0562 0x398c761896f157e) (w 0x2aa44bc8af10c46 0x1e7c000878d12e2 0x2ec00c8a2b003a 0x2d92014c0091436)))) (q (q (q (w 0x1740be8185018a 0x82409789a30052 0x2dd431189d51d86 0x25c4554803b000e) (w 0x286c3c6897915e2 0x64515801d0012 0x7601d86a10176 0xa601d80330d41)) (q (w 0x1c01485870039 0x48c099817c803b 0x39a45c187851c66 0x280a014c5870a5e) (w 0x25e4477896f157e 0x2e0c1768556806f 0x2dac3b88e6913aa 0x288401985870a5e))) (q (q (w 0xf7400383751452 0x1e344bc8af10076 0x2ec00c8a2b003a 0x2240628184807f) (w 0x3294097802916ca 0x3b0c2c389d51346 0x19040198b750c46 0x25c4554803b000e)) (q (w 0x743c6897915e2 0x286c05d80191456 0xea00ec03f0012 0x54400e8a210ff2) (w 0x2605d80010012 0x14a00ec0bb026e 0x14ec00080070146 0xe441af8009143e)))))) (q (q (q (q (q (w 0x287c4bd88cf003a 0x243c6897915e2 0xa650c80bb0002 0x20c3db802d1ab5) (w 0x28641be8a230eea 0x97c0148a210b2a 0x2ec0008789000e 0x17444734029803a)) (q (w 0x35c04880af1d7e 0x1cbc4428001004e 0x2a9c4b88aa912f6 0x25bc55f81990f3e) (w 0x132c0f684fe804f 0x223c6148d47120a 0xaa416688b70f7e 0x14c58782250162))) (q (q (w 0x98430d8e63004e 0x1cbc0038a210332 0x2afc4b88aa912f6 0x1e344bc8af112de) (w 0x287c29d80bb0002 0x743cf87cd0012 0xa41d380290ff2 0x7605d80090b46)) (q (w 0x9e4748fbd184d 0x1b043628053000d 0x600080bb003a 0x145158009021e) (w 0x242d980bb0002 0x11ca000c0bb0002 0x1a041848b370efa 0xe0c1c940078002)))) (q (q (q (w 0x2bc45fc8cad0026 0x25ec4bc84f7119e 0x7ec02987931b56 0x13142e68b6b13aa) (w 0x310c51488ed0c0e 0x2600c8a2b0002 0x2451e8dad13ad 0x199c06a80071886)) (q (w 0x2dac06f8025026a 0x28a447685f90b9a 0x231c51080010032 0x28a443c80011452) (w 0x1e5148879026e 0x2a0c15080010609 0x2a8c07982d506ca 0x439187850cc6))) (q (q (w 0x1f2c2a883f88013 0xe46df40138002 0x286c51280691442 0x1d6c3b18013103e) (w 0xc2400484730a3e 0x18439187ed0df2 0x28a4000802f0d02 0xbc50d4013826e)) (q (w 0xa63628188803b 0x273c01487ef1379 0x4c00e8a290032 0x28a40038c7b000e) (w 0x4c014801c800f 0x222434a82648053 0x40cb83bf197e 0x275c6058b08805b))))) (q (q (q (q (w 0x3a4c2018b7f005a 0x173407b80db0292 0x188c66c89830672 0x214c29d872303d2) (w 0x25bc55f897b110a 0x1b143c9897915e2 0x86c37c8a370002 0x4c00387ef0052)) (q (w 0x645158a29003a 0x289c09b8a292026 0xf12003ca290fd6 0x4184826313f6) (w 0xe5c0e64013863a 0x1df400983428053 0x4a41a44013919a 0xd3c21e402d863e))) (q (q (w 0x401640338002 0x3dd415781d2805b 0x21042f28e07195a 0x26247e540398f3e) (w 0x3dd415781a90956 0xb1201dc6c50f3e 0x25e4578896f154e 0xfe3c7897b10a6)) (q (w 0x16a2021c66703ed 0x174443e8ba10d72 0x193c30c819900be 0x2aa430d8ee91cc6) (w 0x2bc44b78abf12e2 0x4a022c79f12f2 0x1edc09a8025166e 0x26ec0008681000e)))) (q (q (q (w 0x1ca463c8ecc8027 0x1edc4dd81b500d2 0xe8c510404d8002 0x14600081b500d2) (w 0x1442c0863d0099 0x4c02186c5000e 0x10e0008a1f0a5e 0x2884028c1ef0185)) (q (w 0x199c0fb8013036a 0x2892029c001000e 0x11e409d843708ae 0x5f40e4805d1536) (w 0x1d843ab8403026a 0x142432d40638002 0x159c5588611015a 0x148412280630286))) (q (q (w 0x10a445387870eca 0x82c62f86030822 0x4d46b184a30e46 0x18e00089810b2a) (w 0x11e421b82311449 0x16d42018a2b0f3a 0x14cc18f81b31baa 0x2243c3800f0b9a)) (q (w 0x4003805d00fa 0x50c3f88d5a80bb 0x268c109805d02fa 0x18c4ea8c791aa2) (w 0x2afc47780530b2a 0x25bc4bc88cf154e 0x4d4362878f12f6 0x199c4dd81f7036a))))))) (q (q (q (q (q (q (w 0x10c00980070f6e 0x194450a40138002 0x7c59040438002 0x233c1708fbd15a6) (w 0x1e3c4b78aa712f6 0x64a029c4371cb6 0x1a43408a210066 0x7d401c405d8002)) (q (w 0x2afc578805d13aa 0x25c44b789791552 0x1c33380690f1e 0x286a01cca210026) (w 0x2a9c578802f058a 0x25ec4b7897910a6 0x4c01c805d8f1e 0x1a545bf40399442))) (q (q (w 0x73c11382650036 0x1b144b78abf110a 0x25ec42983391306 0x185401d401b8f1e) (w 0x23bc4b88aa90cf6 0x1e3c03a803712f2 0x364201dc0010d8a 0x2fb445186230036)) (q (w 0x2bc44b78abf0f3e 0x1e3c03a803712f2 0x286c01d85d10d8a 0x1c3338069005e) (w 0x6c3248fca8037 0xec2e68e930806 0x25e44778a1f0cce 0x1b1400380690f1e)))) (q (q (q (w 0x4328802f1436 0x6e0098a210072 0x6c4ea85e50075 0x199c034802f1436) (w 0xe45108013000e 0x6e0098a2100ba 0x213c2f68d290ef5 0x31e401bc01f186a)) (q (w 0x289450c83cf03e6 0x1edc33380090ff2 0x233c50f863d13aa 0x1e3c4b78abf12f6) (w 0x6c0008069000e 0x246ba40398026 0x14ec50f80670072 0xe540c840098036))) (q (q (w 0x25c45548fbd00a6 0xe63c7896f154e 0x1c641bf868b07f1 0x1bbc1508f9904aa) (w 0x199c51280ab0a9e 0x194439183ab000e 0xee00083090d02 0xe456981fd05e1)) (q (w 0x199c01d8fbd086e 0x2a9c4b88aa90a76 0x1e3c4bc88ef12de 0xcc50c8197000e) (w 0x1c8c02b80010d02 0x1944003878f0c82 0x40218a1b0c06 0x339c01b40399ab6))))) (q (q (q (q (w 0x1edc48881f318f2 0x25bc55f897b119e 0xde3cf89d50f1e 0xa244ae804b001d) (w 0x19c4016804b8c02 0xc2401b8a19069e 0x1a0400387230cce 0xde01c8d5b0002)) (q (w 0x3c1a786710a7d 0xdfc63c81731432 0x1bbc5158f990076 0x35d4055823b0fca) (w 0x286c01b86b10d72 0x1e3c4b88aa9005e 0x1edc33386810012 0x400d8013000e))) (q (q (w 0x213c2f6877a8013 0xbbc174801f186a 0x1edc48881f318f2 0x1c3338e3d13aa) (w 0x1b1450f863d00d2 0x286c729897b119e 0x4c000853b00ce 0x286a01bc0090036)) (q (w 0x6c71e804309c6 0x6e01b80130012 0x214c4ea865d0039 0x2400d878f12f6) (w 0x12a004c0370026 0x1a0401683090ce2 0x289a009c0010e46 0x188c2ec40098012)))) (q (q (q (w 0x216c02a82dc8037 0x17842e8805f070a 0x188c1e88b4b0036 0x2e2c504401d8f3e) (w 0x287c00486db0002 0xe60cb801c806f 0x7e401c8c790035 0x289450d8a2108ba)) (q (w 0xbc0ad80170f6e 0x1fcc003879f0012 0x2074004401b8012 0xdc00dc01b0073) (w 0xdc33c8008806f 0x1d5c1428cd4806f 0xe43f9876b1442 0x26ec2cd80070db6))) (q (q (w 0x3f5a003c0010012 0x378c16e8977043e 0x2a5c38588a30936 0x25340fc861303b2) (w 0x10dc03a82010c36 0x1a01cc79f0d7a 0x2a641f140078036 0x5c512802f0026)) (q (w 0xdc0048a191066 0x1ee40008007036a 0x2cdc4dd40078012 0x23412e40098002) (w 0xe5c0754013801e 0xe8c034401b93d2 0x289a01bca27005f 0x40da403b800a)))))) (q (q (q (q (q (w 0xeb201bc0370087 0x4c3bc805b0636 0x1b841848b3108e6 0x4e00086810e46) (w 0x12e30d879f04a1 0x15c4025801b14b5 0x2413180131452 0x1c00286810612)) (q (w 0x298a00dc001006e 0x1b144b8896f050e 0x154c291879f0f1e 0x287409b81770b46) (w 0x28ac2af80070cce 0xdc00380050036 0x40da8a271376 0x1e3c05289788037))) (q (q (w 0x1450e8a2b0b4e 0x6e003801b005e 0x1451581c11451 0x28643f78007143a) (w 0x206c242401b8036 0xbe0008ae31552 0x1ffc00dc01b144d 0x12e66a8a2a806f)) (q (w 0x81c6e6890d001d 0x12a029c001025a 0x1c3db85530fc2 0x6c3fa80371432) (w 0x762f2801c8037 0x4e0008b370025 0xd1a01bc0010691 0x41a5404b8002)))) (q (q (q (w 0x15e000865080ab 0x4a202dc0010241 0x4098405d8002 0x196000813c80c7) (w 0x2f62035c001063d 0x438140718002 0x1d6000872280e7 0x1ca203bc0010639)) (q (w 0x458d40798002 0x1fe0008b8a80fb 0xeb2040c0010eed 0x440b40858002) (w 0x23600088188113 0x20c2047c0010849 0x443740918002 0x27e0008300813b))) (q (q (w 0x2362051c00111d9 0x41ac40a58002 0x2ae000890a8153 0xcfa056c0010409) (w 0x44a340af8002 0x2e6000863c8163 0x264a05dc001130d 0x44d340bd8002)) (q (w 0x30e000867c8183 0x2da062c00113d5 0x433d40b78002 0x32e0008aa08193) (w 0x842067c0011545 0x446340d38002 0x35e000898081ab 0x2d8206cc00106a5))))) (q (q (q (q (w 0x409640db8002 0x38e000813481bf 0xeaa074c0010765 0x41ab40eb8002) (w 0x3ce000868081e3 0x2cda012c0010049 0x41a740f78002 0x46000801081f3)) (q (w 0x8ca080c001046d 0x437041078002 0x42e00082628213 0x3f2087c00105ad) (w 0x421340fd8002 0x44e000841c8223 0x16fa000c00105c5 0xdb442c80b3009e))) (q (q (w 0x7ac16e888f0dae 0x179c1ca83851b0a 0x141c1b3404f8baa 0x2aa46bd82dd109e) (w 0x1e344b78abf12e2 0x1f440428c668167 0x43c14187070e32 0x21600380750df2)) (q (w 0x2f941c283950199 0x96a066c371187e 0x1a9c7b680cd0582 0x2087cbe50e0e) (w 0x13a000c00701ee 0x203c1f580ed0b96 0x152027c5e703fa 0x1a0c01886ef177e)))) (q (q (q (w 0x1c03a87550eb2 0x2aa4544802e80ab 0xdfc01741158f3e 0xbe55485d50a0e) (w 0x2bc0008d751869 0x275463c85370bd6 0x3dc0858a290212 0x1d407983090026)) (q (w 0x1fcc5138007143a 0x64dd801b1442 0x16c04a80e71345 0x233c4dd853702a6) (w 0x289435d878d12f6 0x1fcc51380010206 0x404a009c01b1442 0x31e462a40958036))) (q (q (w 0x4c4ea80951452 0x1aec3c689711552 0x1fcc5138103144a 0x28840008007143a) (w 0x149c00840138036 0x3cb44c4811d027e 0xfa438480b30bce 0x2aa45718be5187e)) (q (w 0x28a41e78c810f3e 0x1f3433381970fda 0x25ec46789710d8a 0x25e4477896f157e) (w 0x28740098a1b1ca6 0x28843f98a27000e 0x185a008c0010036 0x2545148c790bd6))))))))) (q (q (q (q (q (q (q (w 0x1c50e801113aa 0x6c51087f3144e 0x460098a1b0002 0xf4408780851451) (w 0x289411e86630d8e 0x394c4b78abf0022 0x40098a1b0d8a 0x6c51087f3144e)) (q (w 0xf446a2804e8003 0x5451281f11346 0x27544bd88cf0206 0x1e3c4b881150bd6) (w 0x1fcc51383dd0002 0x1fb4514830901e6 0x1c50e801b1442 0x31c46a28c268023))) (q (q (w 0x1e7c1e881e707d2 0x2afc554897b119e 0x179c3cf802f12de 0x43c78971022a) (w 0xc2407987f3144e 0x6c51087ed1452 0xa82009c007143a 0x33c16a803101d6)) (q (w 0x1540098a250cc6 0x4542f589d50022 0xc243f68a290f3e 0x25c4554807501e6) (w 0x289c0038a1d0f1e 0x4600d8a210fe6 0x79c1f48d450115 0x25ec42988cf07a2)))) (q (q (q (w 0x1e7c3c789711552 0x400880951452 0x6c51087f3144e 0x288471e8007143a) (w 0x16cc09c40018036 0x6c51080070002 0x28ac00281388003 0x6c0038a210002)) (q (w 0x1e03b82a08003 0x3352008c03d14ad 0xe8c5134013803a 0xda00aca211432) (w 0x6e03980650202 0x16c0318b291d45 0x163c59180990302 0xf74021401d8002))) (q (q (w 0x94c07c80a0805f 0x10ac00a4031810e 0x41c01882a0806f 0x3c02b804b00ee) (w 0x3a405880330202 0x268a018c07301f2 0xf1c578810d1d86 0x321c7438cbd12f2)) (q (w 0x188c07480311436 0x407c8a2313aa 0x27c228800e8063 0x366c6438707018a) (w 0xa746a9837f0d62 0x7d42f286231aca 0x43cf80f90062 0xce080800e8063))))) (q (q (q (q (w 0xbc01b80311439 0x10a018ca21002a 0xc400a83dd011e 0x2ee2018ca210002) (w 0x193c55689330cde 0x2ab41ea80b6807b 0x7a43118bc71aca 0x65c51485530f3e)) (q (w 0x188c01e404f87ba 0x28a43cf852b03d2 0x15c40128a2309fa 0x14ec02780010a76) (w 0x5401887ef005e 0x565138a1f1442 0x26f451480c719a9 0xd407880bb1412))) (q (q (w 0x193c06c89328063 0x37ac53a403d8d6a 0x13e0008a3514a6 0x286c5ff82010079) (w 0x154c5148a1d144a 0x282400b804f1432 0x3c43bf879b0b1a 0x540188071006a)) (q (w 0x288450f86230002 0x6fa018c0150fd6 0x350201ecd69164e 0x1c4297858500ae) (w 0x1fd400a404f8002 0x23c03f40318062 0x5401884d90002 0x16e04789ba80ab)))) (q (q (q (w 0x2a02ac0551435 0x16a005c01501b6 0x282406181af030a 0x9ac0118e330016) (w 0x1c402b80d3009e 0x1614297877f0062 0x402a8463002a 0x28c59380fe8017)) (q (w 0xc43e6803d00b6 0x2c3f58001002a 0x2e02a8463002a 0x28a4011cdeb1439) (w 0x2c00a8a190fd6 0x4018808f005e 0x3a005ca1f1442 0x1e4060806f0896))) (q (q (w 0x166405f8f610866 0x44c0038090801f 0x289a003c311024a 0x2414116401580da) (w 0x398c7eb8e9b004e 0x33b4553894b15e2 0x25e41e587091552 0x30fc565897112de)) (q (w 0x186c359865f0f16 0x451180278f3e 0xf60008a228063 0x286c10180450f15) (w 0x24c04c89a3190e 0x407b8a25000e 0x1e7c30d8be913aa 0x286401889bb0046)))))) (q (q (q (q (q (w 0xc60058037144e 0x2afc5788d810b91 0x25c44b789791552 0x288c10080270f1e) (w 0x43cf861b1432 0x289c01b800b0062 0x26a022c7ff0063 0xbf459a84c10a0a)) (q (w 0x24406980811a82 0x1d64000801b00ae 0x1c42cb83070eae 0x1edc128803501e2) (w 0x1d5c08080bc8037 0x407887e30152 0x13c00d8a18809f 0xd43cf861b1376))) (q (q (w 0x16a43778bb6809f 0x13c4383887d0e72 0x3d43ae894d00be 0x289450d865f0d6a) (w 0x1565ed879f0c36 0x24402582fd06fe 0x3452025c03d00ae 0x10dc02a894d0c26)) (q (w 0x289450d82ff0d6a 0xf4557804b00ee 0xd40788071002e 0x186c3cf801b0402) (w 0x13c3cf861b04a2 0x114018800b1432 0x6c0118a188037 0x1c44514401b808a)))) (q (q (q (w 0x169470e40318016 0x6c2af8a29064e 0x37fc0188a2f14ae 0x306a018c0010016) (w 0x360416d850301de 0x288c4dd8b0f004e 0x1cc29d879f0c36 0xd6000846300ae)) (q (w 0x2afc0cc80e10329 0x25e45788e6312de 0x1e3c4b88aa90f3e 0xd450d40458c36) (w 0x9c6c0804104a2 0x1141f08a231f32 0x6645468cc51cc6 0x2aa455f88ef15e2))) (q (q (w 0x1e3c4b8896f12f2 0x43cf800b0c36 0xc400d8a19144e 0x289c022800a804f) (w 0x9cc06440358402 0xd451a8a390d82 0x2c00d861b004e 0x168a013c0010062)) (q (w 0x2c2af8a230d82 0x344452b40358002 0x167a01ac79f006a 0x451a8a390d82) (w 0x157c0188027006a 0x1ffc013c01b0016 0x36c05687e28063 0xad40468242806b))))) (q (q (q (q (w 0x1f8c05480350eae 0x407180db0b2e 0x9c00d86e71376 0x14c0d889a2806b) (w 0x2241288a1b144a 0x26ec00080170b36 0x2c30d803500fe 0xc43cf80270036)) (q (w 0x128c2628012806b 0x289402b8b7b05b6 0x186c100879f04a2 0x2c03880170b2e) (w 0x286c01c8a248027 0x6c00580350026 0x28640188027002e 0x8c2af8e708027))) (q (q (w 0x4e50c800b0026 0x67a00dc137144d 0x25c44bc8aa915e2 0xbc3cf861b0f1e) (w 0x289c0058013006e 0x2e51080130fea 0x113c02c81530065 0x10cc5918099003a)) (q (w 0x3dc2c5800d0a2e 0x4e3598046801b 0x270c00ec0f70105 0x26ea011c0730172) (w 0x9e5148a1f01aa 0x287c29785810099 0x8e0058023005f 0x8c0008067190d)))) (q (q (q (w 0xba011c53b0016 0x8c3608a1f0172 0x8e01e800b004e 0x9e51487ed0015) (w 0x4447a580ab0ac5 0x162c07b80df0416 0x3607d800c805f 0x30fc308802f13a9)) (q (w 0xbe00583d11d9e 0xbc000800d190d 0x2c82006c0270016 0x135431480cd0026) (w 0x24ac5f28c3f19ce 0x25bc55f8a9507a2 0x36044bd88cf003e 0x1e7c3c689711552))) (q (q (w 0x342d9401f807a 0x36011800b0c82 0xb04229825b0d5d 0x1bc40768b21144a) (w 0x17dc6db8d1d0946 0x8fc7a5865b0b9a 0x18a44d180df0a3a 0x2754383861109aa)) (q (w 0x3b3c5f28c3f0bae 0x25ec46783d11b32 0x2aa46c0896f157e 0x1e7c360878d12e2) (w 0x9c005858b007a 0x2c32085b3001a 0x2a006c9bb0046 0x36021800d0272))))))) (q (q (q (q (q (q (w 0x9c00681e7003d 0x35141f482b2803f 0xf4463b8df50592 0x25ec467879f03ce) (w 0x25bc55f89711552 0x1acc013800d0f1e 0x2a006c03d003e 0x360068a190ff2)) (q (w 0x289a00fc4490945 0x3600587f3001a 0x4da011c0730105 0x25bc55f855f18e6) (w 0x10c00680278f1a 0x3f40118c88805f 0x32c00f40318002 0x275200fc5170866))) (q (q (w 0xc40308a290052 0x19042d9800b01ca 0x1ce2018c00b0abe 0x130438b883904ea) (w 0x30401680811a4e 0x164c010806b00ba 0x218c3db80730a2e 0x39404b89c109ca)) (q (w 0x7a010c0010d62 0x110c082807b01ae 0x840128adb0062 0x394004802f0d7e) (w 0x157c01e800b0c82 0x28a2004c001001a 0x8c4f287ed0052 0x9451c80f70016)))) (q (q (q (w 0xac005401f9396 0x3400f8a57001a 0x2a1c00640098012 0x29a00fc00b0ff2) (w 0x2a9c31788bd19a2 0x343c7896f157e 0x197c00982e119da 0x1e7c4b88aa9152a)) (q (w 0x3401e878f12de 0x334420680dc8027 0x343178a7912be 0x843a08cec8043) (w 0x2a9c4b880131ec6 0x343c7896f157e 0x7c0044013807a 0x1b40064009944e))) (q (q (w 0x243608026803f 0x36021800d007a 0x3401e86c10025 0x265138009003e) (w 0x2600487f30015 0x38c04c8657001d 0x66a005c5930a2e 0x2a02006c0f70132)) (q (w 0x1a4009c0090fb6 0x5651480150012 0x289c00fc00900d1 0x6bc225809c8043) (w 0x141400784330926 0x3404c82db0946 0x1cc07b85990a06 0x72006cb2300ae))))) (q (q (q (q (w 0xd74110400f80e6 0x101c00481ef1b1a 0x20c510800d1436 0x4403980150cbe) (w 0x252c4b88a950006 0x1e344bc8af112de 0x3dc01e86b30042 0x922006c0091376)) (q (w 0x10dc203887718ca 0x286c0248815111e 0x2c667891f1a8a 0x31e41458a2103c2) (w 0x26ec07b800d13aa 0x25bc4678a951296 0x197c3c6897b12e2 0xc00880150f6e))) (q (q (w 0x24010803d0d66 0x3635982408017 0x288400ac0091ab5 0x8401e800b001a) (w 0x24515400b944e 0x20e459a80a4801b 0x14cc01682791b76 0x1cc00384df01a2)) (q (w 0x764dd80f7000a 0x76c2f2861d1ba5 0x2640c08143030a 0x14ec03e8463161e) (w 0x145c73b402181ee 0x288406580d70946 0x744ea8c790042 0x26ec58783510132)))) (q (q (q (w 0x14ec0058463144a 0x1400f80611452 0x24c003401d801a 0x3dc30e82591346) (w 0x288c743897915e2 0x27540078a210002 0x2c51289bb1436 0x740068005003e)) (q (w 0x1c541878738800f 0x268c27886ef0622 0x7ec79b8dab0f92 0x2aa469283970bca) (w 0x321c50d8e8712e2 0x740038a23144a 0x2c00f80611452 0x16000800d000a))) (q (q (w 0x6c23187e50169 0x14006801f0032 0x349401f8a1a800f 0x1c0068005003e) (w 0x1f840064005944e 0x32002ca19000a 0x4a002c0050fce 0x343ff801b0032)) (q (w 0x1f8400840079452 0xd747f7400b8012 0xe141018d711bba 0x80c07080050786) (w 0x25e4578897b119e 0x1400480690f1e 0xd746e78cfe801f 0x3c0f7861d1bba)))))) (q (q (q (w 0xb6c28184a3098a 0x25e41458af113aa 0x286c587878f00fa 0x289c02180691376) (w 0x2c00380731442 0x343f08009001a 0x6a003c00d0fca 0x640478789098e)) (q (w 0x340038001000a 0x404740079442 0x1f84513400b800a 0x54003800d001f) (w 0x1840288a28800f 0x1c0028a21003e 0x3e021800d001e 0x6450f803f1441))) (q (q (w 0x5c54c8a248023 0x440058a27000a 0x34003800f1442 0x14ec003c015143a) (w 0x1b0400180688017 0x14003800914ee 0xec0048a810002 0x687e10016)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h91 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z796,Z4033,Z796,Z796⟩,Z1653,Z2367⟩,⟨⟨Z174,Z3510,Z174,Z174⟩,⟨Z1027,Z4166,Z1027,Z1027⟩,Z1846,Z2588⟩,⟨⟨Z466,Z3690,Z466,Z466⟩,(R u120 Z1218 120),(R Z2035 u56 56),Z2797⟩,⟨⟨Z615,Z3870,Z615,Z615⟩,Z1501,Z2250,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z896,(R (R Z4056 u27 27) u91 91),Z896,Z896⟩,Z1754,(R u15 Z2391 15)⟩,⟨⟨Z262,Z3557,Z262,Z262⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1895 101),Z2636⟩,⟨⟨Z488,Z3735,Z488,Z488⟩,(R u121 Z1280 121),Z2064,(R Z2858 u117 117)⟩,⟨⟨Z684,Z3896,Z684,Z684⟩,Z1521,Z2269,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z930 u81 81),Z4104,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1787 u33 33),Z2435⟩,⟨⟨Z363,Z3609,Z363,Z363⟩,Z1129,(R u101 Z1939 101),Z2662⟩,⟨⟨Z510,Z3773,Z510,Z510⟩,Z1328,Z2126,(R u57 Z2926 57)⟩,⟨⟨(R u15 Z727 15),Z3929,(R u15 Z727 15),(R u15 Z727 15)⟩,Z1546,(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z149,Z3458,Z149,Z149⟩,⟨Z990,Z4130,Z990,Z990⟩,(R Z1817 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u1 Z415 1),Z3644,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1170 85),(R u101 Z1988 101),Z2687⟩,⟨⟨Z576,Z3823,Z576,Z576⟩,Z1440,Z2181,(R u121 Z2942 121)⟩,⟨⟨(R u15 Z780 15),Z3953,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1609,Z2343,(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,Z4039,Z815,Z815⟩,Z1726,Z2373⟩,⟨⟨Z178,Z3519,Z178,Z178⟩,Z1037,Z1865,Z2592⟩,⟨⟨Z472,Z3697,Z472,Z472⟩,(R u120 Z1224 120),Z2046,Z2823⟩,⟨⟨(R u15 Z621 15),Z3874,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1507,Z2254,Z3052⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,(R (R Z4063 u27 27) u91 91),Z901,Z901⟩,Z1758,(R u15 Z2398 15)⟩,⟨⟨Z287,Z3564,Z287,Z287⟩,(R u21 Z1080 21),(R u37 Z1907 37),Z2643⟩,⟨⟨Z495,Z3746,Z495,Z495⟩,Z1294,(R u57 Z2076 57),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z695,Z3907,Z695,Z695⟩,Z1529,Z2274,(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3420,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z942,Z4111,Z942,Z942⟩,Z1797,Z2450⟩,⟨⟨Z377,Z3615,Z377,Z377⟩,(R u21 Z1133 21),(R u37 Z1960 37),Z2675⟩,⟨⟨(R u15 Z517 15),Z3780,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1338,(R (R Z2141 u44 44) u58 58),(R u121 Z2930 121)⟩,⟨⟨(R u15 Z733 15),Z3933,(R u15 Z733 15),(R u15 Z733 15)⟩,(R u15 Z1556 15),(R u101 Z2322 101),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z155,Z3488,Z155,Z155⟩,⟨Z1008,Z4134,Z1008,Z1008⟩,Z1822,Z2547⟩,⟨⟨Z429,Z3653,Z429,Z429⟩,Z1187,(R u101 Z1998 101),(R u120 Z2691 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3833,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1449 21),(R (R Z2194 u44 44) u59 59),(R u121 Z2974 121)⟩,⟨⟨(R u15 Z784 15),Z3960,(R u15 Z784 15),(R u15 Z784 15)⟩,(R (R Z1628 u28 28) u64 64),Z2347,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3331,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z820,Z4043,Z820,Z820⟩,Z1732,Z2382⟩,⟨⟨Z183,Z3525,Z183,Z183⟩,Z1041,Z1869,Z2606⟩,⟨⟨Z476,Z3710,Z476,Z476⟩,(R u120 Z1228 120),Z2050,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z651,Z3879,Z651,Z651⟩,Z1513,Z2259,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3384,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z908 u17 17),Z4069,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1765,(R u15 Z2402 15)⟩,⟨⟨(R Z298 u69 69),Z3570,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1103 85),(R u37 Z1912 37),Z2647⟩,⟨⟨Z499,Z3758,Z499,Z499⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2096 121),(R u120 Z2901 120)⟩,⟨⟨Z714,Z3916,Z714,Z714⟩,Z1537,(R u37 Z2284 37),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z962 u17 17) u27 27),Z4115,(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,Z1801,(R Z2459 u64 64)⟩,⟨⟨Z402,Z3620,Z402,Z402⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R u120 Z2679 120)⟩,⟨⟨(R u15 Z530 15),Z3810,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1432,Z2161,(R u121 Z2934 121)⟩,⟨⟨(R u15 Z745 15),Z3943,(R u15 Z745 15),(R u15 Z745 15)⟩,(R u15 Z1563 15),Z2332,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z159,Z3495,Z159,Z159⟩,⟨(R Z1014 u28 28),Z4141,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1831,Z2560⟩,⟨⟨(R u65 Z443 65),Z3661,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1194,Z2011,Z2770⟩,⟨⟨Z598,Z3859,Z598,Z598⟩,(R u21 Z1458 21),Z2213,(R u121 Z2978 121)⟩,⟨⟨Z788,Z4022,Z788,Z788⟩,(R (R Z1632 u28 28) u64 64),Z2353,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3337,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z827 u79 79),(R (R Z4050 u27 27) u91 91),(R Z827 u79 79),(R Z827 u79 79)⟩,Z1749,Z2387⟩,⟨⟨Z187,Z3547,Z187,Z187⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1879 37),(R Z2616 u59 59)⟩,⟨⟨Z480,Z3716,Z480,Z480⟩,(R u57 Z1254 57),Z2055,(R u120 Z2839 120)⟩,⟨⟨Z674,Z3883,Z674,Z674⟩,Z1517,Z2264,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3390,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z924,Z4076,Z924,Z924⟩,Z1774,Z2420⟩,⟨⟨Z333,Z3599,Z333,Z333⟩,(R u85 Z1109 85),(R u101 Z1934 101),Z2655⟩,⟨⟨Z503,Z3763,Z503,Z503⟩,Z1315,(R u121 Z2109 121),(R u120 Z2908 120)⟩,⟨⟨Z720,Z3923,Z720,Z720⟩,Z1542,(R u37 Z2291 37),Z3166⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3447,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z981,Z4122,Z981,Z981⟩,Z1811,(R u128 Z2481 128)⟩,⟨⟨Z406,Z3637,Z406,Z406⟩,(R u85 Z1166 85),Z1983,Z2683⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z3817,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1436,Z2167,(R u121 Z2938 121)⟩,⟨⟨(R u15 Z749 15),Z3949,(R u15 Z749 15),(R u15 Z749 15)⟩,(R (R Z1600 u79 79) u91 91),Z2339,Z3263⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨Z1018,Z4151,Z1018,Z1018⟩,(R Z1842 u44 44),(R Z2566 u58 58)⟩,⟨⟨Z460,Z3668,Z460,Z460⟩,(R Z1206 u56 56),Z2026,(R u120 Z2790 120)⟩,⟨⟨Z609,Z3863,Z609,Z609⟩,(R u85 Z1481 85),Z2219,(R u121 Z2982 121)⟩,⟨⟨Z792,Z4026,Z792,Z792⟩,(R u128 Z1648 128),Z2361,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,(R (R Z4034 u27 27) u91 91),Z797,Z797⟩,Z1712,Z2368⟩,⟨⟨Z175,Z3512,Z175,Z175⟩,⟨Z1029,Z4167,Z1029,Z1029⟩,Z1848,Z2589⟩,⟨⟨Z469,Z3691,Z469,Z469⟩,Z1219,Z2042,Z2798⟩,⟨⟨Z616,Z3871,Z616,Z616⟩,Z1503,Z2251,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R (R Z4057 u27 27) u91 91),Z897,Z897⟩,Z1755,(R u15 Z2392 15)⟩,⟨⟨(R Z270 u5 5),Z3560,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2639⟩,⟨⟨Z489,Z3737,Z489,Z489⟩,(R (R Z1282 u81 81) u91 91),(R u57 Z2067 57),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z687,(R (R Z3902 u27 27) u91 91),Z687,Z687⟩,Z1524,Z2270,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3415,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z932 u81 81),Z4105,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1788 u33 33),Z2437⟩,⟨⟨Z369,Z3610,Z369,Z369⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z2663⟩,⟨⟨Z512,Z3774,Z512,Z512⟩,Z1335,Z2135,(R u57 Z2927 57)⟩,⟨⟨(R u15 Z728 15),Z3930,(R u15 Z728 15),(R u15 Z728 15)⟩,Z1548,(R u101 Z2313 101),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z150,Z3460,Z150,Z150⟩,⟨Z992,Z4131,Z992,Z992⟩,Z1818,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z417 1),Z3645,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1171 85),(R u101 Z1995 101),Z2688⟩,⟨⟨(R Z586 u28 28),Z3824,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1441 u91 91),Z2188,(R u121 Z2943 121)⟩,⟨⟨(R u15 Z781 15),Z3954,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1614,Z2344,(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z816,Z4040,Z816,Z816⟩,Z1727,Z2374⟩,⟨⟨Z179,Z3521,Z179,Z179⟩,Z1038,Z1866,Z2593⟩,⟨⟨Z473,Z3703,Z473,Z473⟩,Z1225,(R u120 Z2047 120),Z2824⟩,⟨⟨(R u15 Z622 15),Z3875,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1510,Z2256,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3376,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z903,(R (R Z4064 u27 27) u91 91),Z903,Z903⟩,(R Z1760 u97 97),Z2399⟩,⟨⟨Z288,Z3566,Z288,Z288⟩,(R u21 Z1081 21),(R u37 Z1908 37),Z2644⟩,⟨⟨Z496,Z3747,Z496,Z496⟩,Z1296,(R u57 Z2080 57),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z697,Z3909,Z697,Z697⟩,Z1532,Z2276,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z943,Z4112,Z943,Z943⟩,Z1798,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z396,Z3616,Z396,Z396⟩,(R u21 Z1140 21),(R u37 Z1961 37),Z2676⟩,⟨⟨(R u15 Z519 15),Z3784,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1339,(R Z2142 u58 58),(R u121 Z2931 121)⟩,⟨⟨(R u15 Z734 15),Z3937,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1557,Z2325,Z3209⟩⟩,⟨⟨⟨Z156,Z3489,Z156,Z156⟩,⟨(R Z1010 u28 28),Z4138,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1824,Z2548⟩,⟨⟨(R u65 Z434 65),Z3654,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,(R u101 Z1999 101),(R u120 Z2692 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3835,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1452 21),(R (R Z2195 u44 44) u59 59),(R u121 Z2975 121)⟩,⟨⟨(R u15 Z785 15),Z4017,(R u15 Z785 15),(R u15 Z785 15)⟩,(R (R Z1629 u28 28) u64 64),Z2348,(R u128 (R u120 Z3301 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3333,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z821,Z4047,Z821,Z821⟩,(R Z1734 u33 33),Z2383⟩,⟨⟨Z184,Z3543,Z184,Z184⟩,(R u21 Z1044 21),Z1870,Z2610⟩,⟨⟨Z477,Z3712,Z477,Z477⟩,Z1235,Z2052,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z3880,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1514,Z2260,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,Z4070,Z920,Z920⟩,Z1770,Z2409⟩,⟨⟨(R u15 Z309 15),Z3589,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1104 85),(R u37 Z1913 37),Z2649⟩,⟨⟨Z500,Z3759,Z500,Z500⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2100 121),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z717,Z3917,Z717,Z717⟩,Z1538,(R u37 Z2285 37),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z968,Z4116,Z968,Z968⟩,Z1808,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z403,Z3632,Z403,Z403⟩,(R u21 Z1145 21),(R u37 Z1971 37),(R u120 Z2680 120)⟩,⟨⟨Z542,Z3811,Z542,Z542⟩,Z1433,Z2164,(R u121 Z2935 121)⟩,⟨⟨(R u15 Z746 15),Z3944,(R u15 Z746 15),(R u15 Z746 15)⟩,(R u15 Z1569 15),Z2333,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z160,Z3496,Z160,Z160⟩,⟨(R Z1015 u28 28),Z4145,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1837,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z446 65),Z3663,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1196,Z2016,Z2771⟩,⟨⟨Z599,Z3860,Z599,Z599⟩,(R u21 Z1462 21),Z2215,(R u121 Z2979 121)⟩,⟨⟨Z789,Z4023,Z789,Z789⟩,(R u128 Z1636 128),Z2354,(R u128 (R u120 Z3307 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R (R Z4053 u27 27) u91 91),Z883,Z883⟩,Z1750,Z2388⟩,⟨⟨Z188,Z3548,Z188,Z188⟩,(R u85 Z1060 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2618 u59 59)⟩,⟨⟨Z481,Z3719,Z481,Z481⟩,(R (R Z1256 u17 17) u27 27),(R u120 Z2056 120),(R u120 Z2840 120)⟩,⟨⟨Z677,Z3885,Z677,Z677⟩,Z1518,Z2265,Z3102⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z925,Z4077,Z925,Z925⟩,Z1775,Z2425⟩,⟨⟨Z336,Z3601,Z336,Z336⟩,(R u85 Z1110 85),(R u101 Z1936 101),Z2656⟩,⟨⟨Z504,Z3764,Z504,Z504⟩,Z1316,Z2117,(R u57 Z2923 57)⟩,⟨⟨Z721,(R (R Z3924 u27 27) u91 91),Z721,Z721⟩,Z1543,Z2299,Z3167⟩⟩,⟨⟨⟨Z139,Z3449,Z139,Z139⟩,⟨(R (R Z983 u81 81) u91 91),Z4123,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R Z1812 u97 97),Z2483⟩,⟨⟨(R u1 Z408 1),Z3639,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u120 Z2684 120)⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,Z1437,Z2168,(R u121 Z2939 121)⟩,⟨⟨Z777,Z3950,Z777,Z777⟩,(R (R Z1605 u79 79) u91 91),Z2340,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨Z164,Z3505,Z164,Z164⟩,⟨Z1020,Z4152,Z1020,Z1020⟩,(R Z1843 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z462,Z3670,Z462,Z462⟩,Z1213,Z2029,(R u120 Z2791 120)⟩,⟨⟨Z612,Z3864,Z612,Z612⟩,(R u85 Z1482 85),Z2220,(R u121 Z3026 121)⟩,⟨⟨Z793,Z4027,Z793,Z793⟩,(R u128 Z1650 128),Z2362,(R u128 Z3313 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3322,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z803,Z4035,Z803,Z803⟩,Z1723,Z2370⟩,⟨⟨Z176,Z3515,Z176,Z176⟩,Z1031,Z1851,Z2590⟩,⟨⟨Z470,Z3694,Z470,Z470⟩,(R u120 Z1221 120),(R u120 Z2043 120),(R Z2804 u117 117)⟩,⟨⟨Z617,Z3872,Z617,Z617⟩,Z1504,Z2252,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,(R (R Z4058 u27 27) u91 91),Z898,Z898⟩,Z1756,Z2394⟩,⟨⟨(R Z272 u5 5),Z3561,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1077 21),Z1905,Z2641⟩,⟨⟨Z491,Z3742,Z491,Z491⟩,Z1288,(R u57 Z2070 57),(R u120 Z2889 120)⟩,⟨⟨Z690,Z3903,Z690,Z690⟩,Z1525,Z2271,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3417,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z934 u81 81),Z4106,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1791 u33 33),Z2439⟩,⟨⟨Z373,Z3613,Z373,Z373⟩,(R u21 Z1131 21),Z1958,Z2667⟩,⟨⟨(R u15 Z513 15),Z3776,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1336,(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u15 Z730 15),Z3931,(R u15 Z730 15),(R u15 Z730 15)⟩,Z1550,(R u101 Z2316 101),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z151,Z3467,Z151,Z151⟩,⟨Z995,Z4132,Z995,Z995⟩,Z1819,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u1 Z420 1),Z3649,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1180,(R u101 Z1996 101),Z2689⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3825,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1442 u91 91),(R (R Z2191 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u15 Z782 15),Z3958,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1620,Z2345,(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z817,Z4041,Z817,Z817⟩,Z1728,Z2375⟩,⟨⟨Z181,Z3522,Z181,Z181⟩,Z1039,Z1867,Z2594⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,(R u120 Z1226 120),Z2048,Z2826⟩,⟨⟨(R Z643 u5 5),Z3876,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1511,Z2257,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z904 u17 17),Z4067,(R Z904 u17 17),(R Z904 u17 17)⟩,(R Z1761 u97 97),(R u15 Z2400 15)⟩,⟨⟨(R Z296 u69 69),Z3568,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1910 37),Z2645⟩,⟨⟨Z497,Z3749,Z497,Z497⟩,Z1305,(R Z2086 u33 33),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z698,Z3910,Z698,Z698⟩,Z1533,(R u37 Z2278 37),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z946,Z4113,Z946,Z946⟩,Z1799,(R Z2457 u44 44)⟩,⟨⟨Z400,Z3618,Z400,Z400⟩,(R u21 Z1141 21),(R u37 Z1962 37),Z2677⟩,⟨⟨Z521,Z3787,Z521,Z521⟩,Z1340,(R (R Z2143 u44 44) u58 58),(R u121 Z2932 121)⟩,⟨⟨(R u15 Z736 15),Z3938,(R u15 Z736 15),(R u15 Z736 15)⟩,(R u15 Z1561 15),Z2329,Z3211⟩⟩,⟨⟨⟨Z157,Z3491,Z157,Z157⟩,⟨(R Z1011 u28 28),Z4139,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1825,Z2551⟩,⟨⟨(R u65 Z437 65),Z3656,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,(R u101 Z2000 101),Z2693⟩,⟨⟨Z594,Z3854,Z594,Z594⟩,(R u21 Z1455 21),Z2198,(R u121 Z2976 121)⟩,⟨⟨(R u15 Z786 15),(R (R Z4018 u27 27) u91 91),(R u15 Z786 15),(R u15 Z786 15)⟩,(R Z1630 u64 64),Z2349,(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3334,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z822,Z4048,Z822,Z822⟩,(R Z1735 u33 33),Z2385⟩,⟨⟨Z185,Z3545,Z185,Z185⟩,(R u21 Z1046 21),(R u37 Z1873 37),Z2613⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,(R u57 Z1242 57),(R u120 Z2053 120),(R u120 Z2837 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z3881,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1515,Z2262,(R u128 Z3091 128)⟩⟩,⟨⟨⟨Z87,Z3386,Z87,Z87⟩,⟨Z922,Z4071,Z922,Z922⟩,Z1771,Z2413⟩,⟨⟨(R u15 Z317 15),Z3596,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u85 Z1107 85),(R u101 Z1932 101),Z2650⟩,⟨⟨Z501,Z3760,Z501,Z501⟩,(R Z1313 u58 58),(R u121 Z2102 121),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z718,Z3918,Z718,Z718⟩,Z1539,(R u37 Z2287 37),(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3445,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,Z4117,Z969,Z969⟩,Z1809,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z404,Z3633,Z404,Z404⟩,Z1154,(R u37 Z1972 37),Z2681⟩,⟨⟨Z547,Z3813,Z547,Z547⟩,Z1434,Z2165,(R u121 Z2936 121)⟩,⟨⟨(R u15 Z747 15),(R (R Z3945 u27 27) u91 91),(R u15 Z747 15),(R u15 Z747 15)⟩,(R u15 Z1573 15),Z2335,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3498,Z161,Z161⟩,⟨Z1016,Z4146,Z1016,Z1016⟩,(R Z1839 u44 44),(R Z2563 u58 58)⟩,⟨⟨Z455,Z3665,Z455,Z455⟩,Z1199,Z2020,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z600,Z3861,Z600,Z600⟩,(R u21 Z1467 21),Z2217,(R u121 Z2980 121)⟩,⟨⟨Z790,Z4024,Z790,Z790⟩,(R u128 Z1645 128),Z2356,(R u128 (R u120 Z3308 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3341,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,(R (R Z4054 u27 27) u91 91),Z894,Z894⟩,Z1752,(R u15 Z2389 15)⟩,⟨⟨Z190,Z3551,Z190,Z190⟩,(R u85 Z1062 85),(R u101 Z1889 101),(R Z2619 u59 59)⟩,⟨⟨Z484,Z3722,Z484,Z484⟩,(R u121 Z1268 121),(R u120 Z2057 120),(R u120 Z2842 120)⟩,⟨⟨Z678,Z3886,Z678,Z678⟩,Z1519,Z2267,Z3105⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3408,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z4078,Z927,Z927⟩,Z1782,Z2429⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3602,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1111 85),(R u101 Z1937 101),Z2657⟩,⟨⟨Z505,Z3765,Z505,Z505⟩,Z1319,Z2122,(R u57 Z2924 57)⟩,⟨⟨Z722,Z3925,Z722,Z722⟩,Z1544,(R u101 Z2304 101),Z3168⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨(R (R Z988 u81 81) u91 91),Z4124,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R Z1813 u97 97),Z2488⟩,⟨⟨(R u1 Z411 1),Z3641,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u120 Z2685 120)⟩,⟨⟨Z566,Z3820,Z566,Z566⟩,Z1438,Z2169,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z778 15),Z3951,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1606,Z2341,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z172,Z3506,Z172,Z172⟩,⟨Z1021,Z4153,Z1021,Z1021⟩,(R Z1844 u44 44),Z2583⟩,⟨⟨Z463,Z3680,Z463,Z463⟩,(R u120 Z1215 120),(R Z2032 u56 56),(R u120 Z2792 120)⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,(R u85 Z1487 85),Z2221,(R u121 Z3027 121)⟩,⟨⟨Z794,Z4031,Z794,Z794⟩,(R u128 Z1651 128),Z2365,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3323,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z814,Z4038,Z814,Z814⟩,Z1724,Z2372⟩,⟨⟨Z177,Z3517,Z177,Z177⟩,Z1036,Z1857,Z2591⟩,⟨⟨Z471,Z3696,Z471,Z471⟩,(R u120 Z1223 120),(R u120 Z2045 120),Z2806⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,Z1506,Z2253,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,(R (R Z4062 u27 27) u91 91),Z899,Z899⟩,Z1757,(R u15 Z2395 15)⟩,⟨⟨Z284,Z3563,Z284,Z284⟩,(R u21 Z1078 21),(R u37 Z1906 37),Z2642⟩,⟨⟨Z492,Z3745,Z492,Z492⟩,Z1293,(R u57 Z2074 57),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z694,Z3906,Z694,Z694⟩,Z1527,Z2272,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3418,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,Z4107,Z936,Z936⟩,Z1796,Z2444⟩,⟨⟨Z375,Z3614,Z375,Z375⟩,(R u21 Z1132 21),(R u37 Z1959 37),(R u120 Z2674 120)⟩,⟨⟨Z516,Z3778,Z516,Z516⟩,Z1337,(R (R Z2140 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u15 Z731 15),Z3932,(R u15 Z731 15),(R u15 Z731 15)⟩,Z1553,(R u101 Z2317 101),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z152,Z3475,Z152,Z152⟩,⟨Z1001,Z4133,Z1001,Z1001⟩,Z1821,Z2541⟩,⟨⟨(R u1 Z421 1),Z3651,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1182,(R u101 Z1997 101),(R u120 Z2690 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3830,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1445 u91 91),(R (R Z2193 u44 44) u59 59),(R u121 Z2945 121)⟩,⟨⟨(R u15 Z783 15),Z3959,(R u15 Z783 15),(R u15 Z783 15)⟩,(R Z1627 u28 28),Z2346,(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3328,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z818,Z4042,Z818,Z818⟩,Z1729,Z2379⟩,⟨⟨Z182,Z3524,Z182,Z182⟩,Z1040,Z1868,Z2600⟩,⟨⟨Z475,Z3708,Z475,Z475⟩,(R u120 Z1227 120),(R u120 Z2049 120),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z650,Z3878,Z650,Z650⟩,Z1512,Z2258,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z906 u17 17),Z4068,(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1763 u97 97),(R u15 Z2401 15)⟩,⟨⟨(R Z297 u69 69),Z3569,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z2646⟩,⟨⟨Z498,Z3756,Z498,Z498⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2093 121),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z713,Z3915,Z713,Z713⟩,Z1536,(R u37 Z2281 37),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z957 u17 17) u27 27),Z4114,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,Z1800,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z401,Z3619,Z401,Z401⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u120 Z2678 120)⟩,⟨⟨(R u15 Z525 15),Z3789,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1431,Z2145,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z743 15),Z3939,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1562,Z2330,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z158,Z3493,Z158,Z158⟩,⟨(R Z1013 u28 28),Z4140,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1830,Z2553⟩,⟨⟨(R u65 Z440 65),Z3658,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1193,Z2009,Z2753⟩,⟨⟨Z596,Z3858,Z596,Z596⟩,(R u21 Z1456 21),Z2205,(R u121 Z2977 121)⟩,⟨⟨(R u15 Z787 15),Z4019,(R u15 Z787 15),(R u15 Z787 15)⟩,(R (R Z1631 u28 28) u64 64),Z2351,(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3335,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z824 u79 79),Z4049,(R Z824 u79 79),(R Z824 u79 79)⟩,(R Z1737 u33 33),(R u15 Z2386 15)⟩,⟨⟨Z186,Z3546,Z186,Z186⟩,(R u21 Z1050 21),(R u37 Z1875 37),(R Z2615 u59 59)⟩,⟨⟨Z479,Z3715,Z479,Z479⟩,(R u57 Z1245 57),(R u120 Z2054 120),(R u120 Z2838 120)⟩,⟨⟨Z671,Z3882,Z671,Z671⟩,Z1516,Z2263,(R u128 Z3096 128)⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨Z923,Z4072,Z923,Z923⟩,Z1773,Z2414⟩,⟨⟨(R Z323 u5 5),Z3598,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),(R u101 Z1933 101),Z2651⟩,⟨⟨Z502,Z3762,Z502,Z502⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2106 121),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z719,Z3922,Z719,Z719⟩,Z1540,(R u37 Z2290 37),Z3158⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3446,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z972,Z4121,Z972,Z972⟩,Z1810,(R u128 Z2477 128)⟩,⟨⟨Z405,Z3635,Z405,Z405⟩,(R u85 Z1156 85),(R u37 Z1974 37),Z2682⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z3816,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1435,Z2166,(R u121 Z2937 121)⟩,⟨⟨(R u15 Z748 15),Z3946,(R u15 Z748 15),(R u15 Z748 15)⟩,(R Z1575 u27 27),Z2336,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z162,Z3500,Z162,Z162⟩,⟨Z1017,Z4147,Z1017,Z1017⟩,(R Z1840 u44 44),(R Z2565 u58 58)⟩,⟨⟨Z459,Z3666,Z459,Z459⟩,(R Z1205 u56 56),Z2022,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z602,Z3862,Z602,Z602⟩,Z1470,Z2218,(R u121 Z2981 121)⟩,⟨⟨Z791,Z4025,Z791,Z791⟩,Z1646,Z2359,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3351,Z61,Z61⟩,⟨Z895,(R (R Z4055 u27 27) u91 91),Z895,Z895⟩,Z1753,Z2390⟩,⟨⟨Z261,Z3553,Z261,Z261⟩,(R u85 Z1066 85),(R u101 Z1891 101),Z2630⟩,⟨⟨Z486,Z3733,Z486,Z486⟩,(R u121 Z1271 121),Z2059,Z2851⟩,⟨⟨Z683,Z3895,Z683,Z683⟩,Z1520,Z2268,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3412,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z929,Z4103,Z929,Z929⟩,Z1785,(R Z2432 u79 79)⟩,⟨⟨Z353,Z3604,Z353,Z353⟩,(R u85 Z1112 85),(R u101 Z1938 101),Z2661⟩,⟨⟨Z506,Z3769,Z506,Z506⟩,Z1325,Z2124,(R u57 Z2925 57)⟩,⟨⟨Z723,Z3928,Z723,Z723⟩,Z1545,(R u101 Z2310 101),Z3178⟩⟩,⟨⟨⟨Z146,Z3456,Z146,Z146⟩,⟨Z989,Z4125,Z989,Z989⟩,(R Z1814 u97 97),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z414 1),Z3642,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R u120 Z2686 120)⟩,⟨⟨Z567,Z3821,Z567,Z567⟩,Z1439,Z2170,(R u121 Z2941 121)⟩,⟨⟨(R u15 Z779 15),Z3952,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1608,Z2342,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z173,Z3509,Z173,Z173⟩,⟨Z1023,Z4165,Z1023,Z1023⟩,Z1845,Z2586⟩,⟨⟨Z465,Z3689,Z465,Z465⟩,(R u120 Z1217 120),(R Z2034 u56 56),Z2796⟩,⟨⟨Z614,Z3868,Z614,Z614⟩,Z1500,Z2222,(R u121 Z3028 121)⟩,⟨⟨Z795,Z4032,Z795,Z795⟩,(R u128 Z1652 128),Z2366,Z3318⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
