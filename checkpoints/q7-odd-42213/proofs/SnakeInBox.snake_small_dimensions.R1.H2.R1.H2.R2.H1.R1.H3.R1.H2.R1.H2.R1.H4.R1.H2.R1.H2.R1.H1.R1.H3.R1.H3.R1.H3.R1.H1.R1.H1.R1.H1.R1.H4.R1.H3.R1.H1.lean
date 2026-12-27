import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490121) (lf 155653) (lf 155653)) (node (lf 1859747) (lf 117661971955796) (lf 1859747) (lf 1859747)) (lf 125908377182341) (lf 123709890961569)) (node (node (lf 92919001325701) (lf 98965710602256) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 7315496973) (lf 8855504637150434525356)) (node (node (lf 117108257235091) (lf 125354929586206) (lf 117108257235091) (lf 117108257235091)) (lf 12282388631) (lf 51132995510293) (lf 1711436585126035516)) (node (node (lf 15944730714125) (lf 126455917625396) (lf 15944730714125) (lf 15944730714125)) (lf 139101174472861) (lf 68725987057755) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 138552827412566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 127008023109831) (lf 125909249589412)) (node (node (lf 1171471) (lf 10939990040) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 5436465167) (lf 8855513644349823500462)) (node (node (lf 17044108140563) (lf 1335363) (lf 17044108140563) (lf 17044108140563)) (lf 12148088985) (lf 990910679573102740) (lf 17248936127)) (node (node (lf 10551681742394114621454) (lf 15772074038) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 12953575611) (lf 139103053766869) (lf 3522847))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 11342749833) (lf 131956831289446) (lf 11342749833) (lf 11342749833)) (lf 12101532526851584983048) (lf 66527500755017)) (node (node (lf 7674638247921714299016) (lf 136349643374616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 53331750395977) (lf 1153054011731607728)) (node (node (lf 118209782161559) (lf 1925283) (lf 118209782161559) (lf 118209782161559)) (lf 12819341499) (lf 123709622509769) (lf 141304224751857)) (node (node (lf 18144022437905) (lf 138551351017536) (lf 18144022437905) (lf 18144022437905)) (lf 1441187619047702576) (lf 9298167940976811278492) (lf 3326257))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (lf 3288702989) (lf 1695949) (lf 68727060930605)) (node (node (lf 1220629) (lf 10469859356) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 123709085556881) (lf 2039929)) (node (node (lf 1261025489527685128) (lf 15302197348) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723839311925) (lf 9150593986187843240136) (lf 3416479)) (node (node (lf 106113677910173) (lf 16107044931) (lf 106113677910173) (lf 106113677910173)) (lf 46734143692805) (lf 1761439) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 14227955796) (lf 55528894275589) (lf 55528894275589)) (lf 1630279) (lf 1876069)) (node (node (lf 110511187435657) (lf 13087408144) (lf 110511187435657) (lf 110511187435657)) (lf 3288719375) (lf 15906513101) (lf 62129856897103)) (node (node (lf 86321931657349) (lf 136350046027806) (lf 86321931657349) (lf 86321931657349)) (lf 12953510069) (lf 186922681532436) (lf 139105067049149)) (node (node (lf 88521223397525) (lf 136351522422836) (lf 88521223397525) (lf 88521223397525)) (lf 139100905906333) (lf 68725987057749) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 15772418144) (lf 127005875314855) (lf 127005875314855)) (lf 8486430125394151096454) (lf 127008828350631)) (node (node (lf 96217938927759) (lf 105563317338136) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 16040730831) (lf 62129722499121)) (node (node (lf 30238650343447) (lf 14227767331) (lf 30238650343447) (lf 30238650343447)) (lf 16711688361) (lf 119311441748167) (lf 1958079)) (node (node (lf 88521357615255) (lf 12885450816) (lf 88521357615255) (lf 88521357615255)) (lf 105015911309471) (lf 139103322218709) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 876591) (lf 16108052592) (lf 876591) (lf 876591)) (lf 110514274869385) (lf 66528037642313)) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 62127843385361) (lf 2056371)) (node (node (lf 100615985488007) (lf 16644333688) (lf 100615985488007) (lf 100615985488007)) (lf 12819325107) (lf 119311441666201) (lf 141303956250849)) (node (node (lf 53328528793617) (lf 14228676692) (lf 53328528793617) (lf 53328528793617)) (lf 12953559201) (lf 15101288607) (lf 3473717))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (lf 4094009357) (lf 1695939) (lf 110016824881924623630434348)) (node (node (lf 46732801122323) (lf 10603487262) (lf 46732801122323) (lf 46732801122323)) (lf 169328817643540) (lf 132505178546321) (lf 2072827)) (node (node (lf 14563877013) (lf 16107503728) (lf 14563877013) (lf 14563877013)) (lf 68723570810925) (lf 9150593986187843141784) (lf 3547567)) (node (node (lf 123705863938201) (lf 16912449603) (lf 123705863938201) (lf 123705863938201)) (lf 97926090784102505085681668) (lf 193520556802128) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 138552693194836) (lf 125905692598437) (lf 125905692598437)) (lf 47833655336967) (lf 59930162274341)) (node (node (lf 7379454317793297612932) (lf 123154966773776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449468967) (lf 13758931085) (lf 16175194343)) (node (node (lf 117110136316053) (lf 12080021539) (lf 117110136316053) (lf 117110136316053)) (lf 12953510057) (lf 117112149942421) (lf 1153060609606910172)) (node (node (lf 8117414157133615939732) (lf 13087719478) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 68725987057693) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 126459138850916) (lf 127005875298439) (lf 127005875298439)) (lf 44535120453641) (lf 127008761233574)) (node (node (lf 1187857) (lf 116558433779736) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 13893165199) (lf 13577312605488510795824)) (node (node (lf 47832447000599) (lf 15033172003) (lf 47832447000599) (lf 47832447000599)) (lf 1116998272919437480) (lf 14430134423) (lf 17249050849)) (node (node (lf 87421577519247) (lf 117660629778496) (lf 87421577519247) (lf 87421577519247)) (lf 12819292335) (lf 139103322218653) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 1925293) (lf 16913358972) (lf 1925293) (lf 1925293)) (lf 972891882211819716) (lf 1958123)) (node (node (lf 1234000593027235859) (lf 105563585773596) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132504104607889) (lf 132505178595529) (lf 137454121795762)) (node (node (lf 6715326495144419672198) (lf 12215189558) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224227824150620029082) (lf 123709622493337) (lf 3195139)) (node (node (lf 53328528777241) (lf 15033983072) (lf 53328528777241) (lf 53328528777241)) (lf 581699) (lf 1843407) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 1053962173398220994) (lf 132507057823917)) (node (node (lf 29138736029701) (lf 100066161770526) (lf 29138736029701) (lf 29138736029701)) (lf 12148170917) (lf 14430150867) (lf 2056379)) (node (node (lf 50029859676187) (lf 105565196386356) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472891) (lf 14832853203) (lf 3293449)) (node (node (lf 123708011454617) (lf 123158724870216) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 1585320401323032608) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 14362173526) (lf 125906229436549) (lf 125906229436549)) (lf 113812943986823) (lf 13134568226422339960868)) (node (node (lf 95118293082253) (lf 136349106503696) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 8707854109071898083468) (lf 16175194287)) (node (node (lf 117110136283269) (lf 12885426211) (lf 117110136283269) (lf 117110136283269)) (lf 16711606441) (lf 990910679573217476) (lf 1153060608667254972)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 105181121517887267174711324) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3424613) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 136354743648356) (lf 92919941079177) (lf 92919941079177)) (lf 57729259970569) (lf 66527500755045)) (node (node (lf 82209907429036952849055752) (lf 126454038577176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11216124826914795126800) (lf 53331750412361) (lf 1153054011731837136)) (node (node (lf 87421443301511) (lf 15435874339) (lf 87421443301511) (lf 87421443301511)) (lf 1531963) (lf 123709622509781) (lf 17249018049)) (node (node (lf 1318945) (lf 12885778496) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 139103053652125) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3309943) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 972891882211819656) (lf 68727060930661)) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 123709085556937) (lf 843863)) (node (node (lf 13745439023113) (lf 13423149128) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311931) (lf 136904298930377) (lf 3293443)) (node (node (lf 53330676293657) (lf 15436636262) (lf 53330676293657) (lf 53330676293657)) (lf 1859779) (lf 14698602655) (lf 3244351))) (node (node (node (lf 110512261111943) (lf 83572547584016) (lf 110512261111943) (lf 110512261111943)) (lf 11611185293) (lf 7315529805) (lf 139104127590605)) (node (node (lf 46732801122309) (lf 109961766567966) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 14430134419) (lf 208915598770268)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138589) (lf 1794203) (lf 3522833)) (node (node (lf 319523) (lf 15772221512) (lf 319523) (lf 319523)) (lf 125907571875973) (lf 15101272225) (lf 3342663))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 7822338331541218279556) (lf 9445746396616225063072)) (node (node (lf 110511187370117) (lf 100065222246416) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 100344827939109294114897932) (lf 9298240007368015970476)) (node (node (lf 99516339626131) (lf 126454441230366) (lf 99516339626131) (lf 99516339626131)) (lf 12819292327) (lf 186923151433796) (lf 141304224768221)) (node (node (lf 51131384569883) (lf 12080472116) (lf 51131384569883) (lf 51131384569883)) (lf 103915996946589) (lf 53332555816989) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3293533) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196615) (lf 125359358771296) (lf 96218610196615) (lf 96218610196615)) (lf 127007486173319) (lf 1062975421309026468)) (node (node (lf 9961593105863934074886) (lf 11275534360) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226767) (lf 7449731143) (lf 1974385)) (node (node (lf 30238247673875) (lf 1597603) (lf 30238247673875) (lf 30238247673875)) (lf 16711590057) (lf 1761367) (lf 2105535)) (node (node (lf 10551816850933027127318) (lf 131953610063926) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12953575607) (lf 121510733455517) (lf 3178789))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 792726454291169416) (lf 136354877866086) (lf 792726454291169416) (lf 792726454291169416)) (lf 12101532530700077023240) (lf 66528037642341)) (node (node (lf 7674638256168252850316) (lf 138548666662936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 62128917192781) (lf 1153054011597390000)) (node (node (lf 100615985488019) (lf 16107044899) (lf 100615985488019) (lf 100615985488019)) (lf 12685107379) (lf 136904298930391) (lf 141304224751841)) (node (node (lf 35736342749209) (lf 13422362691) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047702560) (lf 9298167940976408625308) (lf 3375413))) (node (node (node (lf 40133852209159) (lf 3473785) (lf 40133852209159) (lf 40133852209159)) (lf 7315267629) (lf 1679555) (lf 68726792429645)) (node (node (lf 15944596496403) (lf 131951865233436) (lf 15944596496403) (lf 15944596496403)) (lf 6863008549520194945170) (lf 132505178579089) (lf 25233924200)) (node (node (lf 1261025489527668744) (lf 15436415078) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738221912093) (lf 8265118743802991411352) (lf 3449251)) (node (node (lf 123705863954585) (lf 16107724912) (lf 123705863954585) (lf 123705863954585)) (lf 55530236715013) (lf 1695903) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 15772319828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 47834058006599) (lf 59930430971973)) (node (node (lf 110512261177481) (lf 109960827043856) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 14027432077) (lf 62129856897071)) (node (node (lf 99516339658901) (lf 138549069316126) (lf 99516339658901) (lf 99516339658901)) (lf 12282405033) (lf 1531274456545656852) (lf 141304224653533)) (node (node (lf 103914654638229) (lf 138550545711156) (lf 103914654638229) (lf 103914654638229)) (lf 7084401006900703232156) (lf 53332555767837) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 131956428636256) (lf 127004935774343) (lf 127004935774343)) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 113810124972175) (lf 10201096216) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 14027448463) (lf 62129454063665)) (node (node (lf 47830836387863) (lf 14228414548) (lf 47830836387863) (lf 47830836387863)) (lf 16711688345) (lf 14564384967) (lf 140754267521214)) (node (node (lf 10805829787) (lf 13087801408) (lf 10805829787) (lf 10805829787)) (lf 12819325111) (lf 123709890928797) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380318609442) (lf 16643981419) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 119311039013063) (lf 893035)) (node (node (lf 1543675923) (lf 11275567132) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 62128917192721) (lf 1859795)) (node (node (lf 118208171532423) (lf 16912449571) (lf 118208171532423) (lf 118208171532423)) (lf 16845889723) (lf 136903762043033) (lf 141303956250817)) (node (node (lf 53330676293663) (lf 14362001475) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595480224) (lf 15101255887) (lf 3506485))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315365933) (lf 1794255) (lf 110016824868412175078228012)) (node (node (lf 15944596496389) (lf 10940039198) (lf 15944596496389) (lf 15944596496389)) (lf 169328347742228) (lf 8855446076609906966728) (lf 16980599003)) (node (node (lf 7969714099905612644488) (lf 16644374648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 1794139) (lf 3383707)) (node (node (lf 106113677893777) (lf 16913031292) (lf 106113677893777) (lf 106113677893777)) (lf 97926681079912863791333380) (lf 193520556802080) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 123159664394326) (lf 125906229469349) (lf 125906229469349)) (lf 98531217821735768159698950) (lf 1603340847951945796)) (node (node (lf 9887797121270329483268) (lf 125353990062096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 15906611405) (lf 132507192058063)) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (lf 12953510041) (lf 121510599237829) (lf 1153060609606910140)) (node (node (lf 8117414157133615939724) (lf 109963377180726) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356244535) (lf 68725718556749) (lf 3277083))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 15301697636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729259986953) (lf 130857387475110)) (node (node (lf 44532435656713) (lf 117657945423896) (lf 44532435656713) (lf 44532435656713)) (lf 62126769446957) (lf 1958095) (lf 13577312605488242360368)) (node (node (lf 84023517546408279781031942) (lf 15033720928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1116998272919437464) (lf 118211661586583) (lf 17249050817)) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (lf 12819292319) (lf 139103053717709) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 1532079) (lf 136355548954736) (lf 1532079) (lf 1532079)) (lf 7969930299079227113608) (lf 1925347)) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 114912858284177) (lf 991335)) (node (node (lf 7895918115861830975622) (lf 12886278208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 136903762026697) (lf 3227907)) (node (node (lf 53330676293661) (lf 15301640259) (lf 53330676293661) (lf 53330676293661)) (lf 1614019) (lf 15101190303) (lf 3522871))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 1679437) (lf 139104396091597)) (node (node (lf 46730922074117) (lf 105563719991326) (lf 46730922074117) (lf 46730922074117)) (lf 12685058213) (lf 14698586323) (lf 16846119099)) (node (node (lf 10404369013426366930962) (lf 12080144436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916399665309) (lf 16846135515) (lf 3326217)) (node (node (lf 8265006124671624773784) (lf 125357748158536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 112713432342661) (lf 15101305049) (lf 3260741)))) (node (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 15772336214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127008023060679) (lf 130307497435301)) (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 1695823) (lf 16040911055)) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711606425) (lf 990910679573217428) (lf 17249034479)) (node (node (lf 34636696870935) (lf 125356540198966) (lf 34636696870935) (lf 34636696870935)) (lf 35738356146207) (lf 123709890978005) (lf 3522845))) (node (node (node (lf 7231862348606289805445) (lf 3457381) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879653543) (lf 138553766936676) (lf 11879653543) (lf 11879653543)) (lf 57729796874249) (lf 57731273498697)) (node (node (lf 97316510998665) (lf 10201423896) (lf 97316510998665) (lf 97316510998665)) (lf 97318524493969) (lf 62127843434569) (lf 1153054011731837104)) (node (node (lf 100615985504407) (lf 15436374118) (lf 100615985504407) (lf 100615985504407)) (lf 4228358203) (lf 119311441764553) (lf 17248952545)) (node (node (lf 18144022470681) (lf 15772155968) (lf 18144022470681) (lf 18144022470681)) (lf 35738356260913) (lf 9298167940976811344076) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 972891882211803272) (lf 62129722662989)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 132505178579145) (lf 843831)) (node (node (lf 10330320810210796666888) (lf 14228455508) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860085) (lf 123709622395033) (lf 3318163)) (node (node (lf 53330676293649) (lf 876611) (lf 53330676293649) (lf 53330676293649)) (lf 1613893) (lf 1794207) (lf 3277119))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 6241755205) (lf 139104127590573)) (node (node (lf 83418980732527781374738436) (lf 116558836432926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228309015) (lf 14698569875) (lf 208915598770236)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 14698569883) (lf 3391763)) (node (node (lf 1351843) (lf 131954818023496) (lf 1351843) (lf 1351843)) (lf 125908377247941) (lf 15101206689) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 125358553464916) (lf 29140078338053) (lf 29140078338053)) (lf 8412634141899923931268) (lf 15504023779)) (node (node (lf 110512261111941) (lf 105562780467216) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 10604077086) (lf 117108525670547) (lf 117108525670547)) (lf 12282290327) (lf 1531274456545656852) (lf 141304224768189)) (node (node (lf 85837127663781805736280084) (lf 15772057652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971885) (lf 68725718605909) (lf 3293463))) (node (node (node (lf 4630683653) (lf 3342685) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 126458870415456) (lf 127005338443943) (lf 127005338443943)) (lf 127008023044231) (lf 129757741613220)) (node (node (lf 87420906365063) (lf 98966247473176) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 14027448519) (lf 62129722695761)) (node (node (lf 47830433718291) (lf 13422362659) (lf 47830433718291) (lf 47830433718291)) (lf 16711590041) (lf 188022327394326) (lf 2056431)) (node (node (lf 10551816850933027127310) (lf 136351656640566) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12953575599) (lf 139103053766813) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 483373) (lf 138553901154406) (lf 483373) (lf 483373)) (lf 12101532530700077006856) (lf 62129454227529)) (node (node (lf 7674638256168252850312) (lf 86871887822876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 62128917192777) (lf 2056419)) (node (node (lf 118208171532435) (lf 16107462768) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 123709622509721) (lf 141304224686305)) (node (node (lf 53328528793625) (lf 13423370312) (lf 53328528793625) (lf 53328528793625)) (lf 1441187619047604256) (lf 15101288663) (lf 3391797))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (lf 4094009381) (lf 1794253) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 136349911810076) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 132506252353737) (lf 17249018073)) (node (node (lf 10268893333) (lf 1376363) (lf 10268893333) (lf 10268893333)) (lf 68723839311917) (lf 9150593986187843240088) (lf 3482023)) (node (node (lf 88521223381137) (lf 16643981379) (lf 88521223381137) (lf 88521223381137)) (lf 55531042086981) (lf 1008926177661403294) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 131955623329876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 56630151028807) (lf 59930430971941)) (node (node (lf 110512261243017) (lf 116557896908816) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 14832738501) (lf 62129856700463)) (node (node (lf 117108525703317) (lf 1376291) (lf 117108525703317) (lf 117108525703317)) (lf 12282405017) (lf 119311307530437) (lf 141304224653501)) (node (node (lf 6936696433977169445004) (lf 105565330604086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808194401697964) (lf 68725987057741) (lf 3473689))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (lf 1646665) (lf 130857387704518)) (node (node (lf 96217938911367) (lf 13087473688) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622097) (lf 1695943) (lf 13577312605488510992464)) (node (node (lf 30238247673863) (lf 14362001443) (lf 30238247673863) (lf 30238247673863)) (lf 16711491737) (lf 14564384919) (lf 17249050873)) (node (node (lf 10805829783) (lf 109964048269376) (lf 10805829783) (lf 10805829783)) (lf 12819325087) (lf 139103322218701) (lf 3211559))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 1433773) (lf 16644923512) (lf 1433773) (lf 1433773)) (lf 114912455614601) (lf 909419)) (node (node (lf 1812111379) (lf 98966515908636) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 1859763)) (node (node (lf 118209782210711) (lf 16912769148) (lf 118209782210711) (lf 118209782210711)) (lf 12550824091) (lf 123709622493385) (lf 3162371)) (node (node (lf 18143888220177) (lf 14362894422) (lf 18143888220177) (lf 18143888220177)) (lf 1597507) (lf 1843415) (lf 3522869))) (node (node (node (lf 9740205138888510980100) (lf 3391869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7315234829) (lf 1925327) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 11275583518) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 8265082710607389065360) (lf 16980598971)) (node (node (lf 1269787) (lf 16912810108) (lf 1269787) (lf 1269787)) (lf 95509714816837451367415836) (lf 6241869851) (lf 3178761)) (node (node (lf 123705863938193) (lf 116561655005256) (lf 123705863938193) (lf 123705863938193)) (lf 97926681115943859833552900) (lf 1585320401323032608) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 125358687682646) (lf 125905424130181) (lf 125905424130181)) (lf 118211393167559) (lf 1603340847951945764)) (node (node (lf 86321394720901) (lf 9664552976) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 14832738445) (lf 132507192058031)) (node (node (lf 117108525670533) (lf 12214255651) (lf 117108525670533) (lf 117108525670533)) (lf 16711688375) (lf 121510599237781) (lf 1153060609606779068)) (node (node (lf 8117414155484147122316) (lf 116560447045686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356244511) (lf 68725718556701) (lf 3293467))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 15772450916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729796874309) (lf 1071983720075411622)) (node (node (lf 44533509398537) (lf 123155503644696) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446929) (lf 16040714383) (lf 13577312604388730732592)) (node (node (lf 87421443301523) (lf 15301640227) (lf 87421443301523) (lf 87421443301523)) (lf 1116998272919339160) (lf 14430036119) (lf 17249018097)) (node (node (lf 12819095707) (lf 125357211287616) (lf 12819095707) (lf 12819095707)) (lf 12819226783) (lf 121510330736797) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (node (lf 1925295) (lf 138554572243056) (lf 1925295) (lf 1925295)) (lf 936859236700815496) (lf 2056427)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497320616) (lf 132506252353743) (lf 991319)) (node (node (lf 1253401) (lf 1376323) (lf 1253401) (lf 1253401)) (lf 35738222026805) (lf 119311307448473) (lf 3252619)) (node (node (lf 35736342700049) (lf 15302418532) (lf 35736342700049) (lf 35736342700049)) (lf 1630403) (lf 1843359) (lf 3277117))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 5436448837) (lf 139104396091565)) (node (node (lf 46732801155093) (lf 10603749406) (lf 46732801155093) (lf 46732801155093)) (lf 12148056213) (lf 14295916691) (lf 2072701)) (node (node (lf 87421711769747) (lf 13087703092) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 1794259) (lf 3244301)) (node (node (lf 1335331) (lf 126457259802696) (lf 1335331) (lf 1335331)) (lf 125908377215173) (lf 15101304993) (lf 3293509)))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 131955757547606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118210990497927) (lf 129757741859012)) (node (node (lf 112710479093893) (lf 86871619387416) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 5436465223) (lf 16040911023)) (node (node (lf 7822230218758660702340) (lf 548899) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953493673) (lf 972894631594852500) (lf 2105595)) (node (node (lf 34636696838159) (lf 126456051843126) (lf 34636696838159) (lf 34636696838159)) (lf 34638307647519) (lf 139103322218715) (lf 3359007))) (node (node (node (lf 1105927) (lf 3506533) (lf 1105927) (lf 1105927)) (node (lf 11342766217) (lf 15435915366) (lf 11342766217) (lf 11342766217)) (lf 12101532530700077023300) (lf 66528037642343)) (node (node (lf 6493974569610265067656) (lf 15771828248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 62128917192783) (lf 1085498367919390896)) (node (node (lf 118208171548823) (lf 1925155) (lf 118208171548823) (lf 118208171548823)) (lf 4094124059) (lf 136903762043093) (lf 17248952513)) (node (node (lf 35736342749213) (lf 131954281152576) (lf 35736342749213) (lf 35736342749213)) (lf 35738221944865) (lf 8265136760400524181660) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 745551) (lf 62129722662957)) (node (node (lf 14161240211) (lf 125354795368476) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 114912724066449) (lf 712759)) (node (node (lf 1261025489527685140) (lf 14362673238) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738221977645) (lf 136904298930329) (lf 3326211)) (node (node (lf 88521357631641) (lf 1925187) (lf 88521357631641) (lf 88521357631641)) (lf 55530505183301) (lf 1761487) (lf 3326271))) (node (node (node (lf 92918464454789) (lf 10939924496) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 7315497029) (lf 130307497500845)) (node (node (lf 83418980840616371454885892) (lf 117658348077086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1396149973036613654) (lf 8043744303020015894674) (lf 208915598639164)) (node (node (lf 981886983952621714) (lf 123157382692916) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 1810525) (lf 3178773)) (node (node (lf 1368227) (lf 136352864600136) (lf 1368227) (lf 1368227)) (lf 117111747289221) (lf 123709890961617) (lf 3424585))))) (node (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 8412670172895966150788) (lf 8634112179769926238370)) (node (node (lf 92919001391241) (lf 9664225296) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 14832771277) (lf 1957999)) (node (node (lf 117110136283283) (lf 131951999451166) (lf 117110136283283) (lf 117110136283283)) (lf 855784546461073558) (lf 186923151433748) (lf 139105067180221)) (node (node (lf 85837127663781805736230924) (lf 131953475846196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971869) (lf 53332555767885) (lf 3375385))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 15033262176) (lf 100616656707719) (lf 100616656707719)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 96216999387271) (lf 100065759117336) (lf 96216999387271) (lf 96216999387271)) (lf 16040452239) (lf 1712335) (lf 62129722695729)) (node (node (lf 17044108140551) (lf 13423108168) (lf 17044108140551) (lf 17044108140551)) (lf 12953395353) (lf 14564384979) (lf 16846282943)) (node (node (lf 10551816850933027094542) (lf 138550679928886) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 12953575583) (lf 123709890928845) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3244399) (lf 2617434119) (lf 2617434119)) (node (lf 876589) (lf 16107044971) (lf 876589) (lf 876589)) (lf 119310502125765) (lf 66527500738633)) (node (node (lf 7674638256168252833928) (lf 10469269532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 53331750363153) (lf 2056403)) (node (node (lf 118209782145171) (lf 16643981347) (lf 118209782145171) (lf 118209782145171)) (lf 16845873339) (lf 136903762043081) (lf 141304224555201)) (node (node (lf 35736342749201) (lf 14227767363) (lf 35736342749201) (lf 35736342749201)) (lf 1441187618913386528) (lf 1843419) (lf 3424565))) (node (node (node (lf 40133852209157) (lf 3539321) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 1925325) (lf 110016382146554406048989228)) (node (node (lf 46730922074131) (lf 138548935098396) (lf 46730922074131) (lf 46730922074131)) (lf 169328817643556) (lf 123709085524113) (lf 17181909208)) (node (node (lf 10268876937) (lf 1925288) (lf 10268876937) (lf 10268876937)) (lf 68723839311901) (lf 9150562459341049888920) (lf 3514795)) (node (node (lf 106113677893785) (lf 16644595832) (lf 106113677893785) (lf 106113677893785)) (lf 55531042021381) (lf 1843297) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 136353669906516) (lf 95119098552453) (lf 95119098552453)) (lf 56630687899719) (lf 57731139018789)) (node (node (lf 6198790635083801870468) (lf 117657408552976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3154436111) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 117108257235077) (lf 1376419) (lf 117108257235077) (lf 117108257235077)) (lf 16711606453) (lf 121510330785989) (lf 139104127525053)) (node (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298023808194401632412) (lf 53332555702301) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 127005338427527) (lf 138553498501216) (lf 127005338427527) (lf 127005338427527)) (lf 40136939708425) (lf 130857387704486)) (node (node (lf 927837191354310790) (lf 109961363914776) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446959) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 47830433718279) (lf 14362632278) (lf 47830433718279) (lf 47830433718279)) (lf 864791196094234776) (lf 14430134471) (lf 17249050865)) (node (node (lf 10805829775) (lf 116561118134336) (lf 10805829775) (lf 10805829775)) (lf 105015642808479) (lf 123709890863261) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 1532077) (lf 16912449643) (lf 1532077) (lf 1532077)) (lf 119310502109321) (lf 1941739)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 123709085573321) (lf 1728691)) (node (node (lf 118209782145159) (lf 12080971828) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 136904298930389) (lf 3187075)) (node (node (lf 35736342732825) (lf 15033172035) (lf 35736342732825) (lf 35736342732825)) (lf 565315) (lf 15101255839) (lf 3359031))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (lf 11879686309) (lf 1794243) (lf 132507057823949)) (node (node (lf 46731190542357) (lf 98966650126366) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 8855446076609906966672) (lf 2056411)) (node (node (lf 32437673631771) (lf 100067638165556) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 1810651) (lf 3211529)) (node (node (lf 123708011454621) (lf 117661166649416) (lf 123708011454621) (lf 123708011454621)) (lf 117111747322053) (lf 193520556703776) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 127007486189767) (lf 1603338648727093284)) (node (node (lf 112709673787525) (lf 131951059927056) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 15906480269) (lf 16175194319)) (node (node (lf 117110136348821) (lf 12215148598) (lf 117110136348821) (lf 117110136348821)) (lf 12282306713) (lf 119311307415701) (lf 1139548160517701820)) (node (node (lf 8117414157133615890572) (lf 117659958689846) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356211759) (lf 105181121531399715726917660) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3391845) (lf 13221666949) (lf 13221666949)) (node (lf 11342766245) (lf 131956697071716) (lf 11342766245) (lf 11342766245)) (lf 44535120437257) (lf 62129454243941)) (node (node (lf 82209907429036952849072136) (lf 125354526933016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11215908654132681342992) (lf 1712209) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 15302156388) (lf 118207768879251) (lf 118207768879251)) (lf 1116998272785121432) (lf 972895731106496662) (lf 17249018081)) (node (node (lf 7010483411371519295630) (lf 126456722931776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7084410014100092207262) (lf 139103053717661) (lf 3260715))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 1925307) (lf 138555109113976) (lf 1925307) (lf 1925307)) (lf 972888033719779464) (lf 1941613)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 123709085573265) (lf 991287)) (node (node (lf 18143619768341) (lf 1597608) (lf 18143619768341) (lf 18143619768341)) (lf 35738222026781) (lf 136903762026649) (lf 3260675)) (node (node (lf 53328528744465) (lf 15435874371) (lf 53328528744465) (lf 53328528744465)) (lf 1728707) (lf 1794263) (lf 3211583))) (node (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (lf 12684992677) (lf 6241787981) (lf 132507057627309)) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 14698602707) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 109963242962996) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 2056411) (lf 3326223)) (node (node (lf 303139) (lf 13422649416) (lf 303139) (lf 303139)) (lf 117111478853765) (lf 15101272273) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (lf 127007083520135) (lf 129757741858980)) (node (node (lf 918828891648401540) (lf 10200834072) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 7449747535) (lf 131407143362735)) (node (node (lf 1237015) (lf 1597475) (lf 1237015) (lf 1237015)) (lf 16711688373) (lf 990909030104334484) (lf 2105583)) (node (node (lf 86440483642843358226989070) (lf 12214689846) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 11732412989545260630046) (lf 123709890977949) (lf 3490079))) (node (node (node (lf 1006706695) (lf 3539301) (lf 1006706695) (lf 1006706695)) (node (lf 11879653541) (lf 15772467302) (lf 11879653541) (lf 11879653541)) (lf 12101424440460528091144) (lf 62129454243913)) (node (node (lf 7674566190327676371080) (lf 131951596797976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 53331750412305) (lf 9445818464107209818288)) (node (node (lf 118207768879239) (lf 1335403) (lf 118207768879239) (lf 118207768879239)) (lf 4228341787) (lf 119311441764505) (lf 17248821441)) (node (node (lf 53328528793629) (lf 136352327729216) (lf 53328528793629) (lf 53328528793629)) (lf 11806208975238779502624) (lf 9298167940976811344028) (lf 3211569))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 132506252353741) (lf 1684412238180040758)) (node (node (lf 1261021641035644936) (lf 15033761888) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977629) (lf 136903761928345) (lf 3350935)) (node (node (lf 88521357631633) (lf 1597547) (lf 88521357631633) (lf 88521357631633)) (lf 55531042054213) (lf 14430101663) (lf 3350935))) (node (node (node (lf 110510650499205) (lf 11275468816) (lf 110510650499205) (lf 110510650499205)) (lf 15906218125) (lf 7315628109) (lf 139104127393965)) (node (node (lf 86321931657363) (lf 123155906297886) (lf 86321931657363) (lf 86321931657363)) (lf 12282388647) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 53332555817045) (lf 3277077)) (node (node (lf 1466531) (lf 138551887888456) (lf 1466531) (lf 1466531)) (lf 125907840311429) (lf 141302345474265) (lf 3457353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29660de83990785 0x296e4ce863d1345 0xd7c38b85b711c9 0x21844164a5d86a6) (w 0x21c437c4a5f8f16 0xe9412c4a618ec6 0x1cfc30143a18742 0x298e4378836874b)) (q (w 0x1e1c3b5881d0a49 0x3d41744a6582c2 0x29a643b881c94cf 0x1e1c535c8770f9d) (w 0x29be437886c94db 0x17ac37c8a719056 0x1d3c3d1820c94e7 0x18ba53ac0030e9a))) (q (q (w 0x4c40ae4a778d9a 0x19b401b840494f3 0x1bac38885190a36 0xd140be4a7b89e6) (w 0x5a53ec18f032e 0x146428d8037020a 0x1c44363851a94ff 0x2a0e37487109503)) (q (w 0x1472542c24105ed 0x2a2608c8a8787ee 0x1ab437c8a6f1099 0x2a3607682e89517) (w 0x4ac2924a8f86be 0xa7418182349523 0x26fc1968952846b 0x2a563968a829527)))) (q (q (q (w 0x26ba54bc9891316 0x2a664df89ad0aa6 0x2a6e2ab855f13d9 0x2a6c4fe8555141d) (w 0x22bc2a988b09537 0x27c254dca9b1182 0x27f254ec55f0aba 0x2a7654e8a2d0ab6)) (q (w 0x230445785591169 0x1ccc38a4a9d953a 0x21843cb4a9f8dd2 0x21bc3f147978f8e) (w 0x2a8e1958a929543 0x2a9639c872d1381 0x2a4c551832712d5 0x2a9e37487149527))) (q (q (w 0x20a2554c37b153d 0xc944b54aab90ee 0x1cb43734aad8642 0x2ac65178a2d155f) (w 0x23ba559c8610f8d 0x2ade4bd8ab58bc2 0x2ae63b388310bdd 0x1ccc4df4abb8fd2)) (q (w 0x204a55ecaa514ae 0x2b064158abf90de 0xc5c4c645058a0a 0xc9c4a84ac392a6) (w 0x22a2561cac30626 0x2b0c45388a30622 0x2aae555881c958b 0x1d84563c82b0be1))))) (q (q (q (q (w 0x18c2565c8131593 0x2b3e20d8acd8452 0x254c4d689b7131a 0x106c3184ad19362) (w 0x22bc56788a295a7 0x2b5645388b91166 0x1fa456bc8331061 0x2b6e55087c495b3)) (q (w 0x2b5c2f643bf877e 0x2b7e20d853695bb 0x228c45483291181 0x218440a4ae19526) (w 0x2b96437882a95c7 0x2622573c3ef0a31 0x2ab6556894f065a 0x172574c6e90e25))) (q (q (w 0x1cc45534aeb8456 0x2bbe31c8a2295db 0x235a578ca6b0fc1 0x1482579c8cd0222) (w 0x13943014af587de 0x2be61c883c495ef 0x27fa57dc6570e2d 0x4444a74afd8e5a)) (q (w 0x19b438c4aff92b6 0x1d6e3ad87849603 0x20223c2c7670f31 0x92c22f87b9104e) (w 0x2c0e08380168f33 0x1eea582c41d002d 0x146a3ddc24b0ebe 0xe1c38a4b0789e2)))) (q (q (q (w 0x42c08689789613 0x16dc28d4af395e6 0x168c2da84709617 0x2c3e0ee88ec961b) (w 0x2c464a7831712dd 0x2c44190830d12a1 0x115c2428458861b 0x2c4e43787c49623)) (q (w 0x279e4a489e7002d 0x2c564b28317133d 0x2c5e18b832d1349 0x2c662dc86730e31) (w 0x206458dc8330f95 0x2c7e28482eb163b 0x2c8641d8853102d 0x1482591c41d0a6d))) (q (q (w 0x2c961f785b5020a 0x2c9e45f8643116d 0x962594c2290c65 0x204c2844b2b8756) (w 0x2b2c2854b2d8ec2 0x2cc64198818965f 0x26c2582c3d51609 0x217a599ca1303e2)) (q (w 0x2cde3f28b3590c2 0x11c259ccabf10b9 0x1ee41254b3b8b4a 0x2cf62d48aec8f73) (w 0x2cfe4af832d1459 0x11c25a0c48f0d71 0x5a5a1c56f091a 0x21c247bc8eb11ee)))))) (q (q (q (q (q (w 0x2d1e1748b459566 0x16441b58b498dfa 0x2c3453f4b4b81da 0x2c36430887094ff) (w 0x2c0a5a6cb450df9 0x2d2c4bb8b038232 0x16cc24689ff0a3a 0x29fc46a856f08e2)) (q (w 0x2d3e0fe89f909e2 0x8ec11b828104b1 0x1bb43828959044a 0x123c2488b4b13fe) (w 0x25dc368857708e2 0xdc00b810701aa 0x23545a7851b0a32 0x27b427886e714fe))) (q (q (w 0x7f41ea89f9084e 0x1bf2140c62900b6 0xb417b45778b22 0x16cc243838f08b6) (w 0x11c400b83ef0a42 0xe3e36784f309ea 0xb6c382c5730da1 0xfdc1f7801708e2)) (q (w 0x2c0c1c7851d0a36 0xfbc08a8520871f 0x13d423880170b6a 0x2bd24fcca7f09e6) (w 0x13cc2388b4f8b6a 0x43c080801696a3 0x2d5656d82e896a7 0x25725abc32d12b9)))) (q (q (q (w 0x15f437e4b598452 0x14745a1851a96b7 0xbf25a9cb531687 0x13c45a94af195e2) (w 0x2d7639c89ae96a7 0x195c32c861f116d 0x1c04564886c96bf 0x16442628b5f1593)) (q (w 0x1cb439a88c3117e 0x226c45281d306be 0x228c53f8323046e 0x13c40fe88bd115e) (w 0x21b25afc6e115c2 0x2d861e18aa19542 0x256a5b1c22912b5 0x2d541e34b65865a))) (q (q (w 0xad40ed80e116ab 0x2da61fa862096cf 0x228a5b5c6f30da1 0x2d9c45f4b6d8632) (w 0x121c26d88790a42 0x2d9e1f7845b09ba 0xe3c53f811716a1 0xe3e119824d04a6)) (q (w 0x2b84451823d16cd 0x22942a986e106d6 0x2d4439688c296a3 0xc8c187838e96a3) (w 0xe3e2a981fd063e 0x1b9a5b3cb6d114d 0x229a5a8c55316a2 0x1b4417f8b6f8dba))))) (q (q (q (q (w 0x2d4423884f30dde 0x22cc4fc889b071e 0xf5420d84170aa6 0x22f4314805b03fa) (w 0x2d465b68b6e871f 0x2d44459842116bd 0xe3c314805b07aa 0x1ce4197438f8dce)) (q (w 0x2db60e5889c96bf 0xf5421384f114fd 0x10f25b8c05b03fa 0x8a45b74b7387b6) (w 0x1ff25bac8b31146 0x2de64168b7790c2 0x2df62f78b7b8886 0x1874310827b0d05))) (q (q (w 0x5e60bc819496ff 0x2e061ba838504b1 0x2e0e3b0886d0df9 0x17c45c2ca710df9) (w 0x1d8443686fa970f 0x1d8441b86129713 0x2e2e21e87fb106f 0xe3e1c7853d16e9)) (q (w 0x20ac43c81db0be1 0x1a0c13a87610182 0xe4281861f1026 0xf6c2018033005e) (w 0x230c2c488bd16fe 0x21bc3fd4b8d9162 0x2e3e281843d1026 0x2e3445b83df0c8a)))) (q (q (q (w 0x1cd445488bf098a 0xf5446185890e72 0x1cb420488b1085a 0x109c23084b1094a) (w 0x18a402d83d50a46 0x18725c6c42d071e 0x19e430f4b918cf2 0xb8437686d09727)) (q (w 0xddc1c48258972b 0x2cee2dc8b3a972f 0x1b423aec75f0eb9 0x93c171875f8dde) (w 0x13dc20180070d06 0x2e66191847116fe 0x123c5cdc2370c41 0x2e760fe83d51732))) (q (q (w 0x2e7e5ce82370c3d 0x22fa5d0c8bd0e6a 0x22dc3228ba38e6a 0x140a5d0c42d1742) (w 0x22da5d2c7611026 0x2e3c1ed83df1736 0x22c446185890812 0x13145d14b8f9742)) (q (w 0x10843148229171e 0x1b425c7c38f1166 0x13dc3798b9b85ba 0x1cb45c788a29743) (w 0x106c5ba4b8d971a 0x22da5bacb8d115e 0x1bac3684b8d8c42 0x162c07b8506971f))))))) (q (q (q (q (q (q (w 0x11c433f82589747 0x1c6438a86eb0dda 0x2e3259dcb3b172e 0x2e3628183db07be) (w 0x17c4572cae50f89 0x20542814ba785d2 0x2ea637e88710ec6 0x21c43b188151719)) (q (w 0x2e3620d88af0dfa 0xd845c686dd1165 0x8dc57088a7114a 0x18a437082290646) (w 0x228c1c788b10b12 0x2e3656c83c2871f 0x2dbc4594bab8bd6 0x1b9c395852b0606))) (q (q (w 0xe3c4614bad8dd2 0xe3e3158b75175a 0x2dd64b786dd12f5 0x2eb6373852b0646) (w 0x16c0fe829d0466 0x26d41ef89ac975f 0x2ece56085ea9763 0x4a44d883a711f9)) (q (w 0x299c17e86dd06c2 0x20443b587cf0722 0x2ed640c87670f96 0x26345dbc1d90bd5) (w 0x265c54888f1074e 0x1d8440e882b176a 0x162440888130ed6 0x3d42c484090a0e)))) (q (q (q (w 0x2ed629586e69023 0x204610f8baf1022 0x26345d7c32912a1 0x78453c88d89773) (w 0xcbc14a83cb0372 0x3d417281fd0466 0xca436e89b094f3 0xd841b58bb914f2)) (q (w 0x1e243e582e906a6 0x204c40c87610ece 0xba23b3c0f50a0e 0xca44ae4a7995ca) (w 0x1d9e2c4876695cb 0x26325ddc31f16e9 0x2efe4d88bbd8dba 0x2f064cd86591345))) (q (q (w 0x1b7450a86591439 0x1be432b861d1782 0x17ac415876110da 0x1b045dd8bbf03b2) (w 0x1d9c5d68233052a 0x158c223844b0bca 0x1cac37786e70a56 0x7f42f384ad1022)) (q (w 0xe3c314862b00b6 0x1bf23b3c58909fe 0x2b6c1e1481196c2 0x141a5b0c2e915b7) (w 0x13142f84bad81ea 0x129433b84709777 0x2efe1ea86c10d76 0x26d25e1c6dd12dd))))) (q (q (q (q (w 0x196430e897f06c2 0x2f1637c86fd0cae 0x17ac0ec8bad12e1 0x1d843b1882b102a) (w 0x16245e2886d10e2 0x2f1e33b86b8978b 0xd845e4cb850bd5 0x261c5e6c1d91797)) (q (w 0x112c5e28bc7137a 0x9642958563088e 0x1bbc37884710dce 0xc3c39584ad0caa) (w 0x179c1ea8303062a 0x2f162c484ff03fa 0x2f1e36082750d71 0x18ac3b3822d1789))) (q (q (w 0x109a3b3c38f0c52 0x1b9c2a98bc5895a 0x2ed402d83d51402 0x2f4629e86e6979f) (w 0x2f125e9c5e111f5 0x148c02d8bd587aa 0x1b744ca4bd7979e 0x154c5b1cb6317b3)) (q (w 0x2f3e5e786e717ae 0x2f5e35c8bc70d09 0x9623b3c767179d 0x2a8437d4bcf8de2) (w 0x2f761b083c717b7 0x1e42400c8331001 0x132c2f747918ed2 0x2f861ef850297bf)))) (q (q (q (w 0x21c25f1c0ef1199 0xf6c37c850b15c6 0x2f9630f86210cae 0x2d361b08b4d14cd) (w 0x2f9e4398b310a0d 0x2fa62c483610dfa 0x1d4c0014beb81ea 0x1e240b147538eaa)) (q (w 0x2fb60eb85f08eab 0x1aec36084890d09 0x2fbe32b86f88d0b 0x25fa5f8c4f716d5) (w 0x2d225f9c97707be 0x2d344a74bf586c2 0x12dc32b86bc97ef 0x2fee08f815c97f3))) (q (q (w 0x2ff64cd83df1325 0x25425ffc2ab0789 0x3842854c018426 0x1f4e3b487d29807) (w 0x10fe2f88b79087d 0x64a602c22504b1 0x3d41754c0782ee 0x302e3b487cc9813)) (q (w 0x2582606c31512a5 0xca44a74c0f8652 0x1314034843e9823 0x7644ac896910fe) (w 0xa7c14a80c112a6 0x1bc439c873504b2 0x119c24284910da2 0x100c04884f905b6)))))) (q (q (q (q (q (w 0xe41098217002e 0xf5430e861f07b6 0x10fe02d81fd0812 0x17c44ac84c512d1) (w 0x13145f64c1383b2 0x304c4d689bd110a 0x122414f82950182 0x1bc43418259092e)) (q (w 0x193c0fe87390e6a 0x1be443687611056 0x24427c82db0da2 0xf5410b8219002e) (w 0x195c37a805b03fa 0x93439a8682852b 0x1884247830f0466 0x10fc3278323052a))) (q (q (w 0xa5637a805b03fa 0x1ce421fcbf712a5 0x187a5fbc58917db 0x1b425cec4ff173a) (w 0x96427c86f105c2 0x304e10a8211002e 0x16c0fe83d5173a 0x1bd45a687351376)) (q (w 0x204c2834b9d8b12 0x305e4158c158ec2 0x306e2c48c198be2 0x96400b835302f1) (w 0x85424984970e02 0x18845bf865704f6 0x140a0bcc6f50c3a 0x3bc466817907b6)))) (q (q (q (w 0x204c4368c1b01c2 0x13142f8882b0ec2 0x25c40ec8735130e 0xf545ce8977130a) (w 0x2fdc2c4805b03fa 0x2fdc11482250652 0x13fc1c78629052a 0x1d9c2c484210836)) (q (w 0xa56262843c82f3 0x1d943ff89ad0c8a 0x2ec44de850b102e 0x2d3439a8739136a) (w 0x106c1c7840901ea 0x1d960bc87670b12 0x30623dac7b50495 0x298440a4813898a))) (q (q (w 0x29865f386f8902b 0x8a44c94b9d8b12 0x201422f4bb192b2 0xe0c1b98258900b) (w 0x2f9e55087008707 0x20bc428c85310a1 0x30662f088f297ef 0x10f260dc1d9038a)) (q (w 0x307e2f88c1d96f2 0x13141ef8c218c8a 0x306c4b489611847 0x162439c873512b2) (w 0x306e20d84090646 0x261c0ec84c51841 0x2fcc39c873512e2 0x1d9460d897712fe))))) (q (q (q (q (w 0x10243b3858902f2 0x10f20bcc41b071e 0x28ea3b2c3df0c8a 0x1cd452a4c1b8e5a) (w 0xf7c2844c218e5a 0x1d8c41685ee984b 0x13140ec87650ffa 0x2bf42048aa51842)) (q (w 0x1d8e20d8bb51836 0x187c310848f1731 0x8a40fe82370ffb 0x29445da873512da) (w 0x108420d862907aa 0x2bf627c8b94954b 0x13fc3b1872d1549 0x2a962628b2e8ec7))) (q (q (w 0x2e663e2886f0f11 0x21523b1c7631769 0x1da63f586b50ed2 0x2f8a3ffc8530ffd) (w 0x132c4454be381ea 0x2540cb488b898a 0x309e3f283c49837 0x17c2614c06910fd)) (q (w 0x30b60b18c2b94be 0x2342617c67b0c3d 0x1d8a618c1d903a2 0x1e220bcc38f02f2) (w 0x30ce2848763957e 0x1d363a7874d0005 0x141a3a7c22912d9 0x1b744d34c358b16)))) (q (q (q (w 0x5e4510874f186f 0x30e62c585ea8e9f 0x263261dc1d10bd5 0x2d3461ec6dd0e72) (w 0x300430f4c3f8b12 0x17aa600c6571782 0x21b43b08c419056 0x25bc6008a729887)) (q (w 0x1b740ec85890c52 0x19545e74c018e6a 0x8a4187894e979f 0x1d8c0ae4c019802) (w 0xc3c4b84c458a0e 0x30066008c3d0e72 0x2fb261ec1f71811 0x30041728c3f0452))) (q (q (w 0x2b944d84bed8b12 0x30fe2c48b4d1803 0xe3c0bc876717da 0x311c191897a988f) (w 0x5e43a7876717da 0x1d9c5f6895d071e 0x1d3e1c781790e9e 0x1e2a5f6c22912a5)) (q (w 0x311e3f2878b90c2 0x312e1e28c4982ba 0x1d3a626c6dd12a1 0x1ba43954c4f8e5a) (w 0x8cc629c29d18a3 0x16c0fe832318ab 0x299c1c88ada98af 0x2364374835f0e56)))))))) (q (q (q (q (q (q (q (w 0xcbc4bd82251676 0xf540988a1b18ae 0x158c20b862b03fa 0x5e43a78c4f0dce) (w 0x7641dc85e709fe 0x2ecc5d14c57871e 0xc8c467896f0b16 0x1cac14e82331676)) (q (w 0xf5462b89a10dd2 0x105c315805b03fa 0x1d3c62786e70ac6 0x7642f384ff02f2) (w 0xc0c6284c57871e 0x313c3158c5718b3 0xe4417e4c578e9e 0x87c5ac8c51132e))) (q (q (w 0x1f3c40e8c570a4a 0x1d3c627862b0812 0x162c467481d82f2 0xa7459d85eb16b3) (w 0x7f462c89a118a2 0x158c20b862b07aa 0x5e43a78c4f0dce 0xe3c0ec85e709fe)) (q (w 0x315e40e876b1052 0x2cec2f5858b11b1 0x7f450d8c51053a 0x76420b83d50dba) (w 0x13fc37385631052 0x1dac62b862b0bce 0x5e43a78c4f103a 0xca462a481d871e)))) (q (q (q (w 0x7f417c86dd1362 0xca418a8c549677 0x31644c64c5583fa 0x23c259dcb3b18aa) (w 0x207459d4c558256 0x16c0bc874f189e 0x154c21341798c56 0x20761ea8a010e9f)) (q (w 0x58a59dc62b18a5 0x31641194c4f80ce 0x18ac02d81fd1676 0x314e2918bd49677) (w 0x8a4629855317b1 0x1b9c0bc805b1676 0x106c2a98a009677 0x179c5da856298a7))) (q (q (w 0x5e43738b3b18a6 0x14f4256881c98a7 0x1b9c59d805b18a6 0xba259dc72d02f2) (w 0x17ba629c7610f8a 0x76462bc4c514f2 0x257262cc0ed06be 0x1b744ae4c5b989a)) (q (w 0x10842788b4298bb 0x254462e896707aa 0x25b43b386e5061e 0xf540fe805b1606) (w 0x1882581cb3b0646 0x311c0b04b438802 0x13145c34c5f878e 0x2c0c191895a98c3))))) (q (q (q (q (w 0x3c40b14b0382f2 0x2d8e0bc8b6298c7 0x2e7e39a8a0b173d 0x17ba632c3610df5) (w 0x1bec43687611056 0x19645ae81d906c2 0x28342628b9f140a 0x27b44ad82290e6a)) (q (w 0x2d8c500841b0842 0x18a450889790ece 0x2c0c59d8179071e 0x26ec53f88d08ec3) (w 0x21b61948b5e8ecf 0xf5440e89f9084d 0x207650d805b03fa 0x27e253fc1750321))) (q (q (w 0x7f41ea84270aa6 0x14f45b849f980b6 0x233c4fcc9f90836 0x269c4d084ad1696) (w 0x2d763b08b3b071e 0x1c08284050a39 0x1b4411b82e30c3e 0xf54213853d09e2)) (q (w 0x20725afc05b03fa 0x8cc5af841b0dba 0x95c233864f0caa 0x16c0fe89f904aa) (w 0x2c0c0bc84ad0c52 0x17ba12bcb5d0ec2 0x1784462481d9052 0x20a25afc1291053)))) (q (q (q (w 0x1f3c5af82fd0732 0x2354262881d0ed6 0x238c36e88d90836 0x7645ae821f0e6a) (w 0xe3c5a58257071e 0x1dae58d82e884af 0x20760ae87cf8f1e 0x27fc4fc8c5911cd)) (q (w 0xe3c3b0841b0842 0x2882414cb3b14a2 0x95c61088290dba 0x2e9a12bcb5d1676) (w 0x30c4076859106d6 0x26b44fc8767098a 0x106c210853d09e2 0x1cd44de86dd1362))) (q (q (w 0xf5412b89c11376 0x2cec1c7805b03fa 0x95e39c8b5d0ec2 0x1d9e2928aab0bdd) (w 0x232a414c0e502b9 0x16444654a519696 0x254c18a82569637 0x14825aec2570452)) (q (w 0x2cec4b64b5f8802 0x2f225b1c2570452 0x1b4432a89f91636 0x18a421084f105fe) (w 0x76412b82290ec2 0x2d745b18361071e 0x13d416f86d08cab 0x4140ba80de9637)))))) (q (q (q (q (q (w 0x95e12b8b74973f 0x1d3a5bacbed1319 0x1d3e1ea86e717a2 0x2ada5f6c319129d) (w 0x20c441987e914b2 0x1cd44c384c50be2 0x16440e8852306ce 0x21b44b84c599316)) (q (w 0x23345f6896f18b2 0xa0432a898513f2 0xe3c1ea84270a7a 0x1d3c0bc8b031676) (w 0x5e602d8761095a 0x12b43a78b0304ad 0x1d840bc841b00b6 0xc64581894e82f3))) (q (q (w 0x1f2c174425782f2 0x20cc41885ea8503 0x3b42c882810cab 0x2d741b0838f03b2) (w 0x1d8402d84ad0e9e 0xc644fc88cb04ae 0x259c3b084ad02f2 0x262a0bcc1790632)) (q (w 0x12b43a7817916c6 0x16c59d8b030ec2 0x31404d84ea82f3 0x17c212bc1e5017a) (w 0x1b84556438f95b2 0x13aa436c1790ec3 0x122e06280bd0916 0x26160bc854b155d)))) (q (q (q (w 0x2f12581c7410d81 0x261602d83d5130a 0x5e44c2855f155d 0x5e4196896c930b) (w 0x2b2c5d14985930a 0x2d225aec58b1677 0x28025b1c36b01ee 0x3842834bc58dba)) (q (w 0x2b6e56d82e698b3 0x2d4a633c55f084d 0x1b425a9c3d50842 0x1bea1a6c34f069a) (w 0x17c21a7c66106d2 0x20c641984c71062 0x20621a2c3450719 0x1dae283838d8ed6))) (q (q (w 0xc6c40cc32d12a1 0x5e45ab81790dba 0x23e4262890698d3 0x2e142f485eb0396) (w 0xd8439a85890bc2 0x8cc12a8b5298d7 0x16c0fe831b065a 0x2a8a12ac1790a96)) (q (w 0x106c12a8b6518d6 0x26140bc86e118d2 0x155c373425590da 0x12b463386e690db) (w 0x5e412a83d5176a 0x15644af417980b6 0x12b4373842704ab 0x1b745094985976a))))) (q (q (q (q (w 0xf125a9c9991547 0x15643734af195e2 0xf54256842716cb 0x2d4e0bc8b5300b6) (w 0xd84633cb470df5 0x22d2634c65901ea 0x2ed45a94c6b8b9a 0x2d4c114898496a7)) (q (w 0x26160bc805b07aa 0x26625a9c22912bd 0x284c5a98bb58dba 0x218443886fa96a7) (w 0x123c30f4c6d8f8e 0x31b2638c62118df 0x27e45014c6d86c2 0x28a407680f511b6))) (q (q (w 0x31241e349f982f2 0x31d6278851c98e7 0x31de1b381cf078d 0x140a5b1c59516c5) (w 0x19641ef8815902a 0x261439b8b5298f3 0xc8c4af4b5382f2 0x31ee0bc89850e6e)) (q (w 0x1ff263ec6590df5 0x28ac63e8a231826 0x1cb45178a290e6a 0x178447f47fd8e6e) (w 0x2dc446d8a591827 0xf540fe87fd0a7a 0x1ce44d98a2900b6 0x1f8c43887371332)))) (q (q (q (w 0x1f143e3886f10c2 0x25f41b089f905d2 0x1cb4517862918f6 0x8a411287391366) (w 0x2d4c20d842112be 0x18a60bc89850e6e 0x1b843148b3f1169 0x18a64c2873702f2)) (q (w 0x21c443088390c25 0x1c023fec6fb0f8b 0xbaa3e3c7c7161a 0x1aea3e6c7ed0f9a) (w 0x2ba41cc6c10912 0x3bc467429f853e 0x5bc0b8879890c3 0x2616302863082df))) (q (q (w 0x54e003800502a5 0x9624fcc099032d 0x13e429b4b3f8d3a 0x279a5b8c14716a7) (w 0xdf412c4c7b828e 0x9e40cb437d86de 0x3206302862e98ff 0x16b4641c4d90c05)) (q (w 0x2c865908612990b 0x18c241dc8531075 0x2c3442f48538812 0x2c360bb835090bf) (w 0x18c2643c66d0e25 0x44428e4c8980a2 0x3236362872a9917 0x180a647c4f11915))))))) (q (q (q (q (q (q (w 0x1d740014c918912 0x324e05280c48ebb 0x1162595c3b11655 0xd1c3684c95883e) (w 0x1fae3f687ea868f 0xb5264bc4c90d69 0x2f3c395426f84de 0x326e26488789933)) (q (w 0x96264ec5a90a35 0x18b264fc37f06e2 0xbc28e4ca18c0a 0x1e863f687a09947) (w 0xb8a029c053053d 0xf54215429f83fe 0x10ae32886a085c7 0x181a214c3d50851))) (q (q (w 0xf54213460787b2 0x13f61eb84fc884f 0x100a203c3d3080d 0xf4c202440387a6) (w 0x8ce0fe8232880b 0x1a0a340c64f0d01 0x7ec10d464f8c9e 0x8760fd821c8437)) (q (w 0x323a11ac1fd0469 0x192c33546838a7e 0x19a632586688cd7 0x882333c64b0ccd) (w 0xf3c1f6422183f2 0xfae1e783ea87db 0x82a209c3d10825 0xf3c1f4420b83ee)))) (q (q (q (w 0x1a3e326868e87d3 0x2efa106c1f70419 0x11bc53d425184a2 0x29d60fb8a748d43) (w 0xa3acc7590005 0x1d5c00147518ea2 0x3463bd80d08007 0x92a3abc7b10495)) (q (w 0x1edc125477b8f66 0x1ec6401845e8497 0x117a3d9c80708bd 0x202c22f47b79012) (w 0x120e406848288bf 0x1e7236fc8590dbd 0x21bc068479d90ee 0x120e437848281a3))) (q (q (w 0x1e7a3c7c8330f1d 0x1fb43cd479f9066 0x1de63f687788f37 0x1ec23abc8690ead) (w 0x21ac3d247b190d2 0x1d4643587508f4b 0x1e9a3bdc86b0ef5 0x215c3f847a790ae)) (q (w 0x1fc642b87f68fdb 0xa3f9c8490fe5 0x212412540039092 0x1ece42487b28497) (w 0x1e523b8c8270ee1 0x209c3fa4795904e 0x1fde41388228feb 0x1eda3acc8270eb1))))) (q (q (q (q (w 0x1f7c3ee47b7904e 0x1dde3ef87768fbb 0x1dca3d5c7df0f55 0x1f7c3e047738fbe) (w 0x11a623480168f83 0x5a1ebc3d7002d 0x247c00b43d387a6 0x200e4ef80168fbf)) (q (w 0x5a1e6c3cd002d 0xf6400b43d587aa 0x118e231801687b3 0x5a237c46f002d) (w 0x275400b480792ae 0x202e4e280169013 0x5a406c9c9002d 0x27ac00b48239356))) (q (q (w 0x20ce4f18016904f 0x5a424c9cd002d 0x276400b48579322 0x21a6456801690b3) (w 0x5a435c9d1002d 0x222400b486f92ea 0x5e469801690ef 0x11c200ac01508e1)) (q (w 0x2c23848899246 0x4600884708017 0x181a238c9411111 0x7d43ef46078402) (w 0x200e49f88028fbf 0xf621e6c9210799 0x243c40343d98402 0x202649b8808900f)))) (q (q (q (w 0x2032405c9271015 0x246c411480d9256 0x209e4a688269047 0x2122419c9451065) (w 0x245c42b4849925e 0x216649d885890af 0x21aa434c8a110d1 0x244c437486b9266)) (q (w 0x21de43e887690df 0x1a8200bc8c9002d 0xfdc1eb46a188ca 0x16a428d852109ea) (w 0xd7c1b088e690fb 0x22b61fa845a9113 0x544f348d389ca 0x247e526800b0022))) (q (q (w 0x248633784df0d71 0x1a04491c27d0e29 0x250624786c7127f 0x16a4540851b0a42) (w 0x25d659b83c292af 0x2646080810f100d 0x26ae15a8659192d 0x25fa4e2c6910d75)) (q (w 0x268a4e4c9870c86 0x23e24e6c99b0c86 0x27ca4e8c9010c8e 0x264a4eac6430c92) (w 0x27b24ecc99b0c8e 0x29524efca050c8e 0x28324f1ca3b0c86 0x29024f5ca050c86)))))) (q (q (q (q (q (w 0x233253dc6390c86 0x1c425dfc36106ce 0xe644c9493f927e 0x123c49f4c8f91f2) (w 0x191c4bf4c978a32 0x191c4ff4ca592ee 0x1a4453b4ca79476 0x32ae5378c7c9953)) (q (w 0x18bc3388225179d 0x181434889c50e56 0x32be114862e995b 0x32ce3028cb18d22) (w 0x2f265ac1d91775 0xfa2151c2970546 0x298c30a4cb78fde 0x32ee077850a9973))) (q (q (w 0x2cba65ec4c50889 0x142a65fc58b01de 0x3bc0b187638ec6 0xafc12c4cc18b16) (w 0x48c3a942c7858e 0x12f4261845e9987 0x331e32d86ac998b 0x37a664c2d91619)) (q (w 0x5d416d84f9028a 0xc3c140df8206 0x210c33541458266 0x15fc2f5466b8f6e) (w 0x39c090815c8f07 0x305e60b85ea9997 0x3112666c5d7123d 0x92c3ea4ccf8252)))) (q (q (q (w 0xc3bf436d86da 0x1f5624987148eff 0x1c5424985a1123d 0x2b9a668c6e915d2) (w 0x46428d4cd38b66 0x335e071875899ab 0x2c00880151045 0x336e30886b499b3)) (q (w 0x337604a807f018d 0x1ab2649c0731925 0x130c2f84cdf8cae 0x7dc30a893499c3) (w 0x330e0968cc299c7 0x339646a841b11bd 0x17c2673c7a10345 0x196465c4ce98b12))) (q (q (w 0x124401984049973 0x33ae08b81970a3e 0x45c676c53b0a35 0x337464989e699df) (w 0x31ee0a78c7a9927 0x58a66ec3cf0a05 0xb5c19a4cf181c2 0x2104334433585ee)) (q (w 0x1ef2334c64b0f62 0x1ec44074cf38eae 0x1f0422f44cd899a 0xa1c14282fc8f83) (w 0x33d632586f8901f 0x2e9267bc25f0e01 0xd6437e4cf987ca 0x3f63bf80fc99f7))))) (q (q (q (q (w 0x219a3bfc0f302c5 0x17844854cfd8f22 0xfa623a83e899ff 0x1662680c37b15d1) (w 0x1d4c41080e701c6 0x33b2681c8050f66 0x1ccc4de4ced89e2 0x1cf44e04d058e5e)) (q (w 0x69a682cd0514aa 0x1b8a683c2870512 0x106c3164d0999fa 0x147a686c6911a17) (w 0x17844784d0f89e2 0x344e1a983c29a23 0x1996332825f0df5 0x110a677c4f119dd))) (q (q (w 0xe41e94d158972 0xd641ca83c29a2f 0xa1c144819e9a33 0x346e26384448513) (w 0x2c00a80111011 0x33de1318cf69013 0x3476278853b15bd 0x219268fc78f02b9)) (q (w 0x1b8c2228d219002 0x349634886329a47 0x147a693c231060d 0x345a694c4f1022e) (w 0x2cdc3714d1783f6 0x3362695c3c7166f 0x80c30c49bb9376 0x34b61cd83c499b3)))) (q (q (q (w 0x1702697c64b0c25 0x2a9a698c51d091a 0x541ea4aa78e5e 0x1edc42186669a67) (w 0x34de348862e9a6b 0x34e634a822d0c5d 0x5400580111091 0x2de42224a1b9436)) (q (w 0x77c6494b798bde 0x1f6e3ed839e9927 0x34ee20e814f0a6d 0x247c26d83ef08a5) (w 0x177429b85d7009a 0x17c269ec41d09e2 0x33c46874b7b96f6 0x2de441a83db0f22))) (q (q (w 0x1f941e14cf18bde 0x311c0b14d3f8f16 0x16e42d2891e988f 0x350e37687169a83) (w 0x1ffe3c687ff0889 0x3516131825d0c29 0xb2416083a11931 0x1a4441c42c18e7a)) (q (w 0xb2639e86910582 0x18c431682a104b1 0x1c5433a86c50dda 0x333c4844c998e32) (w 0x134426d891e9a8f 0x147424684049a93 0x1c0838d4b8a36 0x353e0ef80be9a9b))))))))) (q (q (q (q (q (q (q (q (w 0x29bc281860b0df1 0x1a54319460b957e 0x354e1ed84409aa3 0x12346aac00b0809) (w 0x20426abc51b0a3a 0xf0a6acc59106ce 0x29b417e4d5b97b6 0x3576094816114db)) (q (w 0x357e278853d0a35 0x2f426b0c5e111f1 0xe646ae4d638e6a 0x23d62f088f49abb) (w 0x2e926b2c72d15d1 0x359e37487150afa 0x333a6b4c6590d69 0x16242f54d6b81de))) (q (q (w 0x35be2c885ea9adb 0x17ba6b5c58b1ad5 0x269a6b8c16314be 0x109429b4d738b12) (w 0x35de2c48ba49aeb 0x34ce20a841d1a65 0x292400a80111065 0x35ee38f86329af3)) (q (w 0x41c1ea4d7d8836 0x36062788a889aff 0x13746c1c3f308b5 0x19845f383c69b0b) (w 0xa841194be786ca 0x309a150c6310c5a 0x1fc6c24c278f16 0x181e32986069b0b)))) (q (q (q (w 0x361e22c802f08a1 0x1472203c40708a1 0x1f546b24d89820e 0x363602684529b17) (w 0x2a0a6c7c69717ad 0x1caa6c8c6730b66 0x1b9a6c9c699076a 0x4a447e4d958e6a)) (q (w 0x36663fc84129b2f 0x346a3e0c7c10571 0x12e42f74d1b80d2 0x36761568d2c9b37) (w 0x367e1ee86630c25 0x210a6d0c48f0809 0x210e33383eb0fea 0x368e0948399034d))) (q (q (w 0x1dfa679ccf30571 0x17c121406580ca 0x8d611a82428eff 0xf1a35ec6910d79) (w 0x8a46924da58562 0x1e240ae4da78836 0x36ae133820a9b53 0x20b459a860b0dc5)) (q (w 0xe6417e460b9056 0x3cc2854dad8252 0x18a43174daf87ce 0x14d421346298c5a) (w 0x16fa6d8c059095a 0x21922dfc5c308ca 0x131c2f745c395ae 0x74c61c4db383ae))))) (q (q (q (q (w 0x36de36d89509b6b 0x25426dcc4ad05c5 0x1b544ae4dbb8dae 0x36fe36a896a9b7b) (w 0x14826e0c7450e21 0x19b43884dc38b52 0x371e36c89629b8b 0x2572160c6910581)) (q (w 0x198c37f4dc98db2 0x1bfe6de896a8cc7 0x1b0a644c04f1911 0x1f143804dcb8cde) (w 0x37361b087c58cb2 0x373e2c8836b1791 0x25a26e8c5c30bdd 0x31426e9c9610c86))) (q (q (w 0x2afc5d14dd58e66 0x1b6c4b14dd79056 0x376e03b83d69bb3 0x14dc6eec4ad0851) (w 0x37861b38bc89bbf 0x33126f1c6d312c5 0x82c2f887830f56 0x29bc37c47ab87ce)) (q (w 0x256432089629bcb 0x37a636b896a9bcf 0x1fbe3a687ef07d5 0x232a6f5c4cb1591) (w 0x85c30f4ded8702 0x19244b44def8ce2 0x37ce1ef8ba49be3 0x2d726fac57d182d)))) (q (q (q (w 0x5e43174b5d83a6 0x72c2f741798c5a 0x37e6302861e9bef 0x14da6fdc6050c39) (w 0x151c4ac4dfd89e2 0x46408388069bff 0x380e11889849c03 0x32ea702c1d9182d)) (q (w 0x7ac43f4cbb87be 0x382626286b49c0f 0x2a7a705c5e111d9 0x5e2706c3810b6e) (w 0x106c2284e0f8c0a 0x1462709c5471c23 0xfd428c4e1589e2 0x14e45834e178a9a))) (q (q (w 0x38662d48718960f 0x142a70dc14f1bf9 0x18dc30a4e1d87be 0x6b40d9818e9c3f) (w 0x2eec5388700835b 0xf1a0d9c58d0cbe 0x1b42538c36519ee 0xcb44aa4cf78c0a)) (q (w 0x388e68f87ca9c43 0x389628c80370a35 0x2552713c32912a9 0x38ae4b98e298646) (w 0x572660c1d11981 0x7442c587638ec6 0x162466e4e2d81de 0x38be076815c99bb)))))) (q (q (q (q (q (w 0xf12718c1d902b9 0x162c2854e338732 0x1b744e54e3581de 0x38e60e48bde9c6f) (w 0x38ee08a83f70a41 0x18b271ec6d713c9 0x390634d8e3f882e 0x390e00a800b0799)) (q (w 0xba25d2cba510b9 0x9ec10d4e4581ee 0x39261c087189c8f 0x1472725cd210dc5) (w 0x106c22b4e4d87ea 0x39462db87169c9f 0x1c4a203cd87080d 0x394e33d86e906fe))) (q (q (w 0x39562be86730e21 0x395e374872d0e29 0x302c5338e5986a6 0xf3c07a85091036) (w 0x65c014816a9cb7 0x388445540298212 0x397e2d88aec9cbb 0x612730c4ad0a6d)) (q (w 0x357a3cbc2e90f2e 0x123428e4e638b66 0x34c428d4e658a36 0x399e43a86fc9a63) (w 0x17aa734c2c51071 0x7142f54e6b8396 0x39be20d8b109cdb 0x148271bc5cd1c6d)))) (q (q (q (w 0x38dc4c74e718b4e 0xe640e583c49c6f 0x39d61b08a669ce7 0xd8473bc7391351) (w 0x39e640d8c0b14ce 0x1b9a73dc22b0c61 0x13dc0084e7d8a8e 0x11645888537094e)) (q (w 0x13e02780570a8e 0x35ea73fc32312e5 0x187a740c53700ae 0x100c3104e838cda) (w 0x3a1e02b85369d0b 0x1422744c67d0435 0x187a745c3cf01ea 0x1a40b04e8d85e6))) (q (q (w 0x3a461af82e89d1f 0x3a4e278853b19a5 0x2c2a5efc1d717bd 0x13c429f8e95821a) (w 0x3a66268845a9d2f 0x39ee20f86051cf5 0x1c5274dc6571ca1 0x324438c4e9d8d8e)) (q (w 0x3a7e0e783c29923 0x3a861cc81c30785 0x30ce1e78c3302b9 0x146a751c3f50a41) (w 0x447214ea589ea 0x3a9e34886b89c87 0x1afa4eec9dd1c85 0x9fc3274e43852e))))) (q (q (q (q (w 0x3aae27a8e4c9d53 0x1422756c6050c41 0x3ac61e78eaf871a 0x1464759c6c70e21) (w 0x18ca75ac4850912 0x13243594eb78836 0x9f43274eb9856a 0x3af636e898e9d77)) (q (w 0xd842be8e5b13d1 0x3d40ec8eb1165e 0xc8c19489731352 0x270c45584c512aa) (w 0x1b9c4e385470a96 0xf3c75e89cb17a2 0xb9a72dce37139e 0x1c7c7074eb186c2))) (q (q (w 0x19144eb89d31d7f 0x20b45bb843d0c7e 0xf3c1e881d90bde 0x38dc4e789c31cb6) (w 0x39de72d8e771cba 0x38dc4e78e7919b9 0x3842be8ba69cf3 0x13c41fa8e4d0a32)) (q (w 0x22ac0ec8e79138e 0x273c1b08955065a 0x3af44e585471c6e 0x39dc71389a91cb6) (w 0x27762eb89dc974f 0x146417a86250926 0x13c41fa85dd1c9a 0x16245658cdc9d83)))) (q (q (q (w 0x22ac0ec8ec1138e 0x25ca66ec547064a 0x26a44e78cdd174e 0x39dc75e89cb1c4e) (w 0xfbc4ee4ba79c6e 0x2b242be851913bb 0x39e44e384f10bba 0x22ac0ec865906c2)) (q (w 0x396c5d389d31c42 0x389c4d48e37139e 0x39dc75e89cb0a8e 0x17744ee4ba79c56) (w 0xcbc4e3808b08b6 0x221c25b81551cf2 0x272c2a38e270996 0x2e9c26289c31d7a))) (q (q (w 0x25cc72d8e37139e 0x2b7a4eece5d1c52 0x13c3184ba789f2 0x27a2027c41b0542) (w 0x277672d89dd0e5a 0x151c4ee8d9513c1 0x389e2a38d9499bb 0x337666e8ebd1395)) (q (w 0x31a714c7410dcd 0x39fa715c4e30136 0x358c4e54e5b9d16 0x39764ee89e11d7a) (w 0x58c0ec83291351 0x396c40d879101ea 0x38844558e5d138e 0x39fc4aa8e37139e))))))) (q (q (q (q (q (q (w 0x36b447a4e3792aa 0x90c194821f1352 0xc8c4b98c090406 0x17c0348887059e) (w 0x206c3e98c0b1c6e 0x255472e89c71cb6 0x38844558ebd1396 0x27744f08cdd1386)) (q (w 0x13443604887931e 0x276c48e8cf293bb 0x13441fa8450923b 0x80c3124cdd882a) (w 0x388620b845899e7 0x385271bc1d30785 0x221c71e4e1587ea 0xc5c4aa4887931e))) (q (q (w 0x38f6365861c931f 0x396e3108e470c39 0x4047554e5d8d96 0x19b439787109cef) (w 0x16a428c4e798dd2 0x16a43988a829cff 0x3b0642e86e29d7b 0xc1a4c7c98f110d)) (q (w 0xe1c17b4ec38766 0x3b1e32186e29d8b 0x114a764c3610785 0x13546c74ecb80fe) (w 0x203226ac73b08c2 0x282c008800b002a 0x33261d68cc89417 0x2bae21280a515d5)))) (q (q (q (w 0x2e5c34a82bd0d75 0x1441714d8f8e32 0x3b36228845b095e 0x162c5d181bf1765) (w 0x3b462a786e69d9f 0x86a769c58914e5 0x187413b8ed58072 0x2c0438886c50c3e)) (q (w 0x2b3276bc7410cda 0x72c43d4ed98c0a 0x7645b64edb83b6 0x9645cb8d4296db) (w 0x3a407c875c9a87 0x3b7e32486e29dbb 0x2c008801510d1 0x136400848bd917a))) (q (q (w 0x19245204ee1899e 0x2cac6284ee38c82 0x9f41a082589dcb 0x35e2773c7150e22) (w 0x38ba524ca490016 0xdac2bb4d798376 0x131c0e485ee9c5f 0x83c16182429dd3)) (q (w 0x169c5734eeb80fa 0xb9c133870095cf 0x3bb65378b1306d2 0x3ac2777c3231219) (w 0xcb44864eb183ee 0x3bce046890c9de3 0x378277ac1411229 0x10242924de18b22))))) (q (q (q (q (w 0x34fe69f815c9def 0x36025bdc4c516f5 0x1b4c49c4d818a76 0x3bee1ef86169df3) (w 0x1b8c4a34efd83ee 0x3c063438ee49dff 0xf0a781c6d3128d 0x8b46404f05837a)) (q (w 0x3c1e185890c9903 0x2452784c6051a19 0x543ef4f0b8dae 0x3c3e0058f0d8022) (w 0x30ba788c6d7128d 0x14ec7264f13842e 0x1a446284f1589e2 0x24547778f109e2f))) (q (q (w 0xd4c38b4eef9e0e 0x1ad4695857d0cae 0xad426581db0be2 0x2bae0388aea9e0f) (w 0x100a78cc6051a15 0x16242834f1b891e 0x3c7e26385f09e3b 0x338a6a8c2251aa1)) (q (w 0x58a790c9350cb2 0x12bc21341cd839a 0x2442792c62f1e47 0x3c3a758ceef1d62) (w 0x3c9e49e85b50b46 0x3c82794c3f50a3d 0x2b32790c9350c86 0xf6c28e4f2b9e4a)))) (q (q (q (w 0x3cb60fb89350c2e 0x2772797c3111219 0x107c31849dd8d2e 0x2c4c7584f318456) (w 0x3cd618c890c9e67 0x2bda79bc6910c51 0x302c1734af78ab6 0x125c13f86809e73)) (q (w 0x3cf62c38ce09e77 0x244461e8ef1113d 0x16dc38a4ef19dde 0x3d0634c8c9e9e7f) (w 0x15442d48e9d1939 0x3a762538602993b 0x123c48c801103e2 0x1f7c4638e7f06be))) (q (q (w 0x43408086c70dd6 0x327470c8715021e 0x3bbc488893d06a6 0x180a3efc5a90aa2) (w 0x338a64ec4e50a9a 0x2c32671c9350c86 0x12dc2f74b0d85ba 0x3d1613a86809e87)) (q (w 0x1b5448a8f35128d 0x17344964f358dba 0x17844744f479e6a 0x24627a4cdad11d3) (w 0x38428e4f4b8652 0x3d3e38f86289e9b 0x3ccc3f18ea111d1 0x2464396894b06c2)))))) (q (q (q (q (q (w 0x2f4418c8329122a 0x3cd44968eef1222 0xcb444f48e9921a 0x2d22474c90d11d2) (w 0x2fa44984f338b12 0x3d439687371296 0x2444373832d113e 0x243447489291dde)) (q (w 0xc647a4891497d3 0x227c79a892d03f2 0x3cd44968be90a96 0x3d2c48687c314d6) (w 0x3bc449441f9921a 0x30920fcc1f911d2 0x7e478848e99662 0x17140148f0c97d3))) (q (q (w 0x24b449e85b103d2 0x24f478740299e6a 0x251c3238efc9de3 0x1b5c77a4efd83f2) (w 0x3c363028ace9deb 0x3c0a5d3c137174d 0x3bd44964f0383f2 0x3bd60fc89471e6a)) (q (w 0x2b7c27b84a71de1 0x3bcc22c8b111dea 0x24e479a892d0836 0x3b7c4a34ef39e06) (w 0x7e477f4f0383f2 0x7e44a3864910ce 0x172c64880289dff 0x3dc46385b103d2)))) (q (q (q (w 0x3cd449687df1252 0x7dc173835305d6 0x17a2014ceef1222 0x2b5c37487150afa) (w 0x24c42628f0310ca 0x3bd417383530052 0x24440fb8eff1816 0x250c77989251dde)) (q (w 0x3b9c2438ef08053 0x175c5e383b10bba 0x1ba43488f171dca 0x24f40fa86d31272) (w 0x3cd449681f9128e 0xa40f4cbe9122a 0x298c42e8f028053 0x19ec78086ac8fbf))) (q (q (w 0xb9c1a98ae90cae 0x219c4318c0b10a2 0x1f7c77e89351e06 0x7a44a18649098a) (w 0x24f40fa86d7122a 0x24440fc894703ee 0x24a42a289311dde 0xa42a489250a7e)) (q (w 0x100a014cf35125a 0x3cfc49440398072 0x7dc1738c3d06a6 0x3b922a2ceef1222) (w 0x338c4a186750d22 0x251c49e81f50cae 0x1a7464047df83f2 0x1c543ef8b9717d3))))) (q (q (q (q (w 0x7d42db87df8e22 0x24e436b8915127a 0x15143e4883b0da6 0x227c0fc89470dd2) (w 0x7d43ef4c918052 0x15f43698939127a 0x3bbc48880f50a0e 0x1f2c5988c911252)) (q (w 0x1ba42a287c91076 0x7e44a386d7122a 0x24320fac029113e 0x191c4a189251b4e) (w 0x251c79a892d0c86 0x32cc49a454583f2 0x3c0c0f489428fbf 0x7dc1758b1310ba))) (q (q (w 0x24440fa88c701da 0x7a6014889f1dde 0x2e8c49c8d1d1251 0x47c0f489250da6) (w 0x3d1c49881d102ba 0xbac3e5878f1662 0x227c0fa88c701da 0x3cd449681f70052)) (q (w 0x3bbc48881f9128e 0x7a62a48ade8053 0x251c78583171219 0xa44a541f583f2) (w 0x24d4659890c8053 0x1b4c48a89390a8a 0x7e44a386e30dae 0xa47588b1310ba)))) (q (q (q (w 0x32460878d30927b 0x3c2a671c6911df1 0x338c3954ef18746 0x251a671c1f9128e) (w 0x2432778c1f91de2 0x1b4c48a89391962 0x1b140fc89470dae 0x24f448c8ef119c6)) (q (w 0x338e786890c927b 0x21747908f03124a 0x24b43e48b131076 0xa449e89431e6a) (w 0x1b4c49c86d7122a 0x24623e4c1f9128e 0x24543e48eb11e5e 0x7e44a380290dae))) (q (q (w 0x13143248b728053 0x106c79389251a1e 0x24b476c84090842 0x1f260fc89471e6a) (w 0x245449c87df1285 0x1b5c36986490c8e 0x1f7e0fc89470dc6 0x1cbc48c8eb11295)) (q (w 0x1f7c4338c0b0e7a 0x24e249ec029121a 0x1b5c36989150f92 0x2174531894b1e42) (w 0x30f449488651002 0xbac07688c701c2 0x24343ef88671816 0x24440fb81f9128e)))))))) (q (q (q (q (q (q (q (w 0x1f264a189311dde 0x1ccc48c81d90bdd 0x1f7c4328ad70f92 0x250c2628029121a) (w 0x24a429c893d1262 0x1f7c4338c0b187a 0x244479a892d121a 0x7d444f47c99dde)) (q (w 0x338c49a41f58f92 0x217449c86e30a8a 0x1b5c58989150da6 0x14ec44f8929187a) (w 0x24b40fa89250a92 0x24440fc89471e6a 0x191c79641f59dde 0x7d40fc89470c12))) (q (q (w 0x1f2679a892d09e2 0x3b6428d84211e4d 0x13c40fa87c9126a 0x24d20facf35125a) (w 0x1f7c2a289251e1a 0x2c4c49c885d0dc6 0x3cd44968c3d0da6 0x3bbc48881f9128e)) (q (w 0x1f7c6be89248a8b 0x1f2679a892d0052 0x231c6be81f51249 0x298c17580e101da) (w 0x1f24433885d1816 0x24b401481f70452 0x24a477789111e6a 0x7e44a38ef90a8a)))) (q (q (q (w 0xa418b889e8053 0x24340fc89471e16 0x7d64c788aa8053 0x7d20fbc4971d51) (w 0x1ccc72941f99d16 0x1f263978f168a8b 0x39da3efc53b1c29 0x15245d3489f8aaa)) (q (w 0x231e2a688d29157 0x3ad2469c5471cdd 0x52c575490d890e 0x244629d8cdc8297) (w 0x21f2350c5a10d41 0x19144d5487d8a9a 0x24660e18da2922b 0x3672492c6e91b15))) (q (q (w 0x1d0c3734929838e 0x11b623684d4925b 0x356226ac64b0cd5 0x14ec69e466b83a6) (w 0x24d661981f49263 0x2f9a49cc1d1197d 0x1cb46b3493d8566 0x251e27a8d4c9287)) (q (w 0x24b2492c72d1249 0x119c164494b8a9e 0x25ac04588988593 0x25ac03c89e688cf) (w 0x26ae0698b52931f 0x2bae2bf858708bd 0x2d4e01480eb19ad 0x1fba5b9c20905d5))))) (q (q (q (q (w 0x2c7417747ef8052 0x1c4c2be83530a0e 0x16945844ba78e22 0x123c38c4be78dd6) (w 0x30f627386029867 0x2baa65fc48d0071 0xa45f085091dba 0x131432c8ac899af)) (q (w 0x338e36c8a4299bb 0x28d44044d3d8daa 0x28d637486d09013 0x35fa6a6c65b0c25) (w 0x111c28d4d598232 0x35fe6ac851f1acf 0x269a6c5c6db1449 0x191c4fd4d9d8dae))) (q (q (w 0x18ca4eac9d5146e 0x1c6c3684da38d3a 0x1b5436b89968e37 0x394e36e8a1e9c2b) (w 0x1492737ce15134a 0x1b545164aab9556 0x3a2e36a8a129cef 0x2cfe31a8651167d)) (q (w 0x3aa626584c713f5 0x3b2a6d2c1d51b49 0x1b2c28f4eb187ee 0x3b2e0e181609d6b) (w 0x11dc2f54edd8256 0xa40b74eef8bde 0x1d36014874c82df 0x1d42001c0290005)))) (q (q (q (w 0xa43ae47518052 0x1d4e01487528ebb 0x1ee23acc0290eb1 0xa43dd47b98052) (w 0x1ed601487b48f77 0x1dea3abc0290ead 0xa4125477b8052 0x51601481448497)) (q (w 0xdb23ccc0290f31 0xa4681436d8052 0x3f601480fc9a07 0x1e62014c0291985) (w 0x14fc50f4cc38972 0x155c4594ef19182 0x279a778cef10a7a 0x882779c0ff0212))) (q (q (w 0x20823d7c7590f5e 0x1d643dc47b38f66 0x32c06681a29deb 0x133415887988197) (w 0x3be618c895a8563 0x265c77ec31912b9 0x3c0607a8b609dff 0x3c0e18c832d114d)) (q (w 0x2304785cb1712d5 0x3c463028cae9e1f 0x347420d83050c65 0x1b43a6876c860b) (w 0x3c5e26286b28edb 0x21aa790c57f182d 0x28a400a800b0022 0x19cc26d86b89453)))))) (q (q (q (q (q (w 0x3cb63ae845e9e4f 0x3cbe2dc85a51179 0x3cd625c840b0879 0xf2a6b7c1d31add) (w 0x1b5c4534f3f83d6 0x1b0a7a4c8c11e8f 0x6ac0cb4f4b8cda 0x123461941ab832a)) (q (w 0x3d067a08dd49867 0xac7a8c48708a5 0x3d4e1f78e651c4a 0x326e45f8c9b115d) (w 0x3d47aac0ed11ad 0x9fc13e81969eaf 0x30160fe8c0484ff 0x8c53a4f598c66))) (q (q (w 0xe2a7adc2e705d2 0x18c27aec24d04a6 0x39127afc22b084a 0x16247354f6186be) (w 0x148401584529ec7 0x8a47374f6587ee 0x1f363e688669ecf 0x28fa7b4c051084d)) (q (w 0x1b6c4d04f6b8da6 0x3dbe101861e9edb 0x3b5630f8ed50c39 0x5ac08480ff07a9) (w 0x19446574f7183ca 0x15642134caf8ca6 0x18a45264f738a86 0x194632986510dae)))) (q (q (q (w 0x194e2d484f11c49 0x259c3288caf1341 0x18524d0cf6b0ca3 0x3db2135c26504d6) (w 0x29343288a3f0632 0xd743dd46519342 0xd943cc49a186aa 0x19463288966947f)) (q (w 0x1be24b3c1d90789 0x3a1a1f4c3e90b0a 0x1eec4254a4d80b6 0x1a2e34587989097) (w 0xbba657cd771055 0x32bc2f44e878406 0x3d46294caf87be 0x311e62383c69ed7))) (q (q (w 0x3092214c0550851 0xd4c1744f6d81ea 0x3dde091815c9eeb 0x36ae30b8dab0c25) (w 0x21027bcc0e51e59 0x50c5cf4f7b8eae 0x1efa5cfc4f505be 0xae403380630ea2)) (q (w 0x17bc2c08cc49efb 0x4bc3ae4f7f8bd6 0xd6c37d4f81824a 0x3e1615983c09f07) (w 0x7647644f8786ca 0x30ee2c88c3a9f13 0x1eb27c5c5870be1 0x3922110c2210ef6))))) (q (q (q (q (w 0x2d7a3d6c7470b62 0x25d43714b5f822a 0x354e02f8d5292eb 0x3e3649484bf0f31) (w 0x3d827c7c57d0be1 0x8741214f919816 0x233c76188c49f27 0x1dce3b9806c9f2b)) (q (w 0x291a7cbcf8115d5 0x2aa44d34f998d5a 0x3e7610c88069f37 0x3e7e47785d512f9) (w 0x3e861ae820705dd 0x1bea7d1c4e508a1 0x8c43184fa586b2 0x127425186ac9f4f))) (q (q (w 0x3eae052805c9f53 0x1ec43f9840b07d5 0x11ec2cb881f1042 0x1fce1ad82e68b2f) (w 0x20861ca839b0f69 0x25ba7d6c6051a6d 0x1fd43d44f9b9f36 0x3eb44c343eb87d6)) (q (w 0x86a7d7c97f1302 0x19441d04fb18cf6 0x96632882588743 0x2e5a342c6510d09) (w 0x19441c14b978ca2 0x2dfe3288b7e8707 0x2f5a1bec65106f9 0x19445954bd78ca2)))) (q (q (q (w 0x327e3288c9e9657 0x2a5c0c6511701 0x1944163400b8ca2 0x463288010858f) (w 0x326200ac6510029 0x19446ab4c998ca2 0x35563288d549aaf 0x34ca160c6510581)) (q (w 0x19447734d338ca2 0x13e328804e9dcf 0x363a772c6511dc9 0x19447704d8f8ca2) (w 0x350e3288d429dc3 0x30127acc6511eb1 0x19447a04c058ca2 0x25147d6893a8ca3))) (q (q (w 0x21ba7a0c1fd126e 0xe5c3dc4fb38016 0x125c13f86809f6b 0x3ede0cb8aa70e2e) (w 0x3ee6005801510ad 0x3eda7ddc015104d 0x114a7dbc3870dd2 0x447d94fbd8116)) (q (w 0x19c430f4fb3802a 0x544034fbf8422 0xed412c4fc18016 0x3f1607a88a69f87) (w 0x25401d4fc792de 0x3f2e1b087009f93 0x3eee00580111f75 0x3f361aa835d0f71))))))) (q (q (q (q (q (q (w 0x18927e7c3671195 0x3d44c34fd18cda 0x3dc4524fd3917e 0x22da7eacbe31136) (w 0x16945144fd781ea 0x2c3e58788ca9fb3 0x2f27edc2131d59 0x6c45cb8fdd8576)) (q (w 0x6c604a818f032e 0x5827efc0a90179 0xe543cc4fe180c2 0xaf416282589fc7) (w 0x5dc12c4fe58486 0x2e5c0cb81910132 0x3fa61cd87989fcf 0x9627f5c5d511d9))) (q (q (w 0x17921d4c3af0752 0x26ea1d7cc510966 0x4400b4fed8b4a 0x1c627f7c00b002a) (w 0x21844534ff184ee 0x3fce5c0871490c3 0x2be27fac48908a9 0xb7c4374af98556)) (q (w 0x3fe62ea88f09fef 0x1aea7fdc6cd060d 0x3f027fec691058a 0x3ffe6428fc18022) (w 0x29d27dcc0111f71 0x216253ac02706ba 0xd4412c5001959a 0x39c079875ca007)))) (q (q (q (w 0x40061ec9000a00b 0x10f2803c6d31171 0x50c4f3447788ee 0x3c9431850098292) (w 0x239407788c09e4b 0x403636c8858a017 0xea1d8c3b11dcd 0x844617500f83ee)) (q (w 0xc641858988a023 0x1a5431750138daa 0x9645e78cc8a02b 0x3c7e0ed8f1e9993) (w 0x2b2a80bc5d3123d 0x247a565cbe1098a 0x19ec12c50198bb6 0x40762918e6ea037))) (q (q (w 0x4d442b501fa026 0x162c0e98aca826b 0x40863f588549597 0x408e49286811ac9) (w 0x3c6a560cac117c1 0x3c6e310861f006e 0x409636c86dd1339 0x3112813c03d0eb1)) (q (w 0x322479250298b12 0x40b681083c4a057 0x383c6fd868719bd 0x407e191901e99bf) (w 0x1422817c7911db9 0xabc1e250318042 0x176c2f1891ea067 0x1ffe3ff8160a06b))))) (q (q (q (q (w 0x2dfa81bc7370dcd 0x407c5e150398806 0xfc43125013a026 0x174448f501f8cde) (w 0x15bc2de503b8b8e 0x40fe3028f36a07b 0x410612c8c052029 0x2692821c6c50dda)) (q (w 0x18c0af50458dba 0x412602f815ea08f 0x115c22d84a505c5 0x41360ea8898a097) (w 0x413e10a83f90c49 0x414609581c31039 0x3cb2829c5d51212 0x2acc4274f2d8822))) (q (q (w 0xfe4807904e909f 0x4e409a4ab3842a 0x4e636c8a24826b 0x403e36e8319114d) (w 0x2e8c82acb1d1ec1 0x1b7418c89a6a0af 0x164c2c28798a0b3 0x164e1888e6e8b0b)) (q (w 0x3dec333505b8a46 0x75c26585f09ef7 0x162c0e88bb2a0bb 0xc644c6505f9746) (w 0x2302830c6dd0652 0x418e80e86d5062e 0x311a832c7531041 0x311e0ea8069056a)))) (q (q (q (w 0x4ac833c5d51211 0xd848298a2ca0d3 0x26fc83180f514ae 0x418c5f590130daa) (w 0x1b5452b9013137e 0x41ae1889044a0a7 0x247a829d05b20a5 0xc64829505b8b8e)) (q (w 0x403e196900ea0db 0x70c0ae506fa0a6 0x3abe1ef8eaea0e3 0x1f2c09581c31a3d) (w 0xd8436e82e911e2 0x41bc8368bbd01ea 0x311268fd0130baa 0x4ac40e506f8262))) (q (q (w 0x414c68f9058a0e7 0x2dbc19690529a3f 0x41d619688c296df 0x404c5b78beb1769) (w 0x41b45de906d1a3e 0x2dbc8368c3696df 0x28b25b7d0530652 0x2ef636a8b6f0e62)) (q (w 0x3cd43b2841119ad 0x335e26586b2986f 0x76c68fc2b50789 0xf063b483c09e6b) (w 0xba4175835d0419 0xb0c15d82588ed3 0x76c55d8f34a0a7 0x1bd455e506d8996)))))) (q (q (q (q (q (w 0xba453a8c08a0ef 0xf9c7cb4a7581ea 0x1ad21f3c5090a0e 0xacc1e35079855e) (w 0x2dcc7cb85eaa0f7 0x206c55f8c0b1056 0xf9e0ec80f507ce 0x1b545b7872f14a5)) (q (w 0x12dc22889fc9f2f 0x17bc1ed83df0812 0x29a441a85090a4a 0x1e243c38791157e) (w 0x148c2f3856502ba 0x1ee283ec4ff02aa 0x1d641aa861120f2 0x2dcc1748c090a12))) (q (q (w 0x302c55f88511f42 0x17bc41a882b105e 0x76407a83e7097a 0x41f41f3c12f024a) (w 0x1b544f281d91f2e 0x418c5de901301ea 0x184636a8b6f20ee 0x1e1c76c8a691ded)) (q (w 0x1b740ae89a51a7a 0x2af47cbc0f503b2 0x302283bca390dea 0x17bc6628f81003e) (w 0x1e44605882b02c6 0x3c844f2881b157e 0x19e480c4f2181ea 0x1814788861d0d36)))) (q (q (q (w 0x3c8428483db1a7a 0x3d40ec872f14a6 0x242409889a51472 0x26fa790d0770256) (w 0x4c44d28f210622 0x418c5de861120ee 0x184636a8b6f2026 0x2ef62ce85ad123d)) (q (w 0x28b44fe8a9d1909 0x41de33f891ea033 0x31427dac3931f69 0x2bb283cc69d076a) (w 0xeba83fc5b1172e 0x40d2840c5a51656 0x420e37487110cf2 0x1b54842c5d51459))) (q (q (w 0xba41a98aeca10f 0x70c0ae87891626 0x421c48490898256 0x418c07a8b6f0b62) (w 0x422e36a8a2d2026 0x242409587cf1af1 0x422c472835f210e 0x404c83180f50daa)) (q (w 0x422e0ec907ca10f 0x2a0c33983e714a5 0x2dbc81a85b92116 0x418c07a861113ca) (w 0xf9e36a90872026 0x404c1f3905f11c9 0xf9e83186d5210e 0xf9c484812b20f9))))) (q (q (q (q (w 0x418c07a908703b2 0x28e21f3c6d52026 0x3d46fa9083a106 0x4ac7cb508b83b2) (w 0x3e5c84589089f2f 0x1b541f38a39210e 0x404c831861116de 0x4d408481b087cf)) (q (w 0x326209ac087122e 0x264a308cd51172e 0x2dbe18c899916ca 0x266264cc12b20e1) (w 0x3427fcc3191ff2 0x10442cb8a750ada 0x142429283e107be 0x2c4c55f8a691ec2))) (q (q (w 0x24d462287890f0e 0x3d409581c31932 0x3ee22cbcff901a3 0x2a4253ac5db0bc6) (w 0x2e5c38a4ff98812 0x1c542f18f2ea0c7 0x22843748d93172e 0x1ab45fb85eea10f)) (q (w 0x3fb62dc8fec97ef 0x422e0fd8e831289 0x1b9a846c319119d 0x15141d0508f8abe) (w 0x42461c08a9e8a8b 0x424e37484b30e55 0x2542791cf230541 0x254c83086dd062a)))) (q (q (q (w 0x1a4c3195061a0c2 0x425e33a83a0a12b 0x264a307c60f0a11 0x86a84cc9990ab2) (w 0x425c574509b84ee 0x15bc48f50978f92 0x427e2c588e4a13b 0x3ec630e8fb10c41)) (q (w 0x428651c864514a5 0x428e1fc82190c41 0x3752852c0570c61 0x190c51150a78d3a) (w 0x1a7431750a99456 0xfe410a8eaca157 0x148c2c9896aa15b 0x341504593a0c2))) (q (q (w 0x42c60958908a15f 0x327c1bf83a1214d 0x2c008880aa14f 0x1b542c950b3802a) (w 0x3a1e6058e868b27 0x42d651b863d1461 0x3ff284ac4172129 0x30148554ffd8cea)) (q (w 0xfc45c850ab84b2 0x42de36a89be9723 0xcba2c9d0610b26 0x169438a5061a11e) (w 0x1a4c2388258a173 0x1bac37681790d2a 0x42ee33986750d8a 0x349285ec67504b1)))))))))) (q (q (q (q (q (q (w 0x3b945e383030896 0x1aea85fc6910f92 0x39ba860c67504e2 0x148c34890c11dca) (w 0x1a4c71f50c39292 0x2c3658682589c7f 0x4202702c0f51c09 0x3f5484388a10712)) (q (w 0x148c3878ba701ea 0x421e34c8ee4a103 0x421a840d0810e21 0x4272843cb970712) (w 0x19d43398ee50d2e 0x1ba44a48ae90e2a 0x73c46d46978e5e 0x4316002821aa13b))) (q (q (w 0x1b9c48790bf1b8d 0x25ac62689590e82 0x431e18d8562a17f 0xeb47e150c98dce) (w 0x195c2048b8a875b 0x30cc01c4b8b896e 0x321c362861d0c3e 0x2fa01cc66d0e82)) (q (w 0xcc017800b096a 0xb4c10186250806 0x1ae43618ba704e2 0x17f43008fd51eba) (w 0xc6c2d6859d0b62 0x164c1dc85232192 0x1c243a086e70cda 0xb4e76b84ff0072)))) (q (q (q (w 0x148c27f85e72191 0x3faa2fec741085a 0x164c40d87911932 0x228c1ef80f50a12) (w 0x31342fe895f0636 0xb4c62645fd929e 0x10b44a785fd12c2 0x2e5a169c96b217e)) (q (w 0x18ca2fecee50d3a 0x1a7477246018606 0x17f61c485fc8e13 0x10ac6284ba78e2a) (w 0x1ba46fa8ba68857 0x228c83081d9121e 0x371c2c983b9211e 0x415c4654ba792b2))) (q (q (w 0x257a5d3c593174e 0x2d964ac8ba716ca 0x2d9407a908f1145 0xa6416a4b6592b2) (w 0x2d9216ac0c7017e 0x1bb480d4b658e5a 0x19ec1d48b0c974f 0x16e43884b0d8e2e)) (q (w 0x176c7e04df58cf2 0x2d965b2894e9f87 0x23b438a9079172d 0x243c2f48df70afa) (w 0xf7c61b501b8dd2 0x20ac55f84c50c8a 0x42e261bc82d16ee 0x1a6c34e8fc1172e))))) (q (q (q (q (w 0x30dc4b08e0f1bea 0x255448789652036 0x13145ae88cb0dd2 0x30de4b48dc70b26) (w 0x1c6280dc489127d 0x2e9e5cb8715174e 0xe2a215d0930855 0x3447f5438b8682)) (q (w 0x164c4af89650dea 0x228c2ae86e681a3 0x34661b895f01a2 0x3ec261bd01b0e21) (w 0x3fc46174feb8806 0xabc7e64ff18cf6 0x253c39680d0a037 0xd42068c2d316ca))) (q (q (w 0x2cac48f82dd02f6 0x1c5c33d867904b2 0x1ba44a48be9172e 0x2d962dc903485a7) (w 0x30f2345c6890d15 0x2a7447288990b62 0x6e40e181bd038e 0xf1a61eca2d13fa)) (q (w 0x306a55dc1db1576 0x3a1c40d4c1b8212 0x15f438585070c3e 0x4186068896a9d0f) (w 0x19e4773909320b5 0x252457687111eba 0x5f2576c7310dd2 0x15ec27e508f8af2)))) (q (q (q (w 0x2e6c1a880dd81ba 0x14e4329457b85ba 0x422e100908a8ca7 0x33223f7c3cf0fdd) (w 0x2145594cc98706 0x421e39790869567 0x4d2345c64d0d15 0x240d8413583be)) (q (w 0x4d609d81348363 0x6c2586cb971619 0xc3c06841b183be 0x2b2e56588ca81a3) (w 0x23c2068c0d11899 0xd4c5cb905120f2 0x3814846857d0e2a 0x1ba448b859320be))) (q (q (w 0x25bc45389990e5a 0x4092626c32d0632 0x2dba626cc4d0632 0x34462687430bce) (w 0x1bb485e4b6f8dba 0x31365cb87150e32 0x1b14376901104b1 0xc8c5b7508d961a)) (q (w 0x179c2cb4b6f81a2 0x267c39686e70ac6 0x148c27f86f512de 0xc640aa842d0b26) (w 0x3445b7900f0dba 0x75403481628b2f 0x344191859696df 0x78c2e98ffe8b2f)))))) (q (q (q (q (w 0x3ffe246871083c7 0x314426d86731d9a 0x414448483b3206a 0x1cbc34b83532186) (w 0x1b744d285230dd2 0x420a766c5970b26 0x1a744848a430c6e 0xd4c5cb8ee520a2)) (q (w 0x2394388871504fa 0x2524702905f0afa 0x292c36e89a507ce 0x3b9637485930b2e) (w 0x39042ed90772155 0x41464a486cd05ba 0x42b483bd07d1471 0x4144761811f2012))) (q (q (w 0x1ba40ec8b650e2e 0xd4c36e89a50452 0x165c2c9835f11ca 0x3e5c0959076a107) (w 0x18dc790507783b2 0x3b948418f219486 0x41dc4848a4b07ce 0x420e2cb859314a6)) (q (w 0x47c38b90511d85 0x764702907d0afa 0x8a483b89090dd2 0x165c2c986dd134a) (w 0x3b0c36690aa9c0b 0x239408f83770712 0x252482f907d1c0a 0x8a483b890903b2)))) (w 0x165c2c986dd134a 0x1c0b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,14647012062339038109700),(28,76473745654667421163258044),(39,75264155684704446714396840),(41,113260906135695),(50,10330559504839539302405),(101,10551816850933027086355),(104,9335173989971278880853),(110,117661972979867),(111,968373436358566035),(126,207993875794555023565875363844),(154,5131994374424140835062396730089526),(156,126458870366295),(162,212945636025492529259076435972),(165,8523364128893101547655),(169,963857191877664901),(183,2150128559605231334346751075393563),(188,1121527164602957921),(213,8117414156583860076684),(214,8117283551094752051340),(216,42041297915282561720822145164371886213),(217,37783101264009320020279328),(230,10330307299411780313096),(241,5192923324204827137576655434014873),(244,8523364151435908554902),(250,548888),(251,138554573168781),(252,186922681524277),(261,1315079681447600132),(262,1315106069726666756),(269,810742502202318980),(270,1026919682631049348),(272,32040297616812779986280454),(281,819750800968704134),(282,69520282076803788751044742),(293,1806001728584532012),(296,77380144857956366622785709),(298,1121515617717125216),(299,39881383643390443131807643919503704200),(300,102266259734690),(309,1603338648727035949),(311,8855301943827497287845),(319,8744747577974843482260),(320,235299515310100),(324,86440004095051986280595478),(330,99136086640987943144570948),(335,837769598330101906),(336,8523413684433464918150),(337,7047444454062500708488),(344,1248986025796747394734326425294449235749904430),(352,1085494516742758562),(355,869296994543485073),(356,1085494517548196002),(361,5132063717807273848310778356277368),(362,4868293345967529398097962876371080),(369,1035945575865442438),(386,8781690628811464974519),(390,10268098612),(410,614076294861681134167680811156),(418,9298023808193998979227),(419,1017928977191755954),(422,124258908332187),(423,1711436585461260333),(438,307041168527758110209454997532),(446,869298643609600157),(449,851279847053607069),(453,7084410015749225414812),(454,187470759501844),(455,1445708812874547232),(464,106115691282594),(466,8302025743848535761056),(468,860288145685758111),(470,105014904504479),(471,77380587516763741875585182),(472,77380587633858430155284642),(479,11400380605617169367072),(480,279807093712908628154984661040),(486,80273342496835),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(499,74959636293042663605313601),(500,7708117872316008457067274237943812),(501,10810242428942808555524),(502,11953940565911115702276),(513,954875284611965060),(514,1026932878649892996),(515,68916741666351189388239046),(521,12027736550504854511622),(531,963883583378350214),(532,1035941177416278159),(533,9445872508401847091374),(543,58035080926042198874169369),(559,15053020595190753755202),(561,923326993851793540),(563,1117003217701371920),(564,932334193106534532),(566,1135039612551176399),(567,986377388634980484),(568,119860593524899),(571,99135754550044025355288644),(577,126034501605920164077404172),(581,4868332964281059952614886513688712),(614,2271892346101135253292025345753104),(618,307042076661112988414421516332),(638,981902380739747986),(642,1589821251701473300),(674,1139536612759691426),(699,1711436584387575837),(701,619038331847659695132846284983),(706,2535563671855448907461402672087084),(713,712768),(715,9335173963580785205268),(735,1135030266232471708),(737,3088737),(766,77380587548272994267971741),(768,1071983718196306103),(771,15436906723),(773,13023964332519596982357),(775,12544258903614410760212),(776,5192923329041010049393837890355357),(788,136905171460322),(807,1135039063399170220),(808,9335137974922853720226),(809,1139534415213011077),(810,235851754471456),(817,14020088501504192389180),(818,1711436584655921197),(819,13429734148748914294828),(820,307042983687519092713074475052),(821,563003284097843229),(832,1080994217999302828),(833,968391031027835033),(834,77380550699847784177467564),(837,279808000370424893023302664236),(839,1648378493358686254),(843,9335169526508390113400),(848,77380587593325485431103688),(862,1085497268072218800),(879,1819520227001155638),(895,16644751528),(898,1017935026519163058),(900,77380587548269695196299426),(909,1157556511042060466),(934,1751936540138848260),(935,9445854479158320095366),(936,1769950938648330244),(937,1787965337157812228),(938,1873515038850056200),(939,1751958533056086060),(940,1823994134176776196),(941,3318039),(942,1842008532686258180),(943,124259512500402),(944,16711360564),(945,27808430103891370167156756),(946,99136086627470547662479430),(947,3579060207452397240342),(948,93098061459261193252405252),(949,414377898989232148),(950,21763099804354644795244548),(952,3318025),(953,15089760920264280948740),(955,3350799),(956,3547409),(957,1769972931565568044),(959,792726454291169289),(961,1585320401255964704),(962,3514653),(965,3449113),(967,3514649),(968,3547417),(970,3318043),(971,27807507699133690547486740),(972,262470492037476332793191841836),(973,3547421),(974,3383583),(975,3514655),(976,3547423),(978,3219749),(979,3252517),(981,32154296157680088226234794372867031032733720944672),(982,1139540463197888669),(983,30830043577577798159613956),(984,14352044320389790793794),(985,12876304794493026664514),(986,1783483730447679532),(987,14942340130748496445506),(988,1819512527466643500),(989,1842030525603495980),(992,18611342099259593226771535723690819600),(994,37783101295547712826540092),(995,1391681011582730300),(996,139104396042430),(998,207261498900500),(999,154485410668564),(1001,3547447),(1002,9445872513899875115196),(1005,14757679017633627095070),(1006,3350847),(1007,1031445275377049801),(1013,3547457),(1014,3252549),(1015,30225949719762040749342724),(1016,3252551),(1017,1387177408666705956),(1018,3318085),(1019,3318109),(1022,4612172464368527114300),(1023,257515709381282286892631638024),(1024,3514697),(1025,80273342496875),(1026,14610298737421724516418),(1027,92368775725188),(1028,1026940575633997924),(1029,900800198816596040),(1030,954843394345042004),(1031,1396146124343336982),(1032,4612100385331395133472),(1033,34155733486841473699938324),(1034,563009333223923780),(1036,136901412724790),(1038,2213847997219260776468),(1040,14610298723676822274079),(1041,864771401797632064),(1043,1134987379439861884),(1044,10330415389651463487507),(1048,15827743314989084311569),(1049,1080944183911415920),(1051,1878060425221546052),(1052,1153054011731583152),(1053,3481957),(1057,277331515718200808123054522372),(1060,963850593599782998),(1061,1652879341253935148),(1063,3023157),(1064,3481969),(1065,127008760971335),(1067,819735405523927094),(1068,1035908187637710950),(1071,3121529),(1072,6715317487940734992405),(1076,684627416702812184),(1077,1008886589873487968),(1078,140754200207513),(1079,810728206269186100),(1083,657604719426961424),(1086,76472860084835697019748486),(1091,1491011),(1092,1134992872366907445),(1093,900799097895395409),(1103,1031441426146336915),(1109,1040449724912705683),(1110,8449581680390435315848),(1118,981897982155882520),(1123,8892362091552025682056),(1129,9187518998432538239112),(1140,1932099771183996948),(1146,14428954654),(1147,711649014467035166),(1158,9445872495206566863053),(1160,8892362086054467592393),(1162,111225787599526599590420497),(1164,10551830374376292950030),(1166,33852395074151213481426960),(1167,1117012568181407864),(1168,9445818464106740195533),(1169,9445872513899875238061),(1170,139104932700348),(1172,1441187618040832017),(1174,139104932864216),(1176,74962293115141568198664312),(1178,382842804113686548),(1180,3579051200253008257049),(1182,4612194975767178092576),(1183,77380587633869427754893516),(1184,633901773527709959895014596805),(1185,15385724105081305604164),(1187,8412688192242479177875),(1189,139104932864213),(1195,633901773527669425848832401556),(1203,11806353092076257017881),(1210,4464580475937247166496),(1218,127008962560166),(1223,9150490364358582894712),(1224,959359089875525766),(1232,15089914069593136472110),(1237,972895730300788883),(1245,981897982156210240),(1250,1153054011597578416),(1252,8855464075059792781364),(1254,8855464076159304409142),(1256,8412616104406569263134),(1258,1080989268317249641),(1260,8412616117600708796470),(1262,1153054009651175600),(1263,8412670170691841892436),(1265,9298240002412830990441),(1267,1116972980930379896),(1269,8855464092651978825812),(1276,66497856833787026402869393),(1285,981901280825409620),(1293,981902380337037398),(1300,1008926177124515936),(1306,139103389237426),(1311,20771337592410081520240230993746149422),(1316,1080983771162443888),(1318,972895731106242695),(1320,6198808639034265870361),(1324,11806208974138932191261),(1325,8855473083358559150134),(1326,5132068674705623946038599567777845),(1327,2892057),(1328,563009333223923732),(1329,3416421),(1330,3210048738393241862152),(1331,1387155418501259289),(1332,3383639),(1333,3383607),(1334,1265545583842869270),(1335,3416445),(1336,114859759342597481028755488),(1337,563009333559525408),(1338,112162401148982),(1339,130857387319462),(1340,194067829268500),(1341,1080990362527146085),(1342,544759509646406076895413289100),(1343,66497856775239681491239059),(1344,77380587570808037050065044),(1345,140754468831452),(1346,6936791021115222950025),(1347,7969952822025367224453),(1348,7969952822025367494789),(1349,37783101322573159686963280),(1350,1387141674135953433),(1351,1387144422915022873),(1352,1540278906014392345),(1353,10268639296),(1354,139104932954332),(1355,8707854093673298853940),(1356,8006751685094735937600),(1357,977347095474798616),(1358,977347096280104984),(1359,139102986444988),(1360,3121473),(1361,123159664394295),(1362,279803768724205352552310767636),(1363,139104395952316),(1364,139102986444981),(1365,194069641347094),(1366,10268639284),(1367,16980582616),(1368,1008925072109273184),(1369,76171182104311845520310405),(1370,118209580007454),(1371,98961818288158),(1372,235851754373152),(1373,3579028674007997480977),(1374,141295566651456),(1375,3416405),(1376,1589826199973699657),(1377,10268180534),(1378,4295409688),(1379,1873550777474744352),(1380,37782916796576829731733536),(1381,415995005476271820456661164097),(1382,1040455772025577641),(1383,8523413693780588945577),(1384,68311392817365298662866998),(1385,1040455773166575782),(1386,68309917077839401898655768),(1387,3514721),(1388,2892097),(1389,2398355985748044578848),(1390,1932097572630560800),(1391,8523368657784919367830),(1392,8053587992),(1393,3449173),(1394,136903560536150),(1395,8302007727800893153481),(1396,140754468831420),(1397,123314344747336099095494722),(1398,5132063717202663364543177309782136),(1399,8412724170455587283040),(1400,19647332212727234408218646),(1401,689132662241525788),(1402,8117540287063462060180),(1403,77380144799410671112683673),(1404,1441256895997812768),(1405,1139548159443697773),(1406,1139534964968611987),(1407,756688860037677108),(1408,9445872508951536042172),(1409,9335174030111373131952),(1410,7933005284632488460420),(1411,1013430876867567764),(1412,9445872513898734067869),(1413,9335025395928627650708),(1414,5132068668962635871980456785469597),(1415,756693258352181276),(1416,972890232944377992),(1417,3416373),(1418,10268532790),(1419,92919001186358),(1420,9445872508949925167261),(1421,1126024165952250003),(1422,2793781),(1423,382843355278901268),(1424,1535786853541388356),(1425,7969961829224621981831),(1426,7969952819276588228755),(1427,8855464059666629992472),(1428,1071983718196240553),(1429,105015642783906),(1430,229253879201812),(1431,29319845709414273399390228),(1432,3514709),(1433,7895931627206777421888),(1434,3449209),(1435,21542936680),(1436,3088725),(1437,29319845709414272392757277),(1438,139103322153148),(1439,69823804902881143901438114),(1440,9445818464105330745541),(1441,1031448573777313925),(1442,3121461),(1443,209460992057364),(1444,563000534983155732),(1445,563003283292266521),(1446,4612100396326712680473),(1447,7969952819276588228756),(1448,136899398918168),(1449,14942159953224739758086),(1450,2398346974700163563540),(1451,136903560208470),(1452,6715317457704702353462),(1453,208922041360444),(1454,3579051200252807127069),(1455,8449599696438547423365),(1456,2398355985748044546068),(1457,68725181423645),(1458,9335169515511327465592),(1459,136899398647832),(1460,1031448573777617060),(1461,1017933926403367090),(1462,711652310518341665),(1463,10330505479785952739345),(1464,972895730301067411),(1465,1387164214124249093),(1466,1040437078246555702),(1467,3449161),(1468,31435650338658765123092488),(1469,279805884528888644087987830792),(1470,31435650338658765257310216),(1471,9298240002969432588484),(1472,1139514621721690274),(1473,229256563753020),(1474,194072191664188),(1475,4612122918174146920480),(1476,229256563884092),(1477,71636566447463096423882820),(1478,1589806406750928928),(1479,1139534965237235890),(1480,1139536614974398665),(1481,1139536614974398628),(1482,1139534964633067667),(1483,1139514621251829917),(1484,2531609),(1485,1126024165750956215),(1486,563009333559468052),(1487,959367336615452819),(1488,1017933926738911415),(1489,1531277205324603421),(1490,207264116547652),(1491,77380587539282836839481501),(1492,563000536661000252),(1493,3579082717203660242976),(1494,1531274456545533977),(1495,136902151159862),(1496,1040441476293132342),(1497,187473242849312),(1498,123157516910679),(1499,1585320401322909721),(1500,136901411995702),(1501,12987016787981905764384),(1502,9335169517714511872120),(1503,810733703222796349),(1504,8855464076159572877366),(1505,100067638435892),(1506,117661971939383),(1507,1153054011731607725),(1508,563003285909766176),(1509,4612122918173140230176),(1510,4612122918173140230169),(1511,138000387637410),(1512,140754200223957),(1513,118211727753246),(1514,117661167575174),(1515,77380550699847784177729740),(1516,116560447070292),(1517,176480005750844),(1518,4612172442924828983328),(1519,1585329197751148561),(1520,1531279404817883209),(1521,810733700538114069),(1522,69219341839917901509468180),(1523,1153060607526084765),(1524,127008962437295),(1525,4612122914324849532953),(1526,136901480054836),(1527,208923115102300),(1528,1017933926738911410),(1529,8412616116498780954676),(1530,563000535318700052),(1531,34156213174255431157678112),(1532,1085498363892047953),(1533,1261090910939324436),(1534,8412616117598292582454),(1535,1441249191900200992),(1536,136903559659584),(1537,1531305793096949828),(1538,1040433780048076967),(1539,66497856896837421320347788),(1540,1387155418031357977),(1541,3547445),(1542,136901479956544),(1543,136904500060260),(1544,136902151143476),(1545,123159731503134),(1546,229254349103124),(1547,436899747094331412),(1548,118210385412126),(1549,66497856775238581711151237),(1550,13023869734385554604100),(1551,257520848017045989606124191776),(1552,141303955292272),(1553,279804977834523939713378205728),(1554,1531279404348022804),(1555,1265547233580154912),(1556,756683907134595081),(1557,1265564827779727392),(1558,29319845686869884097691656),(1559,1139536614974136484),(1560,864776896871931929),(1561,1153060606586691772),(1562,1531277205324406804),(1563,77380587633869427754893521),(1564,1585320400852877341),(1565,1585335794820947993),(1566,5192923331152534498019445418762271),(1567,616558821707591674436558168089),(1568,228704928890912),(1569,209463475404832),(1570,3394583733124747935764),(1571,34154847921514998585786385),(1572,1445673074249875476),(1573,19647332181193240051105812),(1574,77380587593326032367927453),(1575,10330505461644010881029),(1576,140754468847806),(1577,229252201357332),(1578,6715326459403781218327),(1579,34155733401259335542374420),(1580,186926976696405),(1581,14362788008),(1582,14362673207),(1583,19647258394216945212899336),(1584,37783101264017566357487648),(1585,10330415389651463372805),(1586,1711436585125814325),(1587,563009331076177940),(1588,37783101282028116039344153),(1589,118207701319704),(1590,1391681011582509109),(1591,1031448573240713380),(1592,125909249663140),(1593,19647258394216945212899348),(1594,972895731307806868),(1595,11806479192864883712025),(1596,4612194980716792684617),(1597,9150553435095270719608),(1598,1711436585461653564),(1599,66497856833789775383339156),(1600,1071983720276615343),(1601,77379554481080115515695264),(1602,77380587521266241387438240),(1603,9445872513900143747260),(1604,127008760733831),(1605,7969952822025031950489),(1606,140753462124734),(1607,7379517371482253041727),(1608,5111721883152247919017174500581509),(1609,5030552625516973389041000359534712),(1610,8523368653936024158343),(1611,42540427933789595742189732397735125202),(1612,10330568530181138620436),(1613,8855337958878606925848),(1614,77380144799410671918325920),(1615,1139516821281816738),(1616,130857387729094),(1617,7969952822021810364549),(1618,8412616116501197168692),(1619,9298185943824139755625),(1620,132506654761126),(1621,1878069771674361916),(1622,633898146418173672990025523362),(1623,37782658542159798133719113),(1624,1085494518957400233),(1625,1085494519158726825),(1626,106389641527147772022104089),(1627,14315051745353585434628),(1628,15385147569556574478372),(1629,102762421323924269040902169),(1630,99136086640987943144554504),(1631,995412079304810661),(1632,3579051193653321211912),(1633,17614238560735380151456110419145769004),(1634,123314603042287727034376258),(1635,111225344864159682825683021),(1636,6678505075586893078685),(1637,10330559504839942021139),(1638,1117010918913966200),(1639,27808430045344575414018068),(1640,77380587624847383616520312),(1641,9335025395928628043977),(1642,8117540287063797440645),(1643,111225344864159682556985361),(1644,13134824933800324931652),(1645,911158024905821670478988050469),(1646,309519165702428384634585186336),(1647,7464543298107294409687738402742352),(1648,12987016787981905797152),(1649,136354877866071),(1650,7932996253789706584092),(1651,15975159608603635302422),(1652,12987070831176964505632),(1653,4624934147632914851794182187778205),(1654,990910129817329812),(1655,8117535783463566090397),(1656,36558131129543863999906498686470004744),(1657,129757741613093),(1658,208915598762076),(1659,1126026915805282482),(1660,1878056576125411405),(1661,1711436584052072507),(1662,3088665),(1663,138552894521374),(1664,1153060608667033781),(1665,168797668150216573936684183442075429158916),(1666,141295566585920),(1667,10551758312384275669014),(1668,18858582120),(1669,1071983720075550921),(1670,1085494518957662409),(1671,990910129817288852),(1672,118209714241566),(1673,1441255788969967648),(1674,99135754568059523376398344),(1675,108312969494662),(1676,11806479192865621934111),(1677,99135754568056224505602065),(1678,1040449725718405270),(1679,11806425149670294814737),(1680,3088713),(1681,4464580484184322637832),(1682,132506654916774),(1683,8523251546600273789063),(1684,8117535783463230546077),(1685,4464580475937112850464),(1686,11806208967541325561887),(1687,1603340298196131908),(1688,623989487689483388551901184148),(1689,65894390187793823386845316),(1690,2271899778577775274351287710793772),(1691,132506655146150),(1692,1085494518957400239),(1693,7969961829224622252167),(1694,16644882519),(1695,19647332235236435579551764),(1696,9335169515514481582200),(1697,76473265944715673285705885),(1698,1603338648726937645),(1699,5030428807029197617490431284813844),(1700,9150670547930928717944),(1701,68916741670855888258367620),(1702,13134590744420476887108),(1703,62870009391721022342922376),(1704,1085494517078286505),(1705,12101951396803584270406),(1706,8412697195593711812805),(1707,564566552341255224669725327508),(1708,7859209291242790887558),(1709,4612172442925433061408),(1710,19647073881740212246355976),(1711,1121517267924459668),(1712,118210922348574),(1713,136905372655829),(1714,139104932954300),(1715,66498779337646440900501652),(1716,111225787599528250737033264),(1717,29319587319862861882433561),(1718,1585335794821406752),(1719,1585335794821242909),(1720,3579028655863706583048),(1721,9297978721614351212598),(1722,8523368657784918950023),(1723,1878069770600489028),(1724,10330415389101976133654),(1725,141302747938982),(1726,1157552112257278118),(1727,544758000333999643855835906182),(1728,968391031363379333),(1729,7969930301278451204229),(1730,972890232943943813),(1731,972891882211819653),(1732,7969952822025031950483),(1733,126458870366263),(1734,65289669010057028514799751),(1735,5192923329041194566386265514852509),(1736,1153060609002741965),(1737,1153058959734988959),(1738,16712081624),(1739,7895918079571503816727),(1740,15053002578593220976646),(1741,1585320400450560032),(1742,138550679928953),(1743,13134644787616005333065),(1744,1067478469435760772),(1745,127006881996966),(1746,11806208974138261053457),(1747,8892371093252916830377),(1748,1873515038850072596),(1749,107605171312670934074556420),(1750,11437274089914821238809),(1751,12544240884268098854917),(1752,13423403159),(1753,1585320400047513617),(1754,1585320400853147677),(1755,12215189607),(1756,126458200121478),(1757,12215189625),(1758,14362673273),(1759,16644374615),(1760,9335178533710866424028),(1761,9335065929974743072916),(1762,9445872513900143747292),(1763,15436415063),(1764,14362673255),(1765,9445818459157528420528),(1766,309519165813126863475016474677),(1767,563003283292291101),(1768,207264452050976),(1769,1080989266169765993),(1770,139104194404542),(1771,1589824000480419869),(1772,15436415031),(1773,63778253305456582278062212),(1774,126457260597382),(1775,69521204589670402100478086),(1776,563003284097597469),(1777,15436415097),(1778,229256563884124),(1779,1035937876733272169),(1780,16644374583),(1781,309519165960682801665646264337),(1782,1139516821281767452),(1783,1085493419445756077),(1784,1080956277666685001),(1785,1878056576125411401),(1786,9445872513899338244253),(1787,1585320400517603359),(1788,129757876101284),(1789,129757876101316),(1790,972895731307823254),(1791,1121515618656649288),(1792,959366237707739270),(1793,1040457421293019271),(1794,2821358721921440192999675343133829721831448596),(1795,869287097865052176),(1796,111225344855152483302449200),(1797,14429782046),(1798,139102516682909),(1799,1121527164602982497),(1800,8523368657784785150148),(1801,9187518998432739565764),(1802,14362787961),(1803,8449622216635707965641),(1804,9445872506202488479932),(1805,7969961830873688367239),(1806,12544240884268099248148),(1807,13134590746619634556964),(1808,8523368653936427344008),(1809,1391629878721429524),(1810,990910679573217413),(1811,136905372655817),(1812,139104932995288),(1813,72845344589573134576918664),(1814,3579051193653321211926),(1815,1711436584387518493),(1816,10330613566177009647636),(1817,11806208971389683367967),(1818,12544222866020157857817),(1819,11806353092076257116189),(1820,1585329197751197713),(1821,8117540287063193264261),(1822,129757741736132),(1823,1085494518957596873),(1824,127008761307337),(1825,77380144857966262831538351),(1826,1387155418501259293),(1827,1067452079008948356),(1828,9445872506202152771741),(1829,22079807592),(1830,8449581680390569533588),(1831,8523368657784315347080),(1832,9335178530960543547549),(1833,136353804124215),(1834,9445872513900143550557),(1835,139104932823228),(1836,139104932823101),(1837,8449626707038980866180),(1838,8449559153044570308740),(1839,139103321948317),(1840,972895731106570390),(1841,9335174015816044224660),(1842,972894631594926228),(1843,237502900961340),(1844,9445818464105129156777),(1845,1585320401322909727),(1846,1585320401322631193),(1847,16644751542),(1848,8302007727800557535380),(1849,11806353092075787255839),(1850,11363757346092111798297),(1851,136354475016279),(1852,139104396026076),(1853,1040457421494231175),(1854,140754200223945),(1855,9335065929974743187652),(1856,77682007278897709394215047),(1857,1139543212245663908),(1858,69219342056134121580953732),(1859,5213205735017699797974630426648596),(1860,71637304344289428509073540),(1861,123159664599136),(1862,1062975421308969141),(1863,10330505461644010897425),(1864,1387144422915022868),(1865,1139528917520589001),(1866,9335025395928627650713),(1867,1139528917520195737),(1868,8892303534860459868296),(1869,9335178518314481852525),(1870,9445746396616225054880),(1871,11806208975238779346969),(1872,11806208974138932191257),(1873,8449599696438547783828),(1874,990910679572709523),(1875,1153054011597578448),(1876,1080973868241920017),(1877,8449581680389965119635),(1878,127008962543780),(1879,3726625148993857298452),(1880,65289853509024612403519621),(1881,1153060608667254995),(1882,1022438075987951764),(1883,1071983719337238694),(1884,111225344864159680946511889),(1885,1135039063399170237),(1886,139104060448981),(1887,1157562008935899233),(1888,27918278760),(1889,824256599485046934),(1890,9334867750697129189524),(1891,206716307120229),(1892,11806479192865823432736),(1893,10330469432297236119560),(1894,42041723962263294454485421032051253268),(1895,436895896656142365),(1896,140754200305877),(1897,563009333559468064),(1898,8707894651362471149736),(1899,76473745654667421699965096),(1900,1040457421293019305),(1901,711647912471830561),(1902,10330568530181138620424),(1903,206716307120201),(1904,1013429776953188487),(1905,1080990362527146057),(1906,348491183990432047333270438144947492429844),(1907,77380587633858430155210914),(1908,1585320400047562769),(1909,779215655408902277),(1910,1878069770264682541),(1911,193520556679200),(1912,977398225181523992),(1913,9150292209824074612856),(1914,262463237744553761983627837444),(1915,188029843726358),(1916,136903426236500),(1917,13134550210373489336356),(1918,136903560454230),(1919,136903559659574),(1920,25692072022796618007052313),(1921,136900539498520),(1922,11806208975238779363357),(1923,61151627840759837748313717404443615249),(1924,1085494519158989001),(1925,136349710483510),(1926,8523427204579471057065),(1927,136347495350296),(1928,1071983720276615337),(1929,1139536614974202029),(1930,1031442526463664276),(1931,111225344864159682557190192),(1932,1071983720276877513),(1933,8449626715836416032917),(1934,1531292599292960788),(1935,12986944727637813633041),(1936,1575594755742067236610440180913335370084914683036974882841),(1937,591805162583386717836973244550),(1938,8523413693230765883526),(1939,9445872508952139899081),(1940,8449599694789079015572),(1941,571996610354761197641585180806),(1942,17614096576439607659686152916426702852),(1943,9335047910074916995096),(1944,1040455772226789511),(1945,4612122914324513988628),(1946,11806425167262682431505),(1947,136905372786914),(1948,238048294379556),(1949,131957302001805),(1950,12987016787981436035104),(1951,77378373754336014173970577),(1952,89617714692196),(1953,193528073035808),(1954,1080994217999302833),(1955,100065759666200),(1956,136351656902680),(1957,9445872508951535943856),(1958,972894631594852373),(1959,141303956168930),(1960,66801121450496542247518344),(1961,65289853518034010883276933),(1962,7822122094977765023765),(1963,954848886466486293),(1964,8781690619463803961513),(1965,762601289780525077914542292998),(1966,864795044384989340),(1967,1040455773166313607),(1968,1387155418836803613),(1969,12987070831176964382751),(1970,66498890031625530464845957),(1971,1117019715543572647),(1972,963883583378350217),(1973,1878047777884643353),(1974,12544240880419003080729),(1975,129757741858853),(1976,4381493223491685054086858595696774),(1977,9187491977934352736390),(1978,169337474686996),(1979,10330424396850718212115),(1980,17614096554156082120614521895129235460),(1981,277331515939669825596911108140),(1982,18610672720312785016853349397329739785),(1983,1010265462141191375150966652960),(1984,15089828501747556081668),(1985,1711436585125765173),(1986,11806425149670295044141),(1987,11806479219254303899693),(1988,96718677692073663508422681),(1989,12986944723789992796192),(1990,3568263527607189246879915393821370851401130001),(1991,1585388571379499040),(1992,1950105372258115613),(1993,564555066070044689668406050948),(1994,53803323994527478711566364),(1995,337598160564974656918751516927764807802905),(1996,111230030337156604477898832),(1997,8117436687224165285940),(1998,8449424029661579591814),(1999,98962489376798),(2000,11363649248705133256724),(2001,8892344072204908544196),(2002,1711436585125814331),(2003,1040455772025577607),(2004,13577312604388730724423),(2005,59847953106111429574983815),(2006,132506655170726),(2007,6641575525653079162932),(2008,76473007717332334281031812),(2009,981897982156111924),(2010,14905446628856175190060),(2011,76472970796814341418229908),(2012,981897982156128310),(2013,1135026966690889852),(2014,65289669010057028514947217),(2015,1085493419445690537),(2016,119860593524904),(2017,113263389245599),(2018,6715299436706505596949),(2019,6715425574331791884309),(2020,59243416400319521383055493),(2021,14020088505352482988085),(2022,14905446628856040955950),(2023,756690507694350397),(2024,1139543212245418148),(2025,8855247886883912065045),(2026,810733705034899477),(2027,8412399899736201928725),(2028,76472823227379098217324640),(2029,1040457421158785193),(2030,52896740328292604724740232),(2031,53199193144132843315757192),(2032,10330320810210796642311),(2033,17614096554156082120668585983056642079),(2034,72844643581776435227148424),(2035,5131994375935408803559223275454609),(2036,17614096554156082120668585983861948447),(2037,5132016674573996467982646822371460),(2038,9335047910077265846336),(2039,981897982155915292),(2040,9445872502354264948909),(2041,77380587633858429484122274),(2042,8744680039376146169992),(2043,6752319077325906935860),(2044,1540340479806398489),(2045,1022421581300023446),(2046,9445872508951669874857),(2047,9445872513899808006341),(2048,59848580340443732211957862),(2049,619027450555899340452879679642),(2050,15089819494548301324294),(2051,126454038732824),(2052,9150409306713055330424),(2053,9150287705672744869909),(2054,1035908187637710935),(2055,136900539768856),(2056,1139536614974136489),(2057,11342110772),(2058,1085494518957334694),(2059,9150598490336554901624),(2060,5192923331155670732768742554009624),(2061,122105677222655503727239217),(2062,16644489303),(2063,1085493418036633764),(2064,3023169),(2065,9335174029560946065580),(2066,15436529751),(2067,1824032070549258244),(2068,37782510914131023553019924),(2069,8523413693230765883529),(2070,1661864000788758560),(2071,15975272216736261414920),(2072,1531270603892400133),(2073,11806425149670294937632),(2074,136353133355128),(2075,16711950552),(2076,623994323798635252136325742724),(2077,136354543009912),(2078,1008927826794610844),(2079,136905372786917),(2080,72846304045459243500118178),(2081,76473819441644812828483746),(2082,136351656640599),(2083,10330505457795518857223),(2084,1261083213888143380),(2085,69521204585161854402232454),(2086,9150233644881338966041),(2087,1062975419631083653),(2089,837766848812695697),(2090,1535774206540029981),(2091,436895897461628957),(2092,1135044006637437015),(2093,1117016416472105080),(2094,12987016787981905371153),(2096,9334863241596990316629),(2097,77380587633858429014261917),(2098,2150098845719631791801134055735300),(2099,136354542321694),(2100,9150598436452632305687),(2101,1116998821802344535),(2102,508960088569397265),(2103,27808503967441503524167700),(2104,10330469432297236119572),(2105,26296350424615404213313556),(2106,1135044006637436952),(2107,337588190361111251206577334017293163896852),(2108,1153060608331341983),(2109,11806425149670160703520),(2111,1139534412461129885),(2112,191585055390797623431996754933835523851047284939071524),(2113,2821370972086649346783150729856180768727048212),(2114,136350113136736),(2115,9335137972723360481437),(2116,5132006769235681143418904169881620),(2117,139103590178928),(2118,5132016672759537692279395446939805),(2119,102265185853586),(2120,139102986444957),(2121,140754468593854),(2122,1085494517682479270),(2123,77380587593332080957161634),(2124,9187455929888497270838),(2125,851279296895164548),(2126,8264843959344669401113),(2127,9150287688079015387221),(2128,9150666049822886010953),(2129,1031448572972146821),(2130,1040455772025315463),(2131,1139537712271302818),(2132,8855464099249048592480),(2133,8523413677835724071074),(2134,1040457421494231173),(2135,8523413684433464918163),(2136,9150296695277598482455),(2137,981897982156275784),(2138,8855473108647326589028),(2139,136352327458880),(2141,76473819477679111768170593),(2144,9445872508952139767981),(2146,810742502202318983),(2147,75263897389754469116870839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7416982df1f29 0x105c1ea90091d0e 0x42b473d86050d56 0x381451c8b551db2) (w 0x26940ec89490452 0x292c1f38ee50dba 0x165c2c990771212 0x294c77290831e42)) (q (w 0x164c52583e71d9a 0x13fc51685650b2e 0xb4e2cb88c10a46 0x4ac622857d2111) (w 0x1cc48428909187a 0xb4c2f3842d0b26 0x165c4c488c120c2 0x1596364830685a7))) (q (q (w 0x42322e4c5c9202d 0x2d745f488e516ca 0x294c32284c51472 0x1b261d989490f92) (w 0x40d4101848d1fa1 0x39e439786972102 0x18fc51c8a530cda 0x1ba43648a430c76)) (q (w 0x292c2c983e71312 0xb4c4fe9061145a 0x2bb21f3c5d50b2e 0x3e5c5f48a2d20fe) (w 0x309436c8a391486 0x1e246228abf0afa 0x24240958c990386 0x41841dc894907ce)))) (q (q (q (w 0x269416989fd0b26 0x165c4c488c10dba 0x165c80e9061062e 0xf9e362871685a7) (w 0x25aa2c9c6dd162d 0x133c00546978b2e 0x1f5457446c989b2 0x2ba60e7815c8fab)) (q (w 0xb4c576c30b1cdd 0xb4e34b85970a46 0x416a2cbc84b0d1d 0x17445de46979d3a) (w 0x28b439890190d2e 0x212e07788ca8d2f 0x2c5e0e981d91135 0x2d5645080ef1191))) (q (q (w 0x76c265838f1e69 0x2d9603d816a871f 0x2ef6302869b0c51 0x233a425c84b1145) (w 0x3444b54c3d81ee 0xb4c07a901301a3 0x311480780d0988b 0x23042c980d0988b)) (q (w 0x3114169898901ea 0x164e36d8a4285a7 0xb4c622830b2089 0xabc3dd40d181a2) (w 0x2582622c2b305a7 0x2562702c9590c8e 0x43043894df19be2 0x1f243488b2b0cea))))) (q (q (q (q (w 0x34233ac6e90e5e 0x3ff459540d18daa 0x32c2743c72f0f92 0x2602743ce870402) (w 0x2892766c97f0c72 0x33f40ae4aef95de 0x3c8631c88dc9dcb 0x24de49b86391275)) (q (w 0x3e56323863913e9 0x3e544f986411461 0x7f41008d3693e7 0x5400583d89f2b) (w 0x29ec85a4f978022 0x3ff636287149fa3 0x403e36682dd2155 0x405e4c3863d1301))) (q (q (w 0x406612283551eb5 0x41464fd863d13e9 0x25ac82dc5530dcd 0x41864878674a0bf) (w 0x256a83bc3b9065e 0xbaa82fd05f01a2 0x25aa711c1251c46 0x2a0a82fd05f0e5a)) (q (w 0x3f0435685b30cae 0x1cac84985db0d0e 0x214464c88ed0766 0x256c41a882f0f22) (w 0x1cb42f786e901a2 0x25644b484c50c8a 0x417c0ec896b12c2 0x252c4af505fa0ee)))) (q (q (q (w 0x34482f896b12b6 0x2e6a82fc9511146 0x16cc7e0507789e6 0x41dc7e0507d8b42) (w 0x1c447f8867904b2 0x2fa45de872d20fa 0x243c4ad89510dd2 0x417c30280d112d6)) (q (w 0x41427a8b0aa0bf 0x3eae0398faaa0ef 0x4206118841f0292 0x572841c3a32125) (w 0x4ac2f7908994be 0x417c6068950a11b 0x39262db8e48a0bf 0x148254fd0a7153d))) (q (q (w 0x42d62008b43006a 0x39b282fd05f12d5 0x58a85ccc9914be 0x248c5414d099a12) (w 0x1d7466249238dd2 0x8c420f8faaa17b 0xf0c80d83c49f57 0x417e36a905ea037)) (q (w 0x42fe04a8115032d 0x188a860c60516d1 0x283a861c67907f6 0x2392864c0d10632) (w 0xc644df90cb9d22 0x19fc81a50cd8b6e 0x28e48619034a19f 0xa0c7e687590412)))))) (q (q (q (q (q (w 0xba410190cf04b2 0x1b3416e871705d6 0x279452583070aca 0x24241d989bf1292) (w 0x47c0958125025e 0x3bdc59f50d18452 0xb743668949219e 0x10245664ef7860e)) (q (w 0x1c5c77b89091522 0x8a418385650d9a 0x7640ae878714d2 0x15b46624ef7937e) (w 0x42e46fb81a30f76 0xecc5298909055e 0x259c1ae83551d0e 0x279452583911a7e))) (q (q (w 0x1e3c3f487870f3a 0x7640ae8791106a 0x27f404581b0a173 0x17bc26584c51132) (w 0x40247438a53022a 0x92e12587da8363 0x1e4441a81b12195 0x3d120d8c1d902ba)) (q (w 0x22c22a824307de 0x22644fe8ed90406 0x132c262840905d6 0x24246fb8a91096e) (w 0x3a1c38b8a530362 0x20d485c8ef70dd2 0x5743c3879114d2 0xc644df81d921a2)))) (q (q (q (w 0x417c8648229219a 0x16842d9891e8363 0x3bde14b82588fb7 0x279a0d8cf750361) (w 0x27f47d590ab1dd6 0xb7c26584c51132 0x3b0c52986cd05ba 0x252411485ef1d0e)) (q (w 0x32640ae8909023e 0x2b5c18c89bf03b2 0x417c0d887cb0f1e 0x6c418c8a2c8363) (w 0xc644c441b1a0be 0x29d20d8d05f0362 0x213c3564f45924a 0x1a1c26282e90c8a))) (q (q (w 0x19e462889a31336 0x1c4477386570ce6 0x41e41a98a750b66 0x213e48b8f450dd2) (w 0x23c27a2d0bb0e29 0x264c4b7812b109e 0x213e068899520b6 0x15f44d18ee70f91)) (q (w 0x1ba42f785eb098a 0x3fe44784f75922e 0x3dd411290791b46 0x1e1c3c88a69106a) (w 0x416c4c9884f02ba 0x26340ec80d1132a 0x6c44d289990e5a 0xc6483441b1a0be))))) (q (q (q (q (w 0x3cae1148f2a909f 0x3dd60688b3d141d 0x70c7ba83531039 0x26244df884f20ce) (w 0x252c4ca484f8632 0x3440d8884f134a 0xca44d241b1a0be 0x6c682f81b10622)) (q (w 0x16dc2d085b31fdd 0x1dfe155877e909f 0x9ec7bac2750485 0x181410a8b429f57) (w 0x16a42d888d69ff3 0xf641ea8acc8b63 0x41fc4918708a0d3 0x1ee285cc5a90e62))) (q (q (w 0x185a85dc35706c6 0x1b1c6e050c98042 0x259a6e0c67319a6 0x1b540d850cb855a) (w 0x2cac16e83068363 0x1b5478188c0a19b 0x116a0d8d05f0362 0x1b740d8505f89ce)) (q (w 0x433e082886e8363 0x279a53fc10514fd 0x9741e350d1820a 0x2a7a12ec35d05de) (w 0x16dc83150d38b52 0x3a8e2a68ea2a1ab 0x2c2c29089411501 0x3b446549418b6e)))) (q (q (q (w 0x4400a83d29503 0x435e20083fb08e2 0x355400a83d70a3d 0x436623880110016) (w 0x3cb286dc1d912e9 0xf76222844307ba 0x3cb6031841114c9 0x282c25684b30c59)) (q (w 0x6440cb8579092e 0x16c40f787ad1ffa 0x20322bcc8d70702 0x6440cb809502ea) (w 0x3b7c2628dd08f5b 0x3ff636a89889ba3 0x23ba796c12f1e59 0x143a750dd838a))) (q (q (w 0x2c0c75a84a5080a 0xaf480a86730cda 0x154c6c78611044a 0x16dc62686951c52) (w 0x3d1472446118e82 0x1d3e3a085b70702 0x34ba581c1d51d1d 0x1b548334c4d87b6)) (q (w 0x392636a88e49b1f 0x24fc009849714f9 0x1ba475e90b90b8e 0x6662db8d8f0332) (w 0x1814795800f2171 0x25042fc81989b1f 0x66621685231b1e 0x6660cc890f2171))))))) (q (q (q (q (q (q (w 0x14844a084f321ad 0x248c59590931616 0x148c0cc89330ad2 0x20820ccc5b7085a) (w 0x2e5c74d4d8f8566 0x6643988e769d37 0x6c407680e11c92 0x70c1c889748333)) (q (w 0xd4c34e88f10e56 0x397c83f85d50e62 0x233c4cc86490dd2 0x3b40cc8917134a) (w 0x246c85c41998362 0x6644c689b311a2 0x236a0ccc1b101da 0x232670688c921a6))) (q (q (w 0x238c51590b91345 0x8a419b4e5f928a 0x66472f4f459d86 0x1b740d880ed1192) (w 0x171c2708a0a8333 0x22340f68e9d0c06 0x1e444d78edd00d2 0x1754433857911f6)) (q (w 0x159c76f87310b62 0x283c46b8a03141a 0x344291842d0332 0x6660d880ed01c2) (w 0x16a42a68ea312ad 0x15e646d88d50e62 0x16dc2a68ea31281 0x264c49390b88b63)))) (q (q (q (w 0x6c407087310b62 0x1ba483c90d48b63 0x248c38490d49193 0x39da384c6e90b6e) (w 0x3b40cc85790b62 0x66636e81b101c2 0x6642bcc6d5141d 0x171c7f7419981a2)) (q (w 0x236c75e85d10ce6 0x4364238887c8b63 0x39e433985c70022 0x16dc73b8ebd0ba2) (w 0x6c407680e10b62 0x421c58c41998332 0x3440cc85788b63 0x21f60768e488333))) (q (q (w 0x148480480330359 0x3a6c30941ad9e8a 0x3b6431a8a390d3a 0x584219896b0452) (w 0x20ac204879114c6 0x4ac6fb8767106a 0x13140ec81ad1212 0x1b544a48a53137e)) (q (w 0x1b2c3678e0d0dd2 0x15a429083db1616 0x3842f38523085a 0x6c40cc887d0b6e) (w 0x1a020ccc5231cde 0x368c5cb8e511f56 0x2c2c794844707de 0x113c2db86e90a3e))))) (q (q (q (q (w 0x6b62db851f1616 0x3152219c3ef0a3d 0x6a40a9444f8262 0xc1c5cb8197032a) (w 0x247c390869d013a 0x3904317841f07aa 0x1b2c27a84f3159a 0x16dc11481ad0d9e)) (q (w 0x148c4b589490e12 0x1b540cc89fd01c2 0x148c73781b110fa 0x411204ec0d10af2) (w 0x2524472872f0e12 0x2740d880ed0daa 0xcba04ec0d10af2 0x1c220a9c74f0c22))) (q (q (w 0x1cb418c8a81121e 0x6a636e88ce8333 0x80479241ad81da 0x23242bcc00f03fa) (w 0x1cb482d8523035a 0x11942f241ad8332 0x3c79245e588c2 0x1a7419790d5180a)) (q (w 0x383482d86051c1e 0x16dc38a83771246 0x54a308c6e90e5a 0x1794308893f1f2a) (w 0x6b40d485b7176a 0x252c374872d0332 0x6c407680e10a46 0x3be404e4153813a)))) (q (q (q (w 0x54c5ec815301a2 0x170c65a409d81a2 0x16cc7d941539dbe 0x3b9c2ed85e30333) (w 0x244c39787c91b26 0x2747fe41a98dd2 0x25fc32286ac835b 0x3ecc417867910a2)) (q (w 0x31442ed86870bde 0x1bd454b8ee70cae 0x184626286e91226 0x18440ccc5a10331) (w 0x23244c388cd03a2 0x244c2f181a920f2 0x1cb482d89770dc2 0x18465f6896e8353))) (q (q (w 0x1c544b883531d42 0x1cb43748913153e 0x196c24146818fd6 0x19141ee8805085e) (w 0x68c4bf818102e2 0x3ac1c88bbd0ea6 0x23341d78fb301c6 0x15f42db85a10b66)) (q (w 0x20b43d08b770d02 0x104420588351056 0x148c26287670bde 0x416c4bb89731306) (w 0x23bc0e2812b0e5a 0x6b44a5897d0352 0x2740d880d112f2 0x261c33a8bc282e3)))))) (q (q (q (q (q (w 0x5c604e891302e2 0x7d43a6877d01f5 0x6060ef8fe681f7 0x23020d4c58f0f31) (w 0x5c45a881710daa 0x6b615a887e82e3 0x2fa0d8c2f90619 0x12a400843af814a)) (q (w 0xf4c73f4411890a 0x2c00a847107ae 0x3a7435084df0022 0x15442d48af70c06) (w 0x101473f442f8e8a 0x163e16f83068907 0x19b41fa8e3d1c99 0x168427985188cb7))) (q (q (w 0x1c8685390968d03 0x27f23a2d08b126d 0x19423a7c89900d2 0x1b421bfc37f0742) (w 0x1b7442b465189e6 0x26341af88ce8efb 0x93412783b690fb 0xf5c08d851e876f)) (q (w 0x11c400a800b0022 0xa7a49bc67921ae 0x2506368851f01aa 0x38c24a5cb991c61) (w 0x255e1af80ed0f9e 0x144c86b86eb1b89 0x19b47078dfb0d26 0x3cdc49d4a819c52)))) (q (q (q (w 0xc3c4a84af78402 0x5408d4b518dba 0x10be0f8842e976b 0x137c86c800b1769) (w 0x32743018e9d0d42 0x10bc2d483810792 0x16842d98a28885f 0x3da40028f928d43)) (q (w 0x38942414bb5884e 0x3b8c82844838b52 0x3156069811a97b3 0x3a3264ec5e3076d) (w 0x37145808ed70d8a 0x1b1c2414b018cda 0x10bc70c87150ce6 0xf24301442f8b52))) (q (q (w 0x30de38a8c371b27 0x14644868d931865 0x10bc61b86c70906 0x3acc73f442f8b52) (w 0x120e2d490d7126e 0x4449bc47107ad 0x41dc5af86c71bea 0x16a486b84831cfe)) (q (w 0x26b431f89b68907 0x178c7e14c37937a 0xfd42aa85189b27 0x386620c84569bef) (w 0xf1c1e182b31f69 0x39266e889589c7b 0x368a3d9c7b30b31 0x134c7e04e5f845a))))) (q (q (q (q (w 0x1f2451e4e8d89ba 0x42ec1cb90329d37 0x19347cc4eb39c7a 0x841f64ed78c96) (w 0x1b8a1f6c443087a 0x3943ae45c38b86 0xfd422a4ee381e2 0x318c10490c89e8b)) (q (w 0x7c01086189f27 0x268c32489928c33 0x1224242861c9f33 0x22fa7e1c4eb1f57) (w 0x238a7f3c8b90c7a 0x26b27fec8df0c7a 0xf5a804c9b70c82 0x19044bb50518016))) (q (q (w 0x1904457507f9302 0x190c4da508b9172 0x16a46e05097937a 0x1442284dc18a9a) (w 0xd7c78250c988b6 0x434e08c88689e0b 0x436626884db0015 0x1d62798c6cb1e61)) (q (w 0x1c5a5a9cb53189e 0xa6c1214c4f891e 0xae43ab87bca1bf 0x36fc5a88170a1c3) (w 0x21b46df4b519b8e 0x21b66df872d16a2 0x28625a8c3df1aed 0x28f452389f71b4e)))) (q (q (q (w 0x1b4c3218965133e 0x7a2871c6d70daa 0x94412c41e98282 0x1bbc3788d390c5a) (w 0x1a44160872b0d8a 0x28ca128c3a30e7a 0x192432189f71e1a 0x2592160ca4712ca)) (q (w 0x2592378c99f0622 0x439e4c190e58616 0x192c74d8a4f18ca 0xc0c7d64e9b9372) (w 0x91e123820aa1d3 0x31945278e8712c9 0x34bc30a8027048e 0x192c74d90e91466))) (q (q (w 0x1b8c42e8a63147a 0x313422a42479372 0x106c786808b1466 0x131426589f7112a) (w 0x291c76b8965096e 0x218c5318851048e 0x28f450c86e310ba 0xb046598964848f)) (q (w 0x28cc32390e28583 0x217c12342c18582 0x173451342478dc6 0x28643788247112b) (w 0x1ea436f82c1133e 0x91e51e8a19133e 0x16dc0318ced13ed 0x23845278a090eb2)))))))) (q (q (q (q (q (q (q (w 0x319407080f501ca 0x29bc0ae81611af2 0x1b8c433885d0f22 0x640e189db0c96) (w 0x200c37889b921ce 0x51c0a789051176 0x91c08f814d0282 0x267c50c8a3d0582)) (q (w 0x27dc2628894848f 0x218c4288ed715a6 0x1b346548a470dc6 0x267c4b28229060e) (w 0x291c2628ed68dbf 0xd844288a4f1d0e 0x225437190db10c6 0xc444dc8b151176))) (q (q (w 0x267c36f839112ca 0x106c39486328de3 0x1b7c37889f7112b 0x43944c189650452) (w 0x28644cf82c1048e 0xc644b24247947a 0x91c525899f0583 0x1b7e2a19036848f)) (q (w 0xc16182871f20b5 0x2a2a378cb211849 0x291c2c4863f098a 0x192c3968735149e) (w 0x1b4c52548bb8c9a 0x91e123899f0582 0xb064c18c651371 0xf4a470c6931941)))) (q (q (q (w 0x1d0454049db9b0e 0x28ce07a815c944f 0x24a51ec3990cd5 0x11f433340938902) (w 0x291e0ed85ee8903 0x8ca540c59119b9 0x2a2e317862d00b6 0x285a58ad0210d61)) (q (w 0x2d5c50f4b218da6 0x313636a8a0096af 0x1d72650c6d51361 0x33b622f8121024e) (w 0x3854697c31112b9 0x3a6e36b89949af3 0x1b4258ecb1d1849 0x21ea76bc1ff0402))) (q (q (w 0x2212810c1d50386 0x221681088f30382 0x25ea810c05b060d 0x34ba871c97901a2) (w 0xc444b54d2f8b9a 0x34bc36a831521cb 0x439e1ef86129a5f 0x9e630f82791da9)) (q (w 0x3e8a874c0d112b9 0x2c52483d31a66 0x29262a08011002a 0x282a874d0e912b5) (w 0x37a2875ca1b01a2 0x43b669789510656 0x43b2877c5931349 0x140a850ed864e))))) (q (q (q (q (w 0x58c010850aa1e3 0x2afc41a879101e6 0xfd431240219056 0x3dd67ba864ea1e7) (w 0x42ac1a1871f19a1 0x186c12182750c9e 0x32a402883fb1292 0x435c27986ef0da2)) (q (w 0x186e302822b0c5e 0x84485582dd2089 0x109450f861b0c3e 0x181437786d11292) (w 0x109a30dd0d709e6 0xfd486b861b0bae 0x1a6c210862c8c37 0x53c0a383d29953))) (q (q (w 0x2a361b58a8c99a3 0x760b0801d02b9 0x41165388cfb0f69 0x260287ac6d3136d) (w 0x1b4c51250f78da6 0x53411d8306a1f3 0x1ba438b43a98752 0x43f63678e64a1f7)) (q (w 0xab615682af0999 0x201a266c117160d 0xcb44034b078652 0x20346948016a1ff) (w 0x44062be85890b22 0x440e6f883f11ba5 0x44164cb80d11329 0x2df2663c4c3198d)))) (q (q (q (w 0x1a2c3565107898e 0x44261b082e88d17 0x7140ae812912a1 0x7f41008630a217) (w 0x443e497841b221b 0x1774888c5d71f65 0x114452689daa227 0x276e20d88ab0a92)) (q (w 0x43fa88ac6d512f5 0x43fe00780090026 0x22825edc65917b5 0x37e287fc94921fe) (w 0x4c40351178cda 0x3b5a88cc00f0012 0x1b5c42b511b89e2 0x447e86b8404a23b))) (q (q (w 0xfb223bc47b08ed 0x446a1f6c6590d52 0x72c4ba511b8dd2 0x448e0e58dd0a243) (w 0x4c48783172239 0x377a892c00f0012 0x377e29f84f10282 0x449e2eb85dd08e1)) (q (w 0x43fa894c39916c1 0x2da287fc8a1224a 0x38ba892c20103f6 0x169c6414b45968a) (w 0x8040fd8c709907 0x38be36d885898e3 0x3742816d02d1e2d 0x44b687f912b83b2)))))) (q (q (q (q (q (w 0x3c009800913ce 0x44c618c8806a25f 0x44c2899c6db10ae 0x44d600780090026) (w 0x1ba455785291dad 0x14a62168579221a 0x24925f0c57d17c1 0x1b6442491271a26)) (q (w 0x20d43f5852910b2 0x3c00480130bde 0x252487f81d9098a 0xc8c4034529a25a) (w 0x3c00480131a27 0x20d43f58f891226 0x2534896894921fe 0x13142f745298a52))) (q (q (w 0x43fc0ec8529129b 0x3b5e89a912e8a53 0x215c1cc85e111d5 0x240098ed711d7) (w 0x24ec7928529001e 0x10b410081fd001e 0x44d44754ed78db2 0x4c0048ed71092)) (q (w 0x14a6294912f001e 0x240098311100d 0x215c294891b001e 0x23ae00780090026) (w 0x23aa657c589195d 0xca448748eb8dae 0x23ac4a485291236 0x23ae2628cae8a53)))) (q (q (q (w 0x279a282c5050bd1 0x3b14489491b8daa 0x7fc07080f516aa 0x24ea5aac15503f6) (w 0x249c36a86d3221e 0x4c00489e70a52 0x160437c4caf801e 0x1bee32b86fa8df3)) (q (w 0x2dca762cee50dc5 0x443c7174ed79626 0x4c18c88570dba 0x249c657800f0012) (w 0x2400988070a52 0x17344994529801e 0xc643be49278a52 0x4c493892f2232))) (q (q (w 0x215a493c00f0012 0x249c48d4caf8db6 0x246e00780130012 0xf1a493c14d1d85) (w 0x215a717c2b503aa 0x16ac2664ee58616 0x246c2e68848899b 0x24cc00780130012)) (q (w 0x178447b45298a52 0x173451481cb1237 0x14a4231846908de 0x38f41b28fb4a21f) (w 0x14dc18c8150a233 0xd24191829ea24f 0x1ab4343872b0632 0x15f465a882f10a2))))) (q (q (q (q (w 0x1cb436886570e2a 0xf646e8891f1aca 0x1314374910f07ae 0x118c23485cd1452) (w 0x279a1a4c52908de 0x21a2896c32d1ba2 0xf0c1a9912d0692 0x1734514910f100e)) (q (w 0x14a4237846308d2 0x44b62a38aae8693 0x21ba7a1cf4308a5 0x1e4451986d71dca) (w 0x21ba772c6e310ce 0x1e6442b83550616 0x23dc25e857f0252 0x3b942f085ef0bd6))) (q (q (w 0x3cf47a1854910d2 0x279c371886515ae 0xd24859808b225a 0xf541e983cd1006) (w 0xacc79a88770786 0x443c1e28807055e 0x118c23485cd1452 0x202a1a4c52908de)) (q (w 0x200e29d83cd9ba2 0x14a41eb83d30a32 0x12dc29d8fbc9dcb 0x15f465a85f12166) (w 0x443c1ea83d31dca 0x28a4371886515ae 0x11bc23184690b9a 0xd7c4374ee58a52)))) (q (q (q (w 0x3ef674b8683002e 0x247c29e85e1224d 0x20347de88691dca 0xf5c1ea83d30692) (w 0x201c79a88770786 0x11a42e68a29221e 0xd26294846f08c6 0x115a772c72d17a1)) (q (w 0x1924859853b0116 0xf4c2378ee513ce 0x14a4231846907aa 0x18f4800911c9f7b) (w 0x246a893c52907aa 0x15f442b80f5199e 0x1c5418c886910de 0x247c396832d0646))) (q (q (w 0xd247de880d224e 0xf0c43b8353100e 0x1734514910f1e6a 0x14a4237846308d2) (w 0x253440543498dd2 0x1734514910f0a8e 0x14a4237846308d2 0x408a48dc7e915ae)) (q (w 0x93c1a18859130a 0xbf414f86db043e 0xc040a88857064a 0x246c29b85e1023e) (w 0xf541ec86a30da2 0x29ac374852907ae 0x215a180c3490fc2 0x18f436b88072002))))))) (q (q (q (q (q (q (w 0xf5418089e70dc6 0xd243f28b350a52 0xf5440185368603 0x115a1a4c52907ae) (w 0x14ec5b48ad30472 0x42cc40388591012 0x1b8c76f863d0c86 0xf541e9846f07b2)) (q (w 0x8e6294846308d2 0x50429b85490799 0xf3629483d707aa 0x8e2401c30b100d) (w 0x3e2440687e5166a 0x28a4180882717d6 0x11bc23184690b9a 0x200c437491b8a52))) (q (q (w 0x443c1e688691236 0x118c23485cd1452 0xf3688e852908de 0x19ac37e858901f5) (w 0x2d8402280230196 0x54417e82e702aa 0x29bc5898a6b10ae 0x1f843ce81a70fc6)) (q (w 0x47c47b83610786 0x7940b681908197 0x3fbc2dd81a30216 0xd4c1b386830f42) (w 0x2eac47b8151106a 0x14dc2f0811f0bd6 0x3ee4138a292202 0x20ac5a88b7f1011)))) (q (q (q (w 0x14f4405880d1776 0x11a488783d90a8e 0x4404351846f08c6 0x5b6413852907a6) (w 0x21dc0b6830f01f5 0xf541e99101071e 0x1734514910f07ae 0xf3448f8301104e)) (q (w 0x14a4231846f08d2 0x14dc2f080ca81f7 0x21a45f5880c8197 0x20320b6c54b0a7a) (w 0x21a42c48d3f1e9a 0x32c08f81410bd6 0x1fa456b816d0a6e 0x3ec43783610786))) (q (q (w 0x443c1eb83d507a6 0xc0441385cd1452 0x11bc23483cd123e 0x3b12065c52908c6) (w 0x400440340fb81ea 0x23dc1cc88570da6 0x32c29483d50bc2 0x5b4898891e82db)) (q (w 0x178447b839910ae 0x14a4237846308d2 0x3cc3ac40cb8196 0x14f428e416d81ce) (w 0xc0629c85188323 0x26ea1e6c5890bd1 0x11bc23480cb160e 0x201a341c52908c6))))) (q (q (q (q (w 0x11a406589bb064e 0x202e294846f08c6 0x2b5c0b0805f1e85 0x219c432811f0f22) (w 0x8e41a4853b10ef 0x374485983d507a6 0x21a42f088f7038a 0x28a434189e71016)) (q (w 0x118c234846f0b9a 0x21dc29b42398a52 0x202476c88568693 0x190c36b880710b2) (w 0x11a41ea86e30c7a 0x279c294846f08c6 0x42447f746838d06 0x17ac61c88270afa))) (q (q (w 0x1a0c4328ad71ada 0x21a40e28239101a 0x178451488f71016 0x11a406589bb0b9a) (w 0x8e6294846308de 0x1df2341c5530a31 0x11a411c8a1b20d2 0x4034294846f08c6)) (q (w 0x118c23482391436 0x8e6403852908de 0x9fc311827718fd 0x1df6196817088df) (w 0x3dd2328c6ef0ca1 0x3f6c30f848f0892 0x3d440e480b8c0a 0x202c4c4836110d3)))) (q (q (q (w 0x283c0688a571f5a 0x26fc0e1812b2182 0x283c30d86209017 0x90c1558c7301ea) (w 0x8a41b080510846 0x5c41998a571e56 0x4ac0aa86051312 0x2bb450f89bf0386)) (q (w 0x186c7b3880a8c37 0x313a30dc96b143e 0x1472405c6c5091a 0x1cc1d74877821e) (w 0x23de07a9072875f 0x17c248dc287073d 0x23824a6c4c10b1a 0xfd472e48e18842))) (q (q (w 0x31c25580bc95db 0xb9c5cc81608957 0x19bc30e4b078262 0x2bb65768e4c9873) (w 0x1d9a56dc36115b5 0x3ce441f4c4f8972 0x3f2a41fc6591c3e 0x64263fc65910ea)) (q (w 0x2ae441e419189e2 0x3ce62d38b7e9c3f 0x8a412c834b060d 0x51c69c82df1636) (w 0x15bc25690d69e87 0x21727a6c4f10a6e 0x11c0b04f679bca 0x4294150404780c6)))))) (q (q (q (q (q (w 0x16d42d1800a9eeb 0x3b41b582ee9f7b 0x362627a8d88a01b 0x1efc0978fe10571) (w 0xa1c3dc877b0eb2 0x65a3bdc3c70786 0x17aa1a2c18f068a 0x1d1c21747bf837e)) (q (w 0x219c6059108885f 0x3e8e20d8fa2a14b 0x146a43bc3f710ed 0x41c28d51018b46) (w 0x3e4441a510f89ea 0x44762a38e289f23 0x449e01a80d507a9 0x44be230846b0b81))) (q (q (w 0x34ce69984150015 0x2b4c4378afd1809 0x18148568f5f2022 0x2bf64e4894f202e) (w 0x15bc25384871f65 0x39c61fd8e70a02f 0x135e27084d71f65 0x2ba898c10902d5)) (q (w 0x404c4a75135854e 0xf061cc83c0a26f 0x44e609f813710dd 0x116a89dc08d129d) (w 0x1df4436513d890e 0x1df64c586d91302 0x3eca89fcee51315 0x1df44bd51418bba)))) (q (q (q (w 0x152c197477da27e 0x8d28a1c6e7227f 0x3304201805f000a 0x229430283db091a) (w 0x253c19690110c4a 0x44b44bc838b04e2 0x35943708a9702fe 0x8d64c5877d21c6)) (q (w 0x175c7d9848d0c49 0x438c39682352126 0x262c3708a970efa 0x442c2628c2a846b) (w 0x22947ea88ef130e 0xcac2f0832906fe 0x25dc4bc8913046a 0x15f46b290e3225a))) (q (q (w 0x2a5c30882f902fe 0x8d64c5877d0dc2 0x7444b8832b1149 0x450211ac23503a6) (w 0x8d44668df50b4a 0x1cb437486e1152e 0x8d64c5877d21c6 0x1df487186792225)) (q (w 0xa9412c510b9316 0x450c11f86c2a283 0xe2c308842b05f2 0x16e480b872d193e) (w 0x9dc889848d1bf6 0x438c4898d65046a 0x1b8454b898b0efa 0x30447ae4235a216))))) (q (q (q (q (w 0x359488985b9046a 0x438c370910b152e 0x25f211ac98b0efa 0x438c11a8c9f8b9a) (w 0x438a11ac98b0efa 0x442e4c5877d0b9a 0x3d648a2c6db1301 0x93412982a50a56)) (q (w 0x1b9c3be90e312de 0x444a7acc98b0e5a 0x333c55a51478b72 0x3b9c2be91471faa) (w 0x1ba4489896f1eb2 0x22940ec89790e5a 0x262c3be90e3065a 0xc64885897d12e2))) (q (q (w 0x25ba7accc11129e 0x4a4308510b8632 0x8d44bf83df1c5a 0x17344be85e111de) (w 0x1df44bc898b21c6 0x24945cb88cd114a 0x44b44bb89132226 0x2ab44c5877d21c6)) (q (w 0x387c87346118dc2 0x25da70fc637098a 0x2a5c32b8e1f225a 0x3d744c389810b72) (w 0x72c30886990d3a 0x25f44928c1112e2 0x17842e6911311de 0x8d44bf8f5918a2)))) (q (q (q (w 0x1cb43be897921c6 0x14da11ac98b0dc2 0x13c474985d91a66 0x30ac5b74611829a) (w 0x10e466f477d898e 0x2a5e002811a8873 0x30ae0a7814710dd 0x135e30185c509ad)) (q (w 0x167c2e585af1f65 0x25ba26bc1ed09ae 0x7043ff4cdfa28a 0x361c4374f598992) (w 0x1b0413e9140a1c7 0x17aa361c3410d86 0x109470d4ac19582 0x304660889889c37))) (q (q (w 0xd328a0cc8d02f1 0x20ac5dd434d81ba 0x136c6e5514796a2 0x1d7e06a875ea293) (w 0x15cc7a680d90da1 0x13c43af851b0a3a 0x19bc6fd40d98c0a 0x3ecc8a5d0d71e9b)) (q (w 0x3fe443780d911c2 0x18144a789871ebe 0x45364bb907f0c92 0x453e20d901708a1) (w 0x45461fa87df21ee 0x45328a9c6d712dd 0xfbc889514da2a2 0x444a8a8c41b08a2))))))))) (q (q (q (q (q (q (q (q (w 0x2724766915109b6 0x454a8a6d14d194a 0x3fe44378fbf1e86 0x18144c38f439ebe) (w 0x25dc324894f1226 0x453429d8ca520fe 0x45362329112a0ff 0x435c28c84930c39)) (q (w 0x1814278914d1f66 0x43728a6c6051952 0x25f44c38dd10bc2 0x25dc29f88a50a72) (w 0x18147a1914d0a76 0x44d27a1c94f1226 0x17bc4be44b5896a 0x25406084b709ce))) (q (q (w 0x49c76284e79faa 0x219456b89730eda 0xad4440808b0556 0x70c6658977129e) (w 0x229437188670f22 0x58a86ec01912f2 0x1425a90dd09ce 0x22c155886515ae)) (q (w 0x25dc4a782b51102 0x1b8c43387910386 0x139e4bc88a511de 0x437603380630ea5) (w 0x44d64bb8649130d 0x2da22e1c5c30be1 0x5048a9514d842a 0x133c2e28fb2a2a3)))) (q (q (q (w 0x455e0a69152a2ab 0x253c5e1c3191785 0x417456c8e2ea2b3 0x8d43698988a2b7) (w 0x26040f4896ea2bb 0x141a0f4c6d30dae 0x457e42e8abf1faa 0x262488a8f0915f9)) (q (w 0x444a8b0c6f5046a 0x2bf439786911e4e 0x1bd411a8989222a 0x1bd411a89891d9a) (w 0x2bf48b0898095fb 0x1bd411a89890da6 0x3b361a98d2a95fb 0x424a1d4c3a911dd))) (q (q (w 0x44422a2c7330a8a 0x3c64302869b1722 0x1bd411a8989222a 0x23342c5915ea127) (w 0x262484990f6a223 0x114a849c6f5046a 0x66475a515f80ee 0x139c34d8d17006a)) (q (w 0x2b3480086330486 0x10b40a3814f0452 0x445420d862715fa 0xaac37a82351312) (w 0xad4440894f0116 0x40063e98dac89cf 0x8d44c484e722a5 0x262488a91570dea))))) (q (q (q (q (w 0x4452273c6f5046a 0x1bd411a898922ae 0xf141cc896ea2af 0x219c1f987eb19a2) (w 0x14c44be8ec70692 0x70c2e691130a5a 0x2294273915711de 0x106c849897f1226)) (q (w 0x1bd411a8989222a 0x220439884d68693 0x6f40e3897d119a 0x8d44c491150396) (w 0x45441a443f38dea 0x1bd411a8989222a 0x7640e18f9e8693 0x26241a490f689af))) (q (q (w 0x44421a4c6f5046a 0x139e4c1836d02fe 0x25e4273839b1569 0x9ac19d81551a3a) (w 0xf1c1e285cd12fa 0x219c42e8a630fd6 0x424c4bf83490dc6 0x8d44c4911515fa)) (q (w 0x8d44c490f70dea 0x3a4c889426b8dea 0x1bd411a8989222a 0x262488991148693) (w 0x4572273c6f5046a 0x1c7c68545318dea 0x106c22a880b1866 0x1154298898088ab)))) (q (q (q (w 0x262488a84e709ba 0x253c04586f5046a 0xd4c13582b51102 0x12f42bf8fe288ab) (w 0x17842f785eb11de 0x139e79e898312e6 0x11544ba85cd12fa 0x2b5c13582b3055e)) (q (w 0x445457e86e310ca 0x25e437a82351312 0x20c6ed426b8692 0xacc56b84e688ab) (w 0x25d469588650736 0x123487d83530dc6 0x152457e8453091e 0x23bc889834912f2))) (q (q (w 0x13e422a852f0bc2 0x1bd411a8989222a 0xd26489826b114a 0x220487d82b51d99) (w 0xd2480b84dd0912 0x262488a911315fa 0x22940f486f5046a 0x8d44c4911504d6)) (q (w 0x262488a8c9f0dea 0x2ad20f4c6f5046a 0x135c452854907e6 0x8d44c4911503d2) (w 0xc444a741e98dea 0x7a44b886d712de 0x7a637a82351312 0x1cbc793869121ed)))))) (q (q (q (q (q (w 0x8d44c481e9130e 0x262488a91130dea 0x3cfa0f4c6f5046a 0x173488a426b85a2) (w 0xd2637a82351312 0x2a0a1f9c3992241 0x4454889872f0ce6 0x135e37a82351312)) (q (w 0x16e446681bf1581 0x25dc2f0911311de 0x26242be911503d2 0x6644bc86f5046a) (w 0x25fc1a4897d09ae 0x135e3028f5e8693 0x304436b831112dd 0x14be20c8f4489cf))) (q (q (w 0x41428f453180f2 0x2c8a405c3f509ea 0x1462560c4f10a76 0x444c1f78453202e) (w 0x14ec20e8ac1009a 0x328a560c4f112ee 0x2044a74afd821e 0x44ec4bb4b23a272)) (q (w 0x72c5df8bc89867 0x262c18985b512e2 0x10842b781991f66 0x15f48a98ddf16e2) (w 0x666619842d0a7e 0x14dc2048e4b0881 0x4040cc852107b6 0x17c29f84f110de)))) (q (q (q (w 0x14da0cccc3320fe 0x14fc651c4f100a2 0x14dc2048b7c9bb7 0x1ec44084c70392) (w 0x13c46198ddb0332 0x327c83f805f0a7e 0x447a0ccc523156e 0x644732856f0892)) (q (w 0x14443781011abe 0x262457e85371cc2 0x2c8c29f84f10332 0x196441b884c8333) (w 0x2ab248ac63b122a 0x2bf60a0896f0dae 0x13144c58349130d 0x6fc2f585ef0b22))) (q (q (w 0x3ba44408f71119a 0x260420d842512ee 0x66448986090da6 0x398429b8523156e) (w 0x13c429f85cd12fa 0x6664328ad715fa 0x1464579857d0f7d 0x6644bf90d70a3a)) (q (w 0x148c55b886515ae 0x17344be8e6109fe 0x2bf4278853f0bae 0x66483f86e28333) (w 0x4548674199955a 0x1efe0068a968693 0x30a4c0c1d71d1d 0xdf46034a97814a))))) (q (q (q (q (w 0x343a15fc2bf058e 0x139c4a74ab78802 0xfbc1a4852089cf 0x2b064bb8ac10a76) (w 0xa3c250c4a10f31 0x20d448c8dad0bde 0x1e1c3c8879d14d6 0x34fc718836506b2)) (q (w 0x8d46af858101c2 0x260c4b986d71312 0x76488984730afa 0x229409485cd12fa) (w 0x23bc4b783990332 0x2bce27389710bc2 0x7a446685911315 0x444c2be89771582))) (q (q (w 0x2bca560c5cd12fa 0xaac35e4afd97da 0xf1c1cd8a3e9647 0x28fe0ec8d1912ce) (w 0x123c692852b0a31 0x261c5798b230452 0x28fc4a784b71ba2 0x219456b85ef0972)) (q (w 0x16044b984731582 0x1b8c43387eb1306 0x41fc278857d2226 0x25f40ec85e111de) (w 0x2bf44c489710b9a 0x43dc0cc88a509ce 0x3642579cafd1312 0x37444c38afd8e5e)))) (q (q (q (w 0x2bcc4c582351312 0x444c4be81d91582 0x25c40cc88a50b9a 0x4374402419989ce) (w 0x2b06778851a89cf 0x19143568b891099 0x334468e484d8cb2 0x191475c4af387ee)) (q (w 0x2df630290109647 0x2fb601984910805 0x25b2603cabf1849 0x9c477b4c33a0ea) (w 0x13741d742718682 0x36466d88306875f 0x376e1148a770c66 0x377e45980ed11b1))) (q (q (w 0x74c6f04e4b92f6 0xff404b84989bc3 0x4840939064812f 0x48409387528933) (w 0xe6c1ca87569d1f 0x3b3636a8a209d8f 0x1424283847b0fdd 0x1fbe20f8fa688f7)) (q (w 0x2daa382c4fb0e09 0x2cac2bd4b6b89f6 0x320415283069def 0xd0477b42a5845a) (w 0x4c16b8605060e 0x13e427a86c7049e 0x38fc00a40db81b6 0x187c24784030c9e))))))) (q (q (q (q (q (q (w 0x15ec1ba82f30c42 0x1b1c12780070c0a 0xbce27d84f909ea 0x36e179830301b5) (w 0xb5c06d8bcf0da1 0x93c12980130c0a 0x3904377801481b7 0x41c06b8f1b0da2)) (q (w 0x187c247827d05ee 0x8b412c82170c42 0x36c00982d70c0a 0xc1c39386d085e7) (w 0xb5c06980d70607 0xbce30282f30c5e 0x85c30f827d05ed 0x9f45f4825884fb))) (q (q (w 0x181400980db05e6 0x13f41a340db85ae 0x19c423582f704b2 0x428c30f84271e36) (w 0x2512179c0050432 0xd1e0fd8529222e 0xbdc327837504b1 0x187c78d83ff04fa)) (q (w 0x86485182f30c42 0x32040fe823107aa 0xb5c302862f0c5a 0x2e0480142f381b6) (w 0x1ba434e8b2b01ba 0xb5c3028f13146a 0x1fbc201457b85e6 0x2dfc30f82191a2e)))) (q (q (q (w 0x1b4427e84650c9e 0x36c16b8605179e 0x100e17986910af6 0xdc78d87ef07a5) (w 0x181410b827d0c42 0x201a2bdc0db05ae 0x15ec20146c7a0d2 0xf5485184268807)) (q (w 0x1a7c152863100b2 0xb5c3028403045a 0x3d02152c2f301b6 0x189c30482a50a52) (w 0xbce8928578854b 0x13cc86b8c390021 0x164183834b0da2 0x96416b862b084e))) (q (q (w 0xbcc3028d391bde 0xf4a1a5c693054a 0x201a201c6211686 0x8c420182191db2) (w 0x181406d834b0c62 0x100a1a5c2a505e6 0x18b411883d50432 0xbcc06d86050c5e)) (q (w 0x8e44194579854a 0x20ce20182190c57 0x85c13e85110c41 0xc1c3938b2b0da2) (w 0x20cc118863100b2 0xbcc06d82d70c0a 0x1b1a10bc579054a 0x85c1a587ef2146))))) (q (q (q (q (w 0x181415282f30af2 0x84c7ce421781b6 0x9f630280db0806 0x36c13e80091005) (w 0xa962128fa684fb 0x2c1ba86930c9d 0x345c1ff82f70c3e 0xbce30283d3006e)) (q (w 0x2fc41798f9d0c41 0x4434116857b04b2 0xb5c3188ed90c5a 0x85c152827d01b6) (w 0x1c1c32742f38c0a 0x964368822d202a 0xbdc0058bf109ee 0x188430f8f1b07fe))) (q (q (w 0xb5c2bd83d50432 0x1814152827d01b6 0x85c17984210836 0x7ec6388e8481b7) (w 0xbcc20d80db0012 0x181410b82a504fa 0x85e294894481b7 0x242210cc4f7171d)) (q (w 0x5213ec8c10c36 0x42dc4d842d78bba 0xd2e2d9871685e7 0x100e34d86510021) (w 0x144608181130c55 0x15e645880d11165 0x15ee38985ff0e2d 0x13f4861909b0695)))) (q (q (q (w 0x2df43948635084a 0x181451a83071656 0x19e4374823101b6 0x15ec1a585608bff) (w 0x158633c8df88697 0xd2e37489250695 0xd2c84d82772155 0x1814212841f0ac2)) (q (w 0x1c4a1a5c67901b6 0x1c422b0c6e90e3e 0x426c311848d0e3e 0xd2c76c86350ac2) (w 0x36c30285ff05ba 0x4433c86e90462 0xd2c02c86308697 0x23fa1a5c2310c0a))) (q (q (w 0x18aa0e3c891038e 0x435c30e45619c06 0x9642b3867d0af7 0x1cac16e83150d3a) (w 0xe8c39f8565060e 0x433412c45ff8c0a 0x186e7568be90422 0x36c2b390d7066e)) (q (w 0x109420f80590bfe 0x232a2b3c2310022 0x253c4ad896d16c6 0x17e42f9827914fa) (w 0xb742ea82590cfa 0x13f408e8be90606 0x159c2a783190c52 0x4411880db0c0a)))))) (q (q (q (q (q (w 0x16421282170696 0x37ea13cc62b0ac2 0x435c1a5cead1c8e 0x9e42b485630632) (w 0x158420f842501b6 0x37c44b542798c56 0x295c5b188e48acf 0x1bfa2ffca0f1312)) (q (w 0x9e4311c31b084a 0x9e418b862b0ac2 0x194688a89888ac3 0x188e31583170c45) (w 0x1b1e50780d1143d 0x228a1a5c0db0695 0x256c4a78b1f01ea 0x36c302861f0406))) (q (q (w 0x2572389c48f07b6 0x1c4c1a5472782e2 0xd2e311862b0022 0x43f428c85b50f7d) (w 0x19f46fd47138d9e 0x435c38983071656 0x8c410b80db0696 0x18ac02c85610022)) (q (w 0x435c30d434b8c46 0x187c10890aa8ac3 0x186c181848f05ba 0x158427e8f110c0a) (w 0x85c21280590696 0x8c631580110462 0x147428c85a30f7d 0x3a24756430389e6)))) (q (q (q (w 0xd2e30290d70af6 0x158624b84911bf5 0x186e1ef8ba50dc5 0x116a311c10721a5) (w 0x1e6239fc3ef09b6 0xf0c380828708f2 0x11e65388cfb078e 0x445a0e6c0ed0399)) (q (w 0x200e3368dfb197e 0x245a419cf951275 0x24ee1d183a10dae 0x141a3a2c5290e89) (w 0x7fc10c84711caa 0x212429489450402 0x4c004800f01a2 0x3e543a241ff96aa))) (q (q (w 0x7fc55f885d0dc6 0x212488d85dd1256 0x4c37486d50e5e 0x14a44a2800f0012) (w 0x14a4419894483ff 0x160466145298da6 0x1d1677785eb0bde 0x18c3d4816d1849)) (q (w 0x166c2d3891e8f53 0x251657b82169067 0x420a57bcf95042d 0x16a43504b1f8e66) (w 0x24e13680928d43 0xd220fdc1fb224d 0x444311426d822e 0x188e17290128693))))) (q (q (q (q (w 0x2b9a5aac1e51835 0x15047d14ae78a9a 0x1c863998720971f 0x1b0a5d2c2171655) (w 0x13648aa46c384e2 0x1a5e54e86969837 0x276a238c4711491 0x102c62741fd83fa)) (q (w 0xafe0f582be93b7 0x42320f1c55b03c5 0x3947114a49838a 0x1eb60ef87ac953b) (w 0x1df2124c2490559 0x1a47ac42ad83ae 0x92612482b08efb 0xfb2158ccf52089))) (q (q (w 0x3d459643ed8d4e 0x11e667a84788d4f 0x2ba627c10515e9 0x31c606380bf0532) (w 0x32064ff86411489 0x18e652286391475 0x267265fcb631135 0x2912661c9930c82)) (q (w 0x18f44834cf58c7a 0x14045c14d399206 0x9fc1a24b8386c2 0x33d452a427f83ee) (w 0xb0632582c099eb 0x3692711c3f11e99 0x14a45954e3f86ca 0x2d065a08bd68a53)))) (q (q (q (w 0x391e46a864111bd 0x39564ff864914a9 0x11c2742c00b0c55 0x2e3c47085c507e2) (w 0x4b480244718d46 0x3e2a5c7c16302c2 0x40147bb4e898982 0x2e3c03380630eba)) (q (w 0x1c00680909def 0x3cfe1fc86208123 0xeba7a0c60515a5 0x41475243af8136) (w 0x3d3686e87b49d4b 0x8542008eb50c41 0x3d7e0a783069eb3 0x8d27bbcb971ca1))) (q (q (w 0x1b6c5224f8b864a 0x2c7658e8a669f2b 0x41645104f9d81ea 0x44c27cfc96d0b9a) (w 0x16ac71d40838106 0x13cc2cd8e169f47 0x3e9e36a8a568b37 0x271465686711275)) (q (w 0xa82338c2cd0e7a 0x1a448a04cad884e 0x8441a24fe38e6a 0x9fc6fd861f17da) (w 0x41644b643458c0a 0xca44e04fa79f4e 0xfc47fa861ca007 0x404e3698a449feb)))))))) (q (q (q (q (q (q (w 0x366280bc5b71a51 0x1ec465b4d99a00a 0x411602f8cbc996f 0x1ee43cc87f507d1) (w 0x6644bc43e988ea 0x161428144758b12 0x102e2058d148b0b 0x141a3fac3fd0a41)) (q (w 0x17344bd4d1582da 0x12243125059a26e 0x3b4e0e58ed2a0cb 0xfbc341914f2289) (w 0x234c8a2506989e2 0x16241c788810116 0x25f411a906912f2 0x30444b8839920b2))) (q (q (w 0x2146c150698dc2 0x2ad68348ab49b07 0x444a834c5d70015 0x36544c34ab5956a) (w 0x20c43f44ab5956a 0xaac16783c51102 0x25f419688a503b2 0x1b84608897120b2)) (q (w 0xac488c90329063 0x39c03190dd0eb2 0x1e445378e3102c2 0x2eec41a882b0fd6) (w 0x25f423a8234a067 0x2ad48854475a0b2 0xa3c0668ef4956b 0x3e1c718801d008e)))) (q (q (q (w 0x36b468c89190346 0x261c47783990252 0x1e443d08d950bc2 0x17ac41a87eb0fa6) (w 0x260c19688a503b2 0x30444b8823512e6 0x2ad44bb84750dc2 0xc644b7905912fa)) (q (w 0x10740448f708347 0x68e0d1894e8113 0x1b2c72e802d16d1 0x2ad65e1897a9233) (w 0x25ea0d1c94f0346 0x168c7d94bc3a2b2 0x74c1b38a809deb 0x2aae5558e6a9503))) (q (q (w 0x1ed4157839712cd 0x24f401090330052 0x29bc67d88350fd6 0x33ee0ec8bbb1056) (w 0x261c4a7831912de 0x14f423a89791e6e 0x8d44b989831786 0x25f445289770346)) (q (w 0x1b84608897120b2 0x11d48a3897892df 0x7640d182350a7a 0x30444b8905912fa) (w 0x25dc4a78ab50dc2 0x25bc302897f114a 0x20c44a742358ec2 0x3f8c88983911072))))) (q (q (q (q (w 0x41644be87350d22 0x8d44c38bc308ea 0x103460f423592ee 0x3cb43ae44758972) (w 0xc6411a8cde9063 0x151c5e14235929e 0xc1a0d1c1a3046a 0x2efc74f423594ee)) (q (w 0x438a4b7c971119a 0x2ad62a08c1b16e2 0x2c0a5e1c1a30ca1 0x4452608cedf19fa) (w 0x306e0d18989028e 0x306c18388951785 0x445260dc22905be 0x1fbc3668307112a))) (q (q (w 0x307e0d189890452 0x68c60f814f0ca1 0x127c2c289788ca3 0x1ad41ed83f70526) (w 0xec1e28fa50d5e 0x1fac55f8a6f10a2 0x219c42e886301c2 0x25cc4c186e31d8a)) (q (w 0x68c4c481e91316 0x1a1c11a43f783aa 0x21441e286af0722 0x219c431811f0fd6) (w 0x272432c86e307ee 0x261c0ea904f12fe 0x2204155827304ea 0x21477582431fca)))) (q (q (q (w 0x306c328886f041e 0x8a4489824f04b6 0xc444b881e91316 0xc3445281a31312) (w 0x14944bd420f85f2 0x397c204841b046b 0x14d4204823484e7 0x403c183811f1652)) (q (w 0x244c1078b2b0452 0xacc15783e8846b 0x1abc3568613097a 0x25fc55a865912fa) (w 0x261c5e18f0d0836 0xce411a86870d22 0x29a4428827304b2 0x216c4318a6314de))) (q (q (w 0x25cc4c186e310ba 0x25c40f4898b085a 0x47c0d189890622 0x2cac114900f060e) (w 0x640028913041e 0x26246d3911483d3 0x27240f442358346 0x53c0a38f0d0196)) (q (w 0x8d44c3913712f6 0x83c595900f060e 0x8a40d189891226 0x25f20f4c31112e2) (w 0x3c5c64f420f996a 0x9a40ce824a846b 0x2dc1e282930676 0x7545918e2f0172)))))) (q (q (q (q (q (w 0x13246088069056a 0x214443387790fd6 0x1ad205bcedf10c6 0xe6c347865d0976) (w 0x3a3c1e288471042 0x260c2f088ef0386 0x219c3f5862712e6 0x229476f886310a2)) (q (w 0xc444b882f9061a 0x7a44bb81a31312 0x3b7c4318851046a 0x7a44bb81a31312) (w 0x37cc2be90fa8173 0x3b7c42e8e5112f2 0x25dc0d18989130e 0x18520cec6e903d2))) (q (q (w 0x42ec466819d0cae 0x25d4105898b06a6 0x1ed441087a31a32 0x484747874d0eb2) (w 0x1fac4b981c3024e 0x3b7c42e8a6310ce 0xc3445281e912ee 0x260c0d1898905f2)) (q (w 0x6405c82af0566 0x261c188897112fe 0x83a05cc5e111de 0x36aa0ccc1990b9a) (w 0x25e45f9819d8f52 0x23bc0e181610332 0x219c3c889730bc2 0x2b5c42e8a63157e)))) (q (q (q (w 0x7a44bb8edf10ca 0xc34452831112e2 0x640d1898905f2 0x2e605c897f130e) (w 0x11143fc849d0825 0x49c0ac90050882 0x82c0ce81608417 0x3cc31385231002)) (q (w 0x2afc5318bf3184a 0x25cc433879110ba 0x219456b819912f2 0x7a44bb897f1dbe) (w 0x70c0d18989130e 0xc34452831112e2 0x3fdc761419985f2 0x30ac0cc88ef0296))) (q (q (w 0x261c05b88810172 0x8a40d189891306 0x25c417c830d114a 0x25fc0f489770622) (w 0x184c5fc843c816f 0x3ad42da8ef48173 0xf6c5f9897904da 0x14a44b782c50172)) (q (w 0x26244bf89770722 0x298c4008ddb0346 0x219c42e88650fd6 0x1094210898b0dc6) (w 0x1a446928e870812 0xc4411480b71962 0xbe418688a503d2 0x21ba05bc1a31312))))) (q (q (q (q (w 0x208205ccc2b0b1e 0x58466583c521ba 0x19841d4814b8386 0xaac18386af023e) (w 0x3bac03e8243201e 0x260c48980b9042a 0x3d0c4bc84d712e6 0x220443387910fd6)) (q (w 0x3b7c43188511d72 0x262417c830d114a 0x1a1c18889710346 0x2dc3048faf1e22) (w 0x7a44bb86270452 0x2e605b8f110e52 0x2e6c0ccc533060d 0x1ba4595900f2156))) (q (q (w 0x3b6405c898b2022 0x8a448980b70c0a 0x44d47d68ca4816f 0x445205cc1a31312) (w 0x8a40f480b9016e 0x2e6a05bc1a31312 0x253a05cc259179e 0x49c80240b7816e)) (q (w 0x201486e816302c2 0x3a246cd8ccb08be 0x4245b2419d8f06 0x262405b90f683d3) (w 0x102455540b78346 0x83e23c85f08417 0x8d605180cd0341 0x411a0cec1c50339)))) (q (q (q (w 0x2dc8a94269825a 0x10a205bc1a31312 0x174487541a38962 0x286a136cc850b8e) (w 0x180c74e84890b8e 0x9ce2d48ebd0a9a 0x19cc38c82710d7d 0xce63218a14861b)) (q (w 0xc3218ec31d016d 0x174450d85fb0bea 0x24bc3e485c70d22 0xd7c1df82e8861b) (w 0x16b450d433b81ee 0xdec05b43a98b3a 0x171c2e88a1a86f7 0x16e02d8456877f))) (q (q (w 0x37ba1f4c025196d 0xafc7ef43f78c0a 0x2e3465a442986fa 0x254060444583b2) (w 0x12762ee8ccc88f3 0x115a24fd14b1375 0x35d431544b195e6 0x149609f8d748993)) (w 0x2882299c32912d1 0xc7c05b45859f4e 0x454082862a8b3b 0xb5b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,1261025489527685125),(16,13023815693936053395461),(20,14647012062339038109700),(28,76473745654667421163258044),(35,10330505465492771381255),(39,75264155684704446714396840),(41,113260906135695),(45,7969898771130975584391),(50,10330559504839539302405),(65,65289410570969868984828037),(68,4381532849361518494536726897410193),(72,900812294652584073),(73,1207024624592855044),(75,71334740884036637108084869),(78,76473081297118850762317849),(91,1474612),(92,8338874177855457427618),(101,7932757550916841644097),(104,16979255381),(108,69823915677937673894011027),(109,127008962437301),(110,117661972979867),(111,968373436358566035),(125,36573843348944971653914646),(126,207993875794555023565875363844),(154,5131994374424140835062396730089526),(156,126458870366295),(162,212945636025492529259076435972),(165,3568500365629846283450435021127628558774247446),(169,36574175444402937182822425),(182,14942245541958624911366),(183,2150128559605231334346751075393563),(184,1139537711398584407),(188,1121527164602957921),(192,626464157218677831915835392145),(200,1121514519011033236),(204,64987548226606215304986790),(206,7140101458947501073167453675315225),(209,126457260597391),(212,17614238568165740544017971682778382365),(213,8117414156583860076684),(214,756683909819277361),(216,12282175540),(217,37783101264009320020279328),(227,8264852992934283845665),(230,10330415388002196004872),(241,633901772974222054443910946969),(244,65287897924442826694860933),(250,548888),(251,138554573168781),(252,186922681524277),(253,896314743211597958),(254,69823399128566814393819289),(255,139099160649753),(261,60147638608557099930869782),(262,1315106069726666756),(263,4237620758465098451033610514185888561751359520),(267,1966243),(268,1139534965237276850),(269,810742502202318980),(270,1026919682631049348),(272,32040297616812779986280454),(280,4868350302393597628638938247872644),(281,819750800968704134),(282,389327890784553192353805956583744954564614),(284,80273342496881),(291,7181353014),(292,152464114477142015958780081212701322723377),(293,32038858770779428822024222),(296,1085494516742807714),(298,1121515617717125216),(299,39881383643390443131807643919503704200),(300,102266259734690),(302,96725429056282854917668884),(308,10330505474288394600455),(309,77380144655278989489971345),(310,633901772974213054394434920608),(311,8855301943827497287845),(312,105016045478050),(313,633901772974204046644685832278),(316,39881525677208352179670076945977196676),(318,41210753672992058462608421883798028408),(319,5111761502976050173715964948095124),(320,235299515310100),(324,86440004095051986280595478),(330,99136086640987943144570948),(335,837769598330101906),(336,8523413684433464918150),(337,7047444454062500708488),(338,1040455773166428295),(342,29319845655362828647956497),(344,980563370873363775201135149088),(351,544751954487240799467821211788),(352,1711473423597674603),(355,869296994543485073),(356,1085494517548196002),(361,123616834497173789994262572),(362,4868293345967529398097962876371080),(363,119861197504659),(369,1035945575865442438),(377,136353804714048),(384,8302025743299115630788),(385,66196658576715274691739783),(386,9187518998433075110071),(390,633901773564576424794998972502),(398,12953395252),(410,614076294861681134167680811156),(412,8412679134459850465366),(413,25692072022792769380810781),(418,23021327191844505285466563691894019808584120115348),(419,139103724937379),(420,959366236432547864),(421,4685803660875844981924644397580420),(422,1017931177758515355),(423,1711436585461260333),(438,307041168527758110209454997532),(445,139101174472756),(446,869298643609600157),(447,1139543209829441698),(449,851279847053607069),(453,7084410015749225414812),(454,187470759501844),(455,4169401060404111065105),(464,106115691282594),(466,8302025743848535761056),(468,9335065932723589333078),(470,105014904504479),(471,61964864567030738534408327),(472,77380587633858430155284642),(475,864796144030818462),(479,123709421092950),(480,2292179711696147481844534496067615),(486,1585335794821406800),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(494,29961965646353279914391515904291907012083186728964),(499,1139540463332327612),(500,2150158272584468679683760567369749),(501,10810242428942808555524),(502,54504919637412299927791182603600052273),(505,36573843402994766131421215),(507,1085494519158710445),(513,72241841135666774467297415),(514,1026932878649892996),(515,68916741666351189388239046),(517,99135754568063921825587208),(520,1076480171736342663),(521,12027736550504854511622),(531,963883583378350214),(532,36557684857128993526488914619855372424),(533,9445872508401847091374),(535,626466576952128180762137075892),(537,8117526774615312507028),(540,500937021014793877947694687402670017781769),(543,58035080926042198874169369),(546,279803768724151304958333386777),(551,819741999438700567),(554,7785431311701242953865),(559,15053020595190753755202),(561,923326993851793540),(563,1117003217701371920),(564,932334193106534532),(566,1135039612551176399),(567,567044850418962585529831628948),(568,8892371100951109099721),(570,257522661590296898781246423072),(571,12101532537847171063878),(572,62870636581019528467644549),(573,841829452995819715360890863620),(576,13429734148748914237484),(577,42540427881791579919349884147113296024),(581,4868332964281059952614886513688712),(588,2150098845719631791801134525636612),(590,136353871921272),(591,596756922851226724925772922944),(592,2150158271677700482952799449350159),(597,7637744768020833730696),(600,4685771473528129174804678913048712),(602,131402243891334),(612,594281042293027106007618306180),(614,1013428127954018461),(618,307042076661112988414421516332),(619,1040457422433755271),(627,2150158270771006149771421596925961),(638,981902380739747986),(642,3579082728199984545812),(648,1080963426908545158),(658,8523368657784918974599),(660,105015642783865),(663,69218862422775455957450887),(664,69218862422775455957721223),(665,136905305366640),(674,1139536613699231906),(688,127008962617485),(690,1130507972356915350),(691,1117024662406365289),(699,1711436584387575837),(700,1139528367697231896),(701,8707894651365021622478),(706,16913186940),(711,855784545655636115),(713,136354877866039),(715,33551602663459632861003820),(717,1031448024424554697),(718,16711688244),(726,1080981019094589574),(728,77380587593317786634698909),(735,1135030266232471708),(737,4464580493531446640672),(740,1117016416337518712),(754,123159665287326),(766,77380587548272994267971741),(767,9298276022417515315320),(768,1071983718196306103),(771,15436906723),(773,13023964332519596982357),(775,12544258903614410760212),(776,626462949805720938003328942239),(780,13134568226422339477509),(781,4464580495730469937225),(785,12148088919),(788,136905171460322),(789,131951194325124),(796,9298194966416557285481),(807,1135039063399170220),(809,1139534415213011077),(810,235851754471456),(813,76473450452711899523522708),(817,14020088501504192389180),(818,1711436584655921197),(819,13429734148748914294828),(820,307042983687519092713074475052),(821,563003284097843229),(824,72846304058973890471542905),(826,1139543212379529378),(832,1139531116745236676),(833,9187469457737461080260),(834,77380550699847784177467564),(837,500914421643819640010504582637496452988972),(843,76473708396327772757753880),(848,1139532216055480416),(851,1878047778421514265),(862,1085497268072218800),(865,9445818447611515347106),(867,1139547059529613432),(868,1013429776953188485),(879,16711950551),(888,32644834507272615811907604),(892,1711436585126076507),(893,208923115102268),(895,16644751528),(898,1017935026518900883),(900,77380587548286188407505053),(905,534854479835226632475915780231),(909,1157556511042060466),(912,1139543212379611298),(915,9335092950470780846232),(927,8892303538159263228040),(930,58488567378209362339718681320772436000),(934,1751936540138848260),(935,9150485859658302169097),(936,1769950938648330244),(937,1787965337157812228),(938,1873515038850056200),(939,1751958533056086060),(940,1823994134176776196),(941,3318039),(942,1842008532686258180),(943,1017933926403055763),(944,16711360564),(945,27808430103891370167156756),(946,99136086627470547662479430),(947,3579060207452397240342),(948,93098061459261193252405252),(949,414377898989232148),(950,21763099804354644795244548),(952,3318025),(953,15089760920264280948740),(955,3350799),(957,239478005787934450217542915456459301486157282133819396),(958,279805883643336819066108297233),(959,761199607496974345),(961,1585320401255964704),(962,3514653),(965,3449113),(967,3514649),(968,3547417),(970,3318043),(971,27807507699133690547486740),(972,262470492037476332793191841836),(973,3547421),(974,3383583),(975,3514655),(976,3547423),(978,3219749),(979,3252517),(981,32154296157680088226234794372867031032733720944672),(982,4462655056205404788154478449705044),(983,30830043577577798159613956),(984,14352044320389790793794),(985,2515281262251981731506388558430236),(986,1783483730447679532),(987,14942340130748496445506),(988,1819512527466643500),(989,1842030525603495980),(991,810733705035423879),(992,18611342099259593226771535723690819600),(994,37783101295547712826540092),(995,1391681011582730300),(996,139104396042430),(998,207261498900500),(999,154485410668564),(1001,3547447),(1002,1153060609606656188),(1005,9335169515514951745656),(1006,3350847),(1007,1031445275377049801),(1013,3547457),(1014,3252549),(1015,1040455772226904199),(1016,3252551),(1017,1387177408666705956),(1018,8117540287063461625989),(1019,3318109),(1022,4612172464368527114300),(1023,257515709381282286892631638024),(1024,3514697),(1025,76473450461726246140805320),(1026,14610298737421724516418),(1027,92368775725188),(1028,1026940575633997924),(1029,8449599694788474675347),(1030,954843394345042004),(1031,1396146124343336982),(1032,4612100385331395133472),(1033,34155733486841473699938324),(1034,563009333223923780),(1036,136901412724790),(1038,2213847997219260776468),(1040,14610298723676822274079),(1041,864771401797632064),(1043,1134987379439861884),(1044,10330415389651463487507),(1048,1012661248965539572982898376708),(1049,9150598491986426708088),(1051,1878060425221546052),(1052,1153054011731583152),(1053,3481957),(1055,37783101291044111051563044),(1057,277331515718200808123054522372),(1060,963850593599782998),(1061,756690509506453525),(1062,37783101322569309785497660),(1063,1139532216055480348),(1064,3481969),(1065,127008760971335),(1067,819735405523927094),(1068,1035908187637710950),(1071,3121529),(1072,6715317487940734992405),(1076,3136216737647471829014),(1077,1008886589873487968),(1078,139102516478039),(1083,7969952822025367265413),(1086,7084369465202650300469),(1090,864777999537676313),(1091,1491011),(1092,1134992872366907445),(1093,900799097895395409),(1098,1040449724913016998),(1103,1031441426146336915),(1109,1040449724912705683),(1110,8449581680390435315848),(1117,77682670870730423319306313),(1118,981897982155882520),(1123,8892362091552025682056),(1124,77380587548286186998194333),(1129,9187518998432538239112),(1136,1085494519158989007),(1140,1932099771183996948),(1141,4612194980717128228937),(1146,14428954654),(1147,26297272793355832021737497),(1158,9445872495206566863053),(1160,8892362086054467592393),(1162,309519165776233364882236907537),(1164,567040921078029975302104744073),(1165,11732412989545260654622),(1166,33852395074151213481426960),(1167,1117012568181407864),(1168,9445818464106740195533),(1169,140754468700333),(1170,139104932700348),(1171,968374537145335967),(1172,1441187618040832017),(1174,139104932864216),(1176,74962293115141568198664312),(1178,382842804113686548),(1179,65894242622850078675615876),(1180,3579051200253008257049),(1181,106115691282553),(1182,4612194975767178092576),(1183,77380587633869427754893516),(1184,5071162016309453935514758474547380),(1185,15385724105081305604164),(1186,16711442534),(1187,8412688192242479177875),(1189,11400524722452163641364),(1190,12987070831176427577376),(1195,3578961113414436593686),(1203,11806353092076257017881),(1210,4464580475937247166496),(1216,10330613570575056158737),(1218,127008962560166),(1223,9150490364358582894712),(1224,959359089875525766),(1232,15089914069593136472110),(1237,972895730300788883),(1245,981897982156210240),(1250,1153054011597578416),(1254,8855464076159304409142),(1256,8412616104406569263134),(1258,1080989268317249641),(1260,8412616117600708796470),(1261,3579060206902842753046),(1262,1153054009651175600),(1263,8412670170691841892436),(1265,9298240002412830990441),(1267,1116972980930379896),(1269,8855464092651978825812),(1273,1035953272043544681),(1276,66497856833787026402869393),(1285,981901280825409620),(1293,981902380337037398),(1299,76473745654668521815842913),(1300,1008926177124515936),(1305,10330559516384881221654),(1306,139103389237426),(1310,4612122903329061986333),(1311,3568289390562598732611920067987327424508715033),(1315,1585320400517603345),(1316,3579060207449779937300),(1318,972895731106242695),(1320,6198808639034265870361),(1324,11806208974138932191261),(1325,8855473083358559150134),(1326,5132068674705623946038599567777845),(1327,2892057),(1328,563009333223923732),(1329,3416421),(1330,3210048738393241862152),(1331,1387155418501259289),(1332,3383639),(1333,3383607),(1334,1265545583842869270),(1335,3416445),(1336,114859759342597481028755488),(1337,563009333559525408),(1338,112162401148982),(1339,130857387319462),(1340,194067829268500),(1341,1080990362527146085),(1342,544759509646406076895413289100),(1343,66498779238544706425299091),(1344,37783101282034713646080029),(1345,140754468831452),(1346,6936791021115222950025),(1347,7969952822025367224453),(1348,7969952822025367494789),(1349,8781690634856698331304),(1350,1387177408263856153),(1351,1387144422915022873),(1352,1540278906014392345),(1353,10268639296),(1354,139104932954332),(1355,62870636594538024132509831),(1356,8006751685094735937600),(1357,977347095474798616),(1358,3209972179399069605907),(1359,1139537714083274914),(1360,3121473),(1361,123159664394295),(1362,279803768724205352552310767636),(1363,139104395952316),(1364,139102986444981),(1365,29319845718415974894657558),(1366,10268639284),(1367,16980582616),(1368,1008925072109273184),(1369,76171182104311845520310405),(1371,8449599695888791535749),(1372,235851754373152),(1373,3579028674007997480977),(1374,141295566651456),(1375,3416405),(1376,66498779337617298539855896),(1377,10268180534),(1378,4295409688),(1379,1873550777474744352),(1380,37782916796576829731733536),(1381,415995005476271820456661164097),(1382,1040455772025577641),(1383,8523413693780588945577),(1384,68311392817365298662866998),(1385,1040455773166575782),(1386,68309917077839401898655768),(1387,3514721),(1388,2892097),(1389,4611978786491584512032),(1390,1932097572630560800),(1391,8523368657784919367830),(1392,8053587992),(1393,3449173),(1394,136903560536150),(1395,1013427028241260745),(1396,10330469431197724491796),(1397,123314344747336099095494722),(1398,567041827846181653771925487748),(1399,8486529217774857560160),(1400,19647332212727234408218646),(1401,69823399142073764716929186),(1402,8117540287063462060180),(1403,1892515),(1404,1441256895997812768),(1405,1139548159443697773),(1406,139104395894989),(1407,756688860037677108),(1408,77380587629366377950445736),(1409,10330505479785952755729),(1410,7933005284632488460420),(1411,215419702752330945951726510088),(1412,9445872513898734067869),(1413,9335025395928627650708),(1414,5132068668962635871980456785469597),(1415,756693258352181276),(1416,972890232944377992),(1417,3416373),(1418,11843318662559812943920),(1419,702645111263600673),(1420,9445872508949925167261),(1421,1126024165952250003),(1422,30528513220557678988959764),(1423,139102114029751),(1424,126458199482454),(1426,7969952819276588228755),(1427,8855464059666629992472),(1428,1071983718196240553),(1429,105015642783906),(1430,229253879201812),(1431,29319845709414273399390228),(1432,3514709),(1433,7895931627206777421888),(1434,3449209),(1435,21542936680),(1436,3088725),(1437,29319845709414272392757277),(1438,139103322153148),(1439,69823804902881143901438114),(1440,77380550699847784177729733),(1441,1031448573777313925),(1442,1391681010844213277),(1443,209460992057364),(1444,563000534983155732),(1445,563003283292266521),(1446,4612100396326712680473),(1447,7969952819276588228756),(1448,15385147562959034818633),(1449,8215069157966257656968425051930630),(1450,8117414155484079988869),(1451,117658012811350),(1452,6715317457704702353462),(1453,208922041360444),(1454,3579051200252807127069),(1455,8449599696438547423365),(1456,2398355985748044546068),(1457,68725181423645),(1459,136899398647832),(1460,1031448573777617060),(1461,1017933924859789459),(1462,711652310518341665),(1463,10330505479785952739345),(1464,972895730301067411),(1465,1387164214124249093),(1466,1040437078246555702),(1467,3449161),(1468,31435650338658765123092488),(1469,279805884528888644087987830792),(1470,1139537714687090857),(1471,9298240002969432588484),(1472,1139514621721690274),(1473,126035128763687424691183637),(1474,194072191664188),(1475,4612122918174146920480),(1476,229256563884092),(1477,71636566447463096423882820),(1479,1012719580079057849254460727304),(1480,1139536614974398665),(1481,1139536614974398628),(1482,1139534964633067667),(1483,1139514621251829917),(1484,2531609),(1485,1126024165750956215),(1486,563009333559468052),(1487,959367336615452819),(1488,1017933926738911415),(1489,1531277205324603421),(1490,131954214625452),(1491,77380587539282836839481501),(1492,563000536661000252),(1493,3579082717203660242976),(1494,1531274456545533977),(1495,136902151159862),(1496,1040441476293132342),(1497,187473242849312),(1498,37887338825617033654401516684835102886),(1499,1585320401322909721),(1500,136901411995702),(1501,12987016787981905764384),(1502,136904701681871),(1503,810733703222796349),(1504,8855464076159572877366),(1506,117661971939383),(1507,1153054011731607725),(1508,563003285909766176),(1509,4612122918173140230176),(1510,4612122918173140230169),(1511,138000387637410),(1512,140754200223957),(1513,118211727753246),(1514,117661167575174),(1515,77380550699847784177729740),(1516,1080990367828877417),(1517,1445724207446794300),(1518,4612172442924828983328),(1519,1585329197751148561),(1520,1531345376119529545),(1521,810733700538114069),(1522,69219341839917901509468180),(1523,1153060607526084765),(1524,127008962437295),(1525,4612122914324849532953),(1526,116561655931021),(1527,208923115102300),(1528,1017933926738911410),(1530,563000535318700052),(1531,34156213174255431157678112),(1533,1261090910939324436),(1534,8412616117598292582454),(1535,1441249191900200992),(1536,136903559659584),(1537,1531305793096949828),(1538,1040433780048076967),(1539,1878056575655550996),(1540,1387155418031357977),(1541,3547445),(1542,136901479956544),(1543,136904500060260),(1545,123159731503134),(1546,229254349103124),(1547,436899747094331412),(1548,118210385412126),(1550,13023869734385554604100),(1552,141303955292272),(1553,279804977834523939713378205728),(1554,1531279404348022804),(1555,1265547233580154912),(1556,756683907134595081),(1558,29319845686869884097691656),(1559,1139536614974136484),(1560,864776896871931929),(1561,138555176222744),(1562,1531277205324406804),(1563,8855473093258928529472),(1564,1085493419445952708),(1565,1585335794820947993),(1566,6715317451105015078933),(1567,616558821707591674436558168089),(1568,228704928890912),(1569,209463475404832),(1570,15089945617330784911409),(1571,34154847921514998585786385),(1572,1445673074249875476),(1573,19647332181193240051105812),(1574,117661972242516),(1575,66498890031623881197068435),(1576,140754468847806),(1577,229252201357332),(1578,6641530511650326749316),(1579,34155733401259335542374420),(1580,186926976696405),(1581,14362788008),(1582,14362673207),(1583,19647258394216945212899336),(1584,37783101264017566357487648),(1585,10330415389651463372805),(1586,1711436585125814325),(1587,563009331076177940),(1588,37783101282028116039344153),(1589,118207701319704),(1590,1391681011582509109),(1591,1031448573240713380),(1592,515045321926098099812703469702),(1593,19647258394216945212899348),(1594,972895731307806868),(1595,11806479192864883712025),(1596,4612194980716792684617),(1597,9150553435095270719608),(1598,1711436585461653564),(1599,130568600713360667660787765),(1600,9298194951023394496617),(1601,77379554463064067738771616),(1603,9445872513900143747260),(1604,127008760733831),(1605,7969952822025031950489),(1606,140753462124734),(1607,7379517371482253041727),(1608,5111721883152247919017174500581509),(1609,5030552625516973389041000359534712),(1610,8523368653936024158343),(1611,42540427933789595742189732397735125202),(1612,10330568530181138620436),(1613,8855337958878606925848),(1614,932350688801243309),(1616,117660630065216),(1617,7969961830870466764935),(1619,9298185943824139755625),(1620,127008761372879),(1621,1878069771674361916),(1622,571996610354788228586070671494),(1623,819735405523927143),(1624,1085494518957400233),(1625,1085494519158726825),(1626,106389641527147772022104089),(1628,15385147569556574478372),(1629,102762421323924269040902169),(1630,99136086640987943144554504),(1631,5756068766865921843224),(1632,3579051193653321211912),(1633,8486403093895547002934),(1634,123314603042287727034376258),(1635,111225344864159682825822285),(1636,6678505075586893078685),(1637,10330559504839942021139),(1639,27808430045344575414018068),(1640,7932987261437885997188),(1641,9335025395928628043977),(1642,8117540287063797440645),(1643,111225344864159682556985361),(1644,13134824933800324931652),(1645,911158024905821670478988050469),(1646,309519165702428384634585186336),(1648,12987016787981905797152),(1649,136354877866071),(1650,7932996253789706584092),(1651,15975159608603635302422),(1652,12987070831176964505632),(1653,4624934147632914851794182187778205),(1654,2150158270771006118226982751887364),(1655,8117535783463566090397),(1656,36558131129543863999906498686470004744),(1657,129757741613093),(1658,9298240003512342618217),(1659,1126026915805282482),(1660,1878056576125411405),(1661,170159960956085299831520625130412318318617),(1663,138552894521374),(1664,1153060608667033781),(1665,168797668150216573936684183442075429158916),(1666,141295566585920),(1667,10551758312384275669014),(1668,4464580457792821952520),(1669,1071983720075550921),(1670,1085494518957662409),(1671,990910129817288852),(1672,118209714241566),(1673,1121495822816559236),(1674,122416283436329225825755142),(1675,108312969494662),(1676,11806479192865621934111),(1677,99135754568056224505602065),(1678,1040449725718405270),(1679,11806425149670294814737),(1680,3088713),(1681,4464580484184322637832),(1682,132506654916774),(1683,8523251546600273789063),(1684,8117535783463230546077),(1685,4464580475937112850464),(1686,11806208967541325561887),(1687,15101075639),(1688,623989487689483388551901184148),(1689,8043748802220925706402),(1690,2271899778577775274351287710793772),(1691,132506655146150),(1692,8855473070164419616798),(1693,7969961829224622252167),(1694,16644882519),(1695,19647332235236435579551764),(1696,9335169515514481582200),(1697,76473265944715673285705885),(1698,1603338648726937645),(1699,5030428807029197617490431284813844),(1700,9150670547930928717944),(1701,68916741670855888258367620),(1702,13134590744420476887108),(1703,62870009391721022342922376),(1704,1085494517078286505),(1705,12101951396803584270406),(1706,8412697195593711812805),(1707,564566552341255224669725327508),(1708,7859209291242790887558),(1709,4612172442925433061408),(1710,19647073881740212246355976),(1711,1121517267924459668),(1712,118210922348574),(1713,136905372655829),(1714,139104932954300),(1715,66498779337646440900501652),(1716,111225787599528250737033264),(1717,29319587319862861882433561),(1718,1585335794821406752),(1719,1585335794821242909),(1720,3579028655863706583048),(1721,9297978721614351212598),(1722,8523368657784918950023),(1723,1878069770600489028),(1724,117660697174102),(1725,141302747938982),(1726,1157552112257278118),(1727,544758000333999643855835906182),(1728,968391031363379333),(1729,7969930301278451474565),(1730,972890232943943813),(1731,972891882211819653),(1732,972894630655205523),(1733,126458870366263),(1734,65289669010057028514799751),(1735,119687825583426245512011807),(1736,7379593950275554394278),(1737,13691584671),(1738,16712081624),(1739,7895918079571503816727),(1740,2069018730951779147328130038013958),(1741,1585320400450560032),(1742,138550679928953),(1743,13134644787616005333065),(1744,1067478469435760772),(1745,127006881996966),(1746,11806208974138261053457),(1748,1873515038850072596),(1750,11437274089914821238809),(1751,12544240884268098854917),(1752,13423403159),(1753,1585320400047513617),(1754,1585320400853147677),(1755,12215189607),(1756,126458200121478),(1757,12215189625),(1758,14362673273),(1759,16644374615),(1760,9335137992516583399625),(1761,9335065929974743072916),(1762,9445872513900143747292),(1763,15436415063),(1764,14362673255),(1765,9445818459157528420528),(1766,309519165813126863475016474677),(1767,563003283292291101),(1768,544997683828957216),(1769,1080989266169765993),(1770,139104194404542),(1771,1589824000480419869),(1772,15436415031),(1773,8781690620563584114857),(1774,126457260597382),(1775,7895909108658213396501),(1776,68725986828317),(1777,15436415097),(1778,229256563884124),(1779,1035937876733272169),(1780,16644374583),(1781,309519165960682801665646264337),(1782,1139516821281767452),(1784,1080973873006977129),(1785,1878056576125411401),(1786,9445872513899338244253),(1787,8449599694789079015577),(1788,129757876101284),(1789,129757876101316),(1790,972895731307823254),(1791,1121515618656649288),(1792,959366237707739270),(1793,1040457421293019271),(1794,1026930677478531177),(1795,869287097865052176),(1796,111225344855152483302449200),(1797,14429782046),(1798,139102516682909),(1799,1121527164602982497),(1800,8523368657784785150148),(1801,9187518998432739565764),(1802,14362787961),(1803,8449622216635707965641),(1804,7969925795479465033863),(1805,8523368657785120546951),(1806,12544240884268099248148),(1807,279807093676109733193469992992),(1808,8523368653936427344008),(1809,1085494519158907081),(1810,990910679573217413),(1811,136905372655817),(1812,139104932995288),(1813,72845344589573134576918664),(1814,3579051193653321211926),(1815,11806425149670160539665),(1816,10330613566177009647636),(1817,11806208971389683367967),(1818,12544222866020157857817),(1819,11806353092076257116189),(1820,1585329197751197713),(1821,8117540287063193264261),(1822,1000352269977598010409483690016),(1823,11806479192864682352657),(1824,127008761307337),(1825,77380144857966262831538351),(1826,1387155418501259293),(1827,8486403079601895841820),(1828,7379454300749256466464),(1829,7896017197252722999317),(1830,8449581680390569533588),(1831,8523368657784315347080),(1832,9335178530960543547549),(1833,136353804124215),(1834,9298239987019668201577),(1835,139104932823228),(1836,139104932823101),(1837,8449626707038980866180),(1838,8449559153044570308740),(1839,127006882062511),(1840,972895731106570390),(1841,9335174015816044224660),(1842,972894631594926228),(1843,237502900961340),(1844,9445818464105129156777),(1845,1585320401322909727),(1846,1585320401322631193),(1847,16644751542),(1848,8449622214436684669076),(1849,11806353092075787255839),(1850,11363757346092111798297),(1851,136354475016279),(1852,139104396026076),(1853,1040457421494231175),(1854,140754200223945),(1855,9335065929974743187652),(1856,77682007278897709394215047),(1857,1139543212245663908),(1858,8855419053362740609158),(1860,12986944723789791436832),(1861,123159664599136),(1862,981899631222128785),(1863,14647012049144898576388),(1864,1387144422915022868),(1865,1139528917520589001),(1866,9335025395928627650713),(1867,1139528917520195737),(1868,8892303534860459868296),(1869,116560447348820),(1872,11806208974138932191257),(1873,8449622216635707891860),(1874,990910679572783251),(1875,1153054011597578448),(1876,1080973868241920017),(1877,8449581680389965119635),(1878,127008962543780),(1879,3726625148993857298452),(1880,65289853509024612403519621),(1881,1000352269977598010409147957277),(1882,1022438075987951764),(1883,1071983719337238694),(1885,1135039063399170237),(1887,1157562008935899233),(1888,27918278760),(1889,824256599485046934),(1890,4464580457792821968916),(1891,14352044306644888551455),(1892,11806479192865823432736),(1893,10330469432297236119560),(1894,138552827412601),(1895,436895896656142365),(1896,140754200305877),(1897,4612172460519162650655),(1898,8707894651362471149736),(1899,1878056573507633157),(1901,711647912471830561),(1902,10330568530181138620424),(1903,206716307120201),(1904,1013429776953188487),(1905,15089733919008555704326),(1906,139104932782293),(1907,77380587633858430155210914),(1908,1585320400047562769),(1910,1878069770264682541),(1911,193520556679200),(1912,977398225181523992),(1913,9150292209824074612856),(1915,1012719580079089380500709834777),(1916,136903426236500),(1917,13134550210373489336356),(1918,136903560454230),(1919,136903559659574),(1920,25692072022796618007052313),(1921,136900539498520),(1922,11806208975238309601309),(1923,61151627840759837748313717404443615249),(1924,1085494519158989001),(1925,136349710483510),(1926,8523427204579471057065),(1927,136347495350296),(1928,1071983720276615337),(1929,1139536614974202029),(1930,1031442526463664276),(1931,111225344864159682557190192),(1932,1071983720276877513),(1933,8449626715836416032917),(1934,1531292599292960788),(1935,12986944727637813633041),(1936,8412417925680926089244),(1937,591805162583386717836973244550),(1938,8523413693230765883526),(1939,9445872508952139899081),(1940,8449599694789079015572),(1941,69823804974946435258982534),(1942,391853301903335431),(1943,9335047910074916995096),(1944,1040447525889581191),(1945,4612122914324513988628),(1946,11806425167262682431505),(1947,136905372786914),(1948,623994323798635259284292280516),(1949,131957302001805),(1950,12987016787981436035104),(1951,1031448572972007557),(1952,1040457422434017446),(1954,8449568166842304348296),(1955,100065759666200),(1956,136351656902680),(1957,9445872508951535943856),(1958,2150116177182228783602249391816713),(1959,141303956168930),(1960,66801121450496542247518344),(1961,65289853518034010883276933),(1962,7822122094977765023765),(1963,954848886466486293),(1964,8449599694786327117957),(1965,762601289780525077914542292998),(1966,864795044384989340),(1967,7932955736241568268423),(1968,1387155418836803613),(1969,12987070831176964382751),(1970,66498890031625530464845957),(1971,207266331328604),(1972,963883583378350217),(1973,1878047777884643353),(1974,12544240880419003080729),(1975,129757741858853),(1977,9187491977934352736390),(1978,8523413684433464918167),(1979,76473782525628771802038429),(1980,17614096554156082120614521895129235460),(1981,277331515939669825596911108140),(1982,18610672720312785016853349397329739785),(1983,1010265462141191375150966652960),(1984,15089828501747556081668),(1985,1711436585125765173),(1986,11806425149670295044141),(1987,11806479219254303899693),(1988,96718677692073663508422681),(1989,136899466330164),(1990,3568263527607189246879915393821370851401130001),(1991,1585388571379499040),(1992,1589817402068475933),(1993,881497936615941439803562860549),(1994,138553901154359),(1995,124809201172684),(1996,8855337975369738035254),(1997,8117436687224165285940),(1998,3726625148993857298457),(1999,138555177050236),(2000,11363649248705133256724),(2001,8302007727800288780421),(2002,1711436585125814331),(2003,16912449623),(2004,13577312604388730724423),(2005,125909249695949),(2006,132506655170726),(2008,76473007717332334281031812),(2010,14905446628856175190060),(2011,76472970796814341418229908),(2012,981897982156128310),(2013,1135026966690889852),(2014,995412629462950021),(2015,1085493419445690537),(2016,119860593524904),(2017,72543998803600184572494024),(2018,6715299436706505596949),(2019,6715425574331791884309),(2020,59243416400319521383055493),(2021,14020088505352482988085),(2022,14905446628856040955950),(2023,756690507694350397),(2024,1080990369707925609),(2025,8855247886883912065045),(2026,810733705034899477),(2027,8412399899736201928725),(2028,76472823227379098217324640),(2029,1040457421158785193),(2030,52896740328292604724740232),(2032,10330320810210796642311),(2033,1121528813870104673),(2035,8855473066865884733464),(2036,17614096554156082120668585983861948447),(2037,5132016674573996467982646822371460),(2038,9335047910077265846336),(2039,981897982155915292),(2040,9445872502354264948909),(2041,77380587633858429484122274),(2042,8449626711988192723080),(2044,1040457422299537541),(2045,1022421581300023446),(2046,8855473069064907989020),(2047,9445872513899808006341),(2048,15975173132047370936345),(2049,1135044006637436992),(2051,126454038732824),(2052,8486403099393105141824),(2053,9150287705672744869909),(2054,11363757328497979400217),(2055,8523220019203456442530),(2056,1139536614974136489),(2057,138553901154425),(2058,1085494518957334694),(2059,9335020892328060952733),(2060,762601289780547599211818008582),(2061,1000352269977598010409617891360),(2062,16644489303),(2063,1085493418036633764),(2064,7342659925882862485639),(2065,9335174029560946065580),(2066,15436529751),(2067,1824032070549258244),(2068,37782510914131023553019924),(2069,8523413693230765883529),(2070,2292184663456931848695686485114912),(2071,15975272216736261414920),(2072,1531270603892400133),(2074,136353133355128),(2075,16711950552),(2076,623994323798635252136325742724),(2077,136354543009912),(2078,1008927826794610844),(2079,136905372786917),(2080,72846304045459243500118178),(2081,76473819441644812828483746),(2082,99136972125239727750717508),(2084,1261083213888143380),(2085,69521204585161854402232454),(2086,9150233644881338966041),(2087,1062975419631083653),(2088,65894242622850079749456006),(2089,837766848812695697),(2090,1535774206540029981),(2091,436895897461628957),(2093,140754200207561),(2094,12987016787981905371153),(2095,8302007721202883371144),(2096,1139543212379529384),(2097,77380587633858429014261917),(2098,1031439227391869092),(2099,136354542321694),(2100,118211326083205),(2101,1116998821802344535),(2102,508960088569397265),(2103,27808503967441503524167700),(2104,10330469432297236119572),(2105,26296350424615404213313556),(2107,1139529467276009619),(2108,1153060608331341983),(2109,11806425149670160703520),(2110,1139532216055480488),(2112,8523301086194899755143),(2114,136350113136736),(2115,9335137972723360481437),(2116,1589788262325731348),(2117,8486403077402872586264),(2119,102265185853586),(2120,139102986444957),(2122,1085494517682479270),(2123,8855464081656862548032),(2124,9187455929888497270838),(2125,851279296895164548),(2126,8264843959344669401113),(2127,9150287688079015387221),(2128,9150666049822886010953),(2129,1031448572972146821),(2130,1697925783357923348),(2131,1139537712271302818),(2132,8855464099249048592480),(2133,8523413677835724071074),(2134,1040457421494231173),(2135,8523413684433464918163),(2136,9150296695277598482455),(2137,981897982156275784),(2138,8449626720235536687237),(2140,76473081499814375541981341),(2142,2292174757820739162940198124306436),(2143,66498779238544706290983045),(2144,1040457422299799716),(2146,810742502202318983),(2147,75263897389754469116870839),(2148,972891882211803271),(2149,96717644530288697423372305),(2152,74961259836229473207877752),(2154,77380587633854580723564701),(2155,1031444175731146949),(2156,1085487370991116421),(2157,36573843402994766265679897),(2158,14647043593583743614985),(2159,8818331890087829471368),(2160,33853833920188962826453008),(2162,136352395354232),(2163,13134568226422340100169),(2164,139102583947432),(2165,9335034403677772824780),(2166,15101075609),(2167,136354878374008),(2168,6715326495144419672197),(2169,1062975420436652196),(2170,126456723087424),(2172,126458870571104),(2173,139104060407996),(2174,972894631259168916),(2175,1335320),(2176,8080646798916378140820),(2177,8855360501617366343785),(2178,1139528367697477686),(2179,31435650307131916048015368),(2180,1387177409069359124),(2183,990910679572979859),(2190,1139547611097391305),(2192,36573843402994766265679903),(2193,4464621025926817783839),(2194,125908377215139),(2196,19647258425753687946420244),(2197,4464621025926817783833),(2198,139104932782281),(2199,1135030266232430748),(2201,1121476580557750375),(2206,8154433770812566175880),(2207,75263639126318141287071912),(2208,9445854492903893090401),(2209,77380439902264459754111144),(2211,309519165702428384635390599200),(2212,9445818459157327061168),(2213,72846304058987637320040653),(2214,8449626716386238996613),(2221,34155733486830477711187985),(2223,65289669010057028514816135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cca2fac115150d 0xca462d45fb81ea 0x161232ec3150ca3 0x7146674661a1d2) (w 0x1de62c480f50d1f 0x25444ad896d1c16 0xc5432e911d17a2 0x14cc3a5859d0652)) (q (w 0x197619489588a67 0x7365468b990399 0x14ce194853312b1 0xcac29983291145) (w 0x1d2e81b895e8a67 0x197419482550652 0x2d1480642558a66 0x95436b8a528a67))) (q (q (w 0x11f623e88428f53 0x2bd23fcc6d51439 0x106422848438b4e 0x24ec5e783508833) (w 0x34c20c4c18904b2 0x1b4c52043518bae 0x216e18480b6908f 0x1ea44d1831112d1)) (q (w 0x21be07a8f1c8f53 0x1842440c85d157e 0x25421446118a76 0x51c315407f80fe) (w 0x2f8c7aa4147829e 0x1b545904429816e 0x233636a88b2914b 0x33ca3e6c0f50f99)))) (q (q (q (w 0x34ca477c65707b6 0x244e2a08b710b8a 0x285a421c54d1085 0x1b4c4fa493b8daa) (w 0xa1c3ec839e929f 0x3e241e38fa521ba 0x1f8c43a8a9102c6 0x2c4c6058a690f1e)) (q (w 0x2a7417787c30f96 0x26140ec83610812 0x2dc1948237131a 0x80c17a80350436) (w 0x37ec756865704f6 0x145c4c989971332 0x3842a98bd10a9e 0x5a445386e5110e))) (q (q (w 0x4740068f248a2f 0x156478d8035046e 0xca44c68beb1332 0x26540b488a70c0a) (w 0x109a3ecc0b70a2e 0x187415084af088e 0x93413d800d1516 0x181401a821b023a)) (q (w 0x111c857811c806b 0xd47568f1b006e 0x145c0b486050fb2 0xde1918950806b) (w 0x2ee201ac523006a 0x266417a80b717d6 0x265c2a385431e36 0x229c28b8995006a))))) (q (q (q (q (w 0x193a01ac60502d2 0x1814756861f07f6 0x1b9c3028f4e823b 0x47610d811c82d3) (w 0x9362128f751ae9 0x14f44cb803702e1 0x86213dc1690aae 0x169481e4447853e)) (q (w 0x2a7c85389251f72 0x9ec2f38917177a 0x410c4018dc48a2f 0xf6c49c47d996fa) (w 0x2e9c11b88cf1d5a 0x245c210869f0c62 0x229c4ca860502f2 0x25be0b491050a96))) (q (q (w 0x30144b8c52b1309 0x19e47dc82190686 0x5a430287150e22 0x13144b786e916fa) (w 0x44148a187d91346 0x264c48b827b0a2e 0x8642be88128433 0x245c8a187d91346)) (q (w 0x145c4c68fc703b2 0x5a4882854b114e 0x1b944c9827b132a 0x2c0210cc03702d2) (w 0x151c882427b9006 0x150c88245178aa6 0x145c10c89990a9e 0x7b41a2421982d2)))) (q (q (q (w 0x2d8c441857d119e 0x26341b08c471692 0xca401a80b71f8e 0x8644d389a30646) (w 0x153c4ca85592132 0x5a44cc855d114e 0xd163028f3712a2 0x2dc4b7cbeb1319)) (q (w 0x25ce19183291e06 0x25de1a28219134e 0x26524bccbeb114d 0x2c541e3497792ee) (w 0x3cb40788f7892f7 0x23c42278a4913b6 0x233c441827f03be 0x15f42c88581056a))) (q (q (w 0x13140d98ac912f6 0x7644cf88871346 0x269c4c680b706c2 0x1d9a4becf370cae) (w 0x268c26285db089e 0x10242578011207e 0xfec11b89851e4a 0xd44be861d0c3e)) (q (w 0xca44c681d90646 0x14f44538993132e 0x5a44bb85570aa6 0x5e43438219134e) (w 0xd64a88605068a 0x5210cc35514cd 0x155c451434596d6 0x10044ad49779df2)))))) (q (q (q (q (q (w 0x1814152895c8803 0x25fe75f86e692fb 0x3d6a4c1cbeb12b5 0x23b24c3c2e901ca) (w 0x1f0c5348a910bb6 0xd843048955130e 0x25fc27f89768f87 0x25de4bf85e7218e)) (q (w 0x25da4c3c31b1185 0xd2c00a49778632 0x181458d86ef177a 0x1f0c4b6434b81b6) (w 0x108c4be840904f2 0xd2c315803d1c06 0x5542b1811d04b6 0x36c05b831912ee))) (q (q (w 0x4764bf903f0bce 0x9e637784fb19ed 0x3ab433e83190435 0x9e400a83f11bf6) (w 0x18ac16f80db177a 0x40fc302811d0fde 0x13e439286d0823b 0x474152862b05be)) (q (w 0x47681f860502f2 0x18145f485270171 0x29545f58a0c84f3 0x25b40ec8bdc8697) (w 0x25fc10b82788847 0xffc6fd867d207e 0x76c4bd4527823a 0x261c43c8c9b06c2)))) (q (q (q (w 0x5e434381ad0846 0x2dc75682150cae 0x2e427e855701b6 0x8b41ff8dfb0cfa) (w 0x1423084270c62 0x119481f82170c0a 0x25fc08e80070a4e 0xffc756821512d2)) (q (w 0x14a211c11d207e 0x108c06380c1035e 0x109c318822d04de 0x3ab410a802d0a4e) (w 0x11842b083ff1f86 0x40fc1dc85e70c0a 0x13aa0d7c11d000a 0xd2c45f422d8952))) (q (q (w 0x25b45f5840084df 0x6bc5bf83191146 0x2dc08e903f0c0a 0x228a0d7c31b01b6) (w 0x16144ad80b717d6 0x157c2a990ad0a8e 0x36c4bf811d035e 0x6be2a38e4e823b)) (q (w 0x30bc33d82771ac9 0xc648748aaf04f2 0xd408e83470c0a 0x4740b88efc84ef) (w 0x9dc18d8ee501b6 0x254a08ec035023a 0xd418a811d0632 0x9de6148bb0823b))))) (q (q (q (q (w 0x66213cc54312bd 0xffc005434b8d9e 0x100613c874a87ff 0xd844684423823a) (w 0x1e24589900d05de 0x10a605b842902c6 0x3dca293cf9f145d 0x119411846ef895e)) (q (w 0x1bbc00680052072 0x153c3028629177a 0x2c81c46ef8ab2 0x25de65f8ef88f87) (w 0x25dc44282770851 0x63c247861f0406 0x24406b8e5d017e 0x2bc06e84fd000e))) (q (q (w 0x1c942fc85d50da2 0x1f0c2b085f70be6 0x18c470182ff0b8e 0x257c2a785590dde) (w 0x18145de862917d2 0xc5429384230e96 0xd406d80b7023a 0x2442ae895e8123)) (q (w 0x1c9a048c11d0e96 0x36c21180910636 0x15c467b4091806a 0x40fc04840dd8de6) (w 0x259a01ac0350632 0x19145bd40919892 0x9de1128da2823b 0x108e85f8a7f0471)))) (q (q (q (w 0x264c2af8fc714c1 0x3372214c65918f2 0x263227ec36103b2 0x229c4c984fd0652) (w 0x10a44ca832d0aa6 0x10a605b80351336 0x31cc69f82af073d 0x20c21cfc1d91492)) (q (w 0x3e922b0c0f101ca 0xe7c2b8c78914de 0x117c3ee856102ba 0x26341b081d913b6) (w 0x265c4c984c50652 0xcb429e8553114e 0x16242c0858d132a 0x221c19180b70852))) (q (q (w 0xd44cd8659133e 0xc644d18999134e 0x3b5c3fd8cbc873f 0x191403383e301e2) (w 0xf1c7d2891a87c7 0x20ac3f58a6f1f12 0x3e043eb8f7f106a 0x4bc09583e30ea2)) (q (w 0x265429e8997024a 0x267c4438beb03b2 0x263405b83610cb2 0x266c19688a70646) (w 0x269c4cc89a3006a 0x2da097c319073e 0x229c5f5839f8646 0x264c2a9855f132a))))))) (q (q (q (q (q (q (w 0x26344cc89a7025e 0x5c2097c3290632 0x1a9c05b44298646 0x10243b287fb0646) (w 0x131401a899b07be 0x1ba413b90628ac3 0x3f1c597857d0e5a 0x233c194898d03b2)) (q (w 0x266c1ef88a71272 0x158419184c5006a 0x10a44cb853d132a 0x145c4c9832d114e) (w 0x268c10b8999025e 0x1964378412f8632 0xf7c3118fa71f8e 0x26544cb91050c8a))) (q (q (w 0x153c2ae85432132 0xd44cd812f0bce 0x2662097c3191346 0x2abc18c89a712e6) (w 0x20dc4154517825e 0x13c428c85ef07b6 0x3da402a8d4e8abb 0x1a1c31988f11106)) (q (w 0x12141158a49188e 0x8e4070884d08c2 0x389428d84050922 0x3a94262842d0a32) (w 0x265c4cd8a81119e 0x5e4343884c880b 0x15f42ae84050d96 0x269c32c836109fa)))) (q (q (q (w 0x2dc194898d03b2 0xcb4453812f0646 0x266c3228517132a 0x26644d184c5006a) (w 0x1e445fd44058632 0x4bc55784048ac3 0x11640458882880b 0x2aba2f9c4b70996)) (q (w 0x234c7dc45f7825e 0x35f42ee823d0bae 0x292447845f98dce 0x146c20880e10bb6) (w 0x3cc4319845908ae 0x3a9411c822b00f2 0x15f42c888cf1c76 0x20722f9c5f31592))) (q (q (w 0x11940708a75089e 0xbbc1048f808c47 0x3b43c88c0b02ba 0x2b244678875198a) (w 0x146c2be85a31f96 0x267c443856b0c46 0xd844cd865903b2 0xfbc89e85188413)) (q (w 0x37aa104c2091f72 0x22c28c88830afa 0x19640ec82090892 0x25ea104c3611336) (w 0x1a1c25b8883056a 0x5e47dc8d831b0a 0x1b2c27a84f307ae 0x17cc20f84170412))))) (q (q (q (q (w 0x19641b085f9132e 0x10144c985f7134e 0x229c19181d9016e 0x266428b8995065a) (w 0x268c01a899b042e 0xc64194898d025e 0x3f1c5fe85088413 0x8240979036880b)) (q (w 0x38ec7528238825f 0x8e627086028413 0x228a224c12f12a1 0x138609784490636) (w 0x40da28bc12f12a5 0x31a44ad85f38a9e 0x4bc2248c0d12c2 0x2da2fbc4e1006a))) (q (q (w 0x11242fb85f9861e 0x235c06888d88bef 0x188e2e690e88c07 0x1bbe2fb8f9f025e) (w 0x21b4378c5cd12b9 0x4bc2fb8f9f0dde 0x13222fbc12f12d2 0x18048a044c9828e)) (q (w 0x1bbe09789688c03 0x1fea1eec40b07b9 0x56a205c3611956 0xf7409280e50f9e) (w 0x131432281d90816 0x13f42c083e306c2 0x1ad41698f7e82b7 0x29bc42888351f06)))) (q (q (q (w 0x7643c4878d0f22 0x43744ed880485a7 0x3dfa0acc0e502b2 0x7640ae8f8114f2) (w 0x3e821eec3e306c2 0xf743c482d31626 0x6cc2c0815b02b2 0x25b41b0865909fa)) (q (w 0x76432284c5013a 0x228c4a9895912ba 0xd44b2895512c2 0xc5418d86ef025e) (w 0x566224830f016e 0x168c7e08e8d1c41 0x21fc3b6803d0412 0x56e02f8955085a))) (q (q (w 0x1fa43ae8ad71efd 0x2d3c0ad8e2f00c2 0x3c407280ed1196 0x7644aa896501c2) (w 0x1865f5895b06c2 0x3dfc1e38f831889 0x302c56b87e310ea 0xd840ec87cb1626)) (q (w 0x1eec2b8816082b7 0x3e0c12542d39f02 0x20ac3c88a6f1dba 0xacc1698f7f106a) (w 0x7641e38f89055e 0x3e047bf42d386c2 0x1fa43c58ad702c2 0x3c403082d30fca)))))) (q (q (q (q (q (w 0x256c2a9815b2212 0x2744b68beb0cb2 0x228c4a9895d03b2 0xd44b2895512c2) (w 0xc5418d86ef025e 0x564224830f016e 0x5662ee8fc080c3 0x17f449287150b4a)) (q (w 0x4bc10b872d0dd2 0x145a0adc0610892 0x2562169c449062a 0x162c7c88cb51cfa) (w 0x4bc396895b1196 0xb4c03080b70dde 0x112418784e102b6 0x14646d08a8282b7))) (q (q (w 0x416c2ee907d1c4a 0x56c29e84f10e5a 0x56e030812f006a 0x2564169ca811195) (w 0x14642648af3020a 0x14f410b8d5f1c4a 0xc144ac43dd89e2 0x3f2c4398ad71776)) (q (w 0x19644ad83dd0afa 0x254c4b681d917d6 0x1bbc097803512c2 0x1384030830f016e) (w 0x186224831502b6 0x2b7a0adc589228d 0x151c55843058d96 0x257a1eec6e113e2)))) (q (q (q (w 0x18609785f700c2 0x4be4cc831912bd 0xf8e79b86911919 0x3d44b08eaf12b1) (w 0x43a44a98f9f06c2 0x2dc76880351df2 0x1840978749061e 0x365201ac319062a)) (q (w 0x4bc01a80610ab2 0xc6c451812f0b9a 0xd8440e40358632 0x23c42278f9f0386) (w 0x150c2ea8997220a 0x3f1c5d7898d1b2a 0x3b444ca80b702aa 0xd409780610e92))) (q (q (w 0x11261c181968817 0xde01a80370815 0xdc205c819114d 0x12dc7534035806a) (w 0x1fa432b8ad70bde 0x3f8c1c88f891ab6 0x102c0ec80610e6a 0xc8c05b8361006a)) (q (w 0xde5d7898d12a2 0x441443685570851 0x269c0308e290a46 0x175c4cb4429806e) (w 0x8ec41c444f8852 0x14ac3198fb90477 0x265c4a886910bba 0x269c71484290e82))))) (q (q (q (q (w 0xde2278061006e 0xda11dc23b0c65 0xdc83084298632 0x16e4505444f80c2) (w 0x113c4b644e18b4a 0x5c44f7444f8852 0x10a44ae451793fe 0x14f44c189528ae3)) (q (w 0x1b9c21480350ae2 0xc3c05b844f062a 0xc6c21488a3006e 0xecc7f1444f806e) (w 0x15c601b803500c2 0xdc18d84291145 0x10a42b888ec8bef 0x102425b87668853))) (q (q (w 0x3f8c5958601178e 0x4ac03080370d22 0x17dc21481c5089e 0x389201acaf7006a) (w 0x108431940379f7a 0xc3c21f44298d26 0x18439a8034887f 0x111a030c6dd006b)) (q (w 0x48c7a64447800e 0xf147188163072e 0xd541ae87eb0f22 0x221c358897b10aa) (w 0x113e0ec84c505f2 0x15c616d810705ed 0x5ac0f4806f07ad 0x13c429e85188bef)))) (q (q (q (w 0xb3c1db86848bfb 0x2c7de87f48c03 0x16441b384448d0b 0x1a4e15a8aba888b) (w 0x18cc377c41108b1 0x3b9445946f388ae 0x357a393c8b102e2 0x1f8c0708a6f16b6)) (q (w 0xd840e583c316c2 0xd42f0889d0732 0x178444e47659162 0x30cc3b288b28f87) (w 0xc8c05b832d0e4e 0x1c9e03086e115c2 0x22c439385f31169 0x1845094727865a))) (q (q (w 0x1b7419688b28ecb 0x9dc5cb47d7806a 0x1ba455787150a56 0x162c44d82778e5a) (w 0x15f439385891186 0x1f5c63587d721fe 0x1fd62e687d68fbb 0x1fac1e185e116d9)) (q (w 0xd843fa88b510ea 0x1bf43eb8323016e 0xc8c05b87dd06c2 0x22742f087d68feb) (w 0x1fd601a87f50732 0x1fee37682e119ed 0x301412c90df0c5d 0x20c62a1892c9033)))))))) (q (q (q (q (q (q (q (w 0x226c58b8f910be1 0x9dc2ee8f2e909b 0x44b445784c5109a 0xc8c05b90ff0e4e) (w 0x230c41888b50fba 0x22f2393c7d70fea 0x177429585d70476 0x22fc3a08e290d22)) (q (w 0x1f5c3fa88c30e4e 0x1c9e3708ae1065a 0x317401a47d792be 0x1fd639388a28fbb) (w 0x1c9c01a86dd0de1 0x14941e947d78fae 0x357c2fe8e250202 0x1c9c4a9483189e2))) (q (q (w 0x21563938968909b 0x1c9c451832b1099 0x22162799100909b 0x325248dcc6f1d59) (w 0x3c8c31449399912 0x1f724b9c03505f2 0x1c9c47649778e4e 0x25f42f0897692fb)) (q (w 0x1fd42a5897e92fb 0x28124c1c9770fae 0x31f42be85891062 0x1fd42a589830dfa) (w 0xd841e187e314de 0xe644bb90ff016e 0x21344be81cb006a 0x1c9c45183250fae)))) (q (q (q (w 0x1fd619287f492fb 0xbe42a38305009d 0x25f44b4404f806a 0x44fc6ca43058e4e) (w 0xee4393803505f2 0x1fd41828977109a 0x152c5578c32860b 0x2abc2c247f5860a)) (q (w 0x19e47ff4977860a 0x1cb41928feb1f62 0x25cc2c280050dd2 0x18144bb855f0aae) (w 0x28124b9c3050e4e 0x28ec50a80d110da 0xc1439387f512e6 0xb6406e88bc8feb))) (q (q (w 0x2e047f98259124a 0x1cb434e832f1e26 0x18147078bbd0dd2 0xbe43fa88b71186) (w 0x43fc3eb8727006a 0x376182884d0772 0x25b2330c5570cc1 0x2a523fac3050e4e)) (q (w 0x195c00588bd8b72 0x37430985d70bba 0x4fc09b80cb12e7 0x1f8c531884d0fea) (w 0xddc1178b3e92ef 0x1b2c4928b970712 0x175c2128d750022 0x195c7048958845f))))) (q (q (q (q (w 0x32c00a85b9152a 0x1f5c2eb85dd045e 0x1fd4393884d21fe 0x25dc4b987e710a2) (w 0x72c1e287e314c6 0xd442687d70732 0x16e453e43778fea 0x1c9c1bb88ec8713)) (q (w 0x15f40218c2286ef 0x201c00c8b5500d6 0x17c0b5813f026e 0x3f343b88b7903ca) (w 0x72c262896506a6 0x2ddc822816a8033 0x641e187e512ee 0xc941cc81cb016e))) (q (q (w 0x7944ac895b11da 0xddc0d682af056a 0xd4393884d0fae 0xf7c4ad401981ba) (w 0x1c9c06e837792b2 0x19144ac40198032 0x25a406e87270032 0x663fa8e290e4e)) (q (w 0x21563fa8e2910a9 0x256a00cc5e10031 0x215406e87271596 0x256442687d70032) (w 0x17746aa40198e4e 0x31d44188e630b42 0x37430490ff0032 0x8bc06540198fea)))) (q (q (q (w 0x213487f80ff0212 0x232a065c5dd02ca 0x1b840658aad16ba 0x131442687d70e4e) (w 0x1fd4393895912b6 0x32e3eb88550032 0x43c08085250c55 0x38a400c80cb09e2)) (q (w 0x21b44ae40198fea 0x1fd4393801921d2 0x32e2db88d88033 0x1c9c00c854b0cc1) (w 0x6639388a3060a 0x25b400c872d20b5 0x1fd206ec3050e4e 0x151c2bc410f955e))) (q (q (w 0x3743fa810f0abe 0xc8c3ee40198032 0x361a087c0b701bb 0x234c7e041658d92) (w 0x58402f85dd0bae 0x7646b688350f22 0x644a9896d12b6 0x13c08f8aaf063e)) (q (w 0xc8c08784010646 0x4c46cb422f816e 0x133c7709050860b 0x3d3c373455f89b2) (w 0x115a330c6cb0af3 0x24da364c41f1912 0x2bdc1ea47278016 0x1fd620d80dc8faf)))))) (q (q (q (q (q (w 0xc8c4ae856f05ad 0x25b216bcd8907de 0x1b7416b48319f9e 0x29346be42d7806a) (w 0xc8c6ca862b12ba 0x6ba426ca890dce 0x1342b786330dde 0x2574403804f149a)) (q (w 0x19840308a890646 0x2dc11782d70fea 0x13402b86f2809f 0x2574278884c80af) (w 0x13c887832300c2 0x2f52027c0b7045e 0x443c6898cd509e2 0x33542788c5c835f))) (q (q (w 0xa82117c323006a 0xbe40d7822f07b2 0x6be8878323006a 0x25644b082d312d1) (w 0x8be4af895312da 0x6bc06e84f11d01 0x109462e40dd8dce 0xd419180dd035e)) (q (w 0x6be212863281bb 0x37605b804f01b9 0x3a12169c83112a5 0x25742ee82d78022) (w 0x8bc43685a10b66 0xc8c18f9037128e 0x143c1788cf6845f 0x1c0c3858dfb0c3e)))) (q (q (q (w 0x178462e42f18c0a 0x232c222839911da 0x254c4ac896d12d2 0x8bc37382f112be) (w 0xc8c00c831f206e 0x13c06e8d95006a 0x2ef486b422f816e 0x43c2178c60516fe)) (q (w 0x13c47308d4b0bbe 0xbc44a382d70fba 0x45c2d185b51b2a 0xbe406e822f0b6e) (w 0xc8c00c8155006a 0x25a206ec04f016e 0x256c4b0896d11d6 0x5416b422f92b2))) (q (q (w 0x8e60f6823885af 0x1d2a178c58919f5 0x13c06e8169045e 0x365455780b70646) (w 0x3760948eca809f 0x13a117c6051235 0x9e605b832304f2 0x285218fcc071b51)) (q (w 0x9e4087444580c2 0x9e61c883e2821f 0xbc21f1cea9112d 0x3f02178c2f9110e) (w 0x17741c38be7124a 0x256c178896d0e5a 0x25744b289690a7a 0x64087804f016e))))) (q (q (q (q (w 0x254c030850f806a 0x19860878fe30b3a 0x5e41ec822b035d 0x2dc1918660835f) (w 0x148c28789528cc3 0x179c02781550ac6 0x641cf842d021e 0x14f462e450f8b3a)) (q (w 0xd41cf804f0a1e 0x4a41558af08a1f 0x3f04476821f1072 0x175c2ee85e11a4a) (w 0x76436e895d0a56 0x19841c8804f12a6 0xd42ce8019073e 0x143c08786910e6a))) (q (q (w 0x198600887268a1f 0x40fc4b08bb31975 0x162c00c859d1862 0x256c087850f1196) (w 0x1bbe02787dd0a7a 0x142c4b083db0871 0x2afc42881631c3a 0x20d4415882f0f22)) (q (w 0x1bbc4b484c51776 0x43c2c5859d1862 0x6428788cb01de 0x13c3ee853d12b6) (w 0x37fc4ae410f873e 0x13e087804f0873 0x43e4fd85471439 0x143e2c2854713fd)))) (q (q (q (w 0x2dc1918061009d 0x154c29e89ee809f 0x27b42a38a008647 0x27421c459d8646) (w 0x640aa804f05ca 0x1bce2b782d68ddf 0x1ba439689250e2a 0x1c2e7c885ea8e07)) (q (w 0x1c0c5cb86030b16 0x2514027869d0d36 0x1c9e00c81d90c4e 0xd4c3818c9d2045) (w 0x383c62883911e02 0xbe44d881d90e4e 0x13c172809d006a 0x1a8c396801902aa))) (q (q (w 0x323c1a98f008e4f 0x6417c85e10e06 0x7642ee8035009e 0xca43938547135a) (w 0x167419186a30dde 0x55402782e5013a 0x8ec85946ef8032 0x151c2ee852b0bae)) (q (w 0x354211dc6910e5a 0x2a9c77386c30896 0x178c47e444b8dd2 0x15f42b78ccf21d6) (w 0x26c479381d90896 0x3f8c197823b0a2e 0x1bbc12a810f0d22 0xc8c37a803505f2))))))) (q (q (q (q (q (q (w 0xb9404e859d01ea 0x2514027801902aa 0x284a087c72d0c4e 0x27437a85170ab2) (w 0x640aa804f05ca 0x8ec2a183dc8477 0x3faa087c6f5021e 0x274572423b888e)) (q (w 0x640aa804f05ca 0xa14148902c8647 0x153c7b68a008523 0x27450a810f1426) (w 0x640aa804f05ca 0x178c50d43dd957e 0x2872223c5a10b66 0x111c7738fe31c7a))) (q (q (w 0x2c4c3c787e316a6 0xc1417490790f96 0x255c1af8123025a 0xbe44438e4b11b2) (w 0x2864497810f006a 0x284c0ec86e90e5a 0x27419189b10a9e 0x640aa804f05ca)) (q (w 0xcbc2568bb4888f 0x24fc14b829d1a4a 0x248c34e85e518a2 0x111c46485b721aa) (w 0x10b401a82f90a9e 0xb9404e892f021e 0x1cb400c8155009e 0x41c214bc3230dd2)))) (q (q (q (w 0x1e242ea88fd060a 0x158c07a85e707ba 0xc8c4d882971402 0x274087842d006a) (w 0x640aa804f05ca 0x2a5433c83be852f 0x158c02782e5013a 0x43c216801902aa)) (q (w 0x17441d4429d852e 0xb9404e8563053a 0x10b400c8155009e 0x4314119429d821e) (w 0x12bc34f8985046e 0x3ab450d867b0467 0x144c2d085b31bf6 0x284c707803505f2))) (q (q (w 0xb9404e829d0a9e 0xa5c00c8155009e 0xd417c8232860b 0x32b2119c04f05ca) (w 0xc8e30280051ff2 0x1c0c33c83430805 0x18147f88259152a 0x13cc3758cf68753)) (q (w 0x15ec33c8a1a87bb 0xea4129829f07ba 0x86c11b8f25001a 0xbe47f882330646) (w 0xb9404e892f006a 0x181400c8155009e 0x383c087842d0dca 0xa5c2a78a13144e))))) (q (q (q (q (w 0x13c172809d053a 0x86e182801902aa 0x1fec1e9822b12b9 0x12bc34f898504b2) (w 0x153c5098e0f125e 0x55402782e5013a 0x18146178b430032 0xa5c10d8ead0a1a)) (q (w 0x2744ae4233853a 0x640aa804f05ca 0xc161a1870284a7 0xc14602902b1031) (w 0x8cc50d83dd04a6 0x289c10d822f185e 0x181414e854f1426 0xb9404e892f052e))) (q (q (w 0x10b400c8155009e 0x16e416b421b821e 0x2df485542338b4a 0x9ea129c3470c0a) (w 0x43c21687410fb2 0x9ee1a3821b0a7a 0x2a5211dc23b05ad 0x8ec33c8dfb091a)) (q (w 0xb9401a82f904a6 0x14f4087842d009e 0x8ee13d86050436 0x3b5433c85d705ad) (w 0x93c302804f05ca 0x94e2eb821a849f 0x8541e984f90ff5 0xb5c33c822f1bf6)))) (q (q (q (w 0x8ec12784d704a6 0x2ef413d83470436 0x93e194895a8477 0x19c6318b9916e5) (w 0x1c547ec88da84a7 0x1cb41a9835f124a 0xca44d98b1d0dd2 0x150c0878a2312be)) (q (w 0x3d410d85dd0476 0x231213dc04f0032 0x15f42f088ed04ee 0x2cc40948e351c3a) (w 0x299c3c487cb1c62 0x189c4a2821b1ed6 0xd4027827b01ea 0xa5e08783df0032))) (q (q (w 0x241c2d28f971e6d 0x178410d85dd118a 0x2afc094882b196a 0x1c542be8e1d0ec6) (w 0xa5c1a9835f124a 0x1cb4374803503b2 0x13c00c80f50436 0xa5e08783df04f6)) (q (w 0x86c29e85432079 0x1cb43748715124a 0x3fb43908232853b 0x189c4a28715053a) (w 0x86c39685dd0dd2 0x15f413b429d852e 0x2cc471a8e1d11a2 0x429c53389530f96)))))) (q (q (q (q (q (w 0xf7c14b829d06a6 0x189c4a2821b021e 0x9ec027801901ea 0x299c094894a852f) (w 0x26d42f083531202 0x3d43748a9f0e2a 0x258416789c4853b 0x2dbc65a8893146e)) (q (w 0x26d43e5878f15ae 0xd4c853870f14ce 0x2022182c57d01ea 0xa7418289250bae) (w 0xd4027827b052e 0x251411d810f0032 0x86c39685dd0c4e 0x255c0948bd2821f))) (q (q (w 0x235c4ad8329135e 0x177400c803509c2 0x14f408785431406 0x256a11dc04f0436) (w 0x4a44ab88d704ee 0x8ec54f89af17a6 0x14f44a2810f1406 0x13c313821b0a86)) (q (w 0x94a087c019006a 0x43c373421b81e2 0xd545b0410f8e5a 0x16842d982d68477) (w 0x85c2ee8a9f04a7 0x9ee170834484ef 0x1f1c5464297a082 0x285446c8bbf0cb2)))) (q (q (q (w 0xb945108a1d1362 0x414442429d80c2 0xc8e5f58a00860b 0x642c280611362) (w 0xd4551810f009e 0x2fac32889b0868b 0x13c17c8a131402 0x43c2c28019006a)) (q (w 0xd417c8650868f 0xd1e03083468753 0x282a1eec5d71451 0x412422b44038bae) (w 0x141441a83db0f22 0x175c7dd44478bd2 0x3d422385890897 0x12dc25383dd0806))) (q (q (w 0x106c56f8407023e 0x43c00c804f068e 0x100e2bc86cb02d2 0x101e2ee85d71f2d) (w 0x1c7c197822b0c65 0x55401a82f90e72 0x1b9c02782e50032 0x168c14e4447883e)) (q (w 0x43c00c804f0afa 0x6414e804e8a0b 0x164446c429d821e 0xc143b2829d00c2) (w 0x141428c8e2507a6 0x3e5c2238d950e72 0x1b2c3738403080e 0x8060b485790402))))) (q (q (q (q (w 0xc162bc84070751 0x18cc11e84a708b1 0xbe4182832f0d36 0xd402782e502aa) (w 0x80610084170032 0x101c10080611441 0x35ea100c10f0af2 0xc1620d88d3047a)) (q (w 0x43c10086e70b0a 0x2b4c11e88d28753 0xbe41d4832e87a7 0xb9400c8155006a) (w 0x121c70943a9809e 0x25b2201c3ef0bfa 0xea4203c329021e 0x399406a871a8753))) (q (q (w 0x21431887d709ea 0x1b240bc86e7047a 0xca41e9834507de 0x19644bd40d58402) (w 0x28740ec8361056a 0x137403089b1111e 0x35422d84b709b6 0x1a1c1e9834507de)) (q (w 0x80400c804f02f2 0xa7206ac3a90652 0x1a0c2be85b51b2a 0x5a41f7840302f3) (w 0xd1a11ec3290402 0x804365823d060a 0x354222423d8dce 0x8040b4823d07a6)))) (q (q (q (w 0x8041e980351546 0x1b9c182820081ab 0xd1c1f78178847b 0x3543658329047a) (w 0x1f7406ac20102d2 0x5a439c8e7c82d3 0xb9401a82f9065e 0x640aa80d5009e)) (q (w 0x3a842ea88fc81ab 0x5a65338b130fc6 0xb5a06ad03701a9 0x1634331417989b2) (w 0x284c61f8a008403 0x151c2a985590032 0x10b408780d50a1e 0x35601a86dd009e))) (q (q (w 0x8f600c8b4b009d 0x58c28584370be1 0x643c78b3115ae 0xa7608780d513fe) (w 0x1f2c7b084071381 0x8f4508858b053a 0x64076810f03a2 0x2d8c027429d809e)) (q (w 0x4a42e788fa860b 0x256c19489af15d2 0x3b41828a031402 0x149c54687cb0f1e) (w 0xd4027810f053a 0x29644d9429d8032 0x1b9c2f0873911fe 0x2a3458987e306d6))))))))) (q (q (q (q (q (q (q (q (w 0xd4027810f0a4e 0xc1681b8a130032 0xc142a7853d1425 0x8f4510429d853a) (w 0x25fa182c29d021e 0x4a467f43458a7a 0xca44e08957068f 0x8f4027803512da)) (q (w 0xa741828019021e 0x352c08281ae847b 0x6be278853d01aa 0xdc73085df02a1) (w 0xd417c8007000a 0x13c429e801902aa 0x6bc38f86e6800f 0x1c29e810f12da))) (q (q (w 0xb8438d4037868a 0x175c34d83fe82a3 0xc7a14ec2151d5a 0x7642f0890b0252) (w 0x43c06a89ff006a 0x400c027801901ea 0x28440878a3b12da 0x113a182c037021e)) (q (w 0x221c3cc84d5055e 0xc7e1ae835505f2 0x43c00c83470069 0x15fc6cd831e868b) (w 0x20d45338cb51e7a 0x5743c487911626 0x76481f8a55068a 0x383c34384071382)))) (q (q (q (w 0x284407a83050c12 0x27fc52788e7006e 0x43c00c8035009e 0x2fac60c403781aa) (w 0x33a2182c04f0032 0x714182431fa112 0x26b426280f5063e 0x354027801917d6)) (q (w 0xc140948c18860b 0x13c00c8beb006a 0xc1479b89bc860b 0x13c00c8beb0c0a) (w 0x221c0ce8c18860b 0x20ac3c889b905f2 0x26b470e881b157e 0x162407a80d517d6))) (q (q (w 0x26d402780350032 0x13c00c8beb060a 0x1c7c5e84305806e 0x6be0038953035e) (w 0x36475285b51375 0x32a419784d71046 0x14f400381af0c0a 0xd417c89af11a2)) (q (w 0x13c172801902aa 0x16d400a41af860a 0x18aa1a2c0d91d4a 0x17f21a2c3450d22) (w 0x435c7f7857b0926 0x32a41a2801701b2 0x135c302853d1ff2 0x1c6c17090aa802f))))) (q (q (q (q (w 0x181435b90390cfa 0x8440a8825881b3 0x203427c80d90c3e 0x1a7449584d701aa) (w 0x1b9c14e810f0c0a 0x1eb425a80c081b3 0x2b2415a857d111a 0x3aec262897b04ea)) (q (w 0x179c506822d0c9e 0x54632b89ed0d0e 0x1b940a882791ab5 0x187c5f6802f0cae) (w 0x85478d8ead045e 0x13c1b081d9021e 0x6406a8e0f0c0a 0x3efc337829682a3))) (q (q (w 0x12d2116c60511c2 0x223406380c103be 0x122415582b50482 0x7dc262897b045e) (w 0x195c1168a0d2072 0x181400c81d9021e 0x27b44958e0f0d0e 0x8b626b880d01aa)) (q (w 0x8b430f823712e1 0x5c46b80d902a2 0x6bc1b0830509ae 0x383c3028037009e) (w 0xb940aa82f9065e 0x8f400c8035009e 0x54663682e681b3 0x39486e422d86c2)))) (q (q (q (w 0x1e44718827982c2 0x1ed40148c7d10ea 0x283432c822d040e 0xe441c983971fc6) (w 0x86c1b082f9110e 0x35450489ed03b2 0xa5e01a8019009e 0x1d74014804705f9)) (q (w 0x16046cd845f100a 0xbe444382010dfa 0x3544f6821b1412 0x7641b08b6101ca) (w 0x29bc3f08a6b006a 0x2b5c3f2878b0fc6 0x13c00c8f890fd2 0x241a100ca05052e))) (q (q (w 0xa5e29e8d950bc2 0x196427e857d0ab9 0x14f402781d90c8a 0x240214ec4c50032) (w 0x178464742e18bc2 0xe6414b82e1053a 0xdc06a803505f2 0x352c0038350852f)) (q (w 0x13c414b8b6101c2 0xd8406c82010a7a 0x6418281af03b2 0xdc2f380d5021e) (w 0x1b9a06cc04f047a 0x1d8a0d7c53d0e72 0x17844768129038a 0x3d42c483df0652)))))) (q (q (q (q (q (w 0x6401b8035009e 0x19740d7824f181e 0x71418f420181aa 0x178426288ed0252) (w 0xdc01a832912d2 0x93c027801901ea 0x8043028f37035e 0x8f406a80d90cba)) (q (w 0x1734194895e806f 0x27c47ce801881b3 0x13c1b08a2301aa 0x44a20d7c10f0a4e) (w 0x178407088ff0386 0x14f427880071a96 0x26cc1b081af1406 0x6401a85cd11b6))) (q (q (w 0x13c087852701aa 0x9341a241af81b2 0x14f42788007002e 0x1e302803505f2) (w 0x2c4c3f18ea11825 0x18a40038a0314ce 0x181400c8035177a 0x26cc1b088db035e)) (q (w 0x43c293804f01b2 0x1e11e80370dbe 0xd840b4401795ca 0x13c01a810f1442) (w 0x5c4d88a010032 0x3dba00bc5f3000e 0xd846ad8adb0cae 0x195c1018150806f)))) (q (q (q (w 0x176c50d857b045e 0x181401b839911fa 0x2fac500836103b2 0x288400b8a13177a) (w 0x64027810f000e 0xde0038c01006a 0x129c27683290c01 0xbe42f28bd712ba)) (q (w 0xdc06a810f006a 0x5c5098fe30d22 0x3e5a06cc735000e 0x178c1d6832f1cd2) (w 0x1cd406c85db074e 0xbe479b86911fc6 0xb9400c8155006a 0x5c509892f009e))) (q (q (w 0x76460040d9800e 0x1c00c80171426 0x1ed486e8160802f 0xe4c17d80e50f22) (w 0x319c1038875072e 0xd841168c651ab6 0x5c4ae83291362 0x285406c8a1d0cb2)) (q (w 0x27bc5108a19006e 0x13c17c8887000e 0x3540878019006a 0x5e02387ae800f) (w 0xea003c061000d 0x1b6c50b401980fa 0x1b7400385cd006b 0xee36d8a06806f))))) (q (q (q (q (w 0xdc2e69025132d 0x229a01bc319000e 0x18dc6e6404f8db6 0x3562d58ea480c3) (w 0x157a06cc20317c9 0x166c70b845b09ea 0x1c6e3410f87ea 0x23b40e1895282a3)) (q (w 0x3f042d7823882d3 0x6be2a185cb0b8a 0x70c4af8d2f12a5 0xc6c6db4201838a) (w 0x1c52117c8a3045b 0x1c6ec4239a0fa 0x9361bc80b6847b 0x2542127c5d71f81))) (q (q (w 0x1c644b6423d847a 0xd4c2be86570dee 0x298c7b5850b21ce 0xa5e07a863b157e) (w 0x3d9214ec3151b6d 0xa744b142e19b72 0x37b438c429d800e 0x3c7217dc57d0b16)) (q (w 0x42242f84305957e 0x121c20e915e862b 0x13c469885191322 0x381c1e5431f87de) (w 0x1abc35682ab0996 0xd160868b4e865f 0xd1e2da853b189d 0x36fa1bcc29d1bd1)))) (q (q (q (w 0x3a3c41443a7853a 0x159c1288de68753 0xee40e28ac4875b 0x1a6437d86be87a7) (w 0x232c135835306fa 0xb4439e890f0b22 0x2c7c1bf823884d7 0x256c135896d0dd2)) (q (w 0x1cf418988a3033a 0x37442f78969096e 0x2554774887f07a6 0x219c3c883a312ca) (w 0x219456b885d14de 0x243c4a883ad0dc6 0x9ae14e896b12b2 0xa744b585e11b79))) (q (q (w 0xf4e2f0895c85a3 0x9ae13582d111d9 0x8e4339824f21d1 0x1ccc487837f0e32) (w 0x214419742398dd2 0xe046e986e310c6 0xbec46586570cf2 0x3f04749895b0b16)) (q (w 0x1ccc14e896b0bae 0x1a1c11c8dbd12d2 0xa744b58b1f1baa 0x34ca17dc57d0746) (w 0x2dc41a3832f8bae 0x14ec69d8e3b100e 0xe9c4ae837f89e2 0x16442c488cb12b6))))))) (q (q (q (q (q (q (w 0x15f413582fb12da 0xdfa135c951121e 0x71460b42fb921e 0x33cc604437f81ea) (w 0x9446058dd32206 0x1b4c78e89631036 0xa744b5890f0dc6 0x175c0ac43a781ea)) (q (w 0x195c44083a70807 0xc4c45180f514c2 0xbec4ad8309016e 0xe9e1dc8ac48613) (w 0xc26135830912a1 0x5621bfc37f10b5 0x256c203c5b50b46 0x178447683a706fe))) (q (q (w 0xc2613589510612 0x1b8c4328ad71cd9 0xee4562829d12d6 0x243c4a883ad04d6) (w 0x382c14e896b0612 0xe9c10085ea8613 0x374c371886515ae 0x23b47e08b191bea)) (q (w 0x2c7c16883810bae 0xc244b687330dd2 0x9ac4a8829d12d6 0x340476780b68403) (w 0x1ccc2d9849312b6 0x3922135c2d111da 0x25a4767895b1d26 0x9ac5548239016e)))) (q (q (q (w 0x175c4768fc1037e 0xa744b58b1f05a2 0x228c5a5885a8473 0x232c11c896d0626) (w 0x8066de89510402 0x8e673284330ad1 0xa744b583790401 0x9ae2e68dbc8403)) (q (w 0x257c14e82d192d6 0x17344af42018402 0x232c4258c348613 0xdfe29d8dbc86f3) (w 0xeb66f388e11c09 0x3a3c0ae8d070469 0x8d6033806321ba 0x58c0b080251d1d))) (q (q (w 0x28fc3bb82350882 0x7643d9845f100a 0x219c3d087910fd6 0x13fc432880108ee) (w 0x37444b4423582fe 0x177457e824e8867 0x33142658772886f 0x258c003896a8883)) (q (w 0x111e2ac8dbe888b 0x39947a989ab100d 0x1347a8444f89e2 0x37f41f7844f0a32) (w 0x13c429d85dd1f82 0x133405b444f8bae 0x11de08b80b688b3 0x254c37a82d306c2))))) (q (q (q (q (w 0x13360a886f0894f 0x135e34c8e430e55 0x1c4b18beb045d 0x8be4ad829d12a6) (w 0x13660ec882b1ad9 0x29c40a582851b59 0x43743f587d30562 0x4a466580dd106a)) (q (w 0x25542f088ed033a 0x29bc0ec858912ca 0x20d46b6414b89b2 0xc3c4a8814b0f22) (w 0x2dc19288a303b2 0x256c7138959045e 0x1cd45e8829d12a6 0x162421f414b92da))) (q (q (w 0x1c4b18db7053a 0x2eaa117c96d12b6 0xc6c4a842b18732 0x16240e58baa864b) (w 0x10fe14e89530732 0x254c21f83610ec1 0xc94451896d053a 0x8bc70588a312b6)) (q (w 0xa042628adc845f 0xc7c2c881d312b2 0x254c57f810d1196 0x52c4b484650bce) (w 0x399425380e109fe 0x8bc14e853d09e2 0x315c4ac431f92da 0x10fe14e895303b2)))) (q (q (q (w 0xfbc2fe85b514a1 0x399425380e1087e 0x10fe14e853d09e2 0xc3c4a88ea11c15) (w 0x113a187c29d12a6 0x2b5c5dd8959083a 0x232c2c8830f0fd2 0x10fc05b81171c02)) (q (w 0x129c18f88a303b2 0x8bc29e84f11cca 0x254c4b6814b12d2 0x1c4b18dc9053a) (w 0x8be86e8c628297 0x3b4629882b1875 0x42e08580b6861f 0x52c0a8840312b9))) (q (q (w 0x52e0a58402863f 0x100e261865f1591 0x8b6003822d12c5 0x3f0221fc4c51839) (w 0xb6c05b44a78bbe 0x130e2c08bc885b7 0x97208bc1170891 0x281a224c1cf01da)) (q (w 0xbd412144d98da6 0x13e66188ec489db 0x4b4091801b0eb1 0x38f40ae8163030e) (w 0x73c3f587910f36 0xcfc0cd824a8037 0x31dc1e18ae9055e 0x1e443f5893d0036)))))) (q (q (q (q (q (w 0xd9c0e7879b030a 0x399c3cd81868037 0xb9414f412d8b2a 0x44608880b68337) (w 0x46a14fc2f7016d 0x44c05b411b85ca 0x40e08180b68227 0x2da083c107016d)) (q (w 0xbd405b41198232 0xbde19080b685eb 0x2da190ca85016d 0xb6405b430b8616) (w 0xdce1b980b685b3 0x2da1bac375016d 0xb9419b42138426 0xcce1728332866f))) (q (q (w 0x872198c2e50661 0xe1c05b421d85ca 0xe161c280b6870f 0x2da27ecb09016d) (w 0x322c05b43838706 0x14365c080b68a0b 0x2da06fc0df016d 0xcd405b450f9a52)) (q (w 0x144e67580b6866b 0x2da293ca89016d 0x33bc05b455d9552 0x159e1728e5c8ac7) (w 0x2da2b4cd81016d 0x356405b45799afe 0x17961728f5c8b57 0x2da2f4c2e51fa9)))) (q (q (q (w 0x332405b45f39fb6 0x18a61728fd28c03 0x2da328cfb7016d 0xb9404e465da146) (w 0x198e1728940813b 0x10ba1c5c2e50715 0xb94241442f85ca 0x19f61728e5a8907)) (q (w 0x31520b8c2e502e1 0xb9484d468385ca 0x1ade6c480b68d3f 0x17fa06dc0db016d) (w 0xb9416045ff85ca 0x1b0e17287128583 0x2da181c2e50605 0x144405b43498692))) (q (q (w 0x1b7e17287be8a23 0x2da13fc2e504fd 0xb9448c46e5a02e 0x101617284048dd7) (w 0x2bb22b8c571016d 0xb9428b46ef85ca 0xfde1fb80b685cb 0x2da08bc117016d)) (q (w 0x1c50340b789da 0x181479f44ed941e 0x5240a188488a2f 0x168c2da82d68287) (w 0x30242c480d88293 0x1c01a40d981ea 0x18bc41c8f96806b 0x230401b88a28df7))))) (q (q (q (q (w 0x1c6e01b86228e27 0x1c860398eb113cd 0x287a393c6cb16fd 0x2c423347359a7a) (w 0x1d76421903a8e73 0x210c2e385d105ad 0x5e626781788ecb 0x23b44ae88f712b5)) (q (w 0x17340b486f505a6 0x5a601b85f90baa 0x133e1c189f90c01 0x7543b9c2b517b9) (w 0xb641b9829e8f5b 0x1efe64c89be86e7 0x81e1b48207107d 0x4342201c58d0805))) (q (q (w 0xac1ea47c79c76 0x13d42af84510dbe 0x385c1fa810f1d46 0x414231410f8b36) (w 0x36346fe455f9c76 0x1f663d489bc8faf 0x55c3a98eef1009 0x173c510415781e2)) (q (w 0x3e9a2e7ca2f1216 0x1b5c56247dd81a2 0x26d424f89bc8feb 0x1c4df86470c92) (w 0x1fee20d8b28893f 0x2692404c6d71319 0xfc461c480da1ca 0x152409f816a9047)))) (q (q (q (w 0x3fc231482980ee 0xc404f48318212 0xd7c0658a208063 0x11fc333409f86c2) (w 0x32e1b086fd18ca 0x116a23fc2130c49 0xd450f4667a1b2 0x21261b08b86907f)) (q (w 0x213662882710d75 0x16245fa8b831aed 0x216e1ed8fc890ab 0x22b2440cae5143d) (w 0x44942aa889f08aa 0x225e04f89b09127 0x314a456c4870b81 0x160c0d448c986d6))) (q (q (w 0x122425286608353 0x15541fa861d08ae 0x449422a84f30d96 0x1bca22ac893113e) (w 0x11546fb8487094a 0x227c315807708ae 0xfd422a855510ee 0x227c315807708b6)) (q (w 0x11542aa887707ea 0x114403b83d48913 0x23433e407788b6 0x44941ea83d908ae) (w 0x21dc1fa8505113e 0x42252c55508aa 0x37dc24384a50ade 0x115443b807709a2)))))))) (q (q (q (q (q (q (w 0x44941fa889f0aaa 0x1f8c52c40778912 0x3e5c336857a88ab 0x2d2c45944898b82) (w 0x1222252c8d91442 0x121c27284d10ade 0x33da282c3f508a2 0x13cc2b98e4d03f6)) (q (w 0x430471185c103f7 0x237a2aad12f05c6 0x2d2c80345738da6 0x1a04244458380ee) (w 0x19f648883f51d26 0x106c2b985832026 0x37ec45245738bce 0x1b542b984a50cda))) (q (q (w 0x1296282807707ea 0x14122b9c5a91d15 0x155625285730aaa 0x1b542cd84ad1435) (w 0x155628285550b4e 0x21401586eb1c99 0x106c87c457387ea 0x12942aa85cd0a0a)) (q (w 0x407c1018532894b 0x173433e856f0b82 0x230452b88e5145a 0x1dc2e6867d1b2a) (w 0x388c1714555894a 0x36e4282458388c2 0x7ec244467d8aaa 0x160c33e84171066)))) (q (q (q (w 0x7ee2aa84a50a0a 0x14140fd90c11b71 0x1d2482d41fb8aaa 0x19b43a086b8882f) (w 0x11342578417225e 0x7ec003904b05c6 0x7ee1fa85050aaa 0x1e441188c70b81)) (q (w 0x393432d86ef0d96 0x7ec00286df0606 0x46a0fdc07707ea 0x148436584f5216a) (w 0x1dc1fa81fb0a32 0x1e474c801083f7 0x13cc2b383d71046 0x14645af8ea50d96))) (q (q (w 0xc0e0fd83f5224a 0x159c1eb84d10a61 0xfd489284f50cc2 0x442688418882f) (w 0x13a4120808e8833 0xf6422b845116d2 0x105c726810507aa 0x168c20c8077224a)) (q (w 0xfd40fd83030b6a 0x23c2b98666811f 0xfd40fd83030b46 0x106432e8468811f) (w 0x393444286cb0cc2 0x1adc8928477169e 0x12220fdc3f5011e 0xf5c228851909ca))))) (q (q (q (q (w 0x44941ea846308d2 0x7ec1fa808f0d6e 0x106426d90c883f7 0x197436585268607) (w 0xfd418181fa8833 0x1462047c08f0832 0x23c27983f50ade 0x16dc2d08488811f)) (q (w 0x13d4279866083f7 0xb3439e91488607 0x16602c90208833 0x7ea226cd9311d9) (w 0x1cbc73c86b90966 0x23c2a6866d15fa 0x105e279841683f7 0x118e7378cb31149))) (q (q (w 0x11a604785530a76 0xdfe234837f011d 0x25aa234c6d5132d 0x430469e4489863a) (w 0x14ec1bf8a1f094b 0x1caa257c08f0aa6 0x84c4b544e99656 0xdfc0478553095e)) (q (w 0x1f6c26881fa89e7 0x7ee047855306fe 0x25aa282cc431f95 0x25aa20cc5c10832) (w 0x16d448f89dd059a 0x153439e856f0832 0x23c2a9837f03f6 0x10645e68a988833)))) (q (q (q (w 0x2a6c2be81fb14ae 0x153451684ff085a 0x13cc047855306fe 0x106658982e683f7) (w 0x17bc7d284bf1a69 0x1f2c6058ad710ea 0xf1a122c2450fe6 0x2b5c3f185ef0492)) (q (w 0xd8417387cb1626 0x3c43bd424983b2 0x1e446058da505de 0x12fc2f788350fd6) (w 0x2a741b082450492 0x208c181424583b2 0x7ec1fa8f291d6a 0x207464990b08493))) (q (q (w 0xcda25fc0e1020a 0x3ad44118417229a 0x91444c84bf1e52 0x18245e585810b1a) (w 0x2794351807707ea 0x7ec29d8a1f1496 0x154c5168a9b03b2 0x2a6427983610a9a)) (q (w 0x10b4047837f09fe 0xbbc55c87ca848b 0x12dc268824901c2 0x2a6c54c81d906c2) (w 0x153451684ff085a 0x13cc047855306fe 0xbbe20c84f28493 0xaac122853311c9)))))) (q (q (q (w 0x92417787e3078e 0x2a640ec84f306c2 0x28b427f842d1536 0x23c2a6855306fe) (w 0x91473c8a56848b 0x7ec047855306fe 0x41ac50f41fb8406 0x23c2a9837f0a76)) (q (w 0x154c1bf896b03f6 0x28b2047c4af011e 0x26fc0ec81c320ce 0x279a0fdc0771182) (w 0xfd47d180d52192 0x28b42cd81790a9a 0x46c24440d5811e 0x1b2c27a90b500ee))) (q (q (w 0x15341fa85190a42 0x91606a81fb145a 0x242412285a70b91 0x28b406a88e50376) (w 0x3aaa06ac0771182 0x1c842294245820a 0xc0a124c4d3095a 0x52428c8209075e)) (q (w 0x294c1fa82450492 0x75c44c81b9011e 0x74447281c51212 0x82603b88c101aa) (w 0x23c1d785db05ad 0x24240eb88990372 0x3540e888e5038a 0x124c0771182)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(3,2040039),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,46525048839010822730981764006708133892),(12,59243600899285455870197893),(13,71947000852865516886935463218454405140),(14,1261025489527685125),(16,13023815693936053395461),(20,14647012062339038109700),(24,918828893057712269),(26,136903559659575),(27,16711950505),(28,76473745654667421163258044),(29,126458064961591),(35,10330505465492771381255),(39,100065759518744),(41,113260906135695),(43,69823509836049005923197063),(44,896320791733747847),(45,7969898771130975584391),(48,309519165776233375327597371445),(50,10330559504839539302405),(59,125908377215129),(63,36557847126317503377209228138770473093),(65,65289410570969868984828037),(68,4381532849361518494536726897410193),(71,132506520821961),(72,240180014953544966570481205268),(73,1207024624592855044),(75,71334740884036637108084869),(78,9335092916379678318617),(79,66801047699485813583093813),(91,6494015113552253222964),(92,8338874177855457427618),(101,940944446718664416743829970988),(104,16979255381),(106,74961850384269997408780321),(108,762640283541458511460269727769),(109,127008962437172),(110,10330469445491778330632),(111,968361341596360756),(125,36573843348944971653914646),(126,207993875794555023565875363844),(129,86321663205428),(131,117107988783156),(133,86321931657268),(135,38053715466262945626761664159395545141),(136,117108257234996),(137,86321663090740),(139,544757999005658408721193205812),(140,117107988668468),(141,5756068780064155664437),(142,279804977834523933116106801160),(150,37782068079683264107937804),(151,136904230830134),(154,5131994374424140835062396730089526),(156,126458870366295),(161,7896030709700805820502),(162,212945636025492529259076435972),(163,1080982120351064196),(164,1080985420899664029),(165,1135044009724805217),(168,16711483479),(169,36574175444402937182822425),(171,3925075450783679209713823856126917268625047558),(172,119861197504680),(173,37783101282034714451451936),(178,8302016736648811298949),(180,616562149463756978787930054681),(182,14942245541958624911366),(183,2150128559605231334346751075393563),(184,1139537709519003701),(188,1080987620258488521),(192,626464157218677831915835392145),(196,32071438932075830553002294662636150905),(200,1121514519011033236),(204,64987548226606215304986790),(205,837769598262722613),(206,7140101458947501073167453675315225),(209,126457260597391),(212,2150175606465101724096830399414301),(213,8117414156583860076684),(214,756683909819277361),(215,77380439947313099471822993),(216,12282175540),(217,37783101264009320020279328),(227,8264852992934283845665),(230,4611924725152235003912),(241,633901772974222054443910946969),(244,65287897924442826694860933),(250,548888),(251,138554573168781),(252,186922681524277),(253,74961850384270002240815137),(254,69823399128566814393819289),(255,139099160649753),(256,1581224),(259,4612194981816908029997),(260,74961850397787398796673057),(261,60147638608557099930869782),(262,1315106069726666756),(263,4237620758465098451033610514185888561751359520),(265,125905424130100),(267,1966243),(268,11363577191111498047513),(269,3726571094801333297157),(270,1026915284114505781),(272,32040297616812779986280454),(278,16711483545),(279,8052809881137044388154088483864581),(280,4868350302393597628638938247872644),(281,1139542661952815261),(282,18933044637618078144361474956838343467840006752307481013329936),(284,5030592245342030360152408532910228),(285,2398355985198288732180),(286,16711598248),(290,8449581680389965193363),(291,7181353014),(292,614087478347962381303704125473),(293,32038858770779428822024222),(294,106115556941876),(295,118211326083240),(296,1085494516742807714),(297,1139542661952872654),(298,136902150586440),(299,39881383643390443131807643919503704200),(300,102266259734690),(302,96725429056282854917668884),(308,10330505474288394600455),(309,15100870777),(310,633901772974213054394434920608),(311,623994323171112632275012427829),(312,105016045478050),(313,633901772974204046644685832278),(315,9335133492215625195713),(316,8052809881137044388154088483897365),(317,1017926779175133331),(318,41210753672992058462608421883798028408),(319,5111761502976050173704969630416949),(320,235299515310100),(324,86440004095051986280595478),(328,2292169806059954760060801288298528),(330,99136086640987943144570948),(331,69291201993126261469107471575190773785),(334,16711688360),(335,846774597487591476),(336,8523413684433464918150),(337,7047444454062500708488),(338,1040455773166428295),(342,29319845655362828647956497),(344,29319845619331284863287327),(351,544751954487240799467821211788),(352,1711473419906539573),(355,869296994543485073),(356,1085494517548196002),(360,16644841640),(361,1135012670489198653),(362,4868293345967529398097962876371080),(363,131956026753228),(364,12550823988),(365,12013690932),(368,4665498967747060189863429861851269),(369,1035945575865442438),(370,69823362190011879207272501),(376,2535581006945450569919611258986521),(377,136353804714048),(378,11074183220),(379,11342651444),(381,66498853138133533546840221),(384,8302025743299115630788),(385,117112150016204),(386,1878069770600488980),(388,14429782112),(389,12282306612),(390,633901773564576424794998972502),(391,4612122900580148682777),(394,29319845686869884097708052),(398,12953395252),(399,138555176583265),(400,6936777505367129137204),(401,529902414494705247877689942041),(402,136900473200694),(407,968386083561201826),(408,1116998272919339061),(409,1116998272919207989),(410,614076294861622585172696399924),(411,1116998271979683893),(412,8412679134459850465366),(413,25692072022792769380810781),(418,7969952819276588228761),(419,7933059331129169125523),(420,959348643239198744),(421,7933050320630641516710),(422,1017931177758515355),(423,1711436585461260333),(424,623989487615691908657435607188),(438,307041168527758110209454997532),(441,842263300809064500),(442,139100906020916),(443,954873083440439365),(444,12544542660632001650773),(445,139101174472756),(446,869298643609600157),(449,851275997957562420),(450,139100905906228),(451,139100905775156),(452,5131989433544352968066905574359180),(453,7084410015748688412725),(454,187470759501844),(455,4169401060404111065105),(463,16711491636),(464,106115691282594),(466,8302025743848535761056),(467,12952453144),(468,8052809879020944493906429049200644),(470,72845713664088188186992745),(472,77380587633858430155284642),(475,864796144030818462),(479,123709421092950),(480,2292179711696147481844534496067615),(486,1585335794821406800),(489,11275591766),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(494,1008924527857074272),(497,8855337954478413062225),(499,1139540463332327612),(500,2150158272584468679683760567369749),(501,10810242428942808555524),(502,54504919637412299927791182603600052273),(505,36573843402994766131421215),(507,1085494519158644788),(511,1031444175261311109),(512,136903627440224),(513,4612194978516762591264),(514,841868142865293988978953207861),(515,995413729444429981),(517,136901411913752),(520,1076480171736342663),(521,12027736550504854511622),(529,4462657532085520261415322724122737),(531,963883583378350214),(532,1085494518219399334),(533,9445872508401847091374),(535,626466576952128180762137075765),(537,8855193826644946657312),(539,1139543211306033320),(540,1121515615501860936),(543,106691873013579375486484548),(544,18777495616067495222833151020562956292),(546,11275272294),(547,1013429226660233303),(548,96725429056282854917644313),(549,1135025317423448188),(550,13691584542),(551,968391031363518632),(554,15347983836291166101533),(556,1013428127953821748),(559,15053020595190753755202),(561,9150670553978577952889),(563,1117003217701371920),(564,117659958976566),(566,1135039612551176399),(567,567044850418962585529831628948),(568,8892371100951109099721),(570,257522661590296898781246423072),(571,117108525670452),(572,62870636581019528467644549),(573,841829452995819715360890863620),(574,33853944789817235360546820),(575,1062975419295539252),(576,13429734148748914237484),(577,42540427881791579919349884147113066549),(581,4868332964281059952614886513688712),(588,2150098845719631791801134525636612),(590,136353871921272),(591,571994192466255506777087483968),(592,2150158271677700482952799449350159),(594,9150616501986084028503),(595,981902929958338719),(597,7637744768020833730696),(600,4685771473528129174804678913048712),(602,131402243891334),(609,563003285842657312),(612,594281042293027106009832898692),(614,16711950504),(615,4462560964904438174258791158259764),(618,307042076661112988414421516332),(619,9445858998153123594415),(620,126458065264724),(624,9335047913376740253780),(627,2150158270771006149771421596925961),(628,9445858996500299088034),(630,116556286443604),(636,475416127657131489626027114516),(638,9445872513898733871156),(642,37782916796576828725043232),(646,1139514621251829812),(647,8117535783463230349364),(648,1080950232232017972),(649,4624934147632914851794180778467380),(651,1040457421494190213),(658,8523368657784918974599),(659,7969952822025367101492),(660,105015642783865),(663,69218862422775455957450887),(674,1139536613699231906),(686,139102986444852),(687,4462664967283202742408972254486662),(688,1950141653927010324),(689,8117535783463565893684),(690,1130507972356915350),(692,968391031362986036),(696,959370085729984564),(699,1711436584387575837),(700,544758000333999643854560608308),(701,8707894651365021622478),(706,16913186940),(711,855784545655636115),(713,136354877866039),(715,33551602663459632861003820),(717,1031448024424554697),(718,1121515609998917704),(725,7859209280796557885492),(726,1080981019094589574),(728,77380587593317786634698909),(735,1135030266232471708),(737,4464580493531446640672),(740,1117016416337518712),(743,1134975282261442590),(754,864795044049289269),(756,702645110458195989),(761,1040457421158686772),(762,7969952822025367298181),(763,35893435875760034625076810092987433105),(764,16711606324),(765,4612122914324513988633),(766,1121517267924459716),(767,9298276022415904407605),(768,6420241645857945133108),(769,1139528367697264668),(771,15436906723),(773,13023964332519596982357),(775,12544258903614410760212),(776,76472491149954224238117023),(780,13134568226422339477509),(781,4464580495730469937225),(785,139103322144936),(788,8855121764102300934165),(789,131951194325124),(796,9298194966416557285481),(807,1135039063399170220),(808,76472970796802796344737844),(809,1139534415213011077),(810,235851754471456),(814,1031448572971753524),(817,5071162016309453935514758474547253),(818,1711436584655921197),(820,307042983687519092713074475052),(821,563003284097843229),(824,72846304058973890471542905),(826,1139543212379529378),(833,5756068781163868618805),(834,65894427121817113412665477),(837,500914421643819640010504582637496452988972),(839,29319845709400527020957716),(841,4169401053807041282065),(843,76473708396327772757753880),(847,851272699623800885),(848,1139532216055480416),(851,1878047778421514265),(859,972894630654926900),(862,1085497268072218800),(865,534854479835226631924347887669),(867,1139547059529613432),(868,8523413694330344865927),(879,702645114753835061),(882,9335020892328060756020),(888,15100870742),(889,131956228079820),(892,1711436585126076507),(893,633898146676437112616390099110),(895,16644751528),(897,1139547611030208700),(898,1017935026518900883),(900,77380587548286188407505053),(901,29319845709406026055548957),(905,123705259655192),(909,139104932864212),(915,9298240002968425955524),(922,136354878636152),(924,1117003218238382200),(927,8892303538159263228040),(930,58488567378209362339718681320772436000),(933,136903694549088),(934,1751936540138848260),(935,9150485859658302169097),(936,1769950938648330244),(937,1787965337157812228),(938,1873515038850056200),(939,1751958533056086060),(940,1823994134176776196),(941,3318039),(942,9150598487587574415480),(943,1017933926403055763),(944,16711360564),(945,27808430103891370167156756),(946,1080987619922878612),(947,3579060207452397240342),(948,93098061459261193252405252),(949,414377898989232148),(950,21763099804354644795244548),(952,3318025),(953,37783101313542317509181457),(955,3350799),(956,37782510914143669815861273),(958,279805883643336819066108297233),(959,761199607496974345),(961,1585320401255964704),(962,3514653),(965,3449113),(967,3514649),(968,3547417),(970,3318043),(971,27807507699133690547486740),(972,262470492037476332793191841836),(973,3547421),(974,3383583),(975,3514655),(976,3547423),(978,3219749),(979,3252517),(980,131954348261448),(981,32154296157680088226234794372867031032733720944672),(982,37783101313542317509124113),(983,30830043577577798159613956),(984,14352044320389790793794),(985,2515281262251981731506388558430236),(986,1783483730447679532),(987,14942340130748496445506),(988,1819512527466643500),(989,1842030525603495980),(991,693321382484719265042930016276),(992,18611342099259593226771535723690819600),(993,118207700779032),(994,37783101295547712826540092),(995,5030582340612753309935096401281144),(996,139104396042430),(998,1697903792319922201),(999,154485410668564),(1001,3547447),(1002,1153060609606656188),(1003,534855084593338399711531925639),(1004,131948912115776),(1005,9335169515514951745656),(1006,8322211925),(1007,1031445275377049801),(1013,3547457),(1014,3252549),(1015,1040455772226904199),(1016,3252551),(1018,8120696856),(1019,3318109),(1020,131955757621360),(1021,8781690628810659520681),(1022,4612172464368527114300),(1023,257515709381282286892631638024),(1024,3514697),(1025,76473450461726246140805320),(1026,14610298737421724516418),(1027,92368775725188),(1028,105565331071040),(1029,8449599694788474675347),(1030,136352394838070),(1031,1396146124343336982),(1032,4612100385331395133472),(1033,34155733486841473699938324),(1034,563009333223923780),(1036,571996609321617421027366944904),(1038,2213847997219260776468),(1040,14610298723676822274079),(1043,1134987379439861884),(1044,7933005263191407755399),(1048,7563894739682481840262),(1051,1878060425221546052),(1052,1153054011731583152),(1053,3481957),(1055,117655797940279),(1057,1013427027905683604),(1059,131956831363184),(1060,37782510945682611908288544),(1061,756690509506453525),(1062,77380587593335932133548194),(1063,1139532216055480348),(1064,3481969),(1065,127008760971335),(1066,15385147560759206092853),(1067,819735405523927094),(1068,1035908187637710950),(1069,49571751548451409533902917),(1071,3121529),(1072,6715317487940734992405),(1076,3136216737647471829014),(1077,1008886589873487968),(1078,139102516478039),(1079,12544348973407935045657),(1086,7084369465202650300469),(1088,117660697165910),(1090,986407079945412756),(1091,1491011),(1092,1134992872366907445),(1093,900799097895395409),(1098,1040449724913016998),(1099,66801047699544089108652085),(1106,15436791929),(1109,1040449724912705683),(1110,9298167940976811319452),(1117,77682670870730423319306313),(1118,1139547610761765021),(1124,1878069767647240212),(1126,117657945710616),(1136,1085494519158989007),(1140,1932099771183996948),(1141,4612194980717128228937),(1143,125901396811813),(1146,14428954654),(1147,26297272793355832021737497),(1158,9445872495206566863053),(1161,68010010372119423368839315),(1162,309519165776233364882236907537),(1166,33852395074151213481426960),(1167,1117012568181407864),(1168,9445818464106740195533),(1169,140754468700333),(1170,139104932700348),(1171,968374537145335967),(1172,1441187618040832017),(1174,139104932864216),(1176,74962293115141568198664312),(1178,382842804113686548),(1180,8523413694330814668935),(1181,126458199482470),(1182,4612194975767178092576),(1183,77380587633869427754893516),(1185,15385724105081305604164),(1190,12987070831176427577376),(1191,126457259958344),(1195,3578961113414436593686),(1203,11806353092076257017881),(1207,475423985822501405512824168473),(1210,4464580475937247166496),(1212,450656118093146690296769593397),(1216,10330613570575056158737),(1218,127008962560166),(1223,9150490364358582894712),(1232,15089914069593136472110),(1245,981897982156210240),(1254,8855464076159304409142),(1256,8412616104406569263134),(1258,1080989268317249641),(1260,8412616117600708796470),(1261,3579060206902842753046),(1263,8412670170691841892436),(1265,9298240002412830990441),(1267,1116972980930379896),(1269,8855464092651978825812),(1273,1035953272043544681),(1300,1008926177124515936),(1305,10330559516384881221654),(1306,139103389237426),(1310,4612122903329061986333),(1311,3568289390562598732611920067987327424508715033),(1315,1585320400517603345),(1324,11806208974138932191261),(1325,8855473083358559150134),(1326,5132068674705623946038599567777845),(1327,2892057),(1328,563009333223923732),(1329,3416421),(1330,3210048738393241862152),(1331,1387155418501259289),(1333,3383607),(1334,1265545583842869270),(1335,3416445),(1336,114859759342597481028755488),(1337,563009333559525408),(1339,130857387319462),(1340,194067829268500),(1341,1080990362527146085),(1342,544759509646406076895413289100),(1345,140754468831452),(1350,1387177408263856153),(1351,1387144422915022873),(1353,10268639296),(1354,139104932954332),(1355,62870636594538024132509831),(1359,1139537714083274914),(1360,3121473),(1362,279803768724205352552310767636),(1363,139104395952316),(1365,29319845718415974894657558),(1366,10268639284),(1367,16980582616),(1369,76171182104311845520310405),(1371,8449599695888791535749),(1374,141295566651456),(1375,3416405),(1376,66498779337617298539855896),(1377,10268180534),(1378,4295409688),(1379,1873550777474744352),(1380,37782916796576829731733536),(1382,1040455772025577641),(1383,8523413693780588945577),(1384,68311392817365298662866998),(1386,68309917077839401898655768),(1387,3514721),(1388,2892097),(1393,3449173),(1394,136903560536150),(1395,1013427028241260745),(1396,10330469431197724491796),(1397,123314344747336099095494722),(1399,8486529217774857560160),(1403,1892515),(1404,1441256895997812768),(1405,1139548159443697773),(1406,139104395894989),(1409,10330505479785952755729),(1410,7933005284632488460420),(1411,215419702752330945951726510088),(1413,9335025395928627650708),(1414,5132068668962635871980456785469597),(1415,756693258352181276),(1416,972890232944377992),(1417,3416373),(1419,702645111263600673),(1420,9445872508949925167261),(1421,1126024165952250003),(1426,7969952819276588228755),(1427,8855464059666629992472),(1429,105015642783906),(1430,229253879201812),(1431,29319845709414273399390228),(1432,3514709),(1433,7895931627206777421888),(1434,3449209),(1435,21542936680),(1436,3088725),(1437,29319845709414272392757277),(1438,139103322153148),(1439,69823804902881143901438114),(1440,77380550699847784177729733),(1441,1031448573777313925),(1443,209460992057364),(1444,563000534983155732),(1445,563003283292266521),(1446,4612100396326712680473),(1447,7969952819276588228756),(1448,15385147562959034818633),(1450,8117414155484079988869),(1451,117658012811350),(1452,6715317457704702353462),(1456,2398355985748044546068),(1457,68725181423645),(1459,136899398647832),(1460,1031448573777617060),(1462,711652310518341665),(1463,10330505479785952739345),(1464,972895730301067411),(1465,1387164214124249093),(1466,1040437078246555702),(1467,3449161),(1469,279805884528888644087987830792),(1470,1139537714687090857),(1471,9298240002969432588484),(1474,194072191664188),(1475,4612122918174146920480),(1476,229256563884092),(1477,71636566447463096423882820),(1479,1012719580079057849254460727304),(1480,1139536614974398665),(1481,1139536614974398628),(1482,1139534964633067667),(1483,1139514621251829917),(1485,1126024165750956215),(1486,563009333559468052),(1487,959367336615452819),(1488,1017933926738911415),(1489,1531277205324603421),(1490,131954214625452),(1492,563000536661000252),(1493,3579082717203660242976),(1494,1531274456545533977),(1499,1585320401322909721),(1501,12987016787981905764384),(1504,8855464076159572877366),(1506,117661971939383),(1508,563003285909766176),(1509,4612122918173140230176),(1512,140754200223957),(1513,118211727753246),(1514,117661167575174),(1516,1080990367828877417),(1517,1445724207446794300),(1518,4612172442924828983328),(1519,1585329197751148561),(1520,1531345376119529545),(1524,127008962437295),(1525,4612122914324849532953),(1527,208923115102300),(1528,1017933926738911410),(1530,563000535318700052),(1531,34156213174255431157678112),(1534,8412616117598292582454),(1535,1441249191900200992),(1537,1531305793096949828),(1539,1878056575655550996),(1540,1387155418031357977),(1541,3547445),(1545,123159731503134),(1546,229254349103124),(1548,118210385412126),(1552,141303955292272),(1553,279804977834523939713378205728),(1554,1531279404348022804),(1555,1265547233580154912),(1556,756683907134595081),(1558,29319845686869884097691656),(1560,864776896871931929),(1561,138555176222744),(1563,8855473093258928529472),(1565,1585335794820947993),(1566,6715317451105015078933),(1568,228704928890912),(1570,15089945617330784911409),(1573,19647332181193240051105812),(1574,117661972242516),(1576,140754468847806),(1577,229252201357332),(1580,186926976696405),(1583,19647258394216945212899336),(1584,37783101264017566357487648),(1586,1711436585125814325),(1589,118207701319704),(1592,515045321926098099812703469702),(1593,19647258394216945212899348),(1595,11806479192864883712025),(1597,9150553435095270719608),(1598,1711436585461653564),(1599,130568600713360667660787765),(1600,9298194951023394496617),(1601,77379554463064067738771616),(1603,9445872513900143747260),(1607,7379517371482253041727),(1608,5111721883152247919017174500581509),(1609,5030552625516973389041000359534712),(1611,42540427933789595742189732397735125202),(1613,8855337958878606925848),(1616,117660630065216),(1617,7969961830870466764935),(1619,9298185943824139755625),(1620,127008761372879),(1621,1878069771674361916),(1623,819735405523927143),(1624,1085494518957400233),(1625,1085494519158726825),(1626,106389641527147772022104089),(1628,15385147569556574478372),(1630,99136086640987943144554504),(1632,3579051193653321211912),(1633,8486403093895547002934),(1634,123314603042287727034376258),(1635,111225344864159682825822285),(1637,10330559504839942021139),(1639,27808430045344575414018068),(1640,7932987261437885997188),(1641,9335025395928628043977),(1643,111225344864159682556985361),(1644,13134824933800324931652),(1645,911158024905821670478988050469),(1646,309519165702428384634585186336),(1648,12987016787981905797152),(1649,136354877866071),(1650,7932996253789706584092),(1651,15975159608603635302422),(1654,2150158270771006118226982751887364),(1656,36558131129543863999906498686470004744),(1658,9298240003512342618217),(1660,1878056576125411405),(1663,138552894521374),(1665,168797668150216573936684183442075429158916),(1666,141295566585920),(1667,10551758312384275669014),(1668,4464580457792821952520),(1669,1071983720075550921),(1670,1085494518957662409),(1671,990910129817288852),(1672,118209714241566),(1674,122416283436329225825755142),(1675,108312969494662),(1676,11806479192865621934111),(1677,99135754568056224505602065),(1678,1040449725718405270),(1679,11806425149670294814737),(1680,3088713),(1681,4464580484184322637832),(1682,132506654916774),(1683,8523251546600273789063),(1685,4464580475937112850464),(1686,11806208967541325561887),(1687,15101075639),(1688,623989487689483388551901184148),(1689,8043748802220925706402),(1691,132506655146150),(1692,8855473070164419616798),(1693,7969961829224622252167),(1694,16644882519),(1695,19647332235236435579551764),(1696,9335169515514481582200),(1697,76473265944715673285705885),(1698,1603338648726937645),(1699,5030428807029197617490431284813844),(1700,9150670547930928717944),(1702,13134590744420476887108),(1705,12101951396803584270406),(1707,564566552341255224669725327508),(1709,4612172442925433061408),(1710,19647073881740212246355976),(1711,1121517267924459668),(1712,118210922348574),(1713,136905372655829),(1715,66498779337646440900501652),(1716,111225787599528250737033264),(1717,29319587319862861882433561),(1718,1585335794821406752),(1719,1585335794821242909),(1720,3579028655863706583048),(1721,9297978721614351212598),(1722,8523368657784918950023),(1723,1878069770600489028),(1724,117660697174102),(1731,972891882211819653),(1733,126458870366263),(1735,119687825583426245512011807),(1736,7379593950275554394278),(1740,2069018730951779147328130038013958),(1741,1585320400450560032),(1742,138550679928953),(1743,13134644787616005333065),(1750,11437274089914821238809),(1751,12544240884268098854917),(1752,13423403159),(1753,1585320400047513617),(1754,1585320400853147677),(1757,12215189625),(1758,14362673273),(1760,9335137992516583399625),(1761,9335065929974743072916),(1764,14362673255),(1765,9445818459157528420528),(1767,563003283292291101),(1768,544997683828957216),(1769,1080989266169765993),(1771,1589824000480419869),(1773,8781690620563584114857),(1774,126457260597382),(1775,7895909108658213396501),(1776,68725986828317),(1777,15436415097),(1778,229256563884124),(1779,1035937876733272169),(1784,1080973873006977129),(1785,1878056576125411401),(1786,9445872513899338244253),(1788,129757876101284),(1790,972895731307823254),(1794,1026930677478531177),(1797,14429782046),(1798,139102516682909),(1800,8523368657784785150148),(1802,14362787961),(1804,7969925795479465033863),(1805,8523368657785120546951),(1806,12544240884268099248148),(1807,279807093676109733193469992992),(1810,990910679573217413),(1813,72845344589573134576918664),(1814,3579051193653321211926),(1815,11806425149670160539665),(1816,10330613566177009647636),(1817,11806208971389683367967),(1819,11806353092076257116189),(1820,1585329197751197713),(1821,8117540287063193264261),(1823,11806479192864682352657),(1824,127008761307337),(1826,1387155418501259293),(1827,8486403079601895841820),(1830,8449581680390569533588),(1832,9335178530960543547549),(1833,136353804124215),(1834,9298239987019668201577),(1835,139104932823228),(1836,139104932823101),(1839,127006882062511),(1840,972895731106570390),(1842,972894631594926228),(1843,237502900961340),(1844,9445818464105129156777),(1845,1585320401322909727),(1847,16644751542),(1848,8449622214436684669076),(1849,11806353092075787255839),(1850,11363757346092111798297),(1851,136354475016279),(1852,139104396026076),(1853,1040457421494231175),(1854,140754200223945),(1855,9335065929974743187652),(1857,1139543212245663908),(1860,12986944723789791436832),(1861,123159664599136),(1862,981899631222128785),(1863,14647012049144898576388),(1864,1387144422915022868),(1865,1139528917520589001),(1866,9335025395928627650713),(1867,1139528917520195737),(1869,116560447348820),(1872,11806208974138932191257),(1874,990910679572783251),(1878,127008962543780),(1881,1000352269977598010409147957277),(1882,1022438075987951764),(1883,1071983719337238694),(1885,1135039063399170237),(1888,27918278760),(1889,824256599485046934),(1890,4464580457792821968916),(1891,14352044306644888551455),(1892,11806479192865823432736),(1894,138552827412601),(1897,4612172460519162650655),(1901,711647912471830561),(1903,206716307120201),(1905,15089733919008555704326),(1906,139104932782293),(1908,1585320400047562769),(1910,1878069770264682541),(1911,193520556679200),(1912,977398225181523992),(1913,9150292209824074612856),(1915,1012719580079089380500709834777),(1916,136903426236500),(1917,13134550210373489336356),(1919,136903559659574),(1920,25692072022796618007052313),(1922,11806208975238309601309),(1923,61151627840759837748313717404443615249),(1924,1085494519158989001),(1925,136349710483510),(1926,8523427204579471057065),(1927,136347495350296),(1928,1071983720276615337),(1930,1031442526463664276),(1931,111225344864159682557190192),(1932,1071983720276877513),(1933,8449626715836416032917),(1934,1531292599292960788),(1935,12986944727637813633041),(1936,8412417925680926089244),(1938,8523413693230765883526),(1940,8449599694789079015572),(1941,69823804974946435258982534),(1942,391853301903335431),(1946,11806425167262682431505),(1948,623994323798635259284292280516),(1949,131957302001805),(1950,12987016787981436035104),(1952,1040457422434017446),(1954,8449568166842304348296),(1955,100065759666200),(1956,136351656902680),(1957,9445872508951535943856),(1958,2150116177182228783602249391816713),(1963,954848886466486293),(1964,8449599694786327117957),(1967,7932955736241568268423),(1968,1387155418836803613),(1969,12987070831176964382751),(1971,207266331328604),(1974,12544240880419003080729),(1979,76473782525628771802038429),(1981,277331515939669825596911108140),(1982,18610672720312785016853349397329739785),(1985,1711436585125765173),(1986,11806425149670295044141),(1987,11806479219254303899693),(1988,96718677692073663508422681),(1989,136899466330164),(1990,3568263527607189246879915393821370851401130001),(1991,1585388571379499040),(1992,1589817402068475933),(1993,881497936615941439803562860549),(1994,138553901154359),(1995,124809201172684),(1996,8855337975369738035254),(1997,8117436687224165285940),(2000,11363649248705133256724),(2001,8302007727800288780421),(2002,1711436585125814331),(2004,13577312604388730724423),(2005,125909249695949),(2006,132506655170726),(2010,14905446628856175190060),(2012,981897982156128310),(2014,995412629462950021),(2016,119860593524904),(2018,6715299436706505596949),(2021,14020088505352482988085),(2022,14905446628856040955950),(2024,1080990369707925609),(2027,8412399899736201928725),(2030,52896740328292604724740232),(2032,10330320810210796642311),(2035,8855473066865884733464),(2036,17614096554156082120668585983861948447),(2038,9335047910077265846336),(2042,8449626711988192723080),(2044,1040457422299537541),(2045,1022421581300023446),(2046,8855473069064907989020),(2048,15975173132047370936345),(2051,126454038732824),(2052,8486403099393105141824),(2053,9150287705672744869909),(2055,8523220019203456442530),(2056,1139536614974136489),(2057,138553901154425),(2058,1085494518957334694),(2060,762601289780547599211818008582),(2061,1000352269977598010409617891360),(2062,16644489303),(2066,15436529751),(2067,1824032070549258244),(2068,37782510914131023553019924),(2071,15975272216736261414920),(2072,1531270603892400133),(2074,136353133355128),(2077,136354543009912),(2078,1008927826794610844),(2086,9150233644881338966041),(2087,1062975419631083653),(2089,837766848812695697),(2090,1535774206540029981),(2091,436895897461628957),(2094,12987016787981905371153),(2095,8302007721202883371144),(2098,1031439227391869092),(2099,136354542321694),(2100,118211326083205),(2102,508960088569397265),(2103,27808503967441503524167700),(2105,26296350424615404213313556),(2107,1139529467276009619),(2109,11806425149670160703520),(2112,8523301086194899755143),(2114,136350113136736),(2115,9335137972723360481437),(2117,8486403077402872586264),(2119,102265185853586),(2120,139102986444957),(2122,1085494517682479270),(2123,8855464081656862548032),(2126,8264843959344669401113),(2127,9150287688079015387221),(2128,9150666049822886010953),(2130,1697925783357923348),(2131,1139537712271302818),(2132,8855464099249048592480),(2133,8523413677835724071074),(2134,1040457421494231173),(2140,76473081499814375541981341),(2142,2292174757820739162940198124306436),(2148,972891882211803271),(2149,96717644530288697423372305),(2155,1031444175731146949),(2156,1085487370991116421),(2157,36573843402994766265679897),(2158,14647043593583743614985),(2160,33853833920188962826453008),(2163,13134568226422340100169),(2164,139102583947432),(2166,15101075609),(2167,136354878374008),(2169,1062975420436652196),(2170,126456723087424),(2172,126458870571104),(2173,139104060407996),(2174,972894631259168916),(2175,1335320),(2178,1139528367697477686),(2179,31435650307131916048015368),(2180,1387177409069359124),(2190,1139547611097391305),(2192,36573843402994766265679903),(2193,4464621025926817783839),(2194,125908377215139),(2196,19647258425753687946420244),(2197,4464621025926817783833),(2198,139104932782281),(2201,1121476580557750375),(2213,72846304058987637320040653),(2221,34155733486830477711187985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe315807f0845 0x1cc12484d30a5d 0x23c529912500fe 0x75c44c81fb0372) (w 0x74447281c51212 0x1ce03b88c101aa 0x12b40c680bb1e89 0x324c163836f02ee)) (q (w 0x1cc0a4851509a6 0x7ec0dc808f224a 0x71448481d71132 0x230406a81d111ca) (w 0x522039c20900ee 0x2394039880b0bc6 0x3540e281d11212 0x1ce03b88c1011e))) (q (q (w 0x1fe5bf86051a79 0x41405dcf15143e 0x35604785b707ea 0x23c2db83f50175) (w 0x63608a898e8177 0x2ee23080d50176 0x35605d880b0319 0x29f4237803116d1)) (q (w 0x2ec40580d51d6a 0x11ac230873907ea 0x2ee082818c8063 0x3560068005131d) (w 0x5820fdc08512d5 0x279c5cf89a50262 0x17bc41a879103f6 0x294c2e98a2d0996)))) (q (q (q (w 0x1cc03b88c1011e 0x3c5450f889900be 0x2ec018873901aa 0x1e434f824c8063) (w 0xb424b89e7032e 0x3ad41818b690c3a 0x52440583f51e52 0x202c0c6808f0062)) (q (w 0xc604780310292 0x295c1b0915b08cd 0x23044df857d0b6e 0x202c0c68eb481ab) (w 0xfd42a68a2d01aa 0x3560478a5300ee 0x35412285f5131d 0x16dc5bf40d58d96))) (q (q (w 0xb44c7880b0b6a 0x23c1fa80d516d2 0x11fc75d832081ab 0x6364b5808f07ea) (w 0x202c16d85b50b6e 0x6320fdc0d508ee 0x16d42db8b7f0d9a 0x35423b808f07ea)) (q (w 0x3ad432e898e831b 0x11dc1fa81fb031a 0x1e440b040d581aa 0x287c09585ef106a) (w 0x1cc03b88c11e2a 0x294c265890900be 0x28b40f58899011e 0x35401881e103de))))) (q (q (q (q (w 0x2f7c23340318176 0x1cc0b18791106a 0xc447280ed00be 0x1dc460808f14a6) (w 0xd4c0988c5e8177 0xad44c78571134a 0x119c04282130616 0x23040478a5312d6)) (q (w 0x26fc02f807300ee 0xc7410040d58176 0x2ee05d80d5031b 0x43cc2498e610de5) (w 0x14ec27887df011e 0x25ac4c780d30482 0x2ec50f8f150056 0xae015898e8177))) (q (q (w 0x39c46e187271c99 0x23c2a683f50056 0x732015c0bb145a 0x295c03b88c100be) (w 0xc447284f51cfe 0x15341fa802b0d6e 0xae23380bb145a 0x3c542b481070c55)) (q (w 0x16c4f34031811e 0x15c405b81190a2a 0x193c75d8275053e 0x38644f3405b8926) (w 0xa7c2b881190a2a 0x1b3402d870f0fb6 0xfd4109847f16d2 0x16e4b5802b011e)))) (q (q (q (w 0x1f7c50f82f50949 0x84c5b440b780b6 0xfd405b8eb512d6 0x5e422d405b80b6) (w 0xfd4516854d0b36 0x230205bc02b011e 0x2dc02d8077061e 0xfd403f40bb94ae)) (q (w 0x16d42ee8a1f011e 0x2ec03fc8e50292 0xdac03f40bb811e 0x16c52b808f0176) (w 0x2ee5398a5680ff 0x18ac08a8f5912d5 0x2ec2c888e51016 0x18747fa8657083e))) (q (q (w 0x1cc1fa860516fe 0x1fc52b808f0056 0x1f7c50f8d3d016e 0x27469e407380fe) (w 0x1cc03b88c100b6 0x1f6c20a845680b7 0xac1fa87df0a76 0x16c50f402b80e6)) (q (w 0x1c8c1d8402b8056 0x36c4b1405b8dd2 0xeb48a58fc080ef 0x291a03fcde71c0a) (w 0x15dc4af409d898e 0x8044a9836104d6 0x1fe03f8df0816f 0x17742eb8e651f81)))))) (q (q (q (q (q (w 0x2574278853f021a 0x98c63240bb8daa 0xcda069c361078e 0x80405b88cb0176) (w 0x176425340b78dc2 0x2dc0d88dba8177 0x1b5405d895c81ab 0x30c68d887e8177)) (q (w 0x2b443282ab1002 0x45c1a986e31a56 0x12142898e05100e 0xf6c1fd83fd0922) (w 0x16d42b1850f12b2 0x764278890f0176 0x354451820112a6 0x2dc06f826b12be))) (q (q (w 0x348a056c6d512ba 0xfec61484c71c0a 0x158c287895907b6 0x257c36a895d0b6a) (w 0x346a083c87f04d6 0xf6c03f86e31a42 0x257c2b1850f12b2 0x45e36a895d04d6)) (q (w 0x2b40ef81070175 0x2b606a88a3016e 0x2ee36a85d712b9 0x1fe36a807f12b9) (w 0x58409386d30825 0x8d440284310fe2 0x17ac77785ef0b02 0x21943c88ad71b36)))) (q (q (q (w 0x2ec03f86e310ce 0x2b447681d90daa 0x354451820112a6 0x25944aa826b12be) (w 0x170a056c0b112b2 0x257c2be85a300fe 0x2ec08b410784d6 0x2b443f84c7020e)) (q (w 0x254c0ec80b712b2 0x257c06a88a30402 0x101c2b140ad84d6 0x2dc36a895d015a) (w 0x232c1698576815b 0x9ac4af8201015a 0x37844a940ad8dea 0x2de135895f0402))) (q (q (w 0x106c7de8b71100d 0x13c429d82fb1a76 0x2ec2eb807e8177 0x25444b186e30bba) (w 0x2dc46586d70da6 0x25740568871166a 0x44ac4b4407f8daa 0x2564706843712a6)) (q (w 0x3a5c451826b12be 0x1b544ae807f12da 0x257421b8432815b 0x256403f896d0daa) (w 0x232c135895f03a6 0x8044a940ad815a 0x113a056c0ad016f 0x25b4669890f065e))))) (q (q (q (q (w 0x13c4056853b00fe 0x30203fc6d512ba 0x3b944b540ad8556 0x52c18440bb80fe) (w 0x372403f896b0176 0x1fc4b5800712c6 0x2ee1aa82e880ff 0x3561a98a67070d)) (q (w 0x17742eb86791f81 0x25ac18f90e9152a 0x188a083c07f0da6 0x41c184411780fe) (w 0x1b540a8896a820f 0x41e0838dc88233 0x52e4338c0b1ce9 0x36c6dd41519dbe))) (q (q (w 0x1624003896b169a 0x3f020d8c07f12b6 0x1a442e3873b1242 0x25ac36a895d11c2) (w 0xf4c47641cd800e 0x21544158f630daa 0x257c36b895101b6 0x39e40e6895312da)) (q (w 0x258c003896b0402 0x73603f895b020e 0xc240f0c4c50799 0x25a476f886515ae) (w 0x7346de895b12b2 0x41c4b1800712d6 0x45c4b641fb80fe 0x72c705411783f6)))) (q (q (q (w 0x254c08b895f1ba2 0x7346de895912d2 0x41c4b1800712d6 0x1c37f41178402) (w 0xa841f88912839b 0x59449c8451100e 0x17142a0847102f2 0x59620d8605121e)) (q (w 0x7ee0068b710541 0x4364016906509dd 0x361c22b8e8d0952 0x104449c402d87f2) (w 0x7ec01688070d92 0x59420d8f190c0a 0x2e446548fc0805b 0x152445181b112da))) (q (q (w 0x257c4a98605005a 0x45c10081cd02ca 0x7342eb810712c6 0x1ab2083c10712c6) (w 0x2cb442e41178976 0xde44ad41b181ea 0x6c73341cd80fe 0x1b742fc895083f7)) (q (w 0x256c4ae87dd16c6 0xb442e688cb00fe 0x4642e5895c8413 0x8242d7859f1f82) (w 0x124c2264209820e 0xf6c5c386250396 0x1b8c2818203086a 0x302c59a8ae305ce))))))) (q (q (q (q (q (q (w 0xd8437e887510e2 0x25ac03f895b12b2 0x8244af86f5063e 0x8044a981070afa) (w 0x1b4c03b8950846b 0x25ac11a80778dae 0x8244af86f5063e 0x16942dc8158846b)) (q (w 0x25744b6810702b3 0x1fc4ad82350fba 0x17840f982d48483 0x24940b1838500be) (w 0x16f43c88495090e 0x1a8c65a85d7106a 0xab443f88cb03a6 0x15f403f895b1096))) (q (q (w 0x254c4af87611146 0x1a6442641f38402 0x25a4643866d0a1a 0x41c487872d03e6) (w 0x25b4374820912b2 0x256c11a87dd12ba 0x25aa0f9c24100fe 0x1c2a0f9c1f300ee)) (q (w 0x254c03f895b03a6 0x56446542418402 0x41c2be81f30482 0x25744b6820912be) (w 0x1fc4ad82350fba 0x37c414880682b3 0x7742a480830216 0xb46f140df827a)))) (q (q (q (w 0x43a40ac85490bae 0xb603f81070b7e 0x256c46590550399 0x179c016807700fe) (w 0x25b45e58076805b 0x3f0447685b90396 0x15f42b785dd0bc2 0xa7a016c02d020e)) (q (w 0xb46de40779806 0x34421c86e6805b 0xb44b5831f0e5a 0x564216807f12b6) (w 0x111c3a5402d816e 0x257c36a896b02b2 0x5946f14107805a 0xb44af810712ba))) (q (q (w 0x1d2c4b5416582b2 0x41c4ae854102ca 0xb60ac802d12be 0x32e449e8fcb0f55) (w 0x29bc32c85891aee 0x50419841078396 0x152408480830ca2 0xcc402d8d268107)) (q (w 0x20a46ba810b0d9e 0x25b40418807027e 0x17844a988ed020e 0x21744328ad70402) (w 0x25944b48dd30dc6 0xb44b08955121e 0x17344af896b0a92 0x20e455807f12b6))))) (q (q (q (q (w 0x1b2c7cb84db03f9 0x175c6928d0d0bba 0x378c04181078836 0x135c5cb408392d6) (w 0x136c3398b190217 0x20a0b2cfc102b3 0xf044a84083845a 0x395c18d865706a6)) (q (w 0x18dc0d684cb152a 0xc7c4b1911d12d2 0x21fc0168961000e 0x219456b8e38835b) (w 0xb44b48dd30dc6 0x7ce0838de283bb 0x21fc0d6896b03ba 0x79c0f28b0f12a6))) (q (q (w 0x17344af817f0106 0x6b688e831e8107 0x8ca0eec1f312d6 0x17344af831f0bba) (w 0x195443241e78106 0x25ac6e981f38dc6 0x257c01681cb03ce 0x79e041857d0b9a)) (q (w 0x3f2c6e9885f0dc5 0x25b418f865912d6 0x23b406f85df0466 0x257c016896103ce) (w 0x25a4041857d0b9a 0x17344af81dd016e 0x1cbc37481648107 0x35b206fc90f0bba)))) (q (q (q (w 0x25842c481658c16 0x6b44b581d9005a 0x1fc4ad820112a6 0x25b42eb80de83cf) (w 0xc2404188a303ce 0x148c21c8aae81bf 0x17344af831f085a 0x219c60580d483cf)) (q (w 0x11042f740d58dc6 0x141c02081fd8afe 0x3d45198f931a12 0xb44b0895512ca) (w 0x2afc4338791085a 0x219456b885d14c6 0x76403f895b0dc6 0x10430c81fc8413))) (q (q (w 0x2afc7628d090a0e 0x219456b885d14c6 0x2b5c6b641fd8dc6 0x8b60ec86e310ca) (w 0x3842808cd90669 0x8cc38b865703fa 0x1ba406a85dd0bd6 0x2b5c104822d12da)) (q (w 0x1b8c42e886514c6 0x7640f3896b1ba6 0x8044a985cd12be 0xb44b0895512ca) (w 0x228c216807f12b6 0x20e06f89690106 0x25846e986370889 0x1c5a06ac969005a)))))) (q (q (q (q (q (w 0x1fc4ad838717c2 0x2afc016896112b2 0x1dbc04e806a81bf 0x3d4035c0e90ea2) (w 0x131421e8043180e 0x3e45b9409d8c8a 0x27665e809d01d3 0x1ba406f85cd12be)) (q (w 0x255432b865912da 0x21744338c0b06ee 0x1b8c4328ad71002 0x2564322807f12b6) (w 0x254c01689610106 0x10c03540df8402 0x1ae2628cbd087a 0x217453180df0c25))) (q (q (w 0x191403f83770dc6 0xb44b0808312b2 0x250c2be8ac681bf 0xc7c0ec83871cae) (w 0xa744a98377098a 0xb43b088a312c2 0x20c4ac80df12d6 0x25ac200807f12b6)) (q (w 0x1cdc0d741e781be 0x24b44b6891510fe 0x1fc1bb89590a86 0xb4003896312c2) (w 0x25ac14e89530106 0x20ac0ce41af81be 0x228c47682970f12 0x1cb4557854b0bc2)))) (q (q (q (w 0x79c0d7895f063e 0x37c4b5800712c6 0x25644ad895512ca 0x258403f808306ee) (w 0x19cc45e40df805a 0xc7c2ee85d71f82 0x23b20d7c0df12d2 0x421c4a885e107e6)) (q (w 0x8044a9890f06a6 0x20c0d7896b1c0a 0x79e06f8969005a 0x17740f38b19049d) (w 0x37e06f89690e5e 0x217406f8d7712d9 0x6bc4b58e050dc6 0x20c016896106ee))) (q (q (w 0x1112041c07f12b6 0xb44b08e050c76 0x20c18440df92b2 0x2cc05a83c68107) (w 0x20c08c895c8167 0x3bc0e7906e8107 0x391205ac7dd0b2a 0x1c0443a87611816)) (q (w 0x25844b682d30cb2 0x232c03f895b005a 0x11520d7c29d0106 0xd7c72288ed1626) (w 0x1d0c2e28f8b03c6 0x232c03f895b0dea 0x257414e89530106 0x16540d741e38232))))) (q (q (q (q (w 0x1fc4ad81e312da 0x25a419280831196 0x20c03f8168835f 0x5a60d788a3053a) (w 0x1fc0b4871b12d9 0xac44764169847a 0x177438185e106a6 0x162c18f811912ba)) (q (w 0x257c0e9807f12b6 0x20c465829d12a6 0x17e20d7c16912a2 0x256c2c585eb1f22) (w 0xa744a981d300fe 0x257c0d780831196 0x3dc3b0416982d2 0x232c03f895b1096))) (q (q (w 0x74c55241af8106 0x16543e241e38b16 0x150c496896d05a6 0xddc0d781e312be) (w 0x25a406a816912b2 0x1fc4ad802d12c2 0x4644ae80831196 0x1bc20b4c29d12a6)) (q (w 0x1e0c33441e38232 0x20ac8738efb04ce 0x205c55f84c11076 0x11d40d78e1d165e) (w 0xc7c2c581d30dea 0xddc06f81e312be 0x1fc4ad895512b2 0xa744a980831196)))) (q (q (q (w 0xb44b0800712c6 0x257a0d7c1690d46 0x25740d781ad099a 0x186a0b4c1690232) (w 0xb44b0895901be 0x256c0b4896b0b16 0xb604188cb00fe 0x4644ae81dd0399)) (q (w 0x78c4af802d0106 0x232c4158db4805b 0x37e03f895b0106 0x257c06f8abf0059) (w 0x7ca016c0b703c6 0x1fc4ad858b03a6 0x5a44b580831196 0x2574184802d01aa))) (q (q (w 0xe92016c0b70232 0x256c2d48b3d0792 0x156435185c702f2 0xde216803704aa) (w 0x1b7c27a82e107ad 0x247c486884315ce 0x157454f85c70ba2 0x25242d4854d1c1a)) (q (w 0x2b9203fc7470d8e 0x55403f803701a2 0x1fe0688d78806f 0xde2e686d7006d) (w 0x22c42ad81f104d9 0x2ccc13940838e8e 0x1fc04186d51166 0x20e3a383b90bce)))))))) (q (q (q (q (q (q (q (w 0xcac34b40b78e26 0x173404180b703e2 0xde01b842d0bce 0x35e2041c3270059) (w 0xca401640b78daa 0x37e0b88ce281ab 0x46606a86d71102 0x14e42e28483085d)) (q (w 0x174401b87470232 0x46641b8788806f 0x1734068807f107d 0x43b42e68037178a) (w 0x19e416b4037831a 0x3461cf802c80ff 0x3be07788e91079 0xbe436e80351cdd))) (q (q (w 0x4ee09d901c806b 0x1ba421585e50e29 0x2f4052817c82d3 0x4ec50f41798326) (w 0x844016413b827a 0x22dc32388ae82fb 0x6be1b08caa835b 0x6bc0e6c30b0059)) (q (w 0xe8c45488b710ba 0x1ca478841af8dc6 0x18820d7c1af005a 0x401a0eec2431aa6) (w 0x1b5456a41af835e 0x3f9c324860503c7 0x1a8c0d7863d164e 0x32cc01641af85f2)))) (q (q (q (w 0x22bc20d88cc83cf 0x228c32382291a4a 0x22fc80381e7116e 0x8a401641af835e) (w 0x22cc8908c6a83cf 0x6bc0e683610daa 0x22a41c883b3113a 0x18ec87341af8746)) (q (w 0x7ce2c5889a83e3 0x189c21686d703c5 0x78e00388c10c0a 0x1aca0fec2291e8d) (w 0x200442884430efe 0x1924371886510c6 0x78c45f88af1936 0x18bc31886870812))) (q (q (w 0x230430282110586 0x214c0ee4201800e 0x3b7c43288010c92 0x23040f18605115e) (w 0x84410088bf000e 0x1c46081fd1f5a 0x1c36b88c083bb 0x7f465888a683fb)) (q (w 0x78c6d841fd8c0a 0x8a45d2900f060e 0x7744508605159a 0x1c4608f4703fa) (w 0x66616e819883bb 0x295a0f1cd731329 0x3a0c18b80071b3a 0x17fa0fec2150c0a))))) (q (q (q (q (w 0x3a0c7fc80070dae 0x80617b82150c0a 0xc9c00386d7137d 0x140c42d88988413) (w 0x21c44158ae31e3e 0x34344fe86fd10aa 0x1b5c27686dd16ae 0x804084820906c2)) (q (w 0x18147fc8627000e 0xbdc0fe82150102 0x140c42d88828213 0x21c44c98ae31e3e) (w 0x20ac07086fd1a1a 0x21545fa88cf08c6 0x26344ca836116c6 0x18140038109134a))) (q (q (w 0x20419383171ff2 0x42617b81fd042a 0x1c52b858909d9 0x1b5c0f141fd8c4e) (w 0x3fe40fe83170403 0x118c47090688413 0x85431280070cde 0x2232108cff903fa)) (q (w 0x1fac0708e2f0032 0xd8410a8867214a 0x265478689ec8033 0x280400c86d71dbe) (w 0x16244d78a0d0daa 0x7f410481dd0be6 0x189410881f71ff2 0x2b3c4d34019842a)))) (q (q (q (w 0x181476f86d713fe 0x18145678200845b 0x27fa11acff903fa 0x29540ec82351ba2) (w 0x84400c85851382 0x3fe40fe820903ba 0x9bc65989a68033 0x27fc0d88edf0dae)) (q (w 0x6c60ee8ff91422 0x6c4108c0db0401 0x3fe40fe82091382 0x6c600c83f907b6) (w 0x8467fc821103f9 0x1c12182290665 0x2654658826e846b 0xaac69586d70c92))) (q (q (w 0x7641088361046a 0x6c42c489af13da 0x181400c83f9005e 0x7747fc81fd042a) (w 0xc4410040198412 0x667fc81fd0032 0x404400482d91031 0x854756802f0c0a)) (q (w 0xa7c1ba88188363 0x3c6c80880090362 0xbc7fc8605215a 0xffa0d8c2151d5a) (w 0x806628869b0aea 0x13b2104cb591329 0x8043684211a13e 0x1c1c40c83430682)))))) (q (q (q (q (q (w 0x187c80880090e1a 0x64756802f0c0a 0x1c1084201842a 0xb5a108c6d70c4e) (w 0x6540bd834d1952 0x2e4c741821102f7 0xcc7fc90ad1e36 0x181400490111032)) (q (w 0x15f410a8ead005e 0x3caa108c0190402 0x8a45cd8ba50332 0x8220ccc605159a) (w 0x1bb4108819902f6 0x15f400280091032 0x3c6c5c98e832022 0xbc7fc8605215a))) (q (q (w 0x6410a8ead0066 0x1c73740198402 0xbc40c86ed0332 0x3a0c85680091d5a) (w 0x143029011042a 0x32a42eb83fe805f 0x854756802f0c0a 0xce13789bc805f)) (q (w 0x18144f68acf1401 0x2fac116858482f7 0x1b5476f8ad102f6 0x26ba0bdc6050c4e) (w 0x2b5c5db89c110de 0x5ec42e8865157e 0xc4465881dd0066 0x647fc8605062e)))) (q (q (q (w 0x2ce42854033805e 0x18944c983db1dbe 0x3d45308657209e 0x265400c8ac5042a) (w 0xcc01789a71ff2 0x2acc76f899282f7 0x2fd442a80e110ba 0x265400c86a302f6)) (q (w 0xbc01989a71ff2 0x19c44b781dc82f7 0x26540bd89a30212 0x3fe40048033134e) (w 0x26fa019c02f0032 0xc5c18881dd17d6 0xcc52b84ed134a 0xbc7fc8627000e))) (q (q (w 0x2acc0f089fc8067 0x17fc42a8ef31056 0x23040848a53000a 0x189c2768a5717d6) (w 0x1c01780191ff2 0x42419389be8213 0x302c06c4109800e 0x1c0178a570c0a)) (q (w 0x189c276810903ba 0x206c78e40d99ff2 0x1c0178a5701b2 0x13b408481dd01ea) (w 0xcc36b8ff90c4e 0x1c74d8a0e805f 0xce0178ff901b6 0x6436b8815134d))))) (q (q (q (q (w 0x195c1ed81b101b6 0xbc2f982151bf2 0x2edc0ee40338066 0x26fc6f2882b155a) (w 0x64003803314ae 0x8546fc86570362 0xb200cc02f063a 0xc64016402f810e)) (q (w 0xd601a8efe8067 0xde01b8d2f132d 0x2fda043cc150fc5 0x403640d98cae) (w 0x3c4401640db8266 0x5ee0548fdc8213 0x29bc43387eb041d 0x6664328ad710ba))) (q (q (w 0xb20d8c6d71331 0x8ac016407580ea 0x786109802c83bb 0x2652100c88b07c5) (w 0x2afc107c6d70a0e 0x4dc09f89e68423 0x896112802c8427 0x28e2114cdf31471)) (q (w 0xc44016422b8056 0x8d6196802c845b 0x265211ecc970e21 0x1c02120cef90db6) (w 0x2672122c36b0b22 0x121c35c42498da6 0x1c0d88a2c849b 0x1c8c7348528849f)))) (q (q (q (w 0x28b42eb8ddb1452 0x177434887fb000e 0x1c5168e8b049e 0x1cac57c8838849f) (w 0x93e127802c84c7 0x28a2133c6951d6d 0xe841e5426b9622 0x1754509426d8e7a)) (q (w 0x70c0ec88fd04e7 0x18fc3248a4284eb 0xa762a68fa2852f 0x2db447f81c31169) (w 0x74c0e588c48543 0x2c5c84e88b4855b 0x71e76d81c68563 0xb1e48481c31181))) (q (q (w 0x2302113c2270059 0x215a168c8e5039e 0x2e4472090ab04f6 0x25443028b7d1cf6) (w 0x9ee48b8a5b139a 0x9ea169c6e90fa9 0x27344a88f990032 0x177416b401994b6)) (q (w 0x33142f7427b8bae 0x217216ac1cb1342 0x63407a86e30422 0x54c4c689950c92) (w 0x3e6c895898c82a7 0xf6c7564211934a 0x302420285090406 0x219c42e8c0b157e))))))) (q (q (q (q (q (q (w 0x267410880f50dc6 0x2694324842d0da6 0x54c2be858902aa 0xa8a0a9c995134a) (w 0x63c5cb883100de 0x26c0f281b50326 0x5dc829802c836b 0x1bc05280bd036e)) (q (w 0x6d404d813d03ca 0x245c2ec85df1f72 0xe1c0bd833080df 0x7a45aa807b0a96) (w 0x215a03dc13d03ca 0x6040c7807b02ea 0x79448b806f1062 0x17642ef8fb90136))) (q (q (w 0x5dc0b3817880df 0x6ac0c980ff1062 0x26c0378381057e 0x79448b85df1f72) (w 0x4d4436406f8bb2 0x155c74a8ea50bee 0x4414234810d134a 0x1bc0f28917132e)) (q (w 0x1ee232838880df 0x2962dc85a51f71 0xb205ec5b709c1 0x17c68440ff8486) (w 0x43fc0ff8826826b 0xc64657885882cf 0xb40b38949000e 0x3b4427851e82cf)))) (q (q (q (w 0x4c0b3417581c2 0x5de2e683be82cf 0x1a120a1c14d0285 0x11848a54179822a) (w 0x63e2a68c8282f7 0x3dea0c9c64d0b2d 0x70c71941ab8c96 0x35e06b875e836b)) (q (w 0x2220dbc3d11b31 0xf3c1f440898a92 0x7fe398830c83d3 0x29ca108c36118a5) (w 0x132c34942438b02 0xa3614682908547 0x2132148c1df099d 0x197c1f642e18e5e))) (q (q (w 0x2460ec809085df 0x43a079c0f32061 0x1c13e410f8a9a 0xb0e161802c84fb) (w 0xb2162c2c50059 0xb3401642cb8596 0xb3e167802c859b 0xb215ec2bd0059)) (q (w 0x22c01642bb8576 0x236046802c8117 0xb2040c0810059 0x1c4016407d80fa) (w 0x1e603c802c80e3 0xb217ac3170059 0x85401642238446 0x216042802c842b))))) (q (q (q (q (w 0xb211fc23f0059 0xbdc0164237846e 0xbde2c085ea805b 0x437217dc1e10c41) (w 0x79c31843098242 0x21640f38d368617 0x18ac36b86d310ae 0xf54316430d87b2)) (q (w 0xf64315869115ee 0x1c8998858861f 0x34aa186c30d13ce 0x7c175431183b2) (w 0xc66078815f062f 0x39546538fad1901 0x16147a090128637 0x1a4475b431d8636))) (q (q (w 0xc744f186390b0a 0x1e943b4431b8636 0x1b8c0f3831a863b 0x3a445228b1310ba) (w 0x7ea18dc0ed0da6 0x309c5c741fb86ce 0x44744d6431f872e 0x1f6412a89c11362)) (q (w 0xb1415e82588643 0xc9e25e85ec864b 0x295c27f85e10d8d 0x2c2c69d87c68653) (w 0xcae27885b70a76 0x312c2f78d070941 0x16c2196c1a70f06 0x12f47f4432f8e5e)))) (q (q (q (w 0x1e1c3ce85ef065a 0x5743c888350f06 0x45428f432d838a 0x283c198c4f107fa) (w 0x28a19ac4611a82 0xfec3124045808a 0x13c418040a38cde 0x1d3c16580c68603)) (q (w 0x5740af81b900be 0x4c417587cb0f1e 0xfec1808734866f 0x2a5a1a0c54f0b4e) (w 0x1a2408b42bf857e 0x3043b98898822f 0xc2c213805100aa 0x8fc529860508c2))) (q (q (w 0x7dc52b86dd134a 0xbec31086570cf2 0x1534230857b1f56 0x169c1808605143e) (w 0x153c1a0846502f6 0x12c061434d87f6 0x1d3c583404b818e 0x29f40cb82bf06a6)) (q (w 0x239427a83d703de 0xcdc07080ed0a3e 0x80c10a822d134a 0xbec310867903ee) (w 0xd344df857b1f56 0x287c4a4854d08c2 0x23042d383fb0602 0x11940bd854f0aa2)))))) (q (q (q (q (q (w 0x4132061c3410c0a 0x14402a89bf017e 0x2694185822d084e 0x3eac33c81f71ca6) (w 0x11940bd84610af6 0xd0406181b90c0a 0x169c1fd83011182 0x1462a7854d0aa2)) (q (w 0xc3202ac0230419 0x30e08a80bf820a 0x350a082c35d1f09 0x65e33c8b9302fa) (w 0x14ec69d80bf0a41 0x39417540bf89e2 0x15a435b886a83df 0xafe7de8e3a841b))) (q (q (w 0x11dc5a788851451 0xcde11990fa8603 0x106c2ee85d704d5 0x9ae31e808d144a) (w 0x26621a0c0d51365 0x121c38c434d8db6 0x6f40b7818486df 0x6f615580fe82df)) (q (w 0xdd620f81dd0c65 0x2d0a1bbcddd1bf9 0x12c21bcc605042a 0x1b5c4cc90f90836) (w 0x27c406a8a2d1266 0x1464456845286ff 0x175c5148e9307de 0x1c121c0c5dd09e2)))) (q (q (q (w 0xb6c698841b0c0e 0x2c142d580310d42 0x149c1c0841d0af2 0xc62ee84f11266) (w 0xf721bfc37f1365 0x1e410685dd07de 0xb3c0e340318062 0x1360268ca2838f)) (q (w 0x4e673b80070271 0x27c2106c36111ed 0x18f43208a2b011e 0xdba1c0ca2515de) (w 0x28a433986b905c2 0x177449986910bae 0x143424384d686df 0x1ba433982d30e22))) (q (q (w 0x3a2c1b790f8870b 0x3c0b3436f945e 0xb8438c41678012 0x1a442eb89bb0ce6) (w 0xc9437d43898bba 0x1a4417c83ab16ea 0x93438c439f8f92 0xe22126c6730716)) (q (w 0xe7c1db824d0b72 0x175c2f087c90bba 0xdd2126c3850d22 0xb2422543898d22) (w 0x23c64042c982ce 0x89480a439f8c72 0x175c03f8a828743 0x198a03fc54504a6))))) (q (q (q (q (w 0x2a0c38a848f06e2 0xdc6374855d127e 0x2c00880150619 0x1aec5c586c08017) (w 0x89434a82bd0c66 0x5619286be8023 0x435c33781e10c49 0xe8e0948902857b)) (q (w 0xe9626f86770d7d 0x26004800f0619 0x3e16f811b21f9 0x2a004c0130011) (w 0x4e0c785d10b8e 0x63e33d817d0c3d 0x1d603a80810619 0x29044fa91231205))) (q (q (w 0x17843698a25136e 0x268c0a988a68103 0xeb637089991326 0x281c45c8f6d1461) (w 0x406a1d7c6d313ea 0x240a1d8c4990eb2 0x27d450388b9033a 0x1e4456b86d313ae)) (q (w 0x2f64371886710ca 0x23cc0e280fa876f 0x43e207dc9af1152 0x148c12385e1076e) (w 0x27bc0ce8a00876f 0xbd412443bf9396 0xf2636989028783 0x1d1209cc1391425)))) (q (q (q (w 0x3e240698d190736 0x22941e083b68797 0xf36622845e876f 0x140403543cf947e) (w 0xede36b83b680d7 0xf461b085891791 0x29403743d3a026 0x1be467888311e2)) (q (w 0x74c0ed85dd05ea 0xbd423443d58396 0x176c00543d587aa 0xb0452743d98bc6) (w 0xf0636b83c087bb 0x1b4c1d78df511bd 0x1ba42ee85d70016 0x1b8c42e8abf0e5e))) (q (q (w 0x23f419783d8875f 0x11a445983bf0c06 0x1e4436a8247075e 0x1b8c4328ad710ce) (w 0x3d8436b86f502ce 0x1b8c4338c0b076e 0xe1400543af8782 0xe1639785dd0bae)) (q (w 0x22940b3c6f502ce 0xa821d7c3b7075e 0xf0445283d30bc2 0x73412443af875e) (w 0x11a21e9c6d7077f 0xf4a1f1c6d7039a 0x415c72343af875e 0x1cbc2ee800b1bea))))))))) (q (q (q (q (q (q (q (q (w 0x401a1e9c9f30dd2 0x175c1e943e997d6 0x285c32089ee87a7 0xfa464087dd07a6) (w 0x73436b8cc287a7 0xedc1e083af07a6 0x23bc28543af89b2 0x43d21dbc7cd173a)) (q (w 0x1cbc1b743af875e 0xebc87c436f945e 0x230c18d88e6875f 0x22942e683ae8637) (w 0xf4e4308506875f 0x268a1f4c6d70491 0x19cc00543ed839a 0x2ac00543f38bae))) (q (q (w 0x219c3c8819c8157 0x26721fcc86515ae 0xff636b86d3045a 0xeba1ffc6d71325) (w 0x1bdc34543af87fa 0x2a1fec5810b1a 0x1cbc2ee85d702b2 0x12f42f741598dd2)) (q (w 0xb541e683c68803 0x1edc80d839b072a 0x219c3f58f3d0802 0x1e0c42e8abf03f2) (w 0x1ee2202c86515ae 0x3cc3ac876d1252 0x332c684825d024e 0x22fc31482191466)))) (q (q (q (w 0x302c3c887eb080a 0x217455f81f910ce 0xa841e484078dc6 0xad466b43c9848e) (w 0x10b42f083c88823 0x3cc74743c98a46 0x100479e8d09100a 0x3ec47981c50f06)) (q (w 0x2afc0fc886515ae 0x22a407a86e310ba 0xf244de85e101f7 0xf042918247075e) (w 0x175c00543c9a1f2 0xcbe19784138bba 0x1ed220ac8a71186 0x49c747876d1252))) (q (q (w 0xcbc48544179996 0x974079841711e2 0x3d410c8a331a12 0x148c1238009082a) (w 0x219c60587910fd6 0x217455f81f907a2 0x3cc20b43d18dc6 0x342412e8219082b)) (q (w 0x17a444d84f9118a 0x148c12382a107a2 0x3d840fc87910fd6 0x217455f88671816) (w 0xfac3b443d18dc6 0x10b42f083d087d7 0xebc1e490f921ea 0x9c1f543c98782))))) (q (q (q (q (w 0x9e28385090b0e 0x28cc0b1801f082d 0x9c40d87eb0f22 0x275c60482e904ca) (w 0x86407a81d90c7a 0x11ea00fca7b108e 0x58c66581272062 0x1f2c3c78b311466)) (q (w 0x3d40ec8a7b003e 0x7c2f08d38803f 0x7e420a401f9fce 0x7e607a825d0432) (w 0x996522832f11bd 0xf4600486d31ec2 0x2cc43698ba304c9 0x2fac1e880090f96))) (q (q (w 0x148c123801f200e 0xf2487c90f50492 0x7e1e083af085a 0x7a132c1cb080d) (w 0x68200fc5cd0dae 0x7c26c43af8ada 0xf260e58404803f 0xf4a00fc01f1149)) (q (w 0x7c1df43d18412 0xefe1f28d4c803f 0x1da00fc6d7003d 0x189430f83db0d9a) (w 0x1e642c6819880ef 0x76418884c31a8a 0x666371885d14c6 0x2afc4d381e3076d)))) (q (q (q (w 0x29484843b790ba 0x3f1445383b70a8a 0x242c0e288c2876f 0x175c169800a87a7) (w 0xf9610b87330a8a 0x28cc200878319d9 0x2b5c4338791038a 0x3a41df8d1110ca)) (q (w 0x267c4cc899b114e 0x298c4338c0b110e 0x7a1dfc6e310ba 0x27200fc3e9045a) (w 0x2194605880115ae 0x2ff476f886710ba 0x26344d189991336 0x1ba04ec8871326))) (q (q (w 0x3d844d386e91e0e 0x302c42a8ad710a2 0x219443183c91952 0x3b7c302886710ba) (w 0x26644538f99013a 0x264c4cf898d1346 0x18c421284b480df 0x1ba029c0530c5e)) (q (w 0xeb2037c01f0dae 0x39bc03781550dae 0x2c3444e406f8dc2 0x230c1e486e90466) (w 0x302c42a8f611136 0x3b7c45f886710ba 0x32a417a88af117e 0x148c123860517d2)))))) (q (q (q (q (q (w 0xf243e1409d85f2 0x275437182f5117e 0x91c00f8009013a 0x22d204ec2f90a46) (w 0x27604e83eb85ea 0xbe404e8ac31151 0x80c0de409d80de 0x4cc03681ef1e2e)) (q (w 0x17c12383c90822 0x3cc43188510082 0x219c605885d157e 0x238c1198196837b) (w 0x1dbc3c081bd04de 0x2a3c07982d7063a 0x21746058abf0bae 0x1b8c6848ec510ce))) (q (q (w 0x55429182f90012 0x17745f4860901ea 0x18140f3862f0d0e 0x2e20dec1d9003e) (w 0x18140c785290696 0x9be0f3898517d2 0x9bc5f58e550379 0x28ba0dec009003e)) (q (w 0x6f44f88a2b02a2 0x54600f800904de 0x91c1e4912b1ac1 0x275437182f90a46) (w 0x3db451b41bd82a2 0x217455f81bd13f6 0x6f60a889d50dc6 0x6f44f88c251445)))) (q (q (q (w 0x2754371885d157e 0x30620a8c0f502a2 0x26f44d98edf07f2 0x2740a889a9135a) (w 0x1bc17c8523048e 0x54617a88b2813b 0x374450e41bd8daa 0x7645f587dd05ca)) (q (w 0x32840de8e8b02aa 0x1be00f806f013a 0x1b84737809d8b9a 0x342420b8ec4863b) (w 0x142e382308697 0x18bc792869b001a 0x7c0f38605130a 0xf7c3538150800b))) (q (q (w 0x3b7c42e8005142a 0xc7404e89ef143a 0x145a002c06f0daa 0x2e54187800d842a) (w 0x63c005825909ee 0x8940ee86051722 0x2fac0d8406f9e82 0x2c4416b409d9b3a)) (q (w 0x15242eb85dd02a3 0xcca10ac41b011a 0x2272118c2150dc2 0x99645a8b2704ca) (w 0x9a18ec895060d 0x2c4c55f8c090c1e 0x3b140ae90a90f12 0x99407a831d023e))))) (q (q (q (q (w 0x3d0436689270542 0xbe40f3830b048e 0x106c291842d0462 0x249c07d4027842a) (w 0xc2c7a086cd212e 0x26f44d9880903ce 0x106c10a80271372 0x3854013c01f000a)) (q (w 0xbd401388cc81f7 0x341eb423181f6 0x2e4405c800b09f6 0x284c5f58585031e) (w 0x2fa43f78e410daa 0x7c00280090c0a 0x3611880fb004e 0x3fc44782c30171))) (q (q (w 0x29dc1018f070d3a 0xc1c0f786cd0d9e 0x17c020811f028a 0x342476286e90766) (w 0x21442c288fd1f26 0x1e446058a6315ae 0x218c0a583c903b2 0x2854433885d10ca)) (q (w 0x284c4e58a19143a 0xbe400486d50dc6 0x52e07a801f03ce 0x2fac3ee83391439) (w 0x8c4006814b2152 0x9c650802701f6 0x1b8417a8e6e801b 0x3ee00685cd004f)))) (q (q (q (w 0x18720a5cb9102ed 0x142463283db0cae 0x1f2c6058b3110ea 0x52c2c2836105d2) (w 0x7c2e686d50c0a 0xd2c47e414b81ea 0x28644e585d504ea 0x1b8c43387910fd6)) (q (w 0x8647d080e90daa 0x190c37188671816 0x22cc07a814b142a 0x173450e842d01f6) (w 0xbcc00686d5000a 0x16370800d0b9a 0x1882006c8031cf1 0xb9c281820307b6))) (q (q (w 0x21d44388c0b15c6 0xd844cc81e30dfa 0x79c3028d9d0dae 0x7c002800d1f5a) (w 0x1fac131800a81d3 0x177439788670bae 0x269c37183d50dd2 0x7c34889d91332)) (q (w 0x20e40e3826281f7 0x1cbc2eb85e10016 0x3ea0a5c6e90bba 0x52a07dc2f50dae) (w 0x22dc4618647166e 0x7c34880fb115e 0x2ff40f18ba881f7 0xc1a0e3c6f51332))))))) (q (q (q (q (q (q (w 0x6bc6928a770a6a 0x1b5c0e381e705ea 0x1a4407480fb06c2 0x272074c01f000a) (w 0x7c7d6800d03ce 0x1b8c1fc8d10801b 0x221c4ec89931332 0x1b8a04ec523048e)) (q (w 0x27fc653890b07f2 0x93c493867513d2 0x91c04e81e714ee 0x27636b85230d22) (w 0x3404e8beb049d 0x7c002800901d2 0x27636b8b74801b 0x3a600f80051f5a))) (q (q (w 0x177412685d71375 0x3ee35189c11a0a 0x191c07d8b511d81 0x26b44d980e9136a) (w 0x7c0028009001a 0x30f41048086801b 0x269c4cc81590296 0x3adc0f386d70012)) (q (w 0x7c0028691001a 0x3a64bc8998810f 0x3adc0f380870dae 0x1400681070d22) (w 0x3475b809d003e 0x3600f80050d22 0x1b842c286751cdd 0x3852043c01f0012)))) (q (q (q (w 0x21c09c8beb037a 0x34650800d000a 0x5dc16283a4801b 0x79c31786c509d2) (w 0x3854043c73b0d22 0x1400685cd0daa 0x229a002c009003e 0x264c0a980050106)) (q (w 0x1411686e11346 0x341168998801b 0x16f2006c6d7000a 0x2a7c16985d70466) (w 0x1ccc2ee8009214e 0x27418589a6813b 0x27341df409d8c0a 0x10b43d48215013a))) (q (q (w 0x14006841b045a 0x344204ec6d7003e 0x2afc41585f1038a 0xedc371820f0d4a) (w 0x229c4678b9d1782 0x10b43d480091f8a 0x854002822d16c6 0x27436b8589003e)) (q (w 0x1411681b1001a 0x141168468801b 0x2da006c6d7001a 0x1a4439e88390826) (w 0x1400f800d059a 0x342e680b6801b 0x276016800d800a 0x3404e81cd0759))))) (q (q (q (q (w 0x1814720806e816f 0x14c25b80ac80df 0x3cec14886ad0d5e 0x77487d85110cae) (w 0x18c4343869d0466 0xe1c20d8d0b1c82 0x42f2056c06f0116 0x195c2f78ccb0c32)) (q (w 0x15f42bf90fb1a22 0x3b1468485070082 0x7644438523048e 0x219c3c88999131a) (w 0x2b5c42e8a63157e 0xcda07dc6e310ca 0x185431986570d36 0x38414f8203046e))) (q (q (w 0x266c05686cd01f6 0xf44441838700de 0x298c56b88511e0e 0x21744328863157e) (w 0x266445380190dc6 0x2437481cd131a 0x85420d800d07da 0x269a00cc01f016e)) (q (w 0x3400c80ad839a 0x26b447589b48033 0x195c1ed8814816f 0x18140f0861f0c42) (w 0x2f047b386e281f7 0x26640f180fb139a 0x7c00c81cd0dea 0x35dc42e4019801a)))) (q (q (q (w 0x3ec4ec8bfd0dc6 0x266a07dc99903c6 0x7640f18f0902ca 0x26344cc88a701f6) (w 0xe14056809d039a 0x3400f80090032 0x26416180c68033 0x1b5c00c409983be)) (q (w 0x27600683e28033 0x36006818d0032 0x1cf434888390825 0x8b47374019859a) (w 0x2742e6800c815b 0x241378e9a801b 0x2760068a11003e 0x27b417a912b1161))) (q (q (w 0x3a6c0068a03141a 0x11e207dc00d135e 0x1ab435784b70556 0x2bc87d808b0cae) (w 0x2f44468147029e 0x3c1c18e8927172e 0x2a3c366868711ae 0x17741858e5f0c66)) (q (w 0x2834501800903ce 0x219c6058a110dd2 0x218c428886515ae 0x26bc04e89eb0dc6) (w 0x3ec10a88b10836 0x3474d800d003e 0x66456b8400813b 0x1b8c1ca839b10ca)))))) (q (q (q (q (q (w 0x22c450289eb21b6 0x448c4f682151e82 0x79c2f088fb0396 0x28344e38a09003e) (w 0x2741b08e9b001a 0x313400689af1406 0x8b474d409d801a 0xf2a04ec09d001a)) (q (w 0x28443f58a6f15ae 0x23ec433885d10ca 0x249c0ec86e30cea 0x29dc45889ed13be) (w 0x79c17a8fad1d6e 0x280c4e38a090012 0x27400c89af0d22 0x3474d800d003e))) (q (q (w 0x280200fc00d189a 0x3400f86d50b9a 0xba463e8054803f 0x25d441087a705ce) (w 0x19241b081c301a6 0x29bc4338c0b0fd6 0x73202acedf10ba 0x360068e9b003e)) (q (w 0xed405482bb0551 0x95a00fc69d044a 0x714454405380a6 0xb645f8409d9832) (w 0x3a246cd87b68153 0x120438040af8f06 0x3ee2c48a6f1aee 0x35dc380802508f9)))) (q (q (q (w 0x962c48a6f060a 0x2be1ca80af0f71 0x3d2a09cc35b0df9 0x48c718414b8e5e) (w 0xbe4443875902da 0x54e749827a829f 0x18aa0b2c0691ef9 0xf3a03ec07100fa)) (q (w 0x114a0b6cd1905ee 0x22b4582862b00f2 0x15a428c86b70292 0xfbc29d821709e2) (w 0x21441fe419985ae 0x7646e8894e835f 0x34641e741bd908e 0x35840b689fe838f))) (q (q (w 0x3bbc6e884bd1386 0xec20b6c1d90bde 0x97476281dd8242 0x1b8c4338c0b0fd6) (w 0x58c093806703df 0x1b8c43387911d8a 0x15f471d80be8413 0x373c5e4889b041f)) (q (w 0x22d446182a106c2 0x339210cc53b1152 0x2d2c29b82318da6 0x157c0ae831b023e) (w 0x17ac2be852101c2 0x219c432879115ae 0x14ec69d842d0dc6 0x93617a83ef09e2))))) (q (q (q (q (w 0x2d2c3ef81491ff9 0x932127ccf51fa2 0x2342126c2f50542 0x2745a585eb041e) (w 0x219456b824d1382 0x86429d824f0dc6 0xb5c1f7821705ea 0x17842ee85d70332)) (q (w 0x341f4808102a6 0x2b5c6b74081a1f2 0x1b6c4d1419990ca 0x85e0f5848a841f) (w 0x15ea10ccc7d2031 0x1f0a126c2d70cf2 0x22d445488bf2246 0x996069874484c7))) (q (q (w 0x175c5828b251a65 0x242ee853b057e 0x29bc56b826484df 0x21941ca839b0fd6) (w 0x1b8c890886710ba 0x23c41b081cb04cb 0x221c1238993131a 0x2d2c79088de84eb)) (q (w 0x1b5c4ec429184de 0x45608a8ab68553 0x8f2131c263115d 0x14fc7a342bf80fe) (w 0x37444d142c3801a 0x263457e81cb058b 0x344cc89a71a22 0x17742eb800b0b9a)))) (q (q (q (w 0x1ccc15f42d38dae 0x13c43748afd0b66 0xb0c1698d9d0012 0x17742eb800b001a) (w 0xb0e0e282c4857f 0x26644d38d1115fa 0x175c00585cd001a 0x181c1b842c58bba)) (q (w 0x16cc399827700fe 0x9de00484f115fa 0xafe15f86d70589 0x22744549123117d) (w 0x1c7c49142c5916a 0x1b3416e862d167e 0x16c295852d060e 0x17742eb800b0b66))) (q (q (w 0x3c18342d38012 0x389470d85ad028e 0x2040f382d30a36 0x16cc116805b05ea) (w 0x173400684f115fa 0x242ee85d70016 0xb6617a82be801f 0xc3a179d0d71a1d)) (q (w 0x14ac21281791d4a 0x16d480981e71a4a 0x374452a82d90636 0x175c005800d0396) (w 0x3c5178cff0bba 0x404a16cc5cd057e 0xf4c6e88a550032 0x28bc16c89c105ea)))))))) (q (q (q (q (q (q (w 0x17842e682bf001e 0x3c0e682be801f 0x26647cc8274801f 0x10b400782bf8dae) (w 0xb662e685e10a46 0x9d44ec817b1985 0xb6413ac6d71332 0x17842e6800d0a46)) (q (w 0x10b42ee85d70016 0x1b5c1d382d9801e 0x26641618d108637 0xc6c161c6d70b9a) (w 0xc6c00c83e88637 0xbd413142d985b2 0xb6411682638b9a 0xd84132431b885a))) (q (q (w 0x18840be80b884cb 0x27545f4860521ae 0x26f218ec009001a 0x7146e889e104ca) (w 0x30640b68906866f 0x21943f58ad7066e 0x20418e86e310ce 0x17742eb85e109e2)) (q (w 0x91c00786f5085a 0xc6c29182d905f2 0xb64116800d0b9a 0x15411689b282db) (w 0xc6c0b688ff1456 0x91c00785e10b9a 0x5b629182d905f2 0x6b218dc2a104c9)))) (q (q (q (w 0xc6c0d6d08b02f6 0x173400682f51152 0x17742eb800b0bc2 0xbe4123800f085a) (w 0x7d40b6852305b2 0xc6c17a889c8637 0x247218dc2d90bc2 0x34ac68c80d30736)) (q (w 0x1fac1b082652242 0x1b8c42e8a6f10ce 0x27cc337857a84cb 0x175c005800d054a) (w 0xc9441c42a58bba 0x3d7c39487230756 0x175c00582a50d9a 0xa9600482270bba))) (q (q (w 0x130c14384b90f81 0x436c69580d30bde 0x23d460c83610542 0x2c23985e10b9a) (w 0x91c00785dd0bae 0x1a8c29182d905f2 0x219c3f5815502da 0x2b5c6d9885d14de)) (q (w 0xcde18d86e310ca 0x584072812702ad 0x43720abc1c502c6 0x20140ab80670752) (w 0x366c17b82651352 0x21943c88ad71b66 0x9960e286e310ce 0x29bc3f480d30195))))) (q (q (q (q (w 0x55c42087890f1e 0x17bc6cd843b0f62 0x7141b084c30c8e 0x31941cd81aa8197) (w 0x29bc7c48d1901a6 0x71441a882b0fd6 0x275c0bd89d28357 0x191c0d580ca8673)) (q (w 0x32c24f90088197 0x99432086470672 0x1a8c216800b08e6 0x27440bd89028197) (w 0xc6c06583370c82 0x175c00585e1001a 0x91c007842d0bba 0x5b429182d905f2))) (q (q (w 0x6ae2e683ea8197 0x2dbc58180f11d1d 0x208476387bd0572 0x1e4453783c701a6) (w 0x219c42e839b0fd6 0x70c1b086e312ea 0x191c0bd8a2284cb 0x26cc0d582650702)) (q (w 0x3406589cf11fe 0x175c00585e10b9a 0xbe4123800f0bba 0x5b4351852305b2) (w 0x3992065c2d9045a 0x446278853f0222 0x17340e682c30589 0x2c06581110bc2)))) (q (q (q (w 0x5b600685dd0bae 0xb3c24786bd200d 0x16d443c84b71a1e 0x226c77485ef08ee) (w 0x1b8c432819915ae 0x22a444e81ad0396 0x444007842d0bc2 0x175c00580cb02da)) (q (w 0x9220bdc00d0bba 0xb3c287848f0d7a 0x2c36b8883119e 0x30ec00685dd0bae) (w 0x17ac2be85ef096e 0x714371886515ae 0x1b8c4328ad71b66 0x5ec065816d001e))) (q (q (w 0x2c15e82a8801f 0x5ee00685dd0bae 0x5ec00786d71a21 0x734065816d085a) (w 0x7344cc400f8196 0x32c2e6800f0dae 0x3c065818c801f 0x32e0ec809c801f)) (q (w 0x22ba0b6c2a11151 0xc3a0bdc8c31d26 0x14947328e250202 0x666278817b0a7e) (w 0x1eec3de8cc50571 0x34ac4ba839b1d8e 0xd8468c80d31f1a 0x217453788670fd6)))))) (q (w 0x1b8c4328ad705ee 0x22a429d834481a7 0xb0406988d1135a 0x17bc2be81991b9e) (w 0x21945378ad70bd6 0x3404086e310ba 0x175c00584730b9a 0x6660fa800f0bba)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805979735667294212),(2,954868682239680565),(3,2040039),(4,163),(5,14631420108),(6,1736825),(7,14429397065),(8,633898146417930431326113570884),(9,1153045213960806560),(10,77380144857966262831497378),(11,46525048839010822730981764006708133892),(12,132506655056065),(13,71947000852865516886935463218454405140),(14,1261025489527685125),(15,127005338362001),(16,13023815693936053395461),(18,8458074323586180646774985300869164),(19,14362550393),(20,14647012062339038109700),(21,1117018615965098104),(22,1253428),(23,10268844169),(24,554662427527168882057367257140),(25,2039991),(26,16711860310),(27,1139534415145738326),(28,76473745654667421163258044),(29,126458064961591),(34,9961593105865477586959),(35,10330505465492771381255),(37,7674638256168252833927),(38,972895731307323527),(39,100065759518744),(40,8449622214986440482936),(41,21925100603686456501666625015616352018984261001352),(42,2535600816102031307675343092178969),(43,69823509836049005923197063),(44,896320791733747847),(45,1139531664823083170),(48,309519165776233375327597371445),(50,10330559504839539302405),(53,263427633130023608340559312185215495271380033573396484),(55,9335092958719467135138),(56,9731907719),(57,9298276031765579112568),(58,10268852361),(59,841870561786871402707760619572),(60,13490004103),(61,626459623230327427493937692812),(62,131951194415241),(63,633901773527673923950700142754),(64,8855473106454612279417),(65,1581209),(66,13490004101),(67,8892371098749266837590),(68,532374972757682964120619630737),(69,13490069641),(70,13490135177),(71,132506520821961),(72,29318849481633906582274068),(73,1207024624592855044),(75,71334740884036637108084869),(76,7674624744820420255880),(78,7932964726392956125217),(79,66801047699485813583093813),(81,1085493418573537444),(82,9335047910076594757686),(84,1017933926738911284),(85,981896879624298639),(86,16644751553),(87,3925075450783577785286405647814001984174030879),(89,11806281034482084618249),(90,3210116310531607601177),(91,564561111289226873199542313024),(92,8338874177855457427618),(93,1387144423317872660),(94,1139532215585316948),(95,544758604907589913963547304068),(97,117108525670534),(101,7932964726392955871257),(104,2039860),(105,1393961289188134235496064928463395720947564575),(106,2040001),(107,124259512000659),(108,71633024271780577085620256),(109,46196027622608640038621168621785784326),(110,10330469445491778330632),(111,9335169477575558488117),(116,554652149333016023876988485685),(119,13171430178925127639065),(121,1531270604227944453),(125,8458666062854410707669097753575468),(126,207993875794555023565875363844),(127,96768164659336),(129,86321663205428),(130,11806425149670294986797),(131,1085494518219350169),(132,130857387729079),(133,5192923331761462150471320662720669),(135,4645228938752690245300226041774133),(136,968391031631585332),(137,86321663090740),(138,8449599695888791609477),(139,111225344855152483705151561),(140,1265570875899158596),(141,5756068780064155664437),(142,279804977834523933116106801160),(150,37782068079683264107937804),(151,136904230830134),(154,5054952868928081305620),(156,1711436584052023349),(157,1116980129031184504),(161,824246153117728854),(162,212945636025492529259076435972),(163,1080982120351064196),(164,1080985420899664029),(165,1139543212245516464),(167,8215069165220513699564082417418244),(168,72543592930184670547067016),(169,1139542661550219465),(171,479164097754709434170390439894148186316808),(172,9335137987018219602077),(173,37783101282034714451451936),(178,2271810634803806764752606127603721),(179,139104395911220),(180,5192923328738741700998736051929141),(182,8265006123021953671192),(183,25942836127355921462632722268036149248402267545620),(184,1139537709519003701),(186,626462042926857258339456458773),(187,15101165654),(188,8043753310768690602117),(189,64987622040583213226197016),(190,15369347237),(192,626464157218677831915835392145),(196,32071438932075830553002294662636150905),(198,1581108),(199,139103590695085),(200,1121514519011033236),(201,4095636594410358423596),(203,626466879220494582565567742109),(204,39881201067017810225244374195882942488),(205,837769598262722613),(206,7140101458947501073167453675315225),(209,126457260597391),(212,2150175606465101724096830399414301),(215,4739078514648672952913756274100571299570466860),(216,123157517115488),(217,37783101264009320020279328),(218,11806208971389683359769),(219,252565763055637102942576877574),(222,72544035579938109313785881),(227,29231426697018210614844962595620083348570378592281),(230,1499188),(238,29231292883012466368212186667717929857543634468868),(240,15369281588),(241,9298113876332685008950),(243,15503646887),(244,262470492258846274375459053589),(247,11053866268715675176345957795883066567569577132036),(248,13134568225872584286281),(249,5756068751473296187416),(251,138554573168781),(252,254447438494006092497924071500942832394249528083144713),(253,2535581006945266016906080780754964),(254,9298199461219823001693),(255,76473450461724046647369814),(256,1080973871396167761),(259,4612194981816908029997),(260,1349348909755331459756506900521918566605463572),(261,60147638608557099930869782),(262,309511307094160942554939645977),(263,131953610063975),(264,1878069768452743188),(265,9150553418602596302968),(266,1080990918591979673),(267,39881383643390443759082513017571754120),(268,517280375533245178580447869423022504034310),(269,3726571094801333297157),(270,1026915284114505781),(272,32040297616812779986280454),(273,11745419399),(274,15503581351),(275,12282290311),(276,126039667306772343313571913),(277,1117009819066105956),(278,1581239),(279,8052809881137044388154088483864581),(280,7932996253790981652508),(281,1139542661952815261),(282,2039961),(283,1368229),(284,5030592245342030360152408532910228),(285,2398355985198288732180),(286,5192923331761425220960975106777298),(287,1450149),(288,136903425581140),(289,563009333559517216),(290,14020088505352818434077),(291,7181353014),(293,32038858770779428822024222),(294,76473413559229249998201038),(295,2810220604306768741064265628520691115869249561),(296,1085494516742807714),(297,1139542661952872654),(298,136902150586440),(299,39881383643390443131807643919503704200),(300,102266259734690),(302,96725429056282854917668884),(305,72543482177654936461844504),(306,170161290305797828916345393786474832584729),(307,8892371093252916764838),(308,10330505474288394600455),(309,4543794606302124543764161115267168),(310,72844901921767358175920288),(311,968391031363526813),(312,105016045478050),(313,117658415267926),(314,22016366392520579444070171117875528145183546458165),(315,9335020892328665030838),(316,8052809881137044388154088483897365),(317,16107888844),(318,4685803659666402590403015107346552),(319,5111761502976050173704969630416949),(320,235299515310100),(324,86440004095051986280595478),(326,279805884528803071295477833760),(328,2564896071076976594832522553566364879414534169),(330,99136086640987943144570948),(331,1117019159009239113),(334,1013427027636887685),(335,846774597487591476),(336,1008893188150665249),(337,508960088569380881),(338,72845713632553642731970665),(342,711654509541597217),(344,1008892088639037473),(349,11879702673),(351,39881383628532745030109268451732930613),(355,9150296712871999447073),(356,76171219006814891258945660),(357,12953460881),(358,16174817457),(359,16174686353),(360,9150287705672744706081),(361,76473081463786680048083110),(362,479136350120297424051100846564795700592671),(363,131956026753228),(365,12013690932),(368,9335137999664952352930),(369,1035945575865442438),(370,69823362190011879207272501),(375,6653432572926306143529196893814833),(376,2535581006945450569919611258986521),(377,69219120722232883017269396),(378,1499289),(379,1585335794821455904),(381,125909249589300),(384,554662427453350380565204566068),(385,117112150016204),(386,1878069770600488980),(388,119988581118641326698717193),(389,127008761233591),(390,9798992004),(392,36573843402994766131363865),(394,29319845686869884097708052),(395,1387137823630499845),(396,11364455386439483572229),(398,4868350299068756476794078420213865),(399,67958505452747866653790152214800703496),(400,9187037056639573753920),(401,529902414494705247877689942041),(402,132503634845858),(403,12987016787981905813536),(404,1116980127084773461),(405,626472621212277855036726550648),(406,10323037385188706937245921688963361465001276784660),(407,9335137987017011642525),(408,8117535783463834329221),(409,1116998272919207989),(410,626472621212241802047096029268),(413,25692072022792769380810781),(416,136904230830144),(418,7969952819276588228761),(419,7933059331129169125523),(420,959348643239198744),(422,123157516968032),(423,1711436585461260333),(424,623989487615691908657435607188),(438,307041168527758110209454997532),(439,1085490663821090912),(441,842263300809064500),(442,130857387499655),(443,69521204589672051367919750),(444,127008962683013),(445,139101174472756),(446,869298643609600157),(447,554662427527168846319212625984),(448,8486511197329034125408),(449,851275997957562420),(451,139100905775156),(452,132506654941319),(453,7084410015748688412725),(454,187470759501844),(455,4169401060404111065105),(463,76171219002310186616430697),(464,132506655146159),(465,8486213898726302490647),(471,86441627606688856325406734),(480,15436292217),(486,2292174755704676234238833057022001),(492,1671327),(494,1711506409751666741),(498,9335133491116113404092),(499,1139540463332327612),(500,15436529785),(505,1139543212782444750),(507,1085494519158644788),(511,109963377582152),(512,1585329197751590944),(513,4612194978516762591264),(517,136901411913752),(532,1085494518219399334),(543,106691873013579375486484548),(548,96725429056282854917644313),(556,1013428127953821748),(559,15053020595190753755202),(563,1117003217701371920),(566,1135039612551176399),(571,117108525670452),(581,4868332964281059952614886513688712),(588,2150098845719631791801134525636612),(590,136353871921272),(597,7637744768020833730696),(609,563003285842657312),(612,594281042293027106009832898692),(618,307042076661112988414421516332),(627,2150158270771006149771421596925961),(630,116556286443604),(638,9445872513898733871156),(642,37782916796576828725043232),(647,8117535783463230349364),(658,8523368657784918974599),(687,4462664967283202742408972254486662),(688,1950141653927010324),(689,8117535783463565893684),(690,1130507972356915350),(692,968391031362986036),(701,8707894651365021622478),(711,855784545655636115),(713,136354877866039),(718,1121515609998917704),(726,1080981019094589574),(735,1135030266232471708),(740,1117016416337518712),(743,1134975282261442590),(765,4612122914324513988633),(766,1121517267924459716),(768,6420241645857945133108),(771,15436906723),(776,76472491149954224238117023),(789,131951194325124),(809,1139534415213011077),(814,1031448572971753524),(818,1711436584655921197),(821,563003284097843229),(826,1139543212379529378),(833,5756068781163868618805),(837,500914421643819640010504582637496452988972),(839,29319845709400527020957716),(848,1139532216055480416),(859,972894630654926900),(865,534854479835226631924347887669),(867,1139547059529613432),(879,702645114753835061),(882,9335020892328060756020),(892,1711436585126076507),(900,77380587548286188407505053),(927,8892303538159263228040),(930,58488567378209362339718681320772436000),(934,1751936540138848260),(935,9150485859658302169097),(937,1787965337157812228),(938,1873515038850056200),(939,1751958533056086060),(940,1823994134176776196),(941,3318039),(942,9150598487587574415480),(945,27808430103891370167156756),(946,1080987619922878612),(947,3579060207452397240342),(948,93098061459261193252405252),(949,414377898989232148),(950,21763099804354644795244548),(952,3318025),(955,3350799),(956,37782510914143669815861273),(958,279805883643336819066108297233),(961,1585320401255964704),(962,3514653),(965,3449113),(967,3514649),(968,3547417),(970,3318043),(971,27807507699133690547486740),(972,262470492037476332793191841836),(973,3547421),(974,3383583),(975,3514655),(976,3547423),(979,3252517),(980,131954348261448),(982,37783101313542317509124113),(983,30830043577577798159613956),(985,2515281262251981731506388558430236),(986,1783483730447679532),(987,14942340130748496445506),(988,1819512527466643500),(991,693321382484719265042930016276),(995,5030582340612753309935096401281144),(996,139104396042430),(999,154485410668564),(1001,3547447),(1003,534855084593338399711531925639),(1006,8322211925),(1007,1031445275377049801),(1013,3547457),(1014,3252549),(1015,1040455772226904199),(1018,8120696856),(1019,3318109),(1020,131955757621360),(1022,4612172464368527114300),(1023,257515709381282286892631638024),(1026,14610298737421724516418),(1029,8449599694788474675347),(1030,136352394838070),(1031,1396146124343336982),(1032,4612100385331395133472),(1033,34155733486841473699938324),(1038,2213847997219260776468),(1040,14610298723676822274079),(1052,1153054011731583152),(1057,1013427027905683604),(1060,37782510945682611908288544),(1064,3481969),(1076,3136216737647471829014),(1086,7084369465202650300469),(1091,1491011),(1092,1134992872366907445),(1098,1040449724913016998),(1099,66801047699544089108652085),(1106,15436791929),(1110,9298167940976811319452),(1117,77682670870730423319306313),(1124,1878069767647240212),(1126,117657945710616),(1136,1085494519158989007),(1167,1117012568181407864),(1176,74962293115141568198664312),(1178,382842804113686548),(1181,126458199482470),(1182,4612194975767178092576),(1183,77380587633869427754893516),(1190,12987070831176427577376),(1191,126457259958344),(1195,3578961113414436593686),(1203,11806353092076257017881),(1216,10330613570575056158737),(1218,127008962560166),(1223,9150490364358582894712),(1232,15089914069593136472110),(1261,3579060206902842753046),(1273,1035953272043544681),(1305,10330559516384881221654),(1306,139103389237426),(1310,4612122903329061986333),(1324,11806208974138932191261),(1326,5132068674705623946038599567777845),(1327,2892057),(1329,3416421),(1330,3210048738393241862152),(1333,3383607),(1334,1265545583842869270),(1335,3416445),(1336,114859759342597481028755488),(1339,130857387319462),(1340,194067829268500),(1350,1387177408263856153),(1351,1387144422915022873),(1353,10268639296),(1354,139104932954332),(1360,3121473),(1363,139104395952316),(1365,29319845718415974894657558),(1367,16980582616),(1374,141295566651456),(1375,3416405),(1376,66498779337617298539855896),(1380,37782916796576829731733536),(1387,3514721),(1388,2892097),(1396,10330469431197724491796),(1397,123314344747336099095494722),(1405,1139548159443697773),(1406,139104395894989),(1410,7933005284632488460420),(1414,5132068668962635871980456785469597),(1417,3416373),(1420,9445872508949925167261),(1421,1126024165952250003),(1427,8855464059666629992472),(1429,105015642783906),(1431,29319845709414273399390228),(1437,29319845709414272392757277),(1438,139103322153148),(1440,77380550699847784177729733),(1443,209460992057364),(1444,563000534983155732),(1445,563003283292266521),(1446,4612100396326712680473),(1447,7969952819276588228756),(1456,2398355985748044546068),(1459,136899398647832),(1465,1387164214124249093),(1467,3449161),(1469,279805884528888644087987830792),(1474,194072191664188),(1476,229256563884092),(1483,1139514621251829917),(1487,959367336615452819),(1488,1017933926738911415),(1493,3579082717203660242976),(1494,1531274456545533977),(1499,1585320401322909721),(1501,12987016787981905764384),(1508,563003285909766176),(1512,140754200223957),(1513,118211727753246),(1514,117661167575174),(1516,1080990367828877417),(1517,1445724207446794300),(1518,4612172442924828983328),(1524,127008962437295),(1525,4612122914324849532953),(1527,208923115102300),(1530,563000535318700052),(1531,34156213174255431157678112),(1534,8412616117598292582454),(1535,1441249191900200992),(1540,1387155418031357977),(1541,3547445),(1545,123159731503134),(1546,229254349103124),(1548,118210385412126),(1552,141303955292272),(1553,279804977834523939713378205728),(1554,1531279404348022804),(1558,29319845686869884097691656),(1560,864776896871931929),(1561,138555176222744),(1563,8855473093258928529472),(1568,228704928890912),(1573,19647332181193240051105812),(1576,140754468847806),(1577,229252201357332),(1580,186926976696405),(1584,37783101264017566357487648),(1592,515045321926098099812703469702),(1593,19647258394216945212899348),(1595,11806479192864883712025),(1597,9150553435095270719608),(1599,130568600713360667660787765),(1607,7379517371482253041727),(1608,5111721883152247919017174500581509),(1609,5030552625516973389041000359534712),(1620,127008761372879),(1626,106389641527147772022104089),(1632,3579051193653321211912),(1634,123314603042287727034376258),(1635,111225344864159682825822285),(1639,27808430045344575414018068),(1640,7932987261437885997188),(1645,911158024905821670478988050469),(1646,309519165702428384634585186336),(1648,12987016787981905797152),(1650,7932996253789706584092),(1651,15975159608603635302422),(1656,36558131129543863999906498686470004744),(1660,1878056576125411405),(1665,168797668150216573936684183442075429158916),(1668,4464580457792821952520),(1669,1071983720075550921),(1670,1085494518957662409),(1671,990910129817288852),(1672,118209714241566),(1674,122416283436329225825755142),(1675,108312969494662),(1678,1040449725718405270),(1679,11806425149670294814737),(1682,132506654916774),(1686,11806208967541325561887),(1694,16644882519),(1695,19647332235236435579551764),(1699,5030428807029197617490431284813844),(1700,9150670547930928717944),(1707,564566552341255224669725327508),(1709,4612172442925433061408),(1710,19647073881740212246355976),(1711,1121517267924459668),(1712,118210922348574),(1713,136905372655829),(1715,66498779337646440900501652),(1716,111225787599528250737033264),(1717,29319587319862861882433561),(1719,1585335794821242909),(1720,3579028655863706583048),(1733,126458870366263),(1735,119687825583426245512011807),(1736,7379593950275554394278),(1741,1585320400450560032),(1743,13134644787616005333065),(1750,11437274089914821238809),(1751,12544240884268098854917),(1753,1585320400047513617),(1760,9335137992516583399625),(1765,9445818459157528420528),(1771,1589824000480419869),(1775,7895909108658213396501),(1786,9445872513899338244253),(1788,129757876101284),(1790,972895731307823254),(1798,139102516682909),(1800,8523368657784785150148),(1802,14362787961),(1806,12544240884268099248148),(1807,279807093676109733193469992992),(1810,990910679573217413),(1813,72845344589573134576918664),(1814,3579051193653321211926),(1816,10330613566177009647636),(1819,11806353092076257116189),(1821,8117540287063193264261),(1823,11806479192864682352657),(1824,127008761307337),(1832,9335178530960543547549),(1835,139104932823228),(1836,139104932823101),(1840,972895731106570390),(1842,972894631594926228),(1845,1585320401322909727),(1847,16644751542),(1848,8449622214436684669076),(1849,11806353092075787255839),(1852,139104396026076),(1854,140754200223945),(1857,1139543212245663908),(1861,123159664599136),(1863,14647012049144898576388),(1865,1139528917520589001),(1867,1139528917520195737),(1872,11806208974138932191257),(1874,990910679572783251),(1881,1000352269977598010409147957277),(1882,1022438075987951764),(1883,1071983719337238694),(1889,824256599485046934),(1890,4464580457792821968916),(1891,14352044306644888551455),(1892,11806479192865823432736),(1894,138552827412601),(1897,4612172460519162650655),(1903,206716307120201),(1905,15089733919008555704326),(1906,139104932782293),(1910,1878069770264682541),(1912,977398225181523992),(1913,9150292209824074612856),(1915,1012719580079089380500709834777),(1920,25692072022796618007052313),(1922,11806208975238309601309),(1923,61151627840759837748313717404443615249),(1924,1085494519158989001),(1925,136349710483510),(1927,136347495350296),(1930,1031442526463664276),(1936,8412417925680926089244),(1942,391853301903335431),(1946,11806425167262682431505),(1948,623994323798635259284292280516),(1950,12987016787981436035104),(1955,100065759666200),(1956,136351656902680),(1958,2150116177182228783602249391816713),(1963,954848886466486293),(1979,76473782525628771802038429),(1985,1711436585125765173),(1987,11806479219254303899693),(1988,96718677692073663508422681),(1991,1585388571379499040),(1994,138553901154359),(2002,1711436585125814331),(2004,13577312604388730724423),(2010,14905446628856175190060),(2021,14020088505352482988085),(2022,14905446628856040955950),(2027,8412399899736201928725),(2032,10330320810210796642311),(2038,9335047910077265846336),(2045,1022421581300023446),(2048,15975173132047370936345),(2051,126454038732824),(2053,9150287705672744869909),(2057,138553901154425),(2061,1000352269977598010409617891360),(2066,15436529751),(2067,1824032070549258244),(2068,37782510914131023553019924),(2071,15975272216736261414920),(2074,136353133355128),(2077,136354543009912),(2078,1008927826794610844),(2094,12987016787981905371153),(2095,8302007721202883371144),(2099,136354542321694),(2102,508960088569397265),(2105,26296350424615404213313556),(2107,1139529467276009619),(2109,11806425149670160703520),(2112,8523301086194899755143),(2114,136350113136736),(2119,102265185853586),(2120,139102986444957),(2122,1085494517682479270),(2128,9150666049822886010953),(2140,76473081499814375541981341),(2148,972891882211803271),(2149,96717644530288697423372305),(2155,1031444175731146949),(2157,36573843402994766265679897),(2158,14647043593583743614985),(2160,33853833920188962826453008),(2167,136354878374008),(2172,126458870571104),(2173,139104060407996),(2179,31435650307131916048015368),(2180,1387177409069359124),(2190,1139547611097391305),(2196,19647258425753687946420244),(2197,4464621025926817783833),(2198,139104932782281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c36b82f51325 0x1e14193816e8357 0x314c140839b1056 0x5be2c883610cd6) (w 0x340bd82150355 0x3c2ee85d70016 0x148c13182be8357 0x173404081ab0bc2)) (q (w 0x2c9c0f389848357 0x6ac10a841b1e8e 0x6660cc85cd0102 0x22740d5c2150781) (w 0x3c2f081991ac2 0x236046873e8333 0x5ee0bd89ff0a7e 0x2c278810d1cc9))) (q (q (w 0x6b629f85dd0bae 0x173429182f504e9 0x2c29f808d0bc2 0x23600685dd0bae) (w 0x136c228841b200d 0x234457853b07de 0x340cc8afd02f6 0x3c2ee85d70016)) (q (w 0x2341dc87f4811b 0x34164839e811b 0x6fc479417b8bba 0x26b20ccc2ad11a2) (w 0x5b20facd610396 0x6640fa853b068a 0x1374137845282db 0x21e444d81f58116)))) (q (q (q (w 0x7240df853b07de 0x2c041889d115e 0x1734006808d02da 0x17742eb800b0bc2) (w 0x22b43eb4083801e 0x146423b8349160a 0x3a4c1f78e650d6e 0x444457853b0ad2)) (q (w 0x173400684f10106 0x3c2ee85d70016 0x79c16940838012 0x34c4ff8afd037a) (w 0x2b5c36b85ef1326 0x2c23986e310ca 0x20c00685dd0bae 0x3c4fb89c31ac2))) (q (q (w 0x2f6418e83fe811b 0x342eb85dd09e2 0x79c6924111801e 0x4441ff894f02db) (w 0x236007852b011a 0x79c668858f0991 0x6f402d85191c4a 0x15f406989ff15fa)) (q (w 0x1b5c2f585ef1326 0x13c4371886515ae 0x17742eb800b08e6 0x270c6b08083001a) (w 0x24046800f13ee 0x5e4752830c80b7 0x2d2c15288d50b6a 0x44457e89ff07fe))))) (q (q (q (q (w 0x2c4d6808d00b6 0x3400785dd0bae 0x17c22d405b8106 0x12dc29080e11a12) (w 0x2b5c2f585ef0afa 0x14ec04186e310ca 0x17742eb800b07de 0x157c341408d801a)) (q (w 0x15c04284870a36 0x106c68e845708a2 0x241f7853b09e2 0xe7c148845080af) (w 0x15c12784db011e 0x14ec74983ef011a 0x175c005800d00b6 0x16e04181550bba))) (q (q (w 0x31c2046c22d04ed 0x7ac04d805f0096 0x2d2c17b88d502ae 0x1004165808d13fe) (w 0x2c2f087a90402 0x358402d85dd0bae 0x1e4400789f71386 0x2b5c2f784b710ce)) (q (w 0x12e006808310ca 0x1b8c0258019129d 0x444025c00f00b6 0x1b340c48eb481a7) (w 0x15ec0be848704da 0x28c6e588d506fa 0x2d2c34c90d70cde 0x640bd883913e6)))) (q (q (q (w 0x34c57e873d059a 0x175c005800d0096 0x16c041800f0bba 0x2d2c118404b8012) (w 0x347429b826f2026 0x14840708ec5023e 0x219456b85eb0afa 0x20c00784f10dc6)) (q (w 0x12c1f78e930a76 0x342ee85d70016 0x9bc7908ce48147 0x136c0478b4b08a2) (w 0x28c02b824f02f6 0x12c29d8e9307de 0x17742eb800b001a 0x16c0418155001e))) (q (q (w 0x157c26e87d68097 0xfbc2da826f169e 0x3584462887b0a76 0x17840e881d7038a) (w 0x242ee85d70016 0x12c0e683fe80b7 0x3c006808300b6 0x2c143eb830c8147)) (q (w 0x146435b8477115a 0x15a474983ef1cca 0x16c02580a30a76 0x173400684f10106) (w 0x3c2ee85d70016 0x6ac4f8404b8012 0x16e02585cd001e 0x16d40bc80bf0361)))))) (q (q (q (q (q (w 0x3c4f883ef0a76 0x17742eb800b001a 0x4d2041c5cd0096 0x20c46d837f01da) (w 0x22d402b80810772 0x17742eb800b00b6 0x3c02589f10a76 0x43e2040c00d0b9a)) (q (w 0xfbc29d84db1c22 0x1734007804b13e2 0x342ee85d70016 0xe0413580568107) (w 0x2c0418a2b0102 0x27c429d85dd0bae 0x342e6800f0096 0x236c0fa88908103))) (q (q (w 0xfbc29d81bb0382 0x28c02d88b48147 0x2c00680830102 0x178447f85dd0bae) (w 0x1734007804b13e2 0x16c180803080b7 0x3c02589f10a76 0xc600685cd0bba)) (q (w 0x69c0d280cf02e5 0x7cc458404b8142 0x38ac05580c480b7 0x3a0a040c2cf03be) (w 0xbd4460408387ce 0xc2419640a38066 0x161c15787b51ae2 0x672055c1d9098a)))) (q (q (q (w 0x1f943f4878b15ae 0xf1408280aa817f 0xcc4f280ab817e 0x31607a81d90476) (w 0xcc069c5e11211 0x2fc12e80ae8223 0x2c4c1cd81d901ea 0x24d43c888350f12)) (q (w 0x2be0ec80f51466 0x1fac605825d0931 0xcc41a806713ca 0x31405785ef1ae2) (w 0x28c07a81d90222 0xcc52940af898a 0x2aa057c0af018b 0x2ae07a81d90476))) (q (q (w 0x37d40e58e1f1335 0x267432b827b1a22 0x1c54a872d0dd2 0x15f405789a51346) (w 0x269a057c523048e 0x2bc52b81358066 0x55e17c80af8b12 0x302c55f81f91465)) (q (w 0x20d441587eb0f22 0x76407a85ef1ae2 0x1e2c079816282f7 0x1f8c3f28e8f157e) (w 0x20141e6901b0122 0x3d40ec823b0f6e 0x62425e817a8313 0x148c17c82470222))))) (q (q (q (q (w 0xbb20cec03313ca 0x1f8c7478b13040a 0x1e644d083c718e6 0x12f46628805079a) (w 0x5ec0d2c1d901ea 0x4441ca839b0357 0x91c2c3857f033a 0xcc4f2852305f2)) (q (w 0xcc17a88c102ae 0x39645b040c5818a 0x9747da411183b2 0x1fac3c88c0b029e) (w 0x35c441a806300ce 0x55e0ec80f50bde 0x67607a8111098a 0xe640ce85e11209))) (q (q (w 0x406a088c0f50222 0x19c3f58791029e 0x17bc6b8883500c6 0x6760ec80f5098a) (w 0x15f405781111496 0x15f40888a4b02ae 0x2272088c0af098a 0xf0a0abc5e1046a)) (q (w 0x17bc41a87eb1cb2 0x13142be81570396 0x6c41cc81568363 0x2ddc56b806a82af) (w 0x1ae07c87e50fd2 0x444057815701a5 0x95c3d0804a81f3 0x126c01788350f2a)))) (q (q (q (w 0xf3444c82d50f72 0x179c15582b5055e 0xd740e58a4b02fe 0x100461284d48097) (w 0x2afc4288ad70d6a 0x39cc3f187e70fd2 0x8ec5b0835d0096 0x6c60e584c5085a)) (q (w 0xf0c025c3550095 0x72c0d8806b078a 0x161c2bf86f501f2 0x10b405781571182) (w 0x1ae08880c5110e 0x1ac07cc39901a5 0x1ae057811102ae 0x2be00386db1481))) (q (q (w 0x1ac088c9a314a6 0x44b44c9406b818a 0x39647804157934a 0x44b46b041b183b2) (w 0x31a0d8c1b10732 0x137404d87eb17fe 0x119c44c883503be 0x12f448f906d0bde)) (q (w 0x2afc079409b8936 0x24418f87e30052 0x20141e687992036 0x161c2bf8aeb0f6e) (w 0x3c041ae80f50476 0x176404d41bd83b2 0x26c0bd89088137 0x292c0ec81bd097a))))))) (q (q (q (q (q (q (w 0x15f40d880f913fa 0x22ba04dc157110e 0x164a0d8d12d046a 0x6c44fe88c1042a) (w 0x1ac06281570136 0x2a52035c0c50222 0x97204dc5dd07e6 0x164a062c7eb1816)) (q (w 0xf7c58c8b970022 0x175c51c89fd123e 0x39e439785dd02b2 0x15f4035809b134a) (w 0x26845b040118012 0xcbc008411195d6 0x290a008c00900d6 0x18ec5cb82e10d2a))) (q (q (w 0x28e448f86731632 0x39e439785dd0bae 0x1ae2be80110012 0x24035815913f9) (w 0x119c040889880d7 0x19e41ec40819a92 0xd4c02590fb1212 0x20d43f583c3078a)) (q (w 0x27f426289e50bde 0x674460404b94a6 0x161c2bf857d0096 0x294c4fe90a11496) (w 0x3c3a025c01100d6 0x2794525804b0156 0x27f452985e11212 0x2e8416b404b80d6)))) (q (q (q (w 0x63c5f4819704b2 0x2ae00486051952 0x2ac4d283990095 0x42842be85e11212) (w 0x294c00889fd052e 0x65c24e404b80d6 0x122a055c0090c0a 0xa9c44c88c1005e)) (q (w 0x76c0ec84210536 0x12c318862f0372 0xa5c30280ab044a 0x179c2be89fd2142) (w 0x12e0358a530022 0x34a055ca6d1c61 0x6f40abc4bd02f6 0x1b6c52182151182))) (q (q (w 0x1ac52989e51496 0x4420bdc04b085a 0x269405180f502ae 0x294c4f28a4b02f6) (w 0x446025842d00d6 0x161c2bf83950355 0x3e44d280a301a6 0x294c4f28a4b0222)) (q (w 0x3e6025842d00d6 0x183425e868d0d61 0x230451c8c09037a 0x8540378b1310a2) (w 0xf1452187e30fce 0x292c00883970db6 0x3e4157804b13ca 0x446004806b14a6))))) (q (q (q (q (w 0x1e8c48481210e99 0x279451c8769161a 0x3fea0abc00901ea 0x106c0f3830b112a) (w 0x1040ab86371486 0x2afc3c5816301e6 0x1f8c3f2811f1626 0x3d437483c50122)) (q (w 0xe6c06940918146 0xabc08889a50122 0x442be80f90506 0x246025806b14a6) (w 0x15242ec85df02a1 0x2304484813b0112 0x7640e584671132 0x1ac025809103b6))) (q (q (w 0x19140d8404b8012 0x1ae5b08f011fae 0x323c1cc863f1205 0xd4c2a58df500d6) (w 0x1cb455785e104f6 0x2bc00386e91cae 0x18fc4ce406b8afa 0x1c03589a31326)) (q (w 0x44025809b0066 0x46025912d0afa 0x8d4035c6db1171 0x440ec80330816) (w 0x1272008c04b000e 0x131c678404b95fa 0x2264fe88990e9e 0x246008804b141d)))) (q (q (q (w 0xe6c76389a120f5 0x100441a87eb2036 0x207c41287f701a6 0x3a5c46081d914a6) (w 0x1ecc2cc8a0f1496 0x2794525817f0dea 0x1272079c0110122 0x2692079c0f308e6)) (q (w 0x1f407f40f98db6 0x87458d8a3505fe 0xaac33c867f0c0e 0x1ba41e183c514ba) (w 0x3ddc14c80fe8223 0x102432b820300ba 0x2414a86130c2e 0xbac1dd8cda80bb))) (q (q (w 0x1741ed817505d2 0x28d403e830d05fe 0x1ba451c86071636 0x17652989fd098a) (w 0xaec05380710915 0x43ec7bb85ad0316 0x44402e867905e6 0x179c2308335028e)) (q (w 0x3a5c46081d909e2 0x2450781530dd2 0x302c3f590ef093a 0x2ddc4158a63106a) (w 0x17bc4178851105a 0x22452989fd098a 0x3a5c46081d902a6 0x64c06c405d941e)))))) (q (q (q (q (q (w 0x4141aa8a5d055e 0x1fac37483c3078a 0x132203ec5ef106a 0x1b3416f86350a56) (w 0x79c0a3871f060e 0x36419a849c81b3 0x24241cc89a50e12 0x189c03e83910bc2)) (q (w 0x23040ec84f100ba 0x54c4fe84c51d2e 0x1760048a53141e 0xa5c3028ca90499) (w 0x11742b5805d2142 0x15f40a989fd01e6 0x2445298011141e 0x1f62be809a80bb))) (q (q (w 0xe441e1409180ba 0x1a1c41a8c510fd6 0x27b42628bf70bde 0x72c73e872d141a) (w 0x1cb432b8bd306a6 0x15f406cca951cae 0x3ce008805d0122 0x17f413d848f1529)) (q (w 0x131421f85ee820b 0x20d42b08dfc8223 0x131408885ef0812 0x24408280f28223) (w 0x2aba079c57d00ba 0x13b4506863f0b3a 0x2440798ee50a46 0x572008c01100ba)))) (q (q (q (w 0x1e440628f050932 0x242441a80670fd6 0x292c2f085ef1ae2 0x17607681d313ca) (w 0x246076835f2251 0x3bc2079cc0b151d 0x1314472852300ba 0x12c529815313fa)) (q (w 0xd0c17a819a820b 0x123c30390fb0da2 0xc3448f90d70a4a 0x84c08085d71cc2) (w 0x146428d8e250dd2 0x174460413b89e2 0x27f426281050276 0x12c52988e502a6))) (q (q (w 0x8ac4fe405d941e 0x41652182970c6e 0x13c408085250619 0x23942c5805c8203) (w 0xe2a02ec0110afa 0x1cb413d81690cfe 0x51e0038a951cae 0x441dc857d00fa)) (q (w 0x26c0a3401180ba 0x2c30380d680bb 0x23940d688c080fb 0x1ca400a40d7941e) (w 0x5600483ab0e46 0x2c6c392871d1681 0x2d8424c881c828f 0x366c56c8f8882a3))))) (q (q (q (q (w 0x3943a988051042 0x96410d825b02a2 0x30418380a705ba 0xc3401e8071044e) (w 0x2241678015028e 0x124451c86070c76 0x343c179848f090a 0x295c1b089e51496)) (q (w 0x12744fe8a4303b2 0x5600485dd0bae 0x2b5c0b18d9b09cd 0x20743e581210f1e) (w 0xcc400a80e105d2 0x2794525849d0a5a 0x27f40ec8a5706c2 0x9e469f40159212))) (q (q (w 0x4841178e8e80e3 0x2b5c6cd880500e2 0x3e243f287e90f16 0x52038c1d906c2) (w 0x239450785810b1a 0x295c2c4859101ae 0x56877857d0022 0x30451c863b0111)) (q (w 0xc9424883fb090a 0x13402c82dd0d86 0x31ec6fe83770346 0x55424e85dd02f2) (w 0x242eb89fd1486 0x242400a80710722 0x292c4fe90ef0bc2 0x23942c0858d13ca)))) (q (q (q (w 0x164406b81d9141e 0x15f40088a570b12 0x1f1c5a7891e802b 0x14ec49885dd0bae) (w 0x349453b8d90809b 0xe441cc89a503ce 0x27f44f28a4b00e2 0xee419940898d22)) (q (w 0x29dc76140a782aa 0x242405381e7029a 0x13400a86910112 0x16042c6857d01ae) (w 0x16444728589141e 0xc3200ac01114ae 0x4345604089973e 0x29e27885231182))) (q (q (w 0x103408b87ed05dd 0xf1c15983cd1042 0x20bc3f58b7710a2 0x4141ca8835105a) (w 0x283c4f28a4b1486 0x8c07290268183 0xb9c1748331061a 0x14b40bc402385be)) (q (w 0x175c011830718f6 0x3040f389e5093a 0xacc1e687b90936 0x20d43f58c0b078e) (w 0xe6c1ca89a50bde 0x292c03883910732 0x294c262836113ca 0x283c4fe80a703b2)))))))) (q (q (q (q (q (q (q (w 0x44a44d2402381a6 0x37f45a78c7b01c2 0x177413785d7123e 0x38ec069853b0396) (w 0x239400a80230a76 0xd842c68581141e 0x15f452b85890b22 0x18dc08840158022)) (q (w 0x268c4ce89931336 0x175c2ee90d70066 0x17f41ed853d000e 0x4345b38d5f01c2) (w 0x18fc08840239abe 0x2274483890311f2 0xd8429e80072252 0xa8401185e70542))) (q (q (w 0x3842fe83db0bce 0x8e2f08d5f021a 0x23148948033119d 0x8c2f083b90332) (w 0x8e1b08d5f01c2 0x8a038c3ef04f5 0x15f42fe80710b22 0x30cc0ec81108047)) (q (w 0x27fc5228a550c7e 0xf6c07080710046 0x15f42fe853d1abe 0x1b6c0f14023800e) (w 0x162427680c18066 0x8e00880150046 0x4d206bc0071f29 0x8c0038a450db6)))) (q (q (q (w 0x302011c0150022 0x446b184ed1ac6 0x4362c480150046 0x2f4400380c11489) (w 0x8c08686a31842 0x562008c011002a 0x37d413d40158012 0x1cb411e86e90e5a)) (q (w 0x8e29e84f10dd2 0x6241cd83950349 0xcc1a640c1897a 0x446003810d944a) (w 0x1f208bc5cd0022 0xddc73087df07de 0x389436f86830236 0x13c42fe853d1abe))) (q (q (w 0x1734516407d800e 0xcea008c1170022 0x2f6c51c41178556 0x26cc2c489c08237) (w 0x4a44344121935e 0xd4c4d78033131a 0x395c01180cb1832 0x15f406a809b00ba)) (q (w 0x1f402d40238022 0x15f401188a92122 0x1bdc08c40238022 0x2634094881d02ba) (w 0xfbc4d6863b0066 0x38486b800b136a 0x30642eb85dd07b6 0x4842fe8d5f0196))))) (q (q (q (q (w 0x1c2be89c1136e 0xd6c0d7878c80b7 0x16a02ec81d02ba 0x354454405b81aa) (w 0xd04008802300b6 0x23449f40238022 0x1ba4025805b80fe 0x444df857d157a)) (q (w 0x1f600486f50046 0x26fc2c5909111c9 0x28b403e8a0f0afa 0xc3203ec0230022) (w 0xa40b0407f86f2 0x1d3c883408da1ba 0x38ea08cc9fd1132 0x2c408c41218a76))) (q (q (w 0x1e643de8fa9056e 0x35a414586650eae 0x20bc53788511f06 0x7145fb85ef1056) (w 0x292c00885e11212 0x16042c688c113ca 0x294c2628a390cb2 0x45409089fd2142)) (q (w 0x1624507859111ca 0x8c516807d14ae 0xfec24e40b18afa 0x1e440ae80e11a1e) (w 0x71450785ef106a 0x294c26289090252 0xa2c3a24115945a 0xd3c7c18d690d5a)))) (q (q (q (w 0x1e445378851106a 0x196426287890f1a 0x6847c181728233 0x20ac05087a114de) (w 0x126c2008217106a 0x3b8c001845f0f26 0x17c03180e50596 0x26040b0815d1132)) (q (w 0x428432c821b0232 0x292c21681151472 0x295c52988e513ca 0x24240948a2d038a) (w 0x114c25b805c8007 0x4144c780e1040e 0xd1c5a783ef1486 0x175c51c891f00ae))) (q (q (w 0x1cc29d826f0bba 0x27942be800313fa 0x71452985810b1a 0x230411689a50252) (w 0x239405885e11212 0x295c2c48a0f0b22 0x444df8a2d00fa 0x8b407c40038046)) (q (w 0xc02ec0191486 0x17340118011137e 0x28e2001c0111526 0x9144fe86590fbe) (w 0x20ac50788751776 0x2a3446485fb1816 0x2af4374805a8023 0x2437a83b9141e)))))) (q (q (q (q (q (w 0x16e2f08d468047 0x3b40e880030046 0x239451688c1101a 0x74400180108047) (w 0x27f2008c36b01da 0x44529407398c2 0x2394516802314ae 0x177412940119182)) (q (w 0x744001805a8047 0x8c507880d01da 0x444728a2d1182 0x19645a3824480fb) (w 0xc039802b1472 0x295c1b580ed03a2 0x2394008807d0b7e 0x465298a2d1182))) (q (q (w 0xc2f0868f1211 0x383450780f5145a 0x4640688c10022 0x1a2a039c1c501a5) (w 0xa3c0d3407d8df2 0x43743da839d05fa 0x29bc77681610272 0x3943e987910f42)) (q (w 0x2eec18a88351056 0x1272050c129098a 0x2844fe85d700ae 0x292c00185e11212) (w 0x2864608a5313ca 0x16e50780f500b5 0x1cc46080030142 0x4452b88c10b26)))) (q (q (q (w 0x3302008c80d145a 0x42039c3e100ce 0x168c005401180ba 0x131c616405d8b6a) (w 0x2864fe88990e9e 0x17742eb85b50015 0x3ed480d404d809a 0x9a409180670eb2)) (q (w 0x76418a80c502c6 0x20d43c887eb098a 0xabc00b40b1996a 0x34c0da8dad0db6) (w 0x1f4c3c880f101ca 0x76465a88350fd6 0x26fc52989fd0162 0xc52589e5145a))) (q (q (w 0x4661b08c60822b 0x2c36d80571485 0x45402d85dd0bae 0x26fc46081d90006) (w 0x3d3202bca2d0022 0x58c143833f019e 0x11240c283c7062a 0x7641af80ed1c6e)) (q (w 0x17840ee890880b7 0x3140b1804100ce 0x1fac3c881d9062a 0x294c2628cb5106a) (w 0x279451689bf13fa 0x41208ac0031496 0x2dec5cf8a3900fe 0x49c0248909023a))))) (q (q (q (q (w 0x12601e806302c2 0xe6c4108fcd20f5 0x1d4c80d85e11212 0x3c407280490eb2) (w 0x23944d281d9022a 0x1e44605879b00b6 0x131465a88350fd6 0x28b44df89fd14a6)) (q (w 0x1260018a4b13ca 0x2afc0248bad141d 0xc4fe8cb51056 0x12651689bf14a6) (w 0x54c52b801b18fd 0x292c001802b1472 0x23040768a5313ca 0x283c1c68bac8037))) (q (q (w 0xc1af80ed0036 0x1964282401b9182 0xcac0158a571472 0x26fc52981d90006) (w 0x1e0c060405b945a 0x1fe0ec8f3d0be2 0x2afc51981f902c5 0x20ac3f587911816)) (q (w 0x242403fc07f106a 0x16c50780f50bc2 0x124216801b11ca 0xc5298057134a) (w 0x26fc0ec89e51496 0x6e51688c10022 0x26fc0ec809101a5 0x1e5a024c8c111ca)))) (q (q (q (w 0x17aa02bc145019e 0xc02dc791106a 0xc29180568183 0x126471b405793ca) (w 0x17ac41a87eb018a 0x58c020806700ae 0x292c00180c115d2 0x3b41af81d913ca)) (q (w 0xc2f54057937e 0x12402b40c583b2 0x28b4460801111ca 0x2e14062404993fa) (w 0xc0258a5706c2 0x42a02bca2d137e 0x247c3398b1909c6 0x1cbc2ee86e90bae))) (q (q (w 0x3d45f580a114ae 0x7640018057141e 0x1240048a2d137e 0x12646080110036) (w 0x58c02f873f0939 0x26fc0ec853b0182 0x1dac507405781da 0x26fc1af800300ae)) (q (w 0x134472405781da 0x5452b404d80ae 0x26fc0268a0f17d6 0x6c024805711ca) (w 0x17340088a2d1182 0x5600482588023 0xe0a00dc009172d 0x2459540498012))))))) (q (q (q (q (q (q (w 0x15e0048600809b 0x602050c0092171 0x2412840c18012 0x33e0048270818b) (w 0x184205cc0090171 0x2408741058012 0x43e00482e08217 0x21a08ac0090ce9)) (q (w 0x2403740878012 0x1861ed80608013 0x84a037ca930021 0x13c41bb85d71922) (w 0x47629181551de2 0x4741bc810106a1 0x148c0aa8ef109e2 0x17c46eb8a0e8203))) (q (q (w 0x55400185231de2 0x164c785411d8022 0x8c09d41218022 0x2962011c011141e) (w 0x149448481010236 0x8c27885e114ae 0xc08e8b3b141e 0x23941af81d30022)) (q (w 0x294c4fe84c500de 0x447858121145a 0x29645508fca8047 0x178452b89090cb2) (w 0xc0158a3902a6 0x34a080c35f14a6 0x40450780f72252 0x8c785835f03a6)))) (q (q (q (w 0x444728a2d00de 0x3de10a80108047 0x64011c5cd0045 0x4418990ef137e) (w 0x45c41c4101937e 0x1f24507849d0722 0x8c397804b0d22 0x239451681d30242)) (q (w 0x28f448440238202 0x28b452b804b8bc2 0x3c2c080802311ca 0x14a011c5cd0022) (w 0x226411486051952 0xe64739838f0556 0x20d43f582f5134a 0x24240e585f11056))) (q (q (w 0x48429f8a0f0bc2 0x131403780110046 0xc4fe8a2d14a6 0x269415a8e7280a7) (w 0x14c01782f51132 0x72c2f888350fd6 0x131400185e11212 0x28b4529806f0022)) (q (w 0x39cc4d2405393fa 0x17c441a87eb05ea 0x4060e580110006 0x283c2ee8149014d) (w 0x29e011801102aa 0xbc0f28c5902d5 0xad44158899157e 0x72c05381010be2))))) (q (q (q (q (w 0xc02985e11212 0x294c26280230022 0xbe516806f13fa 0x31c255807b09d5) (w 0x39cc76482ab14ae 0x22643f581e5012a 0xe642f8838f106a 0x1d44d28ef30396)) (q (w 0x50409f82131212 0x1bc017813d026e 0x440018a53098a 0xbe51689fd0046) (w 0x660908019137d 0x127458c80cf1071 0x14e34887c90e5e 0xd840e583991021))) (q (q (w 0x14c2f08a571212 0x28b400c80230006 0x4401782f5134a 0x3dc00cc5cd0242) (w 0x6409081070242 0x76408c40118022 0x26bc05889948033 0x28244e380d50066)) (q (w 0x272017ca0d0047 0xba029c1d901aa 0x44001802f9026 0x2bc01989a280df) (w 0x14f4029806f00eb 0x1b6c4c6406f8022 0x3642ee80bc80f7 0x281c31f80d5135e)))) (q (q (q (w 0x26ba04aca0d000e 0x131407a80d51092 0x76406a89ae813b 0x283404a8a11013a) (w 0xc0378f5701ea 0x13a037c0110a7a 0x1c04ac8b90146 0x1be03780a38022)) (q (w 0x27d2053c0d50021 0x1fc47c40af8db6 0x14c05389ad0bc2 0x27ec4fb89c30006) (w 0x4429e89ed01ea 0x442029c06f115e 0x14e00880530a86 0x1be0298aaf0021))) (q (q (w 0x664db80191489 0x1fe003803300f6 0x221c0588211134d 0x435a058ccb51056) (w 0x2c4070851d0bba 0x32d44158a6f07ba 0x35401984f100fe 0x8c0ec809c80ff)) (q (w 0x1ea011ca11135e 0x8c07a88bb0162 0x1b9c019801900fe 0x14c2eb800301aa) (w 0x660378011000e 0x29bc4288d9f00f9 0x20bc1ad836914c6 0x13145dd8cdd1056)))))) (q (q (q (q (q (w 0x30dc4da80cb0cb2 0x1c4d489b71382 0x1ee01980b08047 0x1ec07085dd1aad) (w 0x32d44158a6f07ba 0x8e2eb84f10046 0x1ee4e080b7135d 0xbc07a809d1421)) (q (w 0x29c011807b03b2 0x14c00880030032 0xcc107401980de 0x6403a40239482) (w 0x264a00cc0a30022 0x440038033015e 0x362c4cc40198032 0xbe00380330b9a))) (q (q (w 0x13a00cc0190022 0x280a027c8b90066 0x30543aa4053969a 0x42037c0f5039e) (w 0x26da00cc019046a 0x1d636d800701aa 0x35403dc0331319 0x1fe045905e80fb)) (q (w 0x1c428c409d87b6 0x1d400840718292 0x151c55780d680eb 0x3f2c35485ec8147) (w 0x1f8c4158875078e 0x28c8848c531816 0x1f7c07081491112 0x17742a38aaf1e2a)))) (q (q (q (w 0x151c03840a783b2 0x237a038c4f10bba 0x3b40c888dd00c2 0x29c0518b4901c2) (w 0x2abc0388889000e 0x18445b40a38a8e 0x2fd40708f150322 0x1c05188b91186)) (q (w 0x304a030c547155e 0x236c15888b50122 0x1862e6807100c2 0xee7ca8beb0075) (w 0x1842a38aaf000e 0x28c0298a2e8147 0x1842a38aaf0b9a 0xc03a800700d6))) (q (q (w 0x4d2029c0110032 0x5ba030c547155e 0xabc19f824b19c2 0x20ac3c283c7030a) (w 0x19ac46482810fc6 0x1c444388cf01da 0xd8429182470066 0x1ae03081d9127a)) (q (w 0x2fac0358241140d 0x17340978061000e 0xc029807d16ce 0x1c01180110032) (w 0x6600882350022 0x26346188ccf1831 0x26c07a80331fda 0x22a44e089af0bba))))) (q (q (q (q (w 0x3062011cd6301aa 0x22a403d89af0ef2 0x8e6b1802301aa 0x8c06a85cd1365) (w 0x8e00c80110006 0x14e4ca80e9134d 0x1892030c5e10745 0x121c246814b047e)) (q (w 0x43c34c801b207a 0x179c04d80390cda 0x2fac522401b9ac6 0xec0294039940e) (w 0x179c00380330036 0x1843b1401b9ac6 0x267450380f507be 0xee0ec89f51462))) (q (q (w 0x2f446b812912ad 0x61a030c99511f6 0x3a3c3cd87750126 0x38b440d806903e2) (w 0x3874037807301de 0x2944678bfd10fa 0x1b6c4cd899311e2 0xec2f0806101ea)) (q (w 0x177404d8033110e 0xee00381d90772 0xcc2f386db00a5 0x1c00d803b0072) (w 0x4400c80231ac6 0xe008802f0006 0x440018007009d 0x6e01980528007)))) (q (q (q (w 0x26bc479877900f5 0x10b412a85230642 0xc2f08d630d46 0x6a011c0110032) (w 0x179c01180390db6 0xc6b1911d000e 0x1c08680110032 0x1c04a80110b9a)) (q (w 0xe00882350022 0x8b44df40119cde 0x14473840198022 0xc36c8a1e8037) (w 0x117c771881c8047 0x92a017cf2d13b6 0xf1c14382b30432 0x1fac6058a6f1f12))) (q (q (w 0x20d4415812b024a 0x160479685ef005e 0xc50f8a4b13ca 0x294c0d984c505f2) (w 0x27f463081d906c2 0xd8400881d914a6 0xc50f817114ae 0x25a01cc8c10032)) (q (w 0x247c315827f09ba 0x2e7c2f1908103be 0x1f8c0e3403b8bb6 0x13e32c81d91712) (w 0x12f43b384a317ed 0x13e32c81d9009e 0x1d9c41a8043205d 0x2f72021c1d90bde))))))))) (q (q (q (q (q (q (q (q (w 0x117c77180430d56 0xd840ec881d0486 0x20d43b6902e80a3 0x14425e84010086) (w 0x39401d8909009e 0x279440e80e101e2 0x90c2168a431496 0x283c0158a390cb2)) (q (w 0xa8c44c81d917d6 0x287c1dc8a5706c2 0xea021ca530006 0x4ac48490810b5a) (w 0x239415188990086 0x442be858d0b22 0x2fac50783610772 0x287c0b88a571182))) (q (q (w 0xe452980190006 0x2e7c649403b9486 0x239473582ab1212 0x1fac0798ad7078e) (w 0x132c43a88731132 0xec5648701096e 0xe40158a390cb2 0x295c1b08beb141e)) (q (w 0x287c5298a4302e2 0x230400c81d90006 0x290a01cc0230022 0x37c50f403b8046) (w 0xe484240438006 0xc0c0be80b8809f 0x26145f4869b04fa 0x79c302801b0212)))) (q (q (q (w 0x2f746c78d5a8037 0x1d4c00d8a390cb2 0x3cb407080f101ca 0x13c48482c7103a) (w 0x294c50f8a4b13ca 0x28b400183b91182 0x295c1b080110072 0x27f452180190086)) (q (w 0x4ac02789088037 0xc4608a1f0036 0xfbc2e489088037 0x22643c4807f0f7e) (w 0x38432c87ad0422 0xac3b2854d1472 0x23045298a1f0036 0x28b400180190772))) (q (q (w 0x8c0218a570072 0x2424163820c8037 0x6c50787dd009e 0x23040018a1f0032) (w 0x260452f8db28033 0x1b640628a428037 0x440018a1f0032 0x75c7f04023937e)) (q (w 0x6ec1b5881c8057 0x40d201cc12b01da 0x1645ea404f95fa 0x1461d98d2514ee) (w 0x64348801103ce 0x82c69240538006 0x4401781e70b1a 0x14c484812b0986))))) (q (q (q (q (w 0xec0b88a5706c2 0x6450f8a4b13ca 0x28b40ec800313fa 0x295a017c8c10046) (w 0xee0018a1f01be 0x14e1b087cf02c5 0x269202cc5d5005d 0x103c52186dd02da)) (q (w 0xb1c0958a650812 0x6450f80591212 0x8c460800313fa 0xe601c906680b3) (w 0xec0018a1f11ca 0x40ea030c02f1182 0xb3c03081ed1c56 0xbc02c805f0e9e))) (q (q (w 0x1b1a017c0191182 0x4ac4848019009e 0x287c01188e512ae 0x35ba027c8c10006) (w 0xd7c0278a5714f2 0x230447280ed0046 0x1b1c6e0903a809f 0x28b401780190006)) (q (w 0xe450f4059809e 0x28b447288c10006 0xe602c8a57009e 0x17ba027c1d900a5) (w 0x2c4c56b87e30166 0x20402782e90f96 0xe42ed802f0032 0x76440e812b1212)))) (q (q (q (w 0x287c011803b06c2 0x22201cc8c10006 0xb1c839404f853a 0xc50f85d51212) (w 0x8c01d83611182 0x8e201cc039145a 0x4254317891f0d96 0x2f2434881e70afa)) (q (w 0x287c2f38d3d1cde 0xbc00181d901c2 0x10c52b83610032 0x3d450785db0046) (w 0x3ad201dc8c10072 0x349431786cb1ace 0x34f2021c69103ce 0x34f2029c40902da))) (q (q (w 0x14c555857d0086 0xe407a8a0f01c2 0x26940958019005e 0x230401d89090dba) (w 0x660018a1f0046 0x283c00c875d1459 0xbc01c80e101ea 0x16dc06040199182)) (q (w 0x4417a80188047 0xc81280348023 0x42001c011000e 0x2a001c0030066) (w 0x1e4186400789a6 0xc8c509400b810a 0x114486482e28023 0xbe36b80028033)))))) (q (q (q (q (q (w 0xce00180311c29 0x1b54116912b1361 0xce00180330062 0x39ba01ac6d50005) (w 0xcc3fc40398062 0x3a2a019c0030062 0x233401980030062 0x23ea019c0030062)) (q (w 0xdc4d8403b8baa 0x2846ef40379442 0x3a840e189970412 0x2cf42ea835311fa) (w 0x1fac3248a21006e 0x272c50c8edf10ce 0xca01bc0030062 0x2b44d840538baa))) (q (q (w 0xc450c86e100aa 0xc01888fd0006 0xcc50b803700a6 0xce0018031001a) (w 0x1b5401986d30005 0x41dc26440338006 0xde29c84f10ca6 0x1fe4029c0310005)) (q (w 0x2332019c0030066 0xcc02ac0030062 0x16601888b28067 0x265a030c00f142d) (w 0x3e001802f001e 0xbc034c031132d 0x14c08a8a2080d7 0x285a030c00300c2)))) (q (q (q (w 0x184007406f8062 0x1b5c123400f8066 0x1c60188a2080c3 0x3e00186d5001d) (w 0x26c203ac03111f9 0x1b5c03440798062 0x1e60018079045a 0x79c018869100a1)) (q (w 0x1bc216802f00d2 0xc450940518006 0x191c0848a1480f7 0x1b5c132869100d2) (w 0xc3518a191396 0x1bc02880750062 0x3c01980790006 0xa007c0030daa))) (q (q (w 0xc44e5403386de 0xc369800e80a3 0xc36a800300b2 0x1660998318801f) (w 0x1e440ae80411a11 0x36c020c6e310ce 0x219c3c8815d1a12 0x8c4ca407d8dc6)) (q (w 0x269c46788f11106 0x27c203fc1e7044a 0x23544f68993006e 0x233c2d68994806f) (w 0xdd431981e700fe 0x13a03fc0370836 0x2364509888f2102 0x28044cb89ef11fa))))) (q (q (q (q (w 0x280a03fc5cf00fe 0x7c060403b8076 0x20678385b7111e 0x1fac1258f3500f9) (w 0x1d6c3b886e310ce 0x2852042c1d90f72 0xc5c0f740898062 0x342402080850127)) (q (w 0x219c60580bb03b2 0x1f2042c0030dc6 0x219c3f5824b1a3e 0x1ee43ad87710dc6) (w 0x2ec68480410126 0xbc37188671816 0x402c40418006 0x2c6c1868769007a))) (q (q (w 0x18141bc81430aca 0x1d403481e70112 0x159457d40018006 0xd4c1de811f0d5e) (w 0x1e4403682e902be 0x218c42888671816 0x1660ea80030dc6 0x284a01bc105006d)) (q (w 0xdc4f788d9009e 0x45b98059007a 0x1a1c39484b30d42 0x1e44351807f0076) (w 0x79c07980711816 0x754371886700d2 0x600181c300ea 0x4002c4ff0009)))) (q (q (q (w 0x1d6c3d380850082 0x2ec3dc87b50ee2 0xbc03783b91816 0x600186e310ce) (w 0xc32011c01f0045 0x17aa020c3791016 0x285466387b7075e 0xf40b0803f0082)) (q (w 0x1ed40c987591d1e 0x436a01ec4010f72 0x1d401e8355072a 0x764783888f0046) (w 0x23642db80a11426 0x3401886e913de 0x407080f101ca 0x1c4017806901e6))) (q (q (w 0x219c3d0879100de 0x218c428886515ae 0x27a000c0030dc6 0x195c38b800d0062) (w 0x47c35781e70aca 0xe44149835300d2 0x259c18886d702ba 0x219c3c887eb03b2)) (q (w 0xc371886310a2 0xdc1394023855e 0x1a8c03a80050076 0x3cc03880230772) (w 0x1b8c433802f00d2 0x70c69640058006 0x23640408a128047 0x3401886e90baa))))))) (q (q (q (q (q (q (w 0x1d400280e101da 0xabc03780710046 0x2b5c42880790002 0x219c43288630fd6) (w 0x6001800f0dc6 0x2a9a002c0311439 0xe4486d8353112e 0xee4029800d0f92)) (q (w 0x4a011c00300de 0x14c4f7800d03fe 0x1401180330e5e 0xc03c806f00e2) (w 0xc0308001001e 0x1602880028003 0x4e30287ef0081 0xde43f78b1b0619))) (q (q (w 0x287432180890c0a 0x8e00686e9022a 0x285c4f78a2100d6 0xc002800100a6) (w 0x39040a44001801e 0x1604786050026 0xe2402e80c30085 0x2009c1e7212a)) (q (w 0x2362000c0030daa 0x219c50980f30142 0xc00686e30622 0x26c450e835d0566) (w 0x8c026822d0f92 0x96c0b8802f132e 0x24ec00782e50002 0x14c766800300a6)))) (q (q (q (w 0x137400340018006 0xc3698000800f 0x8e01889ee8003 0x7a2019c03111b1) (w 0x84456b84c30802 0x1b8c3fe885d10ca 0x22420186590c86 0x440098005143a)) (q (w 0x2fac01780690062 0xcc03c836103b2 0x3c03780610046 0xc0008b4b0bce) (w 0xc36980030daa 0xc36a80788023 0x3442181768027 0xd400780030046))) (q (q (w 0x44001807b01c2 0x274447402f806a 0x196432187ad0ffa 0x15342e683610006) (w 0x42c1fa8f38806f 0x1bd401b80890c0a 0x173450e80130002 0x3c011801100f6)) (q (w 0xee45280350006 0x4403d85d500e9 0x5da01ec0350006 0x11b4043801907de) (w 0x15342e684e5011e 0x244034803b0033 0x437a85cd007a 0xd403d800f0046))))) (q (q (q (q (w 0x73c0bf80030022 0xee001800d0026 0x287400280370111 0x70c89480690032) (w 0xc1b085d511fa 0x173445285cd0dea 0xec019800d0006 0xd4017802300f6)) (q (w 0xc00780110026 0xa000c0550002 0xc0188001004e 0x41c38e508003) (w 0x5400080a88007 0x23841d082fb21ae 0x16000860507ee 0x732007c0010319))) (q (q (w 0x406840118002 0x1b5c00285928027 0x164a002c6d714a6 0x123c13d40198dae) (w 0x7843028df905f6 0x1435180190002 0x6600789be800b 0x1b7436b8005143d)) (q (w 0x20d47c7850e800b 0x5843ff879107b6 0x8e0008129038a 0x4436a800500d1) (w 0x140e689a4804f 0x160098001004e 0x9e000802d1e91 0x20a016c0050019)))) (q (q (q (w 0x162452b866d070e 0x7840028a0f0afa 0x2fbc03b402f8002 0xc60008abf14de) (w 0x764529802f0bd5 0xc61a980308067 0x283c0f08609004a 0x3ea012c001000a)) (q (w 0x9477b88450062 0x1fac3c88a6f14e2 0x76401988351056 0x294c01781e10c12) (w 0x960008005141e 0x1f7452b8167143d 0x3c4df8025005f 0x45298005141e))) (q (q (w 0xb44d28027110e 0x287c7848592804b 0xc60028a0f016a 0x4002802f141d) (w 0x9840918164805f 0x31dc0ae8163072e 0x4b43f187891c6e 0x27f40178367060a)) (q (w 0x294c0028a0f0062 0x554805801903a2 0x9c4d2802511ca 0x140168a0f110e) (w 0x87c23380fe804b 0x312c05582ab056a 0xbe0ec81290732 0x295c50f80090b25)))))) (q (q (q (q (q (w 0x1450785890fba 0x141948a0e8013 0x287c09890288063 0xbc48480310bc2) (w 0x7640f08005141e 0xce000800f137e 0x5415d822301fd 0x63c0058899061a)) (q (w 0x1b3416d838f0cba 0xe1c484829f0732 0x7841b98a570062 0x16ec0ca400b8002) (w 0xfc40fb85d7211e 0x1b3416d86210c3e 0x7841b98005053e 0xd4c5d540158002))) (q (q (w 0x1b741cc8a1f002a 0x1bd435185e71212 0x542f08e6e802b 0x2401980e10016) (w 0x9400789bf03b2 0x260168027134a 0xbc48481fb0061 0x24472900b0b16)) (q (w 0x221c0f0800f137e 0x14507802702aa 0x9401689a51496 0x1ddc57540098002) (w 0x20d40cf8401008a 0x2ac3c387910f3a 0xe6409481d902ba 0x43ec33c827a8017)))) (q (q (q (w 0x9452b86a30afa 0x1450787dd143e 0x1b6c00b400f805a 0x39c3e987911b5a) (w 0x32d418a88350042 0x2fc73982af001e 0x283c44389090252 0x13144d28a4b000a)) (q (w 0x764012800913fa 0x295c1c38027137e 0x287c2f08001005a 0xb40028a0f0fba) (w 0x1d643f58eb2801f 0x32d40318123106a 0x162c0398c2d062a 0x76400788e52016))) (q (q (w 0x9c0aa8887137e 0x26945258005141e 0xb400489fd098a 0xdec1f2400f804a) (w 0x295c01286a3001e 0x1450787dd143e 0x62007c001005a 0x283c52589fd05e2)) (q (w 0x94004800f000a 0x344013802d134a 0x2fc75040098002 0x56000829e801f) (w 0xe1a00bc00108ed 0x427e40218002 0xbe0008048804b 0x3f2018c00106d9))))) (q (q (q (q (w 0x42b140338002 0xde0008056806b 0x1b9201dc00108b1 0x4081403d8002) (w 0x1060008112807f 0xc32000c00102cd 0xb1c6ae40418082 0x2692021c1551212)) (q (w 0x283a022c00d0026 0x1ec516400d801a 0xb42e68a1e8093 0x4c36e80090092) (w 0x2400280448013 0x89413340058022 0xb601f80408013 0xfe07c862707d1))) (q (q (w 0xf0a01ac05d0069 0x432a020c3590726 0x16c0154045872e 0x2afc6d78d150052) (w 0x1143da87b90b12 0x13671f81d90082 0x1940a780290055 0x1ee43da804d0f12)) (q (w 0x76471f8041008a 0xb441828c408053 0x23942ca81552016 0x4401f400d801a) (w 0x7c04c80368057 0xd2003c08b000e 0x4a400d401f8bba 0xa2406680328037)))) (q (q (q (w 0x2ac3cf806700c6 0x203c14287d10086 0x1040da836521c2 0xe6409481d90786) (w 0x292c4d289090036 0x345a01ac8870072 0x17475a84250192 0x18bc69280ff0066)) (q (w 0x87c023805f0852 0xbf471880dd003a 0x1f843f28a6b0f16 0x6c44c82cf006a) (w 0x221c48481290732 0x295c0ec86a3134a 0x5fc27f86910002 0x12400f89fd002e))) (q (q (w 0xe45218a1f0b9a 0x287c2f080270056 0x12c47240178072 0x295c4d280170067) (w 0x287c2e680490002 0x8dc00a40178072 0x1b340178015805a 0x343400483891d6e)) (q (w 0x203c87040098d22 0xd9441a81b50fa6 0x2edc05f801b06b2 0x27f40698129001e) (w 0x269452588870012 0x9c2768a570d46 0x1734024801703fa 0x287c0158a430002)))))))) (q (q (q (q (w 0x295c00b800d0072 0x287c2e680490002 0x1272000c0270072 0x1ba401e8003091e) (w 0x20d2001c039143e 0xabc3a282212002 0x76402081b51f0e 0x366c1e640098732)) (q (w 0x3e9437c8d69129a 0x1fa4537885115ae 0x18c00487e30fce 0x196426281d90046) (w 0x42840018a5701a6 0xec00f804913fa 0x269451c8a4b110e 0x294c0138a1f0056))) (q (q (w 0xe00280390002 0xdd431986cd0029 0x92004c41b1a16 0x434d82330e3e) (w 0x295c01080090dd2 0xe40158a43143e 0x3632c8ed28013 0xa2003c5db000d)) (q (w 0x1c44c905d15b2 0x242c4800d1212 0x269451c8a4b110e 0x294c01584ed1486) (w 0x9c00180390002 0x33e44154007800a 0x20d2004c5871e7a 0x2a006c40119ce)))) (q (q (q (w 0xe64006857f1a06 0x2cba005c1d90252 0x340058c23036e 0x18c1578031067a) (w 0x1ffc4b3825f00ce 0xe6400780bf0efa 0x13141ef815b0252 0x428406981d90012)) (q (w 0x292c443800713fa 0x9c50f89a51472 0x13b40bf800114a6 0x1401580390006) (w 0x1e2e680488007 0xe01c8a1f0006 0x13b40248d6b01a5 0xac4d281530b9a))) (w 0xb444728001143e 0x9c0aa80390006 0x13 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1117025210953547841),(1,1116992773682806849),(2,229),(3,136353871036502),(4,9335169504517754110017),(6,279803768244486401301961457686),(8,183),(9,249),(12,16643981376),(14,1261025489527685125),(19,16644489240),(21,2031719),(25,614083245004300069596115247159),(28,16644489337),(35,10330505465492771381255),(36,136354475016278),(70,8052809881137044397161287738605572),(105,136353871233054),(212,2150175606465101724096830399414301),(218,11806208971389683359769),(326,279805884528803071295477833760),(360,9150287705672744706081),(394,29319845686869884097708052),(965,3449113),(968,3547417),(983,30830043577577798159613956),(986,1783483730447679532),(1091,1491011),(1324,11806208974138932191261),(1333,3383607),(1396,10330469431197724491796),(1501,12987016787981905764384),(1750,11437274089914821238809),(2128,9150666049822886010953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2722931 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x2e0d481830019 0x3ac07187910119 0x2c5dd8315106a 0xd8c1ab82af0f6a) (w 0x4a42628a59036a 0x38c3d7400b8732 0x2ba400e8047051a 0x1f94535878b1b5a)) (q (w 0x34c094800b0fc2 0x292c44385cd0092 0x2394529802b134a 0x42840aa800305a2) (w 0x295c00489fd0002 0x1401c8a1f004e 0x401980068003 0xe44d28a1f0006))) (q (w 0x4401c89a50dba 0xe400c40018026 0x980110002 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h92 h111 h116 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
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
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4114,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1758,Z2474⟩,⟨⟨Z181,Z3901,Z181,Z181⟩,Z1128,(R u37 Z1915 37),Z2802⟩,⟨⟨Z489,Z3973,Z489,Z489⟩,(R u92 Z1370 92),Z2135,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z676,Z4043,Z676,Z676⟩,Z1542,Z2332,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),Z4131,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1808,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z300,Z3921,Z300,Z300⟩,(R u85 Z1168 85),(R u37 Z1962 37),Z2855⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,(R u92 Z1434 92),(R Z2169 u122 122),(R u127 Z3246 127)⟩,⟨⟨(R Z746 u47 47),Z4060,(R Z746 u47 47),(R Z746 u47 47)⟩,(R u127 Z1583 127),Z2361,Z3467⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 Z1029 92),Z4150,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R Z1842 u44 44),Z2655⟩,⟨⟨Z402,Z3937,Z402,Z402⟩,Z1217,Z2022,(R Z2910 u116 116)⟩,⟨⟨Z548,Z4008,Z548,Z548⟩,(R u85 Z1475 85),Z2254,Z3301⟩,⟨⟨Z782,Z4077,Z782,Z782⟩,(R (R Z1628 u28 28) u64 64),Z2379,Z3551⟩⟩,⟨⟨⟨Z146,Z3861,Z146,Z146⟩,(R u21 Z1079 21),(R u101 Z1889 101),Z2768⟩,⟨⟨Z459,Z3955,Z459,Z459⟩,(R u121 Z1280 121),Z2052,Z3052⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4026 u20 20),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1513,Z2270,Z3331⟩,⟨⟨Z806,Z4095,Z806,Z806⟩,Z1727,(R u127 (R u111 Z2427 111) 127),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z4118,Z903,Z903⟩,Z1765,Z2541⟩,⟨⟨Z185,Z3905,Z185,Z185⟩,(R u21 Z1132 21),(R u101 Z1934 101),Z2812⟩,⟨⟨Z496,Z3978,Z496,Z496⟩,(R u92 Z1421 92),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3194⟩,⟨⟨Z698,Z4047,Z698,Z698⟩,Z1546,Z2341,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z4136,Z971,Z971⟩,Z1814,Z2636⟩,⟨⟨Z334,Z3925,Z334,Z334⟩,Z1180,(R u101 Z1987 101),Z2875⟩,⟨⟨Z518,Z3995,Z518,Z518⟩,(R u92 Z1438 92),Z2198,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z751,Z4065,Z751,Z751⟩,Z1591,Z2367,Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1052 21),Z4155,(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1848,Z2664⟩,⟨⟨Z406,Z3942,Z406,Z406⟩,Z1223,Z2030,(R u121 Z2941 121)⟩,⟨⟨Z555,Z4012,Z555,Z555⟩,(R u85 Z1484 85),Z2258,Z3307⟩,⟨⟨Z786,Z4082,Z786,Z786⟩,(R u92 Z1644 92),(R u111 Z2412 111),Z3568⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,(R u21 Z1084 21),(R u101 Z1894 101),Z2777⟩,⟨⟨Z469,Z3961,Z469,Z469⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2056,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u92 Z607 92),(R Z4030 u20 20),(R u92 Z607 92),(R u92 Z607 92)⟩,Z1518,Z2274,Z3339⟩,⟨⟨Z816,Z4099,Z816,Z816⟩,Z1734,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4122,Z922,Z922⟩,Z1774,Z2560⟩,⟨⟨Z191,Z3909,Z191,Z191⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R u127 Z2837 127)⟩,⟨⟨Z501,Z3983,Z501,Z501⟩,(R u92 Z1425 92),Z2152,(R Z3205 u122 122)⟩,⟨⟨Z720,Z4052,Z720,Z720⟩,Z1553,Z2345,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z4141,Z982,Z982⟩,Z1825,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z353,Z3929,Z353,Z353⟩,Z1196,(R u101 Z1997 101),(R Z2883 u64 64)⟩,⟨⟨Z522,Z3999,Z522,Z522⟩,(R u92 Z1442 92),(R u111 Z2209 111),(R u127 Z3293 127)⟩,⟨⟨Z761,Z4069,Z761,Z761⟩,(R u127 Z1597 127),Z2371,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1064 85),Z4159,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R Z1865 u116 116),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3946,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1228,Z2043,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z559,(R Z4018 u20 20),Z559,Z559⟩,Z1496,Z2262,Z3319⟩,⟨⟨Z790,Z4086,Z790,Z790⟩,(R u37 (R u1 Z1672 1) 37),(R u127 (R u111 Z2416 111) 127),Z3578⟩⟩,⟨⟨⟨Z173,Z3876,Z173,Z173⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),Z2792⟩,⟨⟨Z473,Z3965,Z473,Z473⟩,(R u92 Z1316 92),(R u121 Z2093 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z622,Z4035,Z622,Z622⟩,Z1530,(R u101 Z2307 101),Z3357⟩,⟨⟨Z822,Z4105,Z822,Z822⟩,Z1750,(R (R Z2461 u44 44) u64 64),Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z929,Z4127,Z929,Z929⟩,Z1798,(R Z2567 u58 58)⟩,⟨⟨Z287,Z3915,Z287,Z287⟩,(R u85 Z1158 85),Z1957,(R u127 Z2841 127)⟩,⟨⟨Z505,Z3987,Z505,Z505⟩,(R u92 Z1429 92),(R Z2164 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z724,Z4056,Z724,Z724⟩,Z1559,Z2354,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z4145,Z1018,Z1018⟩,Z1834,Z2649⟩,⟨⟨Z379,Z3933,Z379,Z379⟩,(R Z1205 u20 20),Z2016,(R Z2906 u116 116)⟩,⟨⟨Z543,Z4003,Z543,Z543⟩,Z1447,Z2250,(R u127 Z3297 127)⟩,⟨⟨Z777,Z4073,Z777,Z777⟩,Z1606,Z2375,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3856,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1869 u116 116),Z2764⟩,⟨⟨(R u65 Z446 65),Z3951,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),Z2048,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z567,(R Z4022 u20 20),Z567,Z567⟩,Z1504,Z2266,Z3325⟩,⟨⟨Z796,Z4090,Z796,Z796⟩,(R u101 (R u65 Z1704 65) 101),(R u111 Z2421 111),Z3609⟩⟩,⟨⟨⟨Z177,Z3895,Z177,Z177⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z2796⟩,⟨⟨Z479,Z3969,Z479,Z479⟩,Z1341,(R u121 Z2106 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z650,Z4039,Z650,Z650⟩,Z1538,(R u111 (R u101 Z2317 101) 111),Z3399⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4109,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1754,(R u111 Z2468 111),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z883,Z4115,Z883,Z883⟩,Z1760,Z2487⟩,⟨⟨Z182,Z3902,Z182,Z182⟩,Z1129,Z1931,Z2803⟩,⟨⟨Z491,Z3974,Z491,Z491⟩,(R u92 Z1372 92),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3187⟩,⟨⟨Z681,Z4044,Z681,Z681⟩,Z1543,Z2333,Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3747,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z968,Z4133,Z968,Z968⟩,Z1810,(R Z2592 u122 122)⟩,⟨⟨(R Z323 u5 5),(R Z3922 u20 20),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1169 85),(R u37 Z1970 37),Z2859⟩,⟨⟨Z515,Z3992,Z515,Z515⟩,(R u92 Z1435 92),Z2170,(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨(R Z747 u47 47),Z4061,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u127 Z1586 127),Z2362,Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1038 u116 116),Z4151,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1843 u44 44),Z2658⟩,⟨⟨Z403,Z3938,Z403,Z403⟩,Z1220,Z2025,(R Z2911 u116 116)⟩,⟨⟨Z550,Z4009,Z550,Z550⟩,(R u85 Z1478 85),Z2255,Z3302⟩,⟨⟨Z783,Z4079,Z783,Z783⟩,(R (R Z1629 u28 28) u64 64),Z2381,Z3563⟩⟩,⟨⟨⟨Z150,Z3862,Z150,Z150⟩,(R u21 Z1080 21),(R u101 Z1890 101),Z2770⟩,⟨⟨Z460,Z3957,Z460,Z460⟩,Z1282,Z2053,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4027 u20 20),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1514,Z2271,Z3333⟩,⟨⟨Z810,Z4096,Z810,Z810⟩,Z1728,(R u127 (R u111 Z2428 111) 127),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z904 u20 20),Z4119,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1770,Z2553⟩,⟨⟨Z186,Z3906,Z186,Z186⟩,(R u21 Z1133 21),(R u101 Z1935 101),Z2813⟩,⟨⟨Z497,Z3979,Z497,Z497⟩,(R u92 Z1422 92),(R (R Z2143 u44 44) u58 58),Z3198⟩,⟨⟨Z709,Z4048,Z709,Z709⟩,Z1547,Z2342,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z4137,Z972,Z972⟩,Z1817,Z2639⟩,⟨⟨Z335,Z3926,Z335,Z335⟩,Z1182,(R u101 Z1988 101),Z2878⟩,⟨⟨Z519,Z3996,Z519,Z519⟩,(R u92 Z1439 92),(R u111 Z2201 111),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u111 Z754 111),Z4066,(R u111 Z754 111),(R u111 Z754 111)⟩,(R u127 Z1592 127),Z2368,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4156,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1849,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z408 1),(R Z3943 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,Z2031,(R u121 Z2942 121)⟩,⟨⟨Z556,Z4013,Z556,Z556⟩,(R u85 Z1488 85),Z2259,Z3308⟩,⟨⟨Z787,Z4083,Z787,Z787⟩,Z1656,(R u111 Z2413 111),Z3569⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1085 21),(R u101 Z1895 101),Z2778⟩,⟨⟨Z470,Z3962,Z470,Z470⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2058,(R u121 Z3137 121)⟩,⟨⟨Z613,(R Z4031 u20 20),Z613,Z613⟩,Z1519,Z2276,Z3341⟩,⟨⟨Z817,Z4100,Z817,Z817⟩,Z1735,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z4124,Z924,Z924⟩,Z1791,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R Z270 u5 5),Z3910,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1144 21),(R u101 Z1939 101),Z2838⟩,⟨⟨Z502,Z3984,Z502,Z502⟩,(R u92 Z1426 92),Z2154,(R Z3206 u122 122)⟩,⟨⟨Z721,Z4053,Z721,Z721⟩,Z1554,Z2346,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,Z4142,Z983,Z983⟩,Z1828,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z371,Z3930,Z371,Z371⟩,Z1197,(R u111 (R u101 Z1998 101) 111),(R Z2884 u64 64)⟩,⟨⟨Z538,Z4000,Z538,Z538⟩,(R u92 Z1443 92),Z2211,(R u127 Z3294 127)⟩,⟨⟨(R u111 Z763 111),Z4070,(R u111 Z763 111),(R u111 Z763 111)⟩,(R u127 Z1598 127),Z2372,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1066 85),Z4162,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1866,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3948,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1229,Z2044,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z560,(R Z4019 u20 20),Z560,Z560⟩,Z1500,Z2263,Z3321⟩,⟨⟨Z793,Z4087,Z793,Z793⟩,(R u101 (R u65 Z1692 65) 101),(R u111 Z2417 111),Z3579⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,(R u85 Z1105 85),Z1905,Z2793⟩,⟨⟨Z474,Z3966,Z474,Z474⟩,(R u92 Z1325 92),(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨(R Z643 u5 5),Z4036,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1532,(R u101 Z2310 101),Z3359⟩,⟨⟨Z826,Z4106,Z826,Z826⟩,Z1751,(R u111 Z2462 111),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,Z4128,Z930,Z930⟩,Z1799,Z2586⟩,⟨⟨Z288,Z3918,Z288,Z288⟩,(R u85 Z1159 85),Z1958,(R u127 Z2849 127)⟩,⟨⟨Z506,Z3988,Z506,Z506⟩,(R u92 Z1430 92),(R Z2166 u122 122),(R u127 Z3239 127)⟩,⟨⟨Z736,Z4057,Z736,Z736⟩,Z1561,Z2356,Z3458⟩⟩,⟨⟨⟨Z87,Z3780,Z87,Z87⟩,⟨(R u92 Z1020 92),Z4146,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1837,Z2650⟩,⟨⟨Z391,Z3934,Z391,Z391⟩,Z1214,Z2017,(R Z2907 u116 116)⟩,⟨⟨Z544,Z4004,Z544,Z544⟩,(R u21 Z1449 21),Z2251,(R u127 Z3298 127)⟩,⟨⟨Z778,Z4074,Z778,Z778⟩,Z1608,Z2376,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R Z1870 u116 116),Z2765⟩,⟨⟨(R u65 Z447 65),Z3952,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),Z2049,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z586 u28 28),(R Z4023 u20 20),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1507,Z2267,Z3326⟩,⟨⟨Z797,Z4091,Z797,Z797⟩,Z1712,(R u127 (R u111 Z2424 111) 127),Z3610⟩⟩,⟨⟨⟨Z178,Z3897,Z178,Z178⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2797⟩,⟨⟨Z481,Z3970,Z481,Z481⟩,(R u59 Z1360 59),(R u121 Z2109 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z654,Z4040,Z654,Z654⟩,Z1539,(R u101 Z2320 101),Z3403⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4110,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1755,(R u111 Z2470 111),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z900,Z4116,Z900,Z900⟩,Z1761,(R u121 Z2516 121)⟩,⟨⟨Z183,Z3903,Z183,Z183⟩,(R u21 Z1130 21),(R u101 Z1932 101),Z2804⟩,⟨⟨Z492,Z3975,Z492,Z492⟩,(R u92 Z1375 92),(R (R Z2139 u41 41) u44 44),Z3188⟩,⟨⟨Z694,Z4045,Z694,Z694⟩,Z1544,Z2335,Z3428⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z4134,Z969,Z969⟩,Z1811,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z331,Z3923,Z331,Z331⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2871⟩,⟨⟨Z516,Z3993,Z516,Z516⟩,(R u92 Z1436 92),(R (R (R Z2192 u41 41) u44 44) u47 47),(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨(R Z748 u47 47),Z4062,(R Z748 u47 47),(R Z748 u47 47)⟩,(R u127 Z1588 127),Z2365,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1046 21),Z4152,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R Z1844 u44 44),Z2659⟩,⟨⟨Z404,Z3940,Z404,Z404⟩,Z1221,Z2028,(R u121 Z2939 121)⟩,⟨⟨Z551,Z4010,Z551,Z551⟩,(R u85 Z1481 85),Z2256,Z3304⟩,⟨⟨Z784,Z4080,Z784,Z784⟩,(R (R Z1631 u28 28) u64 64),(R u111 Z2409 111),Z3564⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2771⟩,⟨⟨Z462,Z3958,Z462,Z462⟩,Z1288,Z2054,(R u92 Z3097 92)⟩,⟨⟨(R u92 Z594 92),(R Z4028 u20 20),(R u92 Z594 92),(R u92 Z594 92)⟩,Z1515,Z2272,Z3335⟩,⟨⟨Z814,Z4097,Z814,Z814⟩,Z1729,(R u111 Z2430 111),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),Z4120,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1771,Z2554⟩,⟨⟨Z187,Z3907,Z187,Z187⟩,(R u21 Z1140 21),(R u101 Z1936 101),Z2816⟩,⟨⟨Z498,(R Z3981 u20 20),Z498,Z498⟩,(R u92 Z1423 92),Z2145,Z3199⟩,⟨⟨Z718,Z4050,Z718,Z718⟩,Z1548,Z2343,Z3436⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z4138,Z980,Z980⟩,Z1818,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z343,Z3927,Z343,Z343⟩,Z1190,(R u111 (R u101 Z1995 101) 111),(R Z2880 u64 64)⟩,⟨⟨Z520,Z3997,Z520,Z520⟩,(R u92 Z1440 92),(R u111 Z2203 111),(R u127 Z3291 127)⟩,⟨⟨(R u111 Z757 111),Z4067,(R u111 Z757 111),(R u111 Z757 111)⟩,(R u127 Z1595 127),Z2369,Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1060 85),Z4157,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1851,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3944,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1226,Z2034,(R u121 Z2943 121)⟩,⟨⟨Z557,Z4014,Z557,Z557⟩,(R u85 Z1490 85),Z2260,Z3317⟩,⟨⟨Z788,Z4084,Z788,Z788⟩,Z1659,(R u127 (R u111 Z2414 111) 127),Z3570⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3874,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1086 21),(R u101 Z1896 101),Z2790⟩,⟨⟨Z471,(R Z3963 u20 20),Z471,Z471⟩,(R (R Z1313 u25 25) u58 58),Z2059,(R u121 Z3138 121)⟩,⟨⟨Z618,(R Z4032 u20 20),Z618,Z618⟩,Z1525,(R u37 Z2285 37),Z3351⟩,⟨⟨Z818,Z4103,Z818,Z818⟩,Z1737,(R (R Z2459 u47 47) u64 64),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z4125,Z925,Z925⟩,Z1796,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z284,Z3912,Z284,Z284⟩,(R u85 Z1156 85),(R u101 Z1940 101),Z2839⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,(R u92 Z1427 92),Z2156,(R Z3207 u122 122)⟩,⟨⟨Z722,Z4054,Z722,Z722⟩,Z1556,Z2348,Z3447⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,Z4143,Z988,Z988⟩,Z1830,(R Z2646 u123 123)⟩,⟨⟨Z372,Z3931,Z372,Z372⟩,Z1202,(R u101 Z2000 101),(R Z2885 u64 64)⟩,⟨⟨Z539,Z4001,Z539,Z539⟩,(R u92 Z1445 92),(R u111 Z2214 111),(R u127 Z3295 127)⟩,⟨⟨(R u111 Z766 111),Z4071,(R u111 Z766 111),(R u111 Z766 111)⟩,(R u127 Z1599 127),Z2373,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1068 85),Z4163,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R Z1867 u116 116),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z440 65),Z3949,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1230,Z2045,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z565,(R Z4020 u20 20),Z565,Z565⟩,Z1501,Z2264,Z3322⟩,⟨⟨Z794,Z4088,Z794,Z794⟩,(R u101 (R u65 Z1698 65) 101),(R u127 (R u111 Z2418 111) 127),Z3602⟩⟩,⟨⟨⟨Z175,Z3879,Z175,Z175⟩,(R u85 Z1106 85),(R u37 Z1906 37),Z2794⟩,⟨⟨Z475,Z3967,Z475,Z475⟩,(R u92 Z1328 92),(R u121 Z2100 121),Z3158⟩,⟨⟨Z645,Z4037,Z645,Z645⟩,Z1533,(R u111 (R u101 Z2313 101) 111),Z3375⟩,⟨⟨Z830,Z4107,Z830,Z830⟩,Z1752,(R u111 Z2465 111),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z4129,Z934,Z934⟩,Z1800,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z291,Z3919,Z291,Z291⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R u127 Z2850 127)⟩,⟨⟨Z509,Z3989,Z509,Z509⟩,(R u92 Z1431 92),(R Z2167 u122 122),(R u127 (R u111 Z3240 111) 127)⟩,⟨⟨Z741,Z4058,Z741,Z741⟩,Z1570,Z2358,Z3460⟩⟩,⟨⟨⟨Z88,Z3782,Z88,Z88⟩,⟨(R u92 Z1023 92),Z4148,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R Z1839 u44 44),Z2652⟩,⟨⟨Z400,Z3935,Z400,Z400⟩,Z1215,Z2019,(R Z2908 u116 116)⟩,⟨⟨Z545,Z4006,Z545,Z545⟩,(R u21 Z1455 21),Z2252,(R u127 Z3299 127)⟩,⟨⟨Z780,Z4075,Z780,Z780⟩,Z1620,Z2377,Z3545⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,(R u21 Z1077 21),(R u37 Z1879 37),Z2766⟩,⟨⟨(R u65 Z450 65),Z3953,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1274 121),Z2050,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4024 u20 20),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1511,Z2268,Z3327⟩,⟨⟨Z804,Z4092,Z804,Z804⟩,Z1724,(R u127 (R u111 Z2425 111) 127),Z3612⟩⟩,⟨⟨⟨Z179,Z3899,Z179,Z179⟩,(R u85 Z1111 85),(R u37 Z1911 37),Z2798⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,(R (R Z1362 u25 25) u28 28),Z2112,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4041,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,Z2329,Z3412⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4111,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1756,Z2472,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4117,Z901,Z901⟩,Z1763,Z2537⟩,⟨⟨Z184,Z3904,Z184,Z184⟩,(R u21 Z1131 21),(R u101 Z1933 101),Z2806⟩,⟨⟨Z495,Z3977,Z495,Z495⟩,(R Z1393 u123 123),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3193⟩,⟨⟨Z697,Z4046,Z697,Z697⟩,Z1545,Z2340,Z3432⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z4135,Z970,Z970⟩,Z1813,Z2594⟩,⟨⟨Z332,Z3924,Z332,Z332⟩,(R u85 Z1171 85),(R u111 (R u101 Z1986 101) 111),Z2872⟩,⟨⟨Z517,Z3994,Z517,Z517⟩,(R u92 Z1437 92),(R u111 Z2197 111),(R u127 Z3252 127)⟩,⟨⟨(R Z749 u47 47),Z4063,(R Z749 u47 47),(R Z749 u47 47)⟩,(R u127 Z1589 127),Z2366,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1048 21),Z4154,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1846,Z2661⟩,⟨⟨Z405,Z3941,Z405,Z405⟩,Z1222,Z2029,(R u121 Z2940 121)⟩,⟨⟨Z554,Z4011,Z554,Z554⟩,(R u85 Z1482 85),Z2257,Z3306⟩,⟨⟨Z785,Z4081,Z785,Z785⟩,(R (R Z1632 u28 28) u64 64),(R u127 (R u111 Z2411 111) 127),Z3566⟩⟩,⟨⟨⟨Z156,Z3864,Z156,Z156⟩,(R u21 Z1083 21),(R u101 Z1892 101),Z2776⟩,⟨⟨Z463,Z3959,Z463,Z463⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2055,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u92 Z605 92),(R Z4029 u20 20),(R u92 Z605 92),(R u92 Z605 92)⟩,Z1516,Z2273,Z3337⟩,⟨⟨Z815,Z4098,Z815,Z815⟩,Z1732,Z2435,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4121,Z921,Z921⟩,Z1773,Z2557⟩,⟨⟨Z188,Z3908,Z188,Z188⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R Z2832 u63 63)⟩,⟨⟨Z500,(R Z3982 u20 20),Z500,Z500⟩,(R u92 Z1424 92),Z2148,Z3204⟩,⟨⟨Z719,Z4051,Z719,Z719⟩,Z1550,Z2344,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,Z4139,Z981,Z981⟩,Z1822,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z352 u69 69),Z3928,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1191,(R u101 Z1996 101),(R Z2881 u64 64)⟩,⟨⟨Z521,Z3998,Z521,Z521⟩,(R u92 Z1441 92),(R u111 Z2207 111),(R u127 Z3292 127)⟩,⟨⟨(R u111 Z759 111),Z4068,(R u111 Z759 111),(R u111 Z759 111)⟩,Z1596,Z2370,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1062 85),Z4158,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1859,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z417 1),Z3945,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,Z2042,(R u121 Z2944 121)⟩,⟨⟨Z558,(R Z4017 u20 20),Z558,Z558⟩,(R u85 Z1493 85),Z2261,Z3318⟩,⟨⟨Z789,Z4085,Z789,Z789⟩,(R u37 (R u1 Z1666 1) 37),(R u111 Z2415 111),Z3572⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,(R u85 Z1103 85),(R u101 Z1898 101),Z2791⟩,⟨⟨Z472,Z3964,Z472,Z472⟩,(R (R Z1314 u28 28) u58 58),Z2061,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z621,Z4034,Z621,Z621⟩,Z1529,(R u111 (R u101 Z2304 101) 111),Z3352⟩,⟨⟨Z819,Z4104,Z819,Z819⟩,Z1749,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z927,Z4126,Z927,Z927⟩,Z1797,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z286,Z3914,Z286,Z286⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u127 Z2840 127)⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,(R u92 Z1428 92),Z2158,(R Z3209 u122 122)⟩,⟨⟨Z723,Z4055,Z723,Z723⟩,Z1558,Z2353,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1017 92),Z4144,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1831,Z2648⟩,⟨⟨Z378,Z3932,Z378,Z378⟩,(R Z1203 u20 20),Z2011,Z2887⟩,⟨⟨Z542,Z4002,Z542,Z542⟩,(R u92 Z1446 92),(R Z2220 u123 123),(R u127 Z3296 127)⟩,⟨⟨Z771,Z4072,Z771,Z771⟩,Z1600,Z2374,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1073 85),Z4165,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R Z1868 u116 116),Z2753⟩,⟨⟨(R u65 Z441 65),Z3950,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1265 121),Z2046,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z566,(R Z4021 u20 20),Z566,Z566⟩,Z1503,Z2265,Z3323⟩,⟨⟨Z795,Z4089,Z795,Z795⟩,(R u101 (R u65 Z1703 65) 101),(R u127 (R u111 Z2420 111) 127),Z3608⟩⟩,⟨⟨⟨Z176,Z3881,Z176,Z176⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2795⟩,⟨⟨Z478,Z3968,Z478,Z478⟩,(R Z1339 u122 122),(R u121 Z2102 121),Z3178⟩,⟨⟨Z647,Z4038,Z647,Z647⟩,Z1536,(R u111 (R u101 Z2316 101) 111),Z3390⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4108,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1753,(R u111 Z2466 111),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4130,Z936,Z936⟩,Z1801,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z296 u69 69),Z3920,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1961 37),Z2851⟩,⟨⟨Z512,Z3990,Z512,Z512⟩,(R u92 Z1433 92),(R Z2168 u122 122),(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨Z745,Z4059,Z745,Z745⟩,(R Z1579 u63 63),Z2359,Z3465⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3783,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1026 92),Z4149,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R Z1840 u44 44),Z2653⟩,⟨⟨Z401,Z3936,Z401,Z401⟩,Z1216,Z2020,Z2909⟩,⟨⟨Z547,Z4007,Z547,Z547⟩,(R u21 Z1461 21),Z2253,(R u127 Z3300 127)⟩,⟨⟨Z781,Z4076,Z781,Z781⟩,(R Z1627 u28 28),Z2378,Z3546⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R u21 Z1078 21),(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,(R u121 Z1277 121),Z2051,(R (R u59 Z3024 59) u63 63)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4025 u20 20),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1512,Z2269,Z3328⟩,⟨⟨Z805,Z4093,Z805,Z805⟩,Z1726,(R u111 Z2426 111),Z3613⟩⟩,⟨⟨⟨Z180,(R Z3900 u20 20),Z180,Z180⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2799⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,(R u92 Z1369 92),Z2117,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z671,Z4042,Z671,Z671⟩,Z1541,Z2330,Z3417⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4112,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1757,Z2473,Z3656⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
