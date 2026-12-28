import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2457642 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136351656640566) (lf 286739) (lf 286739)) (lf 1369155862660497452) (lf 1761367) (lf 141303419363537)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280857) (lf 51133398278171) (lf 3162371)) (node (lf 14832378013) (lf 117111747289283) (lf 140202699579599) (lf 3440955)) (node (lf 100617059377319) (lf 14832738501) (lf 991345) (lf 3441021))) (node (node (node (lf 1417373) (lf 1736788) (lf 1417373) (lf 1417373)) (lf 11363464596172608782356) (lf 118761685827734) (lf 206716306915384)) (node (node (lf 963870386419851410) (lf 139654889193596) (lf 963870386419851410) (lf 963870386419851410)) (lf 33539064504365) (lf 53332555767885) (lf 3178765)) (node (lf 10805829783) (lf 127007486189767) (lf 141302345490641) (lf 3277139)) (node (lf 101716705222793) (lf 16040730831) (lf 1071986469458493610) (lf 117657945423896))) (node (node (node (lf 3422740499) (lf 131954818023496) (lf 3422740499) (lf 3422740499)) (lf 11437260579666835947558) (lf 53332287332377) (lf 1794235)) (node (lf 7969714099905612644488) (lf 1564735) (lf 123709890928797) (lf 3326231)) (node (lf 123705863954585) (lf 110514274869385) (lf 6913024067) (lf 3318163)) (node (lf 1053944579064422562) (lf 132505178595529) (lf 1135039063399416012) (lf 119858042454056))) (node (node (node (lf 117108257235091) (lf 128657222615126) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136309) (lf 119311441666201) (lf 17249067247)) (node (lf 981886983818403986) (lf 1597507) (lf 69825498701903) (lf 3309867)) (node (lf 3020234789) (lf 981897982156300482) (lf 13208364209366475784230) (lf 3391859)) (node (lf 8707709976289488486564) (lf 6107586579) (lf 132507192090799) (lf 126455917625396)))) (node (node (node (node (lf 1335443) (lf 109963645616186) (lf 1335443) (lf 1335443)) (lf 131953275027628) (lf 47834326425623) (lf 1153054011731837136)) (node (node (lf 100615582834835) (lf 136354877866086) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424628641944) (lf 14967087323) (lf 3227907)) (node (lf 8117414157133615939732) (lf 116561924366530) (lf 9371954918370892693662) (lf 3547567)) (node (lf 127005338427555) (lf 5436465227) (lf 991273) (lf 3359103))) (node (node (node (lf 385055) (lf 1884262) (lf 385055) (lf 385055)) (lf 103916265447573) (lf 53332287348821) (lf 16711876792)) (node (lf 18143619768329) (lf 68723570860061) (lf 68725987057693) (lf 3293453)) (node (lf 12819095707) (lf 127008023044291) (lf 141302345474209) (lf 3490133)) (node (lf 828759099802173576) (lf 16040714439) (lf 8389501035) (lf 128653061865496))) (node (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 66526963769417) (lf 208915598770236)) (node (lf 7969822190145161560200) (lf 69823216672815) (lf 139103053717661) (lf 3522841)) (node (lf 123156108116120) (lf 972891882211819716) (lf 893027) (lf 3490145)) (node (lf 4094009381) (lf 132506252353737) (lf 62129856929895) (lf 131952670539816))) (node (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (lf 31339638497305) (lf 123709622493337) (lf 17114718399)) (node (lf 6241361947) (lf 6644392003) (lf 69825364418591) (lf 3391797)) (node (lf 99517413499043) (lf 1053962173398212802) (lf 15503769766) (lf 3252619)) (node (lf 7449468967) (lf 51132995510293) (lf 140203907735759) (lf 138550545711156)))) (node (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (lf 3557187603) (lf 12617996333166656798742) (lf 1153054011731607728)) (node (node (lf 118209782161559) (lf 136355146301546) (lf 118209782161559) (lf 118209782161559)) (lf 33539064487979) (lf 53332555817037) (lf 3416479)) (node (lf 6375612447) (lf 56630687899719) (lf 53332690051105) (lf 3195211)) (node (lf 1035923583082487970) (lf 5302214727) (lf 1925227) (lf 3506559))) (node (node (node (lf 1695903) (lf 2064508) (lf 1695903) (lf 1695903)) (lf 101167217803412) (lf 53332287348809) (lf 2072811)) (node (lf 84628054252200188107210760) (lf 103916399665325) (lf 123709890978005) (lf 3244303)) (node (lf 14966841503) (lf 1035945575865442498) (lf 9445746397716005126304) (lf 3424599)) (node (lf 58827831894059) (lf 53331750412361) (lf 68727060930637) (lf 139648178307096))) (node (node (node (lf 46732801122323) (lf 128657088397396) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168998) (lf 123709622509781) (lf 17249050845)) (node (lf 50031738707987) (lf 105015911309471) (lf 9298154428528259072156) (lf 3277083)) (node (lf 11208532131) (lf 972891882211803272) (lf 6644342821) (lf 3424615)) (node (lf 12684992683) (lf 5839167571) (lf 69826572574767) (lf 100067638165556))) (node (node (node (lf 954848893111279762) (lf 131956025983066) (lf 954848893111279762) (lf 954848893111279762)) (lf 101717107974313) (lf 136904298930377) (lf 141304358969569)) (node (lf 4093878293) (lf 111063963566275) (lf 123710025195679) (lf 3522869)) (node (lf 98967590600869) (lf 5436448837) (lf 991335) (lf 3449251)) (node (lf 12819243183) (lf 12544200349672429617172) (lf 131407411994799) (lf 109963377180726)))) (node (node (node (node (lf 11275534473) (lf 136351925076026) (lf 11275534473) (lf 11275534473)) (lf 3959840803) (lf 119311441649815) (lf 679987)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 11584834534455804051482) (lf 68725718605909) (lf 3547567)) (node (lf 4228112407) (lf 113812943986883) (lf 12986944728738332016672) (lf 3211601)) (node (lf 101716168335525) (lf 7449731143) (lf 13355938164705535475786) (lf 102264782405656))) (node (node (node (lf 1812111379) (lf 119860189937736) (lf 1812111379) (lf 1812111379)) (lf 34638441930803) (lf 48934106505241) (lf 2089179)) (node (lf 119307817394327) (lf 139100905971869) (lf 139103053766869) (lf 3227925)) (node (lf 53328528777241) (lf 5436416071) (lf 876643) (lf 3391835)) (node (lf 102815948431523) (lf 62128917192777) (lf 132507057873101) (lf 1376296))) (node (node (node (lf 46732801187861) (lf 139652204838996) (lf 46732801187861) (lf 46732801187861)) (lf 104465886920854) (lf 123709622509769) (lf 210015244632158)) (node (lf 120407194837147) (lf 1144019321196298414) (lf 69825498701915) (lf 3227943)) (node (lf 29139809902627) (lf 58829979607107) (lf 1892455) (lf 3285391)) (node (lf 15906250925) (lf 6107619411) (lf 69826438291535) (lf 116560312827956))) (node (node (node (lf 30238650343447) (lf 126458870415456) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297257) (lf 8265118743802991411352) (lf 141304224686305)) (node (lf 10537361557) (lf 5704851525) (lf 140202833862863) (lf 3506487)) (node (lf 56628540203047) (lf 14027432139) (lf 7584145449) (lf 3219847)) (node (lf 12819226791) (lf 990910679573102740) (lf 9372022478413690945710) (lf 123157516910646))))) (node (node (node (node (node (lf 548883) (lf 138550679928886) (lf 548883) (lf 548883)) (lf 132503030849705) (lf 52232775721043) (lf 141303419363505)) (node (node (lf 10256632915856673923090) (lf 139653010145376) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 136901614182553) (lf 12765570287955625001034) (lf 3187075)) (node (lf 12684861589) (lf 117111747322053) (lf 140202699579551) (lf 3277117)) (node (lf 127005338443943) (lf 15906480325) (lf 925769) (lf 3473789))) (node (node (node (lf 1679517) (lf 1753174) (lf 1679517) (lf 1679517)) (lf 11363446580124630417428) (lf 999917878962077846) (lf 17181909208)) (node (lf 1253401) (lf 33539064504349) (lf 68725987057749) (lf 3195149)) (node (lf 12819112095) (lf 127008023060679) (lf 123709890961617) (lf 3375445)) (node (lf 828759099802173604) (lf 13893198023) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 5570256915) (lf 136352864600136) (lf 5570256915) (lf 5570256915)) (lf 11437260579666835947542) (lf 66526426865737) (lf 1144052859522465978)) (node (lf 7969822190145161576596) (lf 69823216705591) (lf 139103322218701) (lf 3408153)) (node (lf 123705863938201) (lf 119311039013063) (lf 6913024035) (lf 3375457)) (node (lf 3020251173) (lf 132506252353743) (lf 1135039063399415980) (lf 123156577386536))) (node (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 31339772715033) (lf 136903762043033) (lf 17249067231)) (node (lf 2214830107) (lf 4765294659) (lf 69825498701855) (lf 3211569)) (node (lf 3557105701) (lf 1053955576194228418) (lf 131407143297191) (lf 3424627)) (node (lf 4228243499) (lf 102157552558725185994768402) (lf 140203907735783) (lf 128654940913716)))) (node (node (node (node (lf 1597587) (lf 116560715481146) (lf 1597587) (lf 1597587)) (lf 3691421747) (lf 12617996333166656897094) (lf 1153054011731837104)) (node (node (lf 118207768879251) (lf 138553901154406) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424494424216) (lf 999920078253801626) (lf 3293443)) (node (lf 2214846491) (lf 1630279) (lf 9371950412022486253726) (lf 3227975)) (node (lf 127005875298467) (lf 5436465223) (lf 598057) (lf 3383707))) (node (node (node (lf 647199) (lf 1917034) (lf 647199) (lf 647199)) (lf 101716973625493) (lf 48934106603593) (lf 140754200232120)) (node (lf 48932092846101) (lf 68723570810925) (lf 68725718556749) (lf 3326221)) (node (lf 14966579355) (lf 127008023109831) (lf 9445746397716005191888) (lf 3539285)) (node (lf 828759099802157192) (lf 16040845519) (lf 68726792478797) (lf 131951596797976))) (node (node (node (lf 84672462880915) (lf 119860995244116) (lf 84672462880915) (lf 84672462880915)) (lf 105015777091751) (lf 53332287234073) (lf 208915598639164)) (node (lf 1269787) (lf 69823216672799) (lf 9298167940976811344076) (lf 3162395)) (node (lf 2885984291) (lf 936859236700815496) (lf 811045) (lf 3514795)) (node (lf 7315234853) (lf 1008921229322191048) (lf 69826572574827) (lf 136350717116456))) (node (node (node (lf 117110136316053) (lf 123159932829786) (lf 117110136316053) (lf 117110136316053)) (lf 66524279119913) (lf 136903762026697) (lf 1153061708313116862)) (node (lf 2214830101) (lf 13356277955) (lf 123710025195735) (lf 3424565)) (node (lf 99517413531813) (lf 5436448843) (lf 130857387475110) (lf 3375481)) (node (lf 7449600047) (lf 12544200349672429731908) (lf 140203907735727) (lf 139650057355316)))) (node (node (node (node (lf 145140366901257) (lf 126456320278586) (lf 145140366901257) (lf 145140366901257)) (lf 3959873587) (lf 12617996332616565440534) (lf 1153054011597390000)) (node (node (lf 100615985488019) (lf 138554169589866) (lf 100615985488019) (lf 100615985488019)) (lf 33539064487963) (lf 68725987057755) (lf 3449251)) (node (lf 2080595991) (lf 56630687883331) (lf 12986944728738600517712) (lf 3260747)) (node (lf 1384489) (lf 6375989323) (lf 59930565173291) (lf 92369177608216))) (node (node (node (lf 1695919) (lf 2080894) (lf 1695919) (lf 1695919)) (lf 103366241058964) (lf 66526963769431) (lf 2072795)) (node (lf 84628054252200188107194376) (lf 103916399665309) (lf 123709890977997) (lf 3260687)) (node (lf 8191210140627843104918) (lf 1646665) (lf 9445746397715736690848) (lf 3490135)) (node (lf 58827831861283) (lf 62128917192783) (lf 68727060930605) (lf 98967321215016))) (node (node (node (lf 29139004497941) (lf 131955623329876) (lf 29139004497941) (lf 29139004497941)) (lf 104465954168982) (lf 119311441764553) (lf 16980484285)) (node (lf 10404224882845128286226) (lf 140200551833775) (lf 1826911) (lf 3178785)) (node (lf 11476983971) (lf 1663051) (lf 892997) (lf 3359083)) (node (lf 15906218155) (lf 6107603027) (lf 69826438324327) (lf 102266661453876))) (node (node (node (lf 1237015) (lf 136354072559706) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 123709622395033) (lf 141304358904033)) (node (lf 6241361941) (lf 1613893) (lf 123710025162959) (lf 3359031)) (node (lf 1368103) (lf 7315529805) (lf 843849) (lf 3506553)) (node (lf 16040468655) (lf 121510599237781) (lf 140203773452495) (lf 116560447045686)))) (node (node (node (node (lf 13423018121) (lf 138550948364346) (lf 13423018121) (lf 13423018121)) (lf 1482805) (lf 122609976533143) (lf 203416228479026)) (node (node (lf 819742003801809042) (lf 139654083887216) (lf 819742003801809042) (lf 819742003801809042)) (lf 11584825526706189451290) (lf 51133398294557) (lf 3383707)) (node (lf 6375596055) (lf 118210990497987) (lf 141302345490653) (lf 3342673)) (node (lf 92919941079177) (lf 7449862223) (lf 13355938164705535475754) (lf 1245208))) (node (node (node (lf 3422724115) (lf 123158724870216) (lf 3422724115) (lf 3422724115)) (lf 31339772796951) (lf 66526426882073) (lf 2089147)) (node (lf 88520954912905) (lf 851282596235411612) (lf 121510733455517) (lf 3277077)) (node (lf 1297054836638056472) (lf 5973286921) (lf 811075) (lf 3440987)) (node (lf 129204361715875) (lf 12396716465226540220488) (lf 132507057873069) (lf 109962437656616))) (node (node (node (lf 10182836931263069331474) (lf 119861129461846) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1515577) (lf 136904298930391) (lf 210015244632126)) (node (lf 102815008776339) (lf 1144019321196298398) (lf 53332690001999) (lf 3457321)) (node (lf 2751766563) (lf 12175256455500821782594) (lf 6913024039) (lf 3309935)) (node (lf 12684992677) (lf 5839151171) (lf 69826438291503) (lf 117659824472116))) (node (node (node (lf 47830836387863) (lf 128657893703776) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 9150562459341049888920) (lf 141303956250849)) (node (lf 12684861595) (lf 5704884293) (lf 140202833862815) (lf 3522871)) (node (lf 10847144912193109418018) (lf 13758980293) (lf 8121016393) (lf 3375485)) (node (lf 16040452263) (lf 120960776315028) (lf 1974385) (lf 126456051843126))))) (node (node (node (node (node (lf 548899) (lf 139650191573046) (lf 548899) (lf 548899)) (lf 132503030833321) (lf 48934106587159) (lf 141303419347121)) (node (node (lf 10256777044239291965458) (lf 128658296356966) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 833265998702641304) (lf 12765570287955625000986) (lf 3195139)) (node (lf 14832345237) (lf 112163609419970) (lf 8265145767599913156766) (lf 3277119)) (node (lf 127005875314855) (lf 15906611405) (lf 925737) (lf 3506557))) (node (node (node (lf 1679533) (lf 1785946) (lf 1679533) (lf 1679533)) (lf 11363464594523139899412) (lf 122060220711062) (lf 17181909176)) (node (lf 18143619768341) (lf 68723570860085) (lf 53332555767837) (lf 3244301)) (node (lf 14966595743) (lf 118211393151171) (lf 141302345474265) (lf 3391829)) (node (lf 792726454291169416) (lf 16040714443) (lf 7584194667) (lf 123155503644696))) (node (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (lf 11437233557518980268054) (lf 48933972287513) (lf 2072701)) (node (lf 7969822186296669536392) (lf 69823216705583) (lf 139103322218653) (lf 3424537)) (node (lf 88521290514584) (lf 119310502125705) (lf 7181459523) (lf 3408225)) (node (lf 7315234859) (lf 132505178579145) (lf 1135037413930401964) (lf 126455112319016))) (node (node (node (lf 117110136283283) (lf 136353804124246) (lf 117110136283283) (lf 117110136283283)) (lf 66524279136297) (lf 123709622493385) (lf 17249067199)) (node (lf 1946378261) (lf 5033746499) (lf 69825364451415) (lf 3309873)) (node (lf 95119098552483) (lf 1053962173398221003) (lf 15973802182) (lf 3506547)) (node (lf 7449468971) (lf 1744981) (lf 132507192058063) (lf 131953475846196)))) (node (node (node (node (lf 1597603) (lf 117660227125306) (lf 1597603) (lf 1597603)) (lf 3959857203) (lf 12617996333166656897046) (lf 1085498367919390896)) (node (node (lf 100615985504407) (lf 139653412798566) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 1810525) (lf 3326211)) (node (lf 2214846487) (lf 47833655337027) (lf 1843297) (lf 3342663)) (node (lf 127005875364007) (lf 6376005711) (lf 7583899689) (lf 3408255))) (node (node (node (lf 148439304618014) (lf 1966192) (lf 148439304618014) (lf 148439304618014)) (lf 103366442524836) (lf 66526426882133) (lf 140754200232120)) (node (lf 84628054252200188107210772) (lf 68723570810909) (lf 68725718556701) (lf 3162383)) (node (lf 12819095703) (lf 963883583378350274) (lf 8302034753247350751392) (lf 3359063)) (node (lf 32438747504683) (lf 8781650092566125297862) (lf 68726792478765) (lf 136349643374616))) (node (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 101717107859607) (lf 66526963769369) (lf 1711436585126035516)) (node (lf 50031738724379) (lf 11732412989545260630046) (lf 9298167940976811344028) (lf 3195163)) (node (lf 2886000675) (lf 972888033719779464) (lf 7315677253) (lf 3391845)) (node (lf 7315365933) (lf 1080987069898670284) (lf 69826572574823) (lf 138549740404776))) (node (node (node (lf 117110136348821) (lf 126458467762266) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 119311307448473) (lf 141304359002361)) (node (lf 4093911069) (lf 13624713411) (lf 123710025195727) (lf 3473717)) (node (lf 94569275629730) (lf 6241755211) (lf 130857387475110) (lf 3408249)) (node (lf 11879702699) (lf 12544200349672429731860) (lf 140203773485287) (lf 102266795671606)))) (node (node (node (node (lf 145140367032329) (lf 128655343566906) (lf 145140367032329) (lf 145140367032329)) (lf 3691405347) (lf 122610110881991) (lf 811091)) (node (node (lf 118208171532435) (lf 139653681234026) (lf 118208171532435) (lf 118208171532435)) (lf 34638576115739) (lf 53332555816989) (lf 3482023)) (node (lf 4228112411) (lf 56630687948871) (lf 12986944728738600517664) (lf 3342667)) (node (lf 89462576903014139050622984) (lf 7449731147) (lf 61030076801099) (lf 98966247473176))) (node (node (node (lf 13825851550) (lf 116561655005256) (lf 13825851550) (lf 13825851550)) (lf 846777897163456660) (lf 53332287348761) (lf 2072763)) (node (lf 101715094462613) (lf 139100906021045) (lf 123709890977949) (lf 3293455)) (node (lf 1318945) (lf 44535120453701) (lf 9445746396616225063072) (lf 3539287)) (node (lf 10994736874783114616866) (lf 53331750395977) (lf 8389501005) (lf 100066832859176))) (node (node (node (lf 46731190542357) (lf 136353669906516) (lf 46731190542357) (lf 46731190542357)) (lf 101167352037526) (lf 136903762043093) (lf 1153060608667254972)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 53332690034775) (lf 3211553)) (node (lf 93469629776035) (lf 58829979623499) (lf 565285) (lf 3391851)) (node (lf 11879686309) (lf 5704933443) (lf 69826438324303) (lf 1474612))) (node (node (node (lf 30238247673875) (lf 138553095848026) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297269) (lf 136904298930329) (lf 141304224751857)) (node (lf 6241624093) (lf 5704818755) (lf 140202833862871) (lf 3408183)) (node (lf 56628540153895) (lf 7315497029) (lf 843817) (lf 3539321)) (node (lf 11745452199) (lf 121510330671253) (lf 140203773452463) (lf 117659958689846)))) (node (node (node (node (lf 368669) (lf 139650460008506) (lf 368669) (lf 368669)) (lf 33538661834773) (lf 122060287959238) (lf 2039929)) (node (node (lf 963857191877664914) (lf 138555109113976) (lf 963857191877664914) (lf 963857191877664914)) (lf 855787295844155546) (lf 68725718605901) (lf 3211529)) (node (lf 6375858207) (lf 127007083520195) (lf 123710025179345) (lf 3162451)) (node (lf 101716705222823) (lf 14027448519) (lf 13355938164705535279146) (lf 109961363914776))) (node (node (node (lf 5570207763) (lf 126457259802696) (lf 5570207763) (lf 5570207763)) (lf 34638441930775) (lf 53332287332425) (lf 1925339)) (node (lf 101715631349897) (lf 1135011022429847708) (lf 123709890928845) (lf 3162391)) (node (lf 88521357631641) (lf 114912455614661) (lf 811043) (lf 3490139)) (node (lf 837765199746654370) (lf 114912858317001) (lf 139104396091597) (lf 116559507521576))) (node (node (node (lf 10182981046451145187346) (lf 123159664394326) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 31339772813353) (lf 123709622509721) (lf 210015244501054)) (node (lf 120407194820755) (lf 1144019321196232862) (lf 69825498701911) (lf 3162411)) (node (lf 3557072931) (lf 12175328513094859710530) (lf 7449927751) (lf 3482023)) (node (lf 15906218149) (lf 5839151123) (lf 110620845065368920025317422) (lf 119858847760436))) (node (node (node (lf 47832447000599) (lf 131956428636256) (lf 47832447000599) (lf 47832447000599)) (lf 101716973658265) (lf 1794139) (lf 1157564759124410592)) (node (lf 10805813397) (lf 112713432342723) (lf 122610245099727) (lf 3359035)) (node (lf 100616656707747) (lf 14027432133) (lf 8121016361) (lf 3391869)) (node (lf 16040583343) (lf 118761551593620) (lf 141303419363565) (lf 128655075131446))))) (node (node (node (node (node (lf 141841429446674) (lf 1523770) (lf 141841429446674) (lf 141841429446674)) (lf 97318457409704) (lf 52232641470487) (lf 132507057660081)) (node (node (lf 87421443301523) (lf 131956831289446) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424628740264) (lf 12765570287405265141786) (lf 3219847)) (node (lf 14832607389) (lf 116561655931074) (lf 9371954918371161129118) (lf 3350935)) (node (lf 100617059360931) (lf 8707854109071898132676) (lf 991305) (lf 3539325))) (node (node (node (lf 13691617436) (lf 1835104) (lf 13691617436) (lf 13691617436)) (lf 103916265447589) (lf 1777753) (lf 140754200232120)) (node (lf 31337759301653) (lf 68723570860077) (lf 68725987057741) (lf 3260685)) (node (lf 10671579287) (lf 127007486173379) (lf 123709890961569) (lf 3424597)) (node (lf 828755251310133384) (lf 14966972615) (lf 68727060930667) (lf 126454038577176))) (node (node (node (lf 10403094675) (lf 139651399532616) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835849238) (lf 66526426865689) (lf 208915598770268)) (node (lf 7969822190145161576584) (lf 69823216705567) (lf 139103053717709) (lf 3490073)) (node (lf 123156108132508) (lf 114912455598217) (lf 7181459491) (lf 3440993)) (node (lf 7315267629) (lf 132506252353741) (lf 1957999) (lf 128654135607336))) (node (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136281) (lf 136904298930389) (lf 141304358887647)) (node (lf 4093878299) (lf 6644359235) (lf 69825364418639) (lf 3375413)) (node (lf 99517145063587) (lf 1053962173263995074) (lf 15973802150) (lf 3539315)) (node (lf 4228243495) (lf 51132995624981) (lf 132507192058031) (lf 136351522422836)))) (node (node (node (node (lf 13020446866) (lf 119859250413626) (lf 13020446866) (lf 13020446866)) (lf 3557187619) (lf 12617969311018801217558) (lf 9445818464107209818288)) (node (node (lf 118208171548823) (lf 131957099724906) (lf 118208171548823) (lf 118208171548823)) (lf 34638710399003) (lf 53332555817045) (lf 3350935)) (node (lf 4228128799) (lf 47834058006599) (lf 53332690051161) (lf 3162443)) (node (lf 819750800968704162) (lf 7449747535) (lf 8120770601) (lf 3441023))) (node (node (node (lf 1433759) (lf 2031736) (lf 1433759) (lf 1433759)) (lf 103366442524820) (lf 48934106603545) (lf 2089213)) (node (lf 84628054252196339615170568) (lf 11658617006051033448476) (lf 105180088500219139439820828) (lf 3211535)) (node (lf 14966579351) (lf 1035941177416278210) (lf 9445746397716005191840) (lf 3408215)) (node (lf 58827831877675) (lf 1712209) (lf 8389533805) (lf 138548666662936))) (node (node (node (lf 29138736029715) (lf 126458065109076) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 66526426767385) (lf 17249050861)) (node (lf 50031738740763) (lf 105015911309487) (lf 9298167940976811278492) (lf 3244315)) (node (lf 6644129827) (lf 972891882211819656) (lf 7315677221) (lf 3424613)) (node (lf 11879686315) (lf 1080987069898670280) (lf 69826572574799) (lf 139649252048936))) (node (node (node (lf 810733705035423890) (lf 128657491050586) (lf 810733705035423890) (lf 810733705035423890)) (lf 66524279021593) (lf 136903762026649) (lf 141304358969585)) (node (lf 6241394717) (lf 13624729795) (lf 140202833862875) (lf 3506485)) (node (lf 98967590576290) (lf 7315497035) (lf 925799) (lf 3424633)) (node (lf 11879702695) (lf 12544182333624451366932) (lf 131407411994831) (lf 1490998)))) (node (node (node (node (lf 110512261243017) (lf 131953878499386) (lf 110512261243017) (lf 110512261243017)) (lf 3691405331) (lf 122610110881943) (lf 811059)) (node (node (lf 118209782145171) (lf 136355548954736) (lf 118209782145171) (lf 118209782145171)) (lf 11584834534455804051498) (lf 51133398294605) (lf 3514795)) (node (lf 6375596059) (lf 12027736546106405347394) (lf 12986944728738600452128) (lf 3178833)) (node (lf 97318121824421) (lf 6375989319) (lf 61030076801067) (lf 100065759117336))) (node (node (node (lf 1543675923) (lf 117661166649416) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 66526426882121) (lf 2089195)) (node (lf 119307280507029) (lf 139100905971885) (lf 121510733455565) (lf 3326223)) (node (lf 53328528793625) (lf 48933703852103) (lf 843875) (lf 3359067)) (node (lf 96218878664867) (lf 62128917192781) (lf 8389500973) (lf 102265856147496))) (node (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (lf 855785096552431766) (lf 119311441764505) (lf 2089087)) (node (lf 87421711769747) (lf 860289795624386718) (lf 53332690034767) (lf 3277089)) (node (lf 1351717) (lf 58829979639883) (lf 1603340847549022244) (lf 3457387)) (node (lf 12685025453) (lf 5704933395) (lf 69826438324271) (lf 109963242962996))) (node (node (node (lf 47830433718291) (lf 139652607492186) (lf 47830433718291) (lf 47830433718291)) (lf 101717107875993) (lf 136903761928345) (lf 141304224751841)) (node (lf 10805813403) (lf 46734412161093) (lf 123710025162911) (lf 3424567)) (node (lf 56628540137507) (lf 7315628109) (lf 7584145481) (lf 3187075)) (node (lf 16040452267) (lf 120960776315076) (lf 9372026984762365821102) (lf 119858981978166)))) (node (node (node (node (lf 147339658756124) (lf 1638472) (lf 147339658756124) (lf 147339658756124)) (lf 11363464596172608782372) (lf 122060287959190) (lf 8120901689)) (node (node (lf 963870386017198226) (lf 139654620758136) (lf 963870386017198226) (lf 963870386017198226)) (lf 1548349) (lf 68725718605853) (lf 3227913)) (node (lf 10805829787) (lf 118211393167559) (lf 141302345490649) (lf 3227987)) (node (lf 101716168335497) (lf 14966989007) (lf 13355938164155175485482) (lf 116558433779736))) (node (node (node (lf 1812127763) (lf 128656283091016) (lf 1812127763) (lf 1812127763)) (lf 34638307680279) (lf 66526963769429) (lf 1925307)) (node (lf 6789122479188201341064) (lf 1135011022027194524) (lf 139103322218709) (lf 3277079)) (node (lf 123705863954589) (lf 119310502125765) (lf 7181492323) (lf 3277149)) (node (lf 1053937981860438178) (lf 123709085573321) (lf 139104396091565) (lf 117659019165736))) (node (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 136903762043081) (lf 1720444884026638398)) (node (lf 837756402579759250) (lf 1144019320927797406) (lf 53332690001951) (lf 3260715)) (node (lf 29140078370853) (lf 120410282221763) (lf 61029808136231) (lf 3359091)) (node (lf 15906349229) (lf 6107586627) (lf 132507192090855) (lf 123157382692916))) (node (node (node (lf 47832446984211) (lf 136354475212896) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280873) (lf 52233044189259) (lf 1157564759124345056)) (node (lf 12684894365) (lf 117111478853827) (lf 122610245099679) (lf 3391803)) (node (lf 127004935774371) (lf 15906513101) (lf 6912811049) (lf 3416479)) (node (lf 8781505959783715651750) (lf 120960574849172) (lf 132507192107217) (lf 131953610063926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2154432842910fd 0x10fc216885c9147 0x2124219884c914b 0x221a451c8a3114a) (w 0x225a452c5710b02 0x229645288890ade 0x229e3f782610fa9 0x1082454c8a30c41)) (q (w 0x1a4c3c048ab8122 0x22be357802c915b 0xb434287790d5d 0x5dc0bc88b1800e) (w 0x5e6191841c82ef 0x1bca459c2c30cb5 0x1ddc35046f38f16 0x22d6003801f0d02))) (q (q (w 0x1a8a340c681000d 0x1abc45bc01f0d0e 0x22ee34d87229173 0x5d412048bd8e5a) (w 0x230603e8242917f 0xfb2461c5831075 0x7f401a48c5809a 0x1dec3c58752918f)) (q (w 0x14e42d485988ea7 0x231e1d488c69193 0x1a465c455083d 0x1a1e34386850a76) (w 0x233610682a5043d 0x1b7e36887590dbd 0x188a467c3230ad1 0x234e22d88d18cf6)))) (q (q (q (w 0x108246ac27504a9 0x1da438548d788a6 0x23663b8878e8e17 0xc8c46b48db8e62) (w 0x1bf634d86fc91bb 0x1da436c48df852e 0x238623386228db3 0x1e22471c4930c95)) (q (w 0x239e3b588e58f16 0x1c92474c27f0c51 0x1d2c37748eb8efe 0x23be11188ed8e52) (w 0x95234bc6970e51 0x239c310472984e2 0x1a443b6862091e3 0x1bc247ac72511e7))) (q (q (w 0x23cc37446998d32 0x23ce2e385668de3 0x23de22884f5083d 0x197247cc4d3083d) (w 0x1bcc37348fb89b2 0x23fe22f862291fb 0x107a480c4550c45 0x61412a490389ee)) (q (w 0x241e13a8628920b 0x192a484c4550c51 0x1df2485c6910efa 0x243e3b6890d8efe) (w 0x244634d87890cb1 0x1d7a489c30107ed 0x245630d86e70f16 0x94a34ac6950db5))))) (q (q (q (q (w 0xf441f746db84ea 0x246613a8624922f 0x246e20583990cb1 0x1b3248ec46b0c51) (w 0x35435786cd8ef2 0xe6c32d491f805a 0x109c31149218cba 0x1b2e3bb86ca9247)) (q (w 0xfda349c6930edd 0x236432d476f8606 0x249622a88e891b3 0x9a363c74b0d8d) (w 0x1dfc3a649278b7e 0x24a6275841e8e9b 0x1962374c77f0dd1 0x22ec3c4438f871e))) (q (q (w 0x22ee0fc80348f13 0x1592394c1850e51 0x137432e492b8646 0x24be0c28566925b) (w 0x1baa498c8ad0e4d 0x16f449348ad915a 0x24ce2138628924f 0x196249ac2790c51)) (q (w 0x16bc32349378bb2 0x24ee175832e9273 0x24f6392877f0e89 0xa6249fc25b0c4d) (w 0x1a3c35b4941854a 0xe341c7468f805a 0x1af43bb86d2871b 0x1ade2d78648871f)))) (q (q (q (w 0xb3435987590e09 0x118c31442cd805a 0x18a2382c2810d7b 0xa0431349438502) (w 0x251e3c5872c928b 0x102a398c7710e61 0x118c311494991b6 0x2536472877a9297)) (q (w 0xa04312494f8c8e 0x254e0b9856692a3 0x24b24aac8eb0ed9 0x178c2b349578586) (w 0x256e2f2856492b3 0x257630981f30c11 0x15924afc5e30ac9 0x11cc29949618642))) (q (q (w 0x15cc2ba87ba92c7 0x20f42c587c492cb 0x162c3e4496792ca 0x4405949699082) (w 0x15bc42f40b384d2 0x25b62f3861092d7 0x25be2c185850f75 0xe04184496992d2)) (q (w 0x117c238885c8613 0x20ec22d883692e3 0x179c0c7497192e2 0xca44b9c5650ad2) (w 0x3642454975801a 0x9c26285c492ef 0xcac4ad4979870a 0x179c0c4856692b7)))))) (q (q (q (q (q (w 0x25f60c281a892f7 0x25fe0a8824d0461 0x352387c7770e1d 0x1d043ad49818086) (w 0x177601685dd0d6a 0x191a3adc0570441 0xc4420549838b52 0x1a063418680930b)) (q (w 0xf44341c05707d9 0x26261368620930f 0x245a350c6a1003d 0xdbc1ad491780ae) (w 0x9122cfc59f0b36 0x22e4016498b80fa 0x1a163bc86849173 0x1bda4c6c5c70ac9))) (q (q (w 0x186a46cc24111b2 0x16a4324498f8426 0x264e33a86249323 0x19624cac1570461) (w 0xc2c1a5499789ba 0x62c2b449998816 0x26760c5856c9337 0xfb24cfc1370a31)) (q (w 0x9fc31249a187a2 0x26962e586589347 0x144a4d3c9470dcd 0xf441f549a989aa) (w 0x26b617c83ea9357 0x10324d3c9a70441 0x1c8c03e869b0e5a 0x26c603e840c935f)))) (q (q (q (w 0x14524d9c9470ed5 0x1a6e396869b0e86 0xbe420588bd07d5 0x1d82396c3d10622) (w 0x1be24dac72f0efe 0xfb24dbc7330e96 0x1dc43a848f591ea 0x1bde3b886f68ea3)) (q (w 0xee428949b98f1e 0x88a4dec43d1377 0x117c31449bf80ae 0xc8c22f834e9383) (w 0x1a4439289ac9387 0x1ac14447258e8a 0x24343a24287850e 0x271e2448506938b))) (q (q (w 0x191c4e4c94d0cb1 0x1a443be86469397 0x27364a387428d23 0x18a24e7c2a50c95) (w 0x168c30649d184f6 0x1d263a5874893a7 0x144a4eac9b90485 0x1ac401643398672)) (q (w 0x26de4db82428d63 0xfaa4ebc9490cb1 0x5fc2b3495592aa 0x26ee21889ba93b3) (w 0x1bea4edc2f907e1 0x114c0bc46fb8e12 0x1b163b886c493bb 0x19624efc66d0c45))))) (q (q (q (q (w 0x2786399874b0f22 0x1c9a3a7c7710e9d 0x24c41f547278ee2 0x278e2d782f90c8e) (w 0x87a4f2c0a51341 0x1d6435f49e7841a 0x27a601680830d66 0x27ae30d89b50815)) (q (w 0x27b6439846b1071 0x1ab24f7c2ed06c5 0x26d44d846ad8eee 0x14e4442498f931e) (w 0x15cc41b49b58a6e 0x27ce22a83fa93e3 0x27d6106820b0fd9 0x26b24fbc1d70575))) (q (q (w 0x27ee21e89f987a6 0x202c4048811101e 0x27fe337862293fb 0x17ae10185eb0c21) (w 0x280641a8573109d 0x186a501c8ff12cd 0xdfc1e547618ec2 0x8b4081807086ff)) (q (w 0x10a44d54a058462 0x282609882dc940f 0x136c28c838b0815 0x130c26280269417) (w 0x132426380268987 0xe741d4860c941b 0x10e42074a0f865a 0x13a432e4a1180fa)))) (q (q (q (w 0x3b428a4a138596 0x1e043a384a90c96 0xb6c01782d8942b 0xb6e0c5825885b3) (w 0x94250bc8b30fdd 0x942e14a19830a 0x15c442745c18b82 0x286e1ec884a8b87)) (q (w 0x196250ec56f10a5 0x288626c8a1f8ba6 0x912511c45f0c55 0x18a2512c56902e6) (w 0x1df43244a2788ee 0x1f43cf477d8efe 0x28ae24986469453 0x28b600b8477018d))) (q (q (w 0xd3a517c30b0ac9 0x18aa518c3af0616 0x1a140034a3388ee 0x28d6249884a8d0b) (w 0x102a51bc5a70c91 0x28ee2728a3987b2 0x1aa600f87410d51 0x88251ec0f30441)) (q (w 0x1972029c053055a 0x29061658a3f89c6 0xab415584a7003d 0x192a521c6490c8e) (w 0x291e2548a45855a 0x9a356c6ad0059 0x2b22dcc5b90b76 0xf6442440ad809e))))))) (q (q (q (q (q (q (w 0x292e2c188349493 0x7a3bec77d0ed9 0x1a8c52185ad0b56 0x175401686af0ef2) (w 0x161c41a46a3948e 0x1d563bf87548d5f 0x213a375c7710dd5 0x29364298a438ade)) (q (w 0x322527c8f1132d 0x1a4c3104a51802e 0x1df43104a538f02 0x1d5e3ae87568efb) (w 0x23023aec2eb0ad1 0x5c1a74a5584be 0x182c1d0861294af 0x296e2bb883494b3))) (q (q (w 0x82215fc025057d 0x10ec4d84a5d839e 0x27be1bd89ee94bf 0x28ca516c2831459) (w 0x22a443f4a618506 0x1a2634480069153 0x1a345c68b000d 0x1a9c00f40078d1a)) (q (w 0x1a96352801e8d1b 0xb200fc6ab003d 0x1ad401646a78d66 0x1aae38f83e2805b) (w 0xf8a359c71d07c5 0x1d7c30d43e38e42 0x1c763b1861a8d6b 0x186a38fc7650c35)))) (q (q (q (w 0x1d2c399461b8ece 0x1cce3a5873c8e43 0x1cda364c7090d91 0x1e2c35a47098f16) (w 0x1bfe3bf86fe8d6b 0x1d8239bc77f0e71 0x1dc438e47398efe 0x1b763bb86dc8e3b)) (q (w 0x1c42359c7770d65 0x1da434f47118ef2 0x1ae63b486b88d3f 0x1aaa344c7690d11) (w 0x1d6438946ab8ed2 0x1a363ac868c8e27 0x1a2a353c7590d4d 0x1d04016468b8e82))) (q (q (w 0x1b0638386c0805b 0x7a003c707000d 0x7b452e401f8e0e 0x1c1e215872c83db) (w 0x8c411781db02d9 0x233239ec0650e5b 0x1024122474182c6 0x1d0445686488813)) (q (w 0x1eb23a5c2a50b5e 0x1d6643f8865086a 0x1e8239ec0090e79 0x94a3afc433089a) (w 0x4141fb4761812e 0x10ec3d2476387fa 0x1fda3afc75f10ba 0x1f9a3b2c7a300fa))))) (q (q (q (q (w 0x1d2e3e588190e96 0x1d623b3c91d12d1 0x112c42147598ebe 0x1e723afc87f0f5a) (w 0x1e923b4c83b089a 0x1d7c3b48449089e 0x1da6097809c8ebf 0x19723b8c02f0a11)) (q (w 0x16a444747778586 0x16a444a47798b5e 0x1e2e3bb87ee8eff 0x201a52ec2c30fdd) (w 0x1ddc3cb4a638f16 0x7ec0aa4a658f32 0x16243e74a6783ee 0x220c249887694d3))) (q (q (w 0x29b62d487fc94d7 0x217a537c07d0821 0x10cc3df4a718ae2 0x29ce31085890f86) (w 0x1ee453ac5851059 0xe7c1d3834e94ef 0x21fc249887294f3 0xff4175842094f7)) (q (w 0x29fe109824094fb 0x220c43484d510ed 0x136426e885a9503 0x21ac272885c9507) (w 0x1ed2540ca811506 0x1f42541c7b304c2 0x2a0e541826504d6 0x2a163dc826b0fa9)))) (q (q (q (w 0x22c2543c3d90819 0x1b344574a898a7a 0x2a362c487b69517 0x12141f687270e75) (w 0x1b5c09d80e301d6 0x144c28a838d0d4e 0x4ea547c3d3091e 0xa8445a4a918da6)) (q (w 0x1e9454787a29527 0x2a2629d8a88951f 0x213442584d51091 0x2a5e29b885e952b) (w 0xfaa54cc5890f7d 0x2a762508a9b85f6 0x14415086810d42 0x279c29d853d00b2))) (q (q (w 0x23ac37487390446 0x1c3864a9f841a 0xe461c88aa1862e 0x4ec1ae87130dad) (w 0x144c28a83890e27 0xe4420589470e86 0x16402b8051019e 0x14f429c82f905f6)) (q (w 0x121424185370a76 0x1cdc39c83eb1342 0x123c1e9820d11d6 0x4ec34686d69547) (w 0xdac02b82a1154b 0x120c4d089e7019a 0x1cec34b8699090a 0x83438e871f0c36)))))) (q (q (q (q (q (w 0x2a82553c16307a6 0xfac4d082f900a2 0x2a8629e853b0a6e 0x334068836b1525) (w 0x1a64242848313ce 0x2a84391872b0e12 0xf4c553853b0a7a 0x20a395c38b02c6)) (q (w 0x334068813b071e 0x2a8438e438f821a 0xe3c242873b0e4e 0x434395825d04d2) (w 0x103428985150716 0x2a8c39787450816 0xe3e1e9820d091e 0x1cae5408823104e))) (q (q (w 0x1ddc549c7390f19 0x208c21488269543 0x1cae41287b90e56 0x21424f4c2c513d1) (w 0x1cac4104aa38c62 0x14dc29e83908e57 0x1cae39587d4954f 0xc5a554c27b0c49)) (q (w 0x27f41f5833305ea 0x203c1e98811091e 0x38c0694aab9016 0xeea556c10d007e) (w 0x2aac19982fb0b9a 0x1cec39389fd07d6 0x1c6c3688aad090a 0x7ac34786a70e1a)))) (q (q (q (w 0x197432c838b021a 0x102c20685130a2a 0x123c39787450f1a 0x2044214880f07a6) (w 0x1a243674aab9016 0x1ce40698aad841e 0x102c2068aa70226 0x2a2e54580d2955f)) (q (w 0x1454087839503d6 0x1e443a1865d0cb2 0x1445578721128e 0x120c19982f500b2) (w 0x27f41f589a1090a 0x10a455588eb0e6e 0x203c406848f07a6 0x2044405881d0fa6))) (q (q (w 0xe3a395ca810e56 0x219c3e684d50852 0x206c43a88810fd2 0xe3e395862f10ae) (w 0x21ca395c63110dd 0x1ce2407c7c10b12 0x2a6443249fd841a 0x2abe23b86229557)) (q (w 0x1f12558c62f10cd 0x16243f34ab38b12 0x11ac3114ab58f66 0x4ec13489e6956f) (w 0x18c4415428f851e 0x18c444a4ab98a72 0x2ae655c88309577 0x279c01b826900b9))))) (q (q (q (q (w 0x124435082a1044a 0xa3a01bc20d092a 0xdc2428515019a 0x1a9c35686bb0dae) (w 0x46416286590732 0x1e342068833006f 0x1d0c37387210e66 0x1ad438f873913d6)) (q (w 0x8341ec83e51572 0x1974419428f82c6 0xf6455c87390f1a 0x1f1a147c28f041a) (w 0xa3c3dc44918c62 0x9ec313428f8faa 0x1e6c399c46f092b 0xa3e14788269573))) (q (q (w 0x2af6313827b0f35 0x208c4128923051d 0x14e439c428f9502 0x18c43b6887b157f) (w 0x21fc1ec826b14e6 0x2b0610687c310d6 0x1d2420580370819 0x1dcc3748737128e)) (q (w 0x9ac539876d0ed6 0xf94318865d1122 0x2b0e0b185390c2a 0x2b0a562c6311121) (w 0x9ac2198a7311ce 0x1972473c539158a 0x1d24205840d006e 0x1ba439b894711ca)))) (q (q (q (w 0xde3b6876b0ee6 0x1cac29c88e70921 0x2b0454085391576 0x1cae1358a728923) (w 0xf6435a876b105e 0x28bc3e248e7841a 0x1f2c219857113d6 0x1e3432c85c711ce)) (q (w 0x239e10683d90e72 0x239c44f872b0f9d 0x8341ec86b50ed6 0xb1c16288b891cf) (w 0x1244473880e94e7 0x2aac55a8a811582 0x1cac0b180368923 0x1f3445083d90866))) (q (q (w 0x22043f4889d10ce 0x2a04147849110ea 0xde146838f07ca 0xcb2147c0ef0275) (w 0x1e3432c438f8752 0x1cae16182428923 0x35402e86b90d9d 0x10a42188834901f)) (q (w 0x2134215883a91cf 0x57c10f48e791ce 0x244129421f8542 0xeac09785069557) (w 0x2ad64ee88dd1256 0x107a1dac3b50a25 0x2b0622b8abb8122 0x162c4218ab51111)))))))) (q (q (q (q (q (q (q (w 0xdc2c489010aea 0x1eec55a87c49587 0x24043e585870ae2 0x1a22561c0371586) (w 0x15c3c943e187c2 0x1a0e2208682958b 0x117c563c58b1069 0x2b2639c83d30c46)) (q (w 0x2b2e3c6820d0a72 0x2b361dc844b0a25 0x188c2138a9f1545 0x834564878d0c2a) (w 0x26b2551c1630f1a 0x1e7c3ce83d3091e 0x189c213846308be 0x2b2c551825b04d2))) (q (q (w 0x20e24d6c78f0e4e 0x188c22f8aa38b16 0xf541eb86809593 0x26b64d68ac89597) (w 0x145c1b5838906b9 0x1c36a87150276 0xba429c853d0d0a 0x120c06680d1019e)) (q (w 0x136438e8683090a 0x215443983d3091e 0x1e3c393820d135a 0x1e443a4878d0e6e) (w 0x15c4778682935b 0x23bc55e8a6291df 0x23ba564c62704b6 0x1c943ce4acf84d2)))) (q (q (q (w 0x118c22f8acf151e 0x123c0b18ac9084e 0x834146882107a6 0x20bc32e82c5058e) (w 0x23fc41c4725904a 0x1b1c059c0b3151f 0x58c13482230dde 0x2b464a587a29593)) (q (w 0x143c28883e71592 0xfc417c8a8e9593 0x15c11186ef0d2e 0x2b440b1844104d2) (w 0x2a3e26c820d1592 0x15c54f86c30165 0x1444568816304d2 0x2ce54784d90a1e))) (q (q (w 0x2a3c0598acf15a1 0x21cc26c820d02c6 0x26b439284d91096 0x1b0e23186268167) (w 0x1ee2059c0b31061 0x83410f47258b12 0x2ca4d6c26b043f 0x2b0c01b87b90e4a)) (q (w 0x2b3c4a587b08167 0xf4c3e7820d02c6 0x2a7a4a5c859091e 0x10fc310876d02c6) (w 0xf4c4a5889f04d6 0x2cc3e7885910ee 0xde4138ac3006e 0x1f52059c5df0ac9))))) (q (q (q (q (w 0x16144294037806e 0x203e01c880e9297 0x20c248fc1e5123d 0xde01b8a8f8c66) (w 0x227254fc5890f79 0xa62561c7cd0b12 0x882564c22101ca 0x2b3e10682a300b2)) (q (w 0x1032568c07d0f25 0x14e44304ad387a2 0x20ac2e5882c95ab 0x2b662e6882895af) (w 0x144a56dc43f0c41 0x2aec4004add871a 0x2b86195803495bf 0x2b8e23083230841))) (q (q (w 0x2b8421284fd0069 0x2b962c387ba89fb 0x1efc048841f08c2 0x9b43c984d309ba) (w 0x2ba60488ae295cf 0x21a224ac4630929 0x1cc47c4aeb87a2 0x1bd43c682430cba)) (q (w 0x27a616389e891f3 0x1a12042c03f0109 0x21ea576c3d507ae 0x21ea577c87d0b96) (w 0x14f43434af18ba6 0x2bce29c87e28d0f 0x20ba56ec4e115b9 0x273c3c0869315b6)))) (q (q (q (w 0x9ac4174af58946 0xa6a57acaf515ef 0x1b742a280d5036a 0x1a9434486b50d96) (w 0x56402883e70d42 0x279c567822106ee 0x1bfc4e78649135a 0x1db43b5890d0dd2)) (q (w 0x1b76135820d054a 0x1e9441d8ae910f1 0x22a422384430afa 0x21fc13586dd0c42) (w 0xf9423e8af50ff2 0x1ee416282c3058e 0x1b7637587408afb 0x2bd64e788a98f02))) (q (q (w 0x28cc41b4af98946 0x27a42064a338d86 0x14451984dd07a2 0x8340b1858b044a) (w 0x1e0439886eb0586 0x23943c2874915ba 0x288c3d049e98ef6 0x16409d851509ba)) (q (w 0x58c2c582250f3a 0x2b744f486ad0da6 0xb14163820d054a 0x1dec47287810dd6) (w 0x128c4e787850e92 0x27a657c826904b6 0x27a4511c4270c55 0x27a63dc8af904b6)))))) (q (q (q (q (q (w 0x28ce2738949126d 0x246a57dc3990815 0x27a4413491b89ce 0xfb22bec0370afa) (w 0x2bb24f4c3d700a2 0x2bf611283ed02b2 0x1b344f480d500b2 0x1c9c10682a5115e)) (q (w 0x128c4e787810dd6 0x88402880d495ff 0x2b7a580c20d159e 0x22bc3668b0104ba) (w 0x228c21f84410f5a 0x11f41528aff084e 0x273c3c086eb07ca 0x2b9c54146cd8946))) (q (q (w 0x1a4c36687cb15b6 0x134c25189cf0f02 0x2aea366c4e109c6 0x1641124a8388c6) (w 0xfb40a58aec95b7 0x1b4406a8059044a 0x11f44f486a7115e 0xa643c086eb0e4e)) (q (w 0x83437e829703ca 0x1384271865b054a 0x273c3bd88e50cba 0x2a0c4114adf8946) (w 0x1b4449f8b009507 0x1b3456f84270d4e 0x19740f284e309c2 0x239414c82970cb6)))) (q (q (q (w 0x1e043bd86eb0dfa 0x83415284a3139e 0x237c37346cd88fa 0x89246fc21f038a) (w 0x740af80d500a2 0xa5c0a78597036a 0x1bac38e86fd0532 0x7610687810ef6)) (q (w 0x79414b86dd0e01 0x1e3a2cbc20d054a 0x209a49fc65d0dba 0x15f601b857d0d9a) (w 0x20ca366c10f0a29 0x4ec28c457d8afa 0x1b4c2708adf871a 0x1d1c36886cb0d4e))) (q (q (w 0x1bc44d64ae78f1e 0x2b044578855116e 0xb1416384d309c2 0x1b5456f88ae8de3) (w 0xa6a36ac78f0e8e 0x1b5445b81c51302 0xb1c1068ae70de2 0x4a4c0c701058a)) (q (w 0x1bb434a81950676 0x57c10f81c702f6 0x1a9c3468005126e 0x1b4434f86d90d56) (w 0xb1c02180d50d9e 0xf8a0afc2c50586 0x1b840da8001000a 0xa6c0e286a90d1a))))) (q (q (q (q (w 0x143c32c86a302be 0x291c16282c7041a 0x273c25382a50c92 0x20020afc78f0e02) (w 0x57c4c0817b8b12 0xa943248a470586 0x22da0afc9cf094e 0x1bc436a81c78b6e)) (q (w 0xa9432489cf094e 0x5ec16382c5148e 0x1b4406a417b8586 0x87c110868d0072) (w 0x152435a433b841a 0x834152833b0dce 0x24543a043e3858e 0x1aa437081b5029e))) (q (q (w 0x1a8c1f1829b038a 0x57c0bd850f0cb2 0xb14163847d041a 0x129c1528649148e) (w 0x57e3c78701139e 0x57e0af858910c9 0xfe1ee803f0819 0x1b9c14d894701aa)) (q (w 0x1b5445b821f038a 0xb14163820d15ce 0x22220bdc4dd0e02 0x80449b819512a6) (w 0x1a7437188af0026 0x16dc37688b70d2a 0x10c43a581630e82 0x11f4146817b0866)))) (q (q (q (w 0x192452382c5058e 0x13744e784a7054a 0x4e3c789970b8e 0x4c0af85890f59) (w 0x6d435186588027 0xa6c45786e109c2 0xcec0ac88b70d52 0x83415289e7043e)) (q (w 0x129c52382c5058e 0x57e3c78701139e 0x16b40bdc63d1121 0xb1c27088af116e) (w 0x1a8c0bd421f858a 0xb1c310821f0cb2 0x273c2538a47058a 0x1dd43c782a50c92))) (q (q (w 0x5ee23e815f0d32 0x22bc49b892b1111 0x19642e385b7116e 0x113428787590ebe) (w 0x5ec05184a70c92 0x273c52382c5058e 0x1b74009878f054a 0x1e040af40139152)) (q (w 0x5ee31e882a82bf 0x138445788b70b5a 0x71a10fc2c5058e 0x129c1528649148e) (w 0x87c36a81c7939e 0x192452382c5058e 0x1e044e784a7054a 0x35404280ac843f))))))) (q (q (q (q (q (q (w 0x1afc45b81c50536 0x144435388af0da2 0xb1c10684e109ba 0x22ba042c2c50586) (w 0x2b616282c7038e 0xa6a0e3c63d10a1 0x3540ca8689029a 0x102c03b80a907b6)) (q (w 0x58c48088230822 0x1a9436586e50402 0x16dc10686a10d52 0x71c16282c7054a) (w 0xe341cc85cf0a32 0xb1c23e86a3015a 0x273c2538a47058a 0x19644a382a50c92))) (q (q (w 0x1924523847d010a 0x87c4e784a7054a 0x1b9c37786950d8e 0x1e043c7815f0dda) (w 0x21623e87010e8e 0x1e82054c5930369 0x212056c45508de 0x4e00989230dba)) (q (w 0x134c26e8ac110c9 0x89402683fa810b 0x2bdc009415f82c6 0x18b20cac0370afa) (w 0x96c55c879708de 0x65441082c304d2 0x4e2be80370026 0x1ee20cac4a70769)))) (q (q (q (w 0x83446f40138026 0x1bfc19d8298838f 0x196c3c7878d0dd6 0x71c45b88af0b2e) (w 0xa944e78649094e 0x80627084e3041a 0xa5c32d804f123d 0x1bf447282210532)) (q (w 0x8043c0877b0dd6 0x1384271820d054a 0x291c4568052843f 0x1bac37e8ac8876b) (w 0xf8e52387810ef6 0x146405880110775 0x11f4100893e8023 0x1ae410f805c8163))) (q (q (w 0xe427180d50d9e 0x239411082990cba 0x1e043bd86eb0dfa 0x11f410682a50162) (w 0x104622689888163 0xf8e10682a507c5 0x169c00842018402 0x44c085805d036a)) (q (w 0x1ae437080290056 0x1a94354833b0e32 0xe41fd8427116e 0xa6414b8159009a) (w 0x1bfc3a489e70442 0x1e343c886c50dd6 0x71c100865d0f1e 0x273c324848d094e))))) (q (q (q (q (w 0x461f1820d054a 0x1eb2015c3e30161 0x189a042c801010a 0x21626e8085015a) (w 0x58c112803900b9 0x129c0e286a50d72 0xa944e78a470c92 0xa6414b890d041a)) (q (w 0x1e3c3c686eb0dfe 0x9ac13480850cba 0x2084015825b04ba 0x4c3dc820d054a) (w 0x1cfa009c57d006e 0x209a015c4af0d1a 0x1ec2009c8330026 0x9a4402889f0e66))) (q (q (w 0x1972042c25d04d6 0x1364056c9cf129a 0x40406440b18926 0x1ab40758a90838f) (w 0x80656e851501d7 0x1e1c4e784931049 0xdc19dc7410d32 0x12be3dc88270026)) (q (w 0xd7409d836b0a2d 0x1a3c35387150dae 0xe542ca82e9019a 0x1d2424184850cb2) (w 0x1e1438e870911ca 0x13644e787810ef6 0x21544398a7b07a6 0xd7616282c7041a)))) (q (q (q (w 0x2a021b5c4a31469 0x109c55e4495892a 0x144c1b887128a1f 0x288c1b8c3eb0a2a) (w 0xe542ca82e9019a 0xf4c38e8483090a 0x136439382c7041a 0x209426c86591042)) (q (w 0x1e1438488e50e92 0xdac4e787810ef6 0x2bdc257435d86ba 0x1fdc39987a28a23) (w 0x144455c8a5c8a2f 0x96c009803706ba 0xd76257826904d6 0x19641ca80d11511))) (q (q (w 0x1c244728483090a 0x273c3c0877b0e3a 0x1254426849907a6 0x1fe443f87a50e66) (w 0xb1c162835d10d6 0x974009820d006e 0xd76257826904d6 0x2b2288c94d139d)) (q (w 0x1e8c28b849506d6 0x2b605887f710e6 0x213432e84990a21 0x21fc3d28733092a) (w 0xd74056886b0ff2 0xdc12e826b04d2 0x2b63dc84af0026 0x1b4c1b885470d01)))))) (q (q (q (q (q (w 0x1454289813b0712 0x344067850f05d2 0x12542418485019a 0x1c74402889f0f62) (w 0xf4c12e826b04d2 0x21dc441820d15f2 0x1dec38487810e4e 0x29ac4e787850e92)) (q (w 0x1f3c5358af4819b 0x1f3c0668859010a 0x3360528514810b 0xdc00980ad0109) (w 0xde2db86488027 0x2b7415383731171 0xb1c32586470a26 0x1caa042c65d058a))) (q (q (w 0x4c3ea40ad8426 0xb1c16288ae8027 0xd76319889c819f 0x247a1b8c2a31479) (w 0xa6414b8051022e 0x1f0a1c4c20d0442 0x2b0441144958b12 0xdc2257c7ef0f36)) (q (w 0x11c0374371841a 0x1a9c36b450f81f2 0x6342b3413b8276 0x145e19485648a23) (w 0x14622a3c2c31181 0x10c41dc89bb01de 0x15f62c4879281df 0xd8a2c9c725105d)))) (q (q (q (w 0x122c011863d0746 0xfdc287806f05d6 0x29d22cbc45513e6 0xa7c11045ad8cea) (w 0x1a3e26c88248c5b 0x164a34ac39d0799 0x2742009c0130b5a 0x4c41845ad88de)) (q (w 0x1a7622f81788027 0xc5a355c27b144d 0xf4420542e785ce 0x4e00987b88d73) (w 0x1ada35fc46f0c51 0x271428946b7854a 0x1142cb46c5939e 0x5ea2cbc8cb13e6))) (q (q (w 0xb1c34c87870d46 0x1d043738911058a 0x1b1e1ed840a82f7 0x5ea367c58b103d) (w 0x5ee134833b04d2 0x19743c6890d0021 0xf94134817b0162 0x29742d6879a82f7)) (q (w 0x11bc246815e8677 0x1bac486879b139e 0xcec32e878f0f1a 0x57e152820d02f6) (w 0x165c134848d15e9 0x1154560841d0f36 0x5ee52e88251046 0x9a41da84d9043d))))) (q (q (q (q (w 0x974257421f841a 0x884407829884bb 0x1e043bd86eb0dfa 0x87c12e83e30022) (w 0x136427184dd02f6 0x8341f2815f09a6 0x4600982a50b26 0x1d6a0afc8ad0441)) (q (w 0x2aac411417b84d2 0x2a0a10fc27b0852 0x2bf410084d309ba 0x1e6c10f8add019e) (w 0x1bac472874902f6 0x1e043bd87850e4e 0x208452e84a3139e 0x83416082c7058a))) (q (q (w 0x56456d40cf854a 0x741eb8aed01aa 0x1a9c45786e10da2 0xa643c086eb005a) (w 0x1dec37e829703ca 0x248432d8117041a 0x1bf447282990cba 0x208425189cf0ef6)) (q (w 0x83400880cf0162 0x1ee400982a50b26 0x53c0544011904e 0x7625c83fa8027) (w 0xfda016c45707f5 0xf4c1f540a988a6 0x33e34f86a48163 0xc1208bc0111065)))) (q (q (q (w 0x29fa0a7c2ed06f6 0x15bc3f0415982ea 0x26840668ad282f7 0x33639387310e92) (w 0x1cc439389e515a5 0xa9c2d9864883cb 0x12a4154864a8403 0x1f5c2c587b2843f)) (q (w 0x45e08b87d484bb 0xfba0bcc45902f1 0x277441142ed80ae 0x125c1f5433b9052) (w 0xf8e00f871a876b 0xfea254c53f0e71 0x3f429a44af897e 0xb142e8865a8b27))) (q (q (w 0x13dc27980348b67 0x1a7e23886228ba3 0xfea36ac6870d69 0x1b5445746d78962) (w 0x1b6617583048dab 0x120a36ec6970e3d 0x1cd2371c77b0e12 0xc3c4eb46c98d92)) (q (w 0x70c0da430f8b9e 0x10b456941c38296 0x1b961d585f88b9f 0x1212376c04500dd) (w 0x162c3ce46f187a6 0x1c4e2c589708e03 0x1c56227843910c9 0x1c6621083a71275))))))))) (q (q (q (q (q (q (q (q (w 0x2a2395c5df0acd 0x9e40d347338606 0x79c122473f830a 0x23b41f641e78486) (w 0x1d2e15284990442 0x1ce23adc27504a1 0xda3bac53d041e 0x83c38e40378556)) (q (w 0x4940a247878a7a 0x203e21789868f67 0x136e21a84db14dd 0xbb2198c2eb0661) (w 0x1a0a176c3d1085e 0x186a454c3d3091e 0xae401348ad8df6 0x842e248df856e))) (q (q (w 0x1ac11748ed8046 0x247e22883fa9223 0xf444d888bd0d05 0x1ad43bd48bd8852) (w 0xbec17a88b4927f 0xd3434a83509303 0x31409081468d2b 0x269c4d840c98192)) (q (w 0x269e1e8842f00ae 0x28424d6c4750c51 0x2ba4e2c71f0e42 0xa0c31340af8d92) (w 0x14ec29e86808c4f 0x1ce42a683ea8d93 0x177c495454d91d6 0xfa61f4822293af)))) (q (q (q (w 0x1536486854d0c8d 0xc3a4f2c4d51375 0xb1c51f430f89ce 0x28d635a876a9447) (w 0x284251ec0570e95 0x1c0c1574a3f8622 0x20420642af8d1a 0x1b3626f86cc8e07)) (q (w 0x188251ec3d31479 0x152c1114a6b885a 0xfbc2aa82229507 0x1c7c30d86970d32) (w 0xb2c03c82428aab 0x90c08d865c80f3 0x1754356411b8596 0x57e0af86488597))) (q (q (w 0x10bc4c384e5135d 0x11144ed469987a6 0x26be17a8688930f 0x18824edc6710c45) (w 0x128c4e74a898886 0x2ae60c1856a9523 0x2af61e9849907d9 0x192a560c6750c45)) (q (w 0x10bc4d84ac98932 0x2b7e14f823295b7 0x2b9e10b83d70e71 0x19720f8c1f10411) (w 0x26aa087c10f0222 0x135420641118946 0x139432e4af587b2 0x2be6272840c95ef))))) (q (q (q (q (w 0x2be257ec5d30cb5 0x26412c4af987b2 0x2c0627f841e95ff 0xc441ec84d50815) (w 0x2c1633b869e9607 0x88a583c4e51349 0x18820aec15d041e 0x56c45a4b09884e)) (q (w 0xe5c206415b82c2 0x13742894161881e 0x8cc13f816c872f 0x14fc38e4b0b845e) (w 0x2c3e2728658961b 0x1b1a588c3830609 0x56440642e385c6 0x1f43d3415990be))) (q (q (w 0x564120824302ea 0xedc250839682b3 0x2374097809a876f 0x3b445c46c793ba) (w 0x65428985150762 0x2c4e0c185668763 0x2c561e484650a55 0x120c08a80e91515)) (q (w 0x86439c4a8b890e 0x1b44344868701a6 0x7ac35386b1115e 0xe5408a803901ca) (w 0x1cdc24186f10cba 0x10742f385d08d4f 0x2c5e19184590aca 0xeb62f284f30759)))) (q (q (q (w 0x9a1f0c3df07c1 0xfda083c385020e 0x153c39c438588aa 0x9fc14080189633) (w 0x16c415486a09637 0xc5a154c6470c96 0x137432c840b0732 0x16c60ef80268733)) (q (w 0x2c7615882b3004d 0x40c2d84b1f845a 0x10222d8c231045a 0x9e431244098c32) (w 0xd3c19883509643 0x2c8e03583fa8663 0x2bda592c1730ad1 0xeea593c3d91526))) (q (q (w 0x11450243e387c6 0xf444cc4b298462 0x251c472891a9333 0x2bee1cd8afa9237) (w 0xbde25582f707d5 0x1cba595c4ad0c95 0x46420646918d22 0x5b2596c65d0233)) (q (w 0x1a442054b2f82a2 0x1a4626e83d10946 0x1ba598c4a30c8d 0x82c52a4b338016) (w 0x2cd639c872e94ab 0x189259bc20b0489 0x2812330c27f0cc2 0x136a59cc00902a2)))))) (q (q (q (q (q (w 0x1ac52844db862a 0x8ca59dc27d08da 0x11b41fd4b3d80d6 0x2d062198af4967f) (w 0x18a25a1c2830c49 0x5cc4794b458506 0x102620489b091e7 0x2d1e4f980451195)) (q (w 0x8c25a4c2a50c91 0x24da5a5c06b04fa 0xa940af44e189c2 0x1e040668784969b) (w 0x2d3e004806e819b 0x281a5a8c1510ad1 0x124c2894b5391d6 0x128c5034b5589b2))) (q (q (w 0x1f2c0c2888896af 0x2d6e4b0803496b3 0x2d761a6839d06a1 0x12ba009c1c50025) (w 0x179c58941c588a2 0x2a9e1748aa696bf 0x269a1c8c2e50721 0x83451e49a784be)) (q (w 0x4632b8010947b 0x1d2a0f2c42f03c9 0x8c266474b841a 0x82c4d344cb8996) (w 0x4610d8010899b 0x1f123a5c3d30e95 0xdac32349a78b0a 0x2d8e04c841e96c3)))) (q (q (q (w 0x231a5b2c1fb0069 0x160c41e4b67825a 0x21025b5c56f16d3 0x2dae5b588870ae6) (w 0xdac426849910d5 0x15d42b787c886d7 0x21ac4d3888690d7 0x269e0bd87e490d7)) (q (w 0x2db62b9856f1081 0x191a024c04901bd 0x2dc61e88b6f927e 0x2dce29b84a30b5e) (w 0x1f424d4c4291351 0x17725bac7d30426 0x196424181eb072a 0x2dde47287090cba))) (q (q (w 0x1f5a348c4290d21 0x27244c14b798b06 0x1ce43c6865e96f7 0x2dfe22d841c96fb) (w 0x81a5c0c17f034d 0x4c41294b83839e 0x7f41284b85825e 0x2e26043800e970f)) (q (w 0x2e2e1e8842b13c5 0x92616182130491 0x26de1618213136d 0x68619881a10031) (w 0x3c418a85b707c5 0x191c325839705f6 0x1d244d589a10816 0x1e443938731121a))))) (q (q (q (q (w 0x10a41e8878f0f1a 0xf8e25184dd0e0e 0x1f5a5c6c095001d 0x16043f24b8f8b0e) (w 0x2e4e1098abe9723 0x1f8a3f3cb910fcd 0xc7c20e47e38ba6 0x2e5624c86469723)) (q (w 0x5125cbc3a30ac9 0xf0c1d64b9981fa 0x49c02443ad8656 0x2e6e04b82588093) (w 0xd861d182ef06c1 0x9a1d1c4311309 0x26a5cec4bd0982 0x2d9c2b34b9f808a))) (q (q (w 0x625b3c2550ad2 0x2e861a5834908ee 0x23c25d1c4a31305 0x23fa5d2caf70876) (w 0x7741194ba78cf6 0x18bc31988769753 0xe040b5802690ef 0xff40a1823107f6)) (q (w 0x11cc13e8b3b00d6 0x2eae22b83fc9677 0x12de25d84b7004d 0x179425dc3210ad5) (w 0xf4451a8a6a975b 0xabe0e682ae946b 0x2cfa559c5711565 0x24842ee4b3f80c2)))) (q (q (q (w 0xa1c11949218cb6 0xd5445c4287845a 0x6ee0dd8034975f 0x1d5438e82910b35) (w 0x15a2148c78f0f1a 0x1efa1c7c567071e 0x6341284bb18b0a 0x27fa5dac2d31767)) (q (w 0x1ecc2954bb788d6 0x99c3f747b38a6a 0x24d25dcc79b04cf 0x115420e4bbb88d6) (w 0xb2e2eb82ca977b 0x17845dfc2030c19 0x17cc2fa80348bc3 0x11a45ce83fa9783))) (q (q (w 0xe761ce832c9787 0x2f162b3818d16b5 0x5b25e3c90d1455 0x281650280710042) (w 0x6a40d381d50411 0x2f2e57084249793 0x10925e6c2711431 0x26628180990ac6)) (q (w 0x184430481d9040d 0x17942f38034884b 0x2f461a982f0979f 0x2bfa5e9c3290ad9) (w 0x110c3ce4bd585aa 0x2f4c0074bd7888e 0x2e6e5ea8b9b1782 0x20c25e0c329001d))))))) (q (q (q (q (q (q (w 0x1d2e02b88070e96 0x12ea12bc08d04ad 0x2b842b644bb8be6 0x2f545cd82d30cd2) (w 0xff43b1806e8adb 0x2e462298b908cd3 0x107a365c6cb01a5 0x2b925cdc09108ba)) (q (w 0x140401a4ae58b12 0xc8c2b54bd38a06 0x2eae0358baa97b3 0x107c195808f0069) (w 0x5ac11a4bdb883a 0xfec1c08a0d11be 0x115e22b8bab00d6 0xf6426a84330815))) (q (q (w 0x258e1e489629757 0xbc25c0c1671701 0xde617e834b06f2 0x26ac1f583d310b5) (w 0x1cbc37a840897bb 0x222c24c886c8813 0x2f7e251882690db 0x2f8e3238be19042)) (q (w 0x217442484410f41 0x10a421787a497cb 0x1e7c21a884c97cf 0x21fa5f2cbe517ce) (w 0x21025f3c86509ba 0x222a5f4c8870622 0x137443e4beb8aee 0x217a5f6c89b10c6)))) (q (q (q (w 0x22025f7c87909ba 0x2fc6450886709ba 0x2fae4228beb1131 0x2fce40683d11015) (w 0x2fd6428853f109d 0x25025fbc00d0609 0x165c5de4941841a 0x2fe608b881a8b2f)) (q (w 0x205a06fc0f901bd 0xb4c01a4bfb8ade 0x4a42454bfd85aa 0x17345f74bff8262) (w 0x2fb632e865b17da 0x22625f7c5811135 0x16963bc88930b4a 0x300601180250579))) (q (q (w 0x300e41f844310a1 0x226a06fc04701bd 0x20ba602c8470b06 0x10f442e4c07914e) (w 0x302e13e822e9813 0x3a606c2eb0659 0x107401a8097064a 0x37c1fd4325883e)) (q (w 0x1f8e3f187e081bf 0xc9206fc0df0915 0xcc16b432588a2 0x20ac57e8828981f) (w 0x22542d3889a9823 0x3056024848a9827 0x22843f58c131691 0x1142104c13903a))))) (q (q (q (q (w 0x8ca60bc9f308aa 0x10cc4334c19963a 0xa943ea4c1b9102 0x307e26e89ca983b) (w 0x1e82610c2730461 0x1e62611c447085a 0x8c2612c80d00fa 0xf444334c2784e2)) (q (w 0x12d40134c2990ae 0x30b64c1882a9857 0x2152617c4b10611 0x30c643f87ad0882) (w 0x30ce3d084370f39 0x209a5bac9f516e9 0x20cc61ac823132e 0x30e6152829a986f))) (q (q (w 0x1f7a61dc3a513dd 0x15bc4164c3d9692 0x222a620c829187f 0x5940aa4c438ae2) (w 0x311e2518878988b 0x3a624c2890e59 0x128c4244c4b808a 0xe8c41a4c4d90ba)) (q (w 0xe8e4278849109a 0x6d2627c07d0f49 0x6d614d829903c6 0x308c424843b0f3d) (w 0x215421787ac83c7 0x28420f1c1e310ca 0x21043d587ff17d2 0x21844d887a897d3)))) (q (q (q (w 0x209c08888229847 0x8b2088c8211062 0x2b644164c5184e2 0x2bae575885895b3) (w 0x227a093c1270915 0x4bc0934be797ce 0x2044251880a824f 0x174c4144c539036)) (q (w 0x11a45914c559056 0x1c5421d883698af 0x2d412c47159866 0x2b6432c40b584a2) (w 0x30ce046803495b3 0x192c62ccc1d100d 0x8b4140807098b7 0x311c4454c5d8466))) (q (q (w 0x31366268866988f 0x212262fcc47109d 0x239e47388371812 0x8b2604cc15083d) (w 0x298a60acb2f1802 0xcc3b84c618f1e 0x49e093809c8ee3 0x1f1e44885890f8d)) (q (w 0x20aa631c4a310a1 0x6e40aa4c658b52 0xe7c1d5860e8373 0x99613287b898cf) (w 0xf444c24c698fde 0x31b6221883a98d7 0x269641589a51059 0x31be3ec81630f79)))))) (q (q (q (q (q (w 0x1e7a62acc550cb1 0x21324c5c7f31316 0x8ba638c8350892 0x14e44494c7384e2) (w 0x19642e9882a98eb 0x10ac217879c98ef 0x20dc22287a098f3 0x318c43d4c7998f2)) (q (w 0x31ee2c1884498c7 0x31f63fc84a30fe5 0x211463fc58b0f99 0x13b427880349903) (w 0x32161d585f69907 0x20ca63dcc7b1131 0x10fc6364c8794ba 0x12cc6154c6d98e2))) (q (q (w 0x28de4868a368967 0x1e524a7c94f0cb5 0xa5a135c26b04de 0x3a615c2a5041a) (w 0x12ac35040898112 0x113c41a4c71895a 0x28da5ebcbd70f3e 0x512148c78d0522)) (q (w 0x195207bc11f01ee 0xab45954a378cf2 0x322638b83ba9657 0x267a645c21f14e5) (w 0x22dc38d88af0776 0xdc350401f803e 0x16dc15386488e37 0x22de10588f88b6f)))) (q (q (q (w 0x23e625385b50c8d 0x1fca4cfc5b71915 0x83435a4c8b87a2 0x2c8e2368b22991b) (w 0x9f4033814314a1 0x27f42484c8f88e6 0x1134223884c8923 0x12461e884909923)) (q (w 0x1f52649c08b001d 0x30743244c95919a 0x20845d18826992f 0xa6264ccc2d18c6) (w 0x318c4494c9b8426 0x191c2d7882c98c7 0x31460b58c50993b 0x1fcc3e886830f2d))) (q (q (w 0x1b7c06a4c9f8ff2 0x76c07d80268dbf 0x303e0188c0e81f7 0x1ea2650c5811059) (w 0xd8a651c8611182 0x26fc3cd4ca5874a 0x2dc24dfc8210faa 0x1f8c3f54b718946)) (q (w 0x20ac2e98c368fc7 0x271610989c4994f 0x1fba654c58b0f7d 0x75c1194cab8426) (w 0xbe44234cad83aa 0x312c3964caf90b2 0x2cc64a68b309963 0x32ce258846707ed))))) (q (q (q (q (w 0x202265ac583108d 0x15d43e14cb78ae6 0x32ee36e83ea9973 0x1f3a65ec1171025) (w 0x1ee265fc8470b16 0x15cc40f4cc18b0a 0x32ea662c8291987 0x201a663c53705f2)) (q (w 0x2b3c36f4cc9822e 0x1f5464a85db0386 0x288c32d82970532 0x239437e83d715fa) (w 0x1e043bd86eb0e3a 0x29745ba8c5b183a 0x208a1ebc8331062 0x15c4c345db87a2))) (q (q (w 0x1e7236fc81f0f36 0x1c9c36f4afd8ae6 0x14dc1eb4c1d8f02 0x208412d811704f2) (w 0x8ba1ebc47d100e 0x330a462c619118a 0x118c5a24c9588be 0x11c07c80709997)) (q (w 0x23946538832808f 0x3e631e8c2d0ef6 0x3e4666c4a31041 0x300407d40f99062) (w 0x3ee023822f0462 0x20a407c8c950c51 0x32564fe878c81f3 0x18f4653894d1931)))) (q (q (q (w 0x3e4441888110f2 0x25c62b98970999f 0x333c20088790c52 0x15d43dc40f981f2) (w 0xf5a667c27f0aeb 0x3e466788210946 0x3e641488271062 0x22844338bf10921)) (q (w 0x1246464885087af 0x1e7207cc63901f1 0x97c3cd4bf18b06 0x334633d8624999f) (w 0xc444e24cd381f2 0x211c43487b1100a 0x11c450049c595d6 0x15cc3f84a0191a2))) (q (q (w 0x14dc39c86f51182 0x9fc4b24cd587a2 0x271452e8cd516ea 0x14dc12d8639138b) (w 0x25c4238847515fa 0x3e46698a010a1a 0x18442dd85f892e3 0xc401781a10c26)) (q (w 0x14ac08084b3028a 0x51633d83c90a66 0x18e40a289c515f9 0x30ba0d0c53704b6) (w 0x2f41a8834f05d6 0x19ec1e489630a56 0x28040d08cc3017b 0x51631c81448343)))))))) (q (q (q (q (q (q (q (w 0x32a441b45bb93e2 0x16ec14180bd12c7 0x3e466989710342 0x245c3e941a19052) (w 0x1edc397827f11d6 0xbe4188857f1422 0x11c40a245bb885e 0x204c3cc85bb1012)) (q (w 0x162c4044145901a 0xa0c05e85bb8f6e 0x2fcc3f6814508ea 0x3e46698a010342) (w 0x3e42388966817b 0x188c66980bd04f2 0x188a05ec0f90cf6 0x3e433d80bd08b6))) (q (q (w 0xc2c1d78348817b 0x2f605e8c3e81f3 0x20a20a2c96b10c5 0x11c45b640bd817a) (w 0x2bac58688948343 0x1e043bd88e5194e 0x245e23a89d08f6f 0x189a4a2c4751289)) (q (w 0x1e3432d462788ea 0x203a254c5d30952 0x317c3d389cf1262 0x2bb40d9859e901f) (w 0xb141ea88af0e22 0x201c472865b191a 0x138c29f85d30faa 0x1d2456e8c551056)))) (q (q (q (w 0x1dec3c2875711ca 0x20cc2518c5b0f06 0x1eea0d9c829104e 0x1f221eac8410af2) (w 0xf561ea857f0aee 0x21220d9c1b31041 0x15bc3d345779452 0x167e65c88788aff)) (q (w 0x207a388c5831011 0x1c4440b47c98b06 0x25ae1408a268e23 0x6d205ec6330179) (w 0x15c441449718072 0x128c49f89ce938b 0x77c08349d1841a 0x1c5630e8714820f))) (q (q (w 0x2c0a4f8c21b180d 0x83461c4a018862 0x2bb62158c6a9453 0x2d3227ec18d09f9) (w 0x123c4d44afd841a 0xede21483b69353 0xe62519c3151465 0xe6c1c443998866)) (q (w 0xe6e13e84568713 0xaa222bc65717d9 0x169c14842a98402 0x1a8e2eb86a28523) (w 0xfb2353c3d30d4d 0x20ba581c059094a 0xf2452b4b0d817a 0xc4c4f54a5788e6))))) (q (q (q (q (w 0x1edc64c431387b6 0x201c31e820d0c72 0x2d3623b89fe8f6f 0x2a3a5f6c6751685) (w 0x325456c47b78f6e 0x4bc0928a2c951f 0x11dc00b8a790a12 0x311c042888a945b)) (q (w 0x1e0434b8b030c66 0x1c7438f87450f1a 0x83431c888d13fa 0x217c409842907a2) (w 0x134c3db8879109e 0xdfc3054697961a 0x102a3dbc61106ff 0x1c9c3988b57066a))) (q (q (w 0x273c5168781107a 0x18e465e880f0d8a 0x134c10d8c471116 0x21e421488130c2a) (w 0x18cc29b885f109e 0x257234bcb0d0d2e 0x226a407c67b0792 0x207c4078a8f0b5e)) (q (w 0x2bb464b80350b46 0x1c7c35a87210ef6 0xf44106821b1062 0x13c426988211046) (w 0x2c3434b84ef09da 0xbb234bc8070c66 0x1a5c414480f85f2 0x1a5c29b88288d2f)))) (q (q (q (w 0x191a445c82f0d2f 0x32ac38e488d97be 0xf44419878b0f1e 0x257626988231137) (w 0x644446819713a5 0x2ca43978151121a 0x18a42138477081a 0x208c66183d100e6)) (q (w 0x20c436d875b04ea 0x4bc01a839f0756 0x134c3ea895d0db6 0x18e431987711412) (w 0x15e43dc4191817a 0x20840c88c3e873f 0x25420c8c8071116 0x64441445798cda))) (q (q (w 0x2a820c8c8290a6e 0x2a744cf488b8426 0x102a446c8eb121a 0x1974446872f0aba) (w 0x21fc2b783e30cb2 0xd7443283d11466 0x2f9c42a88a31112 0x64431c889f1032)) (q (w 0x19ec48c889a8323 0x208405e84ef09a6 0x1f544118537187e 0x2c6c198435d9052) (w 0x19ec23883c90c56 0x13b44098bfb196e 0xcc61ae87d3017a 0x1dfc251820b16dd)))))) (q (q (q (q (q (w 0x220c57588a1100a 0x11dc5a2435d90b2 0x129409c851487c7 0x1296105871c8273) (w 0x13be02f80870095 0x20f22aec67f1345 0x19bc4d1481396da 0x85c10a89ae9033)) (q (w 0x21fe393871d07d6 0x64630e86410321 0x1e52446c8bb04a9 0x1f24416489b8416) (w 0x1ffc2c187f092bb 0x1f142c6883c933f 0x16ea1eac3d5110e 0x9ec35e47c5822e))) (q (q (w 0x235445d86da8d7b 0x230e461887c91ab 0xf324d7c0ad100d 0xf361a7834d06fa) (w 0x1e7a4e9c6030351 0x1e724fec43d0896 0x27f64fe88350882 0x20aa516c6751641)) (q (w 0x162c3dc4a339746 0x7cc1034a8f903e 0x242a54ec6130c12 0x239462a490b853e) (w 0x6cc4184aa18ef6 0x28b450141b3884e 0x280e62081910cea 0x6ce13c81b30c51)))) (q (q (q (w 0x2fe464c8aa11065 0x11f431e8a030366 0x6ce32080bd09a6 0x1e344868ccd18b5) (w 0x20cc418882714c6 0x2f426981b30c66 0x117c66241b38c82 0x6460d9819111d2)) (q (w 0x298a0d9c5751051 0x5d43dc4a039372 0x6460c881b2945b 0x2a8610181810351) (w 0x24413d888d1555 0x5c60b88a66911b 0x1eaa0c8c6390321 0x1fd2576c7a70ade))) (q (q (w 0xa044d64b039916 0x2db603e879a961b 0x19225efc1d70c25 0xcc25f3c65d129a) (w 0x64430e86410d2e 0x1a5e1e88ada8663 0x2fe641187ef0f36 0xcc427586410179)) (q (w 0x19ec31340bd8322 0x159c1d485688663 0x2e5e1d28b968c4f 0x2fee2b48b650ac9) (w 0x6a2617c2791431 0x220a61cc629068a 0x7ec2fb4aef95de 0x159a623c5690aca))))) (q (q (q (q (w 0x1f920fac1f503ee 0x318c60f41f796f2 0x224e43d88611126 0x159a5bcc1fd0bed) (w 0x22ee5fd88bb118e 0x1fac44a853906b9 0xafe01182be86bb 0x11c41a7819f0c51)) (q (w 0x262e4c58848918f 0x1fac4028a550f61 0xeac2b24a5590d2 0x14843114c1f874e) (w 0x7bc2b34c5f8a3a 0x25ec01a4c6b83e6 0x325619385649917 0x1ef261cc27f1871))) (q (q (w 0x2fe44104ac7958e 0x1fb456d879897f3 0x2b6e406880b17e6 0x2fea502ca050e59) (w 0x20fa653cb9705de 0x172e2e588611716 0x189c19083bf118d 0x9e45b38a1890c3)) (q (w 0x17c458948c7830a 0x32de13c83d49953 0x23a265cc46f0c45 0x10245374cbd88d6) (w 0x10263c0890d0e62 0x2f224a1c46f1285 0x19bc3124bc9830a 0x3356177856499a7)))) (q (q (q (w 0x205261ecc3d1021 0x2ee43104cd79322 0x336e2c3883e99b3 0x33762b885871079) (w 0x6aa41fc573107d 0x22120d5c20502d6 0x9cc129483f907e 0xc4e2a08312910b)) (q (w 0x205a178c31d05e1 0x150644c87e5054a 0x2ea23a9c7531191 0x5c5504107820e) (w 0x5c0d24ba984ee 0x61425d4cdf8306 0x33862c388408977 0x2ed2671c5391919))) (q (q (w 0x14e44c74bb584ea 0x201c64687d499cb 0x33a62518c5a99cf 0x207a675c57110f1) (w 0x14e44f54b8b9716 0x137e26f870293d7 0x210a381c58119c1 0x2dc44114ced8b06)) (q (w 0x33be41887ef0426 0x225a676c58119d9 0x582670cced19c2 0x586356868100fe) (w 0x28d2442c08d1109 0x1fc0f34ced8416 0x1a94350868902c2 0x79e1308cec82c3))))))) (q (q (q (q (q (q (w 0x31c415442618a72 0x52c14d42018402 0x5fc4ac429b81aa 0x1e7c21f87a48553) (w 0x32644184c719922 0x1c842074c91921a 0x230429c88ac99db 0x214a456c8231056)) (q (w 0x14e46774a4b9496 0x2084413882b100e 0x24fe29c893e99df 0x1e6a678c9530481) (w 0x902137c7b904de 0x84c4564cf3999e 0x2082456c7ef0f36 0x2c5267ac823085a))) (q (q (w 0x2d243e84cf78cf2 0x253462d47ed8fda 0x6145b34cf994c6 0xc741bc4cfb9432) (w 0x59c0be81a686f3 0xdac247887499fb 0x34061de834a99ff 0x340e1e983d110b5)) (q (w 0x33fe6818cff07d9 0x1422682c9b30b9d 0x3402282c5050c72 0xbf617e80350632) (w 0xc6642c8aeb07dd 0x215a1b1cb9706c5 0xdac43a8881091e 0x340a8838e86d7)))) (q (q (q (w 0xeac0cf8bd88a13 0x25400e850714f2 0x1b1c46e89dd008a 0x1f421a8af4803b) (w 0x341e33a89009a03 0xfec00584c70609 0x232a684cb9f0136 0x1fba38cc4550e32)) (q (w 0x342e37b89af935e 0x3102686ca17100d 0x240b74d0f9a0e 0x3446011802500de) (w 0x664688875d0609 0x10740978d088ebb 0xb0c4034d098842 0x1e3c37b87ef0482))) (q (q (w 0x18c44198b75134a 0x8240d281730c6a 0x2d1c2698507005e 0xc14011802500de) (w 0x1d7468482eb0656 0x341c1c289f30c66 0x7400d825b11d2 0x18a413c86771a1e)) (q (w 0x332c480866d08aa 0x201a00ec9010ca2 0x2dd43ea8221054a 0x1e3c37588310413) (w 0x1d7641982c394c6 0x20925a3c63f1055 0x80c1ef803509fe 0x1a040d283a70e3a))))) (q (q (q (q (w 0x5cc46584210d92 0x90c120807300ea 0x96c32e878f0dee 0x209203ac4550c52) (w 0xf7e24982438c82 0x4dc03a82c90761 0x20c40ca85150d42 0x1d640f844b003a)) (q (w 0x1c7432083e11049 0x191c2da854f0d4a 0x1d43a38745121a 0x14c0ab81c907be) (w 0x82c0ae82230442 0x20c43cd87ef104e 0x19fc00d88330faa 0x96c480804d0eba))) (q (q (w 0x14e00e84550c52 0x112c1ef83b10c95 0x207c413820b0236 0xb2401b879b0fde) (w 0x1f543f788b70fde 0x20cc22a862904b6 0x18a412d804d0eba 0x2394374801d08aa)) (q (w 0x1bbc3a486e70de6 0x20c402986eb0f02 0x8c1824053803a 0x114334806f05d6) (w 0x14c2698bbd1196 0x4bc20e405388aa 0x2c1758a7d0136 0xfec1fe8381060a)))) (q (q (q (w 0x33e2029c45500a6 0xb0c02683fb091a 0x342c3c0406f88aa 0x26bc47e820880eb) (w 0x316c24689f3009a 0x134c465807300ea 0x39c157406f80de 0x1d6323864b06de)) (q (w 0x124c1ec84850906 0x39e3c0873b0eee 0x3fe07f811f028d 0x209a08fcafd100d) (w 0x2fa09bc6230cf6 0x4f6046813d00ce 0x65627b845b083d 0x25b20e4c2b30539))) (q (q (w 0x321c53f420998d6 0x20345f98a108587 0x1cc416187991012 0x126441042c98dee) (w 0x340c50d436f9062 0x1a062f284248897 0x11fe24c847f0921 0x212441b82f917b9)) (q (w 0x196441284e508fe 0x1dec393875711ca 0x320432487810f06 0x77c15e8641197e) (w 0x244768c5d053e 0x162c3f841df8b46 0x1bdc161847f8f6a 0x16ec643865f0f1e)))))) (q (q (q (q (q (w 0x4fc29884d31066 0x77c31a8927098a 0x268c48c88d30bfe 0x188c2338471084e) (w 0x171c33d862504b6 0x41432a41df8bc6 0x2a72082c22900e2 0xadc46f8491878e)) (q (w 0x1242082c1050466 0x13161198c190562 0x253a2ffcaa30f81 0x139443388490932) (w 0x1864681898a8ddf 0x1fcc2bb82468c33 0x1d5e17c88448aef 0x15dc3aecabd07de))) (q (q (w 0x1e3c39386f70c32 0x32fc2ff86ef0cbe 0x91c3b2885a8c33 0xfb43ab8a6d0932) (w 0x21ba377cd0307de 0x22823c1c8750b52 0x1bbc2bb477f8efe 0x196c3c787270dee)) (q (w 0x72416086190efe 0x1314026804700e2 0x96c23884270c86 0x2408288d31232) (w 0x119c4a289a30c4a 0x4ca0e4c67b0c46 0x11e023807101fa 0x1c653f8c25048d)))) (q (q (q (w 0x4ca123ca6d1005 0x1316278848b0a4e 0x1bfc64d8cd71035 0x1fbc03886f5121a) (w 0x15de64388068a4f 0xd8c26280cb0a4e 0x11c119829f1802 0x724278864105b2)) (q (w 0x5cc0a981df020a 0x171c2f185e516ca 0x2404f85650ad2 0x268c48c88d3128a) (w 0x189412d862308ce 0x3432023c0b30cf6 0x5cc2b5809f8b8e 0x1c7437d878f00e2))) (q (q (w 0x32e2bb82130c36 0x7262258d031091 0x77e41183d11159 0x268c48c804712e5) (w 0xcc34040478cf6 0x25cc1cec32d073a 0x268c469862308e2 0x11c5a8867b1232)) (q (w 0x11c44d188d3073a 0x16ea023c67b0c46 0x15dc410844b83be 0x149e29c882a898b) (w 0x251c3c98a110f7d 0xbe45ee87230b16 0x1f0230cc499103e 0x18642ff46818b16))))) (q (q (q (q (w 0x724213847f1042 0x195426286411902 0x184c2f185df0a46 0x5b465681dd0c16) (w 0x119c23882270456 0x234c312825b0c46 0x344b9830b128a 0x11c33d89191346)) (q (w 0x1e0c0ad85568457 0x2f7425684990f82 0x1d344758ae705ee 0x13943d1415b85f2) (w 0x1cbc4118a110d72 0x3204410881f02b6 0xb8423f84270392 0x11c00689730616))) (q (q (w 0x268c311847108ce 0x19ec4a288d31232 0x96c225415b8a4e 0x11c432b85770c4a) (w 0x19044a288d31042 0x119c48c89a302b6 0x7220adc67b0c46 0x19aa170caeb0c72)) (q (w 0x63c0fc820918be 0x7e633d85e30ace 0x188c238815b197d 0x268c023800d03f2) (w 0x1d920adc67b1232 0x1c84411840f172a 0xb2403887810df2 0x7242bb8c811042)))) (q (q (q (w 0x168c31e863f0fde 0x5cc0c78c6b0c16 0x25140ad85df0ace 0x188c2338471084e) (w 0x25cc185862504b6 0x268c023800d03f2 0x56e469867b1232 0x1cd437d807108fd)) (q (w 0xb2627286b8831f 0x171c2b38173031d 0xb24398878f0cbe 0x63e4b9830b09ca) (w 0x84c207c5390db9 0x32bc40288950632 0x17fc2dd8963031e 0x16fc3298b0b009a))) (q (q (w 0x15dc0e481051042 0x56c31a86330c62 0x2c006822b03f2 0x11c4233825b008e) (w 0x268c3118625084e 0x19ec4a288d31232 0x24b446d86b8808f 0x239c2bb883309ba)) (q (w 0x14e406541059042 0x1e3c3988adb1846 0x11fc65f84dd125a 0x15dc082830b0166) (w 0x18a412d882311ce 0x32e0238479026e 0x326463a888b1035 0x102c18580b308fe)))))))))) (q (q (q (q (w 0x1e3c3c68731121a 0x209c2bb84dd125a 0x264c419882311ce 0x32e02380cb0502) (w 0x2132082c5db1041 0x2fe20adc85d07a2 0x7e63c7818f8e62 0x208c41984dd125a)) (q (w 0x11c413422b8aee 0x32c4b5822b0633 0x1bdc67840cb820a 0x1cc43c780e6820b) (w 0x208c4128bf90457 0xc6441887ef1066 0x11c540821b0146 0x112e06586410c6a))) (q (q (w 0x1c8c39388e501cd 0x25ac40f82f916ae 0x20cc4108823104a 0x86c418879b0fde) (w 0x190431a80471502 0x11c413844b0196 0x112e66688308197 0x233c367447f8632)) (q (w 0x1ee413182c302e6 0x201c37b879b0fde 0x1e046168830898b 0x190423f863d098a) (w 0x1b3a23fc0cb0e0a 0x290435844c58646 0x1dec2ea887f11ca 0x2e8c5bd85d70f02)))) (q (q (q (w 0x1314059882b0a72 0x209422084d907a6 0x1e6c3f787b91042 0x20cc023836b0e0a) (w 0x32c18c847f1062 0x32ec05985268883 0xf4c10982f9098a 0x20844128807103e)) (q (w 0x18d431987ef0f72 0x1104560845f084e 0x1c4c560447f8196 0x1f0c06584410802) (w 0x18bc1b544c5808e 0x11c26285238c72 0x208424785fe898b 0x11043198ac108be))) (q (w 0x11c26285230196 0xffc5fb8b0a8197 0x16fc49385bd00da 0xffa262c6750caa) (w 0x194c46f8a9d06fa 0x11ac26282b70452 0x13164c98ac10cea 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(8,1008898684031033397),(9,1342132618984276011),(14,1139547609352544425),(15,3925083617560566466637789995727550024626962457),(21,29017651170518961221894172),(22,990910129816936596),(27,208915598319661),(31,12617996333166656446483),(35,1121528813870391477),(36,102265051635863),(41,42208039740824513452499881895801462936),(55,41875732719594758318022031991282573368),(56,767587508751158529750236323878),(58,114852564963780600281858075),(60,93696436745360302324047897),(66,520014602124716410713876761506771750051868),(68,873798943896707223),(76,77077839584549566758051999),(79,1720506461778788479),(84,990910129817329860),(86,11437553315291949621270),(87,103668635911126749116792840),(88,12544200351321898524740),(89,132506923622598),(90,855784545655660693),(94,136904634491092),(100,67707815720607179921850504),(101,616566985868101783550061510749),(102,943339629854987689638083862553),(103,145690391314460),(111,549711876443434445575661502622),(115,69792217973651230754993104199040294964),(117,2877899259225504415765),(119,106389641527148872473321501),(123,10805797016),(124,972888033584619591),(125,76170148892979588765016216),(127,123157987205275),(130,127248224204984408925986866),(131,1067474619869798548),(135,210015244001311),(136,102767992835180607967002692),(139,1144037462735388731),(140,103366625961301253300936735),(141,115463853326510728799469599),(143,6862751804750760943636),(147,66499000716590270525923474),(155,136905372663904),(156,106389051217824416216096793),(157,2877899259225504448536),(158,55617340025842873998188680),(162,131956832125014),(167,13624737989),(172,51512250320768887432064321741725777961),(173,1008923978503028819),(174,1387139475112747028),(175,37782916629923850497703956),(176,255943100278764931458342713504720158945348142357528604),(184,8818354411384903893155),(187,31132717844420014532444178),(188,1040455223880638665),(189,126455917715508),(199,15533122396944147349598),(200,1121522766086627540),(202,1121520016703086742),(208,1121528263711858791),(213,8892159405376853581960),(217,1884328),(218,6369414459848786694579663816376346),(220,842268249215500451),(221,1058459173606678686),(225,1342130966160039973),(226,1139534415213011092),(227,66801121355896757796634760),(228,119861130461267),(239,579420622632206788020679434296),(241,1117010369560379481),(242,127242910916704578211946521),(243,4464553466435654311989),(246,16107577515),(248,131954214576300),(250,15503581355),(251,131954818580532),(252,14131169847342221426782),(256,14316384837784073576507),(260,1153054011261845679),(271,1711436584387567645),(277,6957180968605012396699591522050100),(289,1531994),(291,1135035761172521014),(292,11437553315291882373142),(299,7010591510957521100953),(302,109963243749428),(304,4464593998832300646453),(306,92367097372727),(307,100063678767129),(309,810731503931039785),(311,92369178271801),(323,74961259975859206752632996),(327,1297087822188232728),(328,948299853193923863182257569851),(333,427441509965115563361383630296997228150802),(340,1148550411634155683),(343,4021732515179359797276),(351,138552223965364),(353,93701122785810777024946214),(356,103367843459921467104993350),(357,1751970081485447198),(358,2877975834164675854366),(364,139650796044470),(365,1040435979809480854),(368,117661972283475),(369,12617996333166656790595),(371,12027736557651680100423),(374,12544177830023884349465),(376,1040442578087477443),(379,102763306749625409194270793),(382,7564070400960079577224),(388,121510263562434),(391,38387564133289736123572297),(393,3800452665933491101746),(396,1121528813870030944),(402,557140120994469054656531415198),(408,1121528813467279513),(412,106389051217826615441039431),(413,999916228754325590),(430,5152356031837749672028860289810558),(432,119860459299015),(433,1053969320089575618),(437,1135030266031145053),(439,138552692940891),(440,11363613216609780801565),(444,1040444227354910856),(447,633898146676405582471196377264),(450,1121517267924459716),(452,3501636242490319922691048324254520553920438300),(454,210015244394575),(455,1040449175090118822),(456,3763473600595984924690),(459,106390158035981836896362576),(460,520008287764393781459795698734764506284098),(461,9335020892327054221465),(462,633898146418106124494716813480),(463,11275214951),(465,6937153604574684619672273482842194),(470,8892371098751414689994),(472,479138343779741987957084058753565821599774),(474,102762052371028396944760900),(475,106390158108042179646234701),(486,72543814291113555061686408),(490,131956832010408),(491,42208100588053018892130434807633502261),(495,102812726599773),(496,218259165700130),(497,136902687924377),(500,762599174861357561160967536676),(516,943338722939239514189217447961),(519,187473913856050),(520,1693419986854780953),(530,9445818464105330491560),(544,5152356036371848761443419485020328),(549,138552692973661),(555,115461271246303540729077822),(575,5152348606313392389466151888158812),(584,77380144848953016061362344),(586,123156577591392),(594,1896069324696117301),(596,4685954936512707018802),(599,1139534415280119956),(601,123709890977964),(603,121510733455532),(605,9408879922918737764521),(609,139103322218668),(610,76473745654662473427886248),(613,1135030266232520916),(614,28412966877251568434323481),(621,103366958043226976517808153),(623,103366736641765695558180895),(624,1720444883556900943),(631,815238954064486547),(638,69823546725023656029962390),(642,1008928926440472734),(644,1040449175089881251),(647,98966449619093),(648,130857387352239),(651,130857387614403),(659,1917027),(672,9298239979326844829757),(675,767561210961707746907247755289),(678,126035128795223068785655858),(682,242662847204281874212022796308),(686,76776087826070365852311721),(694,9408879927315576176802),(698,1376359),(699,139650460467263),(700,1148557009911980185),(702,92369178271768),(703,126454038667288),(713,77379554481080115716661397),(715,616561243064661787781352554648),(719,126458870956128),(722,138554573144173),(726,136903493345433),(728,1067465274222354596),(729,1720444884227678255),(731,208915598368813),(732,132507057873052),(736,138554573168874),(737,126458065264724),(741,4746613746042282038699577865633877),(743,12618117933655130808342),(744,123710025162926),(750,33854018603831621241389086),(752,8892393622246639657129),(757,9445881516149381128361),(767,119860190576730),(781,237501088940082),(787,15503843494),(790,11364045560524539576340),(816,1148554810217636009),(820,7969952814327376576658),(832,119858042454089),(833,102762273749971679968665625),(834,216058464321554),(835,26374594578),(836,218257487577106),(837,222655534088210),(838,220457182003228),(839,119855291048031),(840,38388006945224995593953350),(841,3449209),(842,72543814291112455550042248),(843,12617996332616766644249),(844,314464578630037007611051024409),(845,12654903335411828588576),(846,1121523315708190921),(847,140754200305865),(848,213310356422684),(849,940872817863847750216039440414),(850,217708402933788),(851,69293757475227655951596053707677515797),(852,222656205258780),(853,136902688039065),(854,213860246470686),(855,116561655308372),(856,217708537167902),(857,117571356758811707972272146),(858,227055728476210),(859,1711436585461309493),(860,12617996333166656921670),(862,136903627563161),(863,136903493353625),(864,3350807),(865,1153058408234418329),(866,309514329740872988889262284853),(867,69823399142073763710042258),(868,26106159122),(869,14351828114618972332050),(870,106389051208817217095852063),(874,124824616492546812467724306),(875,1013430327178862740),(876,112163609436357),(877,1121500773102297238),(879,12544686773617027620917),(881,14056842373115293614154),(882,9372022478413691084974),(884,3416373),(885,3449141),(886,810733705035440277),(888,12765570287955625025562),(889,3383607),(891,3449143),(893,3547447),(894,3383611),(895,3416379),(896,109961363660824),(897,16107765881),(898,136903627546777),(899,3800452668132514504777),(900,3383643),(901,3252551),(903,3187019),(904,131954818629690),(906,963880281621602393),(908,75264118741675603815604374),(909,14316384837781590286364),(910,231453774987314),(911,235302065684530),(912,3514711),(914,1376377),(915,3449173),(916,1040432131384615062),(917,132506923622566),(918,828761848514101396),(920,3449175),(921,990910129817362633),(923,3416411),(924,229254751731762),(926,959367887847751827),(927,9187518980837935972488),(928,11363757331797856657449),(932,3514721),(933,623977998208147523721132154905),(935,3449189),(936,3449191),(937,1715940184887746634),(938,3416427),(939,1135017065582338117),(940,1117015867252736089),(941,1121500773102297254),(942,841875396419801814003538870292),(943,1117015866313211993),(944,968378385838825619),(945,118761551593629),(946,8043600154838470156311),(947,1121528262906282152),(948,1004420374849577106),(951,990910679573176521),(952,1144037465621446831),(954,229253677752355),(955,1720444882952609847),(956,131957099831405),(958,4612231013361833705528),(959,1144052859521712237),(961,1135035763588440154),(963,231452701007907),(964,3137877),(965,1720475121737252923),(985,77379554481080115716653208),(987,77380144857959665627627696),(994,9371954905724629713064),(995,136355146694762),(996,1638513),(1009,9371999958213174616116),(1011,136355549446196),(1014,114854815871939288167710774),(1031,12544177830024219893785),(1033,131956832010312),(1036,1148554810351853737),(1055,128658297127018),(1072,9187519003930230595753),(1077,16108011688),(1078,9298194960917522522197),(1083,16979574874),(1090,855784546662342809),(1093,4685914399168258334775),(1094,9187446935889221238937),(1097,5111746643766348564519088959619178),(1101,810731499501805592),(1105,1117015867253227609),(1106,16644964582),(1107,100067638714425),(1108,12544222869319833788441),(1109,972895730301067417),(1110,579420622632206786371411992632),(1111,215509513912350),(1112,2877989338365145890834),(1113,1720444884026351671),(1114,2804202360970796040210),(1116,2878034374362090684444),(1117,127007418998942),(1118,240188780772717486579110027289),(1119,93695551328666912121307177),(1120,93694961032856553415655449),(1121,131956429357152),(1122,841856053016797495743725871155),(1123,136904701305001),(1124,1630371791967707210),(1125,1121518367436087446),(1126,11363757331797856657444),(1127,127008023060646),(1128,136905372737752),(1129,136905372737751),(1130,9187406390848056967318),(1131,968391031363518614),(1132,38387453335714659312222246),(1133,3137879),(1134,1040449725718405270),(1135,139101912670389),(1136,140754200305877),(1137,1711436584387829820),(1138,3383679),(1139,1008923978503880793),(1140,136903694655657),(1141,3416405),(1143,1967621538214139726163142689194009),(1144,210564597612600),(1145,15503056935),(1146,36573400640615597048528916),(1147,1148541614467752086),(1148,208915598680141),(1149,1720444883154198590),(1151,140754200223945),(1152,140754200223957),(1153,1013428677843869846),(1154,1040432681274646678),(1155,136903694672053),(1156,136903627808952),(1157,229260858990684),(1158,3416445),(1159,3121529),(1160,959370087072440473),(1161,990910679573176515),(1162,169881123831858),(1163,136904298651801),(1164,140754199961781),(1165,15237582610421116452943),(1166,136903493492920),(1167,1013430876867567764),(1168,945824577541351404649922805790),(1169,17181909081),(1170,1121514519010910377),(1171,139104396091548),(1172,1013430327178879126),(1173,130857387614409),(1174,1720444883154165822),(1175,130857387352233),(1176,3121493),(1177,16711614553),(1178,136903694672041),(1179,1720444883556876367),(1180,208915598811228),(1181,1035941177416278213),(1182,2892117),(1183,209464146411570),(1184,11585118262331840045082),(1185,136903493329049),(1187,3383639),(1188,14130629347210840129606),(1189,131955623100457),(1190,3137917),(1191,4686036005156035461182),(1192,140754199945369),(1193,15973802023),(1194,13909259411126936551492),(1195,14093884482798926389303),(1196,140203907670182),(1197,132506655056079),(1198,1966280),(1199,140203907670214),(1200,130857387548873),(1202,13423149159),(1203,15436677288),(1204,16107765928),(1205,136902688022681),(1207,13423149169),(1208,52178243255081260601996605983754985491),(1209,8892371083905792802978),(1210,8892371093252514169000),(1211,8191345281055142961309),(1212,1067481769648562348),(1213,132506654728355),(1214,8523224525002375504008),(1215,6752323574330410852500),(1216,3136257265096450080786),(1217,208915598762076),(1218,103366958029716727928602697),(1219,12544200348022356516884),(1220,1693419986250801177),(1222,15503769711),(1223,242664660703714292890232872985),(1224,208915598762044),(1225,139104932995256),(1226,101167217672229),(1227,1720444884026662999),(1228,6937099128260968175037560423899221),(1229,127006882062499),(1230,1071983718196240547),(1231,131954818596918),(1232,12544200349672563974164),(1233,140754199945385),(1234,1720507014755377246),(1235,131956831846452),(1236,12986944727088997507152),(1237,12544200349672563974212),(1238,136904298659993),(1239,11437819095294694326294),(1240,103366625961301253300871193),(1241,3088727),(1242,15705358435),(1243,12655038424156780027926),(1244,3137847),(1245,106389641527148872808980553),(1246,106389641527148872808964169),(1247,93095110340545198871167012),(1248,136903627710648),(1249,9187518998432739565704),(1250,1884281),(1251,9371954918371362455710),(1252,209465488818270),(1253,4686036005156035477596),(1254,2892119),(1255,1711436584052023349),(1256,37782547861691507384213557),(1257,77682376317344929832812680),(1258,14130485214428430483478),(1259,1085496718316462281),(1260,130857387237539),(1261,140204444491992),(1262,1040453574143418569),(1263,140204713124056),(1264,188574767890526),(1265,37783101241497370002866249),(1266,106389641527147773230243913),(1267,11363464597822077575204),(1268,12544200349672429494291),(1269,32342234058941789287006258),(1270,8043757814362546061384),(1271,128656686538949),(1272,136351656124469),(1273,1121517267924459668),(1274,102266795630643),(1275,851282596235452572),(1276,12544200351321898524745),(1277,12544222869869992517705),(1278,954873082366664793),(1279,140204444623064),(1280,12618036870511374032969),(1281,1400721750908461150),(1282,64079857656638373778096274),(1283,12544222869869724082244),(1284,1144036913717919918),(1285,871613154393549479224541831200),(1286,139103053717676),(1287,72846488458864483460726960),(1288,103366367679854926216224793),(1289,1720444882482815007),(1290,15495828025202067570717),(1291,1720475121737383995),(1292,1040435979876753577),(1294,131955623256148),(1295,1720444883825385566),(1296,14093884488297558581339),(1297,1720444883153936415),(1298,93700274307639331088908310),(1299,136902688047257),(1300,11585118260682169860122),(1301,1711436585126076507),(1302,92365889396775),(1303,15973802055),(1304,972888029558087751),(1305,1711496509650640981),(1306,4464553466435654320178),(1307,9335137998564702781628),(1308,12617996334815991488582),(1309,12618144953603694714950),(1310,309512516130751096919064748057),(1311,103366957998188231062380569),(1312,1720444883153903647),(1313,126458065199188),(1314,1711436584051974173),(1315,1711436584387518493),(1316,963886874597425235),(1317,131955624050772),(1318,131956832108628),(1319,38387859380279605239406648),(1320,65289410679062857581273236),(1321,209465085984824),(1322,767599599042507517036168462398),(1323,8892344063958369771673),(1324,1153054011597381808),(1325,954873079749468244),(1326,100064081469499),(1327,103367622112502831380881433),(1328,1153058407294771353),(1329,1720477324451766366),(1330,115459278781731209726378008),(1331,131403384914083),(1332,139649252049017),(1333,1693419986183954488),(1335,103366625961301252495564825),(1336,126458199482454),(1337,38386272807148185243189276),(1338,1966121),(1339,1966248),(1340,1004421478052601992),(1341,9150593986731625611357),(1344,1144037465285902431),(1345,11363640236558076231700),(1346,98967321780281),(1347,12617996334815991488534),(1348,1693419986049638456),(1349,57491017589530227767376192838092308498),(1350,102265856663610),(1351,1638568),(1352,14020088499304699224117),(1353,210563054059570),(1354,8265123247402617921620),(1355,126458199302230),(1356,117659019452502),(1357,12544200349672429731917),(1358,9445818463005818847400),(1359,116559507824724),(1360,8892159406476499427464),(1362,2804103275731411501080),(1363,445897599628140562),(1364,140754199961753),(1365,968378385838825625),(1366,1274554981986754578),(1367,140754200109209),(1368,140202094854230),(1369,15436415097),(1370,76775312950217184135258313),(1371,140754200207561),(1372,1071983718196175017),(1373,999917878961954969),(1374,12544348970109601751060),(1375,229255355711538),(1377,138555109474428),(1378,6198790602642570936341),(1379,116561655693396),(1380,1711436583985127484),(1381,213860716535842),(1382,106389641527148872808865817),(1383,11363577187812761837597),(1384,6198790603742216781847),(1385,12617996333166656921622),(1386,128657222557782),(1387,131957099847791),(1388,1720507014486941790),(1390,115465402853035462873514063),(1391,99516809379901),(1392,1040449724778659998),(1393,1040449724912705686),(1394,13423149177),(1396,1040449724912951449),(1398,131956831617048),(1399,9372026982012914884704),(1400,8634085102639039438944),(1401,128654940856372),(1402,12618009845614873600022),(1403,1720444882751512638),(1404,12618144953603694714902),(1405,12618072894360322195535),(1406,4612172439626495467540),(1407,968378385771577503),(1408,986407080079646870),(1409,963886880704323638),(1410,139104932864201),(1411,14093884491596361850967),(1412,206722749636664),(1414,136904298635417),(1415,1720444884026613847),(1416,130305551278274),(1417,130857387286697),(1418,77380144799411771899814089),(1419,1085494518890553545),(1420,1878060973500547109),(1421,136901614280841),(1422,112162871140533),(1423,918837140670292132),(1424,140754199961769),(1425,990909029500231833),(1426,15503769639),(1427,4685914397519326462002),(1428,7822248249101095469207),(1429,1711436583582212125),(1430,945889557857503962288917987359),(1431,94569275646117),(1432,1724947384008187989),(1433,878300893853974677),(1434,188572821504050),(1435,11437233557519181594646),(1436,7822248249101296885912),(1437,8301994210402994823321),(1438,959370086870974617),(1439,990909029500002451),(1440,12618117935304666701846),(1441,140754199847065),(1442,136903694557337),(1443,1532010),(1444,1711436585125765173),(1445,959366237774971033),(1446,1148554810352017561),(1447,810737553594581141),(1449,15385021457220995031108),(1450,106390158162085375443140688),(1451,12544348973408069525572),(1452,9150409311109021220904),(1453,1071983718397493406),(1454,972891332455989384),(1455,132506654728361),(1456,14020507397294648033377),(1457,999917878961954975),(1458,131405465313438),(1459,1040436529632567462),(1460,126457259892838),(1461,16108011720),(1462,83568722632727),(1463,4612172461069388365874),(1464,37782916801083178608140338),(1465,37783101291041913840508978),(1466,102266796671027),(1467,68623971425746554798507030023783464990),(1468,9372026984762365821119),(1469,4686036005155968368732),(1470,38387453497865138430525490),(1471,1121520017173307590),(1472,8523224523902394065032),(1473,97318457401512),(1474,122607896027295),(1475,1076461478293659814),(1476,873787398823288983),(1477,7379260641565823656021),(1478,968380583385489559),(1479,109963243364404),(1480,999917329072120009),(1481,1878059873988993079),(1482,1711436585126027349),(1483,15503843531),(1484,88521290481813),(1485,1013431976378949785),(1486,123709890928812),(1487,819742003801809045),(1488,9187415407944057520296),(1490,38387859294705713016143897),(1491,1121528813467656393),(1492,8892235967670164725913),(1493,12618117935304666701894),(1494,1085494517682479270),(1495,264946674347497482404600463388),(1496,117659019386966),(1497,1040435979876753583),(1498,9408961000904961990831),(1499,1148554810352115913),(1500,100065759666233),(1501,1121513418693992617),(1502,1121518367436087494),(1503,8892402629995650212009),(1504,1040449724778561682),(1505,1013427025690697876),(1506,1071983718397567134),(1507,1878069771338784859),(1508,72544072401402752723656840),(1509,8523395679380267319446),(1510,1040435979809628329),(1511,132507192058014),(1512,108864806084683),(1513,140202699579566),(1514,1148536114761744543),(1515,954873082366861401),(1516,1071983719337238694),(1517,8523395679932774727833),(1518,102766738411480520912969796),(1519,9445818463005818986669),(1520,123159530414173),(1521,1711491017931202668),(1522,1008923978503487577),(1523,4686036004055584063548),(1524,6937178365188342412731275467743314),(1525,1135039062929375356),(1526,1139547611097014425),(1527,139654083887225),(1528,109961364250648),(1530,1053968770869780564),(1532,12618536833298038194270),(1533,127007419056286),(1534,140201558532279),(1535,990912328102305951),(1537,8634031099576356520025),(1538,139654084493438),(1539,136351657132089),(1540,549711876443434446675173130396),(1541,846776247090618516),(1542,963883583378350277),(1543,113812272791734),(1544,1720503715952058430),(1545,940911205944674543591455359102),(1546,623983744111104465563098087591),(1547,9187469458837174010003),(1548,918837140468826260),(1549,9298167937122211668057),(1550,14057319787661210853429),(1551,15503974607),(1552,824258248618221716),(1555,824258248953856148),(1556,1135024768069632083),(1557,11585118262331840045098),(1558,208922913775708),(1559,1121523313560445097),(1560,9150593983434902667353),(1561,927842140230459543),(1562,1720498217320177774),(1563,1720514710666395758),(1564,75263048758444140826796198),(1565,131407344656581),(1566,114856217842503288603115616),(1567,1966183),(1568,1966310),(1569,138553901154425),(1570,779216205366214819),(1571,9372026982013385425094),(1572,74960116246193741512245396),(1573,106663500767381),(1574,9298167937128117018710),(1575,8264825944947636494359),(1576,846777347407716521),(1577,9298167936026860560442),(1578,1720503715952058462),(1579,1013430876733087897),(1580,102266662002749),(1581,1711470125062791260),(1584,1891614110291845214),(1585,9298212978621948969053),(1586,15704498285),(1587,9445818463006825767088),(1588,100066833408057),(1589,15503597743),(1590,1008922878186299481),(1591,954862088324022309),(1592,1008922874965074009),(1593,846777347407683732),(1594,138554169589859),(1595,1720503709039648862),(1596,963880281621340245),(1597,138554572865660),(1598,8265096208206829166646),(1599,138549740404809),(1601,123710025195694),(1602,9372026984762365960366),(1603,139650191056955),(1604,14315177848892333588552),(1605,1085494517615059102),(1606,1860040527677186101),(1607,8301940156211544694937),(1608,1878139598783906004),(1609,968380583385440407),(1610,130857387548867),(1611,1711466822836781115),(1612,1711496516295360637),(1614,208923316428892),(1615,6896573926458951659654898766200886),(1616,1966201),(1617,6288126397753543026389018359554098),(1618,1076488967493869762),(1619,127007217705118),(1620,129208119845033),(1621,12214296627),(1622,99517682000020),(1624,7158165462447820128407),(1625,1121520016971964612),(1626,139651399532657),(1627,9187559539075186106551),(1628,140754200207513),(1629,29622077177831479294066738),(1630,1121513418693976233),(1631,139651399876734),(1632,1376369),(1633,1638503),(1634,1884360),(1635,31133234452349765762490418),(1636,1144037463138140328),(1637,136903627448473),(1638,116556621946973),(1639,83566709366837),(1640,136905372737720),(1641,140204444623032),(1642,130857387516099),(1644,1693453525650972760),(1645,128656283213930),(1646,15436677241),(1647,69822882466592219106410649),(1648,16644964552),(1649,1860045475479511093),(1650,264947581410851137838417109017),(1651,1860088912765796434),(1652,14020363264514386042965),(1653,126458870571104),(1654,15827702779844263198742),(1655,623992510225384346258731614316),(1657,93697359109585585767333926),(1658,117661972242521),(1659,76473450434700800018784457),(1660,56221766037640847205056604),(1661,127005942538409),(1662,6789226077374068842632),(1663,56497301542742076772539275214978719764),(1664,12618009845614806229017),(1666,13909390018814799421462),(1668,5131984484808465919627919753658520),(1670,1720477324451766382),(1672,923336890731659413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457642,get4 s2457642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208a291c2eb12e5 0xe3a2ddc83309ba 0x1bdc05645db801a 0x194e40386198f1e) (w 0x137432086cf94c6 0x208c412826300fa 0x11bc3cd87ef0f72 0x209c419849308aa)) (q (w 0x123406584c51062 0x13fc60446dd808e 0x256c64585ff0c82 0x1b400786c7029e) (w 0x25d44f9838500ca 0x4dc24986290502 0x17fe24680cb0dba 0x1bbe37b80710fdd))) (q (q (w 0x15dc65f8d0d0f1e 0x81c30685c70c82 0x2c44182802506fa 0x25ec1c7817307ee) (w 0x18a4140825b001a 0x194291800e86fb 0x20941fd83f706fa 0x1594300834e86fb)) (q (w 0x1e6c21a8a6e8a47 0x13743c787310fde 0x15dc4198823125a 0x188c32085230616) (w 0xdf43148b1b0502 0x1b7409b84930bfe 0x124c412848d0196 0x131441886dd026e)))) (q (q (q (w 0x27b21bec48d0196 0x18e430e84930d02 0xdf44ff8831104e 0x123402380cb098a) (w 0xc2c4e9856a8197 0x1cc41248a6f02e6 0x1f44ab878f0dee 0x20cc411880709ba)) (q (w 0x32f400d837d8f36 0x109c4d1827f1032 0x264c413844b11d2 0x112e02380cb04fe) (w 0x112c1efc3df1061 0x32c13f8993104e 0x200a225c7ef008e 0x11bc66644c598fa))) (q (q (w 0x148e06588e90896 0x18f4631893f1931 0x1314109852302b6 0x264c1b5864118a6) (w 0x112c237804704fe 0x264c41880cb11d2 0x20c20adc0cb04fe 0x2f84065827f1326)) (q (w 0x32c474815b08aa 0x2c3b440cb808e 0x1d6c36d818b1962 0x56e13a87711412) (w 0x11639680451409 0x322c0c5812d0eb5 0x3052225c275008a 0x28140058363004a))))) (q (q (q (q (w 0x2e5c22582550316 0x3ec67d848b0c7a 0x9d44c9836b0c82 0x112e023848d0196) (w 0x105c27f84fd04a9 0x241c67d844b02b6 0x264c1b5864119a6 0x56e02380cb04ea)) (q (w 0x105e63187531931 0x1d5c496878907dd 0x220442b88a11852 0xbbc2b285c7082e) (w 0x13431e8353001e 0xb74396848b09de 0x6340c582c11412 0x9d424682550db6))) (q (q (w 0x25ac1b58641084e 0x105e4838463189a 0x9d411885090e59 0x112e4b5890708c6) (w 0x105c0c6812905b9 0x112c05b82550db6 0xdac3208275120e 0x334c023815b118e)) (q (w 0x2de06582751326 0x3a0adc8c70195 0x9542f2818b192a 0x115435f809d11aa) (w 0x2dc0ad873d120e 0x20c204ec0cb04ea 0x2094413818d8926 0x32c13a8993008e)))) (q (q (q (w 0x49c5ff86da882f 0x20ac4648830824f 0x112e61a878d0eaa 0x15940c582ef001d) (w 0x115422542ef8ace 0xd4c17785c7197e 0x27420b863d024e 0x247422a815b0e7a)) (q (w 0x334c4c980b70d7e 0x1234065890704ea 0x8ac4d8409d808e 0xf64418879b0fde) (w 0x32e48e8a8e816f 0x260c5a34127918e 0x1d0c48688e514c6 0x90a0adc09d0e8a))) (q (q (w 0x8ae10d8a63016e 0x1fbc1be828d055d 0x192c32380ed06e6 0x144c115878d121a) (w 0x32c10d815b0a2a 0x49c411891d0036 0x109c31286bf08aa 0x27466989930c52)) (q (w 0x264c66988311066 0x18a422a8cd30b76 0x3182065c047104e 0x209439881278c82) (w 0x209c4198bf9016e 0x2de11b84010436 0x1d6c36d81510089 0xa7c160822d1432)))))) (q (q (q (q (q (w 0x1d14486864b125a 0x942022c74311ca 0xd20a8c18b16ce 0x16d4157415b975a) (w 0x216323864b010a 0x4e40f287810f1e 0x20cc41080450a2a 0x20c410d879b0fde)) (q (w 0x18a421380cb016e 0x11c04e8cd31326 0x1cba022c047104e 0x208435c82f916a6) (w 0x30b4059830b103e 0x32c022896b104e 0x11c04e8629084e 0x145407589a0816f))) (q (q (w 0x24b40f588210d9a 0x23943a48add132e 0x1e043bd87850e4e 0x11441380a3016e) (w 0x27431484270196 0x2de6698833008e 0x251c3a283390d71 0x1d5c503872311d6)) (q (w 0x2dc4408857108a 0x274023804512d6 0x264c0658629084e 0x1d844bf8a04808b) (w 0x298c36d8a190eb6 0x13432e82c10486 0x1c141f583f107a6 0x3ae17c881e816f)))) (q (q (q (w 0x1343c6890b045d 0x117c07583f1016e 0x264c0658831084e 0x114411809d0c52) (w 0x1e0450a8084808b 0x23ac39388e50e8a 0x109c10d80450e46 0x27431489931062)) (q (w 0x11c4138cd31066 0x155a022c0cb1042 0x209a042c04d132a 0x334c02380450b76) (w 0x14e42d48084816f 0x207c41582f9130e 0x1e043a787270f36 0x1c1422f8821185a))) (q (q (w 0x18f404e80cb0c52 0x2164c98831016e 0x209c042868f1065 0x1160238cd3008a) (w 0x2163bd88e514c5 0x2de022827f151d 0xf0409789c7182d 0x277419188dd0d8e)) (q (w 0x2c6c14080471386 0x191432b8441016e 0x32e022827f04ea 0x10d41cb8a3114dd) (w 0x1cc43a4879b1046 0x298a09cc7810f0a 0x84267422b968e 0x2d1c2bb807085df))))) (q (q (q (q (w 0x20ac2ef856702e6 0x260c115878f0dee 0xa0412d809d0272 0x110405b846b1636) (w 0x32c18c827f0c8a 0x1fbc32b804504ea 0xcea065c04504ea 0x32c2ac84d309ba)) (q (w 0x195c22080b70632 0x1914022827f04ea 0x1dfc31c8782816f 0x340418586470166) (w 0x1cc421a864514de 0x32e3a2890d0e8e 0x243430485a31455 0x2bd4289872f075e))) (q (q (w 0x178c03e80cb104a 0x20cc3f786390cde 0x11413a809d086a 0x18dc3d440cb816e) (w 0x2dc3d8809d1306 0x184209cc0450502 0xebc2b5842503de 0x1d2420585130616)) (q (w 0x4e43c087850e62 0x178c3d1842707b2 0x1ec431c866f13fe 0xa0413f809d0196) (w 0x2082065c0b7008a 0x2404412881f13f2 0x1e04393882311fe 0x27fc213866f0c72)))) (q (q (q (w 0x4e431b8c2c8273 0x2dc419809d0196 0xf2c01282068197 0x10941a187b70273) (w 0x18ec60788bb005e 0x27fc2f1866b12be 0x9fc13a80470cde 0x32c2698833008a)) (q (w 0x2de0238827016e 0x1532065c4670dad 0x1b2439c403b8076 0xec02d821d03df) (w 0xdd4350868d0d76 0x191c1f581cd01e2 0x243447583d31592 0x1bdc3c7892c8077))) (q (q (w 0x2f3a02dc80d00e2 0x3c6571892b011e 0x87641c858310e1 0x11404e827508fd) (w 0x8ae3538658813b 0x307c5fd812f0841 0x106c0978bfa8633 0x31ac2f3837e8673)) (q (w 0x322c00743538412 0x10921b9c08f0116 0x71209cc7b70272 0x3021bec92700da) (w 0x29aa043c061010e 0x11bc5a2437f9a0a 0xfc631d881a8797 0x30220bc27f0089))))))) (q (q (q (q (q (q (w 0x2382220c0690286 0x13944f0444b8cf6 0xf4c477447f95f2 0x73c0d244c5891e) (w 0x12ac2d5864689df 0x14262d78a2a89fb 0xf32291c93d13f5 0x9d448e43cd94f2)) (q (w 0x148e29189bc8b77 0x1e722ffc275045d 0x2c9c3ed468185f2 0xf4448a89be8d1f) (w 0x1a9e10d882102c6 0x1972363c4330a29 0x1e3a366c65903d6 0x298c64387ef020a))) (q (q (w 0x41640388330c2e 0x207c29b892b1051 0x177c65046d78b0e 0x20ac29b88290dae) (w 0xa3c1cb46d78a72 0xc5c3a4838b1416 0x24b4369870d0f22 0x137c11e86c9000e)) (q (w 0x24bc3f7826700fe 0x162441687b90bbe 0x1884205840d0b02 0x1b5c41184dd0866) (w 0x14f42c388291056 0x185429b85390a76 0x20cc41386930e62 0x12ec01a4007905e)))) (q (q (q (w 0x2082147c2d305aa 0xf641e9882308a6 0x12ee31c8824872f 0x15ec41446d39066) (w 0x123459f836e8daf 0xf6418e8b6f001e 0x178c15488230aca 0x160440f882d01e2)) (q (w 0x14e44e285870b52 0x20c4403882b0426 0x18bc31d8637104a 0x1fbc1328bb90c72) (w 0x1b7625b8b228db7 0x134c01a81410a59 0xf24259888b0642 0x33bc1e8847314ae))) (q (q (w 0x20ac2d486dd1042 0x15dc59388250c7a 0x191441987ef100e 0x12ce078882316be) (w 0x1c7c11e872115f1 0x190441283d9164e 0x6ac41987ef0966 0x3c4411825b002e)) (q (w 0x13944a48af68967 0x2cc41285770616 0x14e4415863d0c7e 0x2be236ec8330c2a) (w 0x209437ccaf711b6 0x8e411d88070c82 0x208c36e84b30426 0x160440f882d01e2))))) (q (q (q (q (w 0x2ee44e2861f0b0e 0x20cc3f78265114e 0xf4c5b744b38db6 0x30440bc88268c3f) (w 0x222c3c784d309b2 0xe6c41083d30e3a 0x20ac29c8b271046 0x18d440382130c62)) (q (w 0x12cc41886350aee 0x1fbc13288a71772 0x99641286db1066 0x207a1cdc469095d) (w 0x18cc13286db8b0e 0x994259883084cb 0x12ce104842484cb 0x90a36ec00b0cd1))) (q (q (w 0x159c2e38d0d161e 0x3c154817f1066 0xc8401a8141010e 0x2d7c52b8017063a) (w 0x16242b887b91052 0x10cc3cd881f104e 0x1884213843b086e 0x1db453588210f1a)) (q (w 0x177c293408784ca 0xb0c2ad8829020a 0x298c445878f0dee 0xf6413287ef100e) (w 0x1f52082c4e50cae 0x1ee439c8b3b0416 0x207c41385890a72 0x1e6c41084370866)))) (q (q (q (w 0x1a4c52f8a6b0c42 0x10de13287ef0e62 0x85c34483591515 0x149c39c455b842a) (w 0x1b342ea86b10ab6 0x1e3c57b8a13161e 0xa3431f882b086e 0x1cdc3f784e5020a)) (q (w 0x20aa082c3d9010e 0x18ec31b88071726 0x1fbc1ec81051066 0x2afc0434105810e) (w 0x201c109863d1056 0x1fbc08288250c82 0x1ddc20380ac810f 0x1b3a203c8e50de6))) (q (q (w 0x1dac31084050806 0x20cc4038087080e 0x41441286390c82 0x194a043c2650fde) (w 0x18f44948c1100e6 0x1e6c412882701e2 0x1fbc22383d3087e 0x109c043882304ca)) (q (w 0x23744ad8338820b 0x100e2b888290676 0x161c40f81051042 0x21c41182650c42) (w 0x3042082ca5d051a 0xe5c49588250c7a 0x207c2b386d6872f 0x5cc039841f072e)))))) (q (q (q (q (q (w 0xb0c05685c709a6 0x23943798a170eee 0x195c52e81050ed6 0x21c41182650fde) (w 0x19cc27a866a820b 0x10162f1892a872f 0x20cc2c3881f138a 0x4160438823020a)) (q (w 0xcec46e8c1f0671 0x208441185711052 0x209404386db07a6 0x41608288070c82) (w 0x2f0219dc6cd0761 0x107c045808f1916 0xce2045c95b083a 0x271446e89dd075a))) (q (q (w 0x207c18182ff06ce 0x209c22883f70b0e 0x208c246836f0926 0x1644322847d010e) (w 0xeb6201882286cf 0xd427b8449104d 0x1e6c5af895b0116 0x15ec22787b91052)) (q (w 0x208c1d6881f0b1e 0x3c44e2408b884e 0x110c223881f0f36 0x1a4c310808b1042) (w 0x9941b389830f02 0x20a2045c0871046 0x21c411857113ae 0xb0a045c08b1056)))) (q (q (q (w 0x22c36d436792a6 0x1dac37983668117 0x18d4403862f04ca 0xd9e3f7808b1062) (w 0x298c2698b09083d 0x2f0437b80950f1e 0xd40b9817f0586 0x2d7c4ad85670aca)) (q (w 0x1fbc1b3858f0f72 0x201c043882304ca 0x20c431788330c6a 0x109c48140958116) (w 0x1cc39c8621000e 0x1e3437b8693015a 0x179445980350f1e 0x187404a85c70bce))) (q (q (w 0x414043882304ca 0x201c109862f1066 0x1fbc04588310c6a 0x304429f8a92800f) (w 0x41400380959052 0x20cc2bb86311056 0x18d440382130c5e 0x1e3f7808b1062)) (q (w 0x171c2b4817311b1 0x2541b3c92b0646 0x20cc1098007103e 0x18bc41588070aee) (w 0x22c41886310c6a 0x21c41182650fde 0xd9c36d4007820a 0x20ac08284a91052))))) (q (q (q (q (w 0x20cc40382130c7a 0x209431c86410aee 0x9940438823000e 0x9a003cca10fde) (w 0xfdc1fd830300da 0x22e1398aaa810f 0x25640682130fe9 0x140c1918ab90069)) (q (w 0x16143c941058a02 0xeb64978a7684cb 0x195c54081f914c5 0x2dd420386b483f3) (w 0x11ea1d8c7d10fa6 0x100e298852f0792 0x1caa203c47511a1 0x161c4234437830a))) (q (q (w 0x113e0b9872a8893 0x17da23dc3610165 0x21ca254c5670c4e 0x140e44f886508fe) (w 0x210a293c17f02a9 0x2f5c3d68855088a 0x156e0f183230a5f 0x5b22bdcc1f17f5)) (q (w 0xc6420e416d83ba 0x109c2ad81e30633 0x163e6388c308ab7 0x32142fb83a90839) (w 0x13041fd43a994ce 0x48429645e780da 0x1eb421c88428c4f 0x1072329c71510ca)))) (q (q (q (w 0x13cc344c4210672 0x1b5e19486cf883a 0x6240dd85f103fd 0x10ec4314189806a) (w 0xbfc1a441bb8f56 0x13bc62241ff863a 0xd842d0434982ca 0x1b8c51543618c7a)) (q (w 0x24cc1f644ef8926 0x2e544988abc8be3 0x10bc0578ad28dc7 0x18e031800e815f) (w 0x2b32217c4d91395 0x27344c247138e92 0x21240e488e713ca 0x1c5641a884b109a))) (q (q (w 0x1f543f788bd0f35 0x27ec42047359046 0x221c291883c8e7b 0x8761e9821c8a47) (w 0x7c40fe8c390ad5 0x2ca4096816b05ba 0x25ac3948bcd030a 0xcc16e412d808a)) (q (w 0x197c52a41fd8062 0x1e043bd86f711ca 0x196c4a68c9685bb 0x1ca6238867e8cb7) (w 0x1d3613c86250c52 0x1d4e091812104b1 0x33ea12bc27704ad 0x33b438f475784e2)))))))) (q (q (q (q (q (q (q (w 0xe9c09780348ed3 0xfdc4f7848a874f 0x13e427d80348ee3 0x19541e388de89f3) (w 0x130e33c84c3153a 0x71a1e6c3cd0839 0x26dc4d841c780ce 0x28da27dc07d04c6)) (q (w 0x1a043cf477f897e 0x1a741d586888d03 0x263a3c1c45f0646 0x202c42487f317ea) (w 0x1eb613f822e8f13 0x1faa049c093001d 0x20ca3dfc81d041a 0x22b440341f983f2))) (q (q (w 0x2036025800e9017 0x2bcc29c80111029 0x58e0b184c48023 0x208c403820d0d4d) (w 0x96c00887d50f72 0x117c59081f88023 0x21620fcc69f0c46 0x1efc3d887cf02c6)) (q (w 0x4443b87eb1106 0x18d4319862f03f2 0x117c312825b0c62 0x4633a869f0c46) (w 0x9d40b1c5771015 0x18bc22f81c90022 0x96c31886350c66 0x4633a86230c4a)))) (q (q (q (w 0x7e602389a312cd 0x58a262c011151d 0x18d431784c51642 0x19d4312825b0c62) (w 0x22a20b1c6330392 0x20ac4108825081e 0x222a207cb75104e 0x1f7c3e98af309b2)) (q (w 0x2092207c40f0fba 0x1fbc207882107a6 0x14e42478cba881f 0x1ea43d2868107a6) (w 0x20cc207879f0f46 0x188c2138b2116ea 0x18d4319862f151e 0x58c22d80110c62))) (q (q (w 0x259a0b1c6750c46 0x440b189a3013a 0x3322008c6750c5e 0x4423a828117da) (w 0x188c31286350c5e 0x18bc3e240118cea 0x44233846b0c6a 0x33920b1c6750c46)) (q (w 0x1ec4402840f87b2 0x21dc4348895103a 0x131631886350c5e 0x201c1ec84fb0e01) (w 0x208c41987b90fde 0x18d40b18275104a 0x11bc23584270c4a 0x4422a84671502))))) (q (q (q (q (w 0x18cc31786750c46 0x13ee29c8b2682c7 0x1bdc4d78ca30eca 0x15dc5318b750f1e) (w 0x1fda353ca811046 0x208c35387fd09f6 0x268c5ba8577098a 0x11bc54081631642)) (q (w 0x109c008845508ce 0x18c4312862304b6 0x19d431786330c6a 0x4bc5cf83fc8023) (w 0x58e20e84211a12 0x1a0441c88a90fad 0x13161f583e505f2 0x209a27dc357175d))) (q (q (w 0x19d6418882119d2 0x27ea353c01112b9 0x5fc4674701891e 0x1efe66787d48ecb) (w 0x123c4548bf10e79 0x2ff4195899c8e7b 0x1f543a588248f8b 0x1e6a3a5c8210f36)) (q (w 0x1f3e41088270d06 0x1e6c40f84450e95 0x9a43dc47d39042 0xfaa3eec79b0faa) (w 0x1a064fe86830d02 0x329a341c43d198d 0xe942fb8ca5005e 0xe9466a8362874b)))) (q (q (q (w 0xe964d1896886c7 0x1c420efc1df100d 0x218a2fbc99f0426 0x1572388c8370b06) (w 0x18e405e855d882e 0xcb462347fd8c66 0x116c07d848b172e 0x1ff428f84710a4a)) (q (w 0x18e432086330016 0x2f447489a3082e 0xd7c1b1400b84fe 0x3ec245435f8c72) (w 0x6c5c0800f06be 0x18cc28f84710a4a 0x23a44d184170c82 0x268c33f827f017a))) (q (q (w 0x18cc31c80bd082e 0x325c403400b8016 0x206c1eb87e886bf 0x30121b1cc7510ae) (w 0x196c40343d795ae 0x23fc3e4451f8aee 0x18e4292c67f105a 0x2b5c28f465b8c66)) (q (w 0x1d3441985a51062 0x18e4320863312ba 0xf44673474d8016 0x20ac29c88211046) (w 0x1ff64188c990ef6 0x1ff441cc47111a1 0x18cc005874d0c82 0x1fbc66781de8ffb)))))) (q (q (q (q (q (w 0x77e3ea85771042 0x176c423c1d502dd 0x9e40c2873f12fa 0x19043fe801b03be) (w 0x77e00580bd0c72 0x1cfe39f884712f9 0x1bdc3f78cf30fa9 0x234c4188c990f02)) (q (w 0x2dd43a6863302e6 0x2c0ef88c70aee 0x1ff631c8641017a 0x1f5441084a30dbd) (w 0x32643c08727104e 0x1d3431988d31062 0x2f3a005c00b03be 0x2c34e8bd909fe))) (q (q (w 0x1d3405e81df0ffa 0x21ec14888b28017 0xf44577881110fa 0x267c525871116e2) (w 0x172c44941df8bee 0x14e44478c6310a2 0x301463d85a503be 0xa461418cfa83bf)) (q (w 0x77a2e5c7831255 0x1904319867f0d86 0xa0c4d681df8c72 0x245c33f45f78016) (w 0x18cc31c85f70c4a 0xd8a2fbc00b0506 0x34343c6890d1932 0x23c580436386ba)))) (q (q (q (w 0xa441b186c388c6 0x17dc1988417179e 0x18e432086330b8e 0x208a148c00b017a) (w 0x209c648878d125a 0x18e41aec35d0aee 0x190431981df082e 0x2f400586c30506)) (q (w 0xd8e0058283135a 0xd722fbc2831359 0x77c20b863312b6 0x19041b180350bee) (w 0x2f400582830c72 0x2f41488b13125e 0x2e0058283144e 0x143c0a78c830915))) (q (q (w 0x53e0658cb30962 0x1fac57983b10fb5 0x13462d811f0ef6 0x2c4406f83fd091a) (w 0xc9c50786410b46 0x18e401a8c1f172e 0x77e60686dc81bf 0x67406f8031065a)) (q (w 0x19fc12d85670aca 0xf2c31c814f1062 0x18a413c863311d2 0x165a06fc00b0c46) (w 0x18e402984eb0962 0x18a413c88e90796 0x53c58980de829f 0xf0433f40df8016))))) (q (q (q (q (w 0x15ac0cf834f077e 0xb6409942918642 0x312c0a486410912 0x18e41fb83fd0ec6) (w 0x1e020a4c00f01ba 0x2072196c5770dde 0x30f464b87ed00b6 0x168c3208577065a)) (q (w 0x19fc0a4833d0c1a 0x18e431186331062 0x12c4278877080b7 0xc7400780dd00b6) (w 0x15940b9817f033a 0xa4401a85cb0ace 0xf2c31c80df1626 0x96c31988e90c46))) (q (q (w 0x16e005862904f2 0x1e3c37582230fa9 0x304c0ab89a501bf 0x30341a082dd034a) (w 0x15dc5ba818303e6 0x321427884eb0af6 0x122c32084d3183e 0x19ec026850f1876)) (q (w 0x18e40658cb30962 0x96c31988e90796 0x2c311862904f2 0x37a065c05b0b8e) (w 0x6940ab8c3716ea 0xfec1a0804d0c82 0x122406fc63907ee 0x9e42e3825b11d2)))) (q (q (q (w 0x18e4314867f0c06 0x2c02d86230c66 0x12dc4bb80268447 0x30ec18183410692) (w 0x20ca148c0090cd2 0x1e0403986f7135e 0x12341fa8c5b0096 0x3c0a480dd01be)) (q (w 0x15a411186410522 0x20c42e3825b11d2 0x180c5e782790796 0x19fc30081ff0f06) (w 0x18cc31c86290196 0x12e005805b0c46 0x12c0cf8563069d 0x18a4065867f0c02))) (q (q (w 0x16c31186330c72 0xfec28787708097 0x19041968c5a81bb 0x5cc31c80dd091a) (w 0x220c21a840881bb 0x19643d88869100a 0x1fb206fc77b11ca 0x2dd441988d9048e)) (q (w 0x134c06f86410aee 0x37631c817301ba 0x3742b481df071d 0x19fc2f2804b029e) (w 0x18cc31c80cb1062 0x9e412d88e90796 0x171c00586230c52 0x26e459b404b80b6))))))) (q (q (q (q (q (q (w 0x209c411807d132e 0x119c3ea88330f36 0x16e3f784550c72 0x284a065c7bf0fdd) (w 0x2cdc35186f70f1e 0x208c26e807d0812 0x20cc415879b104e 0x109c065805b0fde)) (q (w 0x18cc22a84671062 0x5cc0c287d50c72 0x16e025800b0796 0x20b206ec2790e7d) (w 0x190428f40df8b06 0x52631c85670b8e 0x5220a7cbcf0ad5 0x374419883118ca))) (q (q (w 0x18cc31c805b0bb6 0x12c235801b08aa 0x119c2ae800b0796 0x2c31986390096) (w 0x16e33f89008097 0x220a06ec04b1881 0x234406e414995e2 0x21e20cfc00b08ce)) (q (w 0x1ac06441498292 0x16e00e805a8193 0xb6a0efc1311175 0x2812111cbc10836) (w 0x231c3ad87610316 0x4c4446424784ea 0x118c455832b1576 0x4c43b082228263)))) (q (q (q (w 0x9ec2318abb1156 0x88e19486888263 0x22fa148cccb12d1 0x124c21742dd9372) (w 0xd260358c20865b 0x3b607680f50d8d 0xd7601a85ef16b5 0x10b41e8895514d5)) (q (w 0xf44216891a86c7 0xec6436884e871f 0x1f343de8b950f81 0x106e27288228813) (w 0x1e6c3dc82630fdd 0x10be49887ce84c7 0x122618f84610845 0x28225bc36f1049))) (q (q (w 0x2404d40a18012 0x2600480e08137 0x3a02fc05f001d 0x25c007406180c2) (w 0x36e06d800e812f 0x3a06bc0d7001d 0x105c04e400f80ca 0x27625f8cf680cb)) (q (w 0x151a070c9231145 0x8dc161451f8426 0x151e1f28cfe8587 0x39a096cbbb0259) (w 0x2b3c1c440e789ba 0xcd419b83ea8713 0x24c06b880c866b 0xc41118b8c81af))))) (q (q (q (q (w 0xc8c22c86ce8447 0x23ac01d8abc866f 0x138c08785148077 0xd8c1ba864689c7) (w 0x29ac3b6890d0956 0x12b402a88f486c7 0xf342908b7e80ab 0x6447f89c30646)) (q (w 0x14221bac45f11d2 0x12b626a8499019a 0x332c47480cb00dd 0x2802037c4550022) (w 0x2c82290c4d50d36 0x15441f4455d8cde 0x154622e88aa87d3 0x10722cbc3810609))) (q (q (w 0x19aa2edc4510656 0x13a459645ef89f2 0x19a604889048bef 0xdca34dcbcf0c19) (w 0x15ea1b9c3290656 0x23e210841d011e 0xea334c2770cd1 0x26e44ab46a38932)) (q (w 0x11613a80448d87 0x1b3e3058a590bf1 0x293a184c3090a55 0x190440346dd8866) (w 0x1bbe24f8a448dbf 0x1b2a39fcb9d1629 0x43402086a10526 0x3b43638739090a)))) (q (q (q (w 0x1cdc21983d9081a 0x251c3a4864b039a 0x1db43b58773121a 0x312020c4d50926) (w 0x20644b340c580c2 0x1b2e31d880681db 0x14e4928ccb00a5 0x8c1e383810f65)) (q (w 0x1d6e13989108e9b 0x2e423b0c4f716c5 0x9f4064477189e6 0x19ec233862a8193) (w 0x13bc2ca8b6e8f07 0x1f6a3dfc49307b2 0x193443182a5008e 0x2f7439387810b06))) (q (q (w 0x109c24c8c6505f2 0x18e442d8471106e 0x201c22d84671092 0x18dc22d8ab10c76) (w 0x1f042b9885e8f83 0x1f0622d8471106e 0x1ed23e6c19312c9 0x201c5ba82131032)) (q (w 0x28f44d187d08fdb 0x1e5c3fb87f30f6a 0x268c3a547b59006 0x28fc3dd47f78022) (w 0x96c3da87f70f26 0x1fb438f86250e42 0xb8421386390f9a 0x14fc00888070cae)))))) (q (q (q (q (q (w 0x96c13a874a8e3f 0x1ed633886248e43 0x1f363d180571095 0x18e438f87210f69) (w 0x11c423a84270ce2 0x443e0845b08ce 0x19ac28e82088e3f 0x147633885e30bde)) (q (w 0x147441f871f1052 0x193228ec63708e2 0x1c9c4d187810a82 0x319417c8bdd12d2) (w 0x21c424c86451082 0x18bc44c454190a6 0x19c431c851d0a82 0x116c2338471084e))) (q (q (w 0x9e463f451d8c6e 0xc2c51245418c4a 0x31d430d87690df6 0x84c03e862504b6) (w 0x21143d785411006 0x11d421386710c5e 0x116c23382e108e2 0x201c3e086370cae)) (q (w 0x15043178bea8a83 0x150628e85fb08e2 0x14742fd84710749 0x96c3e9451d8ce2) (w 0x189430dc6450c72 0x119c23884750ce2 0x147631d851d0a82 0x218a2a0ca5b109d)))) (q (q (q (w 0x84c59a46fb97d2 0x221c3ff86fb0a6e 0x1bec0d08b688df7 0x119c170847108ea) (w 0x116c31d88070cae 0x1bee31b89b48343 0xbe4109871f9976 0x20f442787fb0762)) (q (w 0x201c32b82e10c72 0x18ec0d08cc30022 0x109c22d846708e2 0xb862ae8b6a8343) (w 0xf541e185e90849 0xd4338847105c2 0x14740d082d305aa 0x186c3178c7a8343))) (q (q (w 0x18ec233847108ea 0x1f4a170c6710c4a 0x119c23884750c72 0x334c12d80110c76) (w 0x19c41d242e185c2 0x684170804708e2 0x16bc64b404793b6 0x116c47489688343)) (q (w 0x18a43448cb685c3 0x108427984f7173e 0xa4448f845b16fe 0x228457e87ea874b) (w 0x243464b88308763 0x201c1d889a50f1a 0x6940f881ed053a 0x32a40c180cb0b4a))))) (q (q (q (q (w 0x134c5708969126a 0x312c4658719032a 0x9468882bf169e 0xe9417583050046) (w 0xe1448f804d0a1e 0xa4400d845b008e 0x60e17089010cee 0x2ef437686d907f9)) (q (w 0x146c25e84c11196 0x116c17089010306 0xd4c09c41838522 0x2bd405286c6832b) (w 0x1832052c44d09aa 0x147a0f6c1f51706 0x250c474879b04c6 0x209c320880708ce))) (q (q (w 0x1e6a0f8c7ef09ba 0xb8612d82810a3e 0x1f41858b250491 0x11d440f879b1422) (w 0xf44170862908e2 0x201c3f781f11042 0x1bdc26e88270c82 0x11c43e441f18e62)) (q (w 0x209c41681f1120e 0x18f456b41f189ba 0x119c4838d0d0493 0x16cc35682011042) (w 0x201c0f887810f1e 0x209c31988310c82 0x20b426e84e709d2 0x4dc0f8c8231066)))) (q (q (q (w 0x208c419812709ba 0x234431f89a4824f 0x18d441880e7104e 0x49c41284e514c6) (w 0x1e3c41188330436 0x18f462a40e78fde 0xc4421c8a6e824f 0x18e40938832826f)) (q (w 0x5d416186de824f 0x250c65e82630f72 0x8dc093878f0dee 0x49e05e88290c72) (w 0x11ac09389070fdd 0x18042b54127817a 0x2374191834f049a 0x174000897082eb))) (q (q (w 0x135426e86d28403 0xb0e14f85fe849b 0xb0a170c21d07d9 0x12b43d342c3809a) (w 0x6360c688248623 0x191c26c87130f09 0x172441443a58926 0x25a21d8c82d1056)) (q (w 0x4144ee43d586ea 0x24ac14189688873 0x32d226ec5c70762 0x2b5c2e3892b0c5e) (w 0x20ca273c3b1105a 0x165c1fe451d95ae 0x171c28b892b13e6 0x25ba28fc4550762))))))))) (q (q (q (q (q (q (q (q (w 0x20b428f8c4b02fe 0x171c28b85671256 0x198c465451f8762 0x147e480851d0a3e) (w 0x9fc26e83d50761 0x171c1d6828487ab 0xeb626e83d50762 0x20c22b5c1050d39)) (q (w 0x165e39387810c8e 0x230c410821d0d01 0xeb42b581f70b2e 0x13741d885c70b4a) (w 0x139c31c851f06d6 0x8761ea851d008e 0x16942cb82e11041 0x13431c862f06d6))) (q (q (w 0x18bc31d80fb101a 0x159c4848b3907ae 0x145c231845b084e 0x171c2b284191256) (w 0x1f32170c3b1043a 0x230c08f88210e7a 0x94c2cb80cb1062 0x19942d2836b0faa)) (q (w 0xf5c312862f0c76 0x87448482e10cb6 0x1064231845b1256 0x18a41d885c70aca) (w 0xe44205421d843a 0x1e0410b82150e62 0x135451587bf09de 0x219c4f18848842b)))) (q (q (q (w 0x18bc28e4217906e 0xa3c5e642e19062 0xf562148214875b 0x8521ebc20b0f7d) (w 0xf54410421587b2 0xa3c61743d587b2 0x20ac1ea87ee851f 0xccc2ac8779104a)) (q (w 0xa3c31c82e1104e 0x24741d8895d14ee 0x13541eb43d592ba 0x1ea43d187950b4e) (w 0x209410a882a87af 0x15641eb84350ef2 0x18e441688270666 0x29dc1ea827f0506))) (q (q (w 0x1fbc1d8895d05c2 0x29dc4ae83b1051e 0x208a10acad71066 0x147210ac215043a) (w 0x2f2210ac215008e 0x7ce497897d03e6 0x1ee03d80771161 0x876019802f0a15)) (q (w 0x1eca170c4e51049 0x2af21d8c3c7097a 0xd82161cac90586 0xd321eac207004a) (w 0x3e435c434d8616 0x281c21482f30a26 0x2464394890681f3 0x106e20d882487af))))) (q (q (q (q (w 0x7c605e81f117f1 0x1e3226ec94d1729 0x1cc40f844e78a9a 0x20cc3208d0d0f1e) (w 0x16bc2c2840883e3 0x1962204c78d121a 0xb845fc441b8836 0x102420d42e19046)) (q (w 0xf5c419883103e2 0x1026435896b06ea 0x11c4073873105c1 0x21ac4b5837507ae) (w 0x102456b863d1066 0x7c2073c82d1066 0x25ac47f83d70492 0x7c6073867f1066))) (q (q (w 0x224a042c0851939 0x18fc56b85a516f6 0xdac4198831010a 0x7c60f880e71502) (w 0x7c2124c47701f1 0x39c33f88ff07ae 0x2ecc619825281cf 0x14f410c86b483e3)) (q (w 0x2374097809a8433 0x135c289409b93ba 0x2a9c35c436b8766 0x68441643b38906) (w 0x243435b41a18662 0x1d045628c6e8663 0x83411088cd0436 0x203c3cd43d7854a)))) (q (q (q (w 0x116c23a881f1046 0x6843cd440988e2 0x8843a080570f72 0x19ec204862b04b6) (w 0x19d441086b7105a 0x1914106821b051a 0x1ba448688eb054a 0x102601480d48343)) (q (w 0x135e12f86190eed 0x24345a4863d18c9 0x243415288e3104a 0x112c0d0451d904e) (w 0x1adc416451d8a3a 0x77a28ec51d121a 0x18dc63241df983e 0x15364868b490a3f))) (q (q (w 0x12041f0814b1451 0x2f2c127856c87c3 0x93e16982d50f8a 0x2c620e1c1c31855) (w 0x2d2437f820d07c2 0xb4e48682a50c96 0x30ac4a084090025 0x14439c80d5022a)) (q (w 0x2d2437f820d07ce 0x243459582a50c96 0xf9c02881ee8027 0x1a8435d86e10402) (w 0xdc2c8868d0d52 0x9b41bb80f318ca 0x243444b8b490c96 0x279c198851d0dfe)))))) (q (q (q (q (q (w 0x1ba410682a5044a 0x6d424c801283df 0x1b4435d86e10402 0xdc3ba868d0d52) (w 0x2d241bb86ff041a 0x2434152864b01e6 0x164437482a5044a 0x8344868b4918ca)) (q (w 0x13c364871a8027 0x2d241bb87390026 0x894486864b01e6 0x4e374820d054a) (w 0xddc35d80370d19 0x2434152864b1692 0x120431e8872809f 0x1e3c3a885608403))) (q (q (w 0xac35984e1062a 0xae2ec86a10c2a 0x11f453d891f0a05 0x140a685d90056) (w 0xa6451481b514e6 0x1aa444486e10402 0x20043e58037086e 0x29c134889f10aa)) (q (w 0x174136825f0156 0x4c1f3803d009e 0x147437f8c650b22 0x7bc02689e70a9a) (w 0x3cc2468b4906ee 0xa94112890d0c96 0x1a92002c6e9041a 0x192c1bb849f05a6)))) (q (q (q (w 0x24345a481cb054a 0xf6c3454013800a 0x6d439c86e107ba 0x1bfc48689910a9e) (w 0x4540e1402b8396 0x6d402180d50052 0x1b4437f820d1322 0xddc35486e10d1a)) (q (w 0x2d240e582a50c96 0x1204014c005121a 0x10e28e882e807b 0x30ac4a0814b0079) (w 0xa9432580050dfe 0x414d403d921a 0xf416380130052 0x1a342a786d10e72))) (q (q (w 0x140e586ff041a 0x2d24152864b06ee 0xac4114001921a 0xb040a5879b1556) (w 0x28a412d826d13e2 0x407483710532 0x1437f86e9041a 0xa9428e864b1692)) (q (w 0x15344198043121a 0x1631e819e8003 0x4e0138b9d0edd 0x18f42d0837b08f5) (w 0xbfc1fb40298bbe 0x2d2c0b58bc28057 0x6144ac403d80d6 0x13e5178a3a8087))))) (q (q (q (q (w 0x2a6a00ac0cf0029 0x2f4c5ed405d8956 0x106c3208d0c814f 0x33e25b89388157) (w 0x1e34486851d0dbe 0x16bc1d240ab8156 0x3a65c5883081ab 0x1974366823f0da9)) (q (w 0x173c03f88e5071e 0x13cc5cd40f3928e 0xc8c230808e8297 0x6d65e78bc4829b) (w 0x182208dc0950235 0x1d3418241c38756 0x2e7423280868397 0x72e0e583f683df))) (q (q (w 0xe1a100c5871089 0x93441142258606 0x49e093823f904e 0x1e0a12fc83912cd) (w 0x1ddc03a426984fe 0x1e043c784850906 0x10d457a87310e76 0x3e203ac3d900fa)) (q (w 0x324c20f40f98e92 0xf3c2e083868533 0x219c22888808537 0xb4e23683f8854b) (w 0xd2084c0690211 0xc564ad8bcf0a22 0x20ec3e1858d10f9 0xdc606f879c8663)))) (q (q (q (w 0xbba1bbc00f07f5 0x1c3c35042ef804a 0xe1e31f880686f7 0x2a021c7c70b0d61) (w 0x94a1d2c4d30916 0x4865cc81230242 0x6be0d881af09f5 0x1dfa1e7c5bf0efd)) (q (w 0x179419c437d86fa 0xce649589dd11ba 0x3060a08b890181 0xf6e019802f0a09) (w 0x3362d780cd0c8d 0xf863c089cf0d95 0x11541c28763099d 0xabe157864a87cf))) (q (q (w 0x1e14393873101f1 0x178c25940f98f02 0x118613b8a508813 0xef618183bd06a1) (w 0x69e0d381d50351 0x69c0be80890189 0xef40138b5d05fe 0xd3a062c01704ee)) (q (w 0x3220bec3210782 0x32600b827d038e 0x69e4118433104d 0x6a613b808904a9) (w 0x249a0e3c4c9124d 0x6ea1a7c3c90b26 0x2ec53c41bb8b02 0x14ac092821d006a))))))) (q (q (q (q (q (q (w 0x6ec0d384270a6a 0xcf462388a48177 0xfdc1a780bb077e 0x109c30e86330c62) (w 0x193c0d3862f097e 0x69c3bf8ca08177 0x1a44938ce0824b 0x187409280bb0ca6)) (q (w 0xc8c27f857a8177 0x18dc419412593ba 0x14402c88b4843b 0x19ac20a895e80b3) (w 0xd3e33785e30c46 0xd4c3db819d0271 0x178c669895b0ace 0xe720cec66f008e))) (q (q (w 0x257c2888139064e 0xd4e33780470bc6 0x20921cec6c30159 0x18fc320821508fe) (w 0xe343568c88877b 0x171c517840a877f 0x105616586a08817 0x121223dc63d0015)) (q (w 0x1c9c24d83ed01ca 0x11fe3c687370f1e 0x26ac1f682f50455 0x1cbc39888eb0f1e) (w 0xbd623d8a768457 0x20c2240c67f11fd 0x275432f449b960a 0x2dfc21084d300e6)))) (q (q (q (w 0x127e22d80471066 0x126e418849b0d4d 0x2f2259c6351061 0x8fc39a44b78b96) (w 0x132610d88270946 0x1e6c3f780751045 0xf8c25188e908be 0x209c419882509b2)) (q (w 0x236c34b40758faa 0x3343ff44cf8eee 0x2cc2066c4a3099e 0x218c3fa87770b5e) (w 0x299410984e6899f 0x133c1e880cd0f2e 0x1943ea40cd8946 0x172c11f8be5019a))) (q (q (w 0x1d405e8641100e 0xf94419882707c6 0x327c12487f480eb 0x128c11f87771606) (w 0x1e343a2872f0436 0x1e0439383e50342 0x209c03a88331522 0x9265318832819b)) (q (w 0x92426c84b71049 0x201c0d0878d019a 0x1d4413883307ca 0x275c2178a32819b) (w 0x128c322814d0902 0x20941e98075104e 0x9261f280cd0c82 0x209426c863f18a9))))) (q (q (q (q (w 0x209c41980cd0c82 0x14dc252442f8492 0x10bc3c788290fde 0x20941e980750492) (w 0x1322066c0cd0c82 0x1d603a80cd07c6 0x14602887870721 0x13bc3ea86e30f02)) (q (w 0xc2c0598c65185a 0x1904412822b0592 0x208c67c842907a2 0x20cc1f284a300ca) (w 0x14437140cd8ab2 0x1e0427787d50d22 0x72421485090b5e 0x1904411882d104a))) (q (q (w 0x8fc066808501ce 0x20cc32283e50946 0x156403a8333104e 0x336632832c80a3) (w 0x3192028c5cb00a1 0x1d42ba42498c7e 0x207a028c0511052 0x128c3c7872713f6)) (q (w 0x31640328c9c80eb 0xf9432580bd0c82 0xb2403a88248593 0x1d6251878d121a) (w 0x192c08581cd0675 0x1e0424285150c8e 0x23ac39387090e8a 0x207c21e89fb0e46)))) (q (q (q (w 0x20cc25183d309b2 0x332c667433b80ea 0x316408b87d50712 0x2f43f7882d00ca) (w 0x1bf43c086eb100e 0x343425182c90ef6 0x15dc03a865d047e 0x14419d88250c82)) (q (w 0x160c413883307ca 0x30b2028c051103e 0x34a03ac2151392 0x149201cc03901ca) (w 0x1b3409d40d38c8a 0x208c072810b03ca 0x151c242851506d6 0x1c9c47287090e92))) (q (q (w 0x24e43c0877b0f0a 0xbd441281c9105a 0x8fc322867f01c2 0x209c251883301a6) (w 0xe5416640d387ca 0x1b342418485022a 0x2394384865d0cb2 0x1e340878aa481c3)) (q (w 0x10f417b803b0a2a 0x291c13d8a27103e 0xf4c02888a90f9e 0x7343a1872309b2) (w 0x1dec32383e50c96 0xee41384a31066 0x9d4117804d0be1 0xa7c01d87d501cb)))))) (q (q (q (q (q (w 0x384391877b0c96 0xf4c02882370946 0xee413883309b2 0x192c62d829f01c9) (w 0x209c25187230ef6 0x150c342405180a2 0x1ad42ca82e916ee 0xe540688295115e)) (q (w 0x1b345118483090a 0x2394384865d0cb2 0x136401d828d00a2 0x209c41984a307a6) (w 0x45a01dc0d30bf6 0x1904032880708f6 0xf9401d8825017a 0x19143e9403b81a6))) (q (q (w 0x1e045b0405187ca 0x128c1f286810e4e 0x18e441283d3104e 0x1f7402840658076) (w 0x19448c87d480a3 0x117c01d863718ca 0x117c4ae40658d7a 0x196032803b0cde)) (q (w 0xec03289ff1881 0x31044ff803a80cb 0xa4c37d86b481a3 0x121431d88070c96) (w 0x1c8c39387090f02 0xf4c41384a313f6 0x8fc01d8639104a 0x34423b881f00ca)))) (q (q (q (w 0x191431d874a81a7 0x34c1f284270c72 0x9d4068825b0076 0x18ec62d40e58c4a) (w 0x209c2518c9c821f 0x456072803b0cde 0x208c41681e50afd 0x1e043c287490a2a)) (q (w 0x34c072866f022a 0x19411f80d1084e 0x19601d88270946 0x1e74185828f1741) (w 0xbcc39881e50d72 0x20941e9872707d6 0x1e0403283b90c72 0x144c1d785150076))) (q (q (w 0xf945f2823f1046 0x209c25187850e92 0x19bc2ae840881a3 0x19401d80d1105a) (w 0x1e143a48513075e 0x128c1f28be5047e 0x2dc08740d1904e 0x209c25180d1193a)) (q (w 0x93a068c0650076 0x2f4c1238bfd0be6 0x2645ea40d3976a 0x2662f985f5006a) (w 0x26431d892b00a1 0x34406988c70c72 0x1461f2803b00ca 0x120c179832717a1))))) (q (q (q (q (w 0x1c9c38483eb0112 0x1e043bd88e70316 0x1aac0f8825304a2 0xf94335866f193a) (w 0x20941e988270946 0x4c411f827b0c72 0x26601d806500a2 0x2aa404c86650075)) (q (w 0x2ff40f8409980a2 0x9ec01d80990be6 0x142032c06500a2 0x19401d86631552) (w 0x178c607819480a3 0x8fc4de40658c76 0x1d243118463103e 0x20b42518c9d0f0a))) (q (q (w 0x1445578b4300ca 0xec33288270076 0x307c1ed813880cb 0x178c1a78b430cd6) (w 0xec3e4882d0cde 0x3e4616406580ca 0x20b431b84a31762 0xec032847713fe)) (q (w 0x1941f1823f104e 0xf32032c065029a 0x23fc22f83230cde 0x2640ce89688133) (w 0x266032803b0032 0xc8c20e86670209 0x262068c8ff08be 0x34e01d85650cc2)))) (q (q (q (w 0x128c32285970989 0x34c072c3e513fa 0x18e441283d3104e 0x34431b8c6500ca) (w 0x3ea069c03b0132 0x10643d6880d163a 0x9fc4748b81009a 0x165c072829b07da)) (q (w 0xca41838369033a 0x27f400d80d30656 0x26431b8c6501a2 0xf9426588270946) (w 0x18e441283d30c8a 0x1e0204cc0650076 0x128c31b8c2d031e 0x8fc028803b104e))) (q (q (w 0x19603283e50132 0x128c11f80510e69 0x1c1c3eb4099904e 0x15d2069c7e1169a) (w 0x20a4337881f14c2 0x82c17c871e81cb 0x1c1c1e984a30ff6 0x128c21480d301ca)) (q (w 0xec31c8825104e 0x20b40288065047e 0x2a9a04cc8230132 0x34e21486b913d2) (w 0x1c744e88aad0071 0x145417180d3021a 0x2bd424184851376 0x1d241f68b5713d2)))))))) (q (q (q (q (q (q (w 0x1e1439387310e12 0x128c28487810ef6 0x5140bd842907a6 0x209c11f80990bf6) (w 0x19401d8639104a 0x2dd434187d68073 0x1f94337863b11fe 0x209c25187e10ade)) (q (w 0xec31c882507a6 0xe601c806500a2 0x209c251871d07c1 0xec31c882507a6) (w 0x26431d89f48133 0x194028803b0df6 0xec07680398072 0x14fc414409980ca))) (q (q (w 0x1fbc3cd882b131e 0xf4c40386371046 0x1940288639104a 0x8fc1f28b4d17ca) (w 0xec337809911fe 0x266204cc03b0c76 0x2f942898823075e 0x18ec01d40d387ca)) (q (w 0x13409a80c281cb 0x2bd41f6851500e6 0x3e61098b7281db 0xc4207dc4ad0f2d) (w 0x257207cc0fb01f2 0x1d2407640fb8132 0x1e1421487270e62 0x11dc64e88230f02)))) (q (q (q (w 0x8fc1e984a30502 0x18e441280390132 0x3b607d88270076 0x39441680f9100d) (w 0x209402880650132 0x2f94413803b0c72 0xee41183e501da 0x3ec22f88e910d5)) (q (w 0x19401c80990076 0xe419b8c408073 0x20b201dc039174e 0x23a4073405184ca) (w 0x139431f807480cb 0x190441284991762 0x20b401c80471066 0x1d601c803b1072))) (q (q (w 0x20cc1f2893505c1 0x1cc45a28039008e 0x1d441689390f02 0x20e432088250932) (w 0xee01c84710076 0x24d42d780cb02bd 0x1e6c416820d00ae 0x31644038a77168a)) (q (w 0x11c23880650076 0x1f5432283e50072 0xe4023847100ca 0xe441c864507ca) (w 0x208c34c87ee8077 0x1963ea879b0932 0x2344416803b0f91 0x26601c807588b6))))) (q (q (q (q (w 0x2c1428cd114ed 0x20cc04c8065104a 0x2e1f28039008e 0x2aa04cc039080e) (w 0x264148882d15ae 0xf9401c80471066 0x266005803b0c8a 0x264203803b03ed)) (q (w 0x2092005c0390016 0x116c03280998c7a 0x126460e40658c46 0x19141f28825019e) (w 0x15c08f40ab8076 0x22ca067c7970b5e 0x1e34067824111e6 0x2dd42bb81a10dea))) (q (q (w 0x2ac05e8641100e 0xf9441688330196 0x3302055c039008e 0x20b40558475168a) (w 0x101c055c7d50072 0x2ac33d80650072 0xe402388330016 0x19601c89170017)) (q (w 0x1e04055c9cf070d 0x1b8c3ae8c650e4e 0xf4c24c8057088a 0x20945768813134e) (w 0xf94322847b118e 0x25a401d80650016 0xf941eb40cf8076 0x325c3c086eb04ba)))) (q (q (q (w 0x201c12d863d18ca 0x19401d86410c4a 0x2c01c867b1642 0xec12e40e5819e) (w 0x2c01c867b1642 0x2ac616400b819e 0xec60e88250932 0x394412849900ca)) (q (w 0x234063400b8016 0x19ec0fc40658282 0x2ae01d800b0072 0xb0a063c0250921) (w 0x33e00588eb121a 0x39645d81f50539 0x202a073c0ab1059 0x67c5d8826307a2))) (q (q (w 0x11c32085770c7a 0x85a076c0e70072 0x20940e4849901d2 0x19141f28c7901da) (w 0xe458680e70076 0x137457b40e78016 0xec055896881d3 0x16bc074882508f6)) (q (w 0xe4023883307ca 0x3b623d896881d3 0x20cc57c80cf0e5d 0x1eea067c039008e) (w 0x109c2158585126a 0x2092067c03b019e 0x94c03980cf01da 0xec1f280e90582)))))) (q (q (q (w 0x2c07382750156 0xec38880ab105a 0x2e01c80750156 0x19ec2b9869f1069) (w 0xe6005884f149a 0xe423388d11881 0x2cdc2af8a6e8073 0xee03e86f50e5e)) (q (w 0x243452388f90e35 0x196452086ad0076 0x1fbc12689370d9a 0xee1f1879b086a) (w 0x26c426d83dd02ed 0x1bdc3988079166e 0x1f4189803b0f1e 0x9341f1879b086a))) (w 0x96c0d987ef0416 0x20a44198827123a 0x20846628c41176e 0x1dc0390016)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(2,136904298946729),(3,1491065),(4,981886984288174235),(5,16711131221),(7,959373385405841557),(8,16980582641),(9,8302007727800288903324),(10,2804229382568962916361),(14,1139547609352544425),(15,3925083617560566466637789995727550024626962457),(20,8892393622248183341226),(21,990910679573143747),(22,990910129816936596),(27,208915598319661),(28,136904634540157),(29,9187514476685599367221),(30,1013427026294808729),(31,12617996333166656446483),(32,7646777942160528969853535636873292),(33,1148550411634270377),(34,1121528813870047413),(35,17114800353),(36,102265051635863),(37,1121524965579645097),(39,103371939267631219202523223),(40,131952670867480),(41,628948803854353926368055967913),(42,309521583074398219282258567193),(44,25692477869176789232009237),(45,76775977105064730251927721),(46,12544348968460132958285),(47,873797844385079445),(48,959373384130699413),(49,959373384130732181),(50,68010047175525681025196168),(55,5050916743395823443886682949017725),(56,767587508751158529750236323878),(61,26297014565956549695709207),(66,72542412185398129994743900),(67,8117540287063193460908),(68,873798943896707223),(69,968378385771700377),(71,1040450275608412313),(73,873798943896756375),(74,963872587053187123),(75,968380584794800279),(76,1925210),(77,69823399142073763710132376),(78,9335137992517187444937),(79,1720506461778788479),(80,963870386755453079),(82,7140254968045844315411494977347605),(83,9408879927867479539865),(84,990910129817329860),(86,11437553315291949621270),(87,232759024658426817720713641992),(88,12544200351321898524740),(89,132506923622598),(90,855784545655660693),(91,1121528813870030973),(93,76472454256458927711395929),(94,136904634491092),(96,557138306830746684840423358600),(98,534854479909036128417487224985),(99,9445818463006959968424),(100,554663938721336888492933062809),(101,100067638968377),(102,8633648252375605715035),(104,9408961000907109638313),(105,3925396698442062332072268977533129312248234069),(106,38388006967742993999142937),(107,7158160948402228273300),(109,873801142920011931),(110,1121528264315855017),(111,1966153),(112,1022576859312899138599369785398),(114,69823066988082749202743450),(117,13422469189),(119,106389641527148872473321501),(120,1085494518219350169),(121,8376949639651592794768331418034206),(123,10805797016),(127,123157987205275),(131,1067474619869798548),(132,66498779238544706291056793),(136,102767992835180607967002692),(139,1144037462735388731),(140,103366625961301253300936735),(141,63476924875601423528929895955445506079),(144,828762947555885205),(146,1040451924875976905),(147,75264118782211299936379061),(150,5152348603289970918692665712615593),(155,103366958029716177233043481),(157,2877899259225504448536),(158,55617340025842873998188680),(164,9371999958216127406176),(165,1013428127551381657),(166,127008023060633),(167,1085494517078212766),(168,127005942538403),(172,51512250320768887432064321741725777961),(173,8892371085554523357342),(174,1387139475112747028),(176,255943100278764931458342713504720158945348142357528604),(177,626462949805720937454579925144),(182,130303403532450),(184,8818354411384903893155),(186,42706337997298490546771179006967865480),(188,1040455223880638665),(190,8892371093803075444872),(193,9187559536327413899464),(196,71032915225967506482290846),(198,138553095626845),(200,1121522766086627540),(206,9408961006405741633736),(211,123159664599129),(212,7158160952250988773529),(213,8892159405376853581960),(215,32342123319915156093517852),(217,1884328),(218,1085494517279678622),(220,842268249215500451),(221,1080981568514629721),(225,9445818463006825775311),(226,1139534415213011092),(227,1139543212782493909),(228,119861130461267),(229,5192893613643958075432951910776984),(239,15503974591),(241,1117010369560379481),(243,4464553466435654311989),(246,72846562344937013135106216),(247,1013427027637084332),(248,8523323608043005337753),(249,8855477588061859422344),(250,15503581355),(254,139651869827258),(255,8523368656685273522371),(256,138551887888505),(260,1153054011261845679),(266,136905305702511),(268,227054654545955),(270,1925246),(271,1711436584387567645),(273,8523368657781697798295),(274,71334740884036637108551881),(277,6957180959235652813733030173253714),(287,15034138719),(289,1531994),(292,12550381677),(294,6510338135),(299,7010586999661312336025),(303,1121528813803282600),(304,4464593998832300646453),(305,100066833662009),(307,100063678767129),(308,9187564039926906790057),(309,810731503931039785),(311,92369178271801),(323,74961259975859206752632996),(332,8191327264457073377433),(338,9298136411375064055894),(340,1148550411634155683),(343,940872212810556547104778911772),(351,138552223965364),(357,1751970081485447198),(361,8117526769666905809044),(364,139650796044470),(365,1040435979809480854),(366,115758447536633894559694889),(369,12617996333166656790595),(371,12027736557651680100423),(374,12544177830023884349465),(375,1135030266232520877),(376,1040442578087477443),(382,7564070400960079577224),(388,633893310382795286448174571714),(391,38387564133289736123572297),(394,1085494518219202718),(396,127008090284230),(402,557140120994469054656531415198),(406,4686036005156035502171),(408,1080987069294379104),(410,102762089251004096147169351),(411,127008694264009),(412,1085494518219448521),(420,959367338091905177),(422,972888033585070151),(425,631424684560186043567772721320),(430,1058472919515381918),(431,1711470125062791276),(432,8781713157804114108586),(433,4612231001816760426552),(435,571993285328813082194070659122),(439,138552692940891),(440,131954818351128),(441,8892371093252782366871),(442,75264487748615771623170200),(443,8117540287062723698850),(444,1040444227354910856),(445,181974275031068),(446,76473450434696951258120373),(447,4464535452037144838166),(450,1121517267924459716),(454,210015244394575),(455,179775386009630),(459,9408924975959052574910),(460,520008287764393781459795698734764506284098),(461,1139534415078301844),(462,38386973832960382882734102),(463,11275214951),(465,6937153604574684619672273482842194),(466,76775054677783553795899487),(467,122608902586519),(468,628946084324747685706893394083),(470,9408879919618994905257),(472,633898146196754209956684857496),(473,3858494442074848869453247879760616882411470866),(474,102762052371028396944760900),(475,106390158108042179646234701),(478,75264487550409001923174422),(479,945824577541238800366258470942),(485,136903493230745),(487,9335137992516583260333),(490,589330793994064302261084176552),(495,138551015252061),(497,136902687924377),(499,623997043697225917167725805764),(500,762600988545306953025147281458),(504,140204644991034),(513,42540326499454122751438858546780045464),(514,1148550411634532553),(516,9445881516150924902568),(517,103371680472764089841147986),(519,264947581521536108629080858649),(520,1693419986854780953),(522,38387490431875784340914204),(523,1121528813870031017),(525,1720494918785294446),(530,9445818464105330491560),(539,1085496718316200105),(540,77077802691061421352493225),(544,68010047306115776165101704),(548,139651399532665),(549,136905372737749),(551,132506923622439),(555,115461271246303540729077822),(560,65289410674559257953902740),(575,115758115625862551181082653),(580,8191322756459869184150),(586,123156577591392),(589,16711950460),(591,5050877129314012567056124928778290),(596,9372026982013385162918),(599,1139534415280119956),(601,1532028),(605,2089050),(609,76473450484242042569719976),(614,28412966877251568434323481),(619,38386863026392951834222614),(623,103366736641765695558180895),(625,115465402853035462873514015),(631,37782916796577929981739082),(636,140202833862830),(638,1711436585058869325),(647,98966449619093),(648,130857387352239),(651,130857387614403),(654,1878137942200246325),(655,17113784429),(656,255044967938524776899705118752),(657,4868347817744526730097136465829973),(659,1040424983753687203),(663,1117009269243445337),(672,1035944475950456916),(680,1013428126947401881),(682,242662847204281874212022796308),(685,1117019715409215577),(686,1148554810351870121),(698,1376359),(699,139650460467263),(700,1148557009911980185),(702,92369178271768),(711,1117015867118518361),(719,126458870956128),(726,136903493345433),(728,1067465274222354596),(731,208915598368813),(732,132507057873052),(733,1121513418693992629),(737,126458065264724),(741,136904701567177),(744,123710025162926),(749,8523409194030192042191),(750,33854018603831621241389086),(752,8892393622246639657129),(755,1013428677709832349),(757,9445881516149381128361),(759,9445881514501254660270),(763,115465033918149040544563231),(783,37782916801080430097506354),(787,68010268698602297355395223),(790,11364045560524539576340),(809,1117010368755073113),(820,1040449723704877209),(835,26374594578),(836,1040450275608477894),(839,529892743161939813487335604274),(841,3449209),(842,72543814291112455550042248),(845,8892393620047616409758),(848,213310356422684),(849,15385147557460872699928),(851,16980582600),(855,116561655308372),(856,217708537167902),(858,227055728476210),(863,136903493353625),(864,3350807),(866,309514329740872988889262284853),(870,210015244501039),(871,633902075796053851399305691310),(875,1040455223477985475),(877,1638521),(878,4686017990756787740728),(882,9372022478413691084974),(884,3416373),(885,3449141),(886,810733705035440277),(887,1711436583984865309),(888,12765570287955625025562),(889,3383607),(891,3449143),(892,4685882870672667426838),(895,3416379),(896,1531277205727518793),(897,16107765881),(898,136903627546777),(900,3383643),(901,3252551),(906,37222805977173657767247944064585924692),(910,231453774987314),(914,1376377),(915,3449173),(917,132506923622566),(918,828761848514101396),(920,3449175),(921,990910129817362633),(923,3416411),(924,229254751731762),(927,77380144799411771429953708),(932,3514721),(935,3449189),(937,100616455331999),(938,3416427),(939,127005875413161),(940,1117015867252736089),(941,959370087005331609),(942,841875396419801814003538870292),(943,1117015866313211993),(944,1013428677844066463),(946,1040449724912836771),(947,1121528262906282152),(952,1013428127954231497),(958,4612231013361833705528),(959,9335137998564702724284),(964,318542515083837816112944739280223132598297),(965,1720475121737252923),(985,77379554481080115716653208),(991,2535576055790125327142042586505266),(995,136355146694762),(1009,9371999958213174616116),(1011,136355549446196),(1030,873787398487720084),(1072,9187519003930230595753),(1077,16108011688),(1090,855784546662342809),(1093,4685914399168258334775),(1101,810731499501805592),(1105,1117015867253227609),(1109,972895730301067417),(1111,215509513912350),(1116,2878034374362090684444),(1117,127007418998942),(1118,240188780772717486579110027289),(1120,93694961032856553415655449),(1122,841856053016797495743725871155),(1123,136904701305001),(1126,11363757331797856657444),(1128,136905372737752),(1131,968391031363518614),(1132,38387453335714659312222246),(1134,1040449725718405270),(1135,139101912670389),(1138,3383679),(1140,136903694655657),(1141,3416405),(1144,210564597612600),(1147,1148541614467752086),(1148,208915598680141),(1149,1720444883154198590),(1152,140754200223957),(1155,136903694672053),(1156,136903627808952),(1158,3416445),(1159,3121529),(1161,990910679573176515),(1165,15237582610421116452943),(1166,136903493492920),(1167,1013430876867567764),(1168,945824577541351404649922805790),(1171,139104396091548),(1173,130857387614409),(1175,130857387352233),(1178,136903694672041),(1181,1035941177416278213),(1185,136903493329049),(1187,3383639),(1189,131955623100457),(1191,4686036005156035461182),(1192,140754199945369),(1195,14093884482798926389303),(1198,1966280),(1200,130857387548873),(1203,15436677288),(1204,16107765928),(1205,136902688022681),(1212,1067481769648562348),(1213,132506654728355),(1216,3136257265096450080786),(1217,208915598762076),(1220,1693419986250801177),(1222,15503769711),(1229,127006882062499),(1230,1071983718196240547),(1232,12544200349672563974164),(1234,1720507014755377246),(1236,12986944727088997507152),(1237,12544200349672563974212),(1241,3088727),(1242,15705358435),(1246,106389641527148872808964169),(1248,136903627710648),(1250,1884281),(1259,1085496718316462281),(1260,130857387237539),(1262,1040453574143418569),(1263,140204713124056),(1269,32342234058941789287006258),(1271,128656686538949),(1275,851282596235452572),(1279,140204444623064),(1280,12618036870511374032969),(1281,1400721750908461150),(1284,1144036913717919918),(1286,139103053717676),(1289,1720444882482815007),(1294,131955623256148),(1295,1720444883825385566),(1296,14093884488297558581339),(1299,136902688047257),(1301,1711436585126076507),(1302,92365889396775),(1303,15973802055),(1306,4464553466435654320178),(1308,12617996334815991488582),(1309,12618144953603694714950),(1310,309512516130751096919064748057),(1313,126458065199188),(1316,963886874597425235),(1321,209465085984824),(1322,767599599042507517036168462398),(1323,8892344063958369771673),(1328,1153058407294771353),(1329,1720477324451766366),(1331,131403384914083),(1332,139649252049017),(1336,126458199482454),(1338,1966121),(1339,1966248),(1344,1144037465285902431),(1345,11363640236558076231700),(1346,98967321780281),(1347,12617996334815991488534),(1348,1693419986049638456),(1349,57491017589530227767376192838092308498),(1350,102265856663610),(1351,1638568),(1354,8265123247402617921620),(1355,126458199302230),(1356,117659019452502),(1359,116559507824724),(1360,8892159406476499427464),(1362,2804103275731411501080),(1369,15436415097),(1370,76775312950217184135258313),(1371,140754200207561),(1372,1071983718196175017),(1374,12544348970109601751060),(1377,138555109474428),(1379,116561655693396),(1381,213860716535842),(1384,6198790603742216781847),(1386,128657222557782),(1388,1720507014486941790),(1391,99516809379901),(1394,13423149177),(1396,1040449724912951449),(1401,128654940856372),(1402,12618009845614873600022),(1403,1720444882751512638),(1404,12618144953603694714902),(1405,12618072894360322195535),(1406,4612172439626495467540),(1407,968378385771577503),(1411,14093884491596361850967),(1415,1720444884026613847),(1416,130305551278274),(1418,77380144799411771899814089),(1419,1085494518890553545),(1421,136901614280841),(1422,112162871140533),(1423,918837140670292132),(1425,990909029500231833),(1429,1711436583582212125),(1431,94569275646117),(1433,878300893853974677),(1434,188572821504050),(1435,11437233557519181594646),(1438,959370086870974617),(1440,12618117935304666701846),(1441,140754199847065),(1444,1711436585125765173),(1450,106390158162085375443140688),(1452,9150409311109021220904),(1455,132506654728361),(1458,131405465313438),(1461,16108011720),(1462,83568722632727),(1466,102266796671027),(1468,9372026984762365821119),(1470,38387453497865138430525490),(1472,8523224523902394065032),(1474,122607896027295),(1475,1076461478293659814),(1476,873787398823288983),(1478,968380583385489559),(1479,109963243364404),(1482,1711436585126027349),(1483,15503843531),(1484,88521290481813),(1486,123709890928812),(1487,819742003801809045),(1490,38387859294705713016143897),(1492,8892235967670164725913),(1493,12618117935304666701894),(1494,1085494517682479270),(1499,1148554810352115913),(1500,100065759666233),(1503,8892402629995650212009),(1507,1878069771338784859),(1510,1040435979809628329),(1511,132507192058014),(1518,102766738411480520912969796),(1519,9445818463005818986669),(1521,1711491017931202668),(1522,1008923978503487577),(1523,4686036004055584063548),(1527,139654083887225),(1533,127007419056286),(1534,140201558532279),(1537,8634031099576356520025),(1539,136351657132089),(1541,846776247090618516),(1548,918837140468826260),(1549,9298167937122211668057),(1555,824258248953856148),(1558,208922913775708),(1562,1720498217320177774),(1566,114856217842503288603115616),(1567,1966183),(1568,1966310),(1569,138553901154425),(1571,9372026982013385425094),(1572,74960116246193741512245396),(1575,8264825944947636494359),(1576,846777347407716521),(1578,1720503715952058462),(1579,1013430876733087897),(1580,102266662002749),(1586,15704498285),(1587,9445818463006825767088),(1588,100066833408057),(1589,15503597743),(1590,1008922878186299481),(1593,846777347407683732),(1594,138554169589859),(1595,1720503709039648862),(1605,1085494517615059102),(1606,1860040527677186101),(1607,8301940156211544694937),(1609,968380583385440407),(1612,1711496516295360637),(1614,208923316428892),(1616,1966201),(1620,129208119845033),(1621,12214296627),(1622,99517682000020),(1628,140754200207513),(1630,1121513418693976233),(1634,1884360),(1637,136903627448473),(1644,1693453525650972760),(1645,128656283213930),(1646,15436677241),(1647,69822882466592219106410649),(1649,1860045475479511093),(1651,1860088912765796434),(1653,126458870571104),(1658,117661972242521),(1661,127005942538409),(1662,6789226077374068842632),(1664,12618009845614806229017),(1670,1720477324451766382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec03ac9350ae9 0x2084662882908d6 0x11ac03a403b8016 0x90a03ac00b1042) (w 0x20cc3bd88e51442 0x1bc31f882b185a 0x24744198827050a 0x2c4108075176e)) (q (w 0xf8c03783df0436 0xec41180750366 0x31046628bb71066 0x191441388211052) (w 0x138a01dc0390016 0x1dcc3a4876b11ca 0xd5424b848280eb 0x3145d4803480f3))) (q (q (w 0x1b5c04b84208157 0x31622c83231336 0x302067c63f0095 0x337c0bf803500c2) (w 0x9a073c017034a 0xfdc1fd830300c6 0x3a6097862680c7 0x6fa076c5df0c19)) (q (w 0x22e207cc29d03ea 0x18843b5891b06c6 0x2ae23680aa81f7 0x32623680c91645) (w 0x2e7a082c91306ed 0x277446e891f09ee 0xe4c1bd835a821b 0x166c2ce854506da)))) (q (q (q (w 0x4560158376821f 0x47e1e486730811 0x53a015c02b00c5 0x1ac60540638656) (w 0x24428084888263 0x782045c08b17fa 0x11ac4b44139840a 0x516312862304f2)) (q (w 0x1d244d582f301a5 0x1e3c3c887270e62 0x123c1f28be5161e 0x53e005882081a7) (w 0x15bc291415f9062 0x5ee31a815e82ef 0x29da069c0d31045 0x21ac0c7c8c70896))) (q (q (w 0x5ec0c7825f02f6 0x63e0bd8467126a 0x1140a2c67f0289 0x6560c7864502f6) (w 0x5ec322818f0289 0x67e15f80f8828b 0x5ec1c283e705de 0xc14012819e8343)) (q (w 0x159c0c580db0342 0x24044848175062a 0x16b4463801908aa 0xd20bac51702f6) (w 0xb44167824b00c6 0x1a22031c17b1212 0x2f3c2f28aff0ac6 0x5ec22a806302ea))))) (q (q (q (q (w 0x5d6515882680c7 0x124c41183d901c1 0x18c11f882701c3 0x1dec0a28237051a) (w 0x9240ca864502ea 0x18fc4128833031e 0x1964070814880c7 0x8dc0ba877b11ca)) (q (w 0x209411f8c651066 0x239450f882881c3 0x124c41989830ef6 0x167c26c882b104a) (w 0x18fc0708455126a 0x18c412817b051a 0x21aa031c18f1066 0x18c25940e18022))) (q (q (w 0x1032031c6410c76 0x14b20a2c3d9166a 0x208a0a4c3ab0742 0x209a0c7c24516da) (w 0x1ea20cac821091e 0xf64680871d0a72 0x20940cfc8230e62 0x313c42e41a18416)) (q (w 0x1bdc59b81a18342 0x5d43c080cb0faa 0x1fbc418882518ca 0x104a0d9c63f00c6) (w 0xf642b4830b0342 0x1e04398823f1046 0x31940ba81b302e6 0x18d4418863f104a)))) (q (q (q (w 0x18c3f7817b0796 0x1f6c68087948343 0x1e0439881a10fbe 0x18fc4128c6502ea) (w 0x18c3f786351062 0x18fc025817b0796 0x3e401283048343 0xd416f817f10c2)) (q (w 0x11c31f80630952 0x39207cc17b0896 0x226a072c0f90066 0x5cc209818f00fa) (w 0xbc62384a90616 0x5245fd40318062 0x2e6407282eb0aca 0x208c1ec84e50062))) (q (q (w 0x1fbc1fd83f70a1e 0x209423383cb0196 0x12343c787310dee 0x3194324829f185a) (w 0x1e3448686351062 0x112c10a80cf0836 0x11c419863f02f6 0x207a018c0630342)) (q (w 0x14a067c5130772 0x60a029c17b00c6 0x172c0bd80530896 0xef2018c0310c76) (w 0x2f1c42e87a500fa 0x18c3f786590f1a 0x85463284270796 0x119c22a823f082e)))))) (q (q (q (q (q (w 0x209431a883111d2 0x18fc0bd80310096 0xc431d88328063 0x12e680879a8063) (w 0x31945e340539046 0x18fc26c89a50f1a 0x18ec41880b71066 0x2adc19882430c6a)) (q (w 0x5ec31d80b70cfe 0x39631a88310062 0x112c07cc03114ed 0x3960bd80e50293) (w 0x25a20a4c14902f5 0x24ac40f4173956e 0x171c3df858b1046 0x1f5426c832d0416))) (q (q (w 0x20cc41588270f72 0x18c3f7846f13fe 0x20c40a4803102f6 0x18fc07280f90022) (w 0x82c3df8822831f 0xa143ea882b1212 0x63c018817b0c7e 0x44418832d09b2)) (q (w 0x18c3f780e501f2 0x18ec4198149104e 0x319425940318486 0x1f7a018c63f0062) (w 0x18fc01d87e3065a 0x20c2072c0311066 0x90a07cc01d0072 0x1154474863b01ca)))) (q (q (q (w 0x18fc00e883118ca 0x76018817b01f2 0x3962ba80311051 0x18bc419401d803a) (w 0x5260088a1c81f3 0x20845b58cbd073d 0x1f5431a88310016 0x5ee018882d1052)) (q (w 0x2edc41985d30199 0xc4414863f1056 0x20c40058821104e 0x38c15740cd8022) (w 0x1cdc5e384850b56 0x10c4290872f121a 0xf64066881f1402 0x8fc1468825031a))) (q (q (w 0x208c0bd80111062 0x20a431f882b003a 0x4da066c8270062 0x31dc3cd878f0e62) (w 0x49c4198943103e 0x1f5441080cd0c72 0x18c3f788231052 0x8fc00580310c7e)) (q (w 0x740bd80111062 0xc41348c40803b 0x126c00588210faa 0x126a00ec0e5003a) (w 0xec41840398072 0x7600e80310c6a 0x1bdc28e88c10f29 0x209457b878f0f1a))))) (q (q (q (q (w 0x15dc5ba825b000a 0x231c31483cb0fde 0x126c00e88070072 0x29dc23380471066) (w 0x162338a7711d2 0x127a018c46711d1 0x60c191892b0b8e 0x15dc5ba825b1046)) (q (w 0xe446386290fde 0xc4233801d008e 0x208a002ca77000a 0x84c0ac80ad15a2) (w 0xc600e88070fde 0x208423388d10009 0x209c002c49b0016 0x11e000878c8073))) (q (q (w 0x259a031c6331049 0x20c2056cbb7033a 0x33600880b7816e 0x38e20b8cbd06e1) (w 0x144072c40f1055 0x1fbc4128807019a 0x14600e8039049a 0x1fbc02880e501c5)) (q (w 0xe4126801d100e 0x1143b34051904a 0x14602888c704ea 0x23a43c980cd14e9) (w 0xe40288427086a 0x35440f40519286 0x20cc418879b105a 0x11448e86370c62)))) (q (q (q (w 0x20944a1803904ea 0x214419404580a2 0x124c022801d049a 0x18dc41280391062) (w 0x334028863100a2 0x18cc33f8172808b 0x18f4002863901ba 0xe72022c0cd008a)) (q (w 0xa0413a87ef16da 0xe400e880704b6 0x18cc0af40519066 0x25ac35340d5808a) (w 0x1c9c0758bdc81bb 0x2b1c24780cf0e8e 0xe4126847911d2 0x3745f280d5104a))) (q (q (w 0x33e2008045000a 0x14631489df00a1 0x14115840b01a5 0xe4247824d0802) (w 0x3745f281c901f2 0x20942008045000a 0x1cdc1d940d381aa 0x1fbc03f878d1116)) (q (w 0x4b41158af90cb2 0x18944c6866d1066 0x34c58d8019068a 0x72401c824d091e) (w 0x7440380d5104a 0x100400280dd17ca 0x11406780510666 0x4441680451042))))))) (q (q (q (q (q (q (w 0x208c022c04502be 0x144066837480a3 0x1fe05b896912d6 0x1fc13f89091041) (w 0x21203fc8310016 0xe4412849309b2 0x208a042c833003a 0x1662022c04500fe)) (q (w 0x257203fc59b035e 0x114028801106ea 0x30a022c0510e0a 0x1cc026813508ee) (w 0x1be44d08515103e 0x2a5c214848f137a 0x1c9c3a4888b1486 0x1e4441281c91502))) (q (q (w 0x20b422b80bd0f1e 0xa0401c80111286 0x1c144038833000a 0x742bb87ef008a) (w 0x2c4a1882080a3 0x53a028c0511062 0x14431888310b5a 0xe8c247817680a3)) (q (w 0x20b456c878f0e62 0x1401c883309b2 0x1c52039c8250392 0x57a05bc84f152a) (w 0xa0435f80510af2 0x98c501803080a3 0xc6419801d0aee 0x20c2066c0451989)))) (q (q (q (w 0x18dc318863d010a 0x33e2dd80cc810b 0x20a453182dd0f71 0x98c01c882509b2) (w 0x20cc40387ef0426 0x18f4069c01d0aee 0x1140678085015a 0x2160668cbd00a2)) (q (w 0xc6002823f0061 0x1fbc01c87310095 0x12c3c08c9c8097 0x20945db84931046) (w 0xe441880310c72 0x32f404286310063 0x241c02280cd00a2 0x57a025c0cd08d6))) (q (q (w 0x21aa025c04b0c62 0x57c01880d3015a 0xc623e804501c2 0x109c0e48a950f11) (w 0x32f447489c10f3e 0x1400e803104fe 0xc623e804b008a 0x14665e814902bd)) (q (w 0x1ef40af80111295 0xc601880510b76 0x20ac2e98a2d11b1 0x9d43f785770426) (w 0x20cc65e891d04b6 0x7440386390322 0x12e0258045000a 0x2c4188011187d))))) (q (q (q (q (w 0x20a402588250062 0x250c018c0cd008a 0x20c433680728097 0x1c144a880b70016) (w 0x2f4018882d000a 0x1502028c0450096 0x2f44128051091e 0x20b402280390096)) (q (w 0xc60188281144e 0x44418804b029d 0xec3ea40318062 0xee00888310062) (w 0x8fc3ea80470f15 0xc4002801d100e 0x74008883100de 0x208401d88c71066))) (q (q (w 0x45c00888310016 0x744038031000a 0x19340cf8780808b 0x31643f78b7518ca) (w 0x20942498031003a 0x32e431b80390c72 0x20c4022866f1202 0x15741a940478022)) (q (w 0x19bc5db8901008e 0x2c410803b008a 0x29dc005c0111062 0x2c4638a768023) (w 0x20a40058c3e8077 0xf4c5be403b8076 0x20a441085cd0a6e 0xe405e882509b2)))) (q (q (q (w 0xec419857716ea 0x2c00e8031105a 0x15dc5ba8366808b 0x20cc08b8ccb0196) (w 0x1400e88070fde 0x116022803b0062 0x114005800500b5 0x1400e8807022e)) (q (w 0x34462040458062 0x21aa022c00b008a 0x11602285cb0016 0x116022800b12b9) (w 0x1b12023c66d1685 0x744038831031a 0x1411f80310faa 0x10c4005882d0772))) (q (q (w 0x11c01c80451046 0x57a023c6390022 0x207c530891d0cda 0x11e0088283008e) (w 0x4ec15081ad052d 0xedc26f830f154a 0x15dc0518b7507a2 0x3bc37f878f0e62)) (q (w 0xee411f84310a32 0x1f543c683e3103e 0x2c41680110062 0x20cc4ab87910e92) (w 0x744038005008e 0x1fbc01c80451046 0xf2c41040478076 0x37a023c011008e)))))) (q (q (q (q (q (w 0x54057400b8016 0x15c25082a10546 0x5603e84cd117a 0x2bd441880010e5d) (w 0x20cc31c88250cda 0x544108ab709ae 0x1f421a800b103e 0x8fc02380cb0f36)) (q (w 0x440c987d51046 0xc401d87ef008a 0x7440380050072 0xe0405584d0800b) (w 0x14cc29583510202 0xf2423984f900ca 0x2e00b82770c72 0x5d2008c0051585))) (q (q (w 0x2ee4417401598ca 0x14f40b0401d800a 0x1442a40318a76 0xee00288a28073) (w 0x210a022c00510c9 0x1444e4047800a 0x146002867c8097 0x20ba02dc0051121)) (q (w 0x143e5406f800a 0x1f6002828a80e7 0x1d62042c0050511 0x143af40ab800a) (w 0x2be0028b58815b 0xa1a05bc0050fcd 0x143e340bd800a 0x33600281e28197)))) (q (q (q (w 0x14ba067c0050b1d 0x142ad40d1800a 0x356002865281a7 0x312206ec0050805) (w 0x1460340df800a 0x2ea4339800a800b 0x15c467d88288017 0x2a14002825b01c3)) (q (w 0x7cc550815a81c7 0x3ae245882481cb 0x3960c2801701c9 0x392077cbcf125d) (w 0x19600b847300ca 0x1ba072ca8500e5 0x300c02d4007800e 0x3e667a806e80b7))) (q (q (w 0x1cca025cc1b0095 0x11a42204101898e 0x49e2f28960822f 0xc92096c27119f9) (w 0x2a6402241358ba2 0x1e61e98078808b 0x442009c4650025 0x170c01c41118076)) (q (w 0x15622380548073 0x2ad209bc0230761 0xf4c23f4125824a 0xc630b80308277) (w 0x20920a4c4b11049 0x13ac412414f896a 0x56e276882482b3 0x20920afc4f11049))))) (q (q (q (q (w 0x36441241618972 0x5ce23e836881b3 0x220bbc47d06c9 0x11f4283400988fa) (w 0x60e23e864282f7 0x176a0c6c47d0a15 0x9cc09e418f89e6 0xf601e80c8827b)) (q (w 0xfa20c8c3d30eb9 0x185401841938c2e 0x6763bd8b488063 0x67e0a1814f0a59) (w 0x183403080c1179d 0x81407381dd02ca 0xc8400b83c903fe 0x5bc66f40e794ae))) (q (q (w 0x4bc1d380a10406 0x45c03484610a5a 0x39c5ce80270286 0x5c01e83510606) (w 0x10ec1e4879b14ae 0x1bc21380f9034e 0xfc24240a19046 0xc5c38686c10106)) (q (w 0x17ba041c38b07b2 0x114c1fd412f8ce6 0x68609b88de82cb 0x18220d6c3c30385) (w 0xc520d7c3c30bca 0x130a0d9c4510ec2 0x6fe15b822719f6 0x4842988b850319)))) (q (q (q (w 0x4a412c41c38462 0x57c07580d90092 0x68437640498306 0x114433c84210aa2) (w 0x2f7a06cc1c50206 0x36449d80130792 0x11440e283f70206 0x1822081c6790caa)) (q (w 0x2e409041298792 0x6b461385310a56 0x1b3c13883c3032e 0xcc138825104a6) (w 0x18d446f81fd018e 0x2e633c86550c5e 0x17dc1cc8afb071d 0xf642198b0f0d9a))) (q (q (w 0xa6422e86d6818f 0xfda090c45d0ba2 0x534620419788da 0x6b624c861e8343) (w 0x4620e4c2ff05e1 0x69c0374119823a 0x736634806e823b 0xf40eec6db00dd)) (q (w 0x2ba01ec01d039a 0xeb462040af8ae6 0x17e40fd8b86839b 0x18bc0df80b90c12) (w 0x2e20dfc6790caa 0x11440df81c3035e 0x96c1e385bd026e 0x18c40318679007a)))))))) (q (q (q (q (q (q (q (w 0x2e625f8c570c5e 0x8bc32a806d124d 0x96c33c80b911be 0x5ac13740b9897e) (w 0x8bc116806d004e 0xf412d88df0eb6 0x4c4ae41af80de 0x2e40d780250046)) (q (w 0x9618182d28047 0x6bc263806b151e 0x2fc0cd81a88173 0xc04044880d01fe) (w 0x1d6c05c816707fe 0xf412d834900d6 0x8e0d784c70046 0x1bc01180e104dd))) (q (q (w 0x9a011c25b007a 0x1ac012403d820a 0x23ec57b885c804b 0x208c583882c8173) (w 0x136462a40e19056 0x8cc0b580de81ff 0x58a06fc23302d2 0x3284037410585d6)) (q (w 0x119404383cf02c7 0x3102043c4bf03ba 0x5da0d4ca770eae 0x21a20bbc17306f2) (w 0xc2c2e38a390cb2 0x62c4cd83a50ace 0x5dc0e4800f0012 0x1b409387570032)))) (q (q (q (w 0x264a388e50156 0x24419823f18a9 0x18c310876b11ca 0x77403780230352) (w 0x21c31a80070156 0x208c1a68a3a8013 0x1884055876b128e 0xfcc628801914d2)) (q (w 0x240b08a0d07ea 0x8c04380ab000e 0x3102004c1dd00de 0xdf40ee84bf021a) (w 0x61c0db8154810f 0x21c3b08771006a 0x114c25f811502d2 0x7740048101004e))) (q (q (w 0x1b9420e408780da 0x6941a383410c1a 0x81409c8153036e 0x26c05e8c41124e) (w 0x9c229811502d2 0x77400480a90202 0xc8c4ce409b80da 0x209a054c3a91882)) (q (w 0xce455940ff81fe 0x26c62880a9021b 0x114c037811502d2 0x1b40048101004e) (w 0xc8c18c409b83ba 0x2a60ee8c4108a6 0xbc5cf817b0845 0x3c0e0831b0066))))) (q (q (q (q (w 0x1b3c3058a6708a6 0xce40b582050272 0xce431a86511566 0x9c03780a9038e) (w 0x21c03680090202 0xce04d816103ba 0x6408684530d29 0xcc628809b07ea)) (q (w 0x1b40048101004e 0x26037808703ba 0xce25f846507f5 0x2140cc85691389) (w 0x196426c885c810f 0x171c478809b961e 0x31cc4198ab30aca 0xffc119833f010e))) (q (q (w 0x2ac031822f07f6 0x24019806f0046 0x240ee816503ba 0x239405c8832810f) (w 0x18d431085770ed6 0x2ac0b0806f0046 0x28ec51780fe8153 0x251c04d88230b8e)) (q (w 0x29a4310876b11ca 0x8c05580a918a2 0x774004803300de 0x2a60438a0d02c2) (w 0x203418f812b02f5 0x5a404b88d7083e 0xff417f823301be 0x58450680a908a6)))) (q (q (q (w 0x7740048033010e 0x2459181dc8013 0x2a631a8576810f 0x20cc06fc8f10171) (w 0x237455940ff834e 0xbfc05480ff1926 0x584506816907fa 0xcc0988b3d010e)) (q (w 0x24035875b08da 0x18bc0ee806f0046 0x8fc53140098c62 0x18844d980528067) (w 0x14e05587ef104e 0x20cc043caf71045 0x864186807a8153 0xf6448d8af91476))) (q (q (w 0x1e6c4038823058a 0x251c054881f1066 0x1144310876b11ca 0x19e40318137084e) (w 0xad4037802312ba 0xadc009800911be 0x121a054c0090572 0x1a1c17286b5052a)) (q (w 0x2eac5a0807700f6 0x246c39b8947115e 0xf643b6876b0432 0x18845d282c7058a) (w 0x209c4038823047e 0x2ac03188330f36 0x8c05481dd0202 0x2446f82b500de)))))) (q (q (q (q (q (w 0x73453b40238c5e 0x8c01286da80ef 0x2446f84c700de 0x51c0cd80be8013) (w 0x94c12a82d5165e 0x295404380628047 0x18843b588e50de6 0x3542bb8009000a)) (q (w 0x19e408281ca80f7 0x21e22884bf07ee 0x18d4043807b00dd 0x3f41fd407b92ba) (w 0x21e1e487b30a6a 0x1ec23281630cf2 0x2bcc347407b897e 0x182c472809e8153))) (q (q (w 0xa7c4fb82210dce 0x13403489270efe 0x245ba8679000a 0x2a41fd809f8c6a) (w 0x18c3188469097e 0x1124004863516ea 0x257431a857700f6 0xb404f8b8e8153)) (q (w 0x1ec0548009097e 0xb6037844912ba 0xfec026862d0175 0x1e3c37586930c42) (w 0x18d45ba806301c2 0x2400284bf016e 0x2fbc318807b08d2 0xb403d81a100de)))) (q (q (q (w 0x1845b28154813f 0xbfc1cd8c670c1e 0xaec4fb81d103b6 0x504493877f032e) (w 0x2741e485350286 0xb404f86790c6a 0x12fc004807b08d2 0x6ec310402d8c5e)) (q (w 0x3843c7869301c6 0x1ee00480630c62 0x2d40fe8b790acd 0x1ec0308c410316) (w 0x12bc016863517de 0x12fc23283f705fe 0x1ee037863112ba 0x267204fc8dd1881))) (q (q (w 0x3104191876502e2 0x27c37680970042 0x25743b882ff006a 0x1d8400484bf07ee) (w 0x1ec0e2802d08a2 0x27c45d893a812f 0x7140308187016a 0xbac3b0814b006a)) (q (w 0x12fc22883f71156 0xb403d80970122 0x12fc232808680c3 0x1840ee807b8cf2) (w 0x6341d58128810f 0x14d40a18141124e 0x19e425f809d0792 0x21c0ee806308d2))))) (q (q (q (q (w 0x6040d2408780c2 0x1dfc0b7860715ca 0x14d409a80d90042 0x6c00682eb1666) (w 0x71433c81cb1732 0xfdc030802d0ec2 0x2425f808708a2 0xbac0d9832e8123)) (q (w 0x12fc1fb88ab0296 0x181c0d2409788a2 0x1dfc0b78073015e 0x11c06c80210b16) (w 0x341758b330a6a 0x72c5cc801b0122 0x18433c8009012e 0xfdc0168761038a))) (q (q (w 0x3625f808708a2 0x1dc40818069124d 0x71425f80c500f6 0xb40308087001a) (w 0xb94545400d8c5e 0x277467540038006 0x14dc38582e68037 0xf6457d87390d62)) (q (w 0x208c10682c71756 0x26c41381eb100e 0x251c03187d50172 0x18843b6876b11ca) (w 0x18d40ee8333034e 0x86004800d01c6 0x15c43cd814d1051 0x136400d402d8822)))) (q (q (q (w 0x24ac4e2401b89a6 0xb2023c6590b8e 0x209c023878f0d26 0x84031801b0faa) (w 0x1bc0ee8009001a 0x338c44740099066 0x18bc004400d902e 0x13a4040837e8013)) (q (w 0xed2010c11b0037 0x5e2016c3d305f6 0x11e1918ab90ba2 0x1f52030c92b1881) (w 0x20ac41187ef04c2 0x14e442840699042 0x1ee52b879a80e7 0x20600387570e49))) (q (q (w 0x15c185807b103d 0x15544f58a890f72 0x834272876b0b12 0x3e41e9853919ce) (w 0x1f5440380e31046 0x2404088211056 0x1ee0b180630c6a 0x1c03d80c50db5)) (q (w 0x1bc3188833138a 0x208421f8826800f 0x1364003882680f7 0x1d41df408180c6) (w 0x1e421f87010a26 0x2084413882b032a 0x1cdc47287490d9a 0x1db43b5877311d6))))))) (q (q (q (q (q (q (w 0x58c2fd80070012 0x208a03ac0630102 0x8f411c814d028a 0xb045e687ef19b2) (w 0xb2c03f40798c42 0xeec08588070e2e 0x14542a982b506ae 0x231437884830a26)) (q (w 0x1d543a483eb005a 0x4ec393871d0e6e 0x23ec3c7878d0f22 0x1ee412d80e300f2) (w 0x14e42c488290c42 0xf4c2b8843f0b0e 0x209c415819503ba 0x20403180751042))) (q (q (w 0x58c2fd80070012 0x18bc318806f1066 0xb8c19a8082800f 0x2eac5a089a9014a) (w 0x123c1f583ed09aa 0xb602c8a828013 0x1f643ed84e501e5 0x18e1e98a4880b3)) (q (w 0x1d63ec83d10fb5 0x21f203cc26b01c9 0xd4203fc7ab089a 0x15c2aa408188ca) (w 0x8444c04083888e 0x1560418055041e 0x152043c0071061 0x20ac17683d10a72)))) (q (q (q (w 0x21c01b879b1046 0x18843b6890d11d6 0x1f5441080cd01c6 0x94c16888068123) (w 0xc740c5835d0126 0x177c2b2872b0a22 0x21c000807d15ca 0x38c310876d086e)) (q (w 0x1bc04887d5019a 0xfbc0c9805480fb 0x23ac02b815d1596 0x156310876d0dd2) (w 0x6c3b580590131 0x1f6c03a87d10c42 0x1406687eb0fb2 0x26202cc07d00d2))) (q (q (w 0x18843b688eb157a 0x2460668075800a 0xd8c00d803103cd 0x24200dc7a10f2e) (w 0x2cac01b801b00ae 0x1dac48686f3128e 0x33404386210eda 0x16403e8069000a)) (q (w 0x208403e8069043a 0x3145c7401b80de 0x1c10040318036 0x30b402a86a080b3) (w 0xab44868cdb09fa 0x26243be876d0556 0x1e7203ecc6504da 0x16403e80918b0e))))) (q (q (q (q (w 0x10dc5724059818a 0xc435780c500b2 0xc600d80c501a2 0x1f5c02cc15902f1) (w 0x1fa46328587172a 0x275c5c7407d800e 0x18843b6890d00fa 0x6c3ec8795088e)) (q (w 0x80203ec031000a 0x20c1e9815902f2 0x200c63a87af0416 0x1540484093800e) (w 0x12ac0ac86a102f2 0xab44868c2d172a 0x18843be876d0556 0x156002809318ca))) (q (q (w 0x6c02a8b1701a1 0x26202ac07d0062 0x2a243b688eb0322 0x275c3d7884500ae) (w 0x15c03a4091800e 0x1db4351809880eb 0x24403a879d1512 0x34403e8031000a)) (q (w 0x208400d805513ae 0x8342aa401b80de 0x1ebc40d826d00ae 0x2a32018c00718ea) (w 0xc403c857d147a 0x14e4041405587a6 0x1e6c1e98a3d102a 0x154021800516ea)))) (q (q (q (w 0x18ec31b87d50062 0x342002c4bb07a6 0x2082018c0cd066e 0x1bc00d8031000a) (w 0x460038010800b 0x200c00dc27700c9 0x44100800703ce 0x144338c75000e)) (q (w 0x1a2018c0070faa 0x15600287250036 0x1df412b82d118b1 0x2b94034818501de) (w 0xc4632800500aa 0x1560ac841e8063 0x15e003814d0401 0x19631086a30ed9))) (q (q (w 0x28c047837300aa 0x38c018805708ba 0x6b402a4031800a 0x23c3f883730416) (w 0x14e42c487bb0cd2 0x3c4422805b18ca 0xc4213844301f2 0xc600380050faa)) (q (w 0x13e2ef804f0131 0x28c07180650131 0x1560438031000a 0x177c65489d90241) (w 0x16e07c805480af 0x3c402b85890f75 0xc402a844300b6 0x14aa002c821000a)))))) (q (q (q (q (q (w 0x182427c81d912f2 0x11cc1e482090c22 0xc633985e30c6e 0x310a002c00500dd) (w 0x144e24055800e 0x174016400580de 0xb630a853d0a76 0x83c10889810221)) (q (w 0x275c4868b2b006e 0x1c310876d11d6 0xb451a882280af 0xdc63289d700ae) (w 0x23ac3ea808717c6 0x18843b686e9121a 0x33aa016c9c5000a 0x33c01d843f01e2))) (q (q (w 0x38c4108005005a 0x1bc650806f0db6 0xb61e481ec800b 0x2f3a020c0410c41) (w 0xe9a02bc8dd171a 0x9c0cf811716be 0x39c52b83510606 0x16e23283c9002e)) (q (w 0x69a02ec3c90101 0x19634986211256 0x7fc3b28057008d 0x31a02bc4650792) (w 0x1b342ee40038006 0x1394587891b0bee 0x1a64a388e507b2 0x1d62ac88230142)))) (q (q (q (w 0x46420a40798b52 0x1d41ec8b0f15ee 0x191c41180a1093a 0x1bbc4a388e500f2) (w 0x24342c3881f006e 0xdc02b86da806f 0x2d544134037800a 0xce40ee4075834e)) (q (w 0x177c30483af00ea 0x1440ba80150b46 0x24343a4882d006e 0x143b6876b0ee6) (w 0x1c04387250faa 0x18840508724802b 0xde2c3881f002a 0x1401b8057103d))) (q (q (w 0xde41685870e4a 0x207c03cc125034d 0x543108587006e 0x12200ac833000a) (w 0x24bc1fb8bcf13de 0x6145d68465086e 0xfda01bc149000e 0x3ac04c8b9713de)) (q (w 0x1260a4852d01ee 0xd42d185e118c9 0x134c0af815b17ce 0xf2401b85770092) (w 0x316436d805b08ca 0x201a01bc243000a 0x18843b680010486 0xdc36d8339034e))))) (q (q (q (q (w 0x5404380050faa 0x1604419882d0e4a 0xf640018baa8003 0x22ea001c8fb09b2) (w 0xe5c0c788f70446 0x14342f18867054a 0xc43d74015800e 0x18842c3843b108a)) (q (w 0x541ec8c8d0ed6 0x31d425d863b1036 0xfc200ac0070c6e 0xf64310876b191a) (w 0x211421c88670096 0x4415480150b0e 0x22642f1863718ea 0x43ea84bb000a))) (q (q (w 0x47c5724015800e 0x30f201bc00114ee 0x18dc6328a2b0c76 0x1943c0404b8976) (w 0x29dc57285e30096 0xde00a8001006e 0xf245888517106d 0xf64102860b0c22)) (q (w 0xfec1fe871d173a 0x2bf4466804d0a96 0x8142e2405b8dd6 0xc409481370c22) (w 0x109c02d88090792 0xd7c3c086930c42 0x19cc632804316ea 0x12ec2f186370c76)))) (q (q (q (w 0x542c380370faa 0x16e00380050002 0x672032c4f513b9 0x18dc31d8817001a) (w 0x147c032886307b2 0x12ec002805b12ba 0x3600a80010faa 0x10e40568b5f014d)) (q (w 0x1a4c3108427034e 0x142f1804b0f02 0x69c02040058002 0x15242f6806110c6) (w 0x21f425d8c650b6a 0x5340d3404192ba 0x1e04349862100fe 0x21f44ae80411456))) (q (q (w 0x5401b800d000a 0x20a42c080010976 0x1c2e240018ae2 0x3600382bc800b) (w 0xdba00ac00700a1 0x1c0c14037800e 0x1e003800a8083 0x33a000c00100dd)) (q (w 0x2e01d8c6d01e2 0x201dc4931099 0x1972000c06f01c6 0xf2025c4e9058e) (w 0x40b58167173a 0x42328114807b 0x16e045800080a3 0x6ac27c873f0611))))))))) (q (q (q (q (q (q (q (w 0x5c2f5835105d6 0x19cc1e4847314ae 0x1ea2030c00104fa 0x13c36e86a10596) (w 0x12c2db88f9043e 0x1ec43cc87a50f42 0x251c472876d121a 0xce40d386210ed6)) (q (w 0x1d5c000404f938a 0x9cc0a8872c80cb 0x4064807d80d6 0xd0c19e83fc80ff) (w 0x62c18e8425001e 0x10dc39580b30a22 0x7a040c0010bbe 0x30d425386cd0baa))) (q (q (w 0xa9c4198827047e 0x192441580f5100e 0x13c0408c2d18ca 0x2434472874900fe) (w 0x18843b6876b0ee6 0x17ec1998339034e 0x326200fc015138a 0x34c310876d121a)) (q (w 0x7c4e28ae913ae 0xf140e78360809f 0x14443058609040e 0x32642ef84370166) (w 0x1db44868be30b46 0x7c02781a70c42 0x271200ac015138a 0x2394019401f8672)))) (q (q (q (w 0x20cc0d386210ed6 0x20cc11f865c8067 0x69c310876b11ca 0x7e00a8577003e) (w 0x1e04349800b0c41 0x27144eb89c51932 0x2e00a8033003e 0x1a4c3108405034d)) (q (w 0x271463281750f02 0x2e00586370976 0x56000801b00f9 0x2e742dc8cad01d9) (w 0x62c028800f01ae 0x11940ff872b036a 0x322a00dc0010792 0x524024805102be))) (q (q (w 0x63200fc4650792 0x2c543d98535027e 0xb6a019c4650792 0x1d4c074852d03be) (w 0xf24028818b1916 0x10400f404f88ca 0x5400d801902fa 0x20ca00ac06508ca)) (q (w 0x31942e3801b929e 0x123418e80b30aca 0x2824061852d00be 0x504442808d0582) (w 0x9cc0da8151005e 0x271400583c908e6 0x126454f401f8002 0x3b401683d4805f))))) (q (q (q (q (w 0x26401786470b46 0xf242ef80b30a22 0x43a03ec01500ca 0x3ec36685d70362) (w 0x208c410804b07a2 0x23943aa8807054e 0x3d4310876d0ed6 0x20ac025c8330efa)) (q (w 0x1f46328c2d005e 0x1db44868065018a 0x5400f80d30c42 0x3b200ac9c50016) (w 0x3c5ce8cad020e 0x7fc2ef89d900a2 0x7e00083c908ca 0x1f65e78bbf0069))) (q (q (w 0x1e3c34980a10c41 0x3434419407f938a 0x20e4ec80508103 0x74c0838527001d) (w 0x2e740b582050c1a 0x1fc04085c70106 0x11940ff801500ae 0x44e2800b0792)) (q (w 0x11942f385b880af 0x75405e40818002 0x20407681ef03ae 0x1a6a040c0010792) (w 0x2f42d8815f03ae 0x5a404280490606 0x14462b83f70026 0xf2423281490bce)))) (q (q (q (w 0x25ec02840498002 0x1ac6568b9d040e 0x2f9c419408b8002 0x4ac084808f853e) (w 0x94296802709a6 0x40a08465173a 0x134c0478b3c804b 0x1194028852d02d2)) (q (w 0x123400d408f8002 0x2f3c0a08025011e 0xf24045860d0b8e 0x20402080488037) (w 0x2714005801500ae 0xd440de8028804b 0x11cc13e80171702 0xf2407682050bc2))) (q (q (w 0x1a441140298002 0x34c310876b0132 0x16444eb821d0052 0x2c4e285fb0ab2) (w 0x17c0604029804a 0x2e040be831d00fa 0x11cc13e801714ae 0x12a020c0010792)) (q (w 0x94069800b00b2 0x30b401b8049938a 0x18843b6882b121a 0x3194020805781a6) (w 0x9400589c50052 0x284c01088488053 0x1bcc03881e91242 0x1884686876b0fde)))))) (q (q (q (q (q (w 0x16e464780d300fe 0x15642c889d7043a 0x15dc00585fb138a 0x40148025002a) (w 0xd441c180048043 0x11cc13e80170356 0x15c002c0010792 0x271401485a30042)) (q (w 0xf52010c0250016 0x3b4059802d18d6 0x191a014c3c90bbe 0x1db4415890d0096) (w 0x2bdc022402d8c42 0x1163bd883311ca 0xb2025c02f185a 0x15e07c802d98ca))) (q (q (w 0x542bb80f10096 0x2c0108029004a 0x164016404b938a 0x34c010800b0052) (w 0xb64e280250096 0x16648680371859 0x34c310876d005a 0x9400580290096)) (q (w 0x1df2016c9c50042 0x6240b680f915be 0x57c0ad85350c0a 0xb644e2819f029e) (w 0x16e403381430b46 0x114323404b8002 0x168c2bb804b005e 0xb4078847300ae)))) (q (q (q (w 0x540128021138a 0x191a010c00b0792 0x18843b6890d006e 0x94078802101f2) (w 0x8601685a3138a 0x15dc4eb844f00e1 0x1dac37980150fde 0x9401080d30c42)) (q (w 0x1640244015938a 0x243432380151056 0x8406986210eda 0x2714012802d0b46) (w 0x48c4bc80dc802b 0x4bc0ec873f05ae 0x18441d6803109f2 0x47c10480470252))) (q (q (w 0x5431b85e30ce6 0x44e2800b0792 0x126401d400b9942 0x860d380de802b) (w 0x2e043800b0db5 0x96c4e28cfb0e49 0x1a8c41040258016 0x1e344868c990132)) (q (w 0x32408e823f14c6 0x21c00e8267029a 0x1b6c000800b18d2 0xb60128833138a) (w 0x323c02085b90009 0x7436d80058002 0x944e2802d18d2 0x29c2012cca10016))))) (q (q (q (q (w 0xf041a5830b1756 0x5c5d4813d006a 0x170c1f582f30e62 0x32643c08727075a) (w 0x32403180150c6e 0x9402d81a70976 0xbf4044402d8002 0x9c11a8023011a)) (q (w 0x33aa006c001001a 0x2af4026800d005a 0x32643c087270b86 0x2ea40d380c90976) (w 0x9402d83ad0c6e 0x2c12d81ab025a 0xeb402a8001002e 0x9403b8001004a))) (q (q (w 0x10c66e400d8002 0x25740068017804a 0x1c620400d801a 0x40068025075a) (w 0x1c3818017000f 0x6b46558806800f 0x21c6328039136a 0x1fca006c0250976)) (q (w 0x8ec08987f90012 0x121403d8095150e 0x2c0438015047e 0x2601284bb00c6) (w 0x1cc56a803f0765 0x18c24280090d6a 0x342ac814d047e 0x1c9c39887090e92)))) (q (q (q (w 0x543c0877b0f0a 0x3194064817500f6 0x9425d863700c2 0x41998007010e) (w 0x7c2003c6db1942 0x2acc0da812705aa 0x1c0128c6904b6 0x29dc0038ae50016)) (q (w 0xeb44e24007800e 0x1c012801d04de 0x1e36d80010016 0x18fc00340098486) (w 0x406488208017 0x18844878c2c801b 0xd640638822802b 0x13bc415872f0f1a))) (q (q (w 0x13640058c65178e 0x15c44e2814d104e 0x20cc199800d07a6 0x2712006c6db0012) (w 0x21c36d800d000a 0x6d41688884800b 0x40038ab3001b 0x209c0018822802f)) (q (w 0x26c03a81eb071a 0x1cdc47289470e92 0x18843b6876b0ee6 0x156407881a70042) (w 0xccc003828d1566 0x14004801718d2 0xe0028ae51066 0x14559800d0001))))))) (q (q (q (q (q (w 0x10b454c400d800e 0xa46324017953e 0x315c00040218b46 0x2e2416081328047) (w 0x14a428d801b01b6 0x184c0b48c65179e 0x41c60c80290c1a 0x7fc0118b9d097a)) (q (w 0xf2423980070116 0x403580050006 0x294a00dc0051566 0xbc0108647002e) (w 0x6c6348ab301e2 0xc0028009001a 0x14008800515ca 0xc31d80068007))) (q (q (w 0x160b380008007 0x2006c1690001 0xac400040118566 0x6e1178000802f) (w 0x2010c2330001 0x1b400040238452 0xa658f8000804b 0x2016cb1d0001)) (q (w 0x3c000402f9832 0x608a8000801f 0x4a001c0031941 0xc601081b9004a) (w 0x2e52017c025005d 0x90c24c80b10aa6 0x1db448688eb000e 0x7c02940358c42)))) (q (q (q (w 0xc4e28065003a 0xc00e8052803f 0x89401780268073 0x5cc0dc80330bfa) (w 0x7fc002817f0bca 0x11941e480510106 0xce4032801f0072 0x12344e28003000e)) (q (w 0x271200fc0090db6 0x180c0d1402780f2 0xac041802302fe 0x4dc25e803d07f2) (w 0xb400b80110606 0x464e28003000e 0x4002817f0061 0x600889c5000e))) (q (q (w 0x84007817f0371 0x42608b9d007a 0x9c1e481ff0022 0x740058015084e) (w 0x2714001800700ca 0x2082000c6db003e 0xc069801d006a 0x27140008437138a)) (q (w 0x7401b8014800b 0x19400189c501a6 0x27140008009000a 0x665080070c76) (w 0x69c00a84930929 0x4001826f0016 0x14e42ab40058012 0x1e040ab874f0196))))) (q (q (q (w 0x12341fa86470042 0xbcc181804f005a 0x14232805d02fa 0x644e280070672) (w 0x2c6328ae514ee 0x4a008c0010006 0x6c012800f001a 0x7fc181802d0052)) (q (w 0x1423283c900ba 0x1c00880850672 0x29dc0018019138a 0x22002c00115ca) (w 0x2a7c13780150932 0xc005800501a6 0x1bc0438001138a 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h64 h96 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2457642 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1187 u8 8) u32 32),Z2170,Z2893⟩,⟨⟨Z493,Z4145,Z493,Z493⟩,Z1417,Z2283,Z3317⟩,⟨(R u70 Z674 70),Z1724,Z2425,Z3593⟩,⟨Z929,(R u70 Z1949 70),(R u52 (R u50 Z2658 50) 52),Z3876⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4091 u32 32) u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1292 u58 58),(R (R Z2220 u105 105) u123 123),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z526 u67 67),Z4167,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1486,Z2340,Z3372⟩,⟨(R u71 Z717 71),Z1778,Z2469,Z3703⟩,⟨Z994,(R u71 Z1994 71),(R Z2749 u113 113),Z4022⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4109,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1344 u59 59),Z2236,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z575,Z1534,Z2368,Z3430⟩,⟨Z772,Z1829,(R u57 Z2502 57),Z3756⟩,⟨(R Z1056 u69 69),Z2043,(R Z2800 u114 114),Z4039⟩⟩,⟨⟨⟨Z451,Z4127,Z451,Z451⟩,Z1379,Z2258,(R u125 Z3239 125)⟩,⟨(R Z631 u69 69),Z1640,Z2390,Z3524⟩,⟨(R u50 Z858 50),(R Z1900 u69 69),(R Z2620 u59 59),Z3835⟩,⟨Z1105,(R u57 Z2083 57),Z2836,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1213 u72 72) u96 96),Z2185,(R Z2906 u116 116)⟩,⟨⟨Z503,Z4155,Z503,Z503⟩,(R Z1426 u96 96),(R u125 Z2305 125),Z3321⟩,⟨Z682,(R (R Z1744 u66 66) u114 114),Z2433,Z3620⟩,⟨Z937,(R u7 Z1962 7),(R u52 (R u50 Z2662 50) 52),Z3880⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4096 u32 32) u96 96),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1307,Z2224,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z532,Z1491,Z2345,Z3378⟩,⟨(R u71 Z726 71),Z1786,Z2477,Z3713⟩,⟨(R Z1002 u116 116),(R u71 Z2003 71),(R u50 Z2758 50),Z4027⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4113,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1348 u59 59),Z2240,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z579,Z1552,Z2374,Z3439⟩,⟨(R (R Z791 u72 72) u96 96),(R Z1846 u116 116),(R u52 (R u50 Z2542 50) 52),Z3762⟩,⟨(R u6 Z1074 6),Z2054,Z2807,Z4044⟩⟩,⟨⟨⟨Z460,Z4131,Z460,Z460⟩,Z1389,Z2262,(R u125 Z3252 125)⟩,⟨(R u6 Z642 6),(R u1 Z1659 1),Z2401,Z3564⟩,⟨Z876,(R Z1904 u69 69),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3854⟩,⟨(R u7 Z1129 7),Z2135,Z2840,Z4061⟩⟩⟩,⟨⟨⟨⟨Z161,Z4082,Z161,Z161⟩,(R u57 Z1226 57),(R Z2195 u59 59),(R Z2910 u116 116)⟩,⟨⟨Z510,Z4159,Z510,Z510⟩,Z1433,Z2331,Z3331⟩,⟨(R u7 Z695 7),Z1754,Z2439,Z3663⟩,⟨(R Z947 u67 67),(R u7 Z1971 7),Z2700,Z3885⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4100 u32 32) u96 96),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1319 u89 89) u122 122),Z2228,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z552,Z1512,Z2356,Z3385⟩,⟨(R u71 Z732 71),(R Z1798 u67 67),Z2485,Z3719⟩,⟨Z1019,Z2016,Z2767,Z4031⟩⟩,⟨⟨⟨Z431,Z4118,Z431,Z431⟩,(R (R Z1370 u89 89) u123 123),Z2250,(R u125 Z3187 125)⟩,⟨Z599,Z1572,Z2380,Z3446⟩,⟨(R u65 Z821 65),(R Z1851 u116 116),(R u50 Z2551 50),Z3787⟩,⟨(R u70 Z1091 70),(R u57 Z2067 57),Z2815,Z4048⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4136,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1403,Z2266,Z3296⟩,⟨(R u6 Z650 6),(R (R Z1687 u105 105) u113 113),Z2412,Z3570⟩,⟨(R (R Z897 u66 66) u114 114),(R u6 Z1918 6),(R u52 (R u50 Z2649 50) 52),Z3861⟩,⟨(R u71 Z1144 71),(R Z2143 u58 58),Z2845,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4087,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 Z1234 57),Z2205,(R u57 Z2928 57)⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,(R Z1451 u61 61),Z2335,Z3339⟩,⟨(R u7 Z703 7),Z1773,(R Z2460 u64 64),Z3690⟩,⟨Z979,(R u7 Z1977 7),(R Z2721 u61 61),Z4018⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4104,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1323,Z2232,(R u125 (R u121 Z3143 121) 125)⟩,⟨Z560,Z1526,Z2361,Z3415⟩,⟨Z752,(R u52 Z1805 52),(R u57 (R u50 Z2493 50) 57),Z3735⟩,⟨Z1035,Z2028,Z2782,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨⟨Z440,Z4122,Z440,Z440⟩,(R (R Z1374 u89 89) u123 123),Z2254,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z610,(R Z1582 u96 96),Z2385,Z3501⟩,⟨Z847,Z1869,Z2594,Z3823⟩,⟨(R u70 Z1099 70),(R u57 Z2076 57),Z2823,Z4052⟩⟩,⟨⟨⟨Z480,Z4141,Z480,Z480⟩,Z1410,Z2271,Z3304⟩,⟨(R u70 Z664 70),(R u50 Z1707 50),Z2416,Z3578⟩,⟨Z916,(R u70 Z1935 70),(R u52 Z2654 52),Z3868⟩,⟨(R u71 Z1153 71),(R Z2165 u105 105),Z2858,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4075,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1196,Z2171,Z2894⟩,⟨⟨(R Z495 u3 3),Z4146,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1421,(R Z2297 u61 61),Z3318⟩,⟨(R u70 Z676 70),Z1730,Z2427,Z3602⟩,⟨Z931,(R u70 Z1950 70),(R u52 (R u50 Z2659 50) 52),Z3877⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4092 u32 32) u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1293 u58 58),(R Z2221 u123 123),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z527,Z1487,Z2341,Z3373⟩,⟨(R u71 Z720 71),Z1780,Z2472,Z3707⟩,⟨(R Z999 u116 116),(R u71 Z1997 71),Z2753,Z4023⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4110,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1345 u59 59),Z2237,(R u125 Z3155 125)⟩,⟨Z576,Z1547,Z2369,Z3433⟩,⟨Z778,Z1830,(R u57 Z2503 57),Z3758⟩,⟨(R u6 Z1063 6),Z2045,(R Z2801 u114 114),Z4040⟩⟩,⟨⟨⟨Z454,Z4128,Z454,Z454⟩,Z1383,Z2259,(R u125 Z3240 125)⟩,⟨(R u6 Z635 6),(R u1 Z1644 1),Z2392,Z3546⟩,⟨(R u50 Z860 50),(R Z1901 u69 69),Z2639,Z3837⟩,⟨(R u7 Z1124 7),Z2086,Z2837,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1220 57),(R Z2191 u59 59),(R Z2907 u116 116)⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,(R Z1427 u96 96),(R Z2324 u105 105),Z3325⟩,⟨(R u7 Z688 7),Z1746,Z2434,Z3645⟩,⟨Z939,(R u7 Z1965 7),(R u52 (R u50 Z2663 50) 52),Z3881⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z4097 u32 32) u96 96),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1309,Z2225,(R (R Z3103 u116 116) u123 123)⟩,⟨Z543,Z1499,Z2346,Z3380⟩,⟨(R u71 Z727 71),Z1789,Z2482,Z3715⟩,⟨(R Z1003 u116 116),(R u71 Z2004 71),Z2761,Z4028⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4114,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1353,Z2241,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z580,Z1553,Z2376,Z3441⟩,⟨(R u1 Z798 1),(R Z1848 u116 116),(R u52 (R u50 Z2545 50) 52),Z3763⟩,⟨(R u6 Z1076 6),(R Z2059 u72 72),Z2808,Z4045⟩⟩,⟨⟨⟨Z463,Z4132,Z463,Z463⟩,Z1390,Z2263,(R Z3262 u123 123)⟩,⟨(R u6 Z644 6),(R u65 Z1670 65),Z2409,Z3566⟩,⟨Z882,(R u6 Z1909 6),(R (R Z2645 u116 116) u123 123),Z3858⟩,⟨(R u7 Z1130 7),(R Z2138 u58 58),Z2841,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4084,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u57 Z1229 57),(R Z2196 u59 59),(R Z2911 u116 116)⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,Z1434,Z2332,Z3333⟩,⟨(R u7 Z697 7),Z1760,(R Z2456 u64 64),Z3666⟩,⟨Z951,(R u7 Z1973 7),Z2707,Z4015⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4101 u32 32) u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1320 u89 89) u122 122),Z2229,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z553,Z1513,Z2357,Z3386⟩,⟨Z735,Z1799,Z2486,Z3722⟩,⟨Z1022,Z2019,Z2768,Z4032⟩⟩,⟨⟨⟨Z433,Z4119,Z433,Z433⟩,(R (R Z1371 u89 89) u123 123),Z2251,(R u125 Z3193 125)⟩,⟨(R Z601 u5 5),Z1578,Z2382,Z3469⟩,⟨(R u65 Z830 65),Z1852,(R u52 (R u50 Z2553 50) 52),Z3801⟩,⟨(R u70 Z1093 70),(R u57 Z2070 57),Z2817,Z4049⟩⟩,⟨⟨⟨Z474,Z4137,Z474,Z474⟩,Z1404,Z2267,Z3298⟩,⟨(R u6 Z651 6),Z1693,Z2413,Z3572⟩,⟨Z898,(R u6 Z1921 6),(R u52 (R u50 Z2650 50) 52),Z3863⟩,⟨(R u71 Z1146 71),Z2156,Z2849,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4088,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1269,Z2214,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z521 u67 67),Z4164,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1453 u61 61),Z2336,Z3341⟩,⟨(R u7 Z704 7),Z1774,Z2464,Z3696⟩,⟨Z980,(R u7 Z1978 7),(R Z2722 u61 61),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4105,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1325,Z2233,(R u125 (R u121 Z3144 121) 125)⟩,⟨Z564,(R Z1528 u96 96),Z2362,Z3417⟩,⟨(R (R Z760 u8 8) u32 32),(R u52 Z1819 52),(R u57 (R u50 Z2496 50) 57),Z3737⟩,⟨Z1043,(R Z2034 u8 8),Z2783,Z4036⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4123,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1375,Z2255,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z618,(R Z1583 u96 96),Z2387,Z3512⟩,⟨(R u50 Z849 50),(R Z1874 u5 5),(R u52 Z2598 52),Z3824⟩,⟨(R u70 Z1100 70),(R u57 Z2078 57),Z2824,Z4053⟩⟩,⟨⟨⟨Z481,Z4142,Z481,Z481⟩,Z1411,Z2273,Z3307⟩,⟨(R u70 Z667 70),(R u50 Z1710 50),Z2418,Z3579⟩,⟨(R Z924 u3 3),(R u70 Z1938 70),(R u52 Z2655 52),Z3873⟩,⟨(R u71 Z1155 71),(R (R Z2166 u105 105) u122 122),Z2859,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4076,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1202,Z2174,Z2900⟩,⟨⟨(R Z500 u3 3),Z4153,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1422 u96 96),(R Z2299 u61 61),Z3319⟩,⟨(R u70 Z677 70),(R (R Z1742 u66 66) u114 114),Z2430,Z3610⟩,⟨Z933,(R u70 Z1951 70),(R u52 (R u50 Z2660 50) 52),Z3878⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4093 u32 32) u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1294 u58 58),(R (R Z2222 u105 105) u123 123),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z528,Z1488,Z2342,Z3375⟩,⟨(R u71 Z721 71),Z1783,Z2473,Z3708⟩,⟨(R Z1000 u116 116),(R u71 Z2000 71),(R u50 Z2754 50),Z4024⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4111,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1346 u59 59),Z2238,Z3158⟩,⟨Z577,Z1549,Z2371,Z3434⟩,⟨(R (R Z786 u72 72) u96 96),Z1834,(R u57 Z2505 57),Z3759⟩,⟨(R u6 Z1067 6),Z2049,(R Z2804 u114 114),Z4042⟩⟩,⟨⟨⟨Z457,Z4129,Z457,Z457⟩,Z1384,Z2260,(R u125 Z3241 125)⟩,⟨(R u6 Z638 6),(R u1 Z1653 1),Z2394,Z3550⟩,⟨Z872,(R Z1902 u69 69),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3840⟩,⟨(R u7 Z1126 7),Z2117,Z2838,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4080,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1223 57),(R Z2193 u59 59),(R Z2908 u116 116)⟩,⟨⟨Z506,Z4157,Z506,Z506⟩,Z1428,Z2329,Z3327⟩,⟨(R u7 Z691 7),Z1748,Z2435,Z3651⟩,⟨Z942,(R u7 Z1967 7),(R u52 Z2666 52),Z3882⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4098 u32 32) u96 96),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1317 u89 89) u122 122),Z2226,(R (R Z3104 u116 116) u122 122)⟩,⟨Z550,Z1500,Z2348,Z3382⟩,⟨(R u71 Z729 71),(R Z1794 u67 67),Z2483,Z3716⟩,⟨Z1006,Z2005,Z2762,Z4029⟩⟩,⟨⟨⟨Z421,Z4115,Z421,Z421⟩,Z1356,Z2242,(R (R Z3183 u58 58) u61 61)⟩,⟨Z590,(R Z1555 u32 32),Z2378,Z3443⟩,⟨(R u1 Z804 1),(R Z1849 u116 116),(R u50 Z2547 50),Z3776⟩,⟨(R u6 Z1077 6),(R Z2061 u72 72),Z2811,Z4046⟩⟩,⟨⟨⟨Z466,Z4134,Z466,Z466⟩,Z1391,Z2264,Z3291⟩,⟨(R u6 Z647 6),(R u65 Z1673 65),Z2410,Z3568⟩,⟨(R (R Z894 u66 66) u114 114),(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123),Z3859⟩,⟨(R u71 Z1139 71),(R Z2140 u58 58),Z2843,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4085,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u57 Z1231 57),Z2201,(R u57 Z2926 57)⟩,⟨⟨Z513,Z4161,Z513,Z513⟩,Z1440,Z2333,Z3335⟩,⟨(R u7 Z700 7),Z1763,(R Z2458 u64 64),Z3670⟩,⟨Z972,(R u7 Z1974 7),Z2712,Z4016⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4102,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1321 u122 122),Z2230,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z556,Z1514,Z2359,Z3388⟩,⟨Z739,Z1800,Z2487,Z3724⟩,⟨(R Z1027 u5 5),Z2022,(R u50 Z2770 50),Z4033⟩⟩,⟨⟨⟨Z434,Z4120,Z434,Z434⟩,(R (R Z1372 u89 89) u123 123),Z2252,(R Z3210 u122 122)⟩,⟨(R Z602 u5 5),Z1579,Z2383,Z3470⟩,⟨(R (R Z840 u89 89) u113 113),Z1860,(R u52 (R u50 Z2557 50) 52),Z3803⟩,⟨(R u70 Z1095 70),(R u57 Z2072 57),Z2820,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨⟨Z477,Z4138,Z477,Z477⟩,Z1405,Z2268,Z3301⟩,⟨(R u6 Z653 6),(R u50 Z1701 50),Z2414,Z3574⟩,⟨Z907,(R u6 Z1924 6),(R u52 (R u50 Z2651 50) 52),Z3864⟩,⟨(R u71 Z1148 71),Z2161,Z2850,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4089,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1275,(R (R Z2217 u105 105) u123 123),Z3052⟩,⟨⟨(R Z522 u67 67),Z4165,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1475 u89 89),Z2337,Z3352⟩,⟨(R u7 Z706 7),Z1775,Z2466,Z3697⟩,⟨Z982,(R u71 Z1991 71),(R Z2724 u61 61),Z4020⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4107,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1328,Z2234,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z570,(R Z1531 u96 96),Z2366,Z3422⟩,⟨Z766,Z1826,(R u57 (R u50 Z2497 50) 57),Z3739⟩,⟨(R Z1051 u69 69),Z2038,Z2793,Z4037⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4124,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1377,Z2256,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z619,(R Z1584 u96 96),Z2388,Z3517⟩,⟨(R u50 Z854 50),(R Z1875 u5 5),(R u52 Z2600 52),Z3830⟩,⟨(R u70 Z1102 70),(R u57 Z2080 57),Z2829,Z4054⟩⟩,⟨⟨⟨Z484,Z4143,Z484,Z484⟩,Z1415,Z2276,(R Z3313 u96 96)⟩,⟨(R u70 Z670 70),Z1720,Z2419,Z3589⟩,⟨Z926,(R u70 Z1944 70),(R u52 Z2656 52),Z3874⟩,⟨(R u71 Z1156 71),(R (R Z2167 u105 105) u122 122),Z2887,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4077 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R Z1210 u72 72) u96 96),Z2183,Z2901⟩,⟨⟨Z501,Z4154,Z501,Z501⟩,(R Z1423 u96 96),(R Z2302 u61 61),Z3320⟩,⟨(R u70 Z679 70),(R (R Z1743 u66 66) u114 114),Z2432,Z3613⟩,⟨Z935,Z1952,(R u52 (R u50 Z2661 50) 52),Z3879⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4094 u32 32) u96 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1306,Z2223,(R (R Z3101 u122 122) u123 123)⟩,⟨Z530,Z1490,Z2343,Z3376⟩,⟨(R u71 Z723 71),Z1784,Z2474,Z3710⟩,⟨(R Z1001 u116 116),(R u71 Z2002 71),Z2755,Z4026⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4112,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1347 u59 59),Z2239,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z578,Z1550,Z2372,Z3437⟩,⟨(R (R Z789 u72 72) u96 96),Z1838,(R u57 Z2506 57),Z3760⟩,⟨(R u6 Z1073 6),Z2051,Z2806,Z4043⟩⟩,⟨⟨⟨Z459,Z4130,Z459,Z459⟩,Z1385,Z2261,Z3245⟩,⟨(R u6 Z641 6),(R u1 Z1656 1),Z2399,Z3563⟩,⟨Z873,(R Z1903 u69 69),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3841⟩,⟨(R u7 Z1127 7),Z2124,Z2839,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4081,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1225 57),(R Z2194 u59 59),Z2909⟩,⟨⟨Z507,Z4158,Z507,Z507⟩,Z1431,Z2330,Z3328⟩,⟨(R u7 Z694 7),Z1751,Z2436,Z3661⟩,⟨(R Z945 u67 67),(R u7 Z1968 7),(R u52 Z2667 52),Z3883⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4099 u32 32) u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1318 u89 89) u122 122),Z2227,(R u125 (R u121 Z3132 121) 125)⟩,⟨Z551,(R Z1502 u32 32),Z2351,Z3384⟩,⟨(R u71 Z730 71),(R Z1795 u67 67),Z2484,Z3718⟩,⟨Z1013,Z2011,(R u50 Z2764 50),Z4030⟩⟩,⟨⟨⟨Z424,Z4117,Z424,Z424⟩,Z1365,Z2243,(R u125 Z3186 125)⟩,⟨Z596,Z1571,Z2379,Z3445⟩,⟨(R u1 Z811 1),(R Z1850 u116 116),(R u50 Z2548 50),Z3778⟩,⟨(R u70 Z1086 70),(R Z2062 u72 72),Z2814,Z4047⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4135,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1395,Z2265,Z3295⟩,⟨(R u6 Z648 6),(R u65 Z1679 65),Z2411,Z3569⟩,⟨(R (R Z896 u66 66) u114 114),(R u6 Z1915 6),(R u52 (R u50 Z2648 50) 52),Z3860⟩,⟨(R u71 Z1142 71),(R Z2141 u58 58),Z2844,(R (R Z4064 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4086,Z187,Z187⟩,(R u57 Z1232 57),Z2203,(R u57 Z2927 57)⟩,⟨⟨Z516,Z4162,Z516,Z516⟩,(R Z1450 u61 61),Z2334,Z3337⟩,⟨(R u7 Z701 7),(R Z1769 u3 3),(R Z2459 u64 64),Z3689⟩,⟨Z978,(R u7 Z1976 7),Z2713,Z4017⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4103,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1322,Z2231,(R u125 (R u121 Z3142 121) 125)⟩,⟨Z557,Z1525,Z2360,Z3390⟩,⟨Z746,Z1804,(R u57 (R u50 Z2490 50) 57),Z3733⟩,⟨Z1031,Z2025,(R u50 Z2771 50),Z4034⟩⟩,⟨⟨⟨Z437,Z4121,Z437,Z437⟩,(R Z1373 u123 123),Z2253,Z3211⟩,⟨Z607,(R Z1581 u96 96),Z2384,Z3472⟩,⟨Z845,Z1866,(R (R u50 Z2566 50) u58 58),Z3806⟩,⟨(R u70 Z1097 70),(R u57 Z2074 57),Z2821,Z4051⟩⟩,⟨⟨⟨Z478,Z4139,Z478,Z478⟩,Z1409,Z2269,Z3302⟩,⟨(R u70 Z661 70),Z1704,Z2415,Z3575⟩,⟨Z913,(R u6 Z1925 6),(R u52 Z2653 52),Z3866⟩,⟨(R u71 Z1152 71),(R (R Z2164 u105 105) u122 122),Z2856,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4090 u32 32) u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1291 u58 58),(R (R Z2219 u105 105) u123 123),(R u52 Z3072 52)⟩,⟨⟨(R Z524 u67 67),Z4166,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1481,Z2339,Z3353⟩,⟨(R u71 Z714 71),Z1777,Z2467,Z3701⟩,⟨Z985,(R u71 Z1993 71),(R Z2726 u61 61),Z4021⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4108,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1334,Z2235,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z574,(R Z1533 u96 96),Z2367,Z3427⟩,⟨Z769,Z1827,(R u57 Z2499 57),Z3746⟩,⟨(R Z1053 u69 69),Z2042,Z2794,Z4038⟩⟩,⟨⟨⟨Z450,Z4126,Z450,Z450⟩,Z1378,Z2257,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z627 u69 69),(R Z1585 u96 96),Z2389,Z3522⟩,⟨Z856,Z1883,Z2613,Z3833⟩,⟨(R u70 Z1103 70),(R u57 Z2081 57),Z2833,Z4055⟩⟩,⟨⟨⟨Z490,Z4144,Z490,Z490⟩,Z1416,Z2278,(R Z3314 u96 96)⟩,⟨(R u70 Z673 70),Z1721,Z2421,Z3591⟩,⟨Z928,(R u70 Z1947 70),(R u52 Z2657 52),Z3875⟩,⟨Z1158,(R (R Z2168 u105 105) u122 122),Z2888,Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
