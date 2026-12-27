import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 16107044948) (lf 17314136068) (lf 17314136068)) (lf 3825655861) (lf 53332690051105) (lf 3375401)) (node (lf 1237015) (lf 15235342531) (lf 130857387475110) (lf 3514795)) (node (lf 1324114368224616454) (lf 13758980293) (lf 140203907735787) (lf 1089620)) (node (lf 1369121227708629008) (lf 122610110881991) (lf 70926889492573) (lf 98967321215016))) (node (node (node (lf 1613957) (lf 16644833376) (lf 1613957) (lf 1613957)) (lf 417835) (lf 1013431976714698912) (lf 3506485)) (node (lf 10330573028833030750216) (lf 1468229558448218118) (lf 13355938164705535475754) (lf 3309935)) (node (lf 57727649128487) (lf 14966972615) (lf 9372022478413690945710) (lf 1187847)) (node (lf 12148170915) (lf 5973401673) (lf 14093889002892771967038) (lf 109963242962996))) (node (node (node (lf 1207006484530069508) (lf 138554169589866) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 1135012671898681500) (lf 8634112179769926238370) (lf 3227975)) (node (lf 123705863954589) (lf 57729259987013) (lf 68726792478797) (lf 3219847)) (node (lf 95669055742114) (lf 8265082710607389065360) (lf 132507124760752) (lf 15033491552)) (node (lf 103916265447573) (lf 6510321749) (lf 3219847) (lf 125356540198966))) (node (node (lf 401425) (lf 106115691421881) (lf 1892455) (lf 3490133)) (node (lf 29140078370853) (lf 972891882211803272) (lf 132507057823949) (lf 1105925)) (node (lf 12684992677) (lf 12544200349672429617172) (lf 8523800679) (lf 1572881)) (node (lf 93696104730989123407855654) (lf 69825498701911) (lf 3162383) (lf 16913006716)))) (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 101717107974313) (lf 106390194929471084095537232) (lf 3506473)) (node (lf 118208171532435) (lf 46734412161093) (lf 57731273498665) (lf 3457381)) (node (lf 127005875314855) (lf 14832771277) (lf 140203907735759) (lf 15033475168)) (node (lf 132504104607919) (lf 122609976533143) (lf 1711436585126035516) (lf 11274977320))) (node (node (node (lf 319495) (lf 128658162139236) (lf 319495) (lf 319495)) (lf 8389107765) (lf 6913040483) (lf 3424567)) (node (lf 12684861589) (lf 118211393167559) (lf 9224444023324234498218) (lf 3457393)) (node (lf 89464347826477860678565896) (lf 1712209) (lf 111225898279995991999184944) (lf 12080021511)) (node (lf 819754100241744018) (lf 6510288969) (lf 140204511707358) (lf 125356405981236))) (node (node (node (lf 918828892453732484) (lf 139654083887216) (lf 918828892453732484) (lf 918828892453732484)) (lf 8523341879) (lf 55531981545509) (lf 3424585)) (node (lf 1008894837821505680) (lf 99135754491495030974873608) (lf 68727060930605) (lf 3441021)) (node (lf 7315234859) (lf 5839167571) (lf 974899) (lf 15436144742)) (node (lf 828761849185206420) (lf 53332555767885) (lf 3350935) (lf 16644489270))) (node (node (lf 1712273) (lf 106115557171377) (lf 61029808365639) (lf 3424599)) (node (lf 10773132750418941878276) (lf 113263389532354) (lf 139104127590605) (lf 1187845)) (node (lf 11879702695) (lf 52232641470487) (lf 7986798647) (lf 14362001425)) (node (lf 93696104730988573316399126) (lf 123710025162911) (lf 3326223) (lf 123158724870216)))) (node (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (lf 136902151184565) (lf 106390194929469984315408416) (lf 3522861)) (node (lf 963857191810515078) (lf 11953940561512800755716) (lf 62129454227529) (lf 3408231)) (node (lf 127005875364007) (lf 15906611405) (lf 140203773485263) (lf 15436128358)) (node (lf 8855234388183685070992) (lf 999917878962077846) (lf 139105000063164) (lf 126455112319016))) (node (node (node (lf 1368199) (lf 139653278580836) (lf 1368199) (lf 1368199)) (lf 106115557138589) (lf 15772459235) (lf 3359035)) (node (lf 12819112095) (lf 127008023044291) (lf 9224444022773874507946) (lf 3391859)) (node (lf 101716705222821) (lf 62128917192777) (lf 111225898279994892218925104) (lf 1572871)) (node (lf 11363464596172608782372) (lf 136904298930377) (lf 1148555359906676926) (lf 16644472884))) (node (node (lf 1695879) (lf 140200686117039) (lf 13134568224772871192612) (lf 3244363)) (node (lf 11476967587) (lf 114912455614661) (lf 132507057873125) (lf 3359103)) (node (lf 4094009381) (lf 14430134419) (lf 1666396739890462770) (lf 2031623)) (node (lf 34638441930775) (lf 139103322218701) (lf 3514795) (lf 1572948))) (node (node (lf 12013723795) (lf 869299194036617376) (lf 108203214755541699262988326) (lf 3359067)) (node (lf 125906229502117) (lf 5167996997) (lf 9298226494919463764140) (lf 12080021509)) (node (lf 12819226795) (lf 103366625961301253300994070) (lf 16711876792) (lf 15301640209)) (node (lf 101717107859607) (lf 140202699579551) (lf 3424537) (lf 131954818023496)))) (node (node (node (node (lf 565253) (lf 125359358771296) (lf 565253) (lf 565253)) (lf 516157) (lf 123709890961617) (lf 3375413)) (node (lf 3825475607) (lf 1026932878448541828) (lf 1925227) (lf 3539303)) (node (lf 8486322024707362447494) (lf 16040730831) (lf 9372026984762366017742) (lf 2031621)) (node (lf 3691421747) (lf 48934106603593) (lf 70927023726687) (lf 138549740404776))) (node (node (node (lf 900799099506311300) (lf 138553901154406) (lf 900799099506311300) (lf 900799099506311300)) (lf 139100905971885) (lf 15504007363) (lf 3547567)) (node (lf 14966841503) (lf 8486466157489704943750) (lf 62129722712141) (lf 3539315)) (node (lf 828759099802157192) (lf 132505178595529) (lf 132507124990160) (lf 688135)) (node (lf 11363464596172608667668) (lf 6376022091) (lf 70926889525345) (lf 109963377180726))) (node (node (lf 927837191354318982) (lf 864796144030826654) (lf 129757741858980) (lf 3375445)) (node (lf 15235080355) (lf 119310502109321) (lf 130307900350637) (lf 3473791)) (node (lf 15906218155) (lf 102762089264516544363790356) (lf 1859795) (lf 11275477032)) (node (lf 34638307680279) (lf 138553499295900) (lf 3195149) (lf 15436611686))) (node (node (lf 5704687637) (lf 14161584323) (lf 131407143297191) (lf 3408225)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 69826572574823) (lf 1572869)) (node (lf 16040583343) (lf 103367511432038389123694614) (lf 16980599019) (lf 16107315312)) (node (lf 855785096552431766) (lf 1144037465621381278) (lf 3211553) (lf 15033172052))))) (node (node (node (node (node (lf 1204359) (lf 2031700) (lf 1204359) (lf 1204359)) (lf 3825655849) (lf 70925010329689) (lf 3408169)) (node (lf 5838921751) (lf 14161633475) (lf 1071983720075411622) (lf 3375461)) (node (lf 1324114369164140550) (lf 14832738507) (lf 140203907735783) (lf 14362001413)) (node (lf 1369155862660481040) (lf 122610110881943) (lf 1711438235534458972) (lf 100066832859176))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 1414164371881738282) (lf 1013431976446263456) (lf 3522869)) (node (lf 10330573028833030733832) (lf 1468229559387742214) (lf 131407546245323) (lf 3375473)) (node (lf 89462576903014139050622984) (lf 16040714439) (lf 1974385) (lf 1105937)) (node (lf 12148170899) (lf 53332287332425) (lf 14093884494345342271550) (lf 12080283700))) (node (node (node (lf 1417373) (lf 139653681234026) (lf 1417373) (lf 1417373)) (lf 1135012671898615964) (lf 1876069) (lf 3342663)) (node (lf 123708011454623) (lf 40136939708425) (lf 68726792478765) (lf 3375485)) (node (lf 128654538801323) (lf 8855378520966094717072) (lf 132506990543024) (lf 15301640199)) (node (lf 101716973625493) (lf 8389402717) (lf 3227907) (lf 126456051843126))) (node (node (lf 663569) (lf 106115691421873) (lf 57731273482279) (lf 3539285)) (node (lf 55528357437477) (lf 1663051) (lf 132507057823917) (lf 1089543)) (node (lf 15906218149) (lf 1761367) (lf 8523800663) (lf 13422362641)) (node (lf 93696104730989123407855638) (lf 8523604055) (lf 3211535) (lf 17047224446)))) (node (node (node (node (lf 1597587) (lf 125358687682646) (lf 1597587) (lf 1597587)) (lf 136901614297269) (lf 106389051217826615441096736) (lf 3522857)) (node (lf 118209782145171) (lf 55530505183301) (lf 62129454243913) (lf 3506533)) (node (lf 100617059360931) (lf 15906513101) (lf 140203907735727) (lf 15301640197)) (node (lf 132504104607917) (lf 999917878962176198) (lf 139105067180221) (lf 117659019165736))) (node (node (node (lf 581639) (lf 131956697071716) (lf 581639) (lf 581639)) (lf 8389107757) (lf 7181475939) (lf 3473719)) (node (lf 14832345237) (lf 127007486189767) (lf 8781713157805590528170) (lf 3482023)) (node (lf 97318121824421) (lf 53331750395977) (lf 111225344864161882050265136) (lf 12080701492)) (node (lf 1482805) (lf 123709622509769) (lf 140204511707326) (lf 126455917625396))) (node (node (node (lf 18119524358) (lf 16913465468) (lf 18119524358) (lf 18119524358)) (lf 106115691372719) (lf 13134568226422340206660) (lf 3457353)) (node (lf 1008911880453079184) (lf 99135754527523827993837576) (lf 68726792429645) (lf 3473789)) (node (lf 3288703013) (lf 696403) (lf 811091) (lf 15704342535)) (node (lf 846776247694688404) (lf 68725987057749) (lf 3416479) (lf 138550679928886))) (node (node (lf 10134659219) (lf 869299194305118384) (lf 61029808365607) (lf 3473751)) (node (lf 125905424130211) (lf 128656552321218) (lf 139104127590573) (lf 1089553)) (node (lf 12819243183) (lf 47834326425623) (lf 7986667575) (lf 14362484822)) (node (lf 101717107957927) (lf 140202833862863) (lf 3227927) (lf 125357748158536)))) (node (node (node (node (lf 73733) (lf 16644751446) (lf 73733) (lf 73733)) (lf 136901614280873) (lf 123710025212121) (lf 3178801)) (node (lf 963870385950048390) (lf 125907571876035) (lf 62129454227497) (lf 3424615)) (node (lf 6715398561535624495238) (lf 14027448523) (lf 140203773485231) (lf 15704342533)) (node (lf 8855301943827497320592) (lf 999917328870719638) (lf 139104999932092) (lf 128654135607336))) (node (node (node (lf 1630343) (lf 128658296356966) (lf 1630343) (lf 1630343)) (lf 139101174472885) (lf 15369789635) (lf 3391803)) (node (lf 14966595743) (lf 127008023109831) (lf 1941613) (lf 3424627)) (node (lf 101716705222793) (lf 12396644407632368042000) (lf 132507192107217) (lf 1572999)) (node (lf 11363464596172608782356) (lf 123159866687688) (lf 70927023841393) (lf 138550545711156))) (node (node (lf 1433759) (lf 140200686117023) (lf 13134568226422339960868) (lf 3342667)) (node (lf 12013838499) (lf 119310502125765) (lf 139104396091627) (lf 3383707)) (node (lf 7315365933) (lf 117661905731730) (lf 2056419) (lf 16912449543)) (node (lf 31339772698647) (lf 139103322218653) (lf 3547567) (lf 14362869846))) (node (node (lf 14161207443) (lf 869298094524989600) (lf 108203214782563847118569510) (lf 3391835)) (node (lf 6641602578041397330052) (lf 7315497035) (lf 1957999) (lf 12080685108)) (node (lf 16040452267) (lf 103367511432038939215151126) (lf 16711876792) (lf 15435874321)) (node (lf 855785096552530086) (lf 1144037465621446862) (lf 3490073) (lf 138551887888456)))) (node (node (node (node (lf 1122437) (lf 126458870415456) (lf 1122437) (lf 1122437)) (lf 499763) (lf 123709622460577) (lf 3391797)) (node (lf 5972959255) (lf 1630279) (lf 59930565173323) (lf 3359083)) (node (lf 8486322024707295297670) (lf 13893198023) (lf 9372026984762366017710) (lf 16912449541)) (node (lf 434227) (lf 5973401685) (lf 14093889002893308969054) (lf 139649252048936))) (node (node (node (lf 368657) (lf 139653412798566) (lf 368657) (lf 368657)) (lf 139100905971869) (lf 15504007331) (lf 3178821)) (node (lf 999903581619609750) (lf 1646665) (lf 62129722712109) (lf 3252619)) (node (lf 1400875) (lf 132506252353743) (lf 132507124990128) (lf 1106004)) (node (lf 103916265447603) (lf 778323) (lf 3162371) (lf 12214501430))) (node (node (lf 1187857) (lf 1144019871287656622) (lf 125909249589412) (lf 3391829)) (node (lf 12013887651) (lf 936859236700815496) (lf 139104127639757) (lf 3506559)) (node (lf 11879686309) (lf 12544200349672429731860) (lf 1859763) (lf 12080021521)) (node (lf 30239992635415) (lf 1826911) (lf 3244301) (lf 15705047146))) (node (node (lf 99516339626131) (lf 15235326147) (lf 130857387704518) (lf 3440993)) (node (lf 8412526040113757855876) (lf 6241755205) (lf 69826438324327) (lf 13422362629)) (node (lf 8781505959783715651750) (lf 122610110882003) (lf 17114816747) (lf 2031633)) (node (lf 855784546461073558) (lf 1144036915261587614) (lf 3195173) (lf 15301640276))))) (node (node (node (node (node (lf 1335431) (lf 16912449620) (lf 1335431) (lf 1335431)) (lf 3825639465) (lf 70925010329633) (lf 3424553)) (node (lf 1252047979033059334) (lf 8338874188302428700867) (lf 62129454243941) (lf 3391845)) (node (lf 127004935774371) (lf 15906480331) (lf 132507192058063) (lf 14362386518)) (node (lf 106114751783081) (lf 119311441649815) (lf 1711438235534458940) (lf 12886278184))) (node (node (node (lf 73735) (lf 139653010145376) (lf 73735) (lf 73735)) (lf 1548349) (lf 1013430876934635680) (lf 3359031)) (node (lf 12684894365) (lf 118210990497987) (lf 131407546245291) (lf 3408241)) (node (lf 89464347826474012186542088) (lf 16040845519) (lf 62129856946257) (lf 11274616839)) (node (lf 12282388643) (lf 6510288981) (lf 140204578824415) (lf 117659824472116))) (node (node (node (lf 1679517) (lf 16644964464) (lf 1679517) (lf 1679517)) (lf 1135011022027194524) (lf 59930162520133) (lf 3375433)) (node (lf 123708011454621) (lf 57729796874309) (lf 68727060930661) (lf 3391869)) (node (lf 128654404575394) (lf 8855446076609906966672) (lf 974947) (lf 15301927012)) (node (lf 846777897163571364) (lf 6241820749) (lf 3252619) (lf 128655075131446))) (node (node (lf 1319057) (lf 106115691421857) (lf 65427989127207) (lf 3359063)) (node (lf 55528894308389) (lf 7181279307) (lf 139104396091597) (lf 1106053)) (node (lf 15906349229) (lf 48934106488855) (lf 8523800631) (lf 688145)) (node (lf 93696104703966975552176150) (lf 123710025162959) (lf 3244303) (lf 13422461000)))) (node (node (node (node (lf 1597603) (lf 126458199326806) (lf 1597603) (lf 1597603)) (lf 136902151184567) (lf 106390194929471084095537184) (lf 3195179)) (node (lf 118209782210711) (lf 55531042054213) (lf 62129454243881) (lf 3539301)) (node (lf 127005338427555) (lf 14832738501) (lf 140203773485287) (lf 15301910628)) (node (lf 132504104607913) (lf 999917878962176150) (lf 139104127525053) (lf 123156577386536))) (node (node (node (lf 1122439) (lf 16644866148) (lf 1122439) (lf 1122439)) (lf 68723570810925) (lf 7181492323) (lf 3506487)) (node (lf 14832607389) (lf 127008023060679) (lf 9224444023324234301610) (lf 3506545)) (node (lf 101716168335525) (lf 62127843418185) (lf 111225898279995991998988336) (lf 12214255623)) (node (lf 33538661834789) (lf 136904298930391) (lf 140204511576254) (lf 128654940913716))) (node (node (node (lf 1302663) (lf 17047683198) (lf 1302663) (lf 1302663)) (lf 106115691372703) (lf 13134568226422340206628) (lf 3490121)) (node (lf 1008911880453062800) (lf 99135754527527676485877768) (lf 68726792429613) (lf 3506557)) (node (lf 4094042157) (lf 712787) (lf 811059) (lf 15704580202)) (node (lf 846777897163456660) (lf 68725987057741) (lf 3449251) (lf 139650191573046))) (node (node (lf 12013707411) (lf 869299194305118368) (lf 108203214782563847118798918) (lf 3490135)) (node (lf 125906229436579) (lf 1679437) (lf 8855504637150434525356) (lf 11274616837)) (node (lf 16040468655) (lf 52232641372183) (lf 2040024) (lf 15033171985)) (node (lf 105015777091751) (lf 140202833862815) (lf 3375385) (lf 126457259802696)))) (node (node (node (node (lf 172037) (lf 138552827412566) (lf 172037) (lf 172037)) (lf 136902151184553) (lf 123710025179345) (lf 3211569)) (node (lf 2214780949) (lf 125907840344261) (lf 57731139051561) (lf 3457383)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 140203773452495) (lf 16107044869)) (node (lf 8855301943827363070096) (lf 1777753) (lf 139104060407996) (lf 131952670539816))) (node (node (node (lf 4899282953) (lf 131956831289446) (lf 4899282953) (lf 4899282953)) (lf 139101174472877) (lf 15369789603) (lf 3440955)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 62129722712165) (lf 3473779)) (node (lf 828755251310133384) (lf 12396716473473078755344) (lf 132507192107185) (lf 13422362631)) (node (lf 11363446580124630417428) (lf 778333) (lf 70927023841377) (lf 139650057355316))) (node (node (lf 1695903) (lf 140200551833775) (lf 130307497435301) (lf 3178833)) (node (lf 11476983971) (lf 119311039013063) (lf 139104127639781) (lf 3408255)) (node (lf 90673421238059478307651620) (lf 46734814781461) (lf 2056403) (lf 17046683655)) (node (lf 65424767508503) (lf 138553499295948) (lf 3383707) (lf 15033958496))) (node (node (lf 945853788350218387) (lf 13356277955) (lf 108203214782563297027211302) (lf 3318163)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 62129856929895) (lf 12214255621)) (node (lf 12819226791) (lf 103367511405016791359471638) (lf 16711876792) (lf 15704342545)) (node (lf 855785096552530070) (lf 1008928926440472734) (lf 3522841) (lf 139651399532616)))) (node (node (node (node (lf 1220741) (lf 128657893703776) (lf 1220741) (lf 1220741)) (lf 499755) (lf 1013431976714764496) (lf 3424565)) (node (lf 10330573028833030750228) (lf 56630687899719) (lf 61030076801099) (lf 3391851)) (node (lf 1384489) (lf 14966972619) (lf 8855513644349823500462) (lf 17046683653)) (node (lf 450611) (lf 53332287348809) (lf 14093889002893308969022) (lf 100067638165556))) (node (node (node (lf 630801) (lf 131957099724906) (lf 630801) (lf 630801)) (lf 864795044384964764) (lf 15772442819) (lf 3342661)) (node (lf 1318945) (lf 44535120453701) (lf 68726792478821) (lf 3449251)) (node (lf 7181017131) (lf 132506252353741) (lf 1085498367919390896) (lf 14362001415)) (node (lf 101716973740197) (lf 1558297154291384394) (lf 3187075) (lf 117659958689846))) (node (node (lf 139273) (lf 1144019871287656606) (lf 1062975421309026468) (lf 3424597)) (node (lf 8338730055520019054755) (lf 972888033719779464) (lf 139104127639725) (lf 3539327)) (node (lf 12685025453) (lf 12544182333624451366932) (lf 1728691) (lf 12214255633)) (node (lf 34638307581975) (lf 6510338135) (lf 3293453) (lf 16107700336))) (node (node (lf 85771907383428) (lf 13624729795) (lf 130857387704486) (lf 3473761)) (node (lf 1368103) (lf 7315497029) (lf 1648379043718709350) (lf 13422862408)) (node (lf 1450033) (lf 119311441748167) (lf 139654890217706) (lf 16912449553)) (node (lf 1515577) (lf 1843297) (lf 3211559) (lf 15435874388))))) (node (node (node (node (node (lf 1597575) (lf 17046683732) (lf 1597575) (lf 1597575)) (lf 106115288719541) (lf 53332555735073) (lf 3457321)) (node (lf 100615985488019) (lf 1613893) (lf 57731273498697) (lf 3424613)) (node (lf 127005338443943) (lf 14027432133) (lf 132507192058031) (lf 15033171973)) (node (lf 132503030849705) (lf 122609976631447) (lf 1711438235534327868) (lf 109962437656616))) (node (node (node (lf 188423) (lf 126459138850916) (lf 188423) (lf 188423)) (lf 4094074925) (lf 1859683) (lf 3408183)) (node (lf 14832378013) (lf 127007083520195) (lf 9224444023324234498250) (lf 3441009)) (node (lf 89464347826477860678582280) (lf 8781650092566125297862) (lf 111225898279995991999184976) (lf 11275395112)) (node (lf 12282388627) (lf 5973385289) (lf 140204578693311) (lf 123157382692916))) (node (node (node (lf 1679533) (lf 138554572243056) (lf 1679533) (lf 1679533)) (lf 1564735) (lf 59930162520101) (lf 3408201)) (node (lf 864779649745649808) (lf 99135754527527676485877828) (lf 68727060930637) (lf 3416479)) (node (lf 3020251173) (lf 1728595) (lf 974931) (lf 15435874311)) (node (lf 846777897163571348) (lf 8389369941) (lf 3326211) (lf 131953610063926))) (node (node (lf 1450129) (lf 106115691389105) (lf 57731273252903) (lf 3408215)) (node (lf 55528894341157) (lf 181426532745291) (lf 139104396091565) (lf 139269)) (node (lf 11879702699) (lf 52232641470535) (lf 7986798679) (lf 1187924)) (node (lf 93696104730989123407757334) (lf 140202833862871) (lf 3293455) (lf 117661166649416)))) (node (node (node (node (lf 873787397950718084) (lf 128657222615126) (lf 873787397950718084) (lf 873787397950718084)) (lf 136901614297257) (lf 106390194929471083827036192) (lf 3309867)) (node (lf 819742003734659206) (lf 55531042086981) (lf 57731273269289) (lf 3359079)) (node (lf 127005875298467) (lf 15906480325) (lf 131407411994831) (lf 15435874309)) (node (lf 7084346957107568115856) (lf 972895731106496662) (lf 139105000063196) (lf 125355600674856))) (node (node (node (lf 1237127) (lf 138553766936676) (lf 1237127) (lf 1237127)) (lf 106115557138605) (lf 15504023779) (lf 3522871)) (node (lf 990895282853224596) (lf 127007486173379) (lf 9224435015574619766954) (lf 3359091)) (node (lf 101716705222823) (lf 62128917192781) (lf 111225898279995991730552880) (lf 12214919222)) (node (lf 93089501971846011145191444) (lf 136903762043081) (lf 140203706269886) (lf 131953475846196))) (node (node (node (lf 1433735) (lf 139654889193596) (lf 1433735) (lf 1433735)) (lf 140200686117047) (lf 13134550210374361710628) (lf 3195211)) (node (lf 11208532131) (lf 99135754527527676485861384) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 7315267629) (lf 14430134467) (lf 679987) (lf 16107044871)) (node (lf 1499191) (lf 68725718556749) (lf 3482023) (lf 13423345736))) (node (node (lf 14161191059) (lf 869299194305052832) (lf 108203214782563847118798886) (lf 3539287)) (node (lf 125906229469349) (lf 5436448843) (lf 9298240007368015970476) (lf 11275378728)) (node (lf 11745452199) (lf 103367511432038939215151174) (lf 2039992) (lf 15033573472)) (node (lf 105015777091735) (lf 140202699579599) (lf 3408153) (lf 128656283091016)))) (node (node (node (node (lf 303109) (lf 139652339056726) (lf 303109) (lf 303109)) (lf 864792845495992488) (lf 123710025179297) (lf 3309873)) (node (lf 1543675913) (lf 918844288368394372) (lf 62129453998121) (lf 3506535)) (node (lf 8486322021408760414342) (lf 14966989007) (lf 140203773452463) (lf 16107217008)) (node (lf 1466419) (lf 53332287348821) (lf 2089087) (lf 16644374568))) (node (node (node (lf 756683911430455428) (lf 16644882534) (lf 756683911430455428) (lf 756683911430455428)) (lf 139101174472861) (lf 15772475619) (lf 3350935)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 68727060930667) (lf 3506547)) (node (lf 828759099802173576) (lf 123709085573325) (lf 132507057660081) (lf 13422878792)) (node (lf 11363464594523139899412) (lf 761939) (lf 70927023743073) (lf 12886392886))) (node (node (lf 1695919) (lf 140200551833759) (lf 129757741859012) (lf 3342673)) (node (lf 12013854883) (lf 119311039013061) (lf 130307900350669) (lf 3441023)) (node (lf 11611234469) (lf 12544200349672429731908) (lf 2056371) (lf 11274616849)) (node (lf 34638307680295) (lf 123160135041180) (lf 3178765) (lf 15302393956))) (node (node (lf 1220629) (lf 13624713411) (lf 131407143526599) (lf 3375457)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 69826572574827) (lf 12214902838)) (node (lf 16040452263) (lf 103367511432038939215052822) (lf 17114833147) (lf 16107044881)) (node (lf 828762948696850582) (lf 1144037465621446814) (lf 3178785) (lf 14362001492)))) (node (node (node (node (lf 1351813) (lf 131956428636256) (lf 1351813) (lf 1351813)) (lf 516139) (lf 1013431976714764448) (lf 3473717)) (node (lf 10330573028832359645192) (lf 1468220762355195910) (lf 13355938164705535475786) (lf 3342701)) (node (lf 26940786663461) (lf 16040714443) (lf 9372026984762365821102) (lf 139271)) (node (lf 12282405043) (lf 6510288983) (lf 14093889002893308837950) (lf 12886376500))) (node (node (node (lf 368645) (lf 16644915306) (lf 368645) (lf 368645)) (lf 1135012671898681516) (lf 15772442787) (lf 3211591)) (node (lf 158336117121040) (lf 48933166964805) (lf 59930565189677) (lf 3187075)) (node (lf 163834346438699) (lf 132506252353737) (lf 1085498367919390896) (lf 15033171975)) (node (lf 103916265447589) (lf 1810525) (lf 3195139) (lf 123157516910646))) (node (node (lf 270353) (lf 1144019320927797406) (lf 129757741613220) (lf 3473749)) (node (lf 1351717) (lf 972891882211819656) (lf 139104396091621) (lf 57349)) (node (lf 15906250925) (lf 12544200348022960848916) (lf 137454121795762) (lf 12215001142)) (node (lf 65424633159703) (lf 8523620447) (lf 3326221) (lf 2031808))) (node (node (lf 98966046916740) (lf 14161600707) (lf 127008761233574) (lf 3490145)) (node (lf 56628540153895) (lf 14027432139) (lf 132507192090855) (lf 688133)) (node (lf 62125695672361) (lf 119311441748119) (lf 2072701) (lf 17046683665)) (node (lf 31339772813353) (lf 53332690051153) (lf 3227943) (lf 15704342612))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200c40983971041 0x214e084847e90a3 0x3a42ac10508fd 0x1b2242bc34f06a2) (w 0x178c02548598b9a 0x16fc36085e290b7 0x159c236485d8096 0x218614687e890bf)) (q (w 0x1672431c2ad0715 0x214a432c5650492 0x136c02448678ab6 0x1b4c31244dd89ba) (w 0x16ec35f85d690d3 0x2435c0010082 0x11ba2ddc5bd0b76 0x17042ec486d89ea))) (q (q (w 0x175432c45d98082 0x17042df800090df 0x21c643786648b7f 0x78a439c0ff03c1) (w 0x173c34448758106 0x217642e800090ef 0x18ac34ac6ab0d29 0x21ee03c87a690f3)) (q (w 0x157a43ec5090b51 0xc142c7487f886a 0x220e27a881a9103 0x1a6a442c17900b1) (w 0x221e361869b8da6 0x222628b832300b1 0xa5a442c3231109 0x222e22d8459061e)))) (q (q (q (w 0x116418784e30091 0xc0c440488d88b6 0x223e1a585509103 0x113a448c4290899) (w 0xc340244893851a 0x225e369868e912b 0x22660cd82290361 0xebc23f8559071d)) (q (w 0x8cc38d489b855a 0x227e2dc889d84e6 0x1c1c450c3ad0ad9 0x67c10581f69147) (w 0x10241e1889c914b 0x1bfa44ec89f0422 0x5420083bb06b2 0x844198889d0032))) (q (q (w 0x1bc437c80bf0306 0x186c32d867b035e 0x191c32485cb0b9a 0x184c32082a30596) (w 0x17942de85c50bee 0x226c37d804b0bc2 0x5c00a80130dbe 0x2f401f86e70032)) (q (w 0x1c3c0be821d0442 0xd2c1ae43598e06 0x3fc1ac87188777 0x26c04c80810106) (w 0x162090c12101fa 0x12a1acc25704aa 0x16f62e284018bca 0xd8c2fbc0850bd6))))) (q (q (q (q (w 0x17fa44ec6e70dbe 0x1b7c2dec1030b7a 0x229438c489f8dce 0x1864453c1af0de2) (w 0x1542454c017002a 0x1704306813f085a 0x1754357804b0bc6 0xd3444f85671152)) (q (w 0x48437a889d0e06 0x20401f86e70dbe 0x87411080fd0132 0x48644d8718807f) (w 0x17062f286bb0c81 0xb2c2f1c04b0546 0x174432681210df6 0x4c36f81290c12))) (q (q (w 0x1c3c3738019002e 0x101445141218e06 0x15ba202c59d0b46 0x227637c860d8422) (w 0x18640d7889f8de2 0x1c7420286d10baa 0x10bc23e84f30a06 0x125424b870b0e2a)) (q (w 0x48438c889b0df6 0x5404181df0e06 0x26c04c8081002e 0x1b5a451c70f01fa) (w 0x22b633488ab8d7a 0x16f2457c36f0b46 0x87c37386df1146 0x87e01f821d0442)))) (q (q (q (w 0x180c2e5861b114d 0x5c00a80130252 0x87411080990102 0xebc2b645bd8dea) (w 0xdbc1a486fe9147 0x229c1b48550914f 0x199435788a30e06 0x1bc40d786190baa)) (q (w 0x119437d8719114a 0x16f4231848f08ce 0xfc10f80ff0dea 0x5c00a8221043a) (w 0x3f404d80990102 0x13542bc8590807f 0x8762e8864c835f 0x1bc210fc21104e5))) (q (q (w 0x1be410f8221836a 0x18c430d8223044a 0x191432385d50b96 0x171432082a30596) (w 0x4c36f804b0bca 0x1b9c00c8017002a 0x226c37d817d017a 0x3fc38781210e32)) (q (w 0x26404081db03ba 0x1c0c01f80fd0136 0x87e10e86088243 0x89437c820d04e5) (w 0x1be21b4c17d017a 0x118e12381f9041a 0x119637386df0095 0x1192233c20d0ae1)))))) (q (q (q (q (q (w 0x2142f585c50bca 0x48636f8121010b 0x22a411185d50c61 0x2294378819b06d2) (w 0xda607e86f508c6 0x54231c19b0369 0x119645286f1002e 0x4a430185cb0c36)) (q (w 0x20c37a871906d2 0x20400b80130242 0xfe01f80fd0132 0x4862b782110441) (w 0x1b442ea86190df2 0x13cc281871d080a 0x1c2c38a842f08fa 0x226c37d8495092e))) (q (q (w 0x77c0ee80ff0e1e 0x20400b801503b6 0x77607e87190132 0x17da0efc20d0add) (w 0x1b9c36f870303ba 0x1aec2ff403f807e 0x8861a6835c83bb 0x198400c80150dfe)) (q (w 0x11941b4c6210ba2 0x20c37a871901fa 0x26c04c8081007e 0x1016214844e807f) (w 0x1b42232c6bd0d4d 0x21dc30f45bd8da6 0x179610985728b8b 0x15ba2f5c6c70cb5)))) (q (q (q (w 0x17fe37c85f7842a 0x1984318c6810c41 0xd74326c1b50c83 0x1a24355865e8dcf) (w 0x1982453c35d1137 0x22c61ae88a98ba2 0xfc37685ff0e31 0x17fe11a8048807f)) (q (w 0x22ce1f8850b00b1 0xe3245ac5d30c45 0x81c0fa48b787ce 0xf6c1c648b9833e) (w 0x22f61ef859e9177 0x15ba45fc5cb0d21 0x21a430c48c18426 0x6640da81e11187))) (q (q (w 0x1bfa462c017002a 0x7842a788c786ba 0x17542e586250cb6 0x232e0ce81e09193) (w 0x23362e5865b118d 0x231a44fc8c5113d 0x6d431085d10cc2 0x152437c860d0de2)) (q (w 0x5c00a889f0a8e 0x541dd489f8032 0x227c04243bb8032 0xfc04d80990dbe) (w 0x16f430c403f8e32 0x2316217847a913f 0x16aa362c6c70d89 0xeec37f48c78a06))))) (q (q (q (q (w 0x6d431085d10cc2 0x5444e86f10ba3 0x26c04c81d9002e 0x1bc40cb85d0913b) (w 0x1bd410688b903ea 0x5438c86f9113a 0x26c04c8081002e 0x12201fc03f048e)) (q (w 0x1b4c35745d189d6 0x233e2a8889d8c32 0x4942e7c5cf0c0d 0x82c0fa46078c3e) (w 0xf8c2cf48d1833e 0x2356105856e91a7 0xda446a84630de1 0x8821b4c017002a))) (q (q (w 0x1c62231c019002a 0x1bd404d809906d2 0x15c201fc03f0106 0x15541c640998416) (w 0xda61ca856c8137 0x13ec23a48d78e32 0x236e156839091b3 0x1b5c2e686291195)) (q (w 0x1bec1f388da8b9b 0x1bfc1d283a70e0e 0x17b446485ee91b7 0x6400a80130146) (w 0x17ce34085f29193 0x1a1246ec4e70091 0x237e32386858d8e 0x23240fe856f0e31)))) (q (q (q (w 0x236a464c03f11ae 0x23342f748db872a 0x1c3c38e88db0146 0x151c2b481d50aca) (w 0x20400c80150026 0x5c00a812083ab 0x172c30d87190243 0x76c46b80a30bde)) (q (w 0x4c0ea88c903a6 0x186a0e9c03f002a 0x8442b841d58d8e 0x172c30d812083b7) (w 0x4c1b480a30bde 0x76438c86f9002a 0x1bd437c81d303a2 0x212090c703007e))) (q (q (w 0x21636f8121039e 0x162090c86f0da1 0x22cc2d641d182ea 0x7542f741d38b56) (w 0x4c05181b903b3 0x19da0dcc017002a 0x11ea459c59b0b7a 0x14542d448c9855a)) (q (w 0x150246dc3ef119b 0x158c46948e18646 0xf842b1859e91a7 0x2396084847c91c7) (w 0x186c00b821b0369 0x1bc40dc85ef0b96 0x4c00a80a311aa 0x172e0fe856e8373))))))) (q (q (q (q (q (q (w 0x11b230dc42908e1 0x6e2473c4f90852 0x20c37a88d70b96 0x197201fc03f010a) (w 0xf741b7408590b2 0x235e42c861c8373 0x101246ec4e511b9 0x1c62202c019002e)) (q (w 0x229c449403f807e 0x23ae2de868291d3 0x182a302c6bd0c09 0x8cc2c945d38ba6) (w 0x138627080488c17 0xd82476c3c30811 0x1b1c33c48ef8796 0x1804092465b8cb6))) (q (q (w 0x1a3c369864491e3 0x12c2e485e891e7 0x6400a88ee8b93 0x23be27280488bd3) (w 0x23ba47ac29d08d9 0x1a0a477c23b0472 0x1b4445e4897912e 0x1b4c33248bd8baa)) (q (w 0x23e6438836e91ef 0xdba334c6bd0cd1 0x1b4c34148fb915a 0x23fe28085a891fb) (w 0x160c480c5bd0d85 0x241607e81f69207 0x11ea483c1fd0ae1 0x3f423e4909886e)))) (q (q (q (w 0x584024490b884e 0x238e12488e2921b 0x7da487c50308f9 0x12cc22b4911821e) (w 0x2456282847a9227 0x116a325c6ab0c95 0x140c23d49178526 0x246e11981c69233)) (q (w 0x93c48ec5770b59 0x142419c8540923f 0x121c24487868673 0x1fb424a87909243) (w 0x12543ca49219242 0xd405149238fe2 0x10bc22d4925840a 0x248e491882a924f))) (q (q (w 0x24a640584851019 0x1dac3b783ad0845 0x1502495c06500d2 0x12443c7492d8a0e) (w 0x124c3f5492f892e 0x248e491892f0f0e 0x24c61d783b11011 0x24c43f483ad0fcd)) (q (w 0x20641d6880a9263 0x11fc28381129267 0x24d600682b108f6 0x141c282808d00b1) (w 0xac449a847b0726 0xc3414b4937869e 0x1241e984f09273 0xacc48a493b8622))))) (q (q (q (q (w 0x16441e985fe922b 0xf4c20f493d8b1e 0x174449e493f818a 0xf44274858e927b) (w 0x115a49ec93d1283 0x17fa4a1c30b060e 0x42409b45ff846e 0x1c6038808e928b)) (q (w 0x8fe1208043047d 0x1e407282050369 0x11324a3c5490483 0x151407289470b8a) (w 0x252e172886a9293 0x1a824a6c13d077a 0x12c27e85e70cea 0x112c44d835689fb))) (q (q (w 0x6ca350c28d0bcf 0xa741b7494f80f2 0x254e14382da92a3 0x112a4aac8a70895) (w 0x1e41ad4957851a 0x10824adc34912b3 0x175c020495d87b6 0x257e07e846e8baf)) (q (w 0x1c84374805b10b9 0x88603c822080b7 0x27a374c08303c9 0x17c2390c3750586) (w 0x6742a8446588ca 0x258e1ee837292c3 0x17b24b2c28f10d5 0x2844b3c6250da6)))) (q (q (q (w 0x25ae25e858492d3 0x149a4b6c4fb08dd 0x67c0e2496f8662 0x216434349718416) (w 0x21be43786ae90b3 0x25ce2b183e10b35 0x163a4bac4fb08d9 0x15dc2c849778aee)) (q (w 0xfee1fd842092f3 0x120a4bdc10f08fd 0xf0c2c1497d821e 0x26061a4835a92ff) (w 0x11323afc20d0ebd 0xa6c16d48eb91d6 0x261627b859a9307 0x78a4c3c8f70c31))) (q (q (w 0xd241ab48c39186 0x262e2dc897e9313 0x6ca4c6c28d06ad 0x19941b94987930e) (w 0x19642b580830baa 0x263e04183728ccb 0x23e44c049918ad6 0x199c36386b091f3)) (q (w 0x19b4340862c9327 0x265e0a084b0932b 0x1b5c349c6bd0d25 0x18a635e86289333) (w 0x26760f0899b8dae 0x154423788bf0d61 0x267e0cc88bf81fe 0xe8c4d0c3310811)))))) (q (q (q (q (q (w 0x269607f846e9347 0x15ca4d3c0790369 0xebc16f49a9875e 0x170402549ab855a) (w 0x47e08f85288b83 0x224247ec8fd0c49 0x181433d49ad81ca 0x91c27985aa935f)) (q (w 0x1a3c0f089b188de 0x66c0d846258c4a 0x13d4216846c9367 0x26de3628678936b) (w 0x1a8a4dcc9010b35 0x1a8e29386d10da6 0x1a3c2ea86c30b05 0x1a3e47b86768bab))) (q (q (w 0x9c2368c2290b0d 0xd344c849bb841a 0x221e44384a0937b 0x19fa4dfc4b70b05) (w 0x10ac226467f8d02 0x270e43486589383 0x2716004800d06a5 0x13e414e88fb0b35)) (q (w 0x271e25a89c091f7 0x18c633086310365 0x16a2330c6ab0d51 0x13cc25346a98aee) (w 0x26664cc859a9393 0x1aca4d0c39d1341 0x22ae2a8859b1156 0x91c124875f04e1)))) (q (q (q (w 0x157a3afc06700ca 0x2c00682810352 0x1a5433549cb856e 0x273e1b7846d139b) (w 0x255a4e8c5030d51 0x157a4e9c429098a 0x23c1c949d5833e 0x18ba4ebc00b0562)) (q (w 0x1af4324462f8c72 0x13142ea88e693b3 0x17c635e85f08bab 0x1132343c6bd0d0d) (w 0x16e4248858310b2 0x239e28685a890b3 0xd5a32ec6bd0cb9 0x13141468583010a))) (q (q (w 0x27760cc887493b7 0x277e11486c90b11 0x273a4f0c87903c1 0x226c22749cf8ace) (w 0x1c0447749e386ae 0x15dc4bb85930f46 0x15444c9836e91df 0x11b444b844a93cb)) (q (w 0x178635f85e0912f 0x1afe4b089931321 0x10ac41949938ad6 0x272c1c949e78852) (w 0x1ce437f885c9397 0x2d41c949e98eca 0x1da442e49eb8b5a 0xd6a4f6c7030e7a))))) (q (q (q (q (w 0x18e41a583c10cc6 0x24c403c81b30c46 0x253a311c395044a 0x112c34486ab0c3e) (w 0x8943118487051a 0x12cc281850113ce 0x25dc2b781fd0ada 0x95c1f885ac93df)) (q (w 0x14fa4f9c05913e3 0x2374024858f0612 0x8dc13180590dca 0x98e2bb8251046a) (w 0x27d61a083090b1d 0x223c22588770d69 0x27e62b489f7851a 0x279c3c887870f12))) (q (q (w 0x1ccc02c49fb8f06 0x1cce0d5821704aa 0x14ec2a084e50681 0x83c12c816b13fb) (w 0x15bc2b683af0e66 0xf9c1f783f104c6 0x16c2bb85a90b56 0x1cce29989f484c7)) (q (w 0x150c056815d0479 0x27bc3e149f58b1e 0x27fe4f485030f82 0xf0403c863106ad) (w 0xa344f7881b0696 0x6ca4f7c503044a 0x1e4216888f113a 0x27bc41388290ad2)))) (q (q (q (w 0x140c112862313fe 0x22764f483950a02 0x1ccc4fa858d09be 0x85410783af075a) (w 0xd8c2b7856d03fa 0x98c284819b0356 0x27ca4fac57700b6 0x188c44e89ef0e8a)) (q (w 0x15b40fe8395075a 0x25dc26f89e90ade 0x1424285819b06c6 0x188e2bb805b04c6) (w 0x15dc2d682610add 0x39414689e2913b 0xe8c1a5845f0e8a 0x123c216830d0e76))) (q (q (w 0x1c9c3a680f30bfe 0x1b943a487370e82 0xf9c1f88059000a 0x6ac02d823d113a) (w 0x142c28485010a06 0x2b41df89f504c6 0xf5a3a0c6230b1a 0x2b43a080471142)) (q (w 0xd2c4c646238c46 0x1f543e787418746 0x1a24355865f0fa2 0x279c4fd80e5089a) (w 0x9540cd87d7113b 0x25244fb49ef84a2 0x16439b87270e76 0x24844f3819b13e7)))))))) (q (q (q (q (q (q (q (w 0x16aa4fac3f107de 0x22724f7c50b13de 0x27cc490825304ae 0x27d42d6887d0336) (w 0x15dc4f3892113de 0x5d40f68112913b 0x11ec240843b0062 0x27442d583810ade)) (q (w 0xefc02d889d0a06 0x134c25985770b26 0x228c311897909be 0x150244ec56d075a) (w 0x27e20c3c1870a16 0x1cdc39d872f090e 0xd5a4f7c9e70e92 0x1aac32f89f38696))) (q (q (w 0x1f3a344c44b0d12 0x279c34486ab851a 0x1f3c24387d88d13 0x21f2344c9e90d12) (w 0x27fe2bb89f587de 0xefc2b782150d11 0x188c44e83950b26 0x1a2645185770ada)) (q (w 0x12cc44ec62312f1 0x25e2344c8a30d12 0x98e269850104c6 0x12040e8c03103a1) (w 0x15b42d583f10702 0x16c2bb850313a2 0xd643e04a0193fe 0x1b4c357888f0ad2)))) (q (q (q (w 0x66c03c835b0cb2 0x20a43fd834b085a 0x25e41df84df104e 0x15b431183950b26) (w 0x27fc451805b0aee 0x74c50082630d12 0xd664ff805b0aee 0xd643a284df1139)) (q (w 0x280445182630d12 0x3fc4f0846c84c7 0x15a4216848f06b3 0x209c3f588290f1e) (w 0x24844fd46238f82 0xd662b483588d13 0xd422588df0595 0x1eec3dc889d851a))) (q (q (w 0x1ff444e87ec93c3 0x248434489e106b2 0x7f4109862313ce 0x13cc25984df0ade) (w 0x25e40dd856e86b3 0xa042af819706b2 0xe4c1ca829b056e 0x280445189cb071a)) (q (w 0x23fc12b89ff048e 0xfc435480b50aee 0x23741e087088377 0x23bc2b782170476) (w 0x15dc1df89770b26 0x1bdc0ce89f88503 0x8ec46e87110dfa 0x23bc259856f042e))))) (q (q (q (q (w 0x279c2bb89770b26 0x1abc4b043599242 0x1fb43dc86d30ad2 0x278c226828d0d06) (w 0xf5c05581cb01be 0x279c259858d09ca 0x150c11c818e8b1b 0x85c2c6862392f2)) (q (w 0xd1c39989210ade 0x23fc1ac82810aba 0x1641f886a90aee 0x228c500826313fe) (w 0x95c12987d100b6 0xadc1c883951142 0x2d445181bb069e 0x16c02c83f11402))) (q (q (w 0x21bc4b0428193fe 0x15a41e0835706b3 0x1e743d387a3051a 0x15bc10987ab0f42) (w 0x95c13189e70502 0xd1c450857711fe 0xd3c15b8391072a 0xfc44518a010376)) (q (w 0x27fc02d8059016a 0x137c07584588503 0x84c37987a910ae 0x23c22c6c5590ade) (w 0x37431280df0da6 0x3fc01a842d091e 0x50c42b819d0ad2 0x209c3f588290f1e)))) (q (q (q (w 0x137c273870d0f82 0x15bc0fe82170c46 0x1641f888ff1146 0x15642bb89ff00b6) (w 0x98c2c681190aba 0x1ccc0dd82811402 0x94c12b86a91142 0x228c2bb805907e2)) (q (w 0x154208cc05b13fe 0xe8c2f341bb8d62 0xf9c4fe42818696 0x464285816b0b52) (w 0x27fc451805b0aee 0x27fc02d857703a6 0x223c0cb855e8233 0x188c39d84df0882))) (q (q (w 0x15bc2b6821106f6 0x1ccc0278007000a 0x16c4ff85ad07ce 0x11bc34886c70d62) (w 0x14043a6842d01fe 0x1cdc4608727091e 0x229439785691146 0xbc01882630e56)) (q (w 0x13cc50081190e92 0x9620e9c5770b56 0x65c4f742338466 0x143a280f50396) (w 0x237405584df0dca 0x25e425984d309ce 0x23040e982330b26 0x13c372872b114a)))))) (q (q (q (q (q (w 0x4640178031009a 0x16c4518a0104c6 0x10a435041198aee 0x8ce185834083a7) (w 0x98e445802108b5 0x7240e280a900f9 0x16361cb89888883 0x13d424584b70a4d)) (q (w 0x11c11e45e78662 0xf4c0244623808a 0xe841ba462587a2 0x10ec4bd46898106) (w 0x1a8e35188648d43 0x96e12e805304b5 0x976022804309d9 0x2032358c10f03f5))) (q (q (w 0x1f32372c83b0ac6 0x205a379c7bd0ac6 0x1bce37985650ad6 0x7ca388c8650f6d) (w 0x13e423747278212 0x1382395c4290ac2 0xdb40f244e189c6 0x1cbe14a845689c7)) (q (w 0xe3a399c6c50d49 0x3f40f24737854a 0x22b44c8474588fe 0x1d3625a87fe8e93) (w 0x1fea42bc47d0ff9 0x24044df486f8852 0x1924166488b930a 0x26541bb46498d7a)))) (q (q (q (w 0x15ac041820103ca 0x106c2a1488f8332 0xf8c1a6836e913b 0x10433a85dc91df) (w 0x19d61f385ac8bbb 0x12a478c30d08b9 0xacc193404b8bc2 0x129c1808456864f)) (q (w 0x1b1c34e45e189ae 0x187635e861c8d3b 0x11fa4b0c0a707ad 0xaf4293497984ea) (w 0x14ec18c854292f7 0xc9418b85409397 0x3ce00f80f293c3 0x3d207bc01f01ed))) (q (q (w 0x7c07c40f5803e 0xa66010829881f3 0x46a08ac0310229 0xc408b411b8062) (w 0x3ee00f80fa822f 0xa5a0c9c0670325 0xc408942978042 0x24e01780928227)) (q (w 0x23a048c02f0121 0xcc442408f805e 0x32603280c8910b 0x33201cc02d0071) (w 0xb401b40cd80ca 0xde03280ca805b 0x652032c065018d 0x19c0c740c780ce))))) (q (q (q (q (w 0x19e03381908197 0x1fa03ec01d00f9 0x1a41a1401d803a 0x63e034834480ff) (w 0xada0c8c0690681 0xcc15a41958066 0xade01982b8856b 0x24e2038c02f00e1)) (q (w 0x15ec47f42b98042 0x1a603482328683 0x2152119c0630669 0x15dc43e43358876) (w 0xcce03183328687 0xa82148c0190521 0xac15142a18056 0xa7e015829e8547))) (q (q (w 0x402081c0290205 0x5c07441018052 0x606030818081d3 0x60a05fc05f017d) (w 0xcc444418380c2 0x21f624489ac868b 0x1caa358c1a50d61 0x10b446c472b890a)) (q (w 0x1a262b586889113 0x179a2f0c4310bc1 0x1c4eb45e78b72 0x23fe24589d291b3) (w 0x217249cc02910b9 0x1c49a49ad804e 0x24de0038936926b 0x225a0e9c48703a5)))) (q (q (q (w 0x131442c48978852 0x274e21589f690b3 0x22eac4850ba9 0x171c00045c38b86) (w 0x171e2ed80408003 0x552020c5df0081 0x1ad42a841558c22 0x177e35785508bb7)) (q (w 0x1542308c6b30aa1 0x1ae42a846af8d6e 0x19b6340866c8aa3 0x5522fac6390be9) (w 0x1b4c33841558c72 0x177e36985de8c73 0x19ca319c6c70c65 0x1b1c0dd46718d8e))) (q (q (w 0x184635e86108377 0x193a2fdc6c10bf5 0x1aec2e1464f8d82 0x631b80008b87) (w 0x3a020c6370081 0x144007402f805e 0x18de370800e80a3 0x3a011c023001d)) (q (w 0xcc00740318062 0x136026800e8067 0x3a027c04f001d 0x1cec00746738e46) (w 0xe0018058801f 0x162002c00500b1 0x6c01c4007800e 0x6e00d802c8073))))))) (q (q (q (q (q (q (w 0x8a016c0110c6d 0x1bac33940238dc6 0x3e380800e80b3 0x25ca31bc5611111) (w 0xd3c46c46738b6a 0x1ace21c89348d03 0x175235ac439126d 0x38c44845d58b66)) (q (w 0x1ae60ab80f28d6f 0x56625381590961 0x7240e3816101e9 0x1af624287908d77) (w 0x1ae2360c0e51131 0xdac0f246b981a2 0xcc018848286d7 0xbc01881f88d8f))) (q (q (w 0x235c2c246d38352 0x1b8611484c50d82 0x1c8e3e086c10f39 0x1cee25b84c51051) (w 0x11ea441c8831039 0x26540f248898872 0x24d605b809091b3 0xfce1fb805507e5)) (q (w 0xb321fbc1a10abd 0x167a49bc331006a 0x20aa4b9c5650492 0x1cee39d883d097a) (w 0x1f124ebc42b0895 0x27be4b987c7130a 0x27e642184bd1061 0x1eda4fdc9730f6d)))) (q (q (q (w 0x15844b649fd8492 0xbc1c7496d885a 0x5640a049ff8066 0x15c18e8a018962) (w 0x1f244b9884c9407 0x5cc0bb80dc8f93 0x32605980c8940b 0x21aa503c08306ed)) (q (w 0xc8416f4a09865e 0xf7440b4a0b862e 0xf8c4044a0d904a 0x28365068a0f87be) (w 0x177c1de842b05cd 0x26cc17686190c72 0x9b432782250bfe 0x66c20680bd10b6))) (q (q (w 0x187410c89b285db 0xbb62cf82ed0cf6 0x2172508c22710d5 0x1dec509c7510e32) (w 0x203c286880c942b 0x206c286881c942f 0x10ac50b83dd1433 0xf743fb4a1b8852)) (q (w 0xf743d24a1d8ff2 0x1942510c7a7143f 0xd5a511c2e70b86 0x175c1e48a25851e) (w 0x7544d982270b76 0x1c0c513c5cb0bd6 0xbb2514c73d0ed2 0x25cc3de820d040a))))) (q (q (q (q (w 0xf043e98a290daa 0x1dac3b4873d1012 0xd2c3828817102a 0x432142ed81ca) (w 0x28ae015876b8542 0xf04516c5eb12b5 0x1abc454895a945f 0x1daa518c34b0336)) (q (w 0x10a40158357051a 0x26cc1778a108ed7 0x198c31c88b5077a 0xd2c518876b0cb2) (w 0x814031802b01ca 0xdbc1b98409007e 0xf0451786670cf2 0xefc5124a118696))) (q (q (w 0x89c2e185930b8e 0x172c512c9b3044a 0x6ec215881d0af2 0x1cfc0cd85eb03aa) (w 0x163a517c76d0e0e 0x2204142830f061a 0x164c4b0826c850b 0x69c36982850bfe)) (q (w 0x156c2ae8557034a 0x2043df820d03ea 0xdbc1b989730536 0x1f5451786670daa) (w 0x209441187090ede 0xd2c50682ed1422 0x6ec36a42ed81ca 0xe9440446d392e6)))) (q (q (q (w 0x1e12176c2ed0736 0x1b544b9878303be 0xd5c2248a2692c3 0xe5c4b085eb0376) (w 0x1bb4392878b0782 0xbb43c6879b0eae 0xbb60cd8a0d0696 0x25cc3e081df0fad)) (q (w 0x16ec31d44498daa 0x28b422449618522 0x20c440583c1072e 0xbb650682ed1032) (w 0x163c2c9823709b9 0xbcc22944498af2 0x28ac17384950516 0xbb617689e8944f))) (q (q (w 0x1ada516c4291455 0x171c24482e7097e 0x1a142e18a2b0ca2 0x1ca43ad885c8b8f) (w 0xbb617686b78de2 0x256c33188b5128d 0x158c412879b0782 0x28c40ef87d29463)) (q (w 0x158c4054a318de6 0xda45184a339062 0x201c2b187f69463 0x1ed42b187a4946b) (w 0xbb45198a351462 0x1a6c4a684a085db 0x11343418a318c72 0x140c4238493096a)))))) (q (q (q (q (q (w 0x10ac50885671072 0xf041ee839701ca 0x1e6441788410696 0x1d4c3be871b102a) (w 0x15ec40288230f66 0x16bc2d684f30aee 0x28ba176ca1505da 0x28be411878d01ca)) (q (w 0xdbc51783c10ed5 0x197433486110776 0x66c1a486d70daa 0x2094508879a8ed7) (w 0x171a3b5c76b0b3e 0xdbc1de828d051e 0x1974334867106ae 0x167c1e086d70daa))) (q (q (w 0x1e9c37887290eb6 0xd243b587b50f02 0xaf44b0428f8736 0xdbc1de840905e2) (w 0x19a4338867f06ae 0x1b5c36a86db0cba 0xf041cb859f0ed7 0x1c2c3a188191062)) (q (w 0x28a2147c349051e 0x3941a586d5074a 0x1e2c3d288090b3e 0x2834147880b102e) (w 0x289c1cf836e851f 0xefc1de85c30ca2 0x10a421587ff0892 0x1a1c33486110ce2)))) (q (q (q (w 0x66c36b86d50fa2 0x20142cf80e5069a 0x1ce43fc87f70f46 0x1c043fd87890dfe) (w 0x28341478767100e 0x170e0cd81ba851f 0xac2e38a2d0f02 0x1024178828d00c6)) (q (w 0xeec1e083bd06ae 0xd341b788030ce2 0x19fc410882d1026 0x1b5436d865d0cd2) (w 0x2144426859f0dae 0x2862147ca0d051e 0x28922e3c4290856 0x1f5412787bf03fe))) (q (q (w 0x1abc2a888a9116a 0x3940cd85c78b8e 0x1e343d385770d52 0x1cfc41187070eda) (w 0x1d5c42e46518692 0x2844376c7250dda 0x285a328c6510d6e 0x19642ef84290856)) (q (w 0xd2c0cd83c112b2 0x20543d288090d52 0x14343ff46518ca2 0x1d9e214842b0ffa) (w 0x1f4412789910f75 0x1aa43b386af0cda 0x1e8c402834d0336 0x2582328c6510fee))))) (q (q (q (q (w 0x285e1ab82bd05ea 0x274441589a31455 0x288a50cc70b104e 0xbbc50c8a23885a) (w 0x285c32c8639077a 0xf0420487430e16 0xa44025863a9433 0x19641ab82bd05ea)) (q (w 0xdbc2048a190bbe 0x1dc43a186670cf2 0x18ee1a4819b0782 0x126c51582c10a4d) (w 0x2744286882b1052 0x288c279870b104e 0x286450b867d0cc2 0xd5c17887430e16))) (q (q (w 0x268c4b04a198782 0x1d0c38589d11056 0x28945118826944b 0x28641b788f70cee) (w 0x6ec1ab83bd05e2 0xd2431d85eb0ce2 0x202c35483c10336 0x1c2c3a188190f52)) (q (w 0xda432887fb105e 0x1ec450887968c77 0x214440188131042 0x1e5e50b84088ca3) (w 0x18ee31d86511059 0x15dc35480e50b8d 0x208c383876d0f1a 0xd241ee819b0e7e)))) (q (q (q (w 0x177c32c89588b8f 0x1aa41a583c11436 0xda42e388151012 0x202a2e3ca210336) (w 0x204a328c81907ba 0x171c416c82107ba 0xa3c31d8a1d0ca2 0x103a147c2ed048e)) (q (w 0xa82176c06300be 0xcc416642a18b82 0xbbe177886a881f 0x25cc2e0c1df0f79) (w 0xa3e1f9828e8b8f 0x176231dc42f08ad 0x137c22b46518976 0x285e4c887c69423))) (q (q (w 0xad250cc20d0fb9 0x13ec4554a1b8646 0x9240f148ab885a 0x289614e89ce9447) (w 0x21720a6c14d10d5 0x289e3bf87550e3a 0x9240ff80ff0b99 0xf041ad45cd92e6)) (q (w 0x22b42cd4a2980f2 0xe5c1ce87e4945b 0x1fe41cc87e8946f 0x77c3ec4a37946e) (w 0x3406782629473 0xecc2b64a3b8226 0x28fe51487d0947b 0xdbc1b9803f1455))))))))) (q (q (q (q (q (q (q (q (w 0x28a43dd4a41869a 0x1b6c4b98a3f03be 0x2904333866d0bd6 0xd345068a3d0576) (w 0x28fe05683d69453 0x163c2c88457061a 0x2906218857909aa 0x17343e281df0fb5)) (q (w 0xd3451488ab0f26 0x17360cd8a41141a 0x25cc3df81df0fa9 0xf1411385d69453) (w 0x1e44c081b30b76 0x28a436b865d0c3a 0x1c1c3b6856f03fa 0x28342e687f90e7e))) (q (q (w 0x1e7a2e6c3690336 0x290e4b9879d03be 0xdcc522c0950819 0x19a433f8a4786b6) (w 0x290c36b86db0cba 0x1e9c1a483970782 0x173650685cd0f46 0x22ce27c88b31345)) (q (w 0x25622e3c5c70fa5 0x171c36b8a438cba 0xd2c1e0856d072a 0x17343fb87a51012) (w 0x28ac1b745c7941a 0x260432c88f70b9b 0x15b41d980790576 0x20941e083970e3a)))) (q (q (q (w 0x28ae40b88070692 0x199c33c8659148d 0x28ac21681bb0bbe 0xd240cd8a411086) (w 0x201c3da83970782 0x28342e38825102e 0x1ffc4c288008b8f 0x200c1e087969457)) (q (w 0xdbc1b9802b007e 0x1b6c32e86690cfe 0x3ca3cbc34d0dae 0x11f422c818b021e) (w 0x1f7c42284df0a76 0x261441b842f0f92 0x1f262cd84f3107e 0x1e5c3e488ab107d))) (q (q (w 0x20840cd8443069a 0x28342e388511482 0x171c40985c70f62 0x1f822e3c5c7109a) (w 0x1e5e4b987cb03be 0x1dae1cb83490ed5 0x1f2c3f081df1095 0x213c1e0876b12e6)) (q (w 0x208c3a9871b102a 0xa3c22185c7100a 0x5c0da428f941a 0x8343dc45c7802a) (w 0x28643e3476b8f9e 0x25b23d8c76b0662 0x40c09347c981fe 0x204e4a181908207))))) (q (q (q (q (w 0x116c22b816301e5 0xcae1958408906f 0xafe15f82bd0811 0x21aa41fc1830251) (w 0x149a425c7730e8e 0x2562428c33109ee 0xea420448ab874a 0xf044c649598662)) (q (w 0xbb439c885c931b 0x1b6c33f856d072a 0x1b5c30e819b0b8e 0x291e1e088aa9433) (w 0x197450c8a498696 0x28661ef85cb0dae 0x292e3a8877b10b9 0x1eea50cca191429))) (q (q (w 0x25cc526c7d103be 0x1e432688aa949f 0x294e072820514a3 0x198c45a82190365) (w 0x66c10280791156 0xef252ac3c10696 0x29545274a57893a 0x29544014a4f8b3e)) (q (w 0x6d2401c59f149e 0x3844354a4f8b8a 0x28641ef880294ab 0x1b5c32e88aa9007) (w 0x152c1aa844e9433 0x200c3764355836a 0x294e0cd8a529007 0x19e41de82ef0811)))) (q (q (q (w 0x38432c85eb0c72 0x66c1d28a511156 0xe4a177c3c10696 0x116c131834f04ea) (w 0x1fd401a809f0102 0x17d4213856d075e 0x196433183db0bbe 0x294445582ef01be)) (q (w 0x20c41d2820500f2 0x1d5438e819b14a6 0xf041a5879b0efe 0xa3c401884d100e) (w 0x184436b8a2885df 0x19341ab48038856 0x15c4498828d00f2 0x1b544b987bf041a))) (q (q (w 0xefc0728363145e 0x66c401881d0892 0x208c3c687d50e12 0x227c0da464d8ede) (w 0x8343df807912e6 0x1f5432683950ae2 0x19363c6819b01ca 0x116c32e828706b9)) (q (w 0x137c40f89850dae 0x164c2ca881d0aa6 0x37c0d98225035e 0xda41ad83bf036a) (w 0x28a436b865d0c3a 0x66c326881900f2 0x66c4d3464d9046 0x1f52401c0e5040a)))))) (q (q (q (q (q (w 0x1c263b787090892 0xefc03c836906b5 0x22a4215881d0e12 0x200c30c86210bbe) (w 0x21923b7c78d0336 0x137c3df881f09ee 0x177c213845903be 0xed41ad86590b7a)) (q (w 0x8940d787d5103a 0x66c0da81b301be 0x7ec3df48038696 0x2042ce8865048e) (w 0x27c27b80cf01a6 0x58c01a881f01e6 0x116c22b893109be 0xefc384881d0ada))) (q (q (w 0x109c1ae835b050e 0x16f42ef88a90be6 0xda440186190c42 0x19343b7881900f2) (w 0x66c1478363040a 0xd2c3c68823104a 0x11ea069c2ef0ff2 0x34c410428f89fe)) (q (w 0xa343d040d385de 0x34e06986b685df 0x1162326c4dd0b21 0xd41674709885e) (w 0x1c00180308edf 0x2086059826e9007 0x197a426c34906e5 0xebc170489f8cc2)))) (q (q (q (w 0x89c07089b29453 0xd861468360945f 0x1f72529c42b101d 0x20a252cc7db09ee) (w 0x1f6252dc82b09ee 0xa342294a5d89f2 0xd5c2a5889288a7 0x4a252fc28d092a)) (q (w 0x1132094c05d00c2 0x2602530c5df0d06 0xd2440b4a638c62 0x167c04088ba94cb) (w 0x22ee31386d503c6 0x98a533c0d50281 0x29a621788c50562 0x116a535c43108b1))) (q (q (w 0x101c1674a6d850e 0xd41468a5f124a 0x192c43b8079074a 0x18842f988a90c3e) (w 0x207c27b881c880f 0xefc112859294bf 0x1eb427b87ae94df 0x1ebc27c87aa94e3)) (q (w 0x29d621587ac94e7 0x1db4383873f10b9 0x29e634a85da94ef 0x18740cd8229129d) (w 0x29ee1e586d10d92 0x27a53eca2f10d5 0x27a53fc6210be6 0x2a0600a8013007e))))) (q (q (q (q (w 0x1bd2195c3cd0655 0x230e01f85c71186 0x1c7e020871f0001 0x2932541c2e70ca6) (w 0x2a161248a1514f6 0xf0c36888bd0d85 0x292a542ca85117b 0x2a140694a4b8b8e)) (q (w 0x22aa542c20514ee 0x19743c48a878696 0x1e341e186d10d92 0x29ea542c0d3150a) (w 0x1e6c4038825040a 0x642069c0d3150a 0x6745114a7b85fe 0x16140a482229447))) (q (q (w 0x34c35b41498456 0x94207873481a7 0x42c0f9440f8056 0x2a1608884828217) (w 0x12e619684b90a4d 0x12ba544c24910e9 0x115a545c45d0d72 0x10dc3ed4a8d89a2)) (q (w 0x2a3e27984f708fa 0x2a461028a2f0bb1 0x2172549c3af10c5 0x1be454ac7610e62) (w 0x2a661a4836e952f 0x282254dc8f70c89 0x1ddc42e4a0980c6 0x22f254ec74f0e2a)))) (q (q (q (w 0x5c0db48bd8492 0x13242944017802a 0x235c0d941b782fe 0x253e102894e953f) (w 0x189a46bc8d70da1 0xf1c3684aa18d8a 0x2a96144886a9547 0x4fe2ee860f027d)) (q (w 0x1612307c0ff1195 0x40c0c1814f0456 0x12c200861303ba 0x53e4db85828207) (w 0x19fc4c08a451099 0x22420eec65d0cd2 0x47e39584c5023e 0x197442680951301))) (q (q (w 0x13242c244018cd2 0xa2c43549b78456 0x29160bf85308517 0x42a195c32b10d5) (w 0x131c2c1410b834a 0x2a9e4db85d7079a 0xd721d5c3ab10c5 0xf141ab486380f2)) (q (w 0x216c1a585d90512 0x2aae21788c89553 0x24f2556c4b50895 0x2abe2bc81af046e) (w 0x5fc09e84bb02a9 0x6ea0aac22701c2 0x9c1ba417f885a 0x15e43264ab18056))))))) (q (q (q (q (q (q (w 0x193411a86248c9b 0x8422e464d8892 0x2abc21884d5003e 0x8625c886a803f) (w 0x1dec3a8871910d5 0x24942fc80be9567 0x1dc205fc0791522 0x17422fcc12901ca)) (q (w 0x18429745d189d2 0x1e4492452f80c6 0x1d0c0728124956b 0x12e255bc0250052) (w 0x28bc5488aa9113e 0x227e1d3885b092e 0x200a548c8770bb5 0x19321f2c3e907ca))) (q (q (w 0x15b2326c44907a6 0xe543a44aa98762 0x77c2b689ef0f8e 0xd3438b8779155e) (w 0x1a0c44988008e93 0x248c072842b0bbe 0x66c1a687491056 0x193441e8aa90fe2)) (q (w 0x204238bc7170ef2 0x1c5e42387171142 0x27ba00fc05b003d 0x26f43e2474983be) (w 0x7f4544876a8ef3 0x17c405f87ba937b 0x2fe30e819b0b8e 0x2fc12489ad03c5)))) (q (q (q (w 0x26f424b84b90a5e 0x2aa41fe877909ee 0x19843348629003e 0x171c2b6839503be) (w 0x18740cd856f03fa 0x125c27b8020817f 0x24c440787690e7a 0x7f42e38a2f017e)) (q (w 0xff42b688a10ade 0x198430e801f0336 0x1dcc3a3885c817f 0x1b5c05f86d88973) (w 0x1bd43ae885c817f 0x2fc3a447798e5a 0x19041ae40bf803e 0xa341a486e68e93))) (q (q (w 0x1c14373c20500f2 0x119c1ca83ad0e02 0x1bf438686f701ca 0x167c4b9875f0c9a) (w 0x8144d346f78336 0x66c38680e50e02 0x16c32646fd8c3a 0x2aa437b86d70dfa)) (q (w 0x28ac373880e8def 0x119c0728395075a 0x26144f788290fde 0x3944e346e78336) (w 0x1fac3a180208dfb 0x55437e852f0e16 0x9043ff402189ee 0x187433080211052))))) (q (q (q (q (w 0x1b5c36c86dd0d0e 0x2fc49186f70dce 0x1f2a010c19b1552 0x20541a4899103be) (w 0x15b41ca83ad100a 0x843cb86d70cd2 0x8650a80d30e2e 0x107c212831700fd)) (q (w 0x5561e98592817f 0xd74120ca2f1549 0x1e4102865d0c3a 0x8454b441f8692) (w 0xeb41f188108043 0x124c37e44258ada 0xeb41f185c08dbb 0x187444f45c18ada))) (q (q (w 0x203c27b88650dae 0x24c43fb87690e7a 0x73c12488c307c6 0xff400f82050b82) (w 0x7e2b683ad0336 0x203c30f88770df9 0x81403c864d036a 0x24cc3fb870501ca)) (q (w 0x7c49183e31256 0x10942b683ad0762 0x7e1ed819b07fa 0x1c6c3be875310b9) (w 0x8f200fc01f084b 0xf8c3e945c182ca 0x7c2b683ad0dcf 0x7e50a80d30042)))) (q (q (q (w 0x8623380830f05 0x8437bc90703c5 0x1e4c4c286d70c52 0x1e0c37787590c9a) (w 0x22843c5402188ce 0x119c3c182490042 0x77c3c140218336 0x1e243c583491322)) (q (w 0x19a40108395075a 0x19343c989850dae 0x1e543c286ef0eb2 0x1e3c21586108043) (w 0x26c1c6893d068e 0x24fc04083e30f16 0x1d64326879307b6 0xf8c3c5409b8dde))) (q (q (w 0x18a404d86f68e03 0x13dc124859d0dae 0x193423387930f06 0x1e1437787590336) (w 0x1bbe45486ae8137 0x8404d83ad0e01 0x285400f87990f2a 0x1dc4435401f81a6)) (q (w 0x66c52540218e86 0x26dc2638ab28137 0x8a445a86cf0b0a 0x1b0c31c83bc8def) (w 0x81437b809a8e03 0x249204dc01f108a 0x76603c894f03b2 0x66c1148017027d)))))) (q (q (q (q (q (w 0x11a41608102802f 0x25cc2cd836f06ba 0x1b5c2e788f71152 0x186431085df0d92) (w 0xd2420f80350c3e 0x1fc4102894f00f2 0x1c543bb88011022 0x40e114819b0e9e)) (q (w 0x4fe39c86ff10d5 0xb0605085f50cdd 0x4c01f8a7f0b8d 0x2a8c09f4013802a) (w 0x8a42c284c7136e 0x1d940ec8762807f 0x253c526413f80be 0x4fc01f86c90c3a))) (q (q (w 0xfe124819b0452 0x88c26384b7002d 0x1b143198585136e 0x167c36b86d50c3a) (w 0xec4081813f007e 0x66c2b68395075a 0xf8c3fb40178452 0x1b2430e894e807f)) (q (w 0x66c114803f1546 0x26c00b856d075a 0x5e376801f01a6 0x1d8a00fc3e31015) (w 0xfe031805d059e 0x1b4204dc49513a5 0x37c44c41038d92 0x76627f847c827f)))) (q (q (q (w 0x107e0028007005d 0x1bb62ab855b1401 0x4d237bc42d10d9 0xd6a382c109041e) (w 0x1c360d986418c82 0x161238bc229078e 0x112c43b86cb029a 0x149c294832d057a)) (q (w 0x121421485b3098a 0x1d920a6c02b09f2 0x14bc353868711fe 0x54414542bd890a) (w 0x224422584050b0a 0x1a9c35286870d8a 0x121421485b3098a 0xeb420e432d8056))) (q (q (w 0x1b2c2c18719077e 0x1014383870310ee 0x149c0a683290662 0x12142d984c5065a) (w 0xaf41ed829d09f2 0x112a0a6c4f90b66 0x1b64343866112f6 0x13140a6859b0dae)) (q (w 0x158424284290b66 0x18540c0414d89f2 0x14a40a882fb0bb2 0x47c2c185850a5e) (w 0x1984448844b080a 0x1b6434386930d8a 0x16cc26286d70daa 0x47e27c84850852))))) (q (q (q (q (w 0xbd414f83e10665 0xbdc1ff83328303 0x112c43b86cb0b06 0x172432a86430302) (w 0x131429785270096 0x53401584850852 0x13e42b0811f0b36 0xac43541818b66)) (q (w 0xbde10581f2857b 0x75c0d6875d0eb6 0xd9c308877b032e 0xaf42df863f053e) (w 0x161407e82fb02a2 0x112c202872b0b06 0x1a1c34986c51122 0x5340c086a70d4a))) (q (q (w 0x121421484c50056 0x47c2ce82470b36 0x5362d984f90ac2 0x12c199828d0e71) (w 0x1042eb83ff0cae 0x1614297852702a2 0x1a1436286a71122 0x1a44349801905f6)) (q (w 0x53423688970baa 0x158427c811f0b36 0x16cc2628429090a 0x53621b828e823f) (w 0x1bf20a8ca910895 0x1a920c0c42b1522 0x3bc22c41d78d0a 0xa7e0dd8626851f)))) (q (q (q (w 0xd7215ec275056d 0xd241cd80790c62 0xd241cd8862865b 0xd9e0dd86668667) (w 0x2b448643ff86ea 0x10162c8858f08b2 0x163c11c823b1129 0x8ec024452f8b22)) (q (w 0x23cc16645c98472 0xdd44e684708bab 0x10c27845d98ace 0x135c02444f1808a) (w 0x39c4e0461589b2 0x18c627a885e81cf 0x16b2321c56712a1 0x33403284170162))) (q (q (w 0x264443888aa8db3 0x1b0a37ec3970692 0xc941fa47198bbe 0x156c0f5847e8e37) (w 0x190c34789a283d7 0x15ac43a468f8692 0x1b8c008885c8e57 0x261c4c840118dd6)) (q (w 0x1b8e1a4839b00f2 0x18c614e842d0c61 0xf6c1df80bd0841 0x152c3a446eb8652) (w 0x1d261468893036a 0x4d409c81690325 0x39420381b48eb3 0x11fc2838112880f)))))))) (q (q (q (q (q (q (q (w 0x76a3cbc47b0ebf 0x11141ab485f875a 0x1b142c185eb0376 0x218e1ee89a0888b) (w 0x21b627a842d117d 0x602448c0790e2d 0xa7434441818926 0x225e2aa85a8912b)) (q (w 0x792448c34b1121 0xf3c2c1489f8c5e 0x23ce54f85849187 0x1d2607284950e91) (w 0x223e07f829d111d 0x243604f896703c9 0x101a42cc0e510b1 0xf8c332440780f2))) (q (q (w 0x19961a5839b12b6 0x298a1b0c3a706c1 0x1c82495c0790736 0x186431088f70be6) (w 0xe6c03c832d0366 0x13dc2ce47218692 0xd2c1e3835a927f 0x259e1e3858692a3)) (q (w 0xd2c4bdc39b1321 0x2f605e895c930f 0x1dbc05086eb1099 0x192c2f9866d1312) (w 0x189c315862d0bd6 0x5d408a46eb806a 0x25762b080d2909b 0x258a4d0c3b105b9)))) (q (q (q (w 0x19740814963869a 0x26b61f183728207 0x224a482c0811209 0x1d2607287490a9a) (w 0x1d22449c34d1359 0x229e24a828d114e 0x26124d6c5330841 0x14342d549bd87c6)) (q (w 0x235e46b88989383 0x15d24e3c20f0ae9 0x1e445349ef8762 0xdcc05e809c914f) (w 0x2f6008864c813b 0x8c02c802d10b9 0x72c10980f48047 0x155c0e3402d838e))) (q (q (w 0x55e0ab814080b3 0xba2326c15d0325 0xf8c2cd4a018602 0x137600884dc9457) (w 0x2232024c0110091 0x442ff488d8022 0x24f6008893c8bff 0x24ea46ec01111b9)) (q (w 0x44220493b8022 0x189600886248883 0x1b1a270c01109c1 0x4401946c78022) (w 0x27fe00889fe8067 0x142018c0110061 0x4401740518022 0x136008804c805f))))) (q (q (q (q (w 0x1122027c011009d 0x4440144498022 0x101600884049007 0x174230ac0110c29) (w 0x4420f45d18022 0xf9600883e4883f 0x14ba2e4c0110b91 0x15a430740118022)) (q (w 0x183e395852f901a 0x273c525c4f50f59 0x1ebc3d2848b053a 0x1bc00e4a4d8f42) (w 0x1be0398934803b 0x106020869f099d 0x16aa267c18d0a85 0x15dc34fc51704a2))) (q (q (w 0x298e12985ac926b 0x8ec2c94a7f87e2 0x12226ec57909ba 0x255a544c311015a) (w 0xe845124957896a 0x256e1cd895a944b 0x122548c2130035 0x7240e280a902ca)) (q (w 0x7dc42681f48153 0x15ac2a7836a909b 0x2abe25a849e86d7 0x15ba4e0c57b1381) (w 0xaf41704ab3841e 0x189c43a4ab985be 0x1b2c2c148758376 0xa3455dc44b10ee)))) (q (q (q (w 0x1a9436289be957b 0x160a2f3c5e70796 0x12444ab4abf878e 0x2b0613d829892af) (w 0x2aea561c3cb137d 0x12f42264abb898a 0x7240358440958b 0x122c2168a24958f)) (q (w 0x244e14389129593 0x1b141ab8acb8b06 0x2b3636b86d50cba 0x16b2567c08111a1) (w 0xa241ab4ad1849e 0xf8c32143cf879e 0x9f40ca4ad3869a 0x2b5e06780f495ab))) (q (q (w 0x160a17bc19f05ed 0x119c0474ad98796 0x2b760cd86ae95b7 0x2aea4b1c39f12c5) (w 0x79255dc28d0796 0x15dc3054adf8332 0x2b8613f82b68c17 0x1a62571c56501a5)) (q (w 0xdac4c84ae5913e 0x2b9e06b811286d7 0x6ca45ec5b51179 0x23ca574c0790402) (w 0x16d42c148f38452 0x214624b885095d7 0x77636481dd0d99 0x792339cacd0ce5)))))) (q (q (q (q (q (w 0x244264aed833a 0x2b1e0cf8441158e 0x181e01a8607134d 0x23b2577c37d0ad9) (w 0x25e414b48ed87be 0x24076844092f3 0x16361e5858c95e3 0x198a579c2491195)) (q (w 0x144014af58bea 0x74602d81d09007 0xc00380050d8d 0x74423f46c780b6) (w 0x2bde02d8515068a 0x2b52068c0d102ad 0x5bc53341578636 0x2b56015885a94cf))) (q (q (w 0x255a449c5631125 0x122c31849578856 0x25d621689748c63 0x280a503c56b140d) (w 0x15ac4ee4a03864a 0x2abe2158aae93bb 0x29a2425c70f1095 0x8043714a699556)) (q (w 0x22460cd88908dc7 0x34a564c4f51591 0x6ac00b4af98b2e 0x10061cd8400802f) (w 0x217238bc19b0e2d 0x12542034afb8056 0x1d2624a8748880f 0x2a9a55dc4911575)))) (q (q (q (w 0x15a44364aa78b72 0x2af62148abc90db 0xf561ea804507b1 0xf6628c80570a35) (w 0x39a28cc56112e9 0x8044ee40e7897e 0x146e0cc86e2897f 0x5a371c1ab15f1)) (q (w 0xd2c38b40178b2e 0x101e10284068e2f 0x21b24bac5b91575 0x121c55e486d891a) (w 0x200e02d880293bb 0x3945284abb82ee 0x2be605a8884957b 0xb7416f83070531))) (q (q (w 0xd6c1df809c8533 0x18b42f585f30cda 0xe6c100872b0c4e 0x6641a4808300f2) (w 0x2bf60bc851c813b 0x16a257fc5130b55 0x2c0e1f78b018a22 0x26d2582c25515fd)) (q (w 0xbfc0c749b594f2 0xf1c3fc4b078626 0x292c3d54b098786 0xc20f4a4b8f5e) (w 0x12143f8441f80b6 0x2be42d44485890e 0x962585c05b0b5a 0x1c8c3c14b0d816a))))) (q (q (q (q (w 0x2c3e38c85828e47 0xd2c3d14b118692 0xe5c1ee84089627 0x2c5e0ce879c962b) (w 0x2c661a4839903a5 0x17ac225858106ad 0x166423645818d0a 0x160433386910c86)) (q (w 0xd24214829d090e 0x166614683990ac6 0x13f62de84fd0b35 0x2c6e0dd86d50b45) (w 0x1eba58ec3ad0715 0x6742ef4b1f823e 0x15944dc4b218d86 0xe644ed4b238b06))) (q (q (w 0xc4c53d4b258692 0x16c099801a94f7 0x9f613e82e88267 0x1652593c0890099) (w 0x62c19e86250bfe 0x62e02d853b0a72 0x1eb2594c4fb0f59 0x2c0484b2b896e)) (q (w 0x14c02b82b5165b 0x28160758a04965f 0x9f2598c08b03f5 0x27341bb427d8636) (w 0xa741d085670c62 0x2cce10a857486ef 0x2cd607f848f08e1 0x137602d84dd0b1d)))) (q (q (q (w 0x50259bc1710281 0x2ce625784a702e6 0x16c00180070045 0x22de1d688b69677) (w 0x222459ec1770225 0x149a59fc55b08fe 0x2be423e47338e66 0x2be602d81f708fe)) (q (w 0xb6a56cc5b515b1 0x7325a0c05b0036 0x23a0e6c16502c6 0xc3c0544b4386a2) (w 0x16c077828f08b6 0x16ac55d81fa968b 0x2d260b080f8968f 0x190a562c42b1589))) (q (q (w 0x7425a5c34d07ba 0x140c487847b0556 0x140198480969b 0x16c4018003000e) (w 0x2d461558480969f 0x2212024c05b0091 0x16c01c488580b6 0x6e02d801a8073)) (q (w 0xd12446c05b1119 0x16c2ff434580b6 0x24f602d893c8bff 0x24ea46ec05b11b9) (w 0x16c35a493b80b6 0x189602d86248d6b 0x1a270c05b09c1 0x16c001400780b6))))))) (q (q (q (q (q (q (w 0x1602d80048007 0x1012224c05b0891 0x16c30a440580b6 0x174602d85d08c2b) (w 0x17221f2c05b07c9 0x16c00845c980b6 0x2f602d80bc8023 0x2a42054c05b0151)) (q (w 0x16c5444a9180b6 0x25ac25e888680b7 0x145c2d548878856 0x2a261fa85b092d7) (w 0x2e41f582510009 0x2d4e2aa88970b56 0x286e23e8a1b08fd 0x164c2c784e50b91))) (q (q (w 0x9f406a84b096ab 0x2d5e26b88c508fa 0x25b627d899912d9 0x266636e85c50d81) (w 0x1564258815914cd 0x8bc0244b598aaa 0x4240fb42318462 0xc5618a82b496b7)) (q (w 0x3d2367c5f50d9d 0x1106220807d0086 0x2d7621d8439005d 0x2d7e2bd85110b61) (w 0x4dc09a815b0325 0x8ce11982ce8327 0x154c1c982b30d8d 0x2d6a167c5a9112e)))) (q (q (q (w 0x192104c19f0412 0xc0194b5b814a 0x16ba5b0c2b10566 0x138429e4b638a06) (w 0x5f4194854096cb 0x173c3258127059a 0x14e40af80ca96cf 0x145b04b698a82)) (q (w 0x2db617183bc96d7 0x252229fc16b0a7d 0x22c5ae4949896a 0x9341258b6a96df) (w 0x10bc4294b6b8566 0x2dc6158803290a7 0x1c5e03c87170fc1 0x7ea5a8c51516a1))) (q (q (w 0x219a5b9c257010e 0x142c2d54867854e 0x164c11b85d096eb 0x6940264b7792ee) (w 0xc0888b3096f3 0x6940114b7b834e 0xfbc4014b7d834e 0x5d40894b7f87e2)) (q (w 0x2e0e217847c9703 0xb1a5c2c57b0b61 0x198432585271226 0x3ae07582629227) (w 0x2241c94b87885e 0x244c3654b8986a2 0x2e162868b849227 0xdae333862706d5))))) (q (q (q (q (w 0x2e2e11c84e70b21 0x24f24dac42d1369 0x154c255415582aa 0x154c48c44ab895a) (w 0x24661e38838895b 0xa5a49ec42b02a1 0x2e3e16b8b8d860e 0x160c3e883cb0fa9)) (q (w 0x1ef42b387c29723 0x15ac2b4880c9727 0xe943fb4b939726 0xe7c3fc4b959012) (w 0x1f525cacb950736 0x159c3724b978b72 0x2e6e2dc88249733 0x20944038397102d))) (q (q (w 0x2e6e2d98b9a973b 0x2e6c42485b5103d 0x20a421688269737 0x158437249e793ce) (w 0x20d414e87f08dcb 0x2e8621d855e973f 0x212440883e1103d 0x20541f088229747)) (q (w 0x84c0e24ba5909e 0x2e643728816974f 0x1ffc21687fc9733 0x20041a488109753) (w 0x2eb6216846e9757 0x1e943d686310f41 0x16d43da4baf8f56 0x9540024bb18f4e)))) (q (q (q (w 0x15943e14bb384ae 0x5c42544bb58ac2 0x12d44234bb782f2 0x16cc3ee4bb99082) (w 0x1cec5dc882e9777 0x2ee61c082b48e77 0x20421bbc08306ed 0x1e543f887c7111e)) (q (w 0x15a441d488f906a 0x206a5decbb50f9a 0x209c3f687ab080e 0x15242b087fd0f22) (w 0x21045568846977f 0x16dc4114aad905e 0x2f065cd884f108e 0x1bda48dc19f1235))) (q (q (w 0xe8c4044bc381fe 0x2f1e1a489ce978b 0xad25cbcb970fb9 0x81c35d4bc984ea) (w 0x2ca659487aa9797 0x168a46fc8df0edd 0x15c12c4bcd89f6 0x213c2b08838979f)) (q (w 0x1f6431887dc97a3 0x20025e9c7d30f9e 0x1eec3f287fd06ee 0x21221bbc7ff0fee) (w 0x1d25eac843096e 0xe6440b4bd780f6 0x2eec3f14bd98fea 0x1ef4297878a97b7)))))) (q (q (q (q (q (w 0xc0413b82968a5f 0x29c653887b497bb 0x213c5efc0170f65 0x2f665ec880697c3) (w 0x97a5f1c19d02a1 0x16d43ea425f80ae 0x14fa5f3c7e117cb 0x8a43cf453f82f2)) (q (w 0x2f2e0cf8bca97d3 0x16a25f5c19d10d9 0x18c44234bed82f2 0x21043f988151072) (w 0x97e02a825e97df 0x1b443d789bf0f59 0x201c00b87a297e3 0x2f6e5ed87e097e7))) (q (q (w 0x2fd60d081a313fd 0x2fde40283491029 0x1f545fcc5b70fb9 0x12dc3e34bfb8fc6) (w 0x2d420f4bfd8f8a 0x1ecc25f87ca97ff 0x294c4054c01902a 0x300e10881c694a7)) (q (w 0x20f2602c9a30f9d 0x20ca603c83509f6 0x301e60384f909ee 0x1eea604c2490f95) (w 0x1bc0fd4c0b8492 0x66c58b4c0d8aba 0x303e0c2826a962f 0x30463e0811f0f8d)))) (q (q (q (w 0x1eca5bcc1a716f1 0x88640a88050442 0x304e2538173095d 0x1db260ac06b005d) (w 0x1bdc40d4c1785da 0x190c3e14c19903a 0x2e7c3444c1b8f72 0x203a60ec7f10f8e)) (q (w 0x26444064c1f9322 0x297652e87dc9843 0x1eba532ca65100d 0x5c3d74b2b9656) (w 0x309652e859a9847 0x160c3ed84b70fb9 0x30a65f48586984f 0x2fd2615c1950721))) (q (q (w 0x1f40e54bf58aba 0x211c1e5881e985b 0x1f9c5e287f6985f 0x2e5c3f04a37946e) (w 0x20c1d0890c978b 0x1f3407f803503fe 0x20ec3cd87f50f6a 0x26943ce4c31977a)) (q (w 0x30c440b49a58f02 0x1ebc1d0888e9863 0x2192447c7f11022 0x80c124899d933a) (w 0x1e043ce80ff09f2 0x30ce00b87af0f56 0x7ca61acbc101a5 0xd41644c378222))))) (q (q (q (q (w 0x30be61788009873 0x30ee41a85b31075 0x120a61ec19910d9 0x166a61fc321064a) (w 0x146c4074c41980e 0x1bf43e34c438f8a 0x207c4088801185e 0xd243214c2f8f5e)) (q (w 0x1f6c4c287dc988b 0x1e8c0728788930b 0xa741cc8bc6988f 0x1ba637487ba978f) (w 0x31263f583a70ff5 0x312e1cd83a70fcd 0x229a5f3cbe70fc5 0x1eb43ff83490736))) (q (q (w 0x31363f78793101e 0x1eea627cb991881 0x1f6a628c7bf0796 0x101c4114bd397a6) (w 0x1fcc4028799105e 0x20642dc882a98a7 0x315e192851e98ab 0x1e9a629cc530f65)) (q (w 0x23d262cc809065a 0x3fc3dd4c5b8852 0xcc43f24c5d8f12 0x3fc5d64c5f8ff2) (w 0x1e2c406880f0f7a 0x27f64fe87e2975b 0x60a630c4fb139d 0x1672025c04b0c26)))) (q (q (q (w 0x130453e41839206 0x184e102809e8b3b 0x240e114819b0445 0x318e015802908e1) (w 0x1eb2632c5c90b25 0x132c2c14c678452 0xa7416643cd879a 0x31a6031805d0ed2)) (q (w 0x31ae031805f0821 0x6ea636c19b0f4d 0xd5634281d506aa 0x177a0f3c62f03cd) (w 0xd543484c6f8336 0x10a407281ff0f92 0x2e441043558332 0x204408f88149043))) (q (q (w 0x1fec622880a98e3 0x31a43b14c73904e 0x6740dd4c698ee6 0x1ff462e86e898eb) (w 0x142c12885ae8dd3 0x20544ad87b298ef 0x13143ee4c79900a 0x147263dc7d70b06)) (q (w 0x1eaa63ec05500a6 0x1e7263fc7a90852 0x32063df87bb1156 0x203a5e7c055179d) (w 0x269c3cf4c838e56 0xf2c5884c858fa2 0x321e0cd89b49623 0x201a644c20303c9)))))))))) (q (q (q (q (q (w 0x1ed2645c7ff09f6 0x13ec4074b299652 0x33c0184c8d902e 0x1dc06f88e8991f) (w 0x23a614681c7038a 0x20c10181e70cdd 0x16d406941e78d12 0x1ee2648c83b1036)) (q (w 0x16e44004c93833a 0x1ccc2c14c958ff2 0x2f8e1468be28e67 0x95c55d841f1149) (w 0x56c0ae81ca992f 0x326e14687f49933 0x11b2578c1a115e1 0x13d4421446d8baa))) (q (q (w 0x10d41fb45d5980e 0x201c495881687ef 0x20ac27c8830993b 0x211c27c884e993f) (w 0x328e0ba811a9943 0x1fc2652c0170f51 0x2044400882b1632 0x308e61188489633)) (q (w 0x1ed253cca7911e9 0x1b403e4ca792ba 0x1b60b181cd038a 0x1e6a0e6c6ef06ad) (w 0x32a63da87f5080e 0x1eb2563c20b158d 0x20d2655c7a9096a 0x123c3c74b199632)))) (q (q (q (w 0x32466488838995b 0x32be18883090a85 0x32c6214828d0399 0xd863e7807906c1) (w 0x276a57dcafb06dd 0x1e22659c9750a96 0x1fec3d188010dc2 0x9cc0b1889c8dc3)) (q (w 0x4e40678b4901f2 0x229a44ec18d026e 0x37c53648a7840a 0x304c06884ae94db) (w 0x98a609cbdd1693 0x5e42904cb581da 0x1b44042895a996f 0x1b142dd8aa69973))) (q (q (w 0x1fc42468786954f 0x123c24587949977 0x16d44034cbb9976 0x2f445ef4cbd8ff2) (w 0x20c3fb4bdf909e 0x150c4e58190997f 0x32a665488309983 0x1ebc3f884070f29)) (q (w 0x32743da4cc39056 0x308661087c2993b 0x2eac4088ba3142d 0x304c22c4a17972a) (w 0x2e8e21884d508ae 0x1b42535c4d514d5 0x59402d47198e32 0x280613b8a0080b7))))) (w 0x1b92037c38700dd 0xc845dc43878b2e 0xdcb 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447574532),(1,113261375897747),(2,113261375938718),(3,113262785314974),(7,106663500726356),(8,1139548160517513397),(9,396347557091360773),(11,8855193830495250989109),(13,1376393),(14,14161445013),(15,1026938371308290143),(16,1026875695722496004),(17,13020446866),(22,616563055272628431878146506900),(23,106663500767378),(24,106663836401810),(25,109414427410578),(27,123158188531870),(28,1638537),(31,12101964889459450740753),(32,277331515939669825595971338244),(36,13691617436),(37,504430099253297158),(38,106663500832914),(39,106664373272722),(40,113812473921682),(44,1130506872912519316),(45,15906611389),(50,105563922088092),(51,1080961229026328744),(52,1067476271016558792),(54,8744603468835490996380),(55,14967005335),(56,100067571908759),(62,10470203538),(63,1080978823360118984),(66,3121493),(71,100066162565266),(72,117658348609682),(73,117659959222418),(76,136903694672053),(77,292186494216537481934262386729),(78,557135886174864545718131417141),(84,8744675526429528965284),(94,139103993340097),(95,72543851202621598749753504),(99,1080969475564863656),(100,123160268906652),(101,864788446912544936),(102,123158188531868),(104,11678343333),(105,9371954894728305049718),(115,13134563722822712467501),(116,1315079681447624741),(117,8449626709238943654051),(121,810742502202319010),(122,1026915284316102818),(123,1026919682362613922),(124,1026919682631049378),(125,1026919682631073957),(128,161635054714919),(129,1535797850066878517),(133,855785096552505507),(137,819750800968704162),(138,1035923583082487970),(139,1035927981128999074),(140,1148557009912471767),(141,1035927981531652258),(143,572025879736934501),(144,3137877),(148,10920940896786378424337),(153,12416589961),(159,1387199403328471093),(164,114859537995197537136820269),(166,132506923622598),(167,1589841045595455580),(168,292186494105857024639434784818),(170,9335178527113058197692),(171,126457461932231),(172,9224444022773874507949),(191,15385116041060580737074),(192,292188005373811998570121150505),(193,316951038064047618514278383678),(195,1148550410090700969),(197,9335137999664952647873),(199,1080987069898670284),(200,1008921229322191048),(201,72542633555360055240736904),(202,1035941177416278210),(215,139103993372860),(219,911162559152462536124746014761),(220,103367511445549738097262662),(221,1878065922376876082),(230,292183471348527576355487383602),(232,113262516822174),(233,267426182052153898518723575881),(234,3416373),(235,3023205),(236,1085496718316552358),(237,136903694753973),(238,7727915007308234259245085636616277),(239,16711688375),(243,2393539759583405608214330243096614),(245,1040440377990373555),(260,1040432131384615062),(270,3514697),(271,2695465),(272,102767992790125914090045508),(280,112163139592373),(281,55834228730646468823265333871926345736),(287,138551351550132),(288,51177002023295673271110529402470973444),(301,139650863194294),(302,1080994218402152605),(303,139651869827254),(305,1031448572905144484),(318,13691871431),(320,2190757759251544708891062984843332),(322,76473782480591128341561539),(325,30528070480676712874033156),(327,1062975421308903593),(328,1459221259950293061),(331,112163609419970),(332,8412688185645275299976),(335,1400684361875603506),(336,459406749175250950),(337,179227241136199),(346,963883583378350274),(347,1035945575865442498),(348,121509458256066),(350,1035945575865442501),(351,871548476862227120909634297925),(352,12654862782120434253832),(359,631421359645206690014715691158),(374,12987084341976450662417),(375,7379508332947789357108),(379,1121500773102297254),(394,963885232645791938),(403,71939609662749818444439754),(405,479138842808155304447481791631352582422532),(406,26297272829388478942191666),(409,1531271707766587445),(410,127006881947811),(412,1148550410023805104),(416,140203907703006),(417,1148557009375445199),(418,1148549312122773662),(426,21103888022369374658323511524024819753),(428,1535792350696718391),(432,102766074229619623637721141),(435,1544799549951459378),(436,2039897),(437,1029994525689216141678560600102),(443,594281949503896141948328329300),(451,126458199531639),(469,8523409194030192017609),(477,186922882998277),(486,14020102025497818177613),(487,102763306749625409194270793),(490,16913268957),(492,1144046262788374758),(498,8302039254095380144290),(505,139653010940118),(507,1126025815018348707),(509,628941550151857779655327350942),(511,292183471200949118516110704662),(512,127243796369430064438878241),(514,9335178530961617600716),(515,30528955996465790372429865),(519,99139296414993015154343943),(527,113261375897751),(530,2064508),(544,564556275180358766082416353426),(546,69288605738238684148605590989976518706),(548,139103993299137),(553,107598382910851810100584484),(561,1531272257656758277),(562,3023129),(563,136903694753975),(566,19608344260406572436250161416688418824),(578,1080973868778971237),(597,1071986469458493610),(598,1148555909863891142),(604,15435874308),(607,1396163717401862197),(615,1085497266528592041),(622,1139548160450592949),(624,132507057823900),(625,6287839159696487450271156013514790),(632,1135037413930598557),(638,68623991745297986775186636273010999302),(652,13208440772759567261766),(653,3468379745758248099893),(663,767592345487589822659620749368),(671,1085497266528575663),(680,1945619916787433522),(704,69288626020644056559934385332880556100),(710,12544348973408069525572),(716,319426918142550820120454406217),(718,51177813408822986961761206062419066884),(733,26105397252),(734,3383679),(735,26373832708),(736,1067458677488124060),(737,1878065922376876085),(738,2924853),(739,1387139475112869893),(740,139101912670389),(741,2039865),(742,6936876269129219419158338951774212),(743,3481897),(744,139104127590556),(745,3547433),(746,76775645036653097404719207),(747,1747438439814529028),(748,2109625644049796111800783270625302),(749,1909591119768469554),(750,1823999633479827460),(751,1860051523867394098),(752,1126030764498788557),(753,459414445756645382),(754,136903694655657),(755,316950433158366409985731764297),(756,12544348973408136634373),(757,3416405),(760,3449113),(761,3514649),(762,3547417),(763,16711688361),(764,89468922835185321613008913),(765,3219749),(767,139101912703165),(770,3449129),(771,2109581070651414720758755686137892),(773,1148557007965921461),(774,16711688373),(775,767592345487049329129604661289),(776,1896080320886358066),(777,84628054238694336826081288),(778,130307900350620),(781,108203214755541699464314918),(782,3449141),(785,112712828297396),(786,139103322218668),(788,3449143),(791,3547447),(792,13208377722364716834889),(793,3416379),(795,13208440772759499882534),(796,3383643),(797,129757876101316),(800,11400502217102437531668),(801,103366958029716727928602697),(804,127243279833567804797796360),(805,3481929),(806,1080969476370210990),(807,3219787),(808,118781131232249163129421828),(813,2892117),(814,3449173),(816,3481969),(818,4685887373722404708405),(820,3449175),(822,3514711),(824,3416411),(825,2553742961761676986173387221935310853104115794),(826,1148555359034204350),(831,3514721),(832,8523395679381676802206),(834,3416421),(835,3449189),(836,12617964804669790797879),(839,21269940099888834617535075798051627081),(841,3449191),(842,3481959),(845,3383659),(846,3416427),(847,1148555359436677295),(848,127006882062499),(849,316951037621289730848450019383),(852,140204713033950),(853,900825485369057349),(855,1927605518277951538),(856,1040435979809480854),(857,8892371093252514169000),(858,8892371097102147149992),(859,1474612),(860,98967523492005),(861,68915560935102388437794964),(862,8486258940773246214184),(863,35666927663856757049540663),(864,11363757354887600840745),(866,3416445),(867,8781690634858308944030),(871,3121433),(872,1711438235534327861),(873,316951037805703120691959095346),(876,9408965496808611782812),(878,13134590746069744132137),(880,594280134270285107464508178488),(881,8264898020136545337397),(882,1004422027338637506),(883,117660630114399),(884,6288116484562412536297085777412146),(885,3468072152109963269455954314677592716210413590),(886,8781708636060866953378),(887,1535792350696718386),(889,139652339515511),(891,108203214796076295335501862),(894,29319919527919615060926517),(896,1715923141249351754),(898,9187518980837935972488),(900,129757876101284),(902,1866199586675567109017255218135060),(904,14094177263506701672558),(907,9298023752662285484085),(908,316950433342793312277860098098),(909,1076483471210889374),(911,224855228514308),(912,2393539760490099927886007181393942),(913,762639979686937866331388051510),(915,8523251547150365376681),(917,11437373172956122243122),(919,1062975421309100233),(921,316950433158379923533862764624),(923,7969961829224622350486),(925,1135039063198040173),(928,12544240887017348177993),(930,6288118973741781927445934694088726),(932,7220787909387434624548686228955156),(934,1053904442527359060),(940,72542633555358955729092744),(943,596759340776688951028031488162),(947,1148549303397802068),(949,1121506270793760822),(951,99135754527527676485861417),(956,1490998),(971,72846304045465841240965282),(984,75264487608987683520127030),(996,108203546810446375008264233),(1025,113261375971486),(1033,8449626722434090123464),(1040,1004408832393609375),(1046,136354475982943),(1051,8449626707038980866210),(1055,6166585413867124878205424291315720),(1061,126450682921004),(1062,69520023853916902279889046),(1064,7464243685181435996735687442898985),(1065,1040457421293019305),(1066,1040455772025462947),(1067,1071980967269023828),(1068,2535581005434330242943113635471401),(1069,26306805766),(1070,1073790980),(1071,1121520016703365301),(1072,8265042120479133573189),(1073,106390195001530327400898633),(1074,1720445434923434039),(1075,8523301092793580413097),(1076,3383607),(1077,342297762009759748),(1078,34156102471260893316792361),(1079,125351238590548),(1080,2810197),(1081,767558491468922935149192429609),(1082,292183471164033101374498988082),(1083,3481957),(1084,2941239),(1085,1008905279020638229),(1086,13134568225872584024105),(1087,1126025815018324131),(1088,139104999809227),(1089,8634112177563251892320),(1090,131404995747998),(1091,38690238409141350639829034),(1092,130857387475139),(1093,316951038064047620163478732892),(1094,1085493419445616796),(1095,4868347821979383043440038076350558),(1096,562998337637646389),(1097,1540300897455366166),(1098,12618036865013211799607),(1099,140203706269907),(1100,1387177408465379364),(1101,2924885),(1102,4888625283148050815123417816440968),(1103,130870573657116822674391062),(1104,16711950551),(1105,16711868617),(1106,1121496924677259414),(1107,30528623955077412745027625),(1108,3514709),(1109,12544222869869589839925),(1110,3137879),(1111,2576158206761961917238938274676798),(1112,15827702778744751554580),(1113,21270224090766322954824792447021391945),(1114,3547445),(1115,9408960997608574828694),(1116,869299193969549462),(1117,566265752073565834223544982542906997268530),(1118,4686036009553343471669),(1119,2393596711475411674343643319517225),(1120,16711590057),(1121,14020102025498287841357),(1122,130857387729094),(1123,1148555360108077246),(1124,1071983720075550921),(1125,11437512784544570728486),(1126,1148555359436914895),(1127,1391677162620862514),(1128,1121500773102297238),(1129,1720445434923245630),(1130,16711606453),(1131,4722929483404359933988),(1132,103669742715787666243502102),(1133,1148555359436857551),(1134,139104396091548),(1135,107900466719733738002481193),(1136,1085481873298743472),(1137,14093889002891899494455),(1138,1071983720075288745),(1139,1148555359705424094),(1140,255922915840005653940270428147788284575817),(1141,14130692406402655993892),(1142,106390195064596115682426960),(1143,12618144968447101689926),(1144,8707894651365222883492),(1145,38690238400106110617272340),(1146,886400735498763035597200875593),(1147,3383639),(1148,2393557093766823631470802915344404),(1149,21270224090766322954811278349268828233),(1150,2924855),(1151,107599010140683813457141833),(1152,3137917),(1153,1414199006632255530),(1154,828762948695810071),(1155,16711876665),(1156,130857656180934),(1157,130857386663975),(1158,2393542227604802178607947960188936),(1159,1148550411634622630),(1160,8523224525002509672598),(1161,518628380923031078766592502597803659829318),(1162,1085494518957662415),(1163,1031448572972261540),(1164,1135033556780425301),(1165,9334921797192467783828),(1166,140204712902846),(1167,1148557008100139191),(1168,1035937876733141093),(1169,1080989268317634665),(1170,84628054328772927718424596),(1171,127008962543780),(1172,8486529212276762550358),(1173,27808503967444253914079282),(1174,1085494517749383343),(1175,1026913081601368137),(1176,1121515610670022728),(1177,9187505488726120464470),(1178,1148557008704118959),(1179,812122821762973238486863757353),(1180,2617376772),(1181,8744810658610559033516),(1182,292186494216551001529841647666),(1183,115457138711701987275923518),(1184,1139548160047980749),(1185,125909249695949),(1186,8523224525002375504008),(1187,11363730333291782774825),(1188,294663885452396280366309482537),(1189,3947941025936226435076),(1190,7017978670445036369236735538806788),(1191,11363577188362316300329),(1192,1531292598688981012),(1193,936859236700323909),(1194,2190757759251544668354817846444052),(1195,13134590746069744394313),(1196,106390195001530327535157321),(1197,1531274456680013877),(1198,76775054497614274967363687),(1199,108205022599515166275854434),(1200,3689691127900639641604),(1201,1540295950257020950),(1202,30528513202534481903271940),(1203,1711438235534270524),(1204,11474271161403022950408),(1205,1148555359436652719),(1206,316951037805743658587573174310),(1207,911162558709727166457323462729),(1208,1121499673590669476),(1209,1720445434923302967),(1210,37783101282035265012670537),(1211,140204713017564),(1212,8523413687733207998630),(1213,12617996332616766865463),(1214,8781690634857772146851),(1215,1711438235534458977),(1216,12544200349672563974164),(1217,936859236566106183),(1218,945858734197148395775206539358),(1219,1540282755446382647),(1220,12544200349672563974212),(1221,1711436585461710945),(1222,102762421346443917250936905),(1223,103367511432038939215151159),(1224,12617996333166656897079),(1225,3615985225196395708471),(1226,2810167),(1227,619041959399944847107084877986),(1228,37783101309058509292609577),(1229,3137847),(1230,2596462901704762542436816211296294),(1231,2393596711475411674343643319541801),(1232,9187491969137722818696),(1233,871548477452536443168008872009),(1234,59486644655632043297550292272284450868),(1235,11363577186163293044772),(1236,136903627710648),(1237,9187518998432739565704),(1238,72846599242925462586622112),(1239,2892073),(1240,7261734063089551181660026059612198),(1241,1387141674337476644),(1242,292188005373825520915821674546),(1243,1711438235534499885),(1244,14056995514745889865822),(1245,9187347847901326213280),(1246,115457138711701987275923543),(1247,14020102025498623565916),(1248,140203505017022),(1249,2793783),(1250,14363025571),(1251,136903694672041),(1252,9224435015574619766895),(1253,132506990534832),(1254,2941271),(1255,2231322579063310946033274303692870),(1256,1148557009375518942),(1257,292186494216551001530043015218),(1258,1126024165750923445),(1259,13134568228071808999492),(1260,3449161),(1261,2596457948433116220129686395174985),(1262,316950432973880953750279594057),(1263,1891580570220855349),(1264,132506118119600),(1265,2109620692289786548737523050905636),(1266,292183471422314553749837234226),(1267,128658297356387),(1268,84),(1269,77078245372386793534046367),(1270,1753174),(1271,136904298799288),(1272,1148555358362853535),(1273,1531274456747122756),(1274,1148555360107946191),(1275,292186494105857024639636152370),(1276,9371999957110039224429),(1277,14094177263506701672542),(1278,139650863120447),(1279,7969961829224152318098),(1280,13826089157),(1281,9224430507026988785826),(1282,72241767348671236229374115),(1283,12617996333166656798775),(1284,4169401054355387367428),(1285,1004421478052601992),(1286,139653010866271),(1287,123159664648287),(1288,1139543212245663940),(1289,2031632),(1290,248),(1291,103372529604027309123616880),(1292,14130642860208611278901),(1293,8523413693230766112934),(1294,123159664386132),(1295,963869282814124084),(1296,1008923976355536948),(1297,11437553347727542640662),(1298,272378244514564324466885279817),(1299,2080894),(1300,9187446936989941137544),(1301,14093889002893308969047),(1302,12655042965143963943006),(1303,1387139475112828969),(1304,562164749229097570219685738810010436157444),(1305,1144039664039944292),(1306,139652338999380),(1307,123159665246297),(1308,136904634196070),(1309,69219342002078829679804583),(1310,136904231796936),(1311,123160135041213),(1312,139103993372896),(1313,15532572889613377093685),(1314,911162558709718157057434427433),(1315,1531277205324841013),(1316,186923486978101),(1317,8855491124149307170868),(1318,326709956503908519316756035667625572450356),(1319,13171227499348166475796),(1320,240188176051530728291399254052),(1321,1053967671492370518),(1322,22971546112217694292983812),(1323,104576179055789379395747922),(1324,1080992566315311215),(1325,8855491123046238773348),(1326,1080990367292055663),(1327,8855491120847215517792),(1328,292186494105857024639434637348),(1329,1148555358832697503),(1330,139652339056723),(1331,11544125607),(1332,1071983720276877476),(1333,139103993372836),(1334,125909248548901),(1335,139104998891581),(1336,9372026982009962094644),(1337,8855473082259450224692),(1338,1053941275630002228),(1339,1835104),(1340,2393596711475411674346393910714418),(1341,123159329726664),(1342,762594035856640976868962516996),(1343,1148555358362935455),(1344,153937533927429),(1345,477423346976653316),(1346,8781690634857772146863),(1347,1531277205794627637),(1348,631424986680928957585820205214),(1349,5071186779644301834546367811715240),(1350,1085496718182334660),(1351,8523260544450256838767),(1352,136901614280841),(1353,9187519002281500098761),(1354,1572868),(1355,192),(1356,103367511432038939215175750),(1357,2810185),(1358,1966192),(1359,14056689230934203318292),(1360,3121463),(1361,1711438235534270517),(1362,25692367202218196175208452),(1363,126035128889803604131627012),(1364,16711950537),(1365,1071983720276877513),(1366,7221161813223977782576908910477380),(1367,13355951676603929239626),(1368,12618104419557713788935),(1369,16711606441),(1370,84628054382827119168528416),(1371,89468922835185321613008903),(1372,69521204585165703364550792),(1373,131405465313438),(1374,2048763558144870243546963779141673),(1375,1711438235534458965),(1376,125359560949957),(1377,114852675792884724252024917),(1378,13134644789265474297892),(1379,9187514477239113941156),(1380,34156102471267492534304841),(1381,114856402490059423490998341),(1382,7768729923045614214247655920017490),(1383,1121500773102297111),(1384,1148555358832697527),(1385,12618144960200764481609),(1386,26307256336),(1387,1026915284316119205),(1388,14020097521898660569173),(1389,9187451432340345249938),(1390,1927605518277951541),(1391,93696104703966975753502742),(1392,1035945576201044167),(1393,76775054497614274967363639),(1394,108505445994246182942326806),(1395,819753550150434983),(1396,11363577188362450542642),(1397,14020097521898660569180),(1398,11437512781245968597014),(1399,136903627792583),(1400,125906430894243),(1401,11437553347727542640678),(1402,2793753),(1403,9408915964911574048926),(1404,69823804871354847736512678),(1405,846786653651262990050517975044),(1406,8855513644349823500479),(1407,1148555359705088175),(1408,1148555359705350351),(1409,1148555359705293007),(1410,1148555359705030831),(1411,131956429430987),(1412,15033409629),(1413,1148555358832746647),(1414,864796144030826647),(1415,316950433342838351573340012594),(1416,2596457949944531776091550498070578),(1417,12080275508),(1418,106390194929469984248340560),(1419,12215287859),(1420,594280740504289551019617910876),(1421,314472437348890322047164989490),(1422,9187491980683735875782),(1423,72542190576770164986781748),(1424,1715936335791538231),(1425,316951038064011588616808267831),(1426,316950433158339382339982499913),(1427,968380583385489559),(1428,9371999958213174616116),(1429,8855491096657825472564),(1430,117660831694999),(1431,963880284776161431),(1432,7932955736241568268435),(1433,136903694753961),(1434,886400735240481580472949202985),(1435,105014904578210),(1436,75566571647587285130903714),(1437,113261375930526),(1438,1076460377775333538),(1439,69822771871700018730959010),(1440,936859236700815528),(1441,968389930576494743),(1442,8449626700441978290345),(1443,631424985500184197436768764054),(1444,9224435015574619766949),(1445,12618036870511172706377),(1446,77077913371531910118367390),(1447,1071983718733037726),(1448,1148544912465666214),(1449,9408911458012405178531),(1450,1139548160853246133),(1451,619041959473772371745179451555),(1452,1071985918092066983),(1453,105565801160862),(1454,127008827957394),(1455,1148547112495603902),(1456,8523364145386782736542),(1457,1148550411634589886),(1458,8892402626147359522972),(1459,578520071586439412274738551257688160124936),(1460,8892402614601413673128),(1461,8523364145388058042551),(1462,1558357077809397842),(1463,1040456322922242199),(1464,1040449724778561682),(1465,9408663734191356371091),(1466,1148555360107741359),(1467,9408979025751919263937),(1468,106664910282911),(1469,69823399110542519071654035),(1470,13020618931),(1471,1148540514955804839),(1472,860287595661549730),(1473,130857387729062),(1474,1148547113099706558),(1475,8523427196332663972003),(1476,999917328065093779),(1477,1139548160852926637),(1478,114912388489410),(1479,119311038980290),(1480,14020534407897497444460),(1481,126458199982199),(1482,15034138713),(1483,1080987068757188733),(1484,139653413519479),(1485,1144046261780881533),(1486,1144037465016746073),(1487,8855473093253559672903),(1488,1126026914529951907),(1489,1139548160450666696),(1490,9372081019710214209631),(1491,9187325324955051434148),(1492,128658296299604),(1493,131955757547603),(1494,59487699464739342121320391165034168406),(1495,886435798775245886824387584052),(1496,9371954894725687779380),(1497,1148531167496429731),(1498,126456052047991),(1499,9224435015574619676847),(1501,1080969472343269501),(1502,139653413257335),(1503,569521335108035124231230447735),(1504,1144052859925168257),(1505,886400735609457011388431392809),(1506,1135039062526656641),(1507,272378244514564324466885304393),(1508,963883583378350277),(1509,68915892985504563731906708),(1510,115457101777675395225337918),(1511,113812339941558),(1512,1144052859253260407),(1513,108207716346633462725804224),(1514,9372026982006338330733),(1515,7748447760357637931155),(1516,1144031966519083097),(1517,1144052859924906113),(1518,13624737989),(1519,628949711139081983548963422332),(1520,628949711138856796967840743542),(1521,2393591759715180745847899964383287),(1522,1008911878305341565),(1523,1144052858851164289),(1524,105565196886077),(1525,4169446102448839516201),(1526,1148555358832681135),(1527,886441239310459122617369034876),(1528,114856808354486429624016988),(1529,76775644793424633672941652),(1530,972895730032615603),(1531,138552827412563),(1532,1080969472343269473),(1533,1144046261781397633),(1534,8855491097757337100342),(1535,113262516879511),(1536,93701049143017298549768254),(1537,9187347846801680384148),(1538,7139903414534264358284552649277525),(1539,1080992568865448047),(1540,1135007170179334207),(1541,100064081641535),(1542,8228211743205946220710),(1543,7121298999747529793705),(1544,72543961711900321597153334),(1546,106663500767381),(1547,12987516704583108460561),(1548,7261682063567182870414853592055846),(1549,6937153597319948578877451872649270),(1550,846823530906780079676426215506),(1551,846821716927331460628863402039),(1552,846820508001854123969818067026),(1553,76775644793424633672941680),(1554,945858734049574443185530126430),(1555,114856808354493026693783644),(1556,14020390286112351821916),(1557,569519521424225365398325313686),(1558,6936791021114887471250),(1559,623994323614113751709416030302),(1560,42207654350278708669442454277893537812),(1561,4868347812307238553681071459713074),(1562,76776087785529170160058486),(1563,8523251547150365376687),(1564,99135754491495030974873641),(1565,9372026979807516401766),(1566,34156102471260893316816937),(1567,1040455773703495846),(1568,945858734197319532561046618206),(1569,579420622631999627387166228533),(1570,103366958029716727928627273),(1571,810740298682105893),(1572,125357748158553),(1573,117661166674005),(1574,579420623296415721096475353144),(1575,7748509414679078364177315929251934),(1576,1008906380478488630),(1577,623990696836591856326791888946),(1578,8855464099249585627236),(1579,9372026984762365960366),(1580,4543789643959992358085661957750834),(1581,886400735498763035597402202185),(1582,819747498071064615),(1583,1008916275277758545),(1584,21103664908435791838282698514500304966),(1585,13208400238713586335751),(1586,1139548159443828917),(1587,1053941277240672317),(1588,99140403674553777119756305),(1589,12987084341976316444689),(1590,123157382692915),(1591,1860051523867394101),(1592,76171182036717164749955158),(1593,846820508518507072122249740361),(1594,1878065922376876087),(1595,1148550411030372527),(1596,12544920994888417247324),(1597,114856808327471428929560668),(1598,1080995317913796767),(1599,1035953270701187124),(1600,102766959628342596131766326),(1601,767593554413067105440985702450),(1602,11364059139493343936548),(1603,292188005373825520915821674549),(1604,93696104699460626541756438),(1605,1144042955662483540),(1606,9371999949412451016790),(1607,106663836426386),(1608,628949710770120080477008085094),(1609,109963377180723),(1610,1080987064529297492),(1611,631424684486286464636725665966),(1612,815249400968618132),(1613,9371846778645937561669),(1614,628938224129717932979651018802),(1615,9372026978706796634212),(1616,9372081028500267327591),(1617,1035932929870848162),(1618,594280134270285107464642674788),(1619,76775054497614274967167028),(1620,5152296600438370986359963142234162),(1621,8634103146174741323828),(1622,8412471960080227270729),(1623,132505983885488),(1624,2393579379407761440904856046477362),(1625,2596457948433116242649883756634185),(1626,8449626709238943752355),(1627,9372022478413690945727),(1628,4722929483406440570933),(1629,1080973873006846055),(1630,1144037459312484436),(1631,117653381767191),(1632,8892393616199057473712),(1633,4868342865987247600417005042835506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288a103c2071235 0x15ec581491b8aca 0xe761ce8b4a9447 0x25f2502c4351409) (w 0x11842ea497d8876 0x298e1f68a628bab 0x179a581c3991889 0x66c47945e78b72)) (q (w 0x2c561e08b1491e7 0x2cea476c5b511d9 0x3459f4b3b800a 0x2cd62b48b34967f) (w 0x2e1a47ac56711e9 0xe9c4534b4b801a 0x2e1e2b48bc2914f 0x325a5dcc56718b5))) (q (q (w 0x16dc4284bc382f2 0x2526249894890a3 0x12a4b6c56112d9 0xe8c347404b80c2) (w 0x181e10286068d1f 0x313a5d6cb931759 0x15ac0f34c138b2e 0x23ee2b188fa83cf)) (q (w 0x2d5a04ec56b0139 0x15a41aa4b578876 0x29e62b38a7886ab 0x22ea619cbb51865) (w 0xe6c37548bb8aca 0xcae176832a8dd7 0x9f2622c01510b9 0x5c42588bb7060a)))) (q (q (q (w 0x5c60e884830d8e 0x10dc1f585ab0172 0x1b1e286857b0b52 0x5560aa89410bfd) (w 0x25065c5862516a9 0x236c2d483f102e1 0x143421b857b1382 0x2cc60d38b3082e3)) (q (w 0x2c1226ec57909b9 0x69c5b94b058af6 0x175629185d496e7 0x2ee25c3c48d170d) (w 0xc2c0c74b8b890e 0x2c00681a89773 0x10c42688bb68353 0x316e27a87fe989f))) (q (q (w 0x1bf2002c005001d 0x12007c51b14de 0x2dd2002c003000e 0x26443e64a6f84a2) (w 0x2bfe1288afe992f 0x1504034c0690a75 0x85444e8b32998b 0x205c2d98810913b)) (q (w 0x20c426a8842998f 0x332e0bb85aa9993 0x1eda5bac25516e9 0x2362666c785170e) (w 0x236607f82030106 0x46a546c4311519 0x333e09c813502d2 0x792668c0ef15e2))))) (q (q (q (q (w 0x80c0418aa70c4e 0x2b2c2c64aa781fe 0x2b2e1e585eb0d8a 0x1f2a369c19d0da5) (w 0x31c44054c119822 0x24de14e893698e3 0x2232669c2131689 0x23e2021c04301e2)) (q (w 0x226c1ad488d8692 0x2e9e0778ba691f3 0x22aa66acabd0f35 0x2a7c2c34cd78dde) (w 0x33660b68136953f 0x1eba66dc0791219 0x9ec14c4cab9956 0x179c3ed427b85ba))) (q (q (w 0x125c3f64cdd8f9e 0x337e65d88350f22 0x20943da819b1951 0x200c0c94ce1900e) (w 0x1fa44ab881c9007 0x3342671c819103e 0xc1c0c74ce58426 0x1f92183c2df05ba)) (q (w 0x28a1d4c3a9074a 0xd843eb4ce780f2 0x27fc047873699d3 0x236046841e8e6f) (w 0x1e643f9854f114d 0x201462987b3105e 0x14e40b680ca883f 0x8044d349ff8a86)))) (q (q (q (w 0x6643d987cb18a7 0x13ba675c7b30f96 0x1c2c0104ced8622 0x1d2c3ba886a8043) (w 0x12241aa4cef8e26 0x33c60bb84b086ab 0x1ed43d98b1f0f51 0x30443e14b1f8f56)) (q (w 0x58c22b4c118f9a 0x3fc0f34cf388b6 0x6645744cf5853a 0x31c6638880c95d3) (w 0x1ed2607c215181d 0x201c40b87cd0a36 0x33e6006883699ef 0x2272656ccad104d))) (q (q (w 0x3134414489d8072 0x248465687ea989b 0x32b627c899c9243 0x33ee3e989870f6d) (w 0x128267ec0ff1339 0xc8c23f4cff885a 0xc6c23d4d0188fa 0x2aec23d4d03863e)) (q (w 0xf8428d4d0588fe 0x1f543f1879f0f6e 0x2092683c7d10fa6 0x13dc3ff4a5f94be) (w 0x330e661881e9a13 0x11fa59fc2a7167d 0x5dc28f4d0b820e 0x20c228fc47f08f6)))))) (q (q (q (q (q (w 0x1fd43da879b114e 0x114c3f74d0d900e 0x31466288c8088a7 0x11fa687c2ab1681) (w 0x11f2018c0310066 0xce68281d1110a 0x114a688ca5b1061 0x256c40b4453958a)) (q (w 0x34244004d13900e 0x1e5445387f09a13 0x20045d58d159056 0x12fc3e64bab8f5e) (w 0x1f0268bc8170f6a 0x34663d4880b097e 0x5ce0b7817308f9 0x11f268dc4150ad9))) (q (q (w 0x1f5a68ec16d02d2 0xc9423d4d1f898a 0x25d43e04d218642 0xebc00d827a9a47) (w 0x11ea692c42f055a 0x1cea693c515055e 0x1f42694c4b308ae 0x110435d4cfb99f6)) (q (w 0x83c57c87268883 0x11c14b4d2b8212 0x34b6131883701e6 0x157a697c2b51a09) (w 0x2b9459a4d318346 0x159c07f82030106 0x2940644ae5853a 0x303c0c285ad04e2)))) (q (q (q (w 0x24da064c21504a2 0x1eda0c2c39f091a 0x1f4c3e7878515ca 0xdac503439f8fb2) (w 0xdae36486c50cd2 0x200e4018abb19b1 0x16c243fc1a510fd 0xaf4183493784aa)) (q (w 0x281e0d28ba0857b 0x16a2572c25512d5 0x25643f54b358a06 0x41c2404c0f9032) (w 0x41e0838b8299b3 0x132693c4391a4d 0x1702026c4390876 0x8a441c45c184ba))) (q (q (w 0x204c29e4d338f56 0x59e0b380d09a6b 0x13e21c843b009d 0x34de420842b105d) (w 0xbd617d82f50811 0x17e63ad85f90ead 0x14f269cc10916a1 0x10dc019453d82b6)) (q (w 0x34ee0298057170a 0x163a671cce30ff1 0x20022e0c5930b82 0x1b743c64c5f98be) (w 0x34f640e88190f4e 0x264a69fc56b0301 0x2142c64d418856 0x350e1e58c288b1b))))) (q (q (q (q (w 0x8c40b280a50489 0x3412122c26b04e2 0x10ac4f24d45885e 0x1f3c4ab87d693cb) (w 0x2c462b58b109a8f 0x21863fc88611031 0x2e0a6a3cd470fb5 0x95c0024d498212)) (q (w 0x33b2002c8cd0b5a 0x6ea676c45719e6 0x3fc0934cf3884e 0x353606a81129a97) (w 0x353e41c86d10f55 0x15ac395842b053d 0x2d026a8c7d30fb6 0x354e5bc8867054e))) (q (q (w 0x1f5a6aac2d50901 0x2fb433a4d578856 0x6ec48581e09ab3 0x230e26388c29217) (w 0x116249bc513126d 0x6746a84d5b81e2 0x80c6a8c7b70fae 0x20c26aec7b70f0a)) (q (w 0xe4a64dc8071936 0x10bc2af4d5f96e2 0x2ce418180489ac3 0x185422e80f101da) (w 0x14c54443038862 0x36c3768b3700ae 0x1a2206dc57b0962 0x23dc23f86ed8536)))) (q (q (q (w 0x22dc5858b1c9513 0x22de2ab855d07ce 0x24064fd89011851 0x16442c783d10b91) (w 0x2ce616b88129617 0x358e22b89cb0a86 0x15c0b68b390a71 0x2be259ccd6308ae)) (q (w 0x155c2a987270212 0x3596638881695f3 0xf5a095c12b08fd 0x174439743d78622) (w 0xa4c16d472f8092 0x27944214d67854e 0x201c532835c93cb 0x299e5338cf09ad3))) (q (q (w 0x1fa2678c4371a55 0x20126b5c3a9074e 0x35b658488230782 0x35be3fd83c11031) (w 0x332422488f10bfd 0x20c44218431035e 0x4c413480ca91e3 0x33042ca856f02b6)) (q (w 0xe72660c5531672 0x201a1cec64511ee 0x15ac4b146458696 0x246c3db49638106) (w 0x301c38886d70c52 0x32842cd4cc98fc6 0x22403a4d71909e 0x347469a4d7386a2))))))) (q (q (q (q (q (q (w 0x341400182ad0a0e 0x3b40e180311ae6 0x2fd42178709122a 0x34d630687d497eb) (w 0x44c5c480b911a1 0x28a468c08908f2 0x33405d4b8995ea 0x2241c08297008a)) (q (w 0x3345fa8572819b 0x10bc22b82ad0c1a 0xfa41d6838c819b 0xfa60d18bd6871b) (w 0xfa4270825b0199 0x2d8404488a5071a 0x11f423f85030a0e 0x10bc01883510c1a))) (q (q (w 0x2aac4098b64819b 0x32c468838d07d2 0x10c30680530112 0x10bc48a81a319a6) (w 0x2284662438d86a2 0xc55d82ad1a3a 0x2454066838d1a0a 0x27ea001c42f0062)) (q (w 0x1f8c3f080cd959a 0x1d7c462438d8fa2 0x347449643e9885e 0x28346b6838c8ebf) (w 0x34c21c6cbe7068e 0x44c487838d0afa 0xb4c16a8a8d0ebe 0xe54001860d0766)))) (q (q (q (w 0x334c46a83e90ada 0xe3621780310346 0xad43af81131a01 0x28441c64813862a) (w 0xfa440983b105a6 0x334c00188d50ada 0xe21780310346 0x79a1c6c9fd1195)) (q (w 0x1e143e889fd0692 0x1f420f3c7b70f9e 0x2ba409c7e1078e 0x44c3af84190836) (w 0x115c27081bf0386 0x10bc2b78275124e 0xa9c2b686b30766 0xc46088d507d2))) (q (q (w 0x11f4281857c89c3 0x115c26f8a8d09c2 0x9d449381bd0abe 0x23541f4827f0ade) (w 0xe21780031182 0x1b5c56c8ba513f5 0xfa631386290d8a 0x27f41f488cb0f6d)) (q (w 0x2da21f4c6f30fa2 0xb4c13144e18a0a 0x3b422d800d0ada 0x1f8a468c42f0006) (w 0x82c0fe8d3507d2 0x11fc07e84b315e2 0x1c2426f8be7085e 0x2314281800301da))))) (q (q (q (q (w 0x98a1f4c60d11a2 0x3b41f488d19146 0xfa6001842f001a 0x15b41f483b104c5) (w 0x10bc001800d01da 0x30b40b282428007 0x90e0d0800909e2 0x10ac146849512a9)) (q (w 0x1f043e287830f72 0x168c36b8629071a 0x1f44379834b13fa 0x108403b83db0fc6) (w 0x17241e980c10396 0x14cc12188dd09ca 0x2284001860d0966 0xec41ca88c111aa))) (q (q (w 0x6842b781fd0ada 0x1652060c50309e6 0x1f60e0807d0156 0x8e42e4833d13fd) (w 0x255203ec07d0396 0xf1c0c141c1851a 0x1fcc146882e8487 0xfa64a8835d07a7)) (q (w 0x2e82278c9f9109d 0x1f445083530afa 0x23042b780090342 0x2aec07e80c10c1a) (w 0x11ec23f85030a0a 0x24f2060c14d0876 0x20c42788495033a 0x326c3cd8a651086)))) (q (q (q (w 0x27f46ae43538fea 0xd341a587f689e3 0x235430684f10afb 0xc45088c1029a) (w 0xfb40ba825889e3 0x140c2d485ab0902 0x1e5c2a9860d09e2 0x30646a88c10182)) (q (w 0xad418a805709c1 0x5a40b1853a84b3 0x120421d811315ae 0x140c27844e188f6) (w 0xec412c80c109c2 0x230430688a10ada 0x2ea060c00311aa 0x355c3ed425984b6))) (q (q (w 0x106c12c800689c3 0x150c28185071a36 0x3d464c81630a76 0xc30681bd0386) (w 0x2c049856f0ada 0x10e43cb82af1142 0x30446a88c1001a 0x125454d82ca800f)) (q (w 0x20bc1e980350d12 0x1e643e58805102a 0xf1c4f940938fe6 0x6f614685eb01eb) (w 0x1f4c12cc3e31531 0x1f5c3e781bd0cce 0x24c2cb86f30fa2 0x232a0dec3950afa)))))) (q (q (q (q (q (w 0x18340de429f853e 0x3421c87970536 0x23042b683b10182 0x6f600188a111aa) (w 0x5d43af8d1b0b5d 0xabe281847d0226 0xc0de83530f99 0xabc379856d0762)) (q (w 0x2304060800d0872 0x1f4a0dec8a111aa 0x13fc23e80fd03ce 0x15b41d8860d037a) (w 0x10e415787970536 0x235446080c1001a 0xa3461c41bd9142 0x1f043c187b9092a))) (q (q (w 0x19bc325862f1196 0x12545f141e78cd6 0x1e2c3de87e714a6 0xca43af43539016) (w 0x11f407e811303ce 0x19a436b85a309e6 0x1e5c14d83e304b2 0x96621586ee83cf)) (q (w 0x210c4188d69033a 0xd4c0f38c9b0f9a 0x139c2c5802d00ee 0x15f403e87d10966) (w 0x25042bc855713fa 0x1c15786f3037a 0x304005800d0872 0x15bc1ca83b103fa)))) (q (q (q (w 0x228446a88c10ada 0xd5a003c0030c1a 0xb63fc88611ad6 0x1f6a03ec60d152d) (w 0x195c11940c18856 0x79e1e087d0837b 0x1ae35d806b0881 0x1340278051169d)) (q (w 0xf7c427404d8876 0x64402380ca80a3 0x33c0968d2c8323 0xac4555842f14d2) (w 0xd3447d42af918a 0x106e1d0835387c6 0x2cca0c2c39d0309 0x29c032439d8762))) (q (q (w 0x154505841d0846 0x281404640659572 0x2cc401881a50d62 0x4242178d011a92) (w 0x11fa018c8530562 0x10bc462808d967a 0x232418c851e883b 0x34aa211c2ad1356)) (q (w 0x8260cf820916de 0xe9419888df12ad 0x268a220c28d092a 0x1dbc3cd85b707be) (w 0x197c2f5864b0cf2 0x24bc146833106ae 0x13c61d283c10696 0x71c3f9822512cd))))) (q (q (q (q (w 0xd6a103c19f040e 0x19ec32e858b988a 0x1cd43b183c10696 0xd2c2f5858a8caf) (w 0x1b544b9458b8782 0x16dc39a87630b16 0x43c035458b87be 0x67c10882f71172)) (q (w 0x1dc47c844c80d7 0x25f450486bb01c6 0x16842a284f30a4a 0x38e0cf85b70b3e) (w 0x1b141ad8077040d 0x38c36b86d50cba 0x1ee4035824716d6 0x10243e782110b16))) (q (q (w 0x1e1c2db83df0cae 0xea43fa86fb0e6a 0x228c49183c10696 0x2142035c4f10a46) (w 0x18fc32782e70ca2 0xb341de82890546 0x276433886610ede 0x256433d86790cfa)) (q (w 0xcc42db83df006a 0x1dc43f588310f1e 0x11841b1806b0e16 0xea446085231246) (w 0x1ae1e0834b1146 0xf5a071c4bb1489 0x2dc682420784ba 0x141c03442a38712)))) (q (q (q (w 0x2da2034c75f1a3a 0x2d120c8ccc50322 0x5dc1f24389833e 0x9e4444847f0756) (w 0xab414c827b001a 0x18b4336889284f3 0x7e214cc08304f7 0x28b20fcc20d049e)) (q (w 0xeae2b1889307c6 0x12fa1f2c57b0b51 0x19b41b9427b84f6 0xf041a58a5089e3) (w 0x18fe217847e8b17 0x193e26a84311515 0x3562328c74d0ff5 0x13144bf465787ce))) (q (q (w 0x29fc59d46b18b72 0x1d3657f8a230d77 0x1e5e3e289570f81 0x196e4ac865b0e81) (w 0x282c18348518782 0x32fc27c83aa9173 0x71a1d5c8010f76 0xc942d648cb8416)) (q (w 0x200246fcbcf0b56 0x10a43eb48f998b6 0x24be20c856c91f7 0x3941a488cf1909) (w 0x1e140d587d70fa2 0x2ba43db493d8fa6 0x255618684049283 0x13542bc858f08ae)))))))) (q (q (q (q (q (q (q (w 0xc344bc49f98862 0x25e622c8457025a 0x2c024fdc3e318c1 0x2bfc502cb3b07d6) (w 0xd3453c4a0994c6 0x16e41e187329417 0x2b7c39647338662 0x2cea508c0270052)) (q (w 0x12c2516c3f107de 0x135c26c827d166e 0x11c13e4a458af6 0x291425484a7166e) (w 0x126c1de4a458af6 0x152c362867115d6 0xac45bc449b8786 0x214c44280b503ee))) (q (q (w 0xc66a480310212 0x95412b8d391675 0x234c45688928213 0x22b606781129127) (w 0x1ef253fc4df051d 0x336459d4a8b833a 0x2a6e1f783f1055a 0x1f9c3fb88a71015)) (q (w 0x19a467d4ab98f16 0x2a5256bc6d71577 0x2e543db82010026 0x10dc0ec4a958336) (w 0x141c2828b3a83b3 0x344c4388c968a0b 0x213a56cc57d102e 0x10a421680df11e2)))) (q (q (q (w 0x80466b858b1122 0xf041a583a5033a 0x23c430687b491e3 0x1f345de883b104a) (w 0x17143a448f1900e 0x3940ff8199134e 0x11ea2e2c079074e 0x1b427644a38946)) (q (w 0xd3c011406d84ba 0x15c287899689db 0x265e62f84088a1f 0x2c0641883df1031) (w 0x128a59ec3df0ff1 0x128e21b830504fa 0xe2a287c4370a1d 0x200a151c38f0546))) (q (q (w 0x2d6a401c19300a6 0x94459d426584ca 0x9f42554b4584a6 0xf0c380897e969f) (w 0x2ba403c86408e03 0xe546b687f90696 0x77c3d3856d0f7e 0x20944118be50c1a)) (q (w 0xe9c1e7886a8c83 0x15ec3a643cf8696 0x116418780a88e9b 0xbda054c42f124e) (w 0x213402980b5022a 0x2542187c19f0416 0x23b25adcabf010a 0x2d9640387f918be))))) (q (q (q (q (w 0x1ff421484890899 0x20e25b5c7890ff6 0x6646294b6f9ae2 0x16d41ef8b2296f3) (w 0x10b40cc8cd6974b 0x1edc3ed856917af 0xfc459d4be38fb2 0x2f9646d85ad12d6)) (q (w 0x20244ad887112f5 0x3c3cf48718f4e 0x2fd64e28ba092f7 0x30124bdc97b0fa5) (w 0x301645585eb0cf2 0x164426984df09c1 0x177c45a8ae9044a 0x29242b286590cc6))) (q (q (w 0x1edc3f181990696 0x4645598a770f3e 0x1bf43db4c2d8fa2 0x28aa61cc7d30f3e) (w 0x1d044154c5389f2 0x196c4134c5b8fe2 0xe232dc8350fda 0x47c3f64c619352)) (q (w 0x47e3f887f30fd6 0x1b264bc5610cb5 0x1b64210805b07a2 0x2f0c288831904ba) (w 0x2c2c56886a90b5a 0x265c3fc406d8aee 0x20ac45987ea87a3 0x15bc10a87e28db3)))) (q (q (q (w 0x35ac4518b94932f 0x13b61a884ec9787 0xba264cc34b114d 0xc1625484b1060a) (w 0xa7a64dc559069e 0x23f4439429f833a 0x23f60ff819910fa 0x2044041839b1125)) (q (w 0x13b46b048938f8e 0x2b6656c87b4997f 0xf041b1860d03be 0x33da66cc3dd072e) (w 0x3f45444cf783be 0x30c404f890d0bda 0x1bcc01a80790106 0x7f43da87cd0336))) (q (q (w 0x154c2b7860d03be 0x1e6c1b18bd90fea 0x55455485f71513 0x2f661a58cd9104a) (w 0x340048c8f08b1 0x286c5e48cf89863 0x12aa50dcd0108fe 0x14ec19d8a0102ce)) (q (w 0xc5447041678a72 0xfb459d4315856a 0x33662bc8ba291c3 0x163c440830d0c9d) (w 0x2d2226dc57909b6 0x1162327c4310af2 0x163c056804902c2 0x15e421884d5035e)))))) (q (q (q (q (q (w 0x9cc0b580669103 0xb6401c4cf984da 0xb66668857308b6 0x334621884d108b1) (w 0xa9c0c783191189 0x26544b14d019ace 0x59e0b38cd0932b 0xe42682c2750839)) (q (w 0x31f438d4885910a 0xc1a69ac5ad0b56 0xebc55582ad0a2a 0x10bc276834f196a) (w 0x23861f588e09a73 0x150a002cae5000a 0x5840ad8595125e 0x85c50d810f01e6))) (q (q (w 0x2aa445080070ade 0x24be21784df08b2 0x2aa428388ad1435 0x18342fb818b1142) (w 0x10bc26f845903be 0xb461688b8c8317 0x8a572c4eb1ab5 0x13ac3124b8d80f6)) (q (w 0xc0a6a4c5910b26 0x13740d78011015a 0x72a008c57909aa 0x25da03dc1a300f6) (w 0xcf42e441af8c4a 0xc0e31289ff0b2a 0x6ba19ec5771a91 0xcf411c823b0ba2)))) (q (q (q (w 0x6840d18022835f 0x358c59c80ca8473 0x18342b680430606 0x32a021ca7f09be) (w 0x117a181cb3902b6 0x10140b084330572 0x163c0568623047a 0x58626f859109be)) (q (w 0x115c267843501e5 0x8d4186830908be 0x163c2c881610bfe 0xae42ca416189be) (w 0x28f46b186b304d2 0x115c0ef818b0bee 0x15bc2b684df0aa6 0x9d4096863e8317))) (q (q (w 0x188c6608297125e 0x154c22b84590b2a 0x62c2b7856d09be 0x30c4079416182c2) (w 0x358c23f812b02b6 0x18ec2b68aa905a6 0x1642095c42f0e12 0x357a0c5c58f147e)) (q (w 0x10bc69c83f71a62 0x82c46f8b0d0a3a 0x16b40bc801b0ade 0x8d635480111182) (w 0x2c2c6a4823b0ba1 0xcf60068262852f 0x28021fbc9c507ed 0x29ac22b8b491a06))))) (q (q (q (q (w 0x22ca267c57909aa 0x10d465a451d87be 0xc6418345c9801a 0xebc4d582ad1556) (w 0xe4402a8b428c7f 0xc1e45c83070716 0x4e40af80ef0eb1 0x10bc10980ef051e)) (q (w 0x19bc317891a851f 0x1d6604189910406 0x220206bc0d717e9 0x27c459d44db89b6) (w 0x1b2440ca23160a 0xf5c2c8406d91c2 0x80c67e43d78b26 0x24dc2768c0c925f))) (q (q (w 0x23423d493793aa 0x25de1298b3a811b 0x25dc5f249ab8b5a 0x15dc34fc69f11b6) (w 0x1e143cd879913ab 0x1e324f8c5b70b72 0x27c63ca89f11142 0x28fe3d089570f45)) (q (w 0xab454983250545 0xc0c22c42a3875e 0x5a429d43039ac6 0x10640b0432582ee) (w 0x15b429082d71ac6 0x250c20285770086 0x14ec2a189f908ae 0x62a0b0c4df1396)))) (q (q (q (w 0x15b42c78419195e 0x150c0b082d78aa6 0xb5c2a1416189be 0xed42d142d789be) (w 0x22a468b8ba906ae 0x18842de88690bbe 0x2c5c3cf81b10c32 0x17fc04881fb13fa)) (q (w 0x2e3c2ca800b044a 0x228420c8b990afa 0x15b40fe83951ac6 0x10142ab80430ade) (w 0x11644a1828701be 0x5e40bb82d708ae 0x58402985070a16 0x27e42a1853b09e6))) (q (q (w 0x345c7416189be 0x4c413480f313fe 0x18942ca80430ade 0x137c22c815b08ae) (w 0x21c43df41b182c2 0x2ea435f42d794a2 0x1eaa1dac7f70f76 0x73416b87ad085a)) (q (w 0x2834379857d076a 0xefc15c83af0256 0x8341348b170b2a 0x4c40798303001a) (w 0x15dc021856f03fa 0x37c22b828713f2 0x58426f845902b6 0x163a021c1b1072a))))))) (q (q (q (q (q (q (w 0x10c2b6412b92aa 0x10e26f84570256 0xc2422f813113fd 0x5741348049061a) (w 0x15bc2c78591015a 0x137c0b080430aa6 0x27fc460823c8087 0x11c657830904d2)) (q (w 0x62a095c56f015a 0x1240ae85430832 0x1644056856d0256 0x9245e640ad8b1e) (w 0x32046108c1f15b2 0x1b5c454866d172a 0x279c58b86110d5e 0x5761a587d08257))) (q (q (w 0x320a0b0c8af14a5 0x18a46408d190856 0x168c58d86d70cba 0x28343798b1715b2) (w 0x15f412384f30a06 0x120421d8b808363 0x6c42a082d508f6 0x44a0d8c3950766)) (q (w 0xacc48a84810876 0x1eea11eccc500ae 0x1e0c3df87b9080e 0x3432134c79d0f82) (w 0x201a15cc5470aca 0x335a16bc8251952 0x2af43c983098856 0x1e0404d87a0861b)))) (q (q (q (w 0x168a1dac30d0f5a 0xed43d48b011432 0x23ac2d144058696 0x1f941ef842b092a) (w 0x1fec3ff8789188e 0x101616b82b9080a 0x1fa4499809b0ff1 0xae4202881d0f1a)) (q (w 0x8f42798b1704d2 0x6c41b183af0232 0x12cc10b826f048e 0x134c49d805b077e) (w 0x237405384e70086 0x15bc0fe856d015a 0x22d4642409b80fa 0x1254072844d0d1a))) (q (q (w 0x10ac1da87fe8363 0x1e7a11ec5450a96 0x6c63c2823d0362 0xebc3ea87cf0fae) (w 0x134c49d83bf0966 0x150211ec4e70086 0x58458d43b59aaa 0x5844f2881682c3)) (q (w 0x101666a87b482c3 0x1e142b18abd0f49 0x202220cca35080a 0x106620c88250ac6) (w 0xa6c5a08ac108fd 0xed4279853302c2 0x5861ca824703da 0x2ec56081f108fd))))) (q (q (q (q (w 0xed629985051682 0x156402681f100e9 0xed423d84811112 0x21c01741eb83d6) (w 0x2ec6a980dd005f 0x141423b84790286 0xb541698541125a 0x10640b081eb054e)) (q (w 0x7f450683f30fae 0x21e1d9857d01f6 0x2cec06ec0b90b55 0x2dd428189d10672) (w 0x8f41d980870287 0x10c49d83bf09ca 0x7f42b680ab014e 0x15bc04d81df00fa))) (q (q (w 0x2b426984e711ba 0x5860cd87b4810f 0x21c0f5c19b0f3d 0x21e03e809b03be) (w 0x1e7c3e8819b0619 0x1fe204dc7d50fae 0x7c640e87e913a6 0x1f5c0f881b10f9d)) (q (w 0x26e490809b0a9e 0x26c2a38bbf1a19 0x1f4c2fc8afa8137 0x23dc2f985d31502) (w 0x1224341868b0d1a 0x1f643c28a0d10fa 0x1e7c3eb8b990afa 0x12cc0ef809b075e)))) (q (q (q (w 0x7f4273893b077e 0x1f42b683950ade 0x26e05684d30086 0xebc2be8a0d0255) (w 0x15b4273893b077e 0x4ae5de84d30086 0x9bc12f8cb71989 0x26c095856f042e)) (q (w 0x2374053893b00b6 0x10c043807d09ce 0xd0a095c0ad09a6 0x23f43c441b193c2) (w 0xeca11ec7fd0ff6 0x139c02184d31276 0x4ac08c856d015a 0xb56129826e84bf))) (q (q (w 0x275a186c19b1279 0x273c341829b12a6 0x1ca437884891462 0xc343d687810eb6) (w 0x6c2be87d30ace 0x202c2b3830c8673 0x1f6419c83438f52 0x16ac1ed84f30a66)) (q (w 0xb5410b8257123a 0x29c02d83bf0966 0x134c4f381fd11ba 0xfd428585a885ab) (w 0x97c16a83399676 0x21c09581190362 0x2b426984e71276 0x15b41ca856f0086)))))) (q (q (q (q (q (w 0x2e4354408780fa 0x2a543cf412b8b56 0x17dc12fcc2d0363 0x15bc03e8087041e) (w 0x139c02184d31276 0x13c68e4087815a 0x14c0b5809b16f6 0x139c065821700ae)) (q (w 0x1f42b78087015a 0x10c269893b185a 0x13e03e80ad09ce 0xe140448b5d08f5) (w 0xbac1938b3b0176 0xd2c66b40898d6a 0x274c3d040bb93ce 0x248405d87a90f5a))) (q (q (w 0x1e8c605823c8177 0x2ec0f88932847b 0x2ee58b8921047a 0x120423d80d90225) (w 0x2ec35980890dca 0x2c5c13482d70572 0x8342fb818904ce 0x15bc2b6807d009e)) (q (w 0x139425983631146 0x10c269893b077e 0x14d446e80a709ce 0x13e05680870a6e) (w 0x1fdc4048a5319ad 0x29d43d440898f4a 0x256c605890a8177 0x17ac0dd862f0176)))) (q (q (q (w 0x2c5c4c886670cde 0x1f1418487ba8313 0x8343ce87c10f7e 0x2094202880683e3) (w 0x2240f881891062 0x15f410686f3162e 0x2220c4c1fd141a 0x7ac3eb841907fe)) (q (w 0x13414d80750102 0x109c2ac855b0872 0x32c0b48d1d0902 0x1f41b481fd0312) (w 0x237405583bf0ade 0x13c2be80870a6a 0x2b426984e71276 0x26e04d804d8086))) (q (q (w 0x20343de8355101d 0x1e943fb878b1016 0x22a44ad40ab902e 0x311c5b541898d5e) (w 0x6262ed88770312 0x62440c8cd70ff5 0x1e7424487c88313 0x1ea43d687810f56)) (q (w 0x15f40dd86910312 0x6243da41f193ce 0x2e644f3857d03e2 0x1f41df8b170156) (w 0x13c259804d0136 0x2b426984e71276 0x1f40d8404d8086 0x13c026818d1566))))) (q (q (q (q (w 0x139c02184d31276 0x237a026c087015a 0x5ac1fa80cb1566 0x1aa4095856f04ce) (w 0x14d402681190b56 0x134c021893b010e 0x33ea026c0ad09ce 0x32040dc81e306da)) (q (w 0x19b4454862f0112 0x2c5c2a887d50d5e 0x1e72027c7d50782 0x25041ed87a51322) (w 0x1f440278247123a 0x154435788b50cda 0x4ac28189e71726 0x237c58b80430672))) (q (q (w 0x61a027c1190afa 0x16a2043c8e11a36 0x134c0278087135a 0x164c0528237044a) (w 0x2d5455980ad11ba 0xe542b781fd009a 0x26cc177404f8ada 0x22a44c6408788a2)) (q (w 0x1f443e780898d5e 0x26e58b8bbd0faa 0x21c524814701d1 0x4042fe85fb0fa2) (w 0x1edc3ea81e10446 0x22d431788a910ee 0x154435785db0c6a 0x11844fe8b170c22)))) (q (q (q (w 0x159427087d70136 0x12cc02187e30f6e 0x7f45aa811d044a 0x134c2b683950ade) (w 0x164c11b8ab3009e 0x21e05688dd009a 0x89404383af1a0d 0x2acc027856d16aa)) (q (w 0x23740268593046e 0x27f46a84087815a 0x10c04383ad0137 0x134c2b6856f03fa) (w 0x164c11b8ab3009e 0x13e05688dd009a 0x13c2b683ad0af9 0x1d603a8022809f))) (q (q (w 0x97a043c1e70fa9 0x164c11b8ab3009e 0x1345aa80ad11ba 0x1e7c64c87d0809f) (w 0x2963eb87cf0f0a 0x2ae3cf88a70fa1 0x8dc5aa80430149 0x2b446e804d0b26)) (q (w 0x66c20340a5809e 0xeb408c8ce081d3 0xf0464e41018086 0x4664128161100e) (w 0x162a0a3c343104d 0x1f440cd818781ca 0x51c3ea879f0f0a 0x2dd4065814313ce))))))))) (q (q (q (q (q (q (q (q (w 0x139c26980430232 0x2aa41d781fd044a 0x8dc2b680a5042e 0x15bc05688dd0b26) (w 0x32e027804d16aa 0x1f4a08cc30d0f3d 0x30408c81438ac6 0xebc06581478fae)) (q (w 0x15bc2b681fd014a 0x2d542c98237009e 0x2b426988dd009a 0x1d643c9404d8086) (w 0x35bc37e404f8f8a 0x10ac40c87fb0f82 0x15f452980bb009e 0x1efc52487ba814b))) (q (q (w 0x1abc45489930f3a 0x292440440ad962e 0x22a405687a50fee 0x2c5c37980a50d5e) (w 0x15f40fe8147041a 0x2acc0d840a5941a 0x2aa42b683af0bee 0x1e6c0c38806815b)) (q (w 0x1ed4418882502c2 0x15dc02180ad014a 0xe542b781fd0af2 0x134554856d075e) (w 0x82c108809a814b 0xebc2be80a5015b 0x7f42bc85770086 0x296026856d0ade)))) (q (q (q (w 0x15e42bb80430159 0x1342be856f03fa 0x2b42be80aa815b 0x1f3c02187d70f0a) (w 0xf8c35f40cb814a 0x1fac3f3876b0856 0x586124872a828f 0x1e743c188a70f75)) (q (w 0x63655c87a48313 0x1f020b0c29902c1 0x1bcc0a381610312 0x15dc065820d162e) (w 0x15e4626856d072a 0x2b40c6856f03fa 0x10c052804d0afa 0x17dc559809a8197))) (q (q (w 0x15e42bb80430196 0x1342be856f03fa 0x26c4cb8d0c8137 0x15dc021857d015a) (w 0x292204dc0a5009a 0x1f543ed87d104b2 0x1f5c3cf8565162e 0x2acc3f187b702ba)) (q (w 0x3943cf40ad8bee 0xf0424a828d13c6 0x85c0e787850ed6 0x1fa445387a68197) (w 0x3043e880cb0f1a 0x162c3f440c18fae 0x222065c5c501ca 0x1e4c3c687870856))))) (q (q (q (q (w 0x2ec04487a0828f 0x2260a380cb0f4e 0x16f431c8a570b45 0x2c045248cd70cb2) (w 0x20643d488291ade 0x22615c82490112 0x13cc64580fd10ad 0xf7c2158b1b053e)) (q (w 0x302c3fc87fb0ffe 0x2c5c13482b90112 0x2260fe80c1041a 0xa6c0f08b670c55) (w 0x1ff423e847b01fa 0x153c2a384f31916 0x39c145844e8183 0x3042d186d70d0e))) (q (q (w 0xd410682691816 0x311c1ef87d1092a 0x1fec3ff87890fca 0xd2c3b287390ff2) (w 0x153c00985470a96 0x4040448b1303fa 0x15dc2a98043015a 0x2941ca856f0af2)) (q (w 0x1342b6809b075a 0xd343ac404380fa 0x1363c087a50f3a 0x1e0c3dd88a70f71) (w 0x1c3c25c409b8f3a 0x2b64f381ba814b 0x203a060cc0b100d 0x1e42073c80d12da)))) (q (q (q (w 0x2172080c7ab114e 0x51e3b186fb0e6a 0x5862c886230315 0x40641381010fd9) (w 0x237c501832112f9 0x143447380b907ea 0x1f8a0c4c4371382 0x2f9c6a141438286)) (q (w 0x6c63f087d10faa 0x78621784371a8d 0x1e7c3a0828f0fad 0x1f3c3e88a490782) (w 0x17ac1d687d50072 0x2320f3c3af0086 0x7c60cf81a316e2 0x2fec3db8a590d45))) (q (q (w 0x71c2bb820b0fc6 0x13b411d81f10abe 0x172466c84b30ba2 0xa1c03b87d708ae) (w 0x1e7c1ab835b0e82 0x125c1a58a490782 0x1f440f081e70f0a 0x10c3ee8331072a)) (q (w 0xeb43ea83af0f9e 0x8d20f3c5eb0d0a 0x22ca111c043075a 0x1f8c5fd83df0ac2) (w 0x8d63ea83c10fba 0x13d467f84bb1295 0xf6c3ed83bd129a 0x8d42bb82230022)))))) (q (q (q (q (q (w 0xf043cf87410fae 0x79c3ec834b1492 0x1be42f586710d3a 0x1f3c3e887610e62) (w 0x1f741d687d5075e 0x81412041e78086 0x2f8c55987850ede 0x1d8439886f91446)) (q (w 0x22d41e0834b0662 0x11843cf8a490cc6 0x336457e42358916 0x10c3ee8461046a) (w 0xebc3e787d1072a 0x79c32383ad0faa 0x15dc11185ad0d52 0x98c1588392846b))) (q (q (w 0x32145a580df09da 0x95c0fe819b042e 0x78457b856f016a 0x21dc45a82350fb2) (w 0x1e7c524865f0cc6 0x15dc35485ad0446 0x1f441d780430fba 0x315a0f0c3ad0faa)) (q (w 0x2964432422396fe 0x1edc0f387e30daa 0x4b42b741e78086 0x10bc158823584c6) (w 0x162c3cf4237855a 0x83c3e8823d962e 0x11f401c880303fa 0x37c07782370566)))) (q (q (q (w 0xab421782b104c6 0x8de45087d50086 0x157c02a85770a3d 0x88c11a81a90d02) (w 0xa8c01c8cd9051e 0x342c429833509da 0x10c11b847f118a 0x1eaa02ac42f0bee)) (q (w 0x1eb2111c81b148e 0x17dc3e842359492 0x33941098c60846f 0x165c5fc81e68483) (w 0x8043cf41e78086 0xd2c2b486ee84b3 0x97e3cf87d91492 0x8f406f8263084e))) (q (q (w 0x96411b8b171146 0x1edc2fb80550482 0x2cc401142378bee 0x4dc0c9816b0216) (w 0x10c10789a90072 0x42c11b87d48217 0x1f52085c5f71142 0x2f5a09bc8a10bee)) (q (w 0x191442187b50782 0x5ae5de87cd100e 0x10d408d8ca31995 0x15dc2b7812d04c6) (w 0x4dc08588a302d6 0x5ae02a8ab30482 0xfe41c980811991 0x46c02b8053032a))))) (q (q (q (q (w 0x4b41318559086a 0x10c2fb88a103fa 0x46e02a8ab30216 0x46c2b98ab303cd) (w 0x4dc2fb804317f2 0x10d4075411b8b2e 0x5ac451811a81d7 0x4b44d48cd88237)) (q (w 0x1f62085c10b14d6 0x1542fb810b0236 0x339410983888217 0x1e7c5598be28237) (w 0x10cc01c811b0782 0x1f542fb80550216 0x1f441a588a10bee 0x2dc39b411b8bee))) (q (q (w 0xa94107838b071e 0x3400589a9075e 0x9dc327400b869e 0x46c26a8a6b08ae) (w 0x2e08584330016 0x2c008c01109b5 0x42e1ef8c04816f 0x1ffc3fe886d0f75)) (q (w 0x5a08dc8010f12 0xdec56841378ac2 0x1e320b5c55508ce 0x207c40e886d0bee) (w 0x16b45a285091446 0x6642aa8347112e 0x1e320c9c16b0f7e 0x32440e881f10da)))) (q (q (q (w 0x64c5168aff14de 0x206c3d387bf0332 0x3260b58555068e 0xf9c5a98adb1109) (w 0x15545318675075a 0x26920c9c35109da 0x177c34886591492 0x21ca0cac5690376)) (q (w 0x1eb41028a491386 0x46c0ca842d0f26 0x1ffa08dc56919be 0x28fc3d44195846a) (w 0x17dc08d41e78f5e 0x98c413411b962e 0x197c06f887712ae 0x1eac11182010b16))) (q (q (w 0x20d43fe88330fda 0xd3c1a385590236 0x91c27981930192 0x288c44b8509162e) (w 0x16b412982511676 0x6d208dc55502d6 0x1e0c102876f14da 0x192c45a87970016)) (q (w 0x1f2c32f866310ee 0x179c24580791492 0x1f143ce87b90662 0x46c3e387c30f76) (w 0x2c5c59d85091446 0x225c2d6825304a2 0xea40b585550ab2 0x162a064c1930192))))))) (q (q (q (q (q (q (w 0xdec2b6411b8332 0x155434f80c902d7 0x13b457783348193 0x170410381608327) (w 0x8d610b856e836b 0x236c5d980c90326 0x15545f284ed0aaa 0x207461e881e8327)) (q (w 0x1cca11bc7bf0f1a 0x1c5c3cf423d896e 0x5ac2d642418fa2 0x65440e416b8aaa) (w 0x20145248822832b 0x3ac3f542698f66 0x9de2458cbb090a 0xa2e3e888ab0fa9))) (q (q (w 0xa663fe88910f55 0xe542b781fd0481 0x1eda152c0c90ada 0x16a212fc7d504be) (w 0x2dc2b68afd06f6 0x10c2aa819302d6 0x23ec58b825e8573 0x2f3c15c87d10fb2)) (q (w 0x3240c982a502d6 0xae621489f684bf 0x15c2103c2070b81 0x7840f7c39103de) (w 0x5842d48323040e 0x97c5d9888107de 0x3240b582a50086 0x30aa0f0c55509da)))) (q (q (q (w 0x97e1f38b0d179e 0x97c5d9832303dd 0xeb41f386570b52 0x3240c9816b03c2) (w 0x3261a784ed0aaa 0x1f443e783a70481 0x1ff42b08bf282d7 0x8143c24193900e)) (q (w 0x156469541e18f3e 0x30ec41c41ef8aba 0xa961d3889084bf 0x16cc16ac7f10f5e) (w 0x1fd415287b485af 0x16cc40342a585ae 0x2ec465342eb9002 0x32f46b5889085df))) (q (q (w 0x2ef464882ef01a6 0x5340444309883e 0x1e32044cd0d0ade 0xc241028783117a) (w 0xe542ac8089177a 0x324686856d06fa 0x2284021841f068e 0x2ec457140898bee)) (q (w 0x32468680890f3a 0x10c2fb841f068e 0x1902044c1df1142 0x34c47882290b6a) (w 0x77c5de85f70086 0x201c08d87cc8613 0x11fc184411b904a 0x15b41be8351191e))))) (q (q (q (q (w 0x2241a7855911a2 0x2942184c0c91142 0x20143e5830d8332 0x35b41a383091046) (w 0x37c0ef88a10086 0x7f41a7855911a2 0x1eaa184c0890ade 0x11fc18487b305de)) (q (w 0xdf404488d1191e 0xd3c2ac85f70ada 0x228402180c906a2 0x19743648c288113) (w 0x22ac0218be71ada 0x1f84021879f1ada 0x2243ea87d10086 0x22645080c9068e))) (q (q (w 0x42a177c8a10fa9 0x1f8c3e887dd0782 0x22845fd82ef068e 0x2142085c0c90112) (w 0x311c072879507be 0x42e085879e85df 0x38e24b80e305cd 0x175c07180eb0f01)) (q (w 0xa2400085bb0ca6 0x19c43308357077a 0x19e433e87a90cba 0x16dc4ac88510cf6) (w 0x1ed419883c107be 0x1bc43d787a30f42 0x38e1d4875b0e52 0x166c62084b31391)))) (q (q (q (w 0xf0432d8c9703a6 0xdf42b9428987be 0x1fc2184c4ed066a 0x1b642cd828909f2) (w 0xf7c1e0865b192e 0x10a42b08adc8513 0xa242db882b106a 0x18e41de82e30612)) (q (w 0x22ac32c88a90b7a 0xd1c2ac821501d6 0xea41a784ed0aaa 0x34a144c3df0782) (w 0x268c6078787128e 0x22d433c8d150b6e 0xc8e45586630bd6 0x2944193c0df04c5))) (q (q (w 0x1e1c10280d30a92 0xcd61e083df0646 0x1f1c3d889111069 0x20406985650ac2) (w 0x1e541028035013e 0x17d433c84091346 0x1e452486630bd6 0xea419a83df0782)) (q (w 0xef41728a7c866b 0x19643318639116a 0x1e5441e8a49040a 0x2dc38a874f0eee) (w 0xc8c19a8bc10b6e 0x15641e083df0512 0x38c08588a10aba 0x13b41a780c90112)))))) (q (q (q (q (q (w 0x75c2264289868e 0xbbc248842b0a4e 0x12cc27487fb0bee 0x164c2c787ff0bfe) (w 0x16dc1df8d6d0892 0x43c0f941d79002 0x91c3dd87fd041a 0x166c2d085650ac2)) (q (w 0x75c1e886770b7a 0x2cf462f87e50752 0x11f20ebc8010b6e 0x19c41de82e316b2) (w 0xd1c2ac83d10cf2 0x11246b642ef967a 0x13e43fe82ef077e 0x16dc0eb84f31a12))) (q (q (w 0x15742aa82891002 0x38c1d4810b1142 0x13b41a780c90112 0x17dc68641d7868e) (w 0xbbe552876e8513 0x98c10280df0235 0x17dc3cd8d0d03be 0xd1c450810b01c6)) (q (w 0x22406481d70ab2 0x177a071c4ed069e 0xd74214865918da 0x46e3fc88611032) (w 0x3f42e186910ded 0x834233837f03ee 0x2dc40e8237085a 0xd1c5e0811b01d6)))) (q (q (q (w 0x1e9c03c810b0aba 0x20942b087f91ad6 0x38c40f82770192 0x13b41a780891142) (w 0x3244ae88248113 0x22604488a101c6 0x158404480eb0235 0x20941a784ed068e)) (q (w 0x35ac3d380790192 0x22645080e30ff2 0x11fa05bc2150611 0x20641318c8f15de) (w 0x206c05b878d114e 0x1fe43f487a70112 0x1564450810b01c6 0x2261a8834f068e))) (q (q (w 0x2de3c2886d0fb5 0x1ee43e38d230f95 0x1472064c5450aca 0x38e3f187d90782) (w 0x2de3cf8199016d 0x42e3c0886d0f59 0x46e40789951905 0x1f020ebc2b11111)) (q (w 0x151c2b2809b8136 0x20042db87f884ef 0x20c4220879a8613 0x210c42488250fea) (w 0x24fc3ed4323900e 0x7c60d081f0866b 0x1c144a2815b01f1 0x26a4503803901f3))))) (q (q (q (q (w 0x1c420adc20f15f2 0xa8c46443438b7a 0x1efc1ee87bc8547 0xd4612c87b6869f) (w 0xa0207cc20f01f1 0xa061e0828d092a 0x349435084ed0545 0x20443e38355855a)) (q (w 0x15842b18565106a 0x15ec440436d908a 0xdf605c803286f7 0xac600682b10839) (w 0xdfe0cc80e514c1 0x2e9208bc0cf022d 0x36442643858786 0x12206cc55b03ee))) (q (q (w 0x9b413580a702be 0x4345c141f78622 0x8fe11f80ae84d7 0x1eec3fe819d1959) (w 0xc4640088070182 0x20521c5cb8d038d 0xe3e4278be10ac6 0x1ed4102807911e5)) (q (w 0x22aa1c8c8070f36 0x224c40043b58796 0x20543ac879887a3 0x60a1f3c84f0f96) (w 0x24643fe43ef94ba 0x2ef462e831087e7 0x1f841f783f3078e 0x2f6c4fe87e3177a)))) (q (q (q (w 0xc460fe82110416 0x1f2c0ce8ca1125d 0x213c41c87991812 0xc442b743f9977a) (w 0x84c07782d88623 0x12cc460831085b3 0x2122188c4d509a2 0x1444258440587a2)) (q (w 0x101e2bd81411676 0x101c12a8a67126d 0x213403980230506 0x13641058af1061e) (w 0xc442bd855f19a6 0x2f3c5af40738862 0x16b20c7c18f062e 0x1f82141c3110af6))) (q (q (w 0x1ec36482250b0a 0xa4c4f980230cba 0x1ee5e2845b050e 0x1ec0df81c3015d) (w 0x35b438d83f70166 0xe541d787d107aa 0xa0c108856d0b56 0x15ec30a84d50966)) (q (w 0x1344188856f0862 0x2ce2c187e0815f 0x35b40dfc65d0d92 0xd5c1d287d48387) (w 0xa1c6b681c30fa2 0x2f1400d84b305c2 0x115457082da8507 0xfdc3e88d6d00f6)))))))) (q (q (q (q (q (q (w 0x2f3c1418395075e 0x1344259818f015e 0xd1c30a84d709aa 0x1cc188857b0abe) (w 0x8442188cd30036 0x1f3a03dcaa90ade 0x1f4c3c287b719ea 0xd1c12380af8fb2)) (q (w 0xa0e108857b0abe 0x16b42d5851311c1 0x228414182e18af6 0x1cc218831119a6) (w 0x6e2141c07b0ade 0x1f3c3e987d9053a 0x160c36486690faa 0x2e4c6b68b950fc2))) (q (q (w 0x17242af834709da 0x84403d8283178a 0x135426884b30ade 0x1cc21883110af6) (w 0x1f4c1ee87d480e7 0x1cc43b08aa680f7 0x1edc5c987d90fc2 0x543e987d50f0a)) (q (w 0x1f443ee81c306b6 0x18345ca8d6d178a 0x80c3db41b98afa 0x11a432441c38f0a) (w 0x1ccc01a8b0f0d92 0x15a45c88d6b0662 0x1f543c287cf0696 0x35b43ec87e10fa2)))) (q (q (q (w 0xc5e1498a288507 0xc5c66f82830f6d 0x1d345e2818f0fba 0x1344259801b0372) (w 0x67c0cb831109ae 0x1cc0d081a30046 0x2ba0c7c8c109aa 0x15b40d1c57d0762)) (q (w 0x282417088b7048e 0x1cc0cf818f05b2 0x1ce21883110af6 0x28242b683ad0345) (w 0x63e17082470af6 0x15ec58282571409 0x63e170818f0347 0x6e65c9898f1835))) (q (q (w 0x1f3a141c36b0b09 0x2c1c16f42d992de 0x5042d884b1148a 0xaf402b85111406) (w 0x13642688431106e 0xaf60c7857b00e6 0xaf416fc9c510fd 0x1f3a15ec57b06f6)) (q (w 0x1f643ea8785030a 0x6c3e987dd057a 0x63c1bd84d108ce 0xaf60c783b2830b) (w 0xc462bd8881030a 0x4545b98037047d 0x69c2af801d160a 0xb7c41b82930046))))) (q (q (q (q (w 0x61418883af03be 0x15ec03986150862 0x7626a818f07aa 0x135403981e10481) (w 0x36c2af4037872a 0x1c6c501831d138a 0x15ec57f88211676 0x16b4288897681b7)) (q (w 0x4562bd8aff0b52 0x16143d98ae90f95 0x198c32e88b50d92 0x3174141418586ae) (w 0x20143fe87bb0fee 0x20120c2cd6d030a 0x264440a41a7992a 0x19642dc88f70f96))) (q (q (w 0x6140d3835718b2 0x6166178b171ada 0x20dc16d800d056d 0x14445dc8185050e) (w 0x36c11282610b56 0x19c0fe811507b6 0x15f401b8aff0ade 0x12cc21883af0036)) (q (w 0x1cc26c84d509a2 0xe5400e818f0af6 0x5aa01bc2bd003b 0x7401b874d03c2) (w 0x25fa00ec4d500e6 0xde3f087d30b1a 0x2164bf80850515 0x36e1d48d6b0ff1)))) (q (q (q (w 0xd0a00ec01d0ad9 0xfbc48c86c309f2 0x27f45de8bf30b0a 0x2f6c3f187e117d2) (w 0x745ed8bbd1846 0x12cc26884d500e6 0x6640ff8cfc830b 0x2fe06280be831f)) (q (w 0x30ca11fcbbd1869 0xec411f4283962e 0x7426a84d10ada 0xb5c604423f80e6) (w 0xadc152884e856f 0xaf611187fc854b 0x15c029807f07f5 0x9be137806705af))) (q (q (w 0xf9c67b85b30505 0xb6e450857d111e 0xc46068833d0281 0xa0e1fc82830721) (w 0x12c415b8a89102d 0x1fc18983190622 0x7f416d83db0842 0x89416b806704e2)) (q (w 0x10c405f839504de 0xa0c2be84d909ae 0x8fc30a80c50182 0x740c288a1048e) (w 0x12cc26884d500e6 0x7dc0fe82a4817f 0x30414180bf00b6 0x1cc26a84d10966)))))) (q (q (q (q (q (w 0x8fc1238185003a 0x135403984d1186a 0x34a02dc01d177a 0x13445e08bbd00e6) (w 0x63a05fc01d09aa 0x20e43e587991942 0x3065de884f0f66 0x61653982430f45)) (q (w 0x63e0608bbd002e 0x7fc2c18aa110e5 0x1f3440383c70332 0x63c41d87b50f36) (w 0xf3a060cbbd0182 0x17ac3628589045a 0x6640ff88730c4e 0x1f3440387f5078e))) (q (q (w 0x1c743bf87b50f36 0x16cc54e418f8eaa 0x2c720c7c18f03ef 0xf8c1ed88150112) (w 0x1b5c23985a30536 0x21cc31586290d2a 0x32840cc81ff01fe 0x213c3d987cb0f32)) (q (w 0x2fc060825f031e 0x1cc26884b319be 0x16c00e8bbd09aa 0xe6c1f184f080b7) (w 0x300440a862d0106 0x2fe2be87cb100a 0x34a060caa91781 0x16c060818f9552)))) (q (q (q (w 0x1cc26a801d177a 0x77c3f1405b89a2 0x8fe5248824845b 0x8b2121c07912a1) (w 0x64a137c05b003a 0xa0e00e807309a2 0x2d6c1ca84670fb1 0x12cc141813700f2)) (q (w 0x4de137805b09a2 0x1e7c0be820d0489 0x1b2c12386610a52 0x2afc2b08183091a) (w 0x29cc3c087a3078e 0x12cc09b87af0f56 0x135403984d709a2 0x13445ef826f00b6))) (q (q (w 0x4de26a801d00e6 0x134409b81df17b5 0x7602d801d09aa 0x19a40dc83a10f9d) (w 0xf8c5c98c250dae 0x1f5407187ce80b7 0x2a7445180db16ca 0x160c366867f177a)) (q (w 0x1e9a071cd6d1782 0x314403c8a73070a 0x4de06d834b12a2 0x2d9409b823f0f69) (w 0x38c10a89a901b6 0x1b24366865d0cfe 0x38e6b68bc10b06 0x1e7c3ea815d0109))))) (q (q (q (q (w 0x12cc071874d178a 0x35b400e807309a2 0x2f12042c4d51142 0x1445b740e38bee) (w 0x1d343f0405197a2 0x292432c85bd00a2 0x1463d988051046 0x38c0288ab30109)) (q (w 0x1cc26a84d11142 0x10043e94051803a 0x1b24366867f081a 0x2e541ad887b172a) (w 0x19742fb8d6d0afa 0x159c3e940858d92 0x15f4364865d0446 0x35b405985f7010a))) (q (q (w 0xf7440a40858bee 0x22ac50f40b39046 0x15f45ca835b10f6 0x2cc2c186c90cba) (w 0x17dc3e88d6d010a 0x23dc344408581c6 0x1fd4689829d0cb2 0x1f1a071c7b50f9a)) (q (w 0x38c2d987af0cca 0x2fa09bccc7078e 0xbaa05fc84f1812 0x97c1ce80bf026e) (w 0x2fe5c9857d17b6 0x201440a809d0f95 0xd440b5409d8f66 0x15b450483b1026f)))) (w 0x21455980bf0af6 0x1354039801d00a2 0x5fc4b309a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27447574532),(1,1121528813870424245),(2,9408965504507407949908),(3,1121528813870391477),(5,1139547610292084905),(7,626473221321220069921462345781),(8,139103993372840),(9,396347557091360773),(11,8855193830495250989109),(13,1376393),(14,9187546031027096690856),(15,1026938371308290143),(16,125351037075500),(17,13020446866),(22,102767107391457365542535250),(23,873798943896756375),(24,8523427204578330206377),(25,1040455772562514078),(27,623986464415307285646914789444),(28,1638537),(31,12101964889459450740753),(32,277331515939669825595971338244),(33,16980582641),(36,13691617436),(37,61575939850246),(38,529893349580519764382408441908),(39,4746534508208361131866111099986002),(40,9187546031027096690903),(42,9335174024613211070633),(44,1130506872912519316),(45,39881505357655106260804658605683564626),(50,569520428118585573870157693064),(51,1080961229026328744),(52,72846304045480136503001263),(53,5152348603290967173475381256396885),(54,347130056145638202142319330822820839465134),(55,14967005335),(56,100067571908759),(57,9187546031027096690869),(58,7748506307153129291924),(61,123159665180767),(62,2039989),(63,1080978823360118984),(66,5111783786803820754287240320196716),(67,15033958493),(68,1121514518876848308),(70,8523413684433464918178),(71,100066162565266),(72,117658348609682),(73,41875306786513272397821587230986747974),(76,136903694672053),(77,68916151235417446281789494),(78,623989789773328293778055725118),(82,1884262),(84,8523427187535698608292),(85,7084360427768235237417),(86,126039150807004854073573426),(87,569517102982186729793552793662),(89,1135030265761988703),(91,579413973466484004255332712503),(93,1053967669210669108),(94,139103993340097),(95,9187546031027096690817),(96,9372081033455855018113),(99,1080969475564863656),(100,5111761500255229164754964839145557),(101,4543754957762201471067880482553897),(102,2553742972396616492413694250511405783634845778),(104,11678343333),(105,9371954894728305049718),(107,1126026914798297251),(108,8486524692189158899862),(109,15034024025),(110,1148555359906685087),(113,42207329797057288902506551182285791314),(115,4746653364354816442009974479700006),(116,3726679198787327926313),(117,1031434278851125411),(121,810742502202319010),(122,1531292598688981060),(123,1026919682362613922),(124,616563963442741677045356707976),(125,1026919682631073957),(128,569521334222501330099125264466),(129,1535797850066878517),(131,1071983720276549801),(132,9408879919619531792553),(133,4746529556447687467993549469286450),(137,819750800968704162),(138,140203504943297),(139,1035927981128999077),(140,564565342529843252619138318392),(141,579420619828053978192535806002),(143,76171182108830290634858568),(144,3137877),(148,10920940896786378424337),(149,1148557009979555999),(153,12416589961),(155,1135017070146535604),(159,1387199403328471093),(161,139652339597431),(163,1638472),(164,114859537995197537136820269),(166,132506923622598),(167,1589841045595455580),(168,292186494105857024639434784818),(170,1139548160047980737),(171,126457461932231),(172,9224444022773874507949),(173,616563963442885808727046652073),(174,1572947),(176,9335178530961281777844),(179,72846562344939213568090309),(181,1135017070146519096),(184,140203505017047),(185,127008761045163),(191,15385116041060580737074),(192,292188005373811998570121150505),(194,39881505273453420526312296327563165748),(195,30528955996456444523593769),(196,77078245430942385722540224),(197,1139548160517734604),(198,68916667825316303441936466),(199,76775976929400152373854326),(200,596759038286889559446439444648),(201,76775645018611214795669588),(202,1531352531200278634),(209,1148547112696799415),(211,1135039062526140500),(212,107214598996147),(215,1148557008570163381),(216,14020669548878110392500),(218,626473226597619456475124990132),(219,911162559152462536124746014761),(220,6937153601551853426635373338615890),(221,1878065922376876082),(222,67797280692710711679399597414449446920),(223,12581814470937718653020),(224,2190757759251544668354817846485012),(225,105565331456057),(230,292183471348527576355487383602),(232,113262516822174),(233,267426182052153898518723575881),(234,3416373),(235,130857387614403),(236,132506923622566),(237,136903694753973),(238,7727915007308234259245085636616277),(239,16711688375),(240,105565197238329),(243,107603253409788055417348148),(245,12886376499),(247,1121523314969731241),(248,8523413693779246735528),(251,131950053417085),(252,9408960980014240940182),(259,5132068672287809294932465111531700),(260,9187518998431061680297),(270,3514697),(271,2695465),(272,102767992790125914090045508),(273,102767181178422665667059794),(278,139654688333950),(280,112163139592373),(281,55834228730646468823265333871926345736),(282,1121501872546807976),(283,4868357728521347729639425849311285),(284,13020602547),(286,37783101322572609931190345),(288,1135012671293947960),(289,1531292598688981045),(300,105565196329015),(301,139650863194294),(302,1080994218402152605),(305,1031448572905144484),(306,105016045346974),(308,1531362426804928636),(309,1071983720276549795),(315,68916151235417446282158199),(316,571997215223571449766154379400),(317,38386641791568705311121430),(318,13691871431),(320,32644723813303972547600425),(322,76473782480591128341561539),(324,628948804001860313966862909522),(325,12544794881998317043765),(327,616566683636723446583991279752),(328,1459221259950293061),(331,1139548160047980725),(332,8486312990565642993720),(335,35666927609799265789337638),(336,459406749175250950),(337,9187519004480523354313),(343,71939609694275014292308135),(344,8523427204579068395688),(346,963883583378350274),(348,292186494105866033488158335026),(350,12544821921194173055058),(351,871548476862227120909634297925),(352,12654862782120434253832),(359,631421359645206690014715691158),(360,114912321380546),(362,72542928685223894223331384),(364,7464421968192691085074856435056737),(367,1126025815286800547),(368,140203504967870),(374,12987084341976450662417),(375,446467747149278987079530561504624257318916),(378,106390194929471083827011653),(379,1121500773102297254),(385,596758434008537278057312420008),(386,75566645434563580237725866),(387,594278926672842775461981765768),(388,1080987064529313876),(390,240188176051530728291533496356),(391,75264118597542821405933727),(394,8892294523812780196016),(401,628946084140253227769073565822),(402,132506990272679),(403,1031448572905144357),(405,58488628272479895562436742142499012612),(406,26297272829388478942191666),(409,1531271707766587445),(410,945856919258604240713330597950),(412,77078245457960134524911774),(416,140203907703006),(418,1148549312122773662),(423,1008923976489754678),(424,105565331554361),(425,38690312209626244464697417),(426,9187518998432269656232),(428,1535792350696718391),(432,102766074229619623637721141),(435,1544799549951459378),(436,2039897),(438,8855342471273186779248),(443,594281949503896141948328329300),(446,1040455773703487679),(447,2393591759715180745846248884838441),(451,126458199531639),(452,8449626700442112532649),(453,58639839055843078949847197),(454,767599598230850743701644697638),(455,628949711139009925954925494396),(462,1121520015763841193),(463,569517102982186729793552924722),(468,13422567513),(469,4868308198224062775467277659332692),(474,12544348973407935283253),(477,186922882998277),(486,14020102025497818177613),(487,841837008782196823586865463300),(488,72543445203066807619813438),(489,9298185943824139460677),(491,1139548159712133276),(492,1144046262788374758),(498,140203706376414),(500,841875397453310374490657144852),(505,138553900974173),(511,292183471200949118516110704662),(514,76775644946554717584883774),(519,99139296414993015154343943),(525,4722938502151641161801),(526,8523427195232347029666),(527,76170739359935529336766588),(529,5152348606011271700619521309614216),(530,2064508),(544,34156102462261942412714025),(546,69288605738238684148605590989976518706),(548,139103993299137),(553,7221117235289283382089701510520868),(561,1531272257656758277),(562,3023129),(563,136903694753975),(566,19608344260406572436250161416688418824),(578,1080973868778971237),(589,126035202730828597627199582),(593,130307900367051),(597,1071986469458493610),(598,1148555909863891142),(607,1396163717401862197),(615,1139539913845022946),(622,139103993299125),(625,6287839159696487450271156013514790),(630,14430134434),(638,68623991745297986775186636273010999302),(642,132507192058014),(647,75566534736074293841854626),(652,13208440772759567261766),(653,3468379745758248099893),(663,767592345487589822659620749368),(670,8892402629995650195621),(671,1085497266528575663),(680,1945619916787433522),(702,1753171),(704,69288626020644056559934385332880556100),(709,3579051187057862262820),(716,319426918142550820120454406217),(718,51177813408822986961761206062419066884),(733,26105397252),(734,3383679),(735,26373832708),(736,626473226597619456474856554676),(737,1878065922376876085),(738,3726625148993521754153),(739,1387139475112869893),(740,125907504636067),(741,2039865),(742,6936876269129219419158338951774212),(743,3481897),(745,3547433),(746,1144042955796766823),(747,1747438439814529028),(748,2109625644049796111800783270625302),(749,1909591119768469554),(750,1823999633479827460),(751,1860051523867394098),(752,1126030764498788557),(753,459414445756645382),(754,136903694655657),(756,12544348973408136634373),(757,3416405),(760,3449113),(761,3514649),(763,16711688361),(767,139101912703165),(770,3449129),(771,257517220538489261081367986212),(773,1148557007965921461),(774,16711688373),(775,767592345487049329129604661289),(776,1896080320886358066),(777,84628054238694336826081288),(778,130307900350620),(781,108203214755541699464314918),(782,3449141),(786,139103322218668),(788,3449143),(791,3547447),(792,13208377722364716834889),(793,3416379),(795,13208440772759499882534),(796,3383643),(797,129757876101316),(799,616566683636723464178459287688),(801,103366958029716727928602697),(805,3481929),(806,1080969476370210990),(808,1053967664714457172),(813,39881505392317424999251759853202014293),(814,3449173),(816,3481969),(818,4685887373722404708405),(820,3449175),(822,3514711),(824,3416411),(825,2553742961761676986173387221935310853104115794),(831,3514721),(834,3416421),(835,3449189),(836,12617964804669790797879),(839,2596428234849711257023324615254089),(841,3449191),(842,3481959),(845,3383659),(846,3416427),(848,127006882062499),(852,140204713033950),(853,900825485369057349),(855,1927605518277951538),(856,1711436585461653601),(859,1474612),(860,98967523492005),(861,9408965495710039941294),(862,8486258940773246214184),(864,11363757354887600840745),(866,3416445),(867,140203505017057),(871,3121433),(872,1711438235534327861),(873,38690312232141494225092663),(878,13134590746069744132137),(880,594280134270285107464508178488),(881,8264898020136545337397),(882,1004422027338637506),(883,117660630114399),(884,6288116484562412536297085777412146),(885,423348651380610750363704752252519834787862),(886,12618469210577439367223),(889,139652339515511),(894,29319919527919615060926517),(896,38690238400128653357367370),(900,129757876101284),(902,1866199586675567109017255218135060),(904,14094177263506701672558),(908,316950433342793312277860098098),(911,224855228514308),(912,2393539760490099927886007181393942),(913,762639979686937866331388051510),(915,8523251547150365376681),(917,11437373172956122243122),(919,9335083949870005190812),(921,37783101322573159687004233),(925,1135039063198040173),(928,12544240887017348177993),(930,6288118973741781927445934694088726),(932,7220787909387434624548686228955156),(934,140203504885953),(940,38386863157014935160414249),(943,1085494518957605039),(947,1148549303397802068),(951,99135754527527676485861417),(956,1490998),(971,881484038544173226406745546806),(1033,16913006685),(1046,136354475982943),(1051,8449626707038980866210),(1055,6166585413867124878205424291315720),(1061,126450682921004),(1062,69520023853916902279889046),(1066,1040455772025462947),(1068,2535581005434330242943113635471401),(1069,26306805766),(1070,1073790980),(1071,1121520016703365301),(1073,106390195001530327400898633),(1074,1720445434923434039),(1075,8523301092793580413097),(1076,3383607),(1077,342297762009759748),(1078,34156102471260893316792361),(1079,125351238590548),(1080,4543789643959992398631254421553207),(1081,767558491468922935149192429609),(1082,292183471164033101374498988082),(1083,3481957),(1084,2941239),(1085,1008905279020638229),(1088,1148555359705292983),(1089,8634112177563251892320),(1091,38690238409141350639829034),(1093,316951038064047620163478732892),(1094,292182262422707962826025648148),(1095,4868347821979383043440038076350558),(1096,562998337637646389),(1098,12618036865013211799607),(1100,1387177408465379364),(1101,2924885),(1102,616566985757479875799370072233),(1103,130870573657116822674391062),(1104,16711950551),(1105,16711868617),(1106,1121496924677259414),(1107,3726625153942532038697),(1108,3514709),(1109,12544222869869589839925),(1110,819750800968704165),(1112,15827702778744751554580),(1113,21270224090766322954824792447021391945),(1114,3547445),(1116,72543814322644250011418760),(1117,69124237313667704372991300090091462706),(1118,4686036009553343471669),(1119,2393596711475411674343643319517225),(1120,16711590057),(1121,14020102025498623385677),(1122,130857387729094),(1123,1148555360108077246),(1124,1071983720075550921),(1125,9187325326054764462228),(1126,1148555359436914895),(1127,1391677162620862514),(1129,1720445434923245630),(1130,16711606453),(1131,4722929483404359933988),(1132,103669742927474441251602473),(1133,1148555359436857551),(1135,1148555357826056374),(1136,140202833862830),(1137,14093889002891899494455),(1138,1071983720075288745),(1139,1148555359705424094),(1140,255922915840005653940270428147788284575817),(1142,12987079853770187407440),(1143,12618144968447101689926),(1146,108202919607636519910301769),(1147,3383639),(1148,1080992560879296596),(1149,125357211312227),(1151,107599010140683813457141833),(1152,475423987851782888303832580188),(1153,1414199006632255530),(1154,828762948695810071),(1155,16711876665),(1156,130857656180934),(1158,2393542227604802178607947960188936),(1159,1148550411634622630),(1161,518628380923031078766592502597803659829318),(1162,1085494518957662415),(1163,1031448572972261540),(1165,1396185707231764502),(1167,1148557008100139191),(1168,1035953272043929705),(1169,1080989268317634665),(1170,84628054328772927718424596),(1171,127008962543780),(1172,8486529212276762550358),(1173,27808503967444253914079282),(1176,1121515610670022728),(1177,9187505488726120464470),(1178,1148557008704118959),(1180,2617376772),(1184,11364059140594801803317),(1185,125909249695949),(1188,35969712579636567476707369),(1189,3947941025936226435076),(1190,7017978670445036369236735538806788),(1191,11363577188362316300329),(1192,1531292598688981012),(1195,13134590746069744394313),(1197,1531274456680013877),(1199,108205022599515166275854434),(1200,3689691127900639641604),(1201,188022998622263),(1202,30528513202534481903271940),(1203,1711438235534270524),(1204,11474271161403022950408),(1205,1148555359436652719),(1208,1121499673590669476),(1209,1720445434923302967),(1210,37783101282035265012670537),(1212,584377522458408955371444445353),(1213,5132068664428131017204335001641015),(1215,1711438235534458977),(1216,12544200349672563974164),(1217,936859236566106183),(1218,945858734197148395775206539358),(1219,1540282755446382647),(1220,12544200349672563974212),(1221,1711436585461710945),(1224,12617996333166656897079),(1225,3615985225196395708471),(1226,170980568391735),(1227,139654688219262),(1228,37783101309058509292609577),(1229,3137847),(1230,2596462901704762542436816211296294),(1231,2393596711475411674343643319541801),(1232,9187491969137722818696),(1233,871548477452536443168008872009),(1235,11363577186163293044772),(1236,136903627710648),(1237,9408965499558330638510),(1239,2892073),(1240,7261734063089551181660026059612198),(1241,1387141674337476644),(1242,292188005373825520915821674546),(1243,1711438235534499885),(1244,14056995514745889865822),(1245,9187347847901326213280),(1246,115457138711701987275923543),(1247,14020102025498623565916),(1248,140203505017022),(1250,14363025571),(1251,136903694672041),(1254,2941271),(1257,292186494216551001530043015218),(1258,1148557008704299201),(1259,13134568228071808999492),(1260,3449161),(1261,2596457948433116220129686395174985),(1262,316950432973880953750279594057),(1263,1891580570220855349),(1267,128658297356387),(1268,84),(1269,77078245372386793534046367),(1270,1753174),(1271,136904298799288),(1272,75264487748615769408151592),(1273,1531274456747122756),(1274,1148555360107946191),(1276,16980467941),(1277,2576130970268040995880819868975174),(1278,139650863120447),(1280,13826089157),(1283,1126026914529992867),(1284,1148555359705374913),(1285,33249297426094277419147314),(1286,139653010866271),(1287,123159664648287),(1288,11437801045707048001543),(1289,2031632),(1290,248),(1291,103372529604027309123616880),(1293,571997517491910826123865686182),(1294,123159664386132),(1296,1008923976355536948),(1298,272378244514564324466885279817),(1299,2080894),(1301,14093889002893308969047),(1302,140202699579566),(1303,1387139475112828969),(1305,1144039664039944292),(1306,139652338999380),(1307,123159665246297),(1308,136904634196070),(1309,69219342002078829679804583),(1310,136904231796936),(1312,139103993372896),(1313,15532572889613377093685),(1316,186923486978101),(1317,8855491124149307170868),(1318,326709956503908519316756035667625572450356),(1319,13171227499348166475796),(1320,240188176051530728291399254052),(1322,22971546112217694292983812),(1324,1080992566315311215),(1325,8855491123046238773348),(1326,1080990367292055663),(1327,9372026982012914884704),(1330,139652339056723),(1332,1071983720276877476),(1333,139103993372836),(1335,1148555360107765935),(1336,9372026982009962094644),(1339,1835104),(1340,272378244514564320618258964530),(1341,123159329726664),(1342,762594035856640976868962516996),(1345,477423346976653316),(1346,8781690634857772146863),(1347,1531277205794627637),(1349,117659958689843),(1350,132506923606212),(1351,8523260544450256838767),(1352,136901614280841),(1353,9187519002281500098761),(1355,192),(1356,103367511432038939215175750),(1357,77077802691065819533222057),(1358,1966192),(1359,316950432383391463865967853588),(1361,1711438235534270517),(1364,16711950537),(1366,7221161813223977782576908910477380),(1367,13355951676603929239626),(1368,12618104419557713788935),(1369,16711606441),(1370,84628054382827119168528416),(1371,89468922835185321613008903),(1373,1896133103753543774),(1375,1711438235534458965),(1377,114852675792884724252024917),(1378,13134644789265474297892),(1379,9187514477239113941156),(1380,34156102471267492534304841),(1381,1032511212105684937581129293909),(1382,7768729923045614214247655920017490),(1383,1121500773102297111),(1384,1148555358832697527),(1385,12618144960200764481609),(1386,26307256336),(1387,1724996317913464926),(1390,1927605518277951541),(1391,93696104703966975753502742),(1394,1139536614974202029),(1395,819753550150434983),(1396,1387155418501275701),(1397,14020097521898660569180),(1398,11437512781245968597014),(1400,125906430894243),(1401,11437553347727542640678),(1402,2793753),(1404,1130530512412532905),(1406,8855513644349823500479),(1409,12618036868861838139465),(1412,15033409629),(1413,1139548160517742773),(1415,316950433342838351573340012594),(1416,2596457946921848287664406050299954),(1417,12080275508),(1418,12987084341975980875856),(1419,12215287859),(1420,594280740504289551019617910876),(1423,76776087785532471916265524),(1424,1715936335791538231),(1425,316951038064011588616808267831),(1426,316950433158339382339982499913),(1427,968380583385489559),(1428,9371999958213174616116),(1429,8855491096657825472564),(1430,117660831694999),(1431,963880284776161431),(1433,136903694753961),(1434,1148555360108077278),(1435,105014904578210),(1437,13825851550),(1439,8523301092793513304232),(1440,936859236700815528),(1443,631424985500184197436768764054),(1444,9224435015574619766949),(1446,77077913371531910118367390),(1447,8781713157804114108586),(1448,1148544912465666214),(1451,75566645443575728972800163),(1453,4722929492202600701972),(1456,8523364145386782736542),(1457,1148550411634589886),(1460,8892402614601413673128),(1462,1558357077809397842),(1467,9408979025751919263937),(1468,1387155418165714980),(1470,13020618931),(1472,860287595661549730),(1473,130857387729062),(1474,1148547113099706558),(1475,13208377722364716572713),(1476,12581075805825596030984),(1477,13208364209366677250121),(1478,873797844385112213),(1481,126458199982199),(1482,15034138713),(1483,1080987068757188733),(1484,139653413519479),(1485,1144046261780881533),(1486,1144037465016746073),(1487,8855473093253559672903),(1488,1126026914529951907),(1489,1139548160450666696),(1491,9187509976388265722025),(1493,72543961856055645538943088),(1494,7261682063566814223793992525217878),(1495,886435798775245886824387584052),(1498,126456052047991),(1499,9224435015574619676847),(1501,1080969472343269501),(1502,139653413257335),(1504,1144052859925168257),(1505,136904230772821),(1506,1135039062526656641),(1507,272378244514564324466885304393),(1508,963883583378350277),(1509,68915892985504563731906708),(1511,113812339941558),(1513,108207716346633462725804224),(1514,9372026982006338330733),(1516,628950013702573784077408329813),(1517,1144052859924906113),(1518,13624737989),(1519,628949711139081983548963422332),(1522,1148555359436857534),(1523,1144052858851164289),(1524,105565196886077),(1525,4169446102448839516201),(1526,1148555358832681135),(1527,886441239310459122617369034876),(1528,114856808354486429624016988),(1529,76775644793424633672941652),(1530,1126026914798387363),(1531,138552827412563),(1533,1144046261781397633),(1534,8855491097757337100342),(1535,113262516879511),(1537,9187347846801680384148),(1539,1080992568865448047),(1541,100064081641535),(1544,76776087785532471916281910),(1545,945858734197319579840113795166),(1546,106663500767381),(1547,12987516704583108460561),(1548,7261682063567182870414853592055846),(1550,846823530906780079676426215506),(1551,846821716927331460628863402039),(1554,945858734049574443185530126430),(1555,114856808354493026693783644),(1559,623994323614113751709416030302),(1563,8523251547150365376687),(1564,529896371968909803953037475925),(1567,1040455773703495846),(1569,579420622631999627387166228533),(1570,1409417222),(1571,810740298682105893),(1572,125357748158553),(1573,117661166674005),(1574,579424855053383284956232237112),(1575,9224457533572957855919),(1577,115457138711701987275890775),(1578,8855464099249585627236),(1581,841871770675851543798077947989),(1585,13208400238713586335751),(1586,1139548159443828917),(1587,1053941277240672317),(1588,99140403674553777119756305),(1589,12987084341976316444689),(1590,123157382692915),(1591,1860051523867394101),(1592,76171182108830291574382678),(1593,846820508518507072122249740361),(1594,1878065922376876087),(1595,1148550411030372527),(1596,12544920994888417247324),(1597,114856808327471428929560668),(1598,1080995317913796767),(1599,1035953270701187124),(1603,292188005373825520915821674549),(1604,93696104699460626541756438),(1606,9371999949412451016790),(1609,109963377180723),(1610,1080987064529297492),(1613,75566645434557533259415722),(1615,9372026978706796634212),(1616,9372081028500267327591),(1618,594280134270285107464642674788),(1621,8855491123049795526708),(1624,2393579379407761440904856046477362),(1625,2596457948433116242649883756634185),(1628,4722929483406440570933),(1630,1144037459312484436),(1631,9224412494277209637026),(1633,4868342873241540441941711333793842),(1634,8892402623398446432432),(1638,108205945224981114346365031),(1639,69520023849408354581758088),(1640,132506923606180),(1643,292183471533013031491092258866),(1644,139103993372872),(1645,19607898000339364141698279417187581960),(1646,579416391760651436498734555221),(1647,1080990367829262441),(1649,107603253436825049297911904),(1650,75264118804708954893262984),(1651,84628054382817773319618568),(1652,102767107283366576170639413),(1653,93096586089093692616515620),(1654,76171182126845240645755076),(1655,128649974612012),(1656,9187537021625664159913),(1657,1878125847102767154),(1660,72542670466868098928804000),(1661,1540348733191274590),(1664,594281042772682981025601052808),(1666,69823915578846935004807330),(1668,1080992561953103956),(1671,8523332624589249872040),(1672,9372026982013183320164),(1674,594280135008154861614112849973),(1679,1026926276546273389),(1680,127008761438415),(1683,140203236384963),(1684,9298240005718211592301),(1685,9187519004478375608489),(1686,69219342002085427152224418),(1687,69823804974949734934921374),(1689,1135033562014990397),(1690,631424986754760978674233295038),(1691,1135035764259651683),(1693,1148547113099706543),(1694,881484038544362414430305001568),(1695,2292177234909632877348489502539817),(1696,32342492340380969076408375),(1698,1040457421830013086),(1699,107603032048859171708084309),(1701,732891939128536614101915607048),(1702,819750801170038951),(1703,114857251058329800143585372),(1704,579424855053347257252953178168),(1710,579424855053347257258724704318),(1714,76776087785532471916544086),(1718,16913268829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28241d88ab3026d 0x144042857b0ada 0x134426a8073003a 0x6143da417d8966) (w 0x61603c8b5a8307 0x20ec40b83c701c5 0x6140c140e38afa 0xf8c0dc41839732)) (q (w 0x8942c286c90cd2 0x16c10a80c504da 0x1e9202dc2470afa 0x16c062cb5b00f2) (w 0x16e62580e30306 0x1fdc3f283a10755 0x2acc02d88070ffa 0x38e409866480b7))) (q (q (w 0x1f443f187b70fa6 0xec41ce89c70f3e 0xf8c591405b80b6 0x1fcc1ce87e08307) (w 0x28ac36b86691606 0x20544278ca107c6 0x2e6402d8839100a 0x14404280bf02fa)) (q (w 0x13442598073003a 0x24200ec61509aa 0x24047405b8012 0x8e04580228013) (w 0x28aa039c86716f9 0x158c4de40858ac6 0x23e2b488728117 0x22f2048c00d01d5)))) (q (q (q (w 0x158462940eb8aca 0x8fe2b286d2830b 0x26720e7c1cf0719 0x10b44fd42458aca) (w 0x6e61b181b884bf 0x24a137c5b71165 0x78408c409397ee 0xa0e1d382ee8233)) (q (w 0x16aa152cb8906b5 0x162440242b78aee 0xb5e32c86c306b6 0x239a0fdcb2f03f5) (w 0x27042bd8bcf06fa 0xbae47085ac85b7 0xba177c28d0665 0x9e4183402f821e))) (q (q (w 0x6c156809905ba 0x137213cc3af0bca 0x3fc12242dd877e 0x16e40ee86b0848b) (w 0xb820eec3dd078e 0xf7c13741a38346 0x612188c3c10ac2 0x27a090c95b0242)) (q (w 0x33c20c2c35d15ea 0x2d402d431380e6 0x67c08781f3114a 0xabc23e405b8416) (w 0x43e1d18cb2816b 0x26a431f82150035 0x67c01c80f8862f 0x6966958313034a))))) (q (q (q (q (w 0x11411d8d010715 0xe243978af10036 0xc4e572819f0416 0x56a018c20f0061) (w 0x204167415b8412 0xc6647085ae8413 0x92e125824d1675 0x93626184bd0041)) (q (w 0x93441484cd19dd 0x156442a84ec867b 0xdae1298b628687 0x238a152c0790549) (w 0x744240437b9336 0x22321c2c50503a3 0x158c4774389878e 0x132c26088288717))) (q (q (w 0x27d435d433d867a 0x4cc032438d94de 0x1c0424e8b0e80cb 0x5a099c3c3069a) (w 0xe462cb879f0286 0xeae2cb8a331949 0x2a121eac3ad08cd 0x1f4a088c11103f6)) (q (w 0x1f4a0fdc3ad0c1a 0x7f444887a50422 0x1fdc1ca83e78ade 0x25ac17543ef875a) (w 0x20541fbc57705d7 0x1f4a1fcc3ad07de 0x7041fdc93302aa 0x163c3d284b300f2)))) (q (q (q (w 0x2044209848b03f6 0x20542bb80430b5a 0x1f9c2be839507fa 0x203421687f70762) (w 0xb841d6880f07f2 0xeb41ca87f707ce 0x1edc0ce839e83f7 0xe7e08e842d08c2)) (q (w 0x159c07f84e308e9 0x1f2c121879c87cf 0xf6c2d784f307ce 0x1a5431781b90dd2) (w 0x176c2a886590cda 0x84458b85df0d5e 0x11842be81fd073e 0x15bc08e842d0ace))) (q (q (w 0x23043c142438086 0x1e721cfcb17033a 0x1eec3c188911182 0x230412043e78f96) (w 0x1e1a1fcc0430bee 0x7f41f383f9112a 0xe7c357856f0cda 0x10c2be83950486)) (q (w 0x902121c42d0ace 0x15bc0fe820b041a 0x90c021839f872a 0x90e0fd83ad0762) (w 0x16bc2a984150ebd 0xc6628188c70632 0x8143ec85f70f21 0x1ff402188391122)))))) (q (q (q (q (q (w 0x1eac30687d887f3 0x90c18c839507f2 0xc6630687da8487 0x15bc0fe88910f5a) (w 0x10c12188410ffe 0x1622121c2e1072a 0x1b141e7822b0986 0x23d21fcc3c70bd6)) (q (w 0x16bc55984f319be 0x190c34483db0f8e 0xa7423086670d22 0x6bc3d744018fe2) (w 0x5fc1fc819b108e 0xeb42be83950802 0x1ddc38a874f1002 0x7ec2b383b10fe2))) (q (q (w 0x1006170883d085a 0x16b427983db178d 0x2c62203c577056e 0x101c423873b078e) (w 0x10b4200882b090e 0x20f40fd83ad08c2 0xec43f8880105c2 0x27cc44d89d68803)) (q (w 0x1f72203c28d097a 0x15bc0fe82d50422 0xfdc42344159002 0x90c2008835082a) (w 0x8443f042438762 0x9ac5e4883707ef 0x34dc2b78d45020e 0x264c08887ca820f)))) (q (q (q (w 0x23841f585a5020e 0xec41ca83db07da 0x7ec17083ad0afa 0xbac2bb85570aa6) (w 0x18bc14d8744820f 0x4462b5855107fe 0x9ae46085c90119 0x88403c82c31219)) (q (w 0x19b4344826b0f66 0x794313862d0bd6 0x20143f980fd08f2 0x7f43e580830ad6) (w 0xfdc67542c38ade 0x249c33380df03aa 0x11fc14d8bc90d12 0x7f40888d370586))) (q (q (w 0x1f2c0ce80830ade 0x41c2d78515073e 0x154c2bb87f3100a 0x15f41d8839505d6) (w 0x41e0fd82e1075a 0x146c4f382970f55 0x5543ec41119326 0x7021cfc9e70587)) (q (w 0xe7c16188270922 0x1f0c17b87ab00f2 0x163c11284b30222 0x238420981770b26) (w 0x15dc15b85ad07b6 0xe5441c87ed0ffa 0xb841d6857d0762 0x446083824303f6))))) (q (q (q (q (w 0xb0e3d6842d1499 0xcb43ff8ac90fc9 0xe7e2168a0a865b 0x65c22d82870659) (w 0x33cc33341978ab6 0x20403783730abe 0xb0c0cb819b168e 0xb7c55980f303c2)) (q (w 0xe5417b89bb0b82 0xadc63e85670afa 0x8942d683db0a46 0x15dc2c9858f02ca) (w 0x6ec2168c4280df 0x351a0b2cb170586 0x1a140b282970c16 0x1bc0dc83770cce))) (q (q (w 0x5b40bb8593044a 0x23841f58413082e 0x15dc15b85ad07b6 0xeb42be83b1072a) (w 0x41c121852305c2 0x1be0fd81110ace 0xdd43d98acf0f95 0xa74336819b033a)) (q (w 0x1fcc348869702fe 0x159c0378bef1082 0xec41ca81070222 0x7ec17083ad0afa) (w 0x1622037c2430a46 0xf1c1e7822b0992 0x1dd438987ef0ffe 0x199c36285eb0e96)))) (q (q (q (w 0x18c4649817e820f 0x199c3358695020e 0xf3c3dd41078ace 0x4f43dc875d0dea) (w 0x12dc0bf84a1033a 0x44634e85eb085a 0x5963f788950f89 0x1ee45c388c10f0d)) (q (w 0x59408886910c62 0x6e41ed85af09e6 0x159c46a81071562 0x15f41d8839508c2) (w 0x90c0fd82e1075a 0xa841ba411180de 0x5b63b18ab10106 0xe540b688d50f71))) (q (q (w 0x7ec1d6857d0762 0x16fc56a416d8222 0x1c3c3b987c30d12 0x8bc03341979562) (w 0x19e061826d04e2 0x1f5c061c3c7080d 0x1a243db422f9246 0x1f44117826b0536)) (q (w 0xbac46085530c1a 0x90c29183b1032e 0x7ec46a811100de 0x5b41ca83ad0afa) (w 0x14540338b3a82db 0x1f6c2d782110a2e 0x1f144608c1f07b6 0x148c170816d1066))))))) (q (q (q (q (q (q (w 0x15f446a81110486 0x1622033c395075a 0xfcc0b6c3cf0456 0x15fc38787730ffa) (w 0x204c398816c832f 0x15fc2b782110ec2 0x89402c416d88c6 0x2544108858900ee)) (q (w 0x12dc0b64059878e 0x5b430687d082db 0x1f3a0b6c6c50bd6 0xbac0b687e500b2) (w 0x7ec18c84b70bd6 0x1b141ca83b105c2 0x90c03780670cce 0x1fb43a3819680b3))) (q (q (w 0x1b1418c84b700b2 0xec403386670bd6 0x444037824305c2 0x183446a87b680b3) (w 0x7ec02c856b00cf 0x446102889080b3 0x5b63ff87ad0f26 0x65e3d088910fc9)) (q (w 0x15bc0fe820d02d5 0x164037857f0762 0x9b651d8a1a845f 0xf1c20388910f51) (w 0x1fec4cc87a284e3 0x9c60cb849704e2 0x34bc6a28275106d 0x9b402b8053021a)))) (q (q (q (w 0x5b413880539436 0x22443c4410d823a 0x17dc0b542718f02 0xe540fe810d04e2) (w 0x80c3ce410d8afe 0x4342b742a1840a 0xeb41758553045e 0x1bc12182e10762)) (q (w 0xa744da422f80b2 0x337c0b687870587 0xa842fb85230f22 0x2c5c5c9857d06a2) (w 0x41c161816485bf 0xa62083c1970532 0xb7c0cb81070916 0x41e2be8b93162e))) (q (q (w 0xb0e2918ab319bd 0x1d6c16fc3f90d21 0x1ca43d68baf0de2 0x321c3d142eb9122) (w 0x159c14e82eb0ffe 0xbae0cb82c30532 0xa744da8ab302d9 0xb5a161c5670586)) (q (w 0x12dc1e380790bbe 0xb0c3f787e5085a 0x159c2bf819b0452 0x1e8c16f87a08587) (w 0x1eb45d786f10eb6 0x1e42161c2c30e52 0xb0c3d582051566 0x164117810705d6))))) (q (q (q (q (w 0xec41ca824300de 0x7ec17083ad0afa 0x1be60e881080b3 0x1bc214819d06cd) (w 0x1be5c988350f8e 0x199c1d6857d18e9 0xb1c292844a820f 0x1ee4146829d1716)) (q (w 0x192c34a81070f76 0xe54333866b0d0a 0x10a41d68b930762 0x2c5c16e87ca83f7) (w 0x6ec47f879713e6 0xa3421486850bd6 0x25c29281c0845f 0x1a4416382cb1716))) (q (q (w 0xa741ba822f0c8e 0x10a43dd87b9051a 0x13cc1f28164845f 0x7a2121cb8b0c62) (w 0x90c37d80831272 0x189c323869118d2 0x6e41ed8059048e 0x12140fd822f033a)) (q (w 0xec42be8b9300de 0x6740dd8395075a 0x121421481fb045e 0x15f40378b93072a) (w 0x1eaa037c3ad0762 0xccc1df83f309ba 0x1ff42f580ad13e6 0x12fc30687aa83d3)))) (q (q (q (w 0x6740f486270fb2 0x1fb43fe87c3051a 0x15f41d8839500de 0xeb45c98059048e) (w 0xd041ed81b880df 0x7a44f3866703f7 0xfcc146819d039a 0x15f43f687fd0f86)) (q (w 0x1f2a0f4c0431726 0x121c44a87bb0186 0x17dc10187868187 0x1ee40ce87cf0e56) (w 0xf6c1a081650186 0x15f431386670372 0x31d43dc40c38086 0x41c0fd80ac845f))) (q (q (w 0x10a45c9857d033a 0x91c03781e90186 0xe541d683b100b2 0x1f2c14680f4820f) (w 0x17ac11781070f76 0x10c0f484290186 0x15f41d8839500de 0xeb45c98059048e)) (q (w 0x15ec50487d680df 0x6743448667015a 0x1fac41387c1053a 0x2e4c2be83b100de) (w 0x23043cf406f875a 0x3d625f80af0187 0x91c1d8866f0c5e 0x1641d6857d1412)))))) (q (q (q (q (q (w 0xeb42be86890af6 0x17dc3c94107853a 0x18bc0f180f50406 0x10b40b2866f0106) (w 0x5960ce8b930376 0x15ec0838a090f9d 0xeb42be83b102ca 0x41e0528059048e)) (q (w 0xfe458b81af0f95 0x1cb437a875d02fe 0x15ec50487b682cb 0x1ee43e181650f8a) (w 0x15f41d881070f76 0x41e03783ad1726 0x55446f8ba315f9 0xec42bb80430d52))) (q (q (w 0xd441f3416580b2 0x7a608e88c10bee 0x10b427983e50f89 0x123c49c847108e6) (w 0x1f0c14e81e90f06 0xf6c3dc875d0dea 0x172c30741e98372 0x22543c841fb833a)) (q (w 0x7ee2be81fb0f0e 0x7a40fd85f701e9 0x1a440dc83db02ca 0x1bc08386270cce) (w 0x15f41d883951726 0x1be02c8247075a 0x2f4a07ac3d31559 0x1d841fc41078d22)))) (q (q (q (w 0x118c3e787310fb6 0x1f443f081070bd6 0xcec2848b68820f 0xec41ca8ab3020e) (w 0x2cec0d1824f075a 0x164037825504ae 0x5960f58a78820f 0x1bc02c824f0fb1)) (q (w 0x7ae21687da83d3 0x337c0f487cf02ca 0xeb42be83b111aa 0x13cc02181a3049e) (w 0x95447081070d52 0x1bc559805900de 0x16412787d280df 0x49a083c3ad00de))) (q (q (w 0x173c1e781250296 0x14bc313862b0bd6 0xd4247820301fe 0x1c0c3b488c10f16) (w 0x5963de880d0e7a 0x24cc49484b30571 0x10c0d78b0b1022 0xff40b288150aee)) (q (w 0xec43f38059048e 0x2a2c5c9880d0fee 0x5961d6806f020e 0x10a414688b115b9) (w 0x20542bb83fb0347 0x1e94100889100f2 0x41c5c987bd02ca 0x1bc3f387f7101a))))) (q (q (q (q (w 0x15f41d8839507fa 0x250c03f406f875a 0x1894275897880ff 0xdf4058807f0842) (w 0x5545e782170066 0x1641d885770086 0x41e037842f0ade 0x10bc12885f704d9)) (q (w 0x4b45e4892682cb 0x10bc281890f118a 0x2740868414825b 0x2f3c10b812d00fe) (w 0x15bc217810702ca 0x16412383ad0762 0x21d204ec06f0d8e 0xf1452a41078ad6))) (q (q (w 0x1d0c3c7895b16f2 0x75400987fb0ee2 0x189c05d842b0bd6 0x634626872b020e) (w 0x80c1008780821b 0x9646a8410d821a 0x43658b810d0bee 0x26c2fb83511aa1)) (q (w 0x15f41d88395021a 0x1b1c02c8247075a 0x205204dc09d00de 0x11f204ec3ad07de) (w 0x23342a9856f03da 0x95c4708b3b0a2a 0x1bc02c809b04aa 0x2c467684208137)))) (q (q (q (w 0xcc1be807f1792 0x82c108826b179e 0xeb42b7842f035e 0x1c36380590762) (w 0x2fd2019c06f0136 0x34dc07a407f8342 0x204c20387e08163 0x1f3c3e887d70fb6)) (q (w 0xcc49186c7072a 0x26c00383b11182 0x1bb43e040f580de 0x22b422984830fd6) (w 0x162411281c501be 0x1cec04e8923078e 0x1454108824f000e 0x2cec46685570aa6))) (q (q (w 0x3d412888e104a6 0x21dc32c88f700b2 0xfa432e86c90cbe 0x1b1c1d8809b1182) (w 0xeb42be839500de 0x197c43b80b10066 0xeb42be839507d2 0x230401989230d8e)) (q (w 0x1bc04d80070762 0x1fac34487c08163 0x1b24343866908a6 0xa6c1df80930b12) (w 0x22b419b84830842 0x894132823101be 0x2c403b81c70392 0x248c1d6857d072a)))))))) (q (q (q (q (q (q (q (w 0x1cec04e83b11182 0x93c01986c7000e 0x154c28a809b0422 0x94c59d88cd0aae) (w 0x16407a825111c2 0x80c083409380de 0x1e243fd842b033a 0x24c3ff80b18f76)) (q (w 0x15f404e80f5049e 0x1b1c02c8247075a 0xcc037809b1182 0x1405887f68127) (w 0x1e1a002c57d0ffe 0x41c0a88203051a 0x1bac395409d8ad6 0x1fbc3c9828d0406))) (q (q (w 0x15ac041809d0856 0x182c6ae409d833a 0x1a2c45489f3077e 0x1ee43e3828d0f2e) (w 0x354204ec923013a 0x22a44f983bf0c16 0xa344ab82030d16 0x203c3de878b1022)) (q (w 0xec41ca809d0fce 0x2c2c25980070afa 0xcc0498577000a 0x1bc363809b1182) (w 0x161d68059048e 0x16412a820b00d9 0xcc037809b000e 0xa6c046406d8126)))) (q (q (q (w 0x18b4213866d0d12 0x20c10181e3020e 0x1f043c7819d0ad6 0x1b400287eb1266) (w 0xcc049857700fe 0x91c037809b1182 0xeb41d8857d00b2 0x2faa002c56d07fa)) (q (w 0x1edc3e987db069a 0xd346a040338f0a 0x1b60bc8bfe80b3 0x2642037c4c51539) (w 0x20aa049c0830582 0x21e4047409b8b66 0x2761e389da811f 0x232a058c19d0489))) (q (q (w 0x145cb40f5833e 0x2b4a083c57f17b6 0x41c3ef410d8742 0x54627b8aae825b) (w 0x3d2018c03102b5 0xeb4584415b844a 0x56e03b815a82cb 0x309c1128c0317e1)) (q (w 0x13d442041798b0e 0x20ea0d0c839108e 0xa043e841af8baa 0x1cec3eb87cf0856) (w 0x10ac4ba87888393 0x78e3cc87870f1e 0x10ac42c41c98392 0x1f5c3f087cf0f3e))))) (q (q (q (q (w 0x7ee1e187e083d3 0xd5a0f1c1e303d2 0x178a0f4c28d074e 0xb34207886318d6) (w 0x1b2436689d90cfe 0x16e419883c3137e 0x8144cc4217806a 0x46a117c8190f4e)) (q (w 0x1e4c3e281ff0332 0x11043e8411b8f5a 0x1f743c287db0faa 0xf0462d42438fae) (w 0x95e47c87fc848b 0x1f743ed84f50fb1 0xd2c1f1804e84b3 0x296c06f8a68809f))) (q (q (w 0x228c52f80cb0b16 0x3424027880f1142 0x1f141ca87930332 0x15b42fb81fd14e2) (w 0x13cc2b7860d03be 0x296427b8c070b2e 0x18345dd404f953a 0x9961e188828197)) (q (w 0x80454f807904ad 0x319c52587c5162e 0x16e4132860d03be 0x2a740d780051106) (w 0x2a7427a8259009e 0x187457487fc84af 0x34cc3e18d4f0d92 0x96430681df1496)))) (q (q (q (w 0x15fc13285b904ae 0x13c0d780051106 0x26543074257953a 0x2c5c5168791101a) (w 0x77c12882150f86 0xadc12386a90c1a 0x14441825903fa 0x95c0d084f30ade)) (q (w 0x9960278a9d035e 0x18340ef82150235 0x15bc002888304b2 0x95c0d082b7048e) (w 0x13d402781af09e6 0x96208dca9d04ca 0xadc08d8a2d04a2 0x6bc12b81a10d52))) (q (q (w 0x46e54e804f09e6 0x7020d0c42f0169 0x13c3f141af80f2 0x236c1c081d08383) (w 0x15dc35482b70256 0x13cc3f181d18ada 0x338a12bc11b009e 0x1f6c08d82790392)) (q (w 0x7040028257153a 0xe042b642598426 0x11f445681750b5e 0x82c21788c514d2) (w 0x160c41141758426 0x96443b81c90d96 0x84c0ba873b04f2 0x2a743ed811b09e6)))))) (q (q (q (q (q (w 0x1412b8d6d178a 0x160c13441758382 0x1a2c43b88a90d96 0x22e454942599ada) (w 0x34f40f182ad075e 0x1f6c08d8a9d0036 0x2f140ba873b04b2 0x78e12b81c1000a)) (q (w 0x6fa132ca9b1525 0x2a1c3e841bf978a 0x9940f381bf19c6 0x13cc39d825903c6) (w 0x35b45e287db0236 0x5d40e0800504ae 0x46c27981750342 0x7240df802c82eb))) (q (q (w 0x4140678a690e76 0xd1c276847d1192 0x146b681750ab2 0x13cc3ed82570382) (w 0xb62b7811b153a 0x11f42b7860d055d 0x13cc08d802d085e 0x1ed42e2879a820b)) (q (w 0x34443fa88070f9a 0x844082804f000a 0x15bc10688a3042a 0x85c1174175805a) (w 0x107c138819702da 0x13cc06d832303a2 0x7f42308a9d009e 0x41410a89230422)))) (q (q (q (w 0x46c016856f1146 0xc84354402d82ea 0x116c0678836820b 0x7260168a3c82eb) (w 0x2cec0f683210901 0xadc12a80b90ade 0x19a42e641e38d52 0xf742b5897f0d92)) (q (w 0x85e37e87ca83db 0x85c3d9860d0fc1 0x2cc41188051ada 0xdf415b40b3805a) (w 0x17ac4c442178d52 0x34a117ca990cce 0x2f643f142558de6 0x23141558217100e))) (q (q (w 0x46c02784f3085e 0x18343f142578392 0x12d4249837f0f6a 0x265c688879b0856) (w 0x13c42187cd0de6 0x95e12b802d153a 0x10ec08985f711bd 0xfd402b8d2116a2)) (q (w 0x1aa42bb82b70172 0xb40e480b304ae 0x2ce1a684f30236 0x1f82116c04f045a) (w 0x2cc11681df03c6 0x7b2059c11b09e6 0x7b2116c57d173a 0xd3437c87d1072e))))) (q (q (q (q (w 0x16e40ce813283db 0x1eea099c3dd0ad6 0x1edc306879d1972 0x18345ca816c84af) (w 0xf0c12b81330fb6 0x2a7405985b9005a 0x2d0414d83708267 0x2c542068329012a)) (q (w 0x19a433f82871302 0x1b345ca80370cba 0x262c1ee87d10d92 0x16e42bf81df03f6) (w 0xbc59d40378afa 0x2df461b81f303ea 0x2d0468782a70496 0xdc099402f841a))) (q (q (w 0x2a7401681c90166 0x18ec169856c806f 0x13cc259873b118a 0x1fe204ac57f0236) (w 0x2e543d382a11122 0x1f543c6860d03be 0x7240168095006e 0x1cc39340378166)) (q (w 0x1eda039c109041e 0xaec230809503da 0x2a740598a770b72 0x72401b80730bee) (w 0x118411640738236 0x29dc2dc82bb005a 0x1f345ea871d153a 0x72405980371566)))) (q (q (q (w 0xde039804f0236 0x1e943fb81fd1121 0x18342b78b9500e7 0x25601b802d0fa6) (w 0x44c2fb88c112f5 0x15c6908b510876 0x4ac3de83f50fee 0x1aa42bb81e307b6)) (q (w 0x205c4048095102a 0x13c27981c9006e 0x70201bc02d0236 0xa2204ac037000a) (w 0x254403860d17b2 0x205c4278a651552 0xb40278037000a 0xdc0028a26812b))) (q (q (w 0xe9c0d74037809e 0xd5c143863a8167 0x46e11b881a8213 0x12a4257831f05d1) (w 0x259c0ad89508267 0x2f9c0218bfa82b7 0x67c59f8238835f 0x15c06881328383)) (q (w 0x115c50082950526 0x29ac26a80579692 0xcd2068c4310af2 0xf4450686f315ae) (w 0x157a0e4c9fd0267 0xa5c0d781c909da 0x1d20e4c0ed144e 0xf640bd8b3b164e))))))) (q (q (q (q (q (q (w 0xc1c31f82a9022e 0x6bc099801b075e 0x2aa412d89fd144e 0x3d406381c90aaa) (w 0x8ec11c8b8d1806 0x34407681450e5e 0xcc1e8407595ca 0x6bc4fe83af0fb2)) (q (w 0x2aa446a856d1a02 0x289c068801b0c1a 0x2b94397804500ea 0x19741ae87d08067) (w 0x1bcc20283350dae 0x6bc1ca83af0afa 0x8444fe8aa90ada 0x8e40e581c500ee))) (q (q (w 0x25c422d82870526 0x2b94397823b0066 0x1f6a019c0d1144e 0x1b5c34987dd199a) (w 0x289c02787110fb2 0xdcc3e94075835e 0x2e6461286d70cd2 0xebc040857d141a)) (q (w 0x264105884d072a 0x183414b81af00ea 0x154c2ad842f086a 0xce51380d10066) (w 0x15841c8863f0fb1 0x2aa451381af01a6 0x1bca03ac0330036 0x204204ccbb5062e)))) (q (q (q (w 0x31e3ca87c70eb2 0x1efc3c687591011 0x28345ca80c70b6e 0x26406988a30afa) (w 0xcc513807503be 0x21c43fc40339552 0x1f6452e80b080eb 0x289c4fe87850f6e)) (q (w 0x2660e1803317b6 0x35b4506857d0199 0x18fc5ca87e10fa2 0x289c21880991552) (w 0xcc46a801b17b6 0x1bcc56b89848133 0x289c0198bdb11aa 0x26651386e70132))) (q (q (w 0x262058c42f0845 0xe4451340999146 0x26604c803317b6 0x35b4143829b1341) (w 0x19a463c82210716 0x22c1cd86d70cba 0x211c40288151082 0xab435084ec8117)) (q (w 0x228c04c40cd8546 0x228c379818e8133 0x4ce04c81df022f 0x8c40248b8d01e9) (w 0x84457882950526 0x289c0fb81328093 0xe3a099c0990c1a 0xcc5ef8117019a))))) (q (q (q (q (w 0x4cc04c860d0862 0x302066c0330182 0xf1c0c140c18066 0x1e8c59587a50f3a) (w 0x228c5de808b002e 0x289c027809903be 0x30401980cd0036 0x6544df8a9c822f)) (q (w 0x1b5c36a865d0d8a 0x13c506859b0267 0x203c25b80c4828b 0x4cc0a2808506da) (w 0x304045804f078e 0x2c45548b95144e 0xcc066801b022e 0x1ffc51a888a818b))) (q (q (w 0x28346b680c51002 0x45c058808b1552 0x33400d8a270182 0xc2c277401b8066) (w 0x3c4024863b005e 0xbe0e082110152 0x1b141b785831029 0x1b5c36a8d290cd2)) (q (w 0x10742cd829b05a6 0x35b45ca8a0d0de6 0x2aa42b9802f1782 0x334513804f085e) (w 0x26a42be8af10066 0xbe04c801b0422 0xf8c4c389cd170d 0x210440a88390f96)))) (q (q (q (w 0x1263cc8847100a 0x76a045c9ef1781 0x307c3e240a98762 0x19a43628a17137e) (w 0x2e5460986d70daa 0x28346b6857d0092 0xdcc0bc88148093 0x21345968081182a)) (q (w 0x1b14024819f061e 0x304c36b86d50cd2 0x2a46b68b95141a 0x15f401783870116) (w 0x6c10889a915e2 0x289c0198099019a 0xbe1f18d648037 0x7c3e089871015))) (q (q (w 0xce4b48ade803f 0x12617e82fb0b11 0x1da2040c4370349 0x77c450875d0cca) (w 0xf1c002877f0ec2 0x22c1da876c8117 0x22e3bd85eb0696 0x26614e84fb08d9)) (q (w 0x16cc3bf80050ed9 0x22c3b240b18b72 0x1e2410289b28117 0x32f41d68b33188e) (w 0x6ac1a583b70da2 0x15f40ea86c50452 0x158421481bb02ba 0x21aa060c5970336)))))) (q (q (q (q (q (w 0x31626584cd0116 0x1c3c3a383f30b12 0x1b14114857f0182 0x158451c8bbc8183) (w 0xe5448340cd8b2e 0xa1c06f83571366 0x7542f5845708b2 0x1b1411485890966)) (q (w 0x22744a7878e81e3 0x2ba43e0820d13de 0x1f5c08bc1d50356 0xf1c0cd80f11032) (w 0x2a74078c2290696 0x16d406685c3084e 0x8a41a589670b66 0x17dc0c941338d8a))) (q (q (w 0x5162cb88010b66 0x1ffc0bcc0df19a1 0x15f4100817f1132 0x1eec07587f91142) (w 0x1ff42b0814503be 0x6ac09987d10ff6 0x30606081d50336 0x1fec4b381170135)) (q (w 0x1e4623409b8d8a 0x66c0d988990356 0x3468240eb8452 0x10bc4938aa904c6) (w 0x226406f80eb0136 0x15bc0fe8215041a 0x3040ea82290336 0x206421780f0801b)))) (q (q (q (w 0x2e6c39f8707018a 0x162436885b5197a 0x8a42bf800d1ada 0x3606085970d8a) (w 0x26e37c87310189 0x26c078842f0fad 0x162436883fd020e 0x3440981b10fa2)) (q (w 0x8a42bf81ab0182 0x1f4a006c5970d8a 0xec41d687cf05de 0x3ac10287888137) (w 0x20c1d0827a8183 0x8043c140c58492 0x161a075c1ab0542 0x16e441a40f19ada))) (q (q (w 0x41c07841179036 0x41e2b387d881e3 0x7ec3ed859d0b11 0x8a42bf87310f0a) (w 0x66c2e3808b0d8a 0x75444c80df19a2 0x2acc2b781fd0faa 0x4ce0ef80050fba)) (q (w 0x4cc29181df01e1 0x1b14114857f000a 0x1f42078c00d144e 0x3c40ea85f71282) (w 0xd2c64a41338452 0x2ff408b85690376 0x1e2c2ce880e822f 0x2e4c0dd834d0e7a))))) (q (q (q (q (w 0x171c11a8117071a 0x154c217843101d6 0x7540cd81ab084e 0x289c00280f10116) (w 0x1b441148589001a 0x4fa078c1330d8a 0x3c42b7845903fa 0x8a436285890966)) (q (w 0x22c42e40f183aa 0x3c41e1873f0e0e 0x3c60068a27000a 0x45408bcd2106f9) (w 0x1bc62a41339382 0xba417f853e80df 0x12ac21e831d1676 0x2e4481813b0952))) (q (q (w 0xd0428085ab048e 0x12cc19e857b00de 0x146b685890da2 0x18cc36282290afe) (w 0x360068a2701e2 0x16ac2d4825111c1 0x340458a1280df 0x15ec286806e8173)) (q (w 0x123c216809880df 0x3c617980408133 0x4ee21484c51621 0xad418d81590a1d) (w 0x4fe2af84ed04fe 0x1be3bf806f0ed9 0x51629584650145 0x1d743ad8199030d)))) (q (q (q (w 0x18340fe87650eda 0x1d842b780bd03be 0x10dc267417b8ef6 0x5320bdc17b0ee2) (w 0x13fc255830104fa 0x235c1e387648307 0x5ec3be877b0b96 0x60c3bb877b0162)) (q (w 0x37c0bd877d08aa 0x61e00686a48307 0x143451385b30a5a 0x5d4259847d09e6) (w 0x184031877b0c76 0x60c0bd877d086e 0x63e3ad811d0d72 0x60c0c78a8d0eed))) (q (q (w 0x60e08e86b90eb6 0x11f427981870a55 0x18c26284930ef6 0x5ec3be843700c2) (w 0x13fc5a78480830f 0x11c0b181870eee 0x8407b80fb019e 0xf401d86b90306)) (q (w 0x48a023c75b023a 0x394030805d040a 0x3dc045860281ef 0x5ec3be81d901fa) (w 0x134438440f78eb6 0x3de02380f70ee2 0x3540a084d908b1 0x3ee21b8173008e))))))))) (q (q (q (q (q (q (q (q (w 0x11c21b84a508b1 0x50407d847c8283 0x23243b140fb886e 0x158c2988769092e) (w 0x16cc05c80170d4a 0x128c258857b0efe 0x18403184590966 0x5ec3be8437023a)) (q (w 0x3dc3bb80470eb6 0x1b1455f87648283 0x1dfc2d9852d0d4a 0x1164279850d0966) (w 0x10dc03080630282 0x1ddc023817b0efa 0x1a92023c0fb01ee 0x5ec3be875b0116))) (q (q (w 0x16e4037812c81f7 0x124c07d85310b66 0x1ddc0238021098a 0xf4031803b01ee) (w 0x11e0bd877d00c2 0x1d84023860d0ef5 0xf840b28768808f 0x1db43bf8c1718d6)) (q (w 0xa1c01f406f872a 0x12d4384877081ef 0x18c29680fb8966 0x33bc291803700c2) (w 0x1dea0a0c03b007a 0x18343b0416380fa 0x12cc384824c82cb 0x22c2f74173807a)))) (q (q (q (w 0x1d9403c83a70146 0x17402f8aa90ec6 0xdac63b82088117 0x258c1ed80a10ed2) (w 0x17bc33386790816 0x1d742b680b9072a 0x1dfc28183c303be 0x18c045876d0b6a)) (q (w 0x2c43bb805d00be 0x53c63540a18b96 0x2c63b283970796 0x1cca0a7c2050115) (w 0x2c43b4417b892e 0x1d84050814f0eda 0xec01e8cef02e6 0x160a058c0470eb6))) (q (q (w 0x1e41e580a30d9e 0x2c4451876501b6 0x284102814f0eda 0x17402f81730ec2) (w 0x1d6c01d803d19de 0xfa058c04702c6 0x1ddc3b1849706d2 0xfe45182870086)) (q (w 0x1da41ee836905d9 0x1b743b88927007e 0x1ab434389d90cfe 0xf467781410d4e) (w 0x11c0b1875b0076 0x2c43be80430eee 0xe54049875c807f 0x15bc2b681df03fa))))) (q (q (q (q (w 0xd341ee805d00be 0x1b41a283928127 0x28b446d808904a6 0x1da44518be503a2) (w 0x1dfc49a85770126 0x58c01f85b70ec2 0x2c43be80430eee 0x125c03c8144807f)) (q (w 0xe543b181fd0eca 0x1db42b68aa90ade 0x17402f8063007e 0x1ddc0b1875b00c2) (w 0x2c43be8043006e 0x10c3bb80fb008e 0x11c67780b10efa 0xfe3bd803b007a))) (q (q (w 0x140c3bf85b50ce5 0xe5c1a4842f09e6 0x14f4079406d8796 0x5d4067845505a2) (w 0x1df43b2806d08fa 0x2aa402180030eda 0xfc217811d0ef6 0x1b61568769054e)) (q (w 0x1d74049c1df0ec1 0x19ec3348a990ad6 0xf041ee83970816 0x18c00d80050eda) (w 0x1dec3b2876900be 0x47414d82ad00da 0x2c64d7812280db 0x11fc0bb80931159)))) (q (q (q (w 0x10bc08e877b118a 0x1d82036c03f00da 0x2c420840938142 0x7f41ca83c301fa) (w 0x15bc2b6876d08fa 0x17c03180050a06 0x24c217806100ba 0xc3ad80430efa)) (q (w 0x1d942f88ab48143 0x15b41ca806f0cf6 0x1df4049876300be 0x284001875b0086) (w 0x1dec01f80df00da 0x1df43ad85cb0116 0x1be3bd80430006 0x15b422b839501ed))) (q (q (w 0x874353852b0966 0x18403186090c0a 0x172c094408b885e 0x1ddc01b84970116) (w 0x1b43b1877b00de 0x1b601f80df008e 0x1ddc01b84b50a55 0x1a9c562877d0086)) (q (w 0x4a430186050d0a 0xf4677806100c6 0x5943ad406f8076 0x1d941a483b50117) (w 0x10c3be88a30ed2 0x1e404540938bd6 0x15b41ca87650146 0x2aa43b680930bde)))))) (q (q (q (q (q (w 0x124c24a87770ec6 0x17402f85cb00de 0x1b4010803f01be 0x1dec023803b007a) (w 0x20c07f8032807f 0x8143b48b930eba 0x17402f88a303be 0xec01e803f1096)) (q (w 0x1740ff8d4a8067 0xf401f884b00c2 0x2bd44a840478076 0x1d8c3b28079124a) (w 0x5943ad83690066 0x339a019c76100be 0x17c1ca8765040a 0xa92030c5f100ba))) (q (q (w 0x1d941a583c1074a 0x1d6c102805d00be 0x2aa43b687610c1a 0x44214802080db) (w 0x21b430187750376 0x123408e8199008e 0xcc3be80430eee 0x212c2b087650696)) (q (w 0x11e01f803b007a 0x1d7402381db0eb5 0x2643b4406f88ce 0x1db405e885f19de) (w 0x1ddc02e80630622 0x1d8c019877d0086 0x212c2b0876500da 0xe5401d803d007e)))) (q (q (q (w 0x77c3ae405d80de 0x11e02e875b008e 0x1841ed867b0815 0x2fac3ae846715a2) (w 0x229c3b8801119de 0x1db43ad83a30782 0x18c00285770c1a 0x10c3bb811d00be)) (q (w 0x1d8c01d803d1096 0x1d9401f834b00da 0x1dfa019c0330efa 0x1dec3b08033008e) (w 0x156c48b82388067 0x1d8201dc0ef038a 0x1dec01987570bee 0x11ec08282168067))) (q (q (w 0x23942fb82da807b 0x160a01fc4370a1a 0xe22023c8131a3e 0x1eec03c839b07c6) (w 0x38c3e8405d8f7a 0xb5202ec05d0fa6 0x17e42387af01d6 0x1863d7810b0f55)) (q (w 0x166a031c2190b3d 0x1762036c4f90b6e 0x1d0c214806f86d2 0xa4013802b13f2) (w 0x1ba045c751069a 0xac045874b085a 0x1d441a68029004e 0x289c002873e80df))))) (q (q (q (q (w 0x2db2045c3e307ba 0x15ec39f84a70786 0x54c0784093800a 0xf0c4bf8587077a) (w 0x1cd204cc0330b6a 0x14e4194833f0592 0x13e43a780990e7e 0x115c14380930eaa)) (q (w 0x10b4279874b003a 0x11c42398743084e 0x19c432586950c36 0xde4333866b0d8a) (w 0x1d4403787530116 0x9401386df0056 0xd342b384610052 0x1cb42e581e480df))) (q (q (w 0x18bc2a6873103be 0x9c1f183790cde 0xac014834d0ace 0x740b38a8c8127) (w 0x15d40328540803b 0x1c941d8833f1666 0x1d0c24384890e6a 0x13cc27c874f003a)) (q (w 0x1d2c037836308c2 0xde433586950c6e 0xd342b3802707c6 0x11d200ec02b0052) (w 0x19ac34a801d0126 0x159c01383e306f2 0x760158029069a 0x19c436286df0131)))) (q (q (q (w 0x1d4c01486370cce 0x1cfc036874f0086 0x1b5c3358695003a 0xac1f183790cd2) (w 0x1962b3834d004e 0x25fc26684cb1505 0x16d41e183bd00ca 0x1b43a780430ea6)) (q (w 0x1b1436f801d0e7e 0x19a436b86670ce2 0xde433586950c6e 0xd342b3802707c6) (w 0x763a8802b0052 0x1ca4032c60d0e61 0x1cfc39c8a4900db 0x17ac00e8755000a))) (q (q (w 0x1d4404583790cce 0xd342b380270056 0x1be5248738803b 0x1c9403c83a70c25) (w 0x1cd401280271566 0x1d4400e873d1146 0x24c2e58a108127 0x1a5c2f987510e72)) (q (w 0x1d42049c6990c5e 0x2bb439640a18b96 0x28409280df158e 0x24c39488c10e4a) (w 0x11840148025004e 0x1a6431785d30ea2 0x12aa050cc630127 0x115c22c8bdd0d72))))))) (q (q (q (q (q (q (w 0x2edc51640a39146 0x2c62bd85ab0b52 0x4c4181860d0145 0x228429d856f0ada) (w 0x1d5427c874f19a2 0x24c23984f30162 0x10a43a5874300a2 0xac0508427085a)) (q (w 0x1cf43a884610052 0x66466d4051803a 0x2acc460872d0e52 0x7f41ca848f0e4a) (w 0x228c2b7856d0e6a 0x1ce40148025004e 0x7439e875100a2 0x1461068730803b))) (q (q (w 0x1d4400e85690e5a 0x1b200ec7510ade 0xe5439c890d00f2 0x7f40148025004e) (w 0x12dc0bd406d8ade 0x1c943a5802d0e6a 0x1cc42fb874d062e 0x1cfc00e87470e9e)) (q (w 0x140c05a4093800a 0x743a3842f0126 0x15b2049c0650ade 0x24c3aa856500da) (w 0x1cb403287290332 0x103c10f812480cb 0xe54131849701be 0x1cfc451856d0e6a)))) (q (q (q (w 0x22843a787250562 0x1943a9804300aa 0x1d1c2178029004a 0x1442b781fd003a) (w 0x1e43a440298ade 0x180c3428739074e 0x76c3948205156e 0x1cd40148743092a)) (q (w 0x183439440519146 0x1cfc39c80e900ab 0x1d0c3928051075a 0x17dc45187350052) (w 0x15244d340298e62 0x23dc4938ab101be 0x17bc2f6828703aa 0x9c03c809f030a))) (q (q (w 0xd2400e8747004a 0x1ce4014873d00aa 0x61403c8054803b 0x1cc400e8743051a) (w 0xe641a48025004e 0x172c014873d0e72 0x1460458370803b 0x15600e8aa90e69)) (q (w 0x1cfc306806f0e51 0x27a032c7310cb2 0x1ce410280790736 0xe7405487250e52) (w 0x9c2f6873100ca 0x1cd4014873d004a 0xe5c028401d803a 0x15439f87390692))))) (q (q (q (q (w 0xa439e801d11ee 0x763a880270056 0x96139815f19f1 0x9e019801d10b9) (w 0x8fa014c3dd0ff1 0xa043dc402b8852 0x1463e087bf0f06 0x201469b83d3089d)) (q (w 0x253202acac5105e 0x175a032c01d0066 0xcc2ee406d8066 0x74019885a80df) (w 0x24e00e85ba8117 0x2050c01d0b7d 0x744354001803a 0x7453e40a38066))) (q (q (w 0x7419540a98066 0x7401984fc8163 0x12e00e804a816b 0x2592071c01d12c1) (w 0x3112074c01d0066 0xf3a078c01d0066 0xa0a079c01d0066 0x252a07bc033003a)) (q (w 0x10200ec033003a 0x16cc3cc40338066 0xd9464440418f2a 0x15344f680ff0372) (w 0x1a4c23784730a96 0x166c36b86290cd2 0x106c3c340fb81fe 0x1e2c02087910f2a)))) (q (q (q (w 0x4762e38026820b 0x1764337854d113d 0x20c1d082030d12 0xa7a091c29d01fe) (w 0x123c5124129848e 0x1e843c08b2907c6 0x15342a781990f4a 0x1e9408687a08263)) (q (w 0x20ac021882e821b 0x48e24781228283 0x205427c85b301f5 0x219207dc80d1022) (w 0x52c07941458dae 0x19743028125024e 0x51407f80350406 0x52e1f189ec828b))) (q (q (w 0x2a0a0a7c86f0ff9 0x160c1de84c9098e 0x19c43628d6d137e 0x58e05c866682bf) (w 0x160a0b2c01d0779 0x2d2422e4167867a 0x1f720b9c4310af6 0x20320bdc7cf092e)) (q (w 0x1f620c1c7e7091e 0x1e7c3c2848f0006 0x122441a41858f9e 0x124c35e41878f2a) (w 0x5ec3c24187830e 0x63e07e8a8e82f7 0xfd459d8bed0b59 0x67e4b187c08327)))))) (q (q (q (q (q (w 0x20320d2c3dd1021 0x23c5c341b187ba 0x13e415b8a26811f 0x8c42641b389e6) (w 0x10c54e402396fa 0x23e124808e8377 0x720e0c20f15f1 0xa7412f413d827a)) (q (w 0xe0c0bb81f8838b 0x119c15b8d35145a 0x14021824f123e 0x45c4e041778aee) (w 0x45e218857b11ce 0xa3c3268971199d 0x84c09a813902d2 0x246048803901de))) (q (q (w 0xf32077ca0701f1 0x9741eb40f98b6a 0x99c18a41358b22 0x12b45a6856f1a4e) (w 0x154c12882531676 0xa4584892a8273 0x15bc3d381fd0452 0x77c1a7819d0c1a)) (q (w 0x2cd2014c82d07ba 0x15ba09ccb630272 0x2024201860d00e6 0xa603d882d0052) (w 0x1ce40e83dd101d 0x5a63c683dd0f15 0x11620d8c1b11035 0x207a0e4c43102fa)))) (q (q (q (w 0x2d5c59b41a5834a 0x9f425381590962 0x14345c288c50bc2 0x28320acc4310af6) (w 0x72e03d83db022a 0x288458b8b930e31 0x6c4216860d03be 0x289c2be81391612)) (q (w 0x72c039802907b6 0x17dc12a413980f6 0x283c09c41d183be 0x78e306807a8273) (w 0x2884114819b129d 0x26fc364861d03c6 0x17dc5848a1d02d2 0x72c039807b0052))) (q (q (w 0x12b2014c139034a 0x15b446385af0702 0x4bc0c841398a06 0x245423e8069198a) (w 0xfc41c0838480d3 0x1a42a985a913ea 0x140c2b7856d0272 0x2a4431f4069800a)) (q (w 0x3532097c2791352 0xaac153830502de 0x14342bd847d08f6 0xdec48d416f886e) (w 0x13cc48480948323 0x17ac078835a812b 0x10a445f40f18cce 0x177c1dc81508397))))) (q (q (q (q (w 0xd2c05941518d36 0x253c55987848167 0x4f425041e39282 0x1a0c34d813d893e) (w 0x1eb405d8cab03ce 0x7b622181e78de2 0x229c3c984b513a5 0x6342b181ed0336)) (q (w 0x110c491834b1756 0x2f401b8a271142 0x7b62fb80050086 0x17dc3c389490301) (w 0x1fc43d087ef0336 0xd2c02180bd03da 0x28d41ea87ba83db 0x7ce0028a270aca))) (q (q (w 0x20040c085f70f11 0x7cc05e87ff0086 0x16f40a885a28303 0x854623844d0d06) (w 0xeb41ea85711816 0x10ac0f981810afa 0x1f9432884910336 0x7b440087a30ffe)) (q (w 0x10c05e8037144e 0x1b720a8c443000a 0x20443c580e5149e 0x18340a84181901e) (w 0x7b60ef8a9682a3 0x23a0fac5f700a5 0x1ef43c5880d01d6 0x23e3d2880f1022)))) (q (q (q (w 0x19a40dc839b0dd1 0x289c1f185f70c52 0x2b243e141f9800a 0x2eba0fdc7c50f72) (w 0x1b5c34981f901d6 0x223c0fd82490b46 0x154c0fa808f07c6 0xdc51385f702aa)) (q (w 0x143798043017a 0x202c06287c0811f 0x2c5c04787a90fd6 0x18340028a2703da) (w 0x10945548a9702a2 0x2ca047c8a10afa 0x1ee43dd84910856 0x1f1c3e2879d0f82))) (q (q (w 0x2f60dd84248167 0x3160f781c101dd 0x3ca077c5691961 0x1c7c0de40f3836e) (w 0x8cc049865482a3 0x5be01f816e82ab 0x1e745658667130d 0x1f448041b78f4a)) (q (w 0xa451385b50796 0x5d20ddc8a314ee 0x228c0e841bd85a6 0x29dc51385b500fa) (w 0x35418241bb8376 0x80c072830c8383 0x1c2c4d1803283a3 0x15943db40338fd6)))))))) (q (q (q (q (q (w 0x54c37c80b083f3 0x19e43648aeb0b0e 0xe8c3a085eb0cba 0xf2c1ef87d70f9e) (w 0x6ec53b8a270b6a 0xdc4dc81668163 0x9144d1814683f7 0x1b24366865d0cfe)) (q (w 0x289c1ef85b50796 0x1ac446180208413 0xf2c2c38aeb02a6 0x2d432c40218b6a) (w 0x12641048021048a 0x15fc1e580c903f6 0x118451383df0b6a 0x44c06a84aa8043))) (q (q (w 0x76429c832514f6 0x59c25985f709fe 0x1f0205ac5b515d6 0x16f44b987b90e82) (w 0x2d436486c30cba 0x6ec2da83cb0042 0x29dc51383df0162 0xf7c2da89728043)) (q (w 0x1fb2058ca77144e 0x54c01987410056 0x161c1de82f30932 0x19c433f8aeb02ce) (w 0x1b5436d865d0d8a 0x16d41e580b10dae 0x29dc51383df0696 0x132c26680a28057)))) (q (q (q (w 0x1ee43e087c313ba 0xf2c010802b0dea 0x6ec53b8a270b6a 0x25cc37a80a08043) (w 0x289c1ef85b50116 0x86c308402b94ee 0x110c00c80990936 0xd2c33885b50b0e)) (q (w 0xf2c51386c507be 0xea41ab40338a46 0x6ec53b83cb0066 0x197436a834b0042) (w 0x1fc2019c02b0dae 0xd7c1d1801502be 0x16d42bf83cb06ae 0x289c1ef834b0376))) (q (q (w 0x1b5c32e86d514ee 0x22e5de80330056 0x20d404c82c50a31 0xe8c4d182bf11da) (w 0x6438f863d0522 0x110c5de80330116 0x19fc36b86930042 0x16d42c381530db6)) (q (w 0xd2c33883bd05e6 0x1b543628aeb07be 0x29dc1e58a270056 0x10bc1b48acc8067) (w 0xf2c1a5802b0066 0x8453b8a270b6a 0x88c2b0826e8043 0xae4d1867b0cba))))) (q (q (q (w 0x15ca019c0790f41 0x7b4010408b8766 0xc60f780308043 0x1f3a04cccdd0fb9) (w 0xf2c3ee87d7021e 0x2c617a80e28143 0xd5c17a89a301c5 0x1b3432e867f0bd2)) (q (w 0xf2c2dc89670d92 0x41c3e940b58696 0xe542bf82408193 0x82c2b681fd03be) (w 0xaec51e41078ade 0x44e3a0878e821f 0x271406a82b31935 0x11f45c08ae71742))) (q (q (w 0x35621b8d3b08f6 0xb6206bc0d71701 0x6fc36582450cc2 0x54e19e892302ce) (w 0xf2c21b842f006e 0x57e2bf812d14ee 0x15fc09683cb02a5 0x5ec11e87da82a7)) (q (w 0x1a401b8a770f9e 0x1f720ddc0211146 0x6fe01088a300d2 0x14340ac838108f5) (w 0x1a40af81bf0376 0x5662b680211146 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3350532),(1,1121528813870424245),(2,17114800353),(3,1121528813870391477),(4,100066498166935),(5,1139547610292084905),(6,229264885522485),(7,626473221321220069921462345781),(8,139103993372840),(9,396347557091360773),(11,8855193830495250989109),(13,9372067517708432384168),(14,58828905611268),(15,103371570256218790331973717),(16,1144051209583173717),(17,69521167601592367714730146),(18,72544293802866783334760608),(19,4),(20,1121519466879885407),(21,2564890620742009190200671051135186888406220873),(22,1121528264315822191),(23,628949711139082009940329488479),(24,1121523315238166697),(25,900818887225442325),(27,136905305702511),(28,1638537),(29,8449514112650518634665),(30,1148557009174192354),(31,1148554809949610153),(32,9298239969427817750568),(33,16980582641),(35,114857251049329197958799473),(36,1711436583045472316),(37,7516594220),(38,529893349580519764382408441908),(39,1121528264315101295),(40,4624944047223187059261534716469302),(41,571997517491910826124000002216),(42,7221161811410367566115945218613284),(43,75566571647588936009195685),(44,3948058147019161264183),(45,9187518997881305866403),(46,5111697116492189617963274884137013),(47,623994322728525919882964762709),(48,4868357730334662672073527149363250),(49,14093889002893308837949),(50,104576031423286145467113476),(51,16711589942),(52,77078208564475835463565504),(53,5152348603290967173475381256396885),(54,213310356422660),(55,222656205258756),(56,100067571908759),(57,1053965472469172319),(58,554661821772460009598541774903),(61,123159665180767),(62,2039989),(63,1126026914798411939),(64,9187537021628684099753),(66,1720445434923434071),(67,15033958493),(68,1121514518876848308),(69,1121519466880499896),(70,8523413684433464918178),(71,16711950460),(72,75264487739600325427241129),(73,3186692),(74,9187559539624807202927),(76,594281948396992377096965464149),(77,841874490648341817445862514741),(78,316950433158339380140825002057),(80,594280135008262956803947241557),(81,5100634116),(82,1884262),(84,11363536653766646636548),(85,7084360427768235237417),(86,126039150807004854073573426),(87,569517102982186729793552793662),(88,7139725123362169628682583965999108),(89,594281949430046105362968182838),(90,309519165665534897587684548668),(91,579413973466484004255332712503),(92,27985420341),(93,1053967669210669108),(94,16711123056),(95,9187546031027096690817),(96,11363951022868737458229),(97,136902083944500),(98,75264155693694052373700744),(99,4868308198225538514998122628448338),(100,126458200064119),(101,9187559512132386021501),(102,136904633737335),(104,139103993372873),(105,9371954894728305049718),(106,5172633490890575925482650556874920),(107,75566387085551713064911015),(108,8486524692189158899862),(109,15034024025),(110,1148555359906685087),(113,450401749011308548),(115,4746653364354816442009974479700006),(116,454910296239472644),(117,100066832883765),(119,2089338280872598561426593607508018),(120,1544785255629234258),(121,500952138893900225576134149504183344373764),(122,1121499673590669460),(123,812120100978826261328308805636),(124,14020097521898190807117),(125,23021327190480883109568222579761627040480263331881),(128,569521334222501330099125264466),(129,1535797850066878517),(130,623994323835474690488730116136),(131,16711606397),(132,841870561860842987004633981010),(133,4746529556447687467993549469286450),(134,103371053684333232169738292),(135,136904231796809),(136,562998337637621801),(137,841868141684319529307866734632),(138,140203504943297),(139,140203505017061),(140,68916667789287506423234658),(141,4868357730336286048649690124795957),(142,169328549208114),(143,76171182108830290634858568),(144,316951037621258196853824593973),(145,35667112099768997278834729),(148,57730561759597785763995686),(149,1148557009979555999),(150,131954281291901),(151,75264487748620720365183157),(152,345765769376034295297701943045271797030963),(153,1148547113099739329),(154,76473782543654718807998652),(155,1135017070146535604),(156,9408961006405741633726),(157,21270183513564692870294125086991900722),(158,13355938164705535475716),(159,5071191731404532763042662936101026),(160,1121521659863236708),(161,139652339597431),(162,174245675893527157533703455701678395039748),(163,1638472),(164,114859537995197537136820269),(165,14362337375),(166,132506923622598),(167,126459138826324),(168,446469076701820562752656920773823425478660),(169,326709956787921680937678053643366244819029),(170,54500619714577705414142690524148072452),(171,126457461932231),(172,5050891988826684063911895372898389),(173,7708157523876733414250440402075733),(174,1572947),(175,41377089719107295900183729812339138645),(176,9335178530961281777844),(177,23019364405),(178,104576031423286145467121668),(179,14020579463684980449372),(180,1008923975550230568),(181,1135017070146519096),(182,8633886966796363055192),(183,9408961003107206635702),(184,140203505017047),(185,9408902456311916609732),(186,8449626707038980866215),(187,77078356174458872432959671),(188,132506923606053),(189,1080973874617974889),(190,9408961004206986936549),(191,15385116041060580737074),(192,39881586487283846103189630794540138516),(193,8486466154184860942377),(194,616566985794260769556380065844),(195,1080990365681262693),(196,77078245430942385722540224),(197,1139548160517734604),(198,68916667825316303441936466),(199,8523260523008840556583),(200,38690312137559852186001430),(201,9408965500658379243678),(202,1531352531200278634),(203,7379508346142130241592),(207,12618599867194643587159),(208,8781690636508180455604),(209,2393579379407613853439817616367636),(210,1080987070233444447),(211,1135039062526140500),(212,107214598996147),(215,1144051209583722625),(216,1035951073959657567),(217,1139515166913585255),(218,626473226597619456475124990132),(219,311736203131346876168002834246196209033268),(220,846820507485345285507501449298),(222,567044850308304653380704600231),(224,619041959399944849307450269859),(225,105565331456057),(226,314469112581547967632357605449),(228,9408961003107139756196),(229,2393596711475411687854442201628713),(230,292183471348527576355487383602),(231,93701122830879208891670566),(232,250093207781356230901661868073),(233,267426182052153898518723575881),(234,3416373),(235,130857387614403),(236,132506923622566),(237,136903694753973),(238,309520677302442777838378213461),(239,16711688375),(240,105565197238329),(241,93096475453613015535362098),(243,72544183280034924836274228),(244,12544240884268099321929),(245,128655746195555),(246,2039991),(248,8523413693779246735528),(249,1121520015226363988),(250,5050891988826757846388990308434100),(251,131950053417085),(252,105565331120247),(259,5132068672287809294932465111531700),(279,292182262422707962826025648196),(282,1121501872546807976),(283,4868357728521347729639425849311285),(284,13020602547),(288,1135012671293947960),(289,72544183280048119781589065),(290,102767550131329534155038805),(305,1031448572905144484),(312,6641584539998219599912),(315,68916151235417446282158199),(316,75264487748622919388438709),(320,32644723813303972547600425),(322,76473782480591128341561539),(325,12544794881998317043765),(327,616566683636723446583991279752),(332,8486312990565642993720),(335,35666927609799265789337638),(336,100067638190121),(337,9187519004480523354313),(344,8523427204579068395688),(347,140204713033918),(350,12544821921194173055058),(359,631421359645206690014715691158),(388,1080987064529313876),(393,42041886280970316519210460366908088501),(403,1031448572905144357),(409,1531271707766587445),(412,77078245457960134524911774),(414,128658162294893),(416,140203907703006),(417,1040449725584162985),(424,105565331554361),(425,38690312209626244464697417),(426,9187518998432269656232),(428,1535792350696718391),(432,102766074229619623637721141),(436,2039897),(453,1540300897455366214),(454,1148555360107946177),(456,72543445248131393947435135),(463,33249408111065068082896946),(468,13422567513),(469,594280135524717769662720368740),(477,186922882998277),(490,1121520016703365303),(491,1139548159712133276),(500,841875397453310374490657144852),(515,309517352424397441532596756553),(525,4722938502151641161801),(530,2064508),(546,69288605738238684148605590989976518706),(548,139103993299137),(563,136903694753975),(598,1148555909863891142),(630,14430134434),(652,13208440772759567261766),(653,3468379745758248099893),(702,1753171),(704,69288626020644056559934385332880556100),(709,3579051187057862262820),(716,319426918142550820120454406217),(734,3383679),(738,3726625148993521754153),(740,125907504636067),(749,1909591119768469554),(751,1860051523867394098),(754,136903694655657),(756,12544348973408136634373),(757,3416405),(763,16711688361),(767,139101912703165),(771,257517220538489261081367986212),(774,16711688373),(776,1896080320886358066),(782,3449141),(788,3449143),(793,3416379),(796,3383643),(805,3481929),(813,39881505392317424999251759853202014293),(814,3449173),(816,3481969),(818,4685887373722404708405),(820,3449175),(824,3416411),(831,3514721),(839,2596428234849711257023324615254089),(841,3449191),(842,3481959),(845,3383659),(853,900825485369057349),(859,1474612),(864,11363757354887600840745),(866,3416445),(872,1711438235534327861),(880,594280134270285107464508178488),(881,8264898020136545337397),(882,1004422027338637506),(889,139652339515511),(894,29319919527919615060926517),(902,1866199586675567109017255218135060),(904,14094177263506701672558),(912,2393539760490099927886007181393942),(913,762639979686937866331388051510),(919,9335083949870005190812),(921,37783101322573159687004233),(934,140203504885953),(940,38386863157014935160414249),(947,1148549303397802068),(951,99135754527527676485861417),(956,1490998),(1033,16913006685),(1055,6166585413867124878205424291315720),(1071,1121520016703365301),(1074,1720445434923434039),(1076,3383607),(1078,34156102471260893316792361),(1080,4543789643959992398631254421553207),(1083,3481957),(1085,1008905279020638229),(1088,1148555359705292983),(1091,38690238409141350639829034),(1094,292182262422707962826025648148),(1096,562998337637646389),(1100,1387177408465379364),(1102,616566985757479875799370072233),(1104,16711950551),(1105,16711868617),(1106,1121496924677259414),(1107,3726625153942532038697),(1108,3514709),(1109,12544222869869589839925),(1114,3547445),(1117,69124237313667704372991300090091462706),(1120,16711590057),(1124,1071983720075550921),(1126,1148555359436914895),(1127,1391677162620862514),(1129,1720445434923245630),(1130,16711606453),(1131,4722929483404359933988),(1132,103669742927474441251602473),(1135,1148555357826056374),(1137,14093889002891899494455),(1140,255922915840005653940270428147788284575817),(1147,3383639),(1149,125357211312227),(1154,828762948695810071),(1161,518628380923031078766592502597803659829318),(1168,1035953272043929705),(1169,1080989268317634665),(1173,27808503967444253914079282),(1176,1121515610670022728),(1178,1148557008704118959),(1192,1531292598688981012),(1197,1531274456680013877),(1199,108205022599515166275854434),(1203,1711438235534270524),(1217,936859236566106183),(1219,1540282755446382647),(1220,12544200349672563974212),(1224,12617996333166656897079),(1225,3615985225196395708471),(1231,2393596711475411674343643319541801),(1233,871548477452536443168008872009),(1235,11363577186163293044772),(1237,9408965499558330638510),(1240,7261734063089551181660026059612198),(1242,292188005373825520915821674546),(1243,1711438235534499885),(1248,140203505017022),(1258,1148557008704299201),(1259,13134568228071808999492),(1261,2596457948433116220129686395174985),(1263,1891580570220855349),(1267,128658297356387),(1268,84),(1269,77078245372386793534046367),(1272,75264487748615769408151592),(1273,1531274456747122756),(1278,139650863120447),(1286,139653010866271),(1290,248),(1293,571997517491910826123865686182),(1294,123159664386132),(1296,1008923976355536948),(1299,2080894),(1302,140202699579566),(1303,1387139475112828969),(1307,123159665246297),(1310,136904231796936),(1312,139103993372896),(1313,15532572889613377093685),(1316,186923486978101),(1320,240188176051530728291399254052),(1326,1080990367292055663),(1339,1835104),(1350,132506923606212),(1352,136901614280841),(1355,192),(1356,103367511432038939215175750),(1358,1966192),(1361,1711438235534270517),(1364,16711950537),(1369,16711606441),(1373,1896133103753543774),(1375,1711438235534458965),(1377,114852675792884724252024917),(1382,7768729923045614214247655920017490),(1394,1139536614974202029),(1396,1387155418501275701),(1401,11437553347727542640678),(1417,12080275508),(1419,12215287859),(1423,76776087785532471916265524),(1424,1715936335791538231),(1426,316950433158339382339982499913),(1453,4722929492202600701972),(1456,8523364145386782736542),(1467,9408979025751919263937),(1470,13020618931),(1473,130857387729062),(1474,1148547113099706558),(1481,126458199982199),(1482,15034138713),(1484,139653413519479),(1487,8855473093253559672903),(1491,9187509976388265722025),(1493,72543961856055645538943088),(1494,7261682063566814223793992525217878),(1501,1080969472343269501),(1502,139653413257335),(1505,136904230772821),(1509,68915892985504563731906708),(1524,105565196886077),(1529,76775644793424633672941652),(1544,76776087785532471916281910),(1546,106663500767381),(1548,7261682063567182870414853592055846),(1554,945858734049574443185530126430),(1555,114856808354493026693783644),(1559,623994323614113751709416030302),(1564,529896371968909803953037475925),(1567,1040455773703495846),(1571,810740298682105893),(1572,125357748158553),(1573,117661166674005),(1575,9224457533572957855919),(1586,1139548159443828917),(1590,123157382692915),(1591,1860051523867394101),(1592,76171182108830291574382678),(1593,846820508518507072122249740361),(1597,114856808327471428929560668),(1599,1035953270701187124),(1603,292188005373825520915821674549),(1606,9371999949412451016790),(1615,9372026978706796634212),(1624,2393579379407761440904856046477362),(1630,1144037459312484436),(1631,9224412494277209637026),(1633,4868342873241540441941711333793842),(1643,292183471533013031491092258866),(1644,139103993372872),(1647,1080990367829262441),(1650,75264118804708954893262984),(1652,102767107283366576170639413),(1661,1540348733191274590),(1674,594280135008154861614112849973),(1684,9298240005718211592301),(1686,69219342002085427152224418),(1695,2292177234909632877348489502539817),(1718,16913268829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11ec37280d51709 0x1a40af856d03ae 0x14342bd81071146 0x5640a940d58042) (w 0x29dc03480d5006e 0x244a06ac0211146 0x16e45618331092e 0x140c23f805f0536)) (q (w 0x33c0cb827109e6 0x15bc69681fd0342 0x15fc21782b104c6 0x228c1d4860d02da) (w 0x3543a68a77020e 0x8040cb40cf8042 0x248c05987330f42 0x41c2bf803700be))) (q (q (w 0x17e19e8a770752 0x12b45b08009059d 0xe3412982510b4e 0x17a004c5030272) (w 0x243a688a30c1a 0x33c010810701aa 0x2ce2bf816a80bf 0x1a4147810706a2)) (q (w 0x17c01085f70072 0xab41a182a2819f 0x33e02f842f019e 0x17dc034812d0141) (w 0x29dc02f80cf1146 0x17dc61c405f8042 0xa40838a770796 0x6da034c8c100be)))) (q (q (q (w 0x6dc081842f1492 0xa40838a770796 0x2e0a067c05f085e 0x30bc281847b037a) (w 0x15b451e80cf0b72 0x41c0108a770afe 0x10bc034805f0052 0x160c55d86c880d3)) (q (w 0x4b421783cb1a52 0x23dc67d40cf8afe 0x33c14383570cb2 0x41c1a58a770796) (w 0xc02f8b950052 0x8408b80690c1a 0x1a602f8a3c8007 0x1e743d280bb1325))) (q (q (w 0x15bc0fe834b1122 0x41c010806902de 0xc02f8b950052 0x17dc67d400380fa) (w 0x196447b8029020e 0x224202fca771492 0x41c02f806981d6 0x31fc4c9405f972a)) (q (w 0x1e743d28b950006 0xa41a5810700be 0x1e0409180e2819f 0xbc406784430bee) (w 0x17ac3388357077a 0x1e944c38c390cce 0x17c3ce87ab0de2 0xd2c53b83cb172a))))) (q (q (q (q (w 0x41c0018b930052 0x33e08387b680bf 0x17dc45183a900d1 0x29dc2b480cf00d3) (w 0x29da06ac05f020e 0x1f6402f810700d2 0x35600180d500d3 0x4da034c00300d1)) (q (w 0x17c083857f1146 0x186402480a8822f 0x10b463781cd0d86 0x4c114827102da) (w 0x3541a583cb0336 0x29dc1d4874d00d2 0x41c02f80eb1146 0x1adc01081170bee))) (q (q (w 0x3fc01a81248093 0x5fc3ed405f891e 0x1a62b4819d0c06 0x1a43c2805f0f9d) (w 0x73202fc1c30696 0x37c22d828703d6 0x33c0ce856900be 0x41c1a58a770796)) (q (w 0x1243068bc31182 0x6144d8829e80bf 0x1e142ed80ff0d2a 0x154c3db819d0ad2) (w 0x6ac1a5805f084e 0x2304083860d0386 0x18343ec80210092 0x1fb202fc0490006)))) (q (q (q (w 0x1a641387910502 0x79404b804b024d 0x15a40ce80ff0406 0x12c08987868097) (w 0x189c2c4835b0456 0x2b436486590c02 0x1a42b486110bbe 0x279c19e8051033a)) (q (w 0x29dc1e5805f1242 0x148c00181070696 0x12e0248bc31182 0x15a407f88fb053d) (w 0x33c3c287d90696 0x28b42d58247189e 0x1d341a085010386 0xc083804b0af6))) (q (q (w 0x28f401080491182 0x264c21687d88097 0x1463e987b70fb6 0x15ec46f80dd0671) (w 0xd2c02883410a02 0x18345ca8003020e 0x8402588a30052 0x260c54c404b8092)) (q (w 0x2e5420487d30652 0x1e3c46c819e80bf 0x1f02034c19d0276 0x774413409783ba) (w 0x122034c09700d2 0x1a3c3e740978c1a 0x2a743e987d90796 0x29dc001804b0052)))))) (q (q (q (q (q (w 0x15c0e440ad812e 0x1442bd817d0862 0x2a745c9834b00d2 0x41c001804b0052) (w 0x2b404b8a770042 0x89405a4051972a 0xa454e84430076 0x2e540568a770096)) (q (w 0x1f5a02bc0490426 0x2e4c028805703ba 0x41c001804b153a 0x1f4c5ca809714ee) (w 0x29dc54e85b9012e 0xb8c0b940518096 0x31ec1de82870966 0x19c41ab8583184e))) (q (q (w 0x19ec33c865d0d8a 0x1be405140578696 0x29dc19785b9136e 0x19742f4800080d3) (w 0x19444340018d92 0x8ac000865305ce 0xef4364865d0bd2 0xd2c1e586c30c72)) (q (w 0x19741ab85e901d2 0x1961a583cb0d92 0x126417380010ca5 0xef40718065005a) (w 0x197431c85e906ae 0xcbc03486c90d86 0xf2c02b89a30812 0x14402580210696)))) (q (q (q (w 0x1243068a770b72 0xd7a000ca77074a 0x9c00cc019002a 0x15e364865d005b) (w 0x1241d781db152d 0x15c561406580a2 0x29dc1e5834b0b72 0x20cc04b809880af)) (q (w 0x29dc025800300ae 0x3b422c405780ca 0x9d40b940698862 0x27ac038409782ae) (w 0x157c11c80970726 0x5f4218806909da 0xc08380a10af6 0x29dc2dc804b0092))) (q (q (w 0x1d34032800107b6 0x6028802100ae 0x6000804b1539 0x19943db40039552) (w 0x863cf83c70fa6 0x144508ab30de5 0x22840ef81f48093 0x10bc029404b885e)) (q (w 0x78400180b280a3 0x2029c1df1566 0xd4c3d540579142 0x48405240658f42) (w 0x40028a2700ca 0x19654e8003078e 0x1bcc2bf814b01f5 0x14513878b0f7a))))) (q (q (q (q (w 0x192034c0030002 0xda4029800300a2 0x289c2fb802080cb 0x1a2038c001000a) (w 0x1c4028806519be 0x39a032c00300a6 0x60c0a5860702f2 0x1e2c406819901fe)) (q (w 0x289c3d287bd0fce 0x14c0388051000a 0x19603280010006 0x1b1436b806312cd) (w 0xf8c0dc86670cd2 0x1442b6839500ca 0x1451386f300e2 0x14c1a580030002))) (q (q (w 0xeb4010405380ae 0x40028a270ada 0x16f443287228043 0x18e36486c30c3a) (w 0x3f4235847d0201 0x13cc3918af3084e 0x18c30e86290c22 0x1451382770d92)) (q (w 0x18e58b80030002 0x185c2238603107d 0x125403781cd088a 0x132c1468035074e) (w 0x1ea43d087810456 0x1b442c38abf0de2 0x9dc2918b1700c6 0xc0008005144e)))) (q (q (q (w 0x444e83c70696 0x18e02980210006 0x18c15080eb0f01 0x14c0018001113a) (w 0x2743d440638042 0xc3d083a70f5e 0x289c13b80171626 0x40298003000a)) (q (w 0x5e01085f700c6 0x1e41d3810307d1 0x47c58f834b078e 0x14513857f018a) (w 0xe400b80530002 0x290c36440218006 0x11e2bf8d15008e 0xd2c3d489db0f5d))) (q (q (w 0xf541d54063878e 0x18c68a804713b6 0xc0008005144e 0xd2c010801700a6) (w 0x119a010c3a7078e 0x13143e78b5b072a 0x843f880330fd6 0x860298003002e)) (q (w 0x11e146849513ad 0x2afc17c84cd02a1 0x197432586c90ede 0xe9c01a83570cbe) (w 0x1e843c0828d092a 0xc1fe86f10f52 0x4559852300a6 0xf1c1a58021002e))))))) (q (q (q (q (q (q (w 0x6341ea8ce88043 0x2a8c364865d12b6 0x455980530006 0x841e3834b002e) (w 0x3124088878e802f 0xc4fe80ae8043 0x2354306834b1182 0x5c003856d075a)) (q (w 0x1f4a029c001000a 0xf1c56689fd11a6 0x40028a270696 0x1be452e814480c7) (w 0x1e143e787b70fb2 0x2440008005144e 0x19600b800300a6 0x56a034c3a70f9d))) (q (q (w 0x1be00b85eb0d8a 0x192038c8d5002d 0xc029809119be 0x312c0314065802e) (w 0x422031c0710006 0x1b1455f80690966 0x1edc0ce88bb0bd6 0x13b41a583c713fa)) (q (w 0x145138063075a 0x2442e480010386 0xc038806500a6 0xf1c0298c7b002e) (w 0x15fc0f4811e80c7 0xf1c1a5802c80e3 0x18c016c6c90cba 0x1dc02d8bca80c7)))) (q (q (q (w 0x197433483e9003e 0x7e40583491896 0x1b5c4b3821911a5 0x209c2fb801f0d92) (w 0x15fc0028a270836 0x14c41580030fd6 0x5c000885f1016 0x1f9c27c80f2803f)) (q (w 0x18a02dc811101a 0x6e2031c0170c1a 0x1b5c36a866900de 0xc1f180850736) (w 0x289c0298431009e 0x10bc1a58001000a 0x217c5d6409780c6 0x10c4027801700ca))) (q (q (w 0x337c0008005144e 0x18c217800300a6 0x36460a80f4809f 0x5c5d3804f0416) (w 0x10cc21a842f0ab6 0x16c082409980c6 0x642bf8cdf0046 0x24200cc3c70696)) (q (w 0x82c00c405b8bee 0x259c3658661009e 0x19743498099044a 0x10cc21a8005144e) (w 0x16c04b8063085e 0x4001801700a6 0x1bc0118c4a8033 0x16c21984350416))))) (q (q (q (q (w 0x1a44001801700a6 0x1b244b382250132 0x25c031842f0032 0x6430680648033) (w 0x660318017085e 0x71c03b835907d1 0x30442ad8967044a 0xd2c00b8063084e)) (q (w 0xc2bf811f074e 0x2ef451380530032 0x2c82011c001000a 0x30441a58063084e) (w 0x2ef402980190afe 0x31ea027c001000a 0x5c02780230422 0x8e1e3801900a6))) (q (q (w 0x22942b08c9f12bd 0x71c4748c15104e 0x59c112843f087a 0x18c2ad842712ce) (w 0x14c001857f023e 0xd2c0008005144e 0x1a4400b820b078e 0x7c3eb404f80de)) (q (w 0x13c364865d00e2 0xe9c01183c70696 0x64001857f023e 0x40028a2700a6) (w 0xdbc5928b9e803f 0x2e640178c7118e6 0x7c49185e5075a 0xf1c011806f0cce)))) (q (q (q (w 0x289c08f83a70696 0xc2bf8001000a 0x5e00c8053002e 0x10dc19e802d157d) (w 0x5e00c8063002e 0x6603c83a70345 0x1451381f7002d 0xeb43e9401f8002)) (q (w 0x1f5c3ec85750b32 0xc00f889d0f9e 0x40028a27002e 0x664658401f9182) (w 0x1f3c3eb80690fb2 0x8545de87b70f3e 0xd2c1e3801f041e 0x230400080050006))) (q (q (w 0x12414d805c803f 0x2eec3cf83ad029a 0x7c04085f70ada 0x289c00b857f1182) (w 0x181a00fc001000a 0x125407e80ab0a9e 0x1f5c3c281d901ca 0xc5dd879f0f9e)) (q (w 0x40028a27002e 0x340264023803e 0x312c1f1838b0cce 0xa6c1a588a1031a) (w 0x1451384ff08f6 0x10dc00f80030002 0x102006c023041a 0x1fc441587c70b8a)))))) (q (q (q (q (q (w 0x8c106800d0f5e 0x5c2d980030afe 0x7c0008005144e 0xd2c00c400d8ade) (w 0x66c46789a68033 0x643c3820501ca 0x1584010834b0852 0x7c006834b0202)) (q (w 0x40028a270006 0x132c32381548033 0xd4010c1d30b02 0x31fc3c0828d074e) (w 0x6437887a10f52 0xd2c49083fd0202 0x16cc00f800d078e 0x145138003002e))) (q (q (w 0x10a4010400d8002 0xd43ec815d1026 0x1a4003828d092a 0x1f3c37c87d70f0a) (w 0xc2bf83fd1776 0x5c0028a270b66 0x3430680198002 0x1c065400d803e)) (q (w 0x5c0008005144e 0x7c0258240803f 0x15bc2b681fd072a 0xc00680010afe) (w 0xa6444c810c8043 0x196433188f7116a 0xeb414380df13e6 0x115c22c81fd072a)))) (q (q (q (w 0x14513856f0ada 0xc1e384310002 0x3400b8021017e 0xa74143822e8047) (w 0x1f4c3ec8a8d07c6 0x3341e38bbb0f9e 0x340028a270042 0x400b80571896)) (q (w 0x36011860d0006 0xc000801f0095 0x123c0988782803f 0x1eb2010c51902fe) (w 0xa74010402380f2 0x8403c87aa8043 0x1a544a880330046 0x6e4333866b0bd6))) (q (q (w 0x267a010c34b07c6 0x1ef4646842d0306 0x1e94406878b101e 0x18340ef83950042) (w 0x7c066834b0ada 0x1451380030bee 0x1e1200fc00d0002 0x223424780790186)) (q (w 0x204c14e81c507c6 0x861cc83490fb2 0x6640418be90e41 0x15bc0fe8ab30f6e) (w 0x50c01080070f3e 0x1f3c00687db0fa6 0x7c5dd857f0006 0x40028a27002e))))) (q (q (q (q (w 0x2fa40cd81e28047 0xa1c1998663116a 0x8c2178a1b02ea 0x50c01080070f3e) (w 0x1f3c00687db0fa6 0x5c5dd857f0006 0x7c0008005144e 0x2a72003c0011142)) (q (w 0x256c0c6401f913a 0x3419e89df0cba 0x1c0d580030afa 0x101a010c3c700ae) (w 0x1ea43d68781092a 0xc1e3860d0f42 0x15b41ca800d000e 0x230400f40218042))) (q (q (w 0x5c2d980030042 0x1c0008005144e 0x16240d681cc802f 0x1b24062845103f2) (w 0x197c32e87d910ee 0xe40348ce903a6 0x23040ae88130f3e 0x1f6c215833d0afe)) (q (w 0x1c3eb828d001a 0x289c00180170f9e 0x1b0200fc001000a 0x1a3445a857503fa) (w 0x11c34588a90136 0xc3e7833d0f0a 0x1e7c3eb800d0fb6 0x4003801f0032)))) (q (q (q (w 0xe4f48001802e 0x1e17283c50779 0x15dc5bb400d8146 0x24d446689aa802f) (w 0xc41aa40198aee 0x2624143805e803f 0x1b6c32e86690cfe 0x2e542b180850dae)) (q (w 0xa6c04a40218782 0x1e3445387e88047 0xf2016c7a70ff2 0x1f4a017c4370a1a) (w 0x12343c740218042 0x10c0c38141104e 0xcc43e74033884a 0xc047403d8812))) (q (q (w 0x10600087d08007 0x1260218047884a 0x136070864b01ed 0x1f44524858b0cbe) (w 0x1e7c198819b03c2 0x1be43ee87850f9e 0x582027c04919be 0x5c40c440538006)) (q (w 0x16e0018a7680af 0x64202cc0590fb5 0x7f410587790106 0x289c00181af00b6) (w 0x27cc35587d680bb 0xf0401e867b0cba 0x2e5402d83dd0fa2 0xdba02fc3630006)))))))) (q (q (q (q (q (q (q (w 0x158c07880210046 0x15fc1ee83630006 0x8602d83c10086 0xbc46a80590ef1) (w 0x15f41ee8021144e 0x16c1b18003172a 0x84548856e8043 0x2a743e8805f0fae)) (q (w 0xec00d40218086 0x19ec058402380ba 0x22341178669002a 0xefc14d836f0fa2) (w 0x2304632807f011a 0x8ec2b580230aee 0xc4c3978779008a 0x2b942b683b30576))) (q (q (w 0xf740108443085e 0x2e54021857d00b6 0x38a00ac3630006 0x17ac33889f3000e) (w 0x1be43ed80218cce 0x23543bc8059130e 0x2e542be83dd0576 0xd8c02d87d10782)) (q (w 0x540d7857700ae 0xd8c0018a3d0006 0x1f4200ac7d3008e 0x5402d817100d6) (w 0x230412187ce8047 0x10c00182790046 0x10c54e8015008e 0xf43ee4023808e)))) (q (q (q (w 0x1b6c33f87d10782 0x16c1ef83a90b36 0xec2b280668077 0x32fc2bb8a27035e) (w 0x10bc0f8812f0b92 0x10c00180230016 0x4fa011c015008e 0x11f415982390382)) (q (w 0x15e42bf809503ae 0x10c01b84371192 0x11c00a802309e6 0x19fc01e8244802b) (w 0x309436b86db0cba 0xea43e8865b0ac2 0x289c1ef8003035e 0x8e001808700b6))) (q (q (w 0x15ec2b888810765 0x1f3c07787d68077 0x1de40ce803d8fb2 0x16c1e083a911aa) (w 0x11600a89e90696 0x23540238ce50021 0xe60228039002a 0x11646a88c10385)) (q (w 0x15a43eb81cb0f09 0x3fc09481b280af 0x1f5c3c280570852 0xcc3ec85690fba) (w 0x15fc3bc819d1182 0x235402380d10086 0x541a580450072 0x21b43ee40338fa2))))) (q (q (q (q (w 0x2940ae87db0f0a 0x10c46a8779033a 0x23040238033002a 0x1f6a019c79f002b) (w 0x18e401783bd003a 0x24ac32c8a27044e 0x15f41ee828b0722 0x16c0248041084a)) (q (w 0x2e5400a81e10026 0x3200ec19b0006 0x1f6c32c82270c72 0x6bc01788ab1256) (w 0x4c3e983dd003a 0x5402d8ab303c2 0x2e542be80330336 0x1f4402084250006))) (q (q (w 0x335a006c003010e 0x29042b387db085a 0xf043e9819b014a 0x10942be800300b6) (w 0x46200ec7d10002 0x1f6406487d70852 0x345598015003a 0x76451800d8066)) (q (w 0x15dc029803b040d 0x197c198804c8067 0x1f3c3c2817b0b16 0xc0cd80130516) (w 0x540f083a90092 0x1e7c02d83c10696 0x7c0248a9d002a 0x7e00680310fa2)))) (q (q (q (w 0x5400180330045 0x2c107801f0092 0x1f440008425001a 0x16c00f8015009e) (w 0x15dc0da400d803a 0x12400a80030016 0x73a00ec03f008e 0x16f44348711031e)) (q (w 0x289c2b28003035e 0x1b200fc00d0ef2 0x2ba41e48093044e 0x7c32c861906c2) (w 0x1f5c3e886f90f3e 0x109400587dd06a2 0x12402d801d0082 0x228c00a800d0ef2))) (q (q (w 0x7e1588326803b 0x7400a800d0469 0x21c01e401d814a 0xc1d487d102ba) (w 0x3458b877900b6 0x7423088a3002a 0x1f441a580b68047 0x1042128a41153a)) (q (w 0x343bc80490006 0x76011801d002a 0x74011800b008d 0x1f441e086fc8017) (w 0x1f4c3cf877900b6 0x54005800300f6 0x16d43714003801a 0x34c0008cbc8017)))))) (q (q (q (q (q (w 0x53c4c9400d884a 0x1e3200ac57d0fee 0x34c2db89310eb2 0x15b42be8a0d018e) (w 0x2aa42fb860d172a 0x1de451380030086 0x3e4051401d8de6 0x1b5436286330292)) (q (w 0x67465e87f911c6 0x1bfc3fb8a270492 0x43fd8aa90002 0x228c3bc801d084a) (w 0x164c0538024803b 0xa142ff818b07ae 0x156c2ae855716fa 0x15fc0478003041a))) (q (q (w 0x31b42db87ae8047 0x7b400e40258336 0xc62fb8002803b 0x6c021860d0019) (w 0x7b43bc85650062 0xc513801d1552 0x1e8c0b18990801b 0x2e5400080290fee)) (q (w 0x19c451781648037 0x1ffc4c8866703aa 0x1bfc50e87890f46 0x7f45ca85f70fee) (w 0x109400b83bf0ade 0x15f40ef87790036 0x7600180050c1a 0x74007c577001d)))) (q (q (q (w 0x109400b83bf00ea 0x15f40ef87790036 0xa600280030c1a 0x1964070863902c9) (w 0x1e2c4078a4914a2 0xefc2fb80750052 0x1de400d8425002e 0x2e54009801d0afa)) (q (w 0x77c3068b17000a 0x4e001856f03fa 0x1cc00c886d0361 0xc1ed81a502d2) (w 0x261a014c043000a 0x1e9437887ad0042 0xefc00e80290026 0x6c212801701a2))) (q (q (w 0x2e542be8779162e 0x17dc45181df0c1a 0xc00680050886 0x2ec0998c7e8027) (w 0x1e9c1cb8993084e 0x143d28a210f46 0x5e2be80030c1a 0x3c40581d10f15)) (q (w 0x112400a83bf10e2 0x8545ca8017005e 0x183400d84250ade 0x3e00180050afa) (w 0x146c40580790301 0x1fec3b38992802b 0x98415b80150fee 0x8540078135044a))))) (q (q (q (q (w 0x10c2bb856f03fa 0x145ca801b084a 0x15f4001860d033a 0x854014400f802e) (w 0x10941ed856f022a 0x142be801b001e 0x3e001860d033a 0x5e00081a70dc1)) (q (w 0x1092007c8a3001d 0x3c0064017802e 0x7b43bc400d8026 0x2f2006c147001a) (w 0x16dc015400f8002 0x3451383df001e 0xf04000808f0696 0x1644259813c801f))) (q (q (w 0x1964386869b044a 0xaf441980eb00f2 0x23c2a285690e1e 0x15dc00683a30782) (w 0x2c5c3bc8061006e 0x441a5804302ee 0x1094001800f0bee 0x6a413140138002)) (q (w 0x335c06f84270abe 0xf0404480eb14a2 0x18400682bb0aee 0x10c0bb8b170ef2) (w 0x3c2fb80110696 0x4c00084250006 0x198c45a811c8027 0x6c1dd80268037)))) (q (q (q (w 0x1de4030800d0746 0x42128043162e 0xe7c3c9401b8696 0x6c0ff878b0f22) (w 0x1de458b80610026 0x4466f803702ee 0x10c1a582bb0bee 0x4212800f0006)) (q (w 0x279c66b4013801a 0xecc080874d0216 0x77c2b68779162e 0x23c1a5800d0576) (w 0x3c1e080030002 0x2e4a00dc0310026 0x1c3200ec00303be 0x15a43d580790402))) (q (q (w 0x5dc09a8779044a 0x6c2a4801d0e9a 0x10c047834b0026 0x341d183c10006) (w 0x4212800f0aee 0x42128043153a 0x5dc2fb8236801f 0x109440d80430e9a)) (q (w 0x4e000808f0006 0x27c01189051831 0x5fc2f6829b0d22 0x8342168c6f136a) (w 0x46c40e8035040a 0x20642fb80110f1a 0x4c51385610346 0xd2c15d80db10f6))))))) (q (q (q (q (q (w 0x122c63687a70006 0x10c007881f1036 0x34000808f084a 0x20641df8cb08023) (w 0x321c40e8a410892 0x28dc4048567053a 0x206c636848b0022 0x10c007881f0f4e)) (q (w 0x41a58425011e 0x27a400682bb0006 0x1de42b2800a801f 0x15bc001820d042a) (w 0x43d18a270ff2 0x46021800b884a 0x21dc0ec80550ffd 0x1254092861f01fa))) (q (q (w 0xaec3fd8c470182 0x1e8c10280b90c06 0x340188789006a 0x10c2128001001e) (w 0x3415d80030096 0x240084013801e 0xc2b681df0766 0x4c007800d0576)) (q (w 0x1ffc69f87f68013 0x463d187fb0f12 0x275400682bb0115 0x64a009c003001e) (w 0x270409580d7187e 0x7b42fb84370a1a 0xc007801913aa 0x540f3401b8aee)))) (q (q (q (w 0xdc09a8011044a 0x4c0fe8bab0036 0x15dc2be805107b6 0x3415d89d50032) (w 0x3c00185f70012 0x460f68b170ef2 0x235c217801f00a1 0x69c3c481ff002e)) (q (w 0x10946b680010f46 0x17dc0f687790022 0x3c00682bb0006 0x77c3bc40118012) (w 0x4400540138aca 0x56087800c8017 0x330c2db802d1031 0x2a43d340178696))) (q (q (w 0x2a740ca80070b6e 0x197430e86710776 0x36c2d186d70daa 0x336401b834b13e2) (w 0x1594124856f03fa 0xc2400b81df0ef2 0x2c2fb8015004a 0x240088a270006)) (q (w 0x1e007800d0576 0x289c00383df14ed 0x4c06940078022 0x4451385f7000e) (w 0x7cc00140078006 0x2e003808f0002 0x16cc00185f717e5 0x1451380091002))))) (q (w 0x2c003808f0002 0xa1500fa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h13 h17 h23 h29 h32 h33 h39 h45 h58 h60 h106 h116 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R Z4119 u106 106),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,(R u12 Z1378 12),Z2439,Z3508⟩,⟨Z474,(R u65 Z1682 65),(R (R Z2645 u116 116) u123 123),Z3763⟩,⟨(R (R Z921 u17 17) u23 23),(R u70 Z1938 70),Z2834,(R Z3918 u106 106)⟩,⟨(R (R Z1184 u23 23) u32 32),Z2201,Z3172,Z4032⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4144 u60 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u29 (R u13 Z1445 13) 29),(R Z2485 u128 128),Z3569⟩,⟨(R u12 Z552 12),(R (R Z1769 u33 33) u39 39),(R Z2722 u61 61),Z3824⟩,⟨Z958,(R u71 Z2002 71),Z2858,Z3940⟩,⟨(R u121 Z1251 121),(R u12 Z2232 12),(R Z3235 u61 61),Z4051⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z4160,(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,(R Z1530 u93 93),Z2537,Z3645⟩,⟨Z769,Z1802,Z2761,Z3868⟩,⟨(R (R Z1051 u69 69) u93 93),Z2059,(R (R Z2910 u116 116) u128 128),Z3964⟩,⟨Z1307,(R u45 Z2330 45),Z3320,Z4070⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1614,Z2594,Z3713⟩,⟨Z856,(R Z1851 u116 116),Z2791,Z3896⟩,⟨(R u70 Z1100 70),(R Z2143 u58 58),(R u57 Z3010 57),(R Z3989 u32 32)⟩,⟨Z1344,Z2388,Z3382,(R Z4100 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1403,Z2456,Z3514⟩,⟨Z513,Z1704,Z2651,Z3780⟩,⟨Z933,(R u70 Z1946 70),Z2840,Z3924⟩,⟨Z1198,Z2214,(R (R Z3183 u58 58) u61 61),(R Z4037 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u29 Z1488 29),(R u57 Z2490 57),Z3575⟩,⟨(R u70 Z676 70),Z1777,Z2748,Z3829⟩,⟨Z977,Z2011,Z2881,Z3947⟩,⟨(R Z1263 u93 93),(R u12 Z2241 12),(R (R Z3258 u123 123) u128 128),Z4056⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4164,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u29 Z1547 29),Z2551,Z3654⟩,⟨(R Z787 u76 76),Z1822,Z2768,Z3876⟩,⟨(R u6 Z1067 6),(R u57 Z2067 57),(R u57 Z2922 57),Z3968⟩,⟨(R Z1319 u122 122),Z2340,Z3328,(R Z4074 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1624,Z2606,Z3719⟩,⟨(R Z866 u17 17),(R (R Z1900 u69 69) u109 109),Z2796,Z3900⟩,⟨(R u71 Z1142 71),Z2183,(R u57 Z3014 57),Z3995⟩,⟨Z1348,Z2415,Z3390,Z4105⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,Z1414,Z2461,Z3534⟩,⟨(R Z522 u76 76),(R Z1716 u33 33),Z2659,Z3786⟩,⟨Z942,(R u70 Z1951 70),Z2846,Z3928⟩,⟨Z1212,(R Z2221 u123 123),(R (R Z3206 u122 122) u128 128),Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4152,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1519,(R u121 Z2519 121),Z3589⟩,⟨(R u71 Z720 71),Z1786,Z2752,Z3835⟩,⟨Z988,Z2028,Z2885,(R Z3953 u32 32)⟩,⟨(R Z1291 u58 58),Z2266,(R Z3263 u123 123),(R Z4060 u60 60)⟩⟩,⟨⟨(R u71 Z310 71),Z1569,(R Z2566 u58 58),Z3665⟩,⟨(R u65 Z824 65),Z1826,Z2780,Z3880⟩,⟨(R u6 Z1074 6),(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z3973 u60 60)⟩,⟨Z1328,Z2369,Z3337,(R (R Z4091 u32 32) u106 106)⟩⟩,⟨⟨(R u65 Z408 65),(R Z1638 u128 128),Z2618,Z3733⟩,⟨Z889,(R u6 Z1912 6),Z2804,Z3907⟩,⟨(R u71 Z1150 71),Z2192,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4001⟩,⟨Z1356,Z2427,Z3434,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4140,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u29 (R u13 Z1431 13) 29),Z2472,Z3563⟩,⟨(R u12 Z533 12),(R Z1744 u106 106),Z2700,Z3792⟩,⟨Z949,(R u71 Z1994 71),Z2853,(R Z3933 u60 60)⟩,⟨(R u57 Z1220 57),Z2225,Z3219,Z4046⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4156,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1525,(R u121 Z2528 121),Z3620⟩,⟨(R u71 Z732 71),Z1798,Z2756,Z3841⟩,⟨(R Z1003 u116 116),Z2043,(R (R Z2906 u116 116) u128 128),(R Z3957 u106 106)⟩,⟨(R Z1295 u58 58),(R u45 Z2287 45),Z3278,Z4065⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1581 u93 93),(R (R Z2589 u116 116) u122 122),Z3707⟩,⟨(R u65 Z834 65),Z1840,Z2786,Z3884⟩,⟨(R u70 Z1093 70),Z2139,(R u121 Z2942 121),Z3982⟩,⟨Z1334,(R (R Z2378 u106 106) u109 109),Z3373,(R Z4096 u32 32)⟩⟩,⟨⟨(R u12 Z437 12),(R u65 Z1675 65),Z2639,Z3759⟩,⟨Z896,(R u6 Z1921 6),Z2811,(R Z3913 u32 32)⟩,⟨(R u71 Z1156 71),Z2196,(R u121 Z3136 121),Z4008⟩,⟨(R Z1373 u123 123),(R Z2432 u109 109),Z3470,(R Z4115 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4120 u60 60) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u12 Z1383 12),Z2441,Z3509⟩,⟨(R u12 Z484 12),(R u65 Z1684 65),(R Z2646 u123 123),Z3775⟩,⟨(R (R Z924 u17 17) u23 23),(R u70 Z1940 70),Z2837,Z3919⟩,⟨(R (R Z1187 u23 23) u32 32),Z2203,(R (R Z3179 u58 58) u61 61),Z4033⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,(R (R u29 Z1450 29) u61 61),(R Z2486 u128 128),Z3570⟩,⟨(R u12 Z553 12),(R (R Z1772 u33 33) u39 39),Z2729,Z3826⟩,⟨Z972,(R u71 Z2003 71),Z2859,Z3941⟩,⟨(R u121 Z1252 121),Z2234,(R Z3237 u61 61),(R Z4052 u106 106)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4161,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1531 u93 93),Z2541,Z3651⟩,⟨Z775,Z1803,Z2762,Z3873⟩,⟨(R (R Z1054 u69 69) u93 93),Z2060,(R (R Z2911 u116 116) u128 128),Z3965⟩,⟨Z1309,(R u45 Z2332 45),Z3321,Z4071⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1615,Z2598,Z3715⟩,⟨Z858,Z1852,Z2792,Z3897⟩,⟨(R u70 Z1102 70),Z2170,(R u57 Z3011 57),Z3991⟩,⟨Z1345,(R u45 Z2394 45),Z3384,(R Z4101 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1405,Z2457,Z3515⟩,⟨Z516,Z1705,Z2653,Z3782⟩,⟨Z935,(R u70 Z1947 70),Z2841,Z3925⟩,⟨Z1204,(R Z2217 u123 123),Z3193,Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4149,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u29 Z1490 29),(R u57 Z2493 57),Z3577⟩,⟨(R u70 Z677 70),Z1778,Z2749,Z3830⟩,⟨Z978,Z2022,Z2882,Z3948⟩,⟨Z1269,Z2254,(R (R Z3259 u123 123) u128 128),Z4057⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R Z4165 u60 60),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,Z1565,(R Z2562 u58 58),Z3656⟩,⟨(R Z790 u76 76),Z1823,Z2770,Z3877⟩,⟨(R u6 Z1069 6),(R u57 (R u45 Z2070 45) 57),(R u57 Z2926 57),Z3969⟩,⟨(R Z1320 u122 122),Z2341,Z3331,Z4075⟩⟩,⟨⟨(R u65 Z396 65),(R Z1635 u128 128),Z2607,Z3721⟩,⟨Z875,(R (R Z1903 u69 69) u109 109),Z2797,Z3901⟩,⟨(R u71 Z1144 71),Z2185,(R u57 Z3015 57),Z3996⟩,⟨Z1350,Z2416,Z3425,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4129 u60 60),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1416,Z2462,Z3545⟩,⟨(R Z524 u76 76),Z1722,Z2660,Z3787⟩,⟨Z945,(R u71 Z1988 71),Z2847,Z3929⟩,⟨Z1213,(R Z2222 u123 123),(R (R Z3207 u122 122) u128 128),Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4153,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1520,(R u121 Z2522 121),Z3591⟩,⟨(R u71 Z721 71),Z1789,Z2753,Z3837⟩,⟨Z994,(R Z2033 u39 39),Z2888,(R Z3954 u32 32)⟩,⟨(R Z1292 u58 58),(R (R Z2271 u76 76) u106 106),Z3266,Z4061⟩⟩,⟨⟨(R u71 Z311 71),Z1570,(R Z2567 u58 58),Z3670⟩,⟨(R u65 Z826 65),Z1827,Z2781,Z3881⟩,⟨(R u6 Z1077 6),(R (R Z2112 u106 106) u109 109),(R u121 Z2939 121),Z3975⟩,⟨Z1330,Z2371,Z3339,(R Z4092 u32 32)⟩⟩,⟨⟨(R u65 Z409 65),(R Z1639 u128 128),Z2619,Z3735⟩,⟨Z892,(R u6 Z1915 6),Z2806,Z3908⟩,⟨(R u71 Z1152 71),Z2193,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4003⟩,⟨(R Z1370 u123 123),(R Z2429 u109 109),Z3437,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4141,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u29 (R u13 Z1434 13) 29),Z2479,Z3564⟩,⟨(R u12 Z534 12),Z1746,Z2706,Z3801⟩,⟨Z950,(R u71 Z1997 71),Z2854,Z3935⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u12 Z2227 12),(R Z3232 u61 61),Z4047⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4157,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1526,(R u121 Z2529 121),Z3632⟩,⟨(R Z735 u77 77),Z1799,Z2757,Z3854⟩,⟨Z1004,Z2045,(R (R Z2907 u116 116) u128 128),(R Z3958 u106 106)⟩,⟨Z1296,(R u45 (R u13 Z2289 13) 45),Z3317,(R Z4066 u106 106)⟩⟩,⟨⟨Z315,(R Z1582 u93 93),(R (R Z2591 u116 116) u122 122),Z3708⟩,⟨(R u65 Z835 65),(R Z1848 u116 116),Z2787,Z3885⟩,⟨(R u70 Z1095 70),(R Z2140 u58 58),(R u121 Z2943 121),Z3983⟩,⟨Z1336,Z2382,Z3375,(R Z4097 u32 32)⟩⟩,⟨⟨Z453,(R u65 Z1676 65),(R (R Z2641 u116 116) u123 123),Z3760⟩,⟨Z897,(R u6 Z1923 6),Z2817,Z3915⟩,⟨Z1158,Z2197,(R u121 Z3142 121),(R Z4009 u60 60)⟩,⟨(R Z1374 u123 123),(R Z2434 u109 109),Z3489,(R Z4116 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4121 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u12 Z1389 12),Z2445,Z3510⟩,⟨(R (R Z500 u9 9) u15 15),Z1687,Z2648,Z3776⟩,⟨Z928,(R u70 Z1941 70),Z2838,Z3920⟩,⟨Z1194,Z2205,(R (R Z3180 u58 58) u61 61),(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4146,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1481,(R Z2487 u128 128),Z3572⟩,⟨(R u70 Z673 70),Z1774,Z2730,Z3827⟩,⟨Z975,(R u71 Z2004 71),Z2862,Z3945⟩,⟨(R u121 Z1257 121),(R u12 Z2236 12),Z3251,Z4053⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4162 u60 60),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1532 u93 93),Z2547,Z3652⟩,⟨Z781,Z1811,Z2764,Z3874⟩,⟨(R (R Z1055 u69 69) u93 93),Z2061,(R u57 Z2920 57),Z3966⟩,⟨(R Z1317 u122 122),(R u45 Z2334 45),Z3322,Z4072⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1616,Z2603,Z3716⟩,⟨Z860,(R u45 Z1860 45),Z2793,Z3898⟩,⟨(R u70 Z1103 70),Z2179,(R u57 Z3012 57),(R Z3993 u106 106)⟩,⟨Z1346,Z2413,Z3385,(R Z4102 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4126,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1408,Z2458,Z3519⟩,⟨Z519,Z1707,Z2654,Z3783⟩,⟨Z937,(R u70 Z1949 70),Z2843,Z3926⟩,⟨Z1207,(R Z2219 u123 123),Z3204,Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4150 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1499,(R u57 Z2499 57),Z3578⟩,⟨(R u70 Z679 70),Z1780,Z2750,Z3831⟩,⟨Z979,Z2023,Z2883,Z3949⟩,⟨Z1274,Z2255,(R (R Z3260 u123 123) u128 128),Z4058⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4166 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1566,(R Z2563 u58 58),Z3658⟩,⟨(R Z791 u76 76),Z1824,Z2771,Z3878⟩,⟨(R u6 Z1071 6),(R u57 (R u45 Z2076 45) 57),(R u57 Z2927 57),Z3970⟩,⟨(R Z1321 u122 122),Z2343,Z3333,Z4076⟩⟩,⟨⟨(R u65 Z402 65),(R Z1636 u128 128),Z2615,Z3722⟩,⟨Z880,Z1905,Z2802,Z3905⟩,⟨(R u71 Z1146 71),Z2188,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z3999⟩,⟨Z1353,Z2418,Z3432,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4130,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1419,Z2466,Z3546⟩,⟨(R u12 Z528 12),Z1731,Z2663,Z3789⟩,⟨Z947,(R u71 Z1991 71),Z2849,Z3931⟩,⟨Z1215,Z2223,(R (R Z3210 u122 122) u128 128),Z4044⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4154,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1522,(R u121 Z2523 121),Z3593⟩,⟨(R u71 Z729 71),Z1794,Z2754,Z3839⟩,⟨(R Z1001 u116 116),(R Z2035 u39 39),Z2889,Z3955⟩,⟨(R Z1293 u58 58),(R u45 (R u13 Z2280 13) 45),Z3267,Z4062⟩⟩,⟨⟨(R u71 Z312 71),Z1578,Z2586,Z3689⟩,⟨(R u65 Z830 65),Z1830,Z2784,Z3882⟩,⟨Z1079,Z2126,(R u121 Z2940 121),Z3977⟩,⟨Z1332,(R (R Z2376 u106 106) u109 109),Z3341,(R Z4094 u32 32)⟩⟩,⟨⟨(R Z417 u77 77),(R u65 Z1670 65),Z2620,Z3756⟩,⟨Z894,(R u6 Z1918 6),Z2807,Z3909⟩,⟨(R u71 Z1153 71),Z2194,(R (R (R Z3103 u116 116) u123 123) u128 128),Z4005⟩,⟨(R Z1371 u123 123),(R Z2430 u109 109),Z3439,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4142,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u29 (R u13 Z1436 13) 29),(R Z2482 u128 128),Z3566⟩,⟨(R u12 Z550 12),Z1754,Z2712,Z3803⟩,⟨Z951,(R u71 Z1999 71),Z2855,Z3937⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2228,(R Z3233 u61 61),Z4048⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4158,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1528 u93 93),(R u121 Z2531 121),Z3641⟩,⟨Z739,Z1800,Z2758,Z3861⟩,⟨(R u29 Z1013 29),Z2051,(R Z2908 u116 116),Z3959⟩,⟨Z1297,(R (R u45 Z2297 45) u61 61),Z3318,Z4067⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1583 u93 93),(R Z2592 u122 122),Z3710⟩,⟨Z840,(R Z1849 u116 116),Z2788,Z3886⟩,⟨(R u70 Z1097 70),(R Z2141 u58 58),(R u121 Z2944 121),Z3985⟩,⟨Z1339,(R u45 Z2383 45),Z3378,(R Z4098 u32 32)⟩⟩,⟨⟨(R (R Z469 u76 76) u106 106),(R u65 Z1679 65),(R (R Z2642 u116 116) u123 123),Z3761⟩,⟨Z898,(R u6 Z1924 6),(R (R Z2829 u23 23) u39 39),Z3916⟩,⟨Z1163,Z2198,(R (R Z3155 u93 93) u109 109),Z4011⟩,⟨Z1375,Z2435,Z3500,(R Z4117 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1402,Z2450,Z3512⟩,⟨Z512,Z1693,Z2650,Z3778⟩,⟨Z931,(R u70 Z1944 70),Z2839,Z3923⟩,⟨Z1196,Z2209,(R (R Z3181 u58 58) u61 61),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4147,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u29 Z1486 29),Z2488,Z3574⟩,⟨(R u70 Z674 70),Z1775,Z2747,Z3828⟩,⟨Z976,Z2005,Z2880,Z3946⟩,⟨(R u121 Z1258 121),(R u12 Z2238 12),Z3253,Z4055⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4163,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1534,Z2548,Z3653⟩,⟨(R Z786 u76 76),Z1820,Z2767,Z3875⟩,⟨(R u6 Z1063 6),Z2064,(R u57 Z2921 57),Z3967⟩,⟨(R Z1318 u122 122),(R u45 Z2335 45),Z3327,Z4073⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1618,Z2604,Z3718⟩,⟨Z863,(R (R (R Z1875 u5 5) u33 33) u39 39),Z2794,Z3899⟩,⟨(R u71 Z1139 71),Z2181,(R u57 Z3013 57),(R Z3994 u106 106)⟩,⟨Z1347,Z2414,Z3388,Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4127,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1410,Z2460,Z3524⟩,⟨(R Z521 u76 76),Z1710,Z2657,Z3784⟩,⟨Z939,(R u70 Z1950 70),Z2844,Z3927⟩,⟨Z1210,(R Z2220 u123 123),(R (R Z3205 u122 122) u128 128),Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4151,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1518,(R u121 Z2516 121),Z3579⟩,⟨(R Z682 u77 77),Z1784,Z2751,Z3833⟩,⟨Z982,Z2025,Z2884,Z3950⟩,⟨Z1290,Z2257,(R (R Z3262 u123 123) u128 128),Z4059⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4167,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1567,(R Z2565 u58 58),Z3663⟩,⟨(R u65 Z821 65),Z1825,Z2776,Z3879⟩,⟨(R u6 Z1073 6),(R u121 Z2104 121),(R u57 Z2928 57),Z3971⟩,⟨Z1322,Z2346,Z3335,(R Z4090 u32 32)⟩⟩,⟨⟨(R u65 Z403 65),(R Z1637 u128 128),Z2616,Z3724⟩,⟨Z886,(R u6 Z1909 6),Z2803,Z3906⟩,⟨(R u71 Z1148 71),Z2191,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z4000⟩,⟨Z1354,Z2425,Z3433,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4131,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1422 u76 76),Z2468,Z3550⟩,⟨(R u12 Z529 12),(R Z1741 u106 106),Z2666,Z3791⟩,⟨Z948,(R u71 Z1993 71),Z2850,Z3932⟩,⟨Z1216,Z2224,Z3211,(R Z4045 u60 60)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4155 u60 60),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1523,(R u121 Z2525 121),Z3613⟩,⟨(R u71 Z730 71),Z1795,Z2755,Z3840⟩,⟨(R Z1002 u116 116),Z2039,Z2901,Z3956⟩,⟨(R Z1294 u58 58),(R u45 (R u13 Z2283 13) 45),Z3272,(R Z4064 u32 32)⟩⟩,⟨⟨(R u71 Z313 71),Z1579,(R (R Z2588 u116 116) u122 122),Z3696⟩,⟨(R u65 Z832 65),Z1836,Z2785,Z3883⟩,⟨(R u70 Z1089 70),(R Z2138 u58 58),(R u121 Z2941 121),Z3981⟩,⟨Z1333,(R (R Z2377 u106 106) u109 109),Z3372,(R Z4095 u32 32)⟩⟩,⟨⟨Z421,(R u65 Z1673 65),Z2632,Z3758⟩,⟨Z895,(R u6 Z1920 6),Z2808,Z3910⟩,⟨(R u71 Z1155 71),Z2195,(R u121 Z3132 121),Z4007⟩,⟨(R Z1372 u123 123),(R Z2431 u109 109),Z3469,(R Z4113 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4143,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u29 (R u13 Z1442 13) 29),(R Z2484 u128 128),Z3568⟩,⟨(R u12 Z551 12),(R (R Z1768 u33 33) u39 39),(R Z2721 u61 61),Z3817⟩,⟨Z952,(R u71 Z2000 71),Z2856,Z3939⟩,⟨(R u121 Z1246 121),(R u12 Z2230 12),(R Z3234 u61 61),(R Z4050 u32 32)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4159 u60 60),(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1529 u93 93),(R u121 Z2532 121),Z3644⟩,⟨(R (R (R Z763 u14 14) u15 15) u32 32),Z1801,Z2760,Z3866⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),Z2054,(R Z2909 u128 128),Z3963⟩,⟨Z1306,Z2329,Z3319,Z4069⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1586 u93 93),(R (R Z2593 u116 116) u122 122),Z3712⟩,⟨Z845,(R Z1850 u116 116),Z2790,Z3895⟩,⟨(R u70 Z1099 70),(R Z2142 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3986⟩,⟨Z1342,(R u45 Z2385 45),Z3380,(R (R Z4099 u32 32) u60 60)⟩⟩,⟨⟨(R (R Z471 u76 76) u106 106),(R u65 Z1681 65),(R (R Z2644 u116 116) u123 123),Z3762⟩,⟨Z907,(R u70 Z1935 70),Z2833,(R Z3917 u106 106)⟩,⟨Z1176,Z2200,Z3158,Z4013⟩,⟨Z1377,Z2437,Z3501,(R Z4118 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
