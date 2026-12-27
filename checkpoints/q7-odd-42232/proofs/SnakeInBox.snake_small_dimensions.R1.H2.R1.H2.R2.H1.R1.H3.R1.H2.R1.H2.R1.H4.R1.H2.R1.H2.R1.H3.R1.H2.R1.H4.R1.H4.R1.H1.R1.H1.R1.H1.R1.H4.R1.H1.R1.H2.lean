import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 7315267629) (lf 131956831289446) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 7181459523)) (node (node (lf 1237015) (lf 3440987) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 3506557) (lf 6241624093) (lf 6241624093)) (lf 12819341499) (lf 121510330671253) (lf 9445818464107210014928)) (node (node (lf 99517413499043) (lf 123157785346106) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238779502624) (lf 53332555767837) (lf 3449251))) (node (node (node (lf 368669) (lf 3522875) (lf 368669) (lf 368669)) (lf 7449485359) (lf 128106595147973) (lf 131407143297191)) (node (node (lf 118209782161559) (lf 3514795) (lf 118209782161559) (lf 118209782161559)) (lf 34638441930775) (lf 13893198023) (lf 139104396091565)) (node (node (lf 6375596059) (lf 131951596797976) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 14430150857) (lf 17249018089)) (node (node (lf 96218610196643) (lf 136352327729216) (lf 96218610196643) (lf 96218610196643)) (lf 1153027620231053472) (lf 139103322218701) (lf 3244303))) (node (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 12175328513094859710530) (lf 66527500509225)) (node (node (lf 10330428900450345598996) (lf 3178861) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953558581) (lf 12396716465226540220488) (lf 7449960527)) (node (node (lf 35736342732825) (lf 136350717116456) (lf 35736342732825) (lf 35736342732825)) (lf 9298010295745849426076) (lf 15101141145) (lf 17249050861)) (node (node (lf 31339370061861) (lf 126458065109076) (lf 31339370061861) (lf 31339370061861)) (lf 1613893) (lf 6376054863) (lf 3490073))) (node (node (node (lf 46732801122323) (lf 3178833) (lf 46732801122323) (lf 46732801122323)) (lf 864788446912544936) (lf 7315529805) (lf 1117024664621220008)) (node (node (lf 87421711769747) (lf 3539315) (lf 87421711769747) (lf 87421711769747)) (lf 35737953443865) (lf 6107619411) (lf 62129856946257)) (node (node (lf 6644080675) (lf 109963377180726) (lf 6644080675) (lf 6644080675)) (lf 106115691405471) (lf 12765570287955624935450) (lf 141303956250849)) (node (node (lf 1044931881915957384) (lf 128657491050586) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 56629748359235) (lf 53332690051105) (lf 3375401)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 1035945575865442498) (lf 61029942616163)) (node (node (lf 30238650343447) (lf 3277149) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608782356) (lf 7449747535) (lf 62129722712109)) (node (node (lf 10805813397) (lf 98966247473176) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 47834326425623) (lf 9445818464106941382832)) (node (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (lf 141300197744829) (lf 68725718556701) (lf 3383707))) (node (node (node (lf 1417373) (lf 3211583) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 14027399365) (lf 127558852591782)) (node (node (lf 118209782210711) (lf 3309923) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 16040714439) (lf 1135037413930401964)) (node (node (lf 10805829787) (lf 100066832859176) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 16711950551) (lf 2072763)) (node (node (lf 127005338443943) (lf 119860189937736) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 53332690034775) (lf 3391763))) (node (node (node (lf 1812127763) (lf 3342663) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (lf 35737953558569) (lf 132505178595529) (lf 110620845065368920025317422)) (node (node (lf 10625612834976808796184) (lf 105565196386356) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738356211743) (lf 1008923978503880856) (lf 901214)) (node (node (lf 89462576903014139050622984) (lf 138552693194836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1459208065542299714) (lf 123710025195727) (lf 3244315))) (node (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 100344827939109294114947140) (lf 61030211084331)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (lf 94298575369917379513745432) (lf 6107586579) (lf 13577312605488510992432)) (node (node (lf 6644129827) (lf 123157516910646) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 1810525) (lf 1157563659344281824)) (node (node (lf 58827831894059) (lf 1835104) (lf 58827831894059) (lf 58827831894059)) (lf 56630687883331) (lf 1585320401457250336) (lf 3522857)))) (node (node (node (node (lf 40134926082057) (lf 3506487) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685025453) (lf 138555109113976) (lf 12685025453) (lf 12685025453)) (lf 57729796874311) (lf 13208364209916567371846)) (node (node (lf 10256632915856673923090) (lf 3277151) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 103915996881045) (lf 6375989319) (lf 68727060930605)) (node (node (lf 14832345237) (lf 109961363914776) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 1540282755446358038) (lf 679987)) (node (node (lf 56628003282983) (lf 116561118134336) (lf 56628003282983) (lf 56628003282983)) (lf 106115557105825) (lf 123709890977997) (lf 3178765))) (node (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (lf 11879702695) (lf 14027399305) (lf 62129454243913)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (lf 11437260579666835849238) (lf 53331750412361) (lf 62129856929871)) (node (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 16711868569) (lf 138554170359994)) (node (node (lf 127005875364007) (lf 128656283091016) (lf 127005875364007) (lf 127005875364007)) (lf 5570617411) (lf 53332690001951) (lf 3227925))) (node (node (node (lf 82814444134824463330082835) (lf 3457353) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11216124835161333678124) (lf 1053962173263995074) (lf 136905372803273)) (node (node (lf 720660063086346376) (lf 3441009) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136297) (lf 132506252353737) (lf 132507192058063)) (node (node (lf 106113677910169) (lf 119858847760436) (lf 106113677910169) (lf 106113677910169)) (lf 4228341815) (lf 1117015867118911640) (lf 7382745150)) (node (node (lf 89464347826477860678565896) (lf 126458199326806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747289283) (lf 122610245099727) (lf 3277089))) (node (node (node (lf 99516339626131) (lf 3359063) (lf 99516339626131) (lf 99516339626131)) (lf 3691405347) (lf 15906480331) (lf 61030076801067)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 1531274456545771588) (lf 132507192107217)) (node (node (lf 11476983971) (lf 131953610063926) (lf 11476983971) (lf 11476983971)) (lf 860289795624386718) (lf 53332555816989) (lf 3187075)) (node (node (lf 837765199746654370) (lf 136354475212896) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027736550504854511682) (lf 17248821469) (lf 3260715)))) (node (node (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 12101532526851584983048) (lf 13208364209366475784230)) (node (node (lf 100615582834835) (lf 3408225) (lf 100615582834835) (lf 100615582834835)) (lf 103366241058964) (lf 14027448523) (lf 132507057873069)) (node (node (lf 4228128799) (lf 123155503644696) (lf 4228128799) (lf 4228128799)) (lf 68723839311925) (lf 14967038103) (lf 206716307046456)) (node (node (lf 10846928735012546469922) (lf 1572928) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 869299194305052832) (lf 121510733455517) (lf 3293453))) (node (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 58829979623499) (lf 57731273269289)) (node (node (lf 31338296188951) (lf 3359083) (lf 31338296188951) (lf 31338296188951)) (lf 12752183446) (lf 62127843418185) (lf 7584211023)) (node (node (lf 14966841503) (lf 1376296) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 16711852233) (lf 208915598770236)) (node (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 6376087639) (lf 3277079))) (node (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 6241755211) (lf 1117024664621465800)) (node (node (lf 50031738740763) (lf 3391859) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023605) (lf 5839167571) (lf 1080995317913600174)) (node (node (lf 123708011454617) (lf 128654940913716) (lf 123708011454617) (lf 123708011454617)) (lf 4228309023) (lf 51133398278171) (lf 141304224751809)) (node (node (lf 128104984289445) (lf 138552827412566) (lf 128104984289445) (lf 128104984289445)) (lf 116561924366530) (lf 1008928926440472734) (lf 3309861))) (node (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (lf 92484965266054652776169490) (lf 14832738501) (lf 13355938164705535279146)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 1531274456545656852) (lf 132507057856689)) (node (node (lf 29140078370853) (lf 109963645616186) (lf 29140078370853) (lf 29140078370853)) (lf 35738356228129) (lf 68725718605901) (lf 3260675)) (node (node (lf 3020251173) (lf 1966192) (lf 3020251173) (lf 3020251173)) (lf 118211393167559) (lf 9445746397716005126304) (lf 3309873))))) (node (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 7181459491)) (node (node (lf 17044108140563) (lf 3490139) (lf 17044108140563) (lf 17044108140563)) (lf 33538930286629) (lf 5436465227) (lf 1941613)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 120960574849172) (lf 9445818464107210014896)) (node (node (lf 99517413531813) (lf 1523770) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238511067168) (lf 68725987057741) (lf 3482023))) (node (node (node (lf 630813) (lf 3178813) (lf 630813) (lf 630813)) (lf 3154468903) (lf 14027399367) (lf 130857454854342)) (node (node (lf 100615985488019) (lf 3195235) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680295) (lf 14966972619) (lf 1135039063399416012)) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (lf 95507501207548606221221916) (lf 16711868629) (lf 17181909224)) (node (node (lf 100616656707747) (lf 138551351017536) (lf 100616656707747) (lf 100616656707747)) (lf 1153027620096835744) (lf 139103322218653) (lf 3260687))) (node (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 113813212455107) (lf 13282196226605860044872)) (node (node (lf 10330428896601853558792) (lf 3195245) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772813353) (lf 12396716473473078771788) (lf 7449960495)) (node (node (lf 53328528777241) (lf 138549740404776) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 16711950489) (lf 16980484285)) (node (node (lf 31338833158153) (lf 128657088397396) (lf 31338833158153) (lf 31338833158153)) (lf 46734143692867) (lf 6376054815) (lf 3522841))) (node (node (node (lf 29139004497941) (lf 3211601) (lf 29139004497941) (lf 29139004497941)) (lf 1080961229026328744) (lf 6241755205) (lf 1925227)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023593) (lf 5839151171) (lf 62129856946225)) (node (node (lf 2886000675) (lf 116560447045686) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 12765561280206010400794) (lf 141303956250817)) (node (node (lf 1044931881915941000) (lf 131956025983066) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 47834058006599) (lf 1585320401457348688) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 138554169589866) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 61029942616135)) (node (node (lf 47830836387863) (lf 3342685) (lf 47830836387863) (lf 47830836387863)) (lf 11363446580124630417428) (lf 5302214727) (lf 68726792478797)) (node (node (lf 12684894365) (lf 100065759117336) (lf 12684894365) (lf 12684894365)) (lf 35738222026781) (lf 52232641372183) (lf 9445818463007429755056)) (node (node (lf 30239321546787) (lf 136351925076026) (lf 30239321546787) (lf 30239321546787)) (lf 106115691323553) (lf 105180088500219139439820828) (lf 3178761))) (node (node (node (lf 1679517) (lf 3244351) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 128107132035269) (lf 130857387475110)) (node (node (lf 819742003801809042) (lf 3359079) (lf 819742003801809042) (lf 819742003801809042)) (lf 11437260579666835947558) (lf 16040845519) (lf 1957999)) (node (node (lf 10805829783) (lf 102265856147496) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 15101255833) (lf 1925339)) (node (node (lf 127005875314855) (lf 123158724870216) (lf 127005875314855) (lf 127005875314855)) (lf 5570601027) (lf 6510338139) (lf 3490067))) (node (node (node (lf 3422740499) (lf 3375433) (lf 3422740499) (lf 3422740499)) (lf 62125695672361) (lf 129206509461699) (lf 136904835915977)) (node (node (lf 10268893333) (lf 3309935) (lf 10268893333) (lf 10268893333)) (lf 35737953558553) (lf 132506252353743) (lf 132507192090855)) (node (node (lf 10625756950164884652056) (lf 109963242962996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 4362592311) (lf 1117015867253227672) (lf 901182)) (node (node (lf 89464347826477860678582308) (lf 119861129461846) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1459212463857246274) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 10182836931263069331474) (lf 3424597) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187619) (lf 14027432139) (lf 59930565173323)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 87650737709102135901454371) (lf 1490998) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 864796144299327662) (lf 53332555817045) (lf 1157563659344150720)) (node (node (lf 58827831861283) (lf 126458870415456) (lf 58827831861283) (lf 58827831861283)) (lf 56630687948871) (lf 1585320401323032608) (lf 3162411)))) (node (node (node (node (lf 145138219417609) (lf 3522871) (lf 145138219417609) (lf 145138219417609)) (lf 15906250925) (lf 44535120453641) (lf 13208364209916567371814)) (node (node (lf 10256777031044749778962) (lf 3318163) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12617949348) (lf 7449731143) (lf 13429734148749316948012)) (node (node (lf 14832607389) (lf 116558433779736) (lf 14832607389) (lf 14832607389)) (lf 68723570860085) (lf 1540278906820018198) (lf 203416228479026)) (node (node (lf 56628540153895) (lf 117660629778496) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728433) (lf 139103322218715) (lf 3195149))) (node (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (lf 12819243183) (lf 8560226109437932765320) (lf 62129454243881)) (node (node (lf 18143619768341) (lf 3506535) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579116744491030) (lf 62127843434569) (lf 7584211047)) (node (node (lf 12819095707) (lf 117659019165736) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 15101239497) (lf 2072701)) (node (node (lf 819750800968704162) (lf 131954818023496) (lf 819750800968704162) (lf 819750800968704162)) (lf 6644359235) (lf 6510338127) (lf 3277077))) (node (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 1679437) (lf 136905372803241)) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 1008921229322191048) (lf 132507192058031)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 4228341807) (lf 1794139) (lf 7382745150)) (node (node (lf 97318121824421) (lf 128657222615126) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 122610245099679) (lf 3293473))) (node (node (node (lf 117110136283283) (lf 3408215) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 14027432133) (lf 58830516477995)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 34638576115755) (lf 1531274456545771540) (lf 132507192107185)) (node (node (lf 93469629776035) (lf 136351656640566) (lf 93469629776035) (lf 93469629776035)) (lf 1581121) (lf 51133398294605) (lf 3195139)) (node (node (lf 1053937981860438178) (lf 138553498501216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 15101304993) (lf 3309867)))) (node (node (node (node (lf 11275534473) (lf 3391803) (lf 11275534473) (lf 11275534473)) (lf 1433647) (lf 12101532530700077023240) (lf 131407277777095)) (node (node (lf 118207768879251) (lf 3440993) (lf 118207768879251) (lf 118207768879251)) (lf 103366241058964) (lf 14027448519) (lf 139104127639757)) (node (node (lf 6375612447) (lf 1245208) (lf 6375612447) (lf 6375612447)) (lf 68723839311917) (lf 14430036119) (lf 25233924152)) (node (node (lf 10847144907794660253730) (lf 126456722931776) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1153027620231151792) (lf 123709890928845) (lf 3326221))) (node (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 58829979639883) (lf 66528037642313)) (node (node (lf 18143619751945) (lf 3391851) (lf 18143619751945) (lf 18143619751945)) (lf 12282282134) (lf 62128917192781) (lf 7584210991)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697964) (lf 14295834777) (lf 208915598639164)) (node (node (lf 22542605918217) (lf 119860995244116) (lf 22542605918217) (lf 22542605918217)) (lf 13624713411) (lf 52232909938719) (lf 3375385))) (node (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 7315497035) (lf 1117024664621465768)) (node (node (lf 50031738707987) (lf 3424627) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 1008894837821505688) (lf 131953475846196) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 96111964126363120197550110) (lf 52232909905947) (lf 141304224686305)) (node (node (lf 792726454291169416) (lf 123159932829786) (lf 792726454291169416) (lf 792726454291169416)) (lf 116561924391109) (lf 1004422578034032798) (lf 3162407))) (node (node (node (lf 954848893111279762) (lf 3539287) (lf 954848893111279762) (lf 954848893111279762)) (lf 1482805) (lf 15906480325) (lf 13355938164155175485482)) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (lf 11584834534455803985946) (lf 14832804037) (lf 141303419347121)) (node (node (lf 1315075283132653602) (lf 116560715481146) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738221944865) (lf 68725718605853) (lf 3293443)) (node (node (lf 4094009387) (lf 2031736) (lf 4094009387) (lf 4094009387)) (lf 127007486189767) (lf 7181492323) (lf 3195187))))) (node (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 13060772241828601151522)) (node (node (lf 30238247673875) (lf 3178845) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 5436465223) (lf 68727060930667)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 1761367) (lf 8892402629997261095088)) (node (node (lf 94569275629730) (lf 126456320278586) (lf 94569275629730) (lf 94569275629730)) (lf 106115691421873) (lf 68725987057693) (lf 3514795))) (node (node (node (lf 630829) (lf 3277117) (lf 630829) (lf 630829)) (lf 4228243499) (lf 114912455614601) (lf 130857454854310)) (node (node (lf 118208171532435) (lf 3228003) (lf 118208171532435) (lf 118208171532435)) (lf 34638307680279) (lf 16040714443) (lf 1135039063399415980)) (node (node (lf 6375596055) (lf 138548666662936) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 14430150809) (lf 2072811)) (node (node (lf 127004935774371) (lf 116561655005256) (lf 127004935774371) (lf 127004935774371)) (lf 1597507) (lf 8265136760400524181660) (lf 3293455))) (node (node (node (lf 3422724115) (lf 3211591) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 10330428900450345598984) (lf 3309933) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772813337) (lf 114912858317001) (lf 7449927759)) (node (node (lf 53330676293661) (lf 100067638165556) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244535) (lf 16711753881) (lf 1153060608667254972)) (node (node (lf 57728185999397) (lf 131955623329876) (lf 57728185999397) (lf 57728185999397)) (lf 46734412128323) (lf 105784551419033653416149022) (lf 3162395))) (node (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (lf 1080969475564880044) (lf 7315497029) (lf 61030211084387)) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023577) (lf 5839151123) (lf 62129856913489)) (node (node (lf 3422871587) (lf 117659958689846) (lf 3422871587) (lf 3422871587)) (lf 106115691372703) (lf 12765570287405265141786) (lf 141303956119745)) (node (node (lf 32438613270563) (lf 136354072559706) (lf 32438613270563) (lf 32438613270563)) (lf 56630151028807) (lf 1585320401457348640) (lf 3424553)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 12684992683) (lf 136355548954736) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 61029808365639)) (node (node (lf 47832447000599) (lf 3211615) (lf 47832447000599) (lf 47832447000599)) (lf 11363464594523139899412) (lf 6375989323) (lf 68726792478765)) (node (node (lf 14832378013) (lf 102264782405656) (lf 14832378013) (lf 14832378013)) (lf 68723839311931) (lf 1540282755446358086) (lf 811091)) (node (node (lf 56627600613411) (lf 138550948364346) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744817) (lf 105181121531399715726917660) (lf 3227913))) (node (node (node (lf 1679533) (lf 3277119) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 15638012101) (lf 1908841)) (node (node (lf 963857191877664914) (lf 3408231) (lf 963857191877664914) (lf 963857191877664914)) (lf 11437260579666835947542) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 12819112095) (lf 105564391079976) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 16711868617) (lf 1925307)) (node (node (lf 127005338427555) (lf 1638472) (lf 127005338427555) (lf 127005338427555)) (lf 6644342851) (lf 53332690001999) (lf 3178773))) (node (node (node (lf 5570224147) (lf 3408201) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 10805780631) (lf 3342703) (lf 10805780631) (lf 10805780631)) (lf 66524816023607) (lf 132505178579145) (lf 132507192090831)) (node (node (lf 10625756967207516225564) (lf 116560312827956) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 4362592303) (lf 1117010369560772760) (lf 770110)) (node (node (lf 89464347826474012186542088) (lf 123159664394326) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 112713432342723) (lf 123710025162959) (lf 3178785))) (node (node (node (lf 10182981046451145187346) (lf 3490133) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3557187603) (lf 13758980293) (lf 59930565173291)) (node (node (lf 1286173) (lf 3473785) (lf 1286173) (lf 1286173)) (lf 34638710399027) (lf 51132995624981) (lf 13577312605488242360368)) (node (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (lf 864796144299327646) (lf 53332555817037) (lf 1157563658807279808)) (node (node (lf 10994520702001000833058) (lf 128657893703776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027664488512367419458) (lf 15101321425) (lf 3195179)))) (node (node (node (node (lf 145140366901257) (lf 3178809) (lf 145140366901257) (lf 145140366901257)) (lf 12684992677) (lf 57729259970569) (lf 13208337187768711561254)) (node (node (lf 10256777044239291965458) (lf 3342687) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12617949332) (lf 7449862223) (lf 139104396091627)) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 1540282755446259734) (lf 2039929)) (node (node (lf 56628540137507) (lf 119859653066816) (lf 56628540137507) (lf 56628540137507)) (lf 141300197728417) (lf 123709890977949) (lf 3244301))) (node (node (node (lf 148439304618014) (lf 3440961) (lf 148439304618014) (lf 148439304618014)) (lf 16040468655) (lf 1663051) (lf 66527500755017)) (node (node (lf 31337759301653) (lf 3539303) (lf 31337759301653) (lf 31337759301653)) (lf 105015642742935) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 16711950549) (lf 68726792364093)) (node (node (lf 1035923583082487970) (lf 136352864600136) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 5570650179) (lf 6510338079) (lf 3162391))) (node (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 5436448843) (lf 132506789159081)) (node (node (lf 50029725442067) (lf 3482023) (lf 50029725442067) (lf 50029725442067)) (lf 35737953542185) (lf 1080987069898670284) (lf 131407411994831)) (node (node (lf 106113677893785) (lf 1474612) (lf 106113677893785) (lf 106113677893785)) (lf 4228341791) (lf 52233044189259) (lf 141304224751857)) (node (node (lf 128104447402149) (lf 131955757547606) (lf 128104447402149) (lf 128104447402149)) (lf 112163609419970) (lf 1008928926708973774) (lf 3506467))) (node (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 14832771277) (lf 13355938164705535475786)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 34638576115739) (lf 1531270608053633044) (lf 141303419363537)) (node (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (lf 35738356260921) (lf 68725718605909) (lf 3219847)) (node (node (lf 1417261) (lf 1884262) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 123709890896033) (lf 3178801)))) (node (node (node (node (lf 13423018121) (lf 3440955) (lf 13423018121) (lf 13423018121)) (lf 3288719399) (lf 12101532530700077006856) (lf 131407277777063)) (node (node (lf 100615985504407) (lf 3473761) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 14966989007) (lf 139104127639725)) (node (node (lf 2080595991) (lf 126454038577176) (lf 2080595991) (lf 2080595991)) (lf 68723839311901) (lf 122060220711062) (lf 206716307046456)) (node (node (lf 10847144912193109426215) (lf 128655746220096) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 1153027620231151776) (lf 139103322218709) (lf 3162383))) (node (node (node (lf 13825851550) (lf 3195205) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 58829979607107) (lf 66528037642281)) (node (node (lf 31338296188949) (lf 3441003) (lf 31338296188949) (lf 31338296188949)) (lf 104465886920854) (lf 62128917192777) (lf 7449960551)) (node (node (lf 1318945) (lf 128654135607336) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 16711852185) (lf 1711436585126035516)) (node (node (lf 31339370061863) (lf 123159530176596) (lf 31339370061863) (lf 31339370061863)) (lf 13624729795) (lf 6376087631) (lf 3408153))) (node (node (node (lf 29138736029715) (lf 3375437) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 5436448837) (lf 1080992019110232232)) (node (node (lf 10404224882845128286226) (lf 3473779) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 5704933443) (lf 1974385)) (node (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 12765570287955625001034) (lf 141304224686273)) (node (node (lf 1044931881915957412) (lf 1785946) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1630279) (lf 1843297) (lf 3227943))) (node (node (node (lf 954862087519248530) (lf 3359067) (lf 954862087519248530) (lf 954862087519248530)) (lf 33538930286643) (lf 15906611405) (lf 16040960235)) (node (node (lf 4093878293) (lf 3441021) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 14832803989) (lf 141303419314353)) (node (node (lf 1315079681447600162) (lf 117660227125306) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 11806208975238779568176) (lf 53332555767885) (lf 3350935)) (node (node (lf 7315234859) (lf 2064508) (lf 7315234859) (lf 7315234859)) (lf 127008023060679) (lf 6913024067) (lf 3375413))))) (node (node (node (node (node (lf 141841429446674) (lf 3522869) (lf 141841429446674) (lf 141841429446674)) (node (lf 7315365933) (lf 131957099724906) (lf 7315365933) (lf 7315365933)) (lf 963883583378350274) (lf 1892455)) (node (node (lf 47830433718291) (lf 3195229) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782372) (lf 6376005711) (lf 62129722712141)) (node (node (lf 12684861595) (lf 92369177608216) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 52232641470535) (lf 9445818464107209818288)) (node (node (lf 98967590576290) (lf 128655343566906) (lf 98967590576290) (lf 98967590576290)) (lf 106115691421857) (lf 68725718556749) (lf 3547567))) (node (node (node (lf 147339658756124) (lf 3162431) (lf 147339658756124) (lf 147339658756124)) (lf 7449468971) (lf 13490512009) (lf 1071984270166769830)) (node (node (lf 118209782145171) (lf 3260771) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 14966972615) (lf 1080994218401956012)) (node (node (lf 6375858207) (lf 98967321215016) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 15101255881) (lf 2072795)) (node (node (lf 100617059377319) (lf 117661166649416) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 1826911) (lf 3326223))) (node (node (node (lf 5570207763) (lf 3227975) (lf 5570207763) (lf 5570207763)) (lf 62125695688745) (lf 120410282221763) (lf 132506789404873)) (node (node (lf 10330428900450345582600) (lf 3342701) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136309) (lf 132505178595533) (lf 7449927727)) (node (node (lf 53330676293657) (lf 102266661453876) (lf 53330676293657) (lf 53330676293657)) (lf 4362592315) (lf 1117015867253227720) (lf 7449862207)) (node (node (lf 57728186064937) (lf 136353669906516) (lf 57728186064937) (lf 57728186064937)) (lf 46734412161093) (lf 123710025195735) (lf 3195163))) (node (node (node (lf 46732801155093) (lf 3375445) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 7315628109) (lf 61030211084363)) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 6107586627) (lf 13577312605488510992464)) (node (node (lf 6644097059) (lf 119858981978166) (lf 6644097059) (lf 6644097059)) (lf 105015911309487) (lf 999920078253801626) (lf 141303419248833)) (node (node (lf 58827831877675) (lf 138553095848026) (lf 58827831877675) (lf 58827831877675)) (lf 56630687899719) (lf 12986944728738600452128) (lf 3457321)))) (node (node (node (node (lf 13020446866) (lf 3473719) (lf 13020446866) (lf 13020446866)) (node (lf 11879686309) (lf 138554572243056) (lf 11879686309) (lf 11879686309)) (lf 57729259987013) (lf 61029808365607)) (node (node (lf 47832446984211) (lf 3244383) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608667668) (lf 7449731147) (lf 68727060930637)) (node (node (lf 12684861589) (lf 105563317338136) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 30239724216359) (lf 109964048269376) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744801) (lf 123709890978005) (lf 3326217))) (node (node (node (lf 13691617436) (lf 3309887) (lf 13691617436) (lf 13691617436)) (lf 11879702699) (lf 13490495625) (lf 66528037642343)) (node (node (lf 963870386419851410) (lf 3424615) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437233557518980268054) (lf 1712209) (lf 7584211051)) (node (node (lf 14966595743) (lf 109962437656616) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 14430052505) (lf 1794235)) (node (node (lf 127005875298467) (lf 126457259802696) (lf 127005875298467) (lf 127005875298467)) (lf 5033746499) (lf 6510338135) (lf 3195157))) (node (node (node (lf 5570256915) (lf 3424585) (lf 5570256915) (lf 5570256915)) (lf 11215908654132681343016) (lf 1053955576194228418) (lf 128108608430249)) (node (node (lf 10805780629) (lf 3408241) (lf 10805780629) (lf 10805780629)) (lf 31339772715033) (lf 132506252353741) (lf 132507192090799)) (node (node (lf 106113677910173) (lf 117659824472116) (lf 106113677910173) (lf 106113677910173)) (lf 4362592287) (lf 1117015867253129368) (lf 7382745150)) (node (node (lf 89464347826477860678582280) (lf 1753174) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111478853827) (lf 123710025162911) (lf 3211553))) (node (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 14832738507) (lf 61030076801099)) (node (node (lf 2214830107) (lf 3506553) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 51132995510293) (lf 141303419363565)) (node (node (lf 11476967587) (lf 128655075131446) (lf 11476967587) (lf 11476967587)) (lf 864796144299262110) (lf 68725987057755) (lf 3162371)) (node (node (lf 10994736874783114616866) (lf 131956428636256) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027736546106405347394) (lf 17248821471) (lf 3244331)))) (node (node (node (node (lf 145140367032329) (lf 3309881) (lf 145140367032329) (lf 145140367032329)) (lf 15906218149) (lf 12101424440460528091144) (lf 13208364209916567142438)) (node (node (lf 87421443301523) (lf 3375457) (lf 87421443301523) (lf 87421443301523)) (lf 12148048020) (lf 100949364644900102929465414) (lf 132507057873101)) (node (node (lf 2214846487) (lf 119856968712216) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 14967038151) (lf 25233924200)) (node (node (lf 56628540203047) (lf 123158187999296) (lf 56628540203047) (lf 56628540203047)) (lf 141300197630113) (lf 121510733455565) (lf 3260685))) (node (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 58829040083011) (lf 66527500754985)) (node (node (lf 18143619768329) (lf 3309929) (lf 18143619768329) (lf 18143619768329)) (lf 12752183462) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 14966579351) (lf 123156577386536) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 15101239449) (lf 208915598770268)) (node (node (lf 1035927981531652258) (lf 138551887888456) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6644392003) (lf 52232909938767) (lf 3227927))) (node (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 5167996997) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3359091) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 1080987069898653896) (lf 131407411994799)) (node (node (lf 123708011454621) (lf 126455917625396) (lf 123708011454621) (lf 123708011454621)) (lf 4228309039) (lf 52233044189211) (lf 141304224751841)) (node (node (lf 97318121808009) (lf 136353804124246) (lf 97318121808009) (lf 97318121808009)) (lf 116561655931074) (lf 1008928926708973726) (lf 3227941))) (node (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (lf 3959840787) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 12544200348022960848916) (lf 132507191877809)) (node (node (lf 29139809902627) (lf 105565599039546) (lf 29139809902627) (lf 29139809902627)) (lf 35738356260897) (lf 51133398294557) (lf 3227907)) (node (node (lf 3288703019) (lf 1917034) (lf 3288703019) (lf 3288703019)) (lf 127007083520195) (lf 15101206689) (lf 3211569)))) (node (node (node (node (lf 13423149193) (lf 3506491) (lf 13423149193) (lf 13423149193)) (lf 4228259887) (lf 13490512069) (lf 128108608413863)) (node (node (lf 118208171548823) (lf 3490145) (lf 118208171548823) (lf 118208171548823)) (lf 34638441930791) (lf 16040730831) (lf 139104396091597)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 15101255893) (lf 206716307046456)) (node (node (lf 10847144912193109418018) (lf 131954281152576) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9445602264933595480224) (lf 123709890928797) (lf 3211535))) (node (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 12175256455500821782594) (lf 62129453998121)) (node (node (lf 10330320810210796666888) (lf 3457387) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465886920854) (lf 12396644407632502292552) (lf 61030076833839)) (node (node (lf 53328528793625) (lf 131952670539816) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401632412) (lf 16711950537) (lf 1711436585126035516)) (node (node (lf 26940786663433) (lf 1736788) (lf 26940786663433) (lf 26940786663433)) (lf 111063963566275) (lf 6376087583) (lf 3424537))) (node (node (node (lf 46730922074131) (lf 3539279) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 6241787981) (lf 1117020816129196200)) (node (node (lf 10404368998033204142098) (lf 3506547) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 5704933395) (lf 62129856946281)) (node (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 12765570287955625000986) (lf 141304224555201)) (node (node (lf 1044928033423917192) (lf 126458467762266) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 47833655337027) (lf 53332690051153) (lf 3309863))) (node (node (node (lf 954862087519273109) (lf 3391835) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339638579221) (lf 8707854109071898132676) (lf 15906726059)) (node (node (lf 6241361941) (lf 3473789) (lf 6241361941) (lf 6241361941)) (lf 11584834533905444192282) (lf 14295802005) (lf 132506789224625)) (node (node (lf 99517145063587) (lf 119859250413626) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568160) (lf 68725987057749) (lf 3416479)) (node (node (lf 4094042157) (lf 128658296356966) (lf 4094042157) (lf 4094042157)) (lf 118211393151171) (lf 6913024035) (lf 3391797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ec4fa862f13f1 0x270431789c49427 0x285e3178716942b 0x1c6250cc17f052d) (w 0x24144724a1b8c5e 0x1e0447e4a1d91ae 0xd2510c737143f 0x23d43cf4a238f3e)) (q (w 0x289600380350ee6 0xefa513c195032e 0xc6439c4a298892 0x28b61a8874a9457) (w 0x1a6e34e869b005d 0x202234ec61513d5 0x28c64728a2f920a 0x1e42519c8f30edd))) (q (q (w 0x1c013876f11e6 0x1dbe3b78006946b 0x184a51bc77100c2 0x1dd43c94a398d5a) (w 0x28ee3cf8775804e 0x52c3c988f50f9d 0x1e24433414b804e 0x1dfc43484f2947b)) (q (w 0x1dfc3ff8288947f 0x28f651e88709483 0x13ca521c08d0559 0x23544584a4580b6) (w 0x291e47d88e69163 0x1f8645589050fc1 0x22e2524c23f0079 0x1b4401e48b9920a)))) (q (q (q (w 0x69432686289497 0x293e2548a48949b 0x294642a88f31075 0x22aa529c331005d) (w 0xc4c1434a55920a 0x23243f84a5784d2 0x291e52387fe8fe3 0x13842db83eb0a19)) (q (w 0x211e471884694b3 0xff43144a5b8f42 0x297e3b1872294bb 0x29863c188ed0e3d) (w 0x1f9a429c78510a5 0x1e2440c4a6194c2 0x1c8a531c2f71033 0x238c3ee4a658eb2))) (q (q (w 0x214446a88ec8fbb 0x29a61f2861094cf 0x2342535c56f0e75 0x2392536c8e911d6) (w 0x21a2537c61114aa 0x29ce4268a7191f6 0x21b453ac8a11009 0x21b253cc28b14ef)) (q (w 0xcdc0174a7b8f0a 0x29fe473871a94fb 0x2a0e4348a818efe 0x1ffa403c787100d) (w 0x97c1d14a819502 0x2a1e2e9851c950b 0x1d32530ca610399 0x23e439d4a898b56))))) (q (q (q (q (w 0x23ec47c477f8efe 0x1cec546c8e71517 0x2a46201851c951f 0x1c8a549c16f03e5) (w 0x1e0c3f34a958c9a 0x1f9e186873a8f07 0xe7254bc25f0741 0x1ae43a44a99866a)) (q (w 0x143424987489537 0x2a7e22183be953b 0x1e7c3e3c8f50f8d 0x1d2a550c03501be) (w 0x20d2551c74d092a 0x1f12552c8e911d6 0x1e0447447c591e6 0x2aa635e8618954f))) (q (q (w 0x1f02555c6b30e95 0x2ab647787c19142 0x1ffa557c6a1005d 0x12243a44ab191f6) (w 0x16cc55ac5e91567 0x2ae65588832956f 0x2aee2de86c10ea5 0x21b439d87851201)) (q (w 0x1e063c0889a957b 0x1ef255fc23b0079 0xff43114ac19562 0x2b162d7874c9587) (w 0xae2563c1ab0c49 0x287c4354ac986ba 0x287e50f88009597 0x1cea557c69f155d)))) (q (q (q (w 0x23ac3f24acd943e 0x2b3e36287488fcb 0x13d23f4c7870fd1 0x23ec44c4ad18e22) (w 0x2414425486990d2 0xc4c17c484b9156 0xd43be87a69157 0xe623d3c8950efb)) (q (w 0xc941494ad384be 0x2ace2438ab295ab 0x20b256bc3e70c21 0xd41ad87a31192) (w 0x2b664828870905b 0x73256dca3d0a19 0x21d23f0c6150fc2 0xd2c3a64add91d6))) (q (q (w 0x1f8a570c5af15bf 0x21c42864ae391f6 0x62415d4ae58f12 0x2ba60c4862495cf) (w 0x239a3c2c78511dd 0xd445624aeb94e2 0x2bbe2d485e495db 0x18aa578c1af0575)) (q (w 0x1b443114af38312 0x214646a885095eb 0x77a57bcaa70e2d 0x1c5a57cc17f0342) (w 0xb3438d4afb91ce 0x2bfe12f839a95fb 0x1ffa525c6d31495 0xfec31147ff95c6)))))) (q (q (q (q (q (w 0x2c0619a829495c7 0xb6c581c011018d 0x26b431f8938960b 0x11e41ec4b0793f2) (w 0x14b429f89cc9613 0x26ac29489a69617 0x14a44e749a79616 0x6ca586c9e91617)) (q (w 0x2c3e31186290da6 0x1aa2588c0a90079 0x2c4e23e802f0b46 0x189257ac40515e9) (w 0x29f258ac6d3035a 0x6ac0f04a7d8672 0xcf4014833a962f 0xeec23683d88677))) (q (q (w 0x21564798854867b 0x28d258cc3470e9d 0x232a58dc43d0872 0xd436487a51126) (w 0x2c7603382889197 0xc6439d4b1f84d2 0x23bc53d84f29643 0x2c961f3850c9647)) (q (w 0x2c9e1a18305073d 0x13ca3b7c7710edd 0x2ca626c877180ce 0x1c6a510ca2111d1) (w 0x169c2fc4b2b85be 0x2cbe3c88026965b 0xb641348307050d 0x2cce03182889663)))) (q (q (q (w 0x19ec33b845b087d 0x28ee51d8034966b 0x1dca59bc0770a8d 0x24143dd477391ea) (w 0x1d5439148099012 0x28d259dc6451673 0xab259ec4dd09be 0x1dba59fc08d068a)) (q (w 0xb9c38f4b4189c6 0x2d1635e86129687 0x1d225a3c4bd0dcd 0x1af43084b498b5e) (w 0x1e1e3c388369697 0x18aa41bc1af0c51 0x1aac3a44b4d835e 0x1c4c50e871c969f))) (q (q (w 0x10fc42a8790943b 0x4fc2f44791804e 0x2d4e26c84f296a3 0x1d225aac3430e99) (w 0x13642784b578d5e 0x2d6e355870496b3 0x14425aec24d0dd1 0x219c046878910e2)) (q (w 0x21e43c2871c96bf 0x2d8604685108f0b 0x23925b1c6410e39 0x51c2f24b6595b2) (w 0x1e2444b85e496cf 0x51c288878990e2 0x2b6c5a94871811a 0x2da6182873a95b7))))) (q (q (q (q (w 0x17943c0c78111d1 0x23a617281470e36 0x2dae43988fb11b1 0x204643c88a11021) (w 0x1c725b6c2e50e35 0x13ca591c0671646 0x2dbe0338a839506 0x2032457c8eb115d)) (q (w 0x12f42f1480d91d6 0x2dce0c9861296e3 0xd25bac0670515 0xddc2f24a5b94b6) (w 0x1ab42fd861096ef 0x2dee545889896f3 0x1c625bec5e50e76 0x201c1434a219442))) (q (q (w 0x1acc3a44b7f9206 0x1c51987cc9703 0x2e0e56c88969467 0x1cea5c2c08100b1) (w 0x13845b04b878626 0x2e2e546873e9713 0x227a5c6c6850e6d 0x1e0438f489f9142)) (q (w 0x2e3e0a385e50f03 0x178a5c8c6ab0e0d 0x29bc38b4b938822 0x2e561f3851294df) (w 0x185a3d0c7a10069 0x204415642a98552 0x2e5e1a3874a9023 0x21b64368a750511)))) (q (q (q (w 0x13c253acb830a19 0x2e6e38b8b9995d6 0x1d2a469c8d511a5 0x6943124b9d8d56) (w 0x2e864588876973f 0xf9c5d1c50d0c22 0x100c055851c974b 0x20e44094ba78016)) (q (w 0x213e475884e9027 0x106a3dfc8eb0f7d 0x23ac4354ba98a16 0x1cdc56584f090d7) (w 0x2eb613482869757 0x2443d188c90f71 0x2dac2864baf806a 0x14e44d44b6b8e26))) (q (q (w 0xeec2274bb193ca 0x1e76479879c9767 0x25725dac1350a39 0xba5dbc26904ce) (w 0x10342f14bb9820e 0x236646c87129777 0x134a5dec6530e45 0xc344ce4bbf88ee)) (q (w 0x27415c4bc1930e 0x43c03d4bc386ca 0x1b9a5e2c2970526 0x12f435686310d0a) (w 0x2f2609c836e978f 0xba474c5ab11d1 0x1c122d0c5a10b46 0x2f2e203849b0952))))))) (q (q (q (q (q (q (w 0x51c49b80111355 0x1d325e6c0c30182 0x2f461ac8bcf8b86 0x161439d80f90bc9) (w 0x14525e9c8fd1136 0x2f5e38d8bd596ca 0x18d41f38bd50e2d 0xdb401b836a97ab)) (q (w 0xac01486a686d7 0x2f660d782be86db 0x1d2c5edc34712bd 0xd4417c4bdd945a) (w 0x6ac15b4bdf84de 0x210e479884297c3 0x1a8e351802d0d49 0x1ce4352ca8b119d))) (q (q (w 0x13443844be38dd2 0x1c342894be58ece 0x2fa627089ba97cf 0x1ce25f5c44b077d) (w 0x740f14bed860a 0x2f9c3084bef8a7e 0x4a4081815a97cf 0x2fce2d5874897e3)) (q (w 0x184a5fac6bd0e91 0x1ce25fbc1950bfe 0x1cda47cc8fb11f2 0x640684bf98ade) (w 0x23ac43a851097f7 0x20f647a883c90eb 0x1a41fc8e3107d 0x6940c347738ee6)))) (q (q (q (w 0x11f4086802e97fb 0x2ffe1cd839d0426 0x1c22600ca8b10e5 0x1c2a601c70308ee) (w 0x15bc4dd4c058bee 0x30263428738980f 0x1432071c0e3001d 0x30362dc8c0b89c2)) (q (w 0x1e6601388930f31 0xa22607c0ff0511 0x1d32608c0630642 0x30561ac8c138b6a) (w 0x305e116822b0555 0xc8418f8583004d 0x1cea60cc7390e6e 0x30762c28c1b8642))) (q (q (w 0x106c20e83a70795 0x2f9e1f38be6983f 0xba3cec79d0069 0xf2610c6970d32) (w 0x302367c6cf0d9a 0x133c2fc4c2380ba 0x309e27089b8984b 0x9a47cc8f911cd)) (q (w 0x1e4c60c868d0d16 0x1b0401a879f11ea 0x40c1ce4793983a 0x22ee47d88ba8f3f) (w 0x200260cc1530079 0x30641ce480191d6 0x23f4553871a9853 0x30b647c871a9857))))) (q (q (q (q (w 0x1c2a45fc8d5117d 0x1c2224fc703093e 0xe8a46ac4ab093a 0x5642a64c2f82ae) (w 0x10143154c318bf2 0x30d60b681b69867 0x30de0a382d706fd 0x2aa25d9c46d1765)) (q (w 0xb7c5914aa98bf6 0x1dde3bb80069647 0x1a3bcc779000d 0x1e5c01340078ef6) (w 0x1e563ca80268ef7 0xd2013c79b004d 0x1e9401a47978f46 0x1e6e3d58050806b))) (q (q (w 0x5aa028c7a900a1 0x1fec13c416b8faa 0x11a642e846884f3 0x181224bc85f092d) (w 0x229430247a39152 0x1ea645386048f4b 0x1c4a302c8a30c09 0x235c38947ab91ba)) (q (w 0x1fee46d87128fab 0x1c4a42ec8df0e25 0x228443c471391c2 0x21e6450888290bf) (w 0x1f0a3cdc8a10f35 0x20e441047c39072 0x20e6482887c9043 0x206a3eac9050fa9)))) (q (q (q (w 0x23ec43f481b91f6 0x14647d805090fb 0x1fea43fc8fb11b1 0x23cc3da47fb91d6) (w 0x1f6e47987da8f6b 0x209a3f5c8f30fd5 0x23d43d7482791e6 0x1fb647a87ec8f5f)) (q (w 0x221a42bc8f510ad 0x23d4461488391ea 0x9e647a8278910f 0x1e32302c8f50c09) (w 0x238c3d8478d91c6 0x1ede47187b68f63 0x1dda3ebc8e30fad 0x238c3d2477791c6))) (q (q (w 0x216646488588f4b 0x1dea3bcc8c90ef1 0x23243cb477b9192 0x1ea646487a88f2f) (w 0x1a3e9c8930fa5 0x224c01a40079126 0x1e3e418878e806b 0x25fa013c831004d)) (q (w 0x20c639b89810ade 0xa54449c2150309 0x228e03988a1852e 0xaba452c63d0e31) (w 0xac07448a78a12 0x230e5c389549153 0x2542451c0091145 0x1ce418989530ade)))))) (q (q (q (q (q (w 0x29c15c48c39186 0x20c646188309193 0x230e48b808d12cd 0x235e4f4856f13b9) (w 0x242a46cc68513ed 0x241a164c2e10592 0x236e16489290596 0x2b246ec63d13f5)) (q (w 0xe42ea48df826e 0xd443a645d58bae 0x236646c89f88baf 0x23864bb8adf12b9) (w 0x25ba471c6ad0ce9 0x23ae2eb897116ae 0x23ce3a685d717b5 0x23d61a3835112bd))) (q (q (w 0x2d12470c8f311c1 0x128c1df48f38bf6 0x191c31144a3894e 0x25cc2eb898a91f7) (w 0x6b60d6862a920b 0x2d16173801103a1 0x2f6e16982d1120d 0x2f6c49482e71215)) (q (w 0x30e6046851497b7 0x30ee03c83330529 0x30f6214842d0e09 0x12d625d84b51475) (w 0x17942f18143027e 0x30fe4f88a0d1246 0x31064f8856f13c9 0x272a621c26f0555)))) (q (q (q (w 0x2732622c5ab0b5e 0x31144ed8c478b72 0x249c1638928988b 0xb4416e89449893) (w 0xd1c4cc4c499892 0x24b416e89489897 0xb8c16c8926989b 0x15f451d4c4d989a)) (q (w 0x1442627c5e5156e 0x215c2204c5189c2 0x19bc22a8c539446 0x157424985e3076e) (w 0x1384286856b10fe 0x26fc4f489cf13ba 0x2b64473887d04d2 0xd543a488ef113e))) (q (q (w 0x1c6c472874d06a6 0x288c3d7806a98ab 0x124c07b80430166 0x13cc2f2855f0a22) (w 0x253c2b584db0a1a 0x31544a6895312a2 0x1d343a4835506a6 0x29c443e8ad9113e)) (q (w 0x1c6c47388e511de 0x24e416e895498ab 0x288a62acc5518af 0x31544c14c598f8e) (w 0x13cc435888098ab 0x52407780f70abe 0x179455987970fa2 0x316e26d856b0bc6))))) (q (q (q (q (w 0x27ea62ec7cd0291 0x1f4262acc4518aa 0x21660a4844110b2 0x317e0a4877b0fa1) (w 0x90c3168189039d 0xb6c05b8723057a 0x25ac4cc8c5b0742 0x4f408b8353068e)) (q (w 0x17943a685d70102 0x1f8c43988990a22 0x1e823f1c4e10ad6 0xd4c5d74c618f6e) (w 0x122c3a685d718c7 0x316a632c50d0a22 0x225c3a68353068e 0x17fc1f74c6795b2))) (q (q (w 0xf2441d88430ede 0x3646338c6498d3 0x157c2ae806700c2 0x1f8c538887d16a6) (w 0x273c4ee856b09c2 0x26fc622893913d2 0x316406e47e392aa 0x31543f1898298b3)) (q (w 0x3156622874c8fc7 0x31a2632c26910fd 0x13c4030840d08ba 0x10361d9848509e6) (w 0x1f8e3f1834318a9 0x1d242498a5b07dd 0x1242b24c5586a6 0x52416d8bac98cf)))) (q (q (q (w 0xb6c0364c6985e2 0xc3c1468bad0082 0x9a42b8856d165e 0x179406b8c6898d7) (w 0x1ecc3e88c6b0abe 0x1d2424987970f3a 0x28d2634c12306a6 0x20415c4c6b81b6)) (q (w 0x31be322872298db 0x1c6a638c9d513a2 0xd4c51d4c7385ba 0x319a63bc35518eb) (w 0x27dc633c7770cde 0x1e84634872502ee 0xecc0918353068e 0x14443a687490926))) (q (q (w 0x21fc56c889f0a1a 0x23944778ab110fa 0x24e42758c7311ce 0x273c270826913d2) (w 0x27e432289f498f3 0x1c8c4fb8b570d7a 0x1bb263dc7490e4a 0x14f448d4247848e)) (q (w 0x31e463d89fa98fb 0x1f8c4fe895513ba 0x134a3f1cc4505d6 0x319c3d2449b8936) (w 0x124c63487a102ee 0x143428883b30c1a 0x23944778ad9113e 0xd543a4870d0e36)))))))) (q (q (q (q (q (q (q (w 0xb743a6834706a6 0x319e25484068f4b 0x1f22634c3510559 0x31e606f806d0f62) (w 0x31ee12682d506f9 0x27125c1cb8316e1 0x178a63fc9c316ae 0x2b944724c81913e)) (q (w 0x110442a8b2e95cb 0x32160c988f29907 0x321e2f1856d183d 0x7440e7815d033d) (w 0xc3c0bc82869913 0x323605082b89917 0x2832647c24d06f9 0x178a63dc94118f6))) (q (q (w 0x324e2b68c91896e 0x321c09f879d1075 0x5242f54c878bd2 0x325e273887e992b) (w 0x51c0624c998c02 0x12dc1e54c9b8022 0x321e0088c870832 0xfc46438c8d1235)) (q (w 0x25ac3be88411092 0x32644d684eb0a0a 0x227c476885104d2 0xb7438c88e711de) (w 0x1af436089dd0686 0x175c3a4835506a6 0x19044d64c878e9a 0x321e2908c87193b)))) (q (q (q (w 0x321c64fc5ab13b9 0x321c29189fa990f 0x12f435786e6990f 0x24e464387e29943) (w 0x328e1d383f0990f 0x27f4652c72513ed 0xd1c3a64c87990e 0x32a62748776994f)) (q (w 0x321e4f48c8712a9 0x246a655cb711241 0x137c3b74cad8a62 0x29e43b84caf89ba) (w 0xa2253cc2db00ce 0x20e4403855f05e2 0x19c3b8886710de 0x15ac26d826905b6))) (q (q (w 0x1d344df8cad1963 0x2cf2659c9dd13f6 0xf2259ec17702f2 0x327c6594cb5875a) (w 0x32de2b687749967 0xd4c1aa8cb118b5 0x227c4ee874d068e 0xb744df871b11de)) (q (w 0x9a46454cb99272 0x1dd265dc2dd1917 0x32e265ec5810afa 0x1f8c49c8cb3193e) (w 0x1abc51647e3990e 0x1f8e3f189e8990f 0x1d2a659c6cb0c45 0x123c63a4cb98d86))))) (q (q (q (q (w 0x1d343a480d908ae 0x21f4278855f0aba 0x136c38d88e714e2 0x17f42ff8a2498eb) (w 0x1f8e3f18954997f 0x1e8263cc04318f1 0x3bc122806d0f62 0xdf461b837f0086)) (q (w 0x2a82660c28905f2 0x1c9c4fe4aa1844e 0x2d5c4fc47e38fc6 0x331616e89fa9987) (w 0x9a41a383071981 0x331e0a485e69983 0x2ac440d87871981 0x1072660c8e711e2))) (q (q (w 0x10c06f4cc98022 0x1f1c3f681ef05fa 0x19dc22d867a9997 0x333e00881ce999b) (w 0x334614480f105f1 0x5ea097c12f073d 0x1a41444cd38fae 0x144266ac2690622)) (q (w 0x2ae41444cd789b2 0x1fea55cc067186e 0x273a61bc4dd0c02 0x267a66cc91b0a62) (w 0x27da66dc99d0d5e 0x266a66ec9f90d5e 0x14c448f4cdf8d66 0x2acc2f14ce193a6)))) (q (q (q (w 0x1f3c3ce8cbd19c7 0x1c6c4fd4ce58f9a 0xbe455082f699cf 0x201c4788ce699d3) (w 0x33a640d8ce899d7 0x33b6491871b11ce 0xab460b8c610125 0x33bc674880a99df)) (q (w 0x9a466a828900c2 0x33bc02482f899d3 0x28bc40c82ad19e3 0x33a61348ce90ffa) (w 0x13c2679caa71039 0x2a0a1e2c4dd078a 0x1ddc67ac4df00c2 0x288c5978cbd078a))) (q (q (w 0xd4c67bc79d0f42 0x1d243a585b50b66 0x239c5588cd514e2 0x89c17f4cf98e36) (w 0x1ddc3e587a101be 0xeb443f4cfb8ef2 0x33ec26e84f119fb 0xa1427a4cfb99ea)) (q (w 0x89c3d183ad05ee 0x288c43f86c30d8e 0x15f465e8b3d0f32 0x29c40bc817704d2) (w 0x5dc1348cfb1036 0x2ac466a881b14e2 0x16cc2da874b11ce 0x33da67dc71b0e9a)))))) (q (q (q (q (q (w 0x33de38d88e714e2 0x21fc27a83ad0f45 0x33fe1138a3a8f47 0x3406110822b0395) (w 0x19043e4878d0029 0x72417f81cb01be 0x340e11082270456 0x58c00a82510391)) (q (w 0x17ac17f84b70976 0x1f1c65e814901be 0x1e2c3e687f5165e 0x340c67b879d1446) (w 0x1d2c3a685b50b66 0x227c47687831036 0x1846458cd511de 0x239c558828b00ce))) (q (q (w 0x313a67bc2690e36 0xf2627cce50292 0x174401e4ce5880a 0x2ae2681cce50a3a) (w 0x1d1c6274ab9860e 0x33ec67c835506a6 0x3354477889f02ee 0x1c6c4738ab11916)) (q (w 0x341667d8b3099f3 0x318a683c3630079 0x5c40f84c6386aa 0x3426024809483e3) (w 0x342e26e84df0ee5 0x27b2686ccbd0ee2 0x27b2687c9ef0d5e 0x16bc66b4d118d7a)))) (q (q (q (w 0x2cbc1e287729a27 0x3456032805f078b 0x32f468a8d0b1505 0x2b0a68ac79d1446) (w 0x1940634ac38c8e 0x2564357895a9a2f 0x346e25a85e29a33 0xf163ce83c51445)) (q (w 0xf14671c5b319c5 0x322c144817700c2 0x9a41898bad19aa 0x2004435835306aa) (w 0x2e1c480889f11fa 0x32344eb4d1d8afe 0x52268fc3430b5e 0x8443e6834101da))) (q (q (w 0x12241ce83a10f3a 0x17943a485e3027a 0x25cc4918d1f0913 0x347416e82db1342) (w 0x15fc5c38901113e 0xd541a1873305d6 0x34861a3835306a2 0x37c691c1ef05f9)) (q (w 0x1f543e287eb0c02 0x13b459787950eee 0xa24233817700c2 0x1ce465d8bad19aa) (w 0x2a2c558881b170e 0x9a418988e711ca 0xb7438d8d2585ba 0xd542a98d2113e2))))) (q (q (q (q (w 0x32344994d2186a6 0x2cac48384890b5e 0x23f44808aa7113e 0x24a4496857f170e) (w 0xbac69089371282 0xd441aa83430e66 0x1f52690c34706a6 0x13642f1850d081a)) (q (w 0x21ac1348cd90b5e 0x240444f88fd15ba 0xb6c2bf8b8711ee 0x2b3a66cc9391a3a) (w 0x124c2864d1d8b82 0x2a762e08a9c9a4f 0x27a23d5c8b10f55 0x33663f18d2119b2))) (q (q (w 0x348626f806109e5 0xa3427981771a15 0x37c695c0691a53 0xc4c51187c71a42) (w 0x23f4400886b04d2 0x37a696c57f170e 0x9a466a828900c2 0x24e42a98d2c9a5f)) (q (w 0xa32696c5b30b6a 0x19c40f74d3180d2 0x34d629889929a67 0x1d2c3a682271a59) (w 0x23dc40c82f905ee 0x9a4189857f170e 0x206469782f89a5b 0x9a447e88f71002)))) (q (q (q (w 0x7f453187fc9a6f 0x16245978a639916 0x34dc5c387390b0e 0xc4c3cb879d0f96) (w 0x34e65518d3784d2 0x5e406f80610519 0x5a433881ef0042 0x1fec40c82f905ee)) (q (w 0x9a447e88f71002 0x336469689e89a77 0x4642f24cd98fc6 0x2acc0a485e89a5b) (w 0x1e5c3e685b31a7b 0x34fe44d87cb0f8a 0x288a540ca811975 0x34f644d87cf1a7a))) (q (q (w 0x1dec02187cb01bd 0x35061348c8b0512 0x34f26a1c6b90d25 0x322c3ba8a230b66) (w 0x351638d88e71562 0x351e27280490a21 0x35126a4c1771469 0x35161a3835306aa)) (q (w 0x16cc0f787930e91 0x1e6417e8a230fe6 0x322c6a081770eea 0xd541348313175a) (w 0x2e1c2c18c1d06a6 0x154c6758d4b903a 0x339e5538ce699d7 0x67c0e74ceb99d6))))))) (q (q (q (q (q (q (w 0x1af4128819f8c86 0x1fec33882fc8c87 0x332c03680470086 0x35363cb8a230f66) (w 0x23f26a7c6c103dd 0x33ae6758ce799ce 0x26e26a5c8fd1a95 0x33826a8c9130a62)) (q (w 0x288c3ba868d0e56 0xd4c1aa85b30b5e 0x182430781ca99c3 0x400187d50c0a) (w 0x80417e80df009e 0x1dd43c9817903fa 0x30741a9835504d2 0x2e1c2c183130e72))) (q (q (w 0x338469e87490c1f 0xd1c1a983551a7e 0xc4c39c8c1d103a 0x1ff447e8b870b06) (w 0x154c6a588030f06 0x37c6848c2299c3 0x1ee43ba81fd05fa 0x17843cb8a230f96)) (q (w 0xd5413485b30b5e 0x183a611c35306a2 0xd543cb8a230f96 0x1cac4e1460f86a6) (w 0x1e6446286929a13 0x7240c482be9a7b 0x31c428a8081016e 0x34f40bc82010a46)))) (q (q (q (w 0x1cac4b740b78686 0x1ae42f48d09016e 0x183c5598acf0926 0xd441aa85530f26) (w 0x2e1c2c18c1d06a6 0x1d2456c83130e72 0x1ce460e85531846 0x33845c385830626)) (q (w 0x1ff440287830f82 0x226c47e8d4b1006 0x7ba05bc553103a 0x227c55a41c98cda) (w 0x16cc0e482fd103e 0x1b4023879d0ff6 0x1fac3e787b30292 0x350459787750ef6))) (q (q (w 0x2e1c60e87390b06 0x322c1a3835306aa 0x2eb40bb82690512 0x67a307c3131002) (w 0x12dc2fd8251002a 0x11c2f587fb096a 0x332c03681490b06 0x1fe445b878d0eea)) (q (w 0x288c3d987d10fbe 0x1f943cb80350f42 0x5dc13482891916 0x67e1898801175a) (w 0x2acc2c18c5f0bd1 0x67c55ac5b319c6 0xd1c1a9835106aa 0x23dc40c88011916))))) (q (q (q (q (w 0x67e3078901113e 0x31c6291853d1229 0x3dc2f285af1aa2 0x240444f819f0b0a) (w 0xa2438a85530c1e 0x67e400831304d2 0x1d24307c7931a85 0x1e643ce88c50b66)) (q (w 0x2e1c39c8583165e 0x3044645835306aa 0x338618982691002 0x10dc34586010ce9) (w 0x288c3bb87751996 0xc4c2d987470f42 0x10de1a9835504d2 0x1fe445b86431995))) (q (q (w 0x2ec25a84b70fbe 0x17942f180351446 0x9a4189858319c6 0xd1c1a9835106aa) (w 0x353c3ce40bb8e92 0x350459782fd0fd6 0x227c21b87490176 0x23dc48088bf1032)) (q (w 0xd4c1aa8ce111fe 0x5dc64587e50e2a 0xa2402e8c11175a 0x2ee18982691002) (w 0x33ac2a980b7033e 0x16bc29289d6816f 0x190e0bc828c833f 0x1f8c66c8cc5016d)))) (q (q (q (w 0x1ecc000806c916f 0x288a670c7971a9a 0x144255ac775156a 0x31f2020c04109ca) (w 0x2dc45b89bf05b6 0x2ad205bccd90fc6 0x1ce45d68583040a 0x2ac444f8b87183a)) (q (w 0x1c6c47388ef1516 0x231430748b78626 0x1dd43cc87491446 0x2eb42c182051846) (w 0x1f045c38c1d0e72 0x23bc5458ab11036 0xc4c45b871b11ce 0x183e1a3835306aa))) (q (q (w 0x22de2d785251265 0x1454286804d0121 0x308e2c18c908123 0x3246480889f0bc9) (w 0x298a05bc0b71271 0x1aec3494a6384d2 0x288c462874b0d86 0x160c53187750f32)) (q (w 0x16d41898b870e72 0x1745504a638b66 0xa2417c82f70e96 0x23f447b88011032) (w 0x16d4134831314c6 0x287c6084d3f8b66 0x20646684d43983a 0x307447e88f71002)))))) (q (q (q (q (q (w 0x3536531874c99a3 0x1f243d88d3f00d9 0x1d3402185b501be 0x200440c828905f2) (w 0x1f266a688fd11ee 0x353e2a982690626 0x3346134831319a1 0x33446a64a6394c6)) (q (w 0xc4c66887c89a9b 0x248a3e4c55304d2 0x67e2d78c71033e 0x1f2416e82db0e9a) (w 0x81467f47c9937e 0x206c5d682f70e96 0x33fe13488e71562 0x1c6c6a9c5231281))) (q (q (w 0x2e1c39c858319fe 0x16cc2da8cd10626 0x2a826aac5af1266 0xbe417b874b0086) (w 0x23dc40088190512 0x16d42d98d5511fa 0x2a8666882690626 0x1d326aaccd30f29)) (q (w 0x22dc4834aa19542 0x16bc4998d5305be 0x1f244988aa10e9a 0x33642a987e3016e) (w 0x18dc3d487d4816f 0x1c640008003009e 0x201c17e88f101be 0x322c0fe868d0ffa)))) (q (q (q (w 0x222c44487c5004e 0x9a4189858b110a 0x1ffc0e847a988ce 0x1f260bc8c8b0402) (w 0x1ffe2c5877b1111 0x3fc6088ac1018d 0x119c3e487ff01f6 0x9a41898b870e72)) (q (w 0x2de05b89e8910b 0x288a444c11f1a81 0x105a2d6c1270b5a 0xf2a20bc4b107c6) (w 0xf8c20b850d0756 0x37a20bc5ad1446 0x289208ec11d0092 0x1f322d6c48f076e))) (q (q (w 0x179c45bc1490f3a 0x19bc1db8c8308aa 0x1d242ae87fb091e 0x19c4ee85ab09b6) (w 0x227c66a8c8b0512 0x23dc48088011072 0xc4c2bf8b8711fa 0xd1c1a9835504d2)) (q (w 0x16d469b4aa1937e 0x1d2c3a68aa3044e 0x2e1c47b881905ee 0x2a8454489bb0afe) (w 0x26b2550c2690626 0x2b0648d89cf0a5e 0x1dcc22a84e70ab9 0x338c2f18a230eea))))) (q (q (q (q (w 0x339c5c34c838b56 0x245a66cc9dd0ade 0x2ee6a5853d0176 0x17943ce80f718b9) (w 0x240444f8c5d99c6 0x1746414ce7970e 0x20e444f8ce71a86 0x16ac5c388f71202)) (q (w 0xa240bb80bb0ade 0x9a41898bad1916 0x33641a3835306aa 0x20fc20b40bb9542) (w 0x443e487750f2a 0x18b42918bb11396 0x15bc29e8723122e 0x20c45c38c1d08ce))) (q (q (w 0x201c4288ad91206 0x1c5405d88030ffa 0xbac1aa835319b2 0x277205dcaa109d6) (w 0x1f8c05d84179512 0x155c3a640bb816e 0x1f26473881b05f2 0x16b205dc0bb13d1)) (q (w 0x1843fd855d02c2 0x2cc62845ad89b6 0x241c29185e51266 0x25042d689310a7a) (w 0x2eb414487490e36 0x2b745538839113e 0x23f447b89011002 0x2a245c3835506a6)))) (q (q (q (w 0x24dc49a856f0b56 0x9a43f183130176 0x11542f340bb816e 0x216c3e884410292) (w 0xedc06b877d0f2e 0x157c3a4848f0cde 0x1fec41c889f0aba 0x2e1c47e88f71202)) (q (w 0x279462084db0b56 0xd4c1aa8269138e 0x179e2bf8c0688ab 0x1224550c5311889) (w 0x21625d8c995122e 0x13c42f285e308ba 0x123c33783b701ae 0x136c3fd855d0abe))) (q (q (w 0x16ac435835504d2 0x2164244899090b3 0x227c5d885ab0e92 0x23f447b89011072) (w 0x1ccc22a85e7170e 0xd4c1aa834305d6 0x240444f848888ab 0x1ccc62089a1170e)) (q (w 0xd4c1aa834305d6 0x1f8c05b8455033e 0x2ec16a82dd05b6 0x2dc3f1845518fa) (w 0x2ec16d82d505ba 0x2a843a6419f93d2 0x2a244f2891708ab 0x27c422a891890b3))))))))) (q (q (q (q (q (q (q (q (w 0xb7416d819f10b2 0x12220cfc0bb016e 0x11562d584db0ee2 0x24d42d582df0911) (w 0x3142244c92d126e 0x148c2f289330172 0x12244a0853d120e 0x2b7444f84551262)) (q (w 0x23f4480892d10d6 0xd0c1aa8353068e 0x15bc2d58a89170e 0x2ec0cf8937126a) (w 0x2dc17587e30e66 0x2e60a3837e816f 0x11ac26940bb861a 0xbec13b80de833f))) (q (q (w 0x118451d42fb85ee 0x1cdc2f18ce3062a 0x1d341a983550e76 0x1226072800e88ab) (w 0x2ea05bc0b712a9 0x9bc63447e3868e 0x2acc249841a90b3 0xd541a98a229543)) (q (w 0x91e35d82469763 0xc5439c81fd05ed 0x14bc39389b6980f 0x243c3ae89209883) (w 0x12dc6208c69924a 0x1f340a485eb096a 0x16d45d8879d0eea 0x31061a383530b66)))) (q (q (q (w 0x12d463ec7cd1929 0x339e25a8c9499b3 0x1d743ce8cd913a9 0x16d462089d91326) (w 0xd1c1a985af0b66 0x946a28d1e9883 0x28343ae89a099b3 0xb7450889b5097a)) (q (w 0x1f340a485eb19b2 0xd4c2d985b50f3a 0x2a0266cc89b068e 0x14bc66c4a8185ba) (w 0x351266cca811246 0x9466c89d705ba 0x310644d85af1882 0x323266cc3bd001d))) (q (q (w 0x291c66a4d4b8686 0x275a6a9c2dd0e36 0x16bc6a989231a96 0x31cc68f89229aaf) (w 0x355c6204d1f954e 0x33e467b4c419a3e 0x1e7463e4cf785ba 0x1d7450686bb097a)) (q (w 0x33dc50889a1136a 0x16cc2da85530a5e 0x31f467b89d698fb 0x348263ec5af0aa6) (w 0x1f1c06f8d2f14ee 0xdf417c82451446 0x9a463e830705aa 0x20742d985b50aa6))))) (q (q (q (q (w 0x33b263ec89b106a 0xb7467a8cf7060e 0x154c1348c7d1246 0x284263ec5b30b6a) (w 0x31f46a98ced8e4e 0x2a9c63989fa98fb 0x2dc620874b18fa 0x227c6274c41937e)) (q (w 0x354c627cc7311de 0xd1c1a983551502 0x1cac5044c7d8e9a 0x26843ae8a0d16ae) (w 0x1d341a38c7d1422 0x1d743958c7e99f3 0xd1c67c89c91322 0x310605b8c410e9a))) (q (q (w 0x31fe2d78d4b1265 0x1e2c42880130835 0x1aec38b879d11da 0xf1267cc4bd0c76) (w 0xbdc0af81f9044e 0x2ac440d8b3119aa 0x33d438d88e714e2 0x1d744968c4d060e)) (q (w 0x31fc3a58cf9127e 0x147429783dd125e 0x16cc2d789330142 0x241c13485a70b6a) (w 0x2d5c395893c98ff 0xd1c496875d127e 0x25044988c7f0e9a 0x310605b8c411286)))) (q (q (q (w 0x2ac414581771a29 0x2cac54088e714e2 0x31fe03382db04d2 0x16d42d9835313f6) (w 0x2ac467d828a99f3 0xb6c1348b2b11ce 0x154c4fd8cfb80ce 0x2ae61348ab89a2b)) (q (w 0x2cca67cccf91a29 0x26fa599c2690622 0x338a67cc93919f2 0x2cac63f88ef113e) (w 0x352e0bb828a9a3f 0x226c43588011a1a 0xb6c03380b1187e 0xbf401080de987f))) (q (q (w 0x137c685881903ca 0x5e46458a790ffa 0x2ec43e38c3f061e 0x26843ae8a0d0d72) (w 0x1d241348d1f1422 0x1d341a3835306aa 0x2ccc68d4a7985b6 0x23bc4e28ab1113e)) (q (w 0x2cac540875d11ce 0x29e44e489c71322 0xd1c1a9835505b6 0xc3c25a4c3f8e9a) (w 0x227c66a82890bc6 0x239c477893f1562 0xb7c59580670eba 0x250c4a08931125a)))))) (q (q (q (q (q (w 0xd541a98347187e 0x2dc6208cf90e9a 0x3252620c55304d2 0x35144b887cd0976) (w 0x23d44ba875d0f3a 0x16d41a88353068e 0x23bc44f8aa70b66 0x33da64ac2dd18e6)) (q (w 0x31cc4738ab11a0a 0x354c64a8cf785ba 0x20346908cee992b 0x5242f5889b10d6) (w 0x1aec3ce84b50f9a 0xc3c4d0875d141a 0x28b467483070622 0x28444b983510586))) (q (q (w 0x16d42a98269192a 0x1f364df85af0b66 0x16d463f835319f5 0xd4468a4c958b66) (w 0x33a62a98c9512e6 0x1abc06f81ef05fd 0x288c4e287c70fda 0x305c3ae80850316)) (q (w 0x264459982ad1886 0x3304558881b145e 0xd4451688e711ca 0x271c4b18b2b1502) (w 0x1f3416d8ce91392 0x16cc2da855304d2 0xa2c0ae8d0a8f9b 0x305c03387711446)))) (q (q (q (w 0x2ac45178cef1886 0x33d447388e514e2 0x312438d8351145a 0x1f344a089311252) (w 0x9a42da85b30b5e 0x258c61f8c7c8f9b 0x1f342eb89051252 0x154c05b82eb1882)) (q (w 0x32f45d88cf68f9b 0x33b42d985531502 0x30fe3f681ee920b 0x1c9c4e44c419446) (w 0x32546764905920a 0x119c3ba4cc18aa6 0x1d1c5d886e719d3 0x241466089be99db))) (q (q (w 0x24143938942920b 0xd545408c4e920b 0x313e3a6834706a6 0x17a41d984bd18a9) (w 0x27ea62ac89f0a1a 0x17a2627c581189e 0x303a660c149096a 0x32ec6608cf58622)) (q (w 0x23bc3e88ab1113e 0x1ae438c879711ce 0xb743ae89c50c7a 0x313c4e489c71322) (w 0xd4c1aa874904d2 0x1e8a627c74d068e 0x1e6456786c1167a 0x2ac4145817718fe))))) (q (q (q (q (w 0x2cac54088e714e2 0xd4c1aa874904d2 0x1e8e03382db0e9a 0x26fc2c0857d13f6) (w 0x206c17e4b3d989e 0x2eb469788e703f2 0x313e18782690e36 0x23bc43f8ad918a9)) (q (w 0x1d341aa88e711ca 0x29d262ac7490d66 0x1b9431185e907ba 0x136462a87170c5a) (w 0x241c0a48c8d1266 0x1f441a386ab0686 0xd4c1aa86b90f2e 0x24ec2eb89290e9a))) (q (q (w 0x313a372c7490d66 0x1b9416f8b2b148e 0x1ae451187c7197a 0x24b42c0875d127e) (w 0x2cf44a189411262 0x1d241aa8353068e 0x154c3e689050e9a 0x17aa372c269016e)) (q (w 0x1d740a489e3096a 0x1e5c4ca8cbd0fa2 0xd4c1a38bb1113e 0x31cc6a98cf711de) (w 0x26ec4f28c951502 0x16d42d9893513ce 0x115c22047cd8b56 0x21f4278855d075a)))) (q (q (q (w 0x226c44c886b0ff6 0x215c482c4db18b6 0x28345ab86b91762 0x28444f289a10eba) (w 0xd543a4826918fa 0x24a63a6834706a6 0xb746398aa71a89 0x15ac2c0857d13ca)) (q (w 0xa22494c74d1252 0x9a46608c5d0622 0x1ae43cb87d1068e 0x1d341a983550e92) (w 0x29d42b88cb694eb 0x23bc558889f1976 0x1ae438c8bb111ce 0xb743ae89c50c7a))) (q (q (w 0x27244e389bb1322 0x1d341a387491252 0x16042be87a28ae3 0x1d346588a7913ca) (w 0x12d42b685e28f47 0x1ae45998bb10eea 0x23bc4e28ab1113e 0x2cac3ae8a8111ce)) (q (w 0x27244e389bb1322 0x1d242b882db0f46 0x1d341a3835306aa 0x241416f8b6e8ae3) (w 0x2d5c35c8bb110ae 0x136c2b5875d127e 0x24d44a08931125a 0xd4c1a385711286))))))) (q (q (q (q (q (q (w 0x1f343a6874906aa 0x15c613480b70dca 0x13c42ff83c707dd 0x171426c851310fe) (w 0x1dd400288471122 0x318c1e287a10f2e 0xd441aa8a711762 0x117c3ba400586a6)) (q (w 0x27a2372cbb119da 0x14944ea45718ae2 0x14944c947a398d2 0x33d2482c90f0f9b) (w 0x1d743e6492984d2 0x1e8e1a38c690f46 0x1f364c7875d1365 0x16ac4a0c72713b9))) (q (q (w 0x106c651841c94f3 0x29e44fe4b3d8022 0x24a43e88cc096df 0xd4c1aa8a750f2e) (w 0x1d2435c874d068e 0x264c3ae89d494eb 0x1dd42b689dc989f 0xd5425a8bb10bc6)) (q (w 0x1d243a686b906a6 0x2ccc477889f1502 0xb7459588e71562 0x13843d2887e8adb) (w 0x239c43e8ab104d2 0x1d744f14c559656 0x14846274c5b932a 0x1d341a384eb18aa)))) (q (q (q (w 0x2a846498c76989f 0x313c3e686410022 0x227c599856d18b6 0x23b44778ab110a2) (w 0x2dc5958a8111ce 0xb743a683470e92 0x227c65d8a748adb 0x1c6447388ef1562)) (q (w 0x1e923e6c2dd0c7a 0x239c43f8ab110fa 0x1e8c62d871b09c2 0x2dc393856d0f9a) (w 0xd1c2b884eb04d2 0x15b616e8b6f0e9a 0x138c43f83b30a19 0x30a1d9c0870ee6))) (q (q (w 0x6c431545718102 0x19040088aa08f47 0x179467188b68f4b 0x29d625a8cc68f9b) (w 0x15b64fe856d1271 0x2822627c4410ac9 0x1d745068b570e4a 0xd1c2b68a111342)) (q (w 0x15b605b8b6f0e9a 0x2dbe2af84590ac9 0x18ac36a86d70079 0x31402e80948daf) (w 0x1b9a62ac011160a 0x27a262dc4b90d0e 0xd44521456d8ada 0x2dc407d85e898d3))))) (q (q (q (q (w 0x100c0074c7d897a 0x324e1b18ce498ff 0x15bc64acc2b170d 0x1d3467589dd1947) (w 0x13ac6758d4e9963 0x16ac4ee8ceb19a2 0x3252658c56d1962 0x32c44df4c958afe)) (q (w 0x33fa658c56d192a 0x2a2c5c387390b06 0x1c6c668831311ce 0x183c3a68aa30b6a) (w 0x328c49a460f8aa6 0x15b62b68cb10c1e 0x15b4307c2dd1271 0x1dcc5d8456d93d2))) (q (q (w 0x15b62b689fa9947 0x190e134830f0c85 0xb6c5998c8b0ee9 0x106c1e183f09963) (w 0x31f40a44cb79992 0x29d263ec4bd0bd2 0x288c3cb8cbd0fa2 0x1abc6658a2294eb)) (q (w 0x5dc09085ab0d76 0x1d343a58aa301e2 0xa245d68c8b05f2 0x20d441988011036) (w 0xc1c16a824d06fa 0x1d544fc8999068e 0x32da65ec2690eb2 0x13642864cb78022)))) (q (q (q (w 0x2dc65e89fc9983 0x2ae265ec9390ada 0x1acc4fa4ab985ae 0x1a445974cc793f2) (w 0x2e1c39c879d0b06 0xb6c6a1831311fa 0x33ae1a9835504d2 0x332c2c18c81103d)) (q (w 0x350c5d884b51962 0x9a4144835306aa 0x295c0bb8c8b0626 0x1cac4fb481f85b6) (w 0x32063b189f916ae 0x33b617e817703dd 0x9a407b80ef051a 0x320405b40ef8042))) (q (q (w 0x5dc6414c818ada 0xa2452b8c8b00ba 0x24044008839113e 0xd541a988fd11ee) (w 0x278c2b78a89170e 0x9a416d8d430626 0x2e1c5bd85e29907 0x12d440f856f16f7)) (q (w 0x350c67588011916 0xd4c1aa826905b6 0x1d343a48b570d72 0x27e225ac7631906) (w 0x207e05b856d0ec6 0x160c641c69118ed 0xbac5c38c1d1062 0x26a43e88c7c9063)))))) (q (q (q (q (q (w 0xd542b785390f2e 0x20c4480889f06a6 0x179407788b698fb 0x227c63e8bb10fda) (w 0x23dc48088011032 0xdcc189883111fa 0x32f464080b7096a 0xd4c1aa8b570ada)) (q (w 0x207c3a486b90e9a 0x16bc29189d481df 0x1740bb8436896b 0x200c46986ea903f) (w 0x31dc658824b0d22 0x160c2ef88319762 0x9a416d8d430b66 0x16ac21b4c7d8e8e))) (q (q (w 0x295c645805d02ee 0x200445f88190512 0x2e1c47e88ff11ee 0x9a46a1831318fa) (w 0x1abc0f7443785b6 0x1f2c3f8874b0d76 0xbdc02e817701be 0xa2452b8c8b05f2)) (q (w 0x23f447b88011032 0x350c25a843714c6 0x1d8c189826905b6 0x1ba221bc5b50b56) (w 0x31c225ac24b0d22 0x2dc07784370b5e 0x1432077c56d197a 0x312c3a6443789c6)))) (q (q (q (w 0x350c2d58d3e8fe3 0x2412531c26905b6 0x31e417c490585aa 0x23dc40088190512) (w 0x24146688d4d11fa 0x16d42d78c4b14c6 0x13ac07787f10b56 0x3be65e831304d2)) (q (w 0x222652b888919d9 0x1a44482ca9b18ed 0x1ce42c1857f138a 0xb6c6a18313170e) (w 0x19c4df4c7984d2 0x31e447e88010512 0x31e6189826905b6 0x31f65c3857f137d))) (q (q (w 0x15fc63b86b91389 0x1ae46704c818b06 0x1a44df4cd1938a 0xd4c1aa8cd099c3) (w 0x33ae35c89f899a3 0x2ec46658c370ee5 0xd54668806119d6 0x1d24134831306a6)) (q (w 0x9a4400828919c2 0x16b44df4cd18626 0x322c0bb8cd10ade 0xd4c1aa8a570512) (w 0x23f440088391032 0x23dc3a482690626 0x161464045ad98fa 0x33ac53a89f89903))))) (q (q (q (q (w 0x1d241a3835306aa 0x13cc6858bb094eb 0x32d427b4aa19542 0x21ac41e8d0b0ff6) (w 0x32d46758bb0996b 0x7140e181771542 0x29d40118069051a 0x213c4358c81137e)) (q (w 0x9a418988fd1002 0x31f4480889f0e92 0x1b402089b88387 0x1ae45d887af191a) (w 0x15fc4b189c51226 0x190c62e83510686 0xd4c1aa81c30042 0x23f456e8801068e))) (q (q (w 0x31f4480889f0e92 0x2712020cc790b5a 0x160c2bf85df1062 0xb6c6a187470b66) (w 0x322c40f41c384d2 0x22fc40c8a570512 0x23f447f88f71002 0x16ac18981c3170e)) (q (w 0x70e13482db1a86 0x35420e2ca1f0511 0x14c44ea45ad8afe 0xd1c67345df9242) (w 0x1e5c3e88901113e 0xd5403485b306a6 0xeb4278481f970e 0x79468587770ff6)))) (q (q (q (w 0x1a406f82fd103e 0x1e843e38d2900c2 0x16cc1a983551762 0x200447b881910d6) (w 0x9a41898b8711fa 0x35442d585af0bbe 0x1042d781c30b5a 0xb6c58e40418ec6)) (q (w 0x31742d78d348387 0x243c6718bb11a52 0x21ac400889f0386 0x15fc5c388fd1202) (w 0xd4c1a380411322 0x106189826906aa 0x1d320f2ca1f170d 0x16bc6a845ad94c6))) (q (q (w 0x34c22d6c5ad0e9a 0x137c68580df02ee 0x288c3f987cb1a76 0x23f440080350f2e) (w 0x206417b822705f2 0x1d2c2efc26911ee 0x16b42bf8b87103f 0xc4c3a685b50b66)) (q (w 0x2dc07780411512 0x10649c8cbd0ada 0x2de51186af187d 0x1d2c0bb8121044e) (w 0x1044f440ef9546 0x161c2c48c828083 0x1d245c387390d72 0x15b618988071206)))))))) (q (q (q (q (q (q (q (w 0x1fcc18982691111 0x12fc37545ad8f32 0x12d4348824b0c7e 0x21842c3858918ee) (w 0x20c61aa83530f3a 0x73a0e4c1690391 0xf7c0484889843e 0x10da3dac7b50ede)) (q (w 0x136c278443787be 0x178c08d85ea917f 0x2e61a380b894c7 0xf5253ac04112a9) (w 0x184a550c3bb08da 0x341a61fc5ff031a 0x1a3439c4c5d86ca 0x31dc46683150d92))) (q (q (w 0x1b261a983550efa 0x1ce2466c0a7001d 0x31e61288201062a 0x322263ec2050e71) (w 0x1e843fa87dd18f2 0x8ac0e74c798f3a 0x1a4439c4c818442 0x1e5265ac3151907)) (q (w 0x1cea65ec3cb107e 0x33862c28cd1862e 0x339e2c1868f0e6d 0x33ae65a8ce1165e) (w 0x1432676c2e10fc5 0x229267ac6110e1a 0x33de5088a0f05ba 0x31ee4d0830718f5)))) (q (q (q (w 0x33543728d210009 0x17045588a7104d2 0x19c27a40058b72 0x323e1838c8e99f3) (w 0x3bc17b4cfb9332 0x206c6458bad05f2 0xc1c41a88331002 0x1c9c4ca40ef98f6)) (q (w 0x27ea67fc3470b72 0x16e44a04d05914a 0xb7416a89a09a0f 0x21fc0b381cc9a1b) (w 0x106c1d9850902ee 0x53425c80c518aa 0x9a40088b331962 0x59e558863d05ba))) (q (q (w 0xf74284c6610c45 0xd543cb87b90122 0x276262aca0506a6 0x249462a8d158a56) (w 0x288c3dc87d102ce 0x1aac35986b90f2e 0x175c3a4835506a6 0x28441b985dd0e9a)) (q (w 0x1e0c47389b7141e 0x239456c88ed10a2 0x315667b88ef0f82 0x12e437384651991) (w 0x31268dc74718ee 0x32c40a684b91752 0x1aec3cb8a230fa2 0x170c2e08d1b0e96))))) (q (q (q (q (w 0x2ea659980111916 0x347e55984910835 0x46c3cb87d10299 0x2724697c067160a) (w 0x346c3a586bb0a3e 0x2ccc5d489d91a3e 0x322c31e85dd0022 0x14dc4e44d3585ba)) (q (w 0x1649285dd000a 0x1abc69dc72b1415 0x16e44f380050e96 0x2ac46458a0f0c7a) (w 0x34d44928d1505ba 0x214456c87c118aa 0x23944778ab111a6 0x33dc4db88e711da))) (q (q (w 0x3156653899e800b 0x1e5c3dc87d102cd 0xd541a986b91762 0x1f043a685d70e92) (w 0x263c3c1885115b2 0x239c47688e511de 0x264a0b3c8a5194e 0xf740488d158a56)) (q (w 0x266c3cb87b90a12 0xd4c35586b30d72 0x1d342eb874906aa 0x59c472890f15b2) (w 0x315465389a1114a 0x37a0b3cd0d0bba 0x1fcc3e581ef1932 0xd43cb8a230ee6)))) (q (q (q (w 0x48402180f1044e 0xbdc551874b02ee 0x322c598828905f2 0x1c644738ab11036) (w 0x26cc1a383070c82 0x34341348a0d133e 0x4468f8d1a844f 0x142631e8347131e)) (q (w 0x264c28f8d2f1321 0x323c35d898f1752 0x2ccc2848aa30e96 0x21443e087871916) (w 0x23bc4788ab111a6 0x18f445288e711da 0x48405b45098bba 0x2a8c3a581770456))) (q (q (w 0x73c64582f905ee 0x1f94400881b03a2 0x4463d88351066 0xd1c183824d0c7e) (w 0x9a428489a1136a 0x345205bc2271a1a 0x14261a3890f19fe 0x1dd41e3857309e1)) (q (w 0x288c44885c509b6 0x142467d47978f2e 0x142645288f10f0e 0x14244d0834701dd) (w 0x2de0b38227016e 0x34c2077cb571949 0x28d20b3c2690622 0x157406d80d70ae6)))))) (q (q (q (q (q (w 0x9c43242278aca 0x3bc4fe4509897e 0x87412847b993f2 0x31da0e6c1d1039a) (w 0x1e2c00a41d188ba 0x876357874a802b 0x1f964df8521139d 0x9a403080db0f35)) (q (w 0xcdc2d0479b89b6 0x1b945918ac09123 0x1c944fb86af0e96 0x1c9c4ee85bd09b6) (w 0x23b4469863d0816 0x2ac43f28cd51976 0x341c16e88a511ce 0x1ee44fc89fb13fa))) (q (q (w 0xd1c5528c8e8dcb 0x1f9650789a319ee 0xe72506c8531009 0x1aec3a54ac182b2) (w 0x273a62ac3531663 0x4448d8c7b8a56 0x177466a87971a3e 0x26b44df8cbb05ba)) (q (w 0x1d2c1aa89cf0a3e 0x341c62a8ca50d5e 0x23b45388ab110a2 0xb7431e88a511ce) (w 0x3be53a80ef13f6 0x27e407780051421 0x163728a7506e6 0x1f946868269016d)))) (q (q (q (w 0x29d437280051a1a 0x173c2e6803c800b 0x160028938816f 0x1d245ab86b313fd) (w 0xeb40438d4881df 0xa2c5998c8b078e 0x20043fd84f50186 0xb6c134886b0f7e)) (q (w 0x1b9600884d900ce 0x316a3d3c7a70b89 0x288c65886e511a2 0x315448d89bf135a) (w 0x3ec2c647e58d5e 0x2ca462d8883160a 0x26fc4d68a2300ce 0x29ec3e08c551236))) (q (q (w 0x1f94401880511a6 0x16e42ee8ca50d5e 0x14d42a185c30b82 0x14fc5838b0d0a7e) (w 0x16364fe85dd13f2 0x1ee23f2c347191d 0x160028a750b1a 0x21722c6c2d71639)) (q (w 0x1449c47b994f6 0xf9c1f186c8800b 0x14343a480ff0af2 0x23945458ad9170e) (w 0xb74320871911ce 0x23c468246c989c2 0x20844814883900e 0x2c7641c855c9043))))) (q (q (q (q (w 0x15ec63b4c8f91ee 0x161c63b4cf78af2 0xeb43024cfb8b12 0x23f443587fb09ee) (w 0xa340bb8cfb170e 0x2ec418982690c86 0x2e1c65a8cfa8c0b 0x24a43478c768c87)) (q (w 0x239c5458b870e72 0x1ae46458313114a 0x34942ba8c7499ff 0xb745408c731aa6) (w 0x1d2263ac35306aa 0x331444189fb19fe 0x220e00289f90e9a 0x18447e8c6310e9))) (q (q (w 0x1acc35c86050c86 0x13641a8874916ae 0x34943d4456d8ada 0xd541a98c770b7a) (w 0x2ac416e89291036 0x2e1c189873908ce 0x1d2a302c8e71516 0x348a43ac2f70cd2)) (q (w 0x2cbc2d687eb0aae 0x16b649482690626 0xbe43e481211a81 0x1a3c34281770b5a) (w 0x32d41438c551252 0x2ac440d8b870e72 0xb7445288e71516 0x27e44fd831304d2)))) (q (q (q (w 0x1b9c0e386ea8b5b 0x37c0b482fc838f 0x117427b80611996 0x5a63e382690046) (w 0x2ec41348d2b18ed 0x2a8c0908d368dd7 0x9a440c82f918aa 0x315469c47c98626)) (q (w 0x1dd462a8a22914b 0x32d42bc857b18c7 0x33162df85bd170e 0x31da665ca1f0c85) (w 0x161c6314cff80d2 0x207c5c38cb50b12 0x142d68882903f 0x5dc0b181ca8b5b))) (q (q (w 0x1ae437186df1882 0x1e0c40c82fd0e92 0x24a407a88030ffa 0x1b8e1a9835504d2) (w 0x1834249840f18f1 0x13d41aa8353068e 0x1d342eb87490a1a 0x23f43c18ad914f6)) (q (w 0x200c3fe88050faa 0x19c26c86e50022 0x27544d982db0386 0xc4c1348921138a) (w 0x18363e1887a881f 0x32d45c386e31209 0xc4c39c86850d1e 0x15b62b689148dc7))))))) (q (q (q (q (w 0x23f440089bf0386 0x1b8e13483130dc6 0x1b8c16d856d1225 0x14a429f840f0e9a) (w 0x21d2207c5430a6a 0x16f463b456d903a 0x940b446e38ffe 0x18fc25a86ea804b)) (q (w 0x21841898831097e 0x5a61a983550f3a 0x30dc30180610eed 0x5a422e802509ee) (w 0x21ac2e284d90ff6 0x20043a388311762 0x22543d082690626 0x961aa83530efa))) (q (q (w 0x1dd20b4c45d09e1 0x2f8c25a81c102ce 0x136c0b484bf0c7e 0x20c43ce8861004a) (w 0xd540e38ab31762 0x2004435874706a6 0x234c5d440258626 0x23fc3df8801109e)) (q (w 0x18fc008888511fa 0x244c4dc89a50b72 0x70c506841a82cf 0x269c48a863f0022) (w 0x5a62e08491090e 0x33ec3218acb0789 0xa24645817700c2 0xc4c1348cd514ae)))) (q (q (q (w 0x5a4665835306aa 0x9a4189834702ce 0x34a43478cfe8383 0x206441884b5004a) (w 0x23dc435880111a6 0x2ec431f88fd11fe 0x244c48881690c86 0x14a429f81c105b6)) (q (w 0x17743a385430a6a 0x27e4207831304d2 0x70641987e4804b 0x71e5c385750f91) (w 0xbe434780f50ffd 0x2e1c39c8cb5198a 0xc4c1348a8b1036 0x22920b3c1670382))) (q (q (w 0x1ff40e189150b86 0x9a45c381c70aea 0x16e42ef41c18626 0xbe43a589150242) (w 0x23dc40088190386 0x59c0b481c111fa 0x207a0b3c2690626 0x24540b485c30b72)) (q (w 0xc4c0b382db1226 0x14d4294853f04d2 0x103c4fc80250a86 0x1453a85dd0b5a) (w 0xb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8855247895676448055337),(3,222655534088210),(10,213310087823369),(19,224855228514332),(26,222656339492894),(32,1008905283852263477),(40,126033542186047456325828627),(72,846835010684043062270151082008),(91,123710025162926),(92,96717644530287598717304857),(93,792319407653467451461401509913),(113,873801142920011931),(119,128658296414302),(142,1270064574820999191),(151,77379480572492335946268831),(165,29017023774026831604449304),(181,129358678485806842428817443),(207,1008921229322182856),(214,1071983718196175011),(225,93090424327064095132295193),(226,14056689230934203318292),(228,10994750414719189090347),(230,50516667710399487297460785818942865416),(232,24483625850054752342474780),(242,1391681010508718133),(248,837765199746654375),(270,7584178238),(275,57491017589531134609314858048984285218),(291,13577312602188096593961),(316,118779101842672837326028818),(340,886398317425758355710418542615),(356,819738699427684393),(381,6369374840931900075437192479227932),(413,1135012671898730676),(414,14228742341),(437,105565935583414),(438,131957302050973),(473,8458737928960250832459383984824343),(518,841829151022677809619775578165),(523,14630527038),(539,1540282755446284355),(554,940940819941138015565172400156),(564,124523344331401877609070660),(580,986394981894971547),(587,130568047225458517709766726),(589,1008921229187940551),(591,9445818463007429746864),(593,122609439637699),(644,29017208394613598349262876),(694,126941232931663381042520114),(696,10330856755609085313032),(710,93090424349585941761245209),(720,139103322218668),(746,123160269373654),(747,6308716599),(755,981901275388715101),(770,62642404902175124201292811968392298537),(774,2810137),(775,92367097372725),(845,139104127639708),(846,886434589627569891270956990502),(849,138554573168874),(850,3121521),(868,1393961290184852393385248123047891648943300629),(871,132507192090782),(875,1058472919313989790),(881,1947346558668649284303888729866268),(905,237501088940082),(951,213859441066002),(952,12544200348022960726041),(953,216058464321554),(954,216059135492124),(955,218257487577106),(956,220456510832658),(957,220457182003228),(958,224855362748446),(959,229256563753020),(960,194071923327032),(961,3481897),(962,188574365188152),(963,3547457),(964,1544788004811014176),(966,3252489),(967,3350793),(968,27203708975719462916685852),(969,940872212884411088938564173854),(970,217708402933788),(971,462799971675467593026881775148632824332316),(972,222656205258780),(973,129660651843928801602093075),(974,213860246470686),(975,9445602264933595324571),(976,217708537167902),(977,1071983718196240559),(978,99136381820408424284102681),(979,29017724957496355705962526),(980,234974114561299711608521135073594742032702076008775708),(981,197368914526258),(983,3219733),(984,3252501),(986,64640648111885007406928565966840463378),(987,3252503),(988,187473309876274),(991,3449113),(992,3514649),(993,3547417),(994,3186971),(995,3219739),(998,7139648369266160603111777978515480),(1001,3318049),(1002,227055728476210),(1003,3252517),(1005,3186983),(1006,3252519),(1008,2109625644049131889379999142412296),(1009,96718677692073663307120665),(1011,1711436584052072507),(1012,3547433),(1013,3186987),(1014,3219755),(1016,12885671995),(1021,231453774987314),(1023,29017651170518961221894172),(1024,3449141),(1027,3547445),(1028,2547993),(1030,3449143),(1032,12654745688531666354198),(1033,3547447),(1036,3383611),(1037,3416379),(1040,3121467),(1043,3187007),(1046,23576414949485369715179550),(1051,1044962120432017571),(1052,3383643),(1054,3219781),(1055,3252549),(1057,3187015),(1059,3252551),(1061,2941257),(1063,3449161),(1064,3481929),(1065,3514697),(1066,3187019),(1067,3219787),(1068,1396148323836420118),(1070,235302065684530),(1071,3514711),(1076,2892117),(1077,3449173),(1078,12580949705037439189012),(1080,240188780772717484930513690649),(1084,3514715),(1086,3416411),(1087,229254751731762),(1090,4237311746186190145503971757765483401190776840),(1091,3219821),(1092,732891937652797083806635180040),(1096,1139534415615500477),(1097,103915124465826),(1103,3514721),(1104,99517077930132),(1105,117110136438931),(1107,767549121555991691221352726566),(1108,923340188796805266),(1109,94905288805022433649508378),(1111,3449191),(1112,3481959),(1115,23576414872910430543773720),(1116,3383659),(1117,3416427),(1119,1531274456948449348),(1121,8043600154838470156311),(1124,118210252169363),(1125,33854018603831621241389086),(1126,968380584794800279),(1129,3481969),(1130,9445818460807802511536),(1131,123159933067357),(1132,131957099831405),(1133,819747501359243321),(1134,136347026006057),(1135,1004420374849577106),(1136,105565600006238),(1137,109411956125732189210689610),(1140,4464548965585208746009),(1141,1080992565643952187),(1145,1612347497450889254),(1146,105565330595899),(1148,207266331328572),(1149,1085498367583789254),(1172,11363613216609780801565),(1184,2072666),(1289,136355549855849),(1290,8855473099851233566804),(1291,206716307120231),(1292,99517145047188),(1293,1693419987928932408),(1294,4464580494080531169330),(1295,3121461),(1296,4612231013362907709496),(1297,215509513912350),(1298,2877989338365145890834),(1299,31132717844420014532444178),(1300,986402131136774339),(1301,1711436585125814325),(1302,7382458423),(1303,3383607),(1304,3088695),(1305,158883859677202),(1306,2804202360970796040210),(1307,14351949731601798414357),(1308,108203030301612311141171238),(1309,2878034374362090684444),(1310,2810197),(1311,1878051627853299732),(1312,15384854804241291034644),(1313,93694961032856553415655449),(1314,1531305793096949842),(1315,3088693),(1316,131405465510046),(1317,132507192058014),(1318,1121523314097201315),(1319,131404995747998),(1320,2711877),(1321,918840439540719772),(1322,3383655),(1323,11363757331797856657444),(1324,1540287703517159503),(1325,179775386009630),(1326,1044962121573015718),(1327,136905372795073),(1328,36573843218333985793146888),(1329,1585320401323032607),(1330,139104932921537),(1331,3088713),(1332,108202919607636519910236233),(1333,1711436584387829820),(1334,3088753),(1335,4464607518978239905862),(1336,3416405),(1337,2793801),(1338,123157383282747),(1339,2793781),(1340,16979337311),(1341,3514709),(1342,139101912703165),(1343,27918278712),(1344,544967994061987881),(1345,4464526443738177142804),(1346,9445818439364976648352),(1347,986406529182982294),(1348,6510305342),(1349,3416445),(1350,3121529),(1351,207266331197500),(1352,1040453574143271062),(1353,1053937981860438181),(1354,140754200354985),(1355,9445818439365110866080),(1356,9445872482560639410336),(1357,7584071759),(1358,188022327492687),(1359,932357836096700611),(1360,13624737989),(1361,647230),(1362,3088705),(1363,3449209),(1364,1612347497383510054),(1365,7584145470),(1366,3088665),(1367,139104396091548),(1368,3416373),(1369,663631),(1370,58488567355920094439897386552446386200),(1371,193520556695584),(1372,29319587364915352709799961),(1373,58829979639870),(1374,187475121897532),(1375,113262516822174),(1376,9445746381771073093785),(1377,1085498367583903945),(1378,6510272574),(1379,1071984270166646953),(1380,106115422937238),(1381,3121493),(1382,169882935853116),(1383,6912983119),(1384,1531270607113969684),(1385,8892199942722308874400),(1386,106115422920868),(1387,108202919607636519910301769),(1388,3383639),(1389,28413151353713250492006420),(1390,3449175),(1391,6308765751),(1392,53332152950839),(1393,1071984270166843593),(1394,1697908742404325446),(1395,12282150951),(1396,130857454854183),(1397,3088725),(1398,53332152901687),(1399,12986944727639021772832),(1400,127005875265686),(1401,130857387474983),(1402,1085495069049020623),(1403,28253823080),(1404,8560104497952396173448),(1405,27918278760),(1406,206716306726967),(1407,9445818439365111021737),(1408,139101174407316),(1409,84627500849882925092773908),(1410,84627500836372126210662420),(1411,131954818482281),(1412,121510263562434),(1413,16711950422),(1414,16710893654),(1415,72846340961471986796920994),(1416,968387181864665239),(1417,1067481769648562348),(1418,1085495069048692899),(1419,8560329682332281020552),(1420,60479448293435),(1421,32342123319906909152313362),(1422,15237433993832704917578),(1423,93090424327067394069930009),(1424,1711436584052072501),(1425,36573843380487764587225113),(1426,12618036868861838114889),(1427,9445602257235134111805),(1428,12544200349122673680409),(1429,206716306628633),(1430,9445746396615687798879),(1431,213310356422684),(1432,7583809583),(1433,11363460092572981239833),(1434,7343049350197241128486661276581930),(1435,74961665921332314278928533),(1436,139104932995304),(1437,139104932995303),(1438,54504960150234700186573878032471498777),(1439,767549120891854861372280422425),(1440,1751948089373245458),(1441,1693419987324444697),(1442,732897077100240021768232009753),(1443,111225344864161882050404425),(1444,7382769751),(1445,13208350699117685260358),(1446,1071983718196240547),(1447,1957982),(1448,12986944728737794744345),(1449,1531274456680013844),(1450,1564766),(1451,7584178270),(1452,1531274456680013892),(1453,8892393620597372223599),(1454,111225344864161882050142249),(1455,12581102844469146214425),(1456,12617996332616565317657),(1457,1693419985244192809),(1458,3088727),(1459,12986944728738600329241),(1460,208919893876828),(1461,3615985224646304251954),(1462,206716306726937),(1463,12765570287405265166362),(1464,12987016787982040137801),(1465,108202919607636519910039593),(1466,93090424309049696622772249),(1467,106389051217826613897453629),(1468,13208377722364784074822),(1469,37782510954696409239478325),(1470,4612122919274463854624),(1471,14056689230934203318308),(1472,7584145502),(1473,12654975394655268208713),(1474,84672328654871),(1475,1711436584052023349),(1476,12617996334815924117529),(1477,1697925786243924028),(1478,1711436585461702748),(1479,299612925157463746130653675545),(1480,9445818463005818880111),(1481,106389346379243693456040007),(1482,12618036865013211799574),(1483,7382507579),(1484,1697907642758479940),(1485,4464580490782197825604),(1486,1957950),(1487,1071984270166532259),(1488,2941271),(1489,272378244514564324466885279814),(1490,272378244514564324466885279817),(1491,69823657405494696363671704),(1493,4612172457770383720516),(1494,11363464597822077575204),(1495,23576045938027306682605586),(1496,215509514051643),(1497,128656686538949),(1498,999917328065355935),(1499,102266795630643),(1500,112162871017627),(1501,106389051217826614434390085),(1502,140754200436905),(1503,1067476271016558792),(1504,8633941019887496151101),(1505,106115154305177),(1506,954862637811957906),(1507,111225787599529900138831945),(1508,1004408282839204014),(1509,596758434119163686108693807280),(1510,5679629346612556948573374094950420),(1511,5838979103),(1512,5838921759),(1513,1891580569482674205),(1514,4464575988282216226838),(1515,4464535452036138205206),(1516,1040435979809480854),(1517,819747501359702073),(1518,105565330980923),(1519,1414163272303042586),(1520,127006345191593),(1521,37783101322573159686701104),(1522,72846562326919315621159088),(1523,886468435344661454830246109206),(1524,981901272838471763),(1525,1058459725174702275),(1526,208919893876844),(1527,75264192573667551881756824),(1528,123156108107928),(1529,7382769755),(1530,7181492318),(1531,13208364209916567019555),(1532,1711436585126076507),(1533,7416352313939464470676),(1534,8523206504556082290853),(1535,9445800440359965671612),(1536,3121495),(1537,9445818464106941358256),(1538,77380144848956865694269601),(1539,114859537981652103437107245),(1540,1711436585461702716),(1541,1540282755714834502),(1542,188022595969094),(1543,93090719474970923953963037),(1544,93091900048575593386844185),(1545,6510067743),(1546,6510010399),(1547,11437481256048577101871),(1548,1013423178809458849),(1549,1711436584051974173),(1550,1711436584387518493),(1551,812186592599899358982828531720),(1552,132507057873052),(1553,12987070831177568460873),(1554,77380144799411771899748512),(1555,963886874597425235),(1556,77379554418017075342049454),(1557,25569468472),(1558,563016481123041336),(1559,9445746381770938777757),(1560,42540326459839134726127979785744875713),(1561,1071983719337287846),(1562,1035927981531652261),(1563,1896074272699867186),(1564,12617996332615760011289),(1565,117110941851805),(1566,8892402629995180630192),(1567,13208364209916566904867),(1569,11437260581316170539046),(1570,123159933796447),(1571,1008923970718392411),(1572,819754099503210553),(1573,12885418043),(1574,864790095776915513),(1575,57495804275338517997267879484906291226),(1576,1540282755714834454),(1577,32039412254177979615526942),(1578,7583785007),(1579,98967321780281),(1580,23576193511979896627486738),(1581,111225344864161332294426697),(1582,113262651236535),(1583,22971951954095916701679640),(1584,153387106943006),(1586,1878054926186668085),(1587,1076477972109123778),(1588,93694961019345754533543961),(1589,225328059175747842285173440539),(1590,12752183319),(1591,140754200436967),(1592,136903492550680),(1593,206716306628649),(1594,309521583295759137721614245929),(1595,2878034383708946268188),(1597,15100747862),(1598,1711436581904424997),(1599,1040449724778561682),(1600,89464606297072073175277576),(1601,1711436585461317677),(1602,13208350699117684908073),(1603,62129588101175),(1604,49187399129987718734583328971937882120),(1605,11363460092572981370921),(1606,118210252169369),(1607,14056842373115293614154),(1608,1715924790651093024),(1609,69823399079018971484577950),(1610,37783396411918896480059445),(1611,1878054926790713394),(1612,1878059874593038386),(1613,693275741144456008227447054358),(1614,109959283810345),(1615,14630527071),(1616,111225344855154133039849545),(1617,2877989347712672481298),(1618,2072682),(1619,6308765755),(1620,1787979085415727138),(1621,871582328814331690534245572632),(1622,16711868440),(1623,213860716535842),(1624,118788325313792732328960025),(1625,1085496718383702214),(1626,1711436585461309485),(1627,446504633550722663928597685292693794922521),(1628,7181156399),(1629,11363739317399145783337),(1630,3099395315892465532956),(1631,3800475178431318048786),(1632,1540282755446382662),(1633,16107003998),(1635,16108011631),(1636,99135754491495030840434713),(1638,13355938164155175510058),(1639,732891938021731965830582026265),(1640,1711436584052023325),(1641,1787953244006555682),(1642,11363577187812761837597),(1643,1540282755446382614),(1644,111613786210450),(1645,1080992566315180096),(1646,16108044399),(1647,1035933474995691584),(1648,1711436584387567645),(1649,193520556802127),(1650,1040449724778659998),(1651,1711436585461620813),(1652,1769974583181803548),(1653,14316384837784073674811),(1654,96718677692073663306997785),(1655,421968579764885573702909716409178833223698),(1656,234991013062446315211711203635423632230905448923070487),(1657,3088699),(1658,886468435344661454830715985990),(1659,37782363367225322958708780),(1660,12544168821175362166809),(1662,1878046129221296178),(1664,89464606297072073175277604),(1665,8523382168581385207958),(1668,120410751189076),(1669,216059739791394),(1671,1080992568462663776),(1672,1053965465556934752),(1673,1540284404713824278),(1675,84627943571735746118361096),(1676,1080992565509873716),(1678,6912925775),(1680,1531274456545533971),(1683,12618072897658857078863),(1686,12986944728738600312863),(1689,90069069184355891866329122),(1693,138553162956906),(1694,4132561623149539852316),(1699,1540282755445907475),(1700,188186835202954495905337933842),(1701,93089354384380972715237396),(1705,4464494904245188108317),(1706,2804103279580172009500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144a012c16102f5 0x7e40f7416787de 0x291c144416982be 0x24e20e0c0671656) (w 0x116463b41c7800a 0x14342b2855f0926 0x124c5d841f989c2 0x1384288850d0766)) (q (w 0xf1612e87068767 0x1c62207c4cf005d 0x2dbc63b44b591ce 0x27744fb84db0d82) (w 0x157a25fc7270e4a 0x12fc3a444f789b6 0xc3c18888e710fa 0x13d2188cc7305e2))) (q (q (w 0x31dc5d884631a16 0x2664560891a897f 0x147c0fc89ce8b5b 0x2a043a489bf13ba) (w 0x2ccc4728ad910fa 0xb7463988e71562 0x177e2dc89ce83f3 0x190e4df89dd0a3e)) (q (w 0x273a0fcc2f103f2 0x5dc28f87490766 0xa1c4df89dd0c86 0x2ac44728ad903f2) (w 0xb741348c7311ce 0xd1c1a187270b5a 0x9742d041f98eb6 0x12fa372c5f3073e)))) (q (q (q (w 0x13cc18886030b7a 0x136c03381c110fe 0x1c944ee89f70b5a 0x29c43ad83430e4e) (w 0xb741348c7311ce 0x7e41a38a811aa6 0x2acc0e841f993f6 0x32220e8c41b0832)) (q (w 0x1f743fc831184a2 0xf9c1f187a1006a 0x2764320801103a2 0xd54299851f136e) (w 0x7461a3835306a2 0x1d220fcc1f913f9 0xecc3a444bf8b7a 0x273c48d89dd0c86))) (q (q (w 0x26fc28f85370e4e 0xa1c0bb88e515b2 0x9a463988e71562 0x1ed21d9c30505ba) (w 0x273c2fc8b2f0b4e 0x168422984cf135a 0x29f42a0852b02b2 0x1844cc891b066e)) (q (w 0x5dc1d98d5300ce 0x2ac456c82870512 0x31cc54088e711ca 0xd441aa826905ba) (w 0x27ec3ad8305068e 0x249459981d08767 0x2ac454082dd0a6e 0x23b4428878311ce))))) (q (q (q (q (w 0xf7c65141d198e6 0x20466b85130b82 0x26dc4ec80d109b2 0x15042958159003e) (w 0x27240e08061124a 0xa240bb805b03a2 0x23945588ad9050e 0x284416e8c7311ce)) (q (w 0x7e418283b31346 0x71c36e826914ea 0x2fd44e041d1868e 0x26ec32289c30b72) (w 0x26e439387230e4a 0xe720fcc5350a52 0xece3b08aaf02ae 0x1d841d986e50e89))) (q (q (w 0xece1a389990686 0x246a0fcc76103f1 0x15c415c43df8386 0x19c4b589ad0022) (w 0x20143e0891b05b6 0x14fc2a1830507be 0x9a41d981f90686 0x29d40e889fd06a2)) (q (w 0x2d8c4d641d1838e 0xb6c40388f113f6 0xece365862483f3 0x181454586c91109) (w 0x31cc008864111ce 0xa244fd89ad139e 0x14cc28f81f91916 0x9a42ee82db137e)))) (q (q (q (w 0x16f456741f98626 0x1504299891287bf 0x1ea436489148ae3 0x244c488851f0dc6) (w 0x206c54083550bba 0xb7449482690512 0xc4c39c84671562 0x31cc4738a8b170e)) (q (w 0x181436446438ae2 0x14dc4dc89a50f52 0x17742b886430a56 0x1ce440d8a8106aa) (w 0x24a413483130512 0x2ac416e8a8b170e 0x31d40fc8c7311ce 0x17746398a810c0a))) (q (q (w 0x71c36e8a7513f6 0x17ec51c41d183a2 0x15c60d581de83f3 0x1244302c1271445) (w 0xa2453b84f28c87 0x289a364c3130aea 0xaac2fe80850112 0x1b8e51787d5055a)) (q (w 0xa1a372c7750c85 0x58c0f646eb8e1e 0x29b438c42238446 0x290440547a98dce) (w 0x1f2626c8cf88f6b 0x136c3f2c56b0ee1 0x204e40987129007 0xfae1f483eb1449)))))) (q (q (q (q (q (w 0x4430a884b0835 0x185240fc3e70c72 0x212e28988319742 0x1aa601580290d51) (w 0x1dda43ac0770529 0x64c2fe82af011e 0x220e2fd8ba290f7 0x22162b5813d0bc9)) (q (w 0x13645b08a3d0ee1 0x24163ea88f6914b 0x269e44c8a8b0e6d 0x2de2434c8690bc9) (w 0x1c842fc4a0d87ce 0x183630680c29473 0x34251ec25f03c5 0x50c2f54a41826a))) (q (q (w 0x1b2c5614a478982 0x1c6c5468b2094db 0xd5c60b874a94ef 0x69c1b182bc9503) (w 0x2dbe1898c2c9583 0x2a6a5d4c5a916e1 0x16cc3a44a9b8b82 0x3f45a94c418d72)) (q (w 0x117c5ac4c638202 0x136c2794c7388ba 0x31e616f81c098eb 0x2392609c3551825) (w 0x19c3644ca38faa 0x1dec4128322998b 0x16c62d88d2c904b 0x2d82662c4db1989)))) (q (q (q (w 0x10fa665c08d1022 0x161c39b4cf98752 0x33fe5b2851299f7 0x2241564d058e36) (w 0xc7c6414d0786b2 0x343602180dc9907 0xd6415681250e99 0x346e360879c9a2b)) (q (w 0x1ce268fc1b30c55 0x16e45af4d23838a 0x2ca25afc4db1652 0x2c82436c06710da) (w 0x15fc144880111fa 0x1e9a692c31900ce 0x1432694c74d1546 0xdfa695c5c107c6))) (q (q (w 0x3522552c71b154a 0xc641be4d2d82f2 0x34c62dc874c9a5f 0x2e1a69ac4910c21) (w 0x12f43764d378afe 0x136c2ba84f29a73 0x35062ba873a9a7f 0x130a6a1c3c31469)) (q (w 0x2a2c4194d45890a 0x353611d81b49a93 0x2b225d0cba10a25 0x8cc1324d4f8142) (w 0x46408d874c84cb 0x15c632685709aa3 0x14426a9c57f16b1 0x28ea6abc4e10b52))))) (q (q (q (q (w 0x1c443b84d59869e 0x4a692c57f1a4a 0x2acc261478b8f16 0x357626587009ab7) (w 0x2b9a6afc5b90a21 0x1af43a54ae78102 0x357e2708d5e9ac3 0xe741cc86fd0ed1)) (q (w 0x13842d4850c8dfb 0x2b1a6b2c3e71ac7 0x1bc42fc4d678c92 0x35ae09880ac9ad3) (w 0x446648d450831 0x7960f28a569a8b 0x13d252bc0a90571 0x2340604aeb95d6))) (q (q (w 0x35be1ae8be09adb 0x35c626886470865 0x178a39fc3190e7d 0x121c3024d738b5e) (w 0x35d6086815a8c0b 0xa526bbc72906e1 0x3a26bcc3350212 0x328c38b4d7b820e)) (q (w 0x35fe2dc87489afb 0x36060a285810bc9 0x12ee25d857d1ae5 0x28b415586ab15e5) (w 0x119469e4af386a2 0x35441108a229b07 0x2a926c2c74b1546 0x30ac39d8aa58bc2)))) (q (q (q (w 0x362612f870a9b0f 0x3e451d4d8b8eba 0x308c2f185e50962 0xd6c4138b2e8963) (w 0xe6a413c313063e 0xba6c6c76304ba 0x1d8c6c6839d029e 0x19240d486249b1b)) (q (w 0x47c07a8c589b1f 0x12b22b2c5650aba 0x3a262cc6d10b9a 0x159c39781290206) (w 0x32a62738ca88207 0x364623e8113005d 0x8fc1b880390db1 0x295456c8cf49b27))) (q (q (w 0x1a3c18b8b2e99eb 0x2cc26cac7370e76 0x124c1f74b31843e 0x365e2d787490a1a) (w 0xae26ccc00b00f5 0x261a6cdc2bb1a9a 0x229a6cec95d190a 0x97c38148a78e22)) (q (w 0x8bc54982929b3f 0x42418183990e5a 0xd740148295020a 0x352e1358d4a9527) (w 0x15fc4678a8b1719 0x15fc5c64da1978e 0x369626c8ba49b47 0x1d225d5c6851755))))))) (q (q (q (q (q (q (w 0xdf26d3c55d0cce 0x4fc2f24da98402 0x7040338ad09b57 0x14c5e241c185be) (w 0x18ec38b4ad1852e 0x36be1a58a429b5b 0x36c624384950dcd 0x1ce26d9c31b06f9)) (q (w 0x2b6454e4db5861a 0x349e24a8d26953b 0x36de04585c30a21 0x1d2a6dcc067051d) (w 0x36ba6ddc6bb06ae 0x19c18c82670f6a 0xb3415847b58596 0x161c1e384f08563))) (q (q (w 0x36fe2c4873a9b7b 0x13645cd4dc1863a 0x37161a1874a9b87 0x48c2884dc78d56) (w 0x3a26e5c74d1b93 0x15e43ba4dcd8012 0x16e45924dcf8af6 0x3ec1bf4dd189c2)) (q (w 0x37562d58ade9ba7 0x34926ebc16d0309 0x11842f54d2585ae 0x300439b4dd988ce) (w 0x16bc26c857f0a1a 0x37762bf87369bb7 0x2f126efc00d080d 0x355a6f0c00902da)))) (q (q (q (w 0xada6f1c71716ca 0x5bc0c24de58346 0x379e189873882df 0x2b3a6f4c077052d) (w 0xb141444deb8b66 0xc4c6914ded80ce 0x328631f8ca09bdf 0x15fc6f8cc2b0e6d)) (q (w 0x2b440048d9a9be7 0x28415d4df5978a 0x37e62d78b569bef 0x37ee2d5856f0bc5) (w 0xc146fec05b0529 0x38061a88c429bff 0x380e4e48d1313b1 0x15fc702ca8f0e3d))) (q (q (w 0x35ae02b8d6a9c0f 0x7c2571cae30079 0x7f40e441f1846e 0x363e3698d8e8393) (w 0x2d2a506c6311419 0x19045a24b4b8bf6 0x2e3e1728b8e968b 0x71a662c2691989)) (q (w 0x9a436441c784f6 0x7460dc81d08d93 0x89a413c321104d 0xb2c6d7422789b6) (w 0x10613d80409b5f 0x12364c4db0d91 0x9ec0e840058372 0x209e18c882683a3))))) (q (q (q (q (w 0x2bca206c70d0819 0x8f401e470d84de 0x382600c81e095e7 0x293a705c01903c5) (w 0x69c15b4e0d826a 0x2de63d58b789c1f 0x135624c846b09a9 0x179c4de857513b5)) (q (w 0xb2c1a280ba8bcf 0x384e02b80e89c23 0x2512482c9050e6d 0xada70ac94704de) (w 0x123c4654e178362 0x1d343a4855d045a 0x172401e4e199072 0x38760d886249c37))) (q (q (w 0x387e05280e500b1 0x3a710c1a503bd 0x9bc1594e23812e 0x9bc40842b386a2) (w 0x12640cf481186a2 0x1a0c4d385e2833f 0x12663848703095e 0x17e2052c0a5001d)) (q (w 0x9741d149a78272 0x389e32a870a9c4b 0x158c2ae81211a19 0x34363b38d9e8243) (w 0x2562704c6551c11 0x4e401e4e298d7a 0x1cda716c23f1c57 0x132c62c4e2f8aea)))) (q (q (q (w 0x4c47094c59880a 0x38c600580ac9c27 0x189252ec64f14b9 0x18e430a4e338c9a) (w 0x1acc5a44e358326 0x38e61a587509c6f 0x166e2cd859f005d 0x241ec802d030d)) (q (w 0x2b544c6459f8016 0x38ee1a583511346 0x189271eca130e2d 0x383615d86291c1a) (w 0x6a377c6ef1ad1 0x35a632584330a8a 0x1d346a8822d116d 0x30742f28b2319c6))) (q (q (w 0x16bc26c857f1692 0x23bc44f88e71516 0x1d414a4e3f8e2e 0x854089833e9c83) (w 0x390e10a81868227 0x16662cc8597005d 0x191c36883fb0c4d 0x137426f8a269c8b)) (q (w 0x1364651871a89bb 0x391e10388249947 0x39264f8856b13c9 0x392e49c863713e9) (w 0x232a6d4c2071b51 0x264a726c74b1546 0xba727c93305c6 0x3652194c329064e)))))) (q (q (q (q (q (w 0x16fc3ce8a231b9e 0x2a2c65a874d1546 0x36526e7cc5511ce 0xd5465a8cf70f3a) (w 0x394635c84be99ef 0x2a2c62a8dcf19ee 0x319c3144cf791ce 0x5fc1494c678c4a)) (q (w 0xb94169895e9b9f 0x243c166890a9ca7 0x3ec6744e539ca6 0x28ac59082011b0a) (w 0x20d447e8d2f06fe 0x37dc4b542018632 0x294a674c1890326 0x15d42b14a538666))) (q (q (w 0x2b141bc85e48ac7 0x2404553889f0e36 0x39562bf85af11fa 0x2b1272bc3751589) (w 0x1c6c477889f16ee 0x15fc72a873b1cae 0x6ac15d4b778b5e 0x136467f87169cab)) (q (w 0x346e3618d1a99ff 0x220a72bc23104c5 0x27d44e784db0d66 0x27dc4fc89dd137e) (w 0x2dae26c8b6a9107 0x2b8a72cc20f04c5 0x298272dc6250362 0x30a530c2e70022)))) (q (q (q (w 0xb9c008871f155a 0x1ec0148184955b 0x44403d4e5d978a 0x12b423983be9cbf) (w 0x339428e4e618886 0x9345f14e638362 0x1f7e3ef8c88849b 0x1e525f1c30514d5)) (q (w 0x84c1304c898fae 0x1472109c7090e02 0x50468b40a7814e 0x345e2558e2c8283) (w 0x2f82716c2330e0d 0x6ac3248e659c1a 0x39a6201862a9ccf 0xaf2649c3651925))) (q (q (w 0x94c0ed42bd813a 0x39b606585029cd7 0xc4c6f3882105f1 0x39be2ba8b209043) (w 0x249264ecc9d1271 0x10ca738c4190022 0x35c6354e73867a 0x39d60c1829a98d7)) (q (w 0xefa710c17f1c41 0x39de1e6843308d6 0x39e612f864903c1 0x2de273dc3630741) (w 0x1afc3094b798bf6 0x18d438e46bf8322 0xb41a04e7d85be 0x15d44ef43418056))))) (q (q (q (q (w 0x2f844ba4e7f940a 0x26343a58a2d0686 0x282c50786af0e5e 0x174c01e4e818e56) (w 0x3a161038a3a9d07 0x32fa743c4611c8d 0x1b8e37187d506ae 0x273a65fc57f13d1)) (q (w 0x16bc4f44e8989b2 0x27c2746c9cf1d17 0x27d24f8c9d70b5e 0x27d2747c9f70bf6) (w 0x27ba748c9f717ea 0x2742749c9d50b5e 0x27ca74ac9eb0b5e 0x27e274bc9d90b5e))) (q (q (w 0x2ddc71f40ef81de 0x9843b587069c7f 0x2a9c38b89fa9d33 0x280e38b8a029d37) (w 0x3a764fb86bd13e9 0x312438c4e9f8e96 0x26b41f38b4a9893 0x3a864fb89cf13ea)) (q (w 0x159c751c5a70e99 0x3a4753c3431d4b 0x32fc4df4ea98056 0x3aae5298292997f) (w 0x3ab64e284d913a9 0x1c5a757c5fb0c25 0x9a44554aeb95d6 0x11b40748ea49157)))) (q (q (q (w 0x241a183d50056 0x3a9601c872f001a 0x3a2758c4a50e0d 0x29d44c14eb3820a) (w 0x3a962168ea49d6b 0x3ade09c81330acd 0x3a7a3f8c7f11305 0x1d9c3834eb98686)) (q (w 0x3a4c3598e949d77 0x27da75ec74d0e96 0xc4c4aa4ebf9ac2 0x3b0646c87391306) (w 0x27e44b58c8713ed 0x23644fe4ec39306 0x3b1e2d38b549d8b 0x340048ea907a9))) (q (q (w 0x3aa67528bb3006e 0x8fc75484210359 0x10861348954835b 0x6b639581ad1d71) (w 0x4cc2b3872b1765 0x145c2034ea98272 0x3aa40d6803c9d93 0xc644aa41ad9d4a)) (q (w 0x1cbc0d64ea59332 0xac016833e835b 0x3b363158e9e9d97 0x3b3e215847307b5) (w 0xf5c1ed800b1151 0x3b4602b82ba9153 0x3aca769c8d90e71 0x1d743834eb380aa)))))))) (q (q (q (q (q (q (q (w 0x3b5e1f38b6a9dab 0x22a2753c33d1d4d 0x3a9e7538133085a 0x347a073c0e7001d) (w 0x1cbc7534d1f8c9a 0x10ac23984d29d4f 0x27f446c88209db3 0x20864aa8bb71306)) (q (w 0x3b6438387210ed5 0xec2038ecc9db7 0x3b741dc8ecc9dbb 0xec1a18edb0a3e) (w 0x10b4119823b047e 0x192474f4ecd9d4e 0x1c1c1c482951d6a 0x3a8276cc3431db2))) (q (q (w 0x1c5c4768edb9162 0x18ac76fc9fb1dbb 0x3aec23983d50772 0x3b3476c85350a3e) (w 0x8ec11f803b0c5a 0xdc759842d0466 0x3b440074ecd9d4e 0x3b4632c862b0772)) (q (w 0xaec76cc0570159 0x101a770c5230a7a 0x3b847684ee38772 0x23f21b5c42d06d6) (w 0xa541828ed31d36 0x3a6c1a083a29d37 0x101c2928bf11d02 0x1da431583b907aa)))) (q (q (q (w 0x10b431686590cc2 0x101c3158ebc9d03 0xe8c08380e90016 0x148c29e872117e2) (w 0x159c759842d1d02 0x3b8c31547219766 0x14d428f86591d03 0x10b4766836b0e42)) (q (w 0x8ec1198bb30ace 0xd0c01d8037047e 0x3aa21b5cea7035a 0x169c3f847218072) (w 0x3a063238e809767 0xdbc754cec706d5 0x1cc0074ecd8e42 0xdae751836a9da3))) (q (q (w 0x159c75988a11d69 0x1c8432386491542 0xd0c75183431d3e 0xb1c4b54ee5835a) (w 0x14c0074ee792aa 0x3bae265803c9dd3 0xe2c01e86d11d75 0x3a7c3b38eeb0bf2)) (q (w 0x3b941b187210686 0x1c841b18e1b1d9a 0x255a772cee51d9a 0xdac1b84e299c52) (w 0xdae39083431dca 0x29d2772cb9d0c55 0x2a84007864f1146 0xee47724eeb8776))))) (q (q (q (q (w 0x6ac72a8057001e 0x3bac2b3842d0cc2 0x11cc26b4ee59306 0xf430f861d095a) (w 0x192c55085671dc2 0xd8c39083431dca 0x10b429186589dc3 0x3b861a18ee11d7a)) (q (w 0x159c76c8e550cb1 0x10b429b86611542 0x1c8477085350a3e 0x19340774ec79d8e) (w 0x3b1c75483709db3 0x1c840d68ecd06d6 0x6b639787271d4e 0xdae4ce8d611335))) (q (q (w 0x1c86134830705f1 0x3a9e4be81c7129d 0x3aa64c286b31311 0x24aa26bc4d70959) (w 0x27126cec9851b3a 0x1cec2bf89c31812 0x3b362eb896a9d8f 0xb4c48d4ee19306)) (q (w 0x1cac0d64ee592d6 0x11e421683da835b 0x27ea776c1ad1dd7 0x3b52777c9bf1b86) (w 0xec1b84ed584ba 0x3bce746874c9de3 0x13ec7764ef58686 0x16400741ad835a)))) (q (q (q (w 0x38b611f8e2c80b3 0x2662776ca530529 0x252277bc9830fce 0x16277cc313061a) (w 0x3bc277dc1350266 0x35844e04ef18072 0x71c4a64efd9386 0x16540174eff92f6)) (q (w 0x3c0e09a803c9e03 0xf52782c65507a9 0x17242564f078ca2 0x280435e8a069e13) (w 0x1acc35789fe940f 0x3c2e3a58a07940e 0x370a786c8f51305 0x27ec4df89cf197e))) (q (q (w 0x33cc38b4f0f93fa 0x27ec4cc89550e42 0x240c247219306 0x163e2c78b0899e7) (w 0x159c788ce130571 0xac5508f1388f2 0x3ad278ac42d07aa 0x18444c24f17852a)) (q (w 0x238474f874711ea 0x3a3c38b88ed1162 0x3c5478b864913f6 0x384c28e84ff07ba) (w 0xac23c8ecb0ace 0x10b455083d507ae 0x3a6278ac62d035a 0x384c15f861d0362)))))) (q (q (q (q (q (w 0xb423984790ace 0x2a841ea865f0056 0xd1c4ce461d835a 0x10b430e4e99930e) (w 0xac2368f128c3b 0x11b60d6861d1e0a 0xe47408f0d1739 0x6140b6800901d2)) (q (w 0x3ad432f84ff0532 0x3b7a30ecaa10ace 0x3b2c30e8f138c92 0xf5c015802d08f2) (w 0x11b478a862d07aa 0xac788446d885a 0x187655083d50ace 0x3a7c625cc4b1305))) (q (q (w 0x187478ac6471e23 0x260c47a87209e33 0x34c27f8f1b852a 0xf541eb85671d96) (w 0x3c542c7862d1542 0x6b4236858f1e32 0x3c5621683d688db 0x25aa78cc42d0c39)) (q (w 0x239451789830e1a 0x28ea78ec71717b6 0x301c5518317182e 0xd445ef8a2d1a2a) (w 0x3c7e4b5898304de 0x3c7c4db8e711285 0x147429283dd17b6 0x228c08180d09ce3)))) (q (q (q (w 0x21445178e709e43 0x23b44728a8b1036 0x153c4fd871711ce 0x7c27f8eb51e42) (w 0x159c06983c10c5a 0x2f7c4c14e719542 0x2fc44b58ad3060a 0x14947504f2181a6)) (q (w 0x23b440d88b11e42 0x19244fd871711ce 0xac2298e131ce2 0x18b455083d50ace) (w 0x39c62168f191e2a 0x2a2c40d8a2f1e3d 0x1c5c5ed88e711ca 0x28c45214f1993f6))) (q (q (w 0x9bc1a8871717b6 0x28444ba89d9124a 0x18b47898f19131a 0x114c069851f0a6e) (w 0xf541eb861d0ace 0x6b4738842d1542 0x3a34770461d88da 0x3c147768eb49423)) (q (w 0x11e458485010b1e 0x2282236c46d0c3a 0x140614b82b702da 0xf5e1eb84ff1d6a) (w 0x25ac2c7c3511305 0x26341a889748c3b 0x169c1eb8ee09487 0x2a862d38e9087af))))) (q (q (q (q (w 0x169c1eb86491d21 0x2c267448aea87af 0x6b41eb86471541 0x6c474043d788da) (w 0xf2738c03d0da6 0x172c738865f1c1e 0x3aea738c5c70b92 0x3b82740c6d304ae)) (q (w 0xf5c2d381ad1ce2 0x95c01e4e7188da 0x1c1c57982b69d13 0x3a263f887671d12) (w 0x3c1615b8dd70525 0x172c2e485a71d11 0xf5c738842b1dc2 0xf5e0d6846d0b4e))) (q (q (w 0x10ae4c18bdf12d5 0xf5a236c35112c5 0x3a6456243d78e4e 0x2fd2738c9d313da) (w 0x2edc70a4e898b5e 0xa667598298976f 0x38564c98b49132d 0x385474ccb971305)) (q (w 0x3c4e18982fc9c2b 0x3c664bb834b12b9 0x260a1ebc72b07ad 0x172c70d4f1f91d6) (w 0x3c862d387489c37 0x27f278ecf1d13f5 0x169c7704f23997e 0x3a6e3168e9a9e4b)))) (q (q (q (w 0x1872793cef91305 0x3b02794c74d17c2 0x239c54589fd1d36 0x13fc4fd862d0e2e) (w 0x3b060c182929d37 0xf5e1eb8e9b1e29 0x25b2390cc4b0e41 0x26224b6c9850bae)) (q (w 0x25b435989710bae 0x3cae65389829d37 0x3cb64c18a2d12d5 0x25aa1ebc72b07ad) (w 0xd144c84f2f84de 0x203440e434592c6 0xf5e39383d6903b 0x3cc64e6857f1371))) (q (q (w 0x2692799c06715d5 0x3cd64e089b9164a 0x25da083c1070f3d 0x8940f7479f8632) (w 0x37a79bc2fd05f2 0x25c279cc2f7023e 0x337c4cf4f3b8bae 0x26042d7897c933f)) (q (w 0x4a609485f899bf 0x159a74dce9b0e91 0x3852094c5cb0252 0x159a79ece710d5e) (w 0x4a279fc1370262 0x15fc4bd41298ece 0x25f27a0c98d1302 0x261c4c089851d12))))))) (q (q (q (q (q (q (w 0x3d1602b800e9e87 0x3d1e4c381c712b1 0x3d264c481c712b5 0x33227a5c6850dd1) (w 0x354c4e14a6794ce 0x3d3650589d313da 0x27444e08d5313d5 0x1d247a686bd140a)) (q (w 0x36927a7c8e714e2 0x271c4eb86bd0bf6 0x280c38b8a09136a 0x267c3a449b59e9e) (w 0x27401e499f994e 0x251c59089769407 0x27ba4a3c73b1df2 0x2762504ca0f0afe))) (q (q (w 0x15fc4fe4da59e62 0x3d4630e8e9e9e9f 0xd4474f4f538e56 0x14d478a4f5592d6) (w 0x71c4aa4f5787ae 0x3ba7adc9831eb3 0x148c3958f5d9d1a 0x3d7e7ab83d71e2a)) (q (w 0x39c447086bd1d29 0xadc7a94e719c2a 0x194c27f82971bae 0x3d0a783cf07005a) (w 0x25f27a1c72b14ea 0x26044bb895d15c2 0x3c1c2918f429ea7 0x3c540d68f5f0ca6)))) (q (q (q (w 0x2b2783cf5707ae 0x321c5054f5f9e7e 0x3d864c68a0f12ea 0xadc7b1c72b1d85) (w 0x193427f82971bae 0x192c1ea802d0c8a 0x3d5c783864d1d6a 0xf5e1eb81ad1e2a)) (q (w 0x2c264fd8b09137d 0x2f12783c57f1385 0xd2c4cc4f158a86 0xc9443a4f5792d6) (w 0x26641a58e9e9ecb 0x1cbc1eb4f6792d6 0x3da618c8c0887af 0x27127b5c8bb0ced))) (q (q (w 0x1d9c6184a099412 0x3dbe133896a9edb 0x169c2e885c91369 0x17442e48f0e9ee3) (w 0x3dd662687189ee7 0x2dce4b58b731271 0x273c4fc8e3713d1 0x127425587069eef)) (q (w 0x3de665f873a893b 0x25aa7bdc4d91649 0x3b827bec99915be 0x3dfe01e86d30f46) (w 0x3b827c0c5a70b92 0x3e0432f8f839c1e 0x172c01e85a70772 0xf5c39781ad0b92))))) (q (q (q (q (w 0x3e163238e909f03 0x3e0639585a71f02 0x174c7c3cf830079 0x2a863958aa09f13) (w 0x3b847c5c8df0571 0x169c75a8a5310ea 0x17442e98f7e9f1b 0x2a843248f8d1eff)) (q (w 0x169c1dc800b07a2 0x26d47b88f889543 0x18b439585a70cbe 0x3dc61688962936b) (w 0x2a844da8f7f1e1d 0x18b41e085a70772 0xf5c39781ad1766 0x1cac2d38f851f02))) (q (q (w 0x2a867c3865a936b 0x2a845d9ce171dc1 0x169c2e485cb007a 0x196479486609543) (w 0x383c32d4f7f8b4e 0x169c5d9465b9e4a 0x3c3c2e9803d0cb6 0x2a847bf83cf1ee6)) (q (w 0x6b41e0862d136a 0x196e393872f07ae 0x1d9c1cf86ff0bf1 0x2a863168ede936b) (w 0x3d7c5d9c2b91e35 0x22a44da851f0a6e 0x40c3168d7b1d66 0x26d62b380d30e5e)))) (q (q (q (w 0x24e44d68cc91235 0x27ec38b88ed10a2 0x4a42578ecf0a6e 0x2eca094c3c10c5a) (w 0x228419d4bb38c5a 0xcee00684ff1766 0x3b2c0c282930e41 0x4a419d83db005a)) (q (w 0x3cfc5438aa10c92 0xee40d6862d136a 0x34c006872b0e5e 0x2c1dd87270ace) (w 0x4a6216865b07ae 0x1c8214ccd7b0531 0x35ec7598ad3052a 0x2a1c550433b81a6))) (q (q (w 0x40c32f833b1e7e 0x3ad219dc62d0ace 0x3a401481850532 0x3c7459b88a081d3) (w 0x3cfc5438eb50572 0x18b419d864901d2 0x1cbc2b3800b0772 0x10b41dd800d0e56)) (q (w 0xf5c32d81ad0252 0x75414b882081d3 0x3b8435587470c56 0x14dc7af82b91e5a) (w 0x34c75988a90a3e 0x4a639386590cc2 0x1ce418282931041 0x3b843a38a8b13fa)))))) (q (q (q (q (q (w 0x27ec38b8f2d11ce 0x18ac0ea862d1d8a 0x1b6415c86610cb2 0x4a401c80371e7e) (w 0x1cac397800b0772 0xeec2b380d30e4e 0x2fb44fe4129885a 0x239c79e8a8b0dfa)) (q (w 0x3ca44f88e930e2e 0x18b432c86611d8a 0x14945f080aa8533 0xa6428e8f3f1152) (w 0x40c1dc86590cc2 0x159c395872f0016 0x10b41dd87270252 0xf5c0d6865b01d2))) (q (q (w 0x273c76b89f48157 0x2edc74789ad137e 0x61446f8bc50572 0x14d41ed802d0a86) (w 0x171c32986510b4e 0x1cbc006800b0c8a 0xf5c39581ad0156 0x4a65458f7881d3)) (q (w 0x14640da803b0bb1 0x3d4415c82b71e7e 0x3a439786450ca6 0xf5c00683bb0e56) (w 0x3e2a074c0ab035a 0x3ba14cc53d0a46 0xcee1dc800d1a3e 0x27b228cc64d1eb9)))) (q (q (q (w 0x15fc4b1465b9e0e 0x12ac36c46fd92d2 0x3d246fc89808e43 0x208653a8ea71e8e) (w 0x1c8432e82991a3d 0x2c1e785230a32 0xa6670d83b9001a 0x3d324dac5d11d05)) (q (w 0x1ce447e886b1986 0xb40c28293060a 0x27f476283db1042 0x6d415b48218782) (w 0xcec410864b13e3 0xa644da8ed9001a 0xa662d38e1b0e42 0x3e0c32e8e171e3d))) (q (q (w 0x2ac0d68299085a 0x3a42d383d70e56 0x84401740e98e5e 0x1d8c083839d0742) (w 0x35ec14a8f42820f 0x191432985671d66 0x6d415f8e708533 0x41c14c80371e7e)) (q (w 0x40c29183d10a6a 0x3439785670016 0x41e32286530776 0x6d415f86451ea1) (w 0x41c45480371e7e 0x159c32886530c8a 0x41e1dd800d0e5e 0x159c7598d7b1e2d))))) (q (q (q (q (w 0x1b6415c8d1e8533 0xa6401c80371e7e 0x35ec14a42998cba 0x146414c433b9d66) (w 0xee41e785230a6a 0xeec006872f0016 0x3b3c51c4107820e 0xae450842998206)) (q (w 0x22a479f8a870a33 0x1cbc0838299085a 0x1cac39380e90ace 0x2c1dd83b90156) (w 0x1c5a055c1ad07ae 0x11e41ed40e9951e 0x6b627d80aa820f 0xa664de84bd1349))) (q (q (w 0x274c4b281931d5d 0x25521ddc93313a2 0x3bac05543d79642 0x14ac5d340ab835a) (w 0x10b61008a0a835b 0x10b46b082011409 0x2a9c1b5874b1c52 0x2e8a1b5cc4d1eea)) (q (w 0x1fd4128442d8d7a 0x1b1c3ce42518f3a 0x140c03b854e89f7 0x208618f873a8feb) (w 0x2e524dac5911e01 0x131c3834aa189b2 0x26942bf89aa966f 0x2e8e1df800e972b)))) (q (q (q (w 0x26da5d9cc011641 0x22ec33a4b95972a 0x2f164698bc68ceb 0x31da5e3cd1b165d) (w 0xc5418b82ef199a 0x106c22e84c297db 0x46c06244198832 0x22260c888888237)) (q (w 0x300616e82e71211 0x330e189826905ed 0x106208dc1250235 0x2f9a20cc77d10ca) (w 0x2d2a154c3e70552 0x36c424888d1115e 0x2f9e2fe861091a3 0x93268fc099001d))) (q (q (w 0x2fb4604424d861a 0x2cba6d8ca8b1176 0x2642714c5890b0e 0x261a738c97b172e) (w 0x241a741c9850d7a 0xae2483c2e305ca 0x31741cd4ea798ba 0x133c37f84cb14a6)) (q (w 0xd0c15b4eaf8ece 0x23cc0c48f6706d6 0x27dc47688b113ea 0x2dca1b5c62d1eea) (w 0x23b44588e8f0d7a 0x20b25b9c9f51892 0x3584248812703a2 0x23b44588b4b0d7e))))))))) (q (q (q (q (q (q (q (q (w 0x255416e87190e92 0xa7474786bd1272 0x18b44fb89f516e6 0x19ea1b5c36b06e6) (w 0x1c9c1b54b738446 0x1d6e3ad874486d7 0x2d4c58485870791 0xc02283ed0a0a)) (q (w 0x1e9a584c9bf13fa 0x9e41f582ed1c0e 0x1e8443f88471612 0x190c093883d1a16) (w 0x321461f8d610922 0x29c44588b4b0d7e 0x1c643a488e711da 0x26fc4fe86bd1d1e))) (q (q (w 0x22c4476871684f3 0x1d242a08e8c85db 0x246c17688f319d2 0x9ec205827905ce) (w 0x14cc74642798d7a 0x246a176c7490a42 0xbb413c483d8a76 0xdac32f862d0aa6)) (q (w 0x9e639389390d7a 0x124428383b107d9 0x10fc42b884485db 0xdae66683af07da) (w 0x1cea13cc27913e9 0x1dd41d8c58918c6 0x356221fc5c31446 0x82c0b745079b82)))) (q (q (q (w 0x9e613c89f682df 0x1cda584c3211b7d 0x161c7778c4988ca 0x2a2c53889bf087e) (w 0x9261248db2887f 0x1cea13cc72b04f1 0x239c545831d1ba6 0x11fa666c8f10f0e)) (q (w 0x21845234ce98b22 0x87c11481ca948f 0x13020e5cd010e96 0x31da680c5e910c2) (w 0xd8401e4d5999c2 0x13045a84db386be 0x9c3ba88651446 0x141e1a6850696a3))) (q (q (w 0x27ea6dfc8fd0402 0x1f9c4c7427984f2 0x54c5424dd392f2 0x5641d14e078ece) (w 0x17d43678eba9d9f 0x1d9c54245f582a6 0xcb61968ec09daf 0x88c34681fb1859)) (q (w 0x58c0cc8351053e 0x1fb442b87dd166a 0x190c1f081270f42 0x2d2c6b082290922) (w 0x23b445d88b111e6 0x27dc4fe871711ce 0x3a3c4fa8e9d135a 0x6e431685530e56))))) (q (q (q (q (w 0x1d2a13cc2790caa 0x33846ac8b2f09f6 0x27ea27dc5b30b6a 0x294c1cd427984f2) (w 0x3a426acc25f0ece 0x254a13cc72b04f2 0x3a760c98104d2 0x9e2464cde51192)) (q (w 0x88c59a42798e4e 0x76a111c7ed10ae 0x2403d4ed98306 0xca41af839e9dbf) (w 0x1a8419b87449dd7 0x3c0626c89629ddf 0xc9c19489b51849 0x3c1e13487d4864f))) (q (q (w 0x3b5a097c139025d 0x5545574f1782ae 0x3c6e3ae87450746 0x243448787e71249) (w 0x42408582949e3b 0x3c965c089f88217 0x160c39b4f2993ea 0x6860d08e6a9e7b)) (q (w 0x10fa735c72f1e59 0x1cbc4c18c55196a 0x1c5c4738a8b0b82 0x27e44fd89fd139e) (w 0x1964293862d0a66 0x27d4359874904f2 0xada21fc27913f2 0x1cac46c4f439b8a)))) (q (q (q (w 0x27f44f489bf1bba 0x19644738a8b0a42 0x18b438b8279087e 0x3a343a4465993f6) (w 0x27d435986591e8f 0x1c9c13c843f13f2 0x10fe2d78e3884f3 0x288a32cc78f1081)) (q (w 0x1ade35b86e114c6 0x26023c7c06f001d 0x3a531c9970fce 0x32fc77b4e398136) (w 0x264c3f3897c9e9b 0x3d764ec8da51ea3 0x374a7b3c5e514c5 0x1ce25cac9b7172a))) (q (q (w 0x55c2fc4dd39df2 0x26646da89829df3 0x26fc7bd89ce9ee7 0xf5c4cc4f7f93ea) (w 0x3e0632d8a0a87af 0x228414b81810b31 0x3dfc4d645998a06 0x3e16137887e9f07)) (q (w 0x25d426c826f0fa9 0x3e1e4c689c913b2 0x25c27c4c2590731 0x238a756cead1f0a) (w 0x12945d148e38bf6 0x334c3f74ba38952 0x255416c89988fdf 0x3e2e16c895499a7)))))) (q (q (q (q (q (w 0x258c4a287711215 0x2ee610a8bb89f1b 0x3e3e4f68147123d 0x1dda7c8c4a5089d) (w 0x1eac71a4f938bfa 0x133c52947ab84de 0x3e5635e89c29c6b 0x25ba7cbc6bd1361)) (q (w 0x13641f3893d0f56 0x3e547cb8e830d7a 0x3e5e13789828f57 0x1eae74787ab0e95) (w 0x1eaa236c46d12f5 0x31944aa461d8c3a 0x240b68f151306 0x144c0408d9b0576))) (q (q (w 0x2b5c45688b310be 0x18b41f389bf09b2 0x3a744d68e8f0ca6 0x194430e82790ca2) (w 0x14d44fa82790ca6 0x2c2c13c461d84f2 0x6247a1461d8c3a 0x1eae47e88af11e6)) (q (w 0x377434684fb17e9 0x3d543d58ddd0d16 0x27dc4c189e91d3a 0x27f430e862d137e) (w 0x27dc6258d6089f7 0x13ee27d89f48f57 0x27dc2918e8d17e9 0x27d427d861d04f2)))) (q (q (q (w 0x1876576893289f7 0x13ea78ac16d001d 0x37e44e744fb8e56 0x3d0e4fc89f713d2) (w 0x19727ccc4fb0e56 0x36c43a54f9b8a7e 0x195c75088ad1536 0x27dc4e78e9d1f36)) (q (w 0x1cac747898313f2 0x3e6427d82790c5a 0x3ba44504db193fa 0x9e4296865c9f33) (w 0x3684586465d89f6 0x195c4d6872b13ee 0x13ec4fc89bf0cba 0x27f46d882790a0a))) (q (q (w 0x14d42918f768cbb 0x197613c865d09f6 0x283a6d0c6b313f1 0x2f144fb4db18d66) (w 0x23fc4fc89ad13d2 0x3c8c76289fd0e6e 0x19744fa4bc58e56 0x1ee63dc84f08cbb)) (q (w 0x27a448d83471571 0x26644c18955137e 0x1976393865c9573 0x1c2a7bbc6391271) (w 0x2ea7cdc47d08ea 0x2b2c69240bb8596 0x291652282949a4b 0x12dc51d4f9d8e22))))) (q (q (q (q (w 0x2f74184830b0442 0xe0c67185eb1826 0x23d441a889b0172 0x41403d44b7828e) (w 0x197452f405580aa 0xa5c7658bb8820b 0x1eaa47ac055052a 0x4164fa81050e56)) (q (w 0x36843d5cb49139d 0x14b45e24bb9820a 0x27a44fa8bb9020a 0x10862108982820b) (w 0x26441a280bb12c5 0xb04162890e8177 0x2ee63b08722868b 0x30125e2c1050cba))) (q (q (w 0x390c0c383a3042e 0x97c0f081e302da 0x3e7e4068200980b 0x2cfe13782cb167d) (w 0x26645e28da1172d 0x1c8a5e2c9f51306 0x19745e28fa18eca 0xb2c4844105820a)) (q (w 0x28b44b44345868a 0x2d062728b408cbb 0x1f8a5e2c39303c5 0x4123f1c7e71a92) (w 0x11c435341058e4e 0x3e96747887e9f47 0x364279bc0431e6d 0x115c67c42198432)))) (q (q (q (w 0x33e62538ec888af 0x3bba6c8c3631c1d 0xdcc1a24ec98eba 0x33960d88ce4868b) (w 0x3c4a6a5c2dd1a95 0x1a8476a4eef84d2 0x3b6612c8ed89dab 0x37ba681c1b11a05)) (q (w 0x17ec35f4def84d2 0x1613d80048d7f 0xc9a556c6411559 0x1d9c60243278ece) (w 0xcbe1978a92980b 0x39022b1c4db0ac5 0x17740204a938666 0x29863208a609c83))) (q (q (w 0x3652154c6350551 0x17fc43d4d95996a 0x1e4e361879290f7 0x13ca25bc373096d) (w 0xb5c4854f1380d2 0x3ea65de8a749f4f 0x1c0a7d5cacb0e6d 0x26425dfc709177e)) (q (w 0x163448d4fad994e 0x19444d64faf9332 0x3ebe1348fae9f63 0x32427d9cca71335) (w 0x2da47ce4c91828e 0x2da65388a8b10fe 0x4144fd4fb590e6 0x2cfc4048d6c820b))))))) (q (q (q (q (q (q (w 0x3b4a59fc1470596 0x308475d4d6d8e56 0x3ee652983a29f6f 0x26f44c88ae112c5) (w 0x1cbc0824fbb9372 0x2a2c39f41058e2a 0x5c32c83c88e7f 0xfa61f48be6802f)) (q (w 0x21c232cc6311a71 0x2b6a438c4d90afe 0x281c3a84adb89b2 0x3a34438891a940f) (w 0x21c64cc896b13fa 0x2d225f3c86b1651 0x71439d4d399b42 0x3ef61b38e0e838b))) (q (q (w 0x3efe15d8abf0571 0x3f0601388410791 0x242c692cd251641 0x34927e1c57f128a) (w 0xc143bf4d258afe 0x3c740a38f669f8b 0x69c0f04f678afe 0x1d8c5de425584aa)) (q (w 0x2dd61628b749f8f 0xa327cacf951381 0xb040e24fc980ce 0x35441bf42c184ce) (w 0x37b61338dec9f97 0xe8a780cf0112c9 0x3ddc4fa41098212 0x30142a1801c9eef)))) (q (q (q (w 0x3ddc4d64c058ca6 0x3f3626c8b609eef 0x1a027e7c5fb0ced 0x3e9a7e8c6cf1842) (w 0x12a43144345868a 0x12843114fa78c4a 0x2bcc3114fd3894a 0x3a346604fd58c52)) (q (w 0x7827ebc9bf139e 0x6a43144fd9884e 0x8f436c4fdb8c9a 0x25527eec6290c46) (w 0x21c44f44f6f9ede 0x1d6454a4871937e 0x6a412981dc9fbf 0x28a62008a289fc3))) (q (q (w 0x18927f1c3fb1ad1 0x3f967ea8abf149e 0x3f9e25284a11699 0x8e611b82390c49) (w 0x3fa611a82310c49 0x129e25384ab0c45 0x188a58acb150079 0x39744504feb8802)) (q (w 0x18a45278be09cbb 0x293e32681ab1c66 0x3fb67e983bd1fa9 0x273a732c1ab1cc9) (w 0x246c4b58983167e 0xc641604b3f93d2 0x3fbe20386228583 0x188a59fcb3f1331))))) (q (q (q (q (w 0x51c48d4ff1877a 0x3fd60d486269fe7 0xe627fbc4d30e09 0x28a401e4ff982a2) (w 0x3ff6168896a9ff7 0x1c6a7ffc63b1359 0x2a2c76950019ca6 0x85c382500391ce)) (q (w 0x26b2802c25b03c6 0x2a9c71e50078c6a 0x12bc5ad4e3d91fa 0x96c0c181e296b7) (w 0x3b1471e873684b7 0x18bc31a89b29c7b 0x33ae3ce8ceaa013 0x178a805c3f7077d))) (q (q (w 0x246a22ec46308ba 0x392c38c500d9656 0x4046264803ca01f 0x404e4de8b531399) (w 0x26f44d58f7b1399 0x18ec500501593d6 0x2712804d009135e 0x193c7fa42998532)) (q (w 0x405e5468f4c9feb 0x27d27c3cf8711c9 0xb6453b5019a00e 0x45c05988b694ef) (w 0x3ab67568988a037 0x406a80ecdb512f5 0x335c2f185e5090a 0x227c5e98b531982)))) (q (q (q (w 0x23bc5538a7115b2 0x12162bf88e711ca 0x39ca80dc3090ee9 0x120c3c84e7389aa) (w 0xfa42c1858503fe 0x3b1c47186e90dce 0x22ec46988b1171a 0x1ab447388ed1516)) (q (w 0x271450a8a170d0a 0x26621f4c9c31382 0x1b9e4b586ad859a 0x283c2fd8f87142d) (w 0x3ffc4fd4a159416 0x24e27c3c9f91d8f 0x3ffe4fc88dd91ba 0x24ba80fc1a51f4d))) (q (q (w 0x3e1231ec63b0c7a 0x27344c0896909b2 0x1a2412586e8a043 0x408e1338ca28497) (w 0x40864f585fb2041 0x2bea105c20b03e5 0x3ab67478a131d5a 0xfa64de83e91391)) (q (w 0x24e2812d0170e2d 0xbf2813c99905c6 0xb1c811502981be 0x2a2c6d189f6a047) (w 0x1b74509871711ce 0x285650a8a049b47 0x27b481088e7142d 0x3ab450a8da313d6)))))) (q (q (q (q (q (w 0x30d470543e987d2 0x32d47148d94942b 0x2ba657482aa986b 0x243a67dc68f19f5) (w 0x1e526cac92d05ce 0x248a6d1c68b0d1a 0x1cbc4c149238596 0x93612689389c53)) (q (w 0xab2756c3dd0c45 0x3f7208bc119022e 0x189a08cc5d10a2e 0x3e7c6d745178312) (w 0x21fa6d7c2d70696 0xfdc73b44e989d2 0x25c0a88bfa9f3f 0x40ae2f389fca043))) (q (q (w 0x1026204800b015d 0x3c3a816c58f0e99 0x11ec3858f0f9426 0x68c0ef502f8782) (w 0x40c600780af02fe 0x273c67f853b137d 0x151412f8a1313f6 0x1022819c3dd0102)) (q (w 0x10260db803b006e 0x69c01e83f32061 0x5b42048bc30132 0x6481981e11c16) (w 0x3c57c803c834f 0x26c1fc83f5013e 0xba0d3c019034e 0xe62204ca531cea)))) (q (q (q (w 0xdc12981e1157e 0xad40db4af98076 0x39d657c81e10732 0x40c62f3856b13cd) (w 0x1c140f0823d036d 0x11ec5808f0f04be 0x3c3e0bf84330782 0x1c5c4728ad91a25)) (q (w 0x273c4df89e913f6 0x69c7874d139426 0x2646898655099a 0x15042a280810032) (w 0x3c3e297853b0196 0x195426681a70865 0x3c1e68d130032 0x15042a280811e1e))) (q (q (w 0x294c0bf852f0a76 0x3824705816d1cea 0x33400c825f0caa 0x150429d852f1a26) (w 0x1cea0d3c0810a8a 0x355c4e74d138bce 0x2b7473ac9dd13d2 0x344e4fe8d1311fa)) (q (w 0x344c01e84a70acd 0x30f2689c08104a6 0xdc41d087691496 0xc9468981e10352) (w 0xa5419e864f060a 0x408404c80571602 0xf3423d8479001e 0x14bc29d85410a8a))))) (q (q (q (q (w 0x193c00c8e21019a 0x10ca02bc0cb034e 0x344e1fd8c3d898a 0xfdc787c1d30c51) (w 0x25c09a800f0732 0x33414d8af9007a 0x69c32780191c42 0x3e7c00750338196)) (q (w 0x94c0f04097812e 0x15c68950358352 0x15e0d3864f0032 0xe8c21984c90ed1) (w 0x2bc0058b0107b2 0x40d401e83fb162e 0xa6a057ca530c9e 0x15c52980af1e1e))) (q (q (w 0x15042a2803d07f6 0x32c066852f0a76 0x640d3864f206a 0x40cc04b8a5280af) (w 0x193c71080570072 0xa4a02bc019034e 0x2be0bf8097866a 0x33626d84d91395)) (q (w 0x69e066903109e5 0x39d214dcb6519ad 0xf6638b88e515b2 0x39242d487891aad) (w 0x27a41ec89e513ae 0x271c6f189ba87b3 0xf664f483d91372 0xba3c4ca19001d)))) (q (q (q (w 0x60c7554a199db2 0x68401e4de3805e 0x179c4e441a182fe 0x29c444f81a70bca) (w 0x21a273ac8e711de 0x275c72481a70b52 0x358a434c9c713ca 0x69c4dc89bb0a16)) (q (w 0x239473a8a7115b2 0x21a41ec871711ce 0x382a1ecc9e91426 0xf2285c18304b2) (w 0xf340074869a06a 0x392600c84cd0866 0xf3408184750865 0x9e47248e73001e))) (q (q (w 0x176429d85450032 0x3922081c5410a5e 0x102408183d90caa 0x14ec2a08545019e) (w 0x40e00c81a10a5e 0x6412d8e49005d 0x15042a283d904b7 0x640d0852f0a76)) (q (w 0x68432a83d88343 0x14bc29d85410a8a 0x2be41488e0a8343 0x15c00c80d104a6) (w 0x40c0d08279007a 0x1cac1f441038a8a 0x154c39789fb139e 0x11ec21941a187b2)))))))) (q (q (q (q (q (q (q (w 0x2bcc0d084cd0e0a 0x9e41ec41a183c2 0x2b040d083d98caa 0x1bc01e840904a6) (w 0x151402b80190206 0x40e297853b0a82 0x68600c8a1503c1 0x15fc2578db10dd9)) (q (w 0xf0427984331412 0x23b45758a7111a6 0x1c5c26c89f511ce 0x26fc4fd89cf13d2) (w 0xf64121825f1426 0x28561b28ff887d3 0xfa470581a10522 0x14ec2a0854507b2))) (q (q (w 0x54406880370a5e 0x2fea579c0570032 0x392602b807502aa 0x10cc15c838f205d) (w 0xf641f484c50342 0x15c00c840917f6 0x14bc29d85410a8a 0x392457981030076)) (q (w 0x96c3b483a28207 0x784705816d0522 0x151400c83d907d2 0x3924297853b0a82) (w 0x40e08180cf00de 0x6860e98a15036d 0x6de5388f4f09e5 0x27a426c8fd710e6)))) (q (q (q (w 0xf741ecc9cf137e 0x14bc29d85410206 0x14ec2a083d88207 0x3478a43d98a5e) (w 0x1954704825b1c16 0x239a1f4ce4904be 0x27a426c8717036e 0x284c4df89fb139e)) (q (w 0x15041ec83dd07d2 0x1bc29d85450a5e 0x64081813d01a2 0xe1c28c410380ae) (w 0x2fec2978541064a 0xa54081805b00ae 0xf41f98c3c836f 0x15ac57743d9879a))) (q (q (w 0xfa64e489d913ce 0x27a428ccd3913e9 0x16c0db4a15939e 0x11d42d241038206) (w 0x1c9c5578f1b1b16 0x14ec2a0825f0caa 0x1e3a0dbc3351c92 0x108c26a8295077e)) (q (w 0x10a619a85410852 0x3c5457c81a107b1 0x40c19a806f019e 0xbc0bf801903c2) (w 0x6867248e0b0306 0x2c021eccc451105 0xf620d0c1030342 0xf7450987270e4a))))) (q (q (q (q (w 0x3c21483cd0866 0xbc580806f015e 0x151400c81a104b2 0x3924297853b0a82) (w 0xaea057c103036e 0xe620d0c29303aa 0xcd414981d91aee 0x36847964259819e)) (q (w 0xe641b083cd93ea 0x68412c829303b2 0xf320d0c0cf066a 0x94c560839906be) (w 0x2c0419a80cf0342 0x15c08181b7015e 0x2bc327850a815f 0x2bc3278f9e8343))) (q (q (w 0x39240d0802f0032 0x643278e21001e 0x1b547a141b7815e 0x408401e85410a5e) (w 0x193c81a81b700de 0x40845718019015e 0x193c81a81b700de 0x1c120dbc0af0032)) (q (w 0x133468986d108f6 0x96c1fb8f1484b3 0xf40a880d100de 0x97c73c8e0b04b2) (w 0x38840d0802f036e 0x3924057864f206a 0x382a02bc01900ae 0x15c12f8e7917fa)))) (q (q (q (w 0x1bd447d40af8032 0x108c80241a18866 0x1f42cf81a10c42 0xe8c09a853b01a2) (w 0x2bc01482151f12 0x39e4705803d02a2 0x6481a805704be 0x2ebc00183ee80fb)) (q (w 0x212426c8cd70a1a 0x3f4c22740af8efa 0x32e06585008343 0x21fa0dbc64d1cc9) (w 0x9ac34982158c06 0x96e300869284b3 0x26fc4ee856b13d1 0xf841f28a2487b3))) (q (q (w 0x10a60d58a5c87df 0x1d2a219c08d1aad 0x391a227cbdd1e32 0x1cec22d84d581e6) (w 0x157c2ae85018e6e 0x22042eb856f09c2 0x1e7c691450b91fa 0x1ad430b459f9bde)) (q (w 0x6ca1f2c19307ca 0x1bd631287051fd2 0x25d448587e312b9 0x26423cfc96912be) (w 0x2fa2441c9a30aea 0xd2c4ca4a5d819a 0x15d44df4ac192ce 0x2bce69f89fc95df)))))) (q (q (q (q (q (w 0x33652e80cd1371 0x2ee252ec5b91981 0x3c345624af98c8a 0x26f25eec9cf13d2) (w 0x27a25f4c9cd09b2 0xd2c6984bfb95f2 0x30f6058887097fb 0x30f661e8adf12c9)) (q (w 0x25aa285cadd0a15 0x191452f899915c2 0x348e57c89e9139e 0x2ee2bf80bb1225) (w 0x2644419830d0251 0x3d044fe857f0176 0x2fec57c8d230a62 0x2ee3228a5f0e5e))) (q (q (w 0x329c0928aa319e1 0x23dc13788591032 0x1f9c3cf87e3145a 0x266478688db061a) (w 0x27f44c1880d0a0a 0x12dc2968b948253 0x250c4d1898d0592 0x4a447e8f1d1dee)) (q (w 0x348c298872f0176 0x2fec3228a5f15f2 0x4a66ea89dc8177 0x297c164c99912d6) (w 0x2ee5fd80bb0c8a 0xf6225bc84f1991 0x2ee57c80bb0e4e 0x2abc1ecc0790529)))) (q (q (q (w 0x20ce560874c8f3f 0x319a46dc72f167d 0x2f2c5874ac1801a 0x375c0b6820f042e) (w 0x148c46d4b9598ce 0x311441948db8a7a 0x148c4f4856f11b6 0x25d421f89d891b7)) (q (w 0x1aac4f488db1346 0x140c269805b0dea 0xee4200802d042e 0x2e540068b0f030a) (w 0x297c57c85691676 0x2ec29185390c8a 0x3a5c71d874c887f 0x2b844e746f592ea))) (q (q (w 0x2572587c52311b7 0x259c2d78ca70e5e 0x15bc2918b0f12ca 0x16bc39788e0972b) (w 0x148c5ca8993132a 0x10fc37a89e90ade 0x2be405d8b3b0a46 0x25da05dc64514be)) (q (w 0x297c46d899315da 0x10fe57c89e90c8a 0x27642b7872f1395 0x15bc39789948deb) (w 0x10fc37a8ae11346 0x297c57c8b3b13d2 0x25d221fc96b0c8a 0xc245e346f58dfa))))) (q (q (q (q (w 0x34ec41a80b90e96 0x38cc0c482ab101a 0x16043a58c150d56 0x268c4e482cb0afa) (w 0x3c34298892513e6 0x1cbc7a0826f14be 0x10fc29186f52056 0x2be405d8b3b0c8a)) (q (w 0x2be421f8523197e 0x22840298e5c8173 0x2cec57c8f228177 0x10fe3228e648613) (w 0x3fac00745818172 0x3efc15d86d1035e 0x1914291853d015a 0x2e418485811146))) (q (q (w 0x27642b789ca91b7 0xb845e64b95939a 0x245c4ca8935178f 0x24dc5e38918932b) (w 0x2f1c4d14bcb932e 0x2f2c2b789251286 0x1aac7564bc7932a 0x1eec56c87490a2a)) (q (w 0x204450805b178e 0x1eee15b82b9035e 0x5bc0f8820d0525 0x1b2c61083bd0d02) (w 0x228403c87311966 0x38341b481af001e 0x297c6228b950f76 0x14e429e8b3b15f2)))) (q (q (q (w 0x228c46d86450a46 0x1e605c83090b02 0x8367af8eb70571 0x189431181af19b1) (w 0x1eee2918e14877b 0x1cbc10683bd0d56 0x160445188db00f2 0x2e4184853d0a46)) (q (w 0x2be43228a5f0ad2 0x1aac39787ba80f3 0x2e63228af914be 0x2e47f88fd31fdd) (w 0x2e629185390c8a 0x6cc10684fd0b31 0xc264518523006e 0x13f4397833b0acd))) (q (q (w 0xc242ec88a30b32 0x188c31283b90802 0x159a184c523001a 0xa5c3978d7b09fa) (w 0x33e420382930072 0xc2431286231e2a 0xc2645185230a72 0x319c0d7872f089d)) (q (w 0x14e429188a3001e 0x1cbc1068b3e8773 0x148c450805b09fa 0xee4006803d1146) (w 0xc2435586d10da6 0x191457c8a5f0172 0x142c5b040b98a7a 0x13844d1890f12be))))))) (q (q (q (q (q (q (w 0x2b840a3890a841b 0x188a184c89b0bca 0xf741dcc7490d56 0xc2456e850d077b) (w 0x83662284e1041a 0x8344c98dd512c9 0x8364f48c451066 0x22846af805b1329)) (q (w 0xadc15c81af0102 0x1efc56e874d0686 0x3fcc2f243099136 0x2e41068c450612) (w 0x2cec29e85390a46 0x9ec52f8af900f2 0x191452f89990c8a 0x2be44f48523139e))) (q (q (w 0x297c7be40b9887e 0x25f2106c0b90c8a 0x31c416587e30e5e 0x3a5c2d7899312ca) (w 0x2be452f820d188a 0x19142918b3b00f2 0x2e657c89e90172 0x836282829d10e1)) (q (w 0xa5472a88371125 0x16c04083dd052e 0x2b745a98e031982 0x51c2f2889b10d6) (w 0x27cc4d189751392 0x2ea165c505124a 0x2f8415b82b902da 0x2b1418283430526)))) (q (q (q (w 0x1e444c8a8b0e76 0xd0c56243098172 0x142e05d843f8572 0x6bc2c0ce0d056d) (w 0xda4722803c8b33 0x142c5f081ab1f7a 0x51c653890d0b32 0x14142a483090bca)) (q (w 0x2cec05c820d0596 0x191452f8af900f2 0xb2c61e890a8597 0x2cec05c820d0a0a) (w 0x26643228a5f15f2 0x8365fd864514be 0x16c4df83bd15b5 0x2e439d8305052a))) (q (q (w 0x22da165c64500f2 0x2eec07b80af0696 0x17946608d5316a6 0x2f8406543098b62) (w 0xd0c1848fbb0572 0x338c5a48ac5045a 0x24044358add113e 0x141430382cb11fa)) (q (w 0x2e410689e90162 0x191452f8af900f2 0x3bda065cb3b13fa 0x8364cc891b1922) (w 0x16c44c8fc50529 0x27740a38d3f0bca 0x83439789991236 0x1e459d89fd0a62))))) (q (q (q (q (w 0x32c4e7864514be 0xb2e7c7899c841b 0x199c4cc85070e9d 0xb2c26d855d0876) (w 0x273c298872d13ba 0x81c43388390e5e 0x27f443588fd0e76 0x2be403c8b3b0196)) (q (w 0x2092165c64514be 0x3d742988f6708aa 0x1cec23082070596 0x2f4c2f285e30e6e) (w 0x29c4435889911fa 0x32c4fe827b041a 0x2be403c8b3b0172 0x26fc5fd864514be))) (q (q (w 0x327c5fd40b98172 0x2e2065c0b90e5e 0x24e205ccaf91d1a 0xe04121896b162e) (w 0x740a38ced1c22 0x2be44f485310a5a 0x240c3c3830d068e 0x246c32280790fce)) (q (w 0x32c4c180b90a62 0x1e63228a5f1332 0x27f205cc30b2035 0x329a03ccb3b00f2) (w 0x10cc48d40cb8b56 0x134c0168260841b 0xb2e2dc8b8084c3 0x119469082590edd)))) (q (q (q (w 0x158a184ca7109e2 0x114021887f0cd6 0xf0c349830900d6 0x136c278846510fa) (w 0xc1e4430b94e2 0xc2412d887e8703 0xc2c1c0806b0502 0x9c3d98841118e)) (q (w 0x3f42328b2f0ef6 0x350439b84f1040e 0x96e5458a7109b6 0x2ea140cb8b0e2d) (w 0xc2615b82b9035e 0x1a243ba806509e5 0x211442b84411942 0xf1c1e1848b07e2))) (q (q (w 0x234c664841b0aba 0x2274435884f10fa 0x445b8889b1132 0x246c49c84bd0b56) (w 0x2c1c3038505135a 0x14c42968a950dba 0x3a185c56b09b6 0x26e04f809b162a)) (q (w 0x9865df82610425 0x21fa14dc29b0e35 0x175a1c0c4e30c02 0x19545f243bd8b4e) (w 0xb6410043f184be 0x14341d784408867 0x138e27085b90aca 0xfac3b780151111)))))) (q (q (q (q (q (w 0x1e0c154808d011e 0x17f430b8c3f15b2 0x1c3c15782ab0246 0x23b445886370c26) (w 0x2394517819305a2 0x1b142488616802b 0x4420c42a9959e 0x158e22e84f08a17)) (q (w 0x161c2ecc68b0e6d 0x1a3418f87388cd7 0x1b4e6bf89648d13 0x2e92216c5b90859) (w 0x71a3a7c4db0b72 0x1d323ddc6450c9a 0x13d23f1c749045a 0x20ce3b98d0b074e))) (q (q (w 0x6ca420c4db1209 0x10f42b2487182da 0x222613882730eee 0x3054258c7e30961) (w 0x21f46d348938b56 0x824131489d91ce 0x236e1fd88fa9147 0x1532492c0b70a39)) (q (w 0x27924cac5f909a2 0xeca58ac9c70aea 0xeca59dc1ab0c92 0xd841cf41f183e2) (w 0x7c43404b3f8652 0x207417b41f18e5a 0x1c1423581f0903b 0x7c6365802d0d2e)))) (q (q (q (w 0x3bb410c847b0a05 0x16e42eb446b852a 0x27944b9898b13ae 0x259c159897e9317) (w 0x272a461cd311186 0x25f44ea89d799ee 0x30ec6f149e593b2 0x1e4703854e96a7)) (q (w 0x28bc46189e49717 0x3e1c38b48c391ca 0xe641a188c313cb 0x262c312818903a6) (w 0x1cb4732872b0cfa 0x34c44ee467d8d46 0x153c0a9867c9187 0x40d4200803d1716))) (q (q (w 0x5fc1df8c7f003a 0x402c14a80730526 0x2d4c23d887508e2 0x259c576897e8cfb) (w 0x1d345fc8a4292cf 0x13842868add11fa 0x175c4c0496792ce 0x273c4b38a4392d2)) (q (w 0x3994396872b188a 0x2e2c351867d0a6a 0x100463f9035007a 0x402c1df801d07ba) (w 0x2d4c23d84710d06 0x5fc14a807310ea 0x275c4be467d8526 0x1c5c4fc88c313b2))))) (q (q (w 0x36441a189679316 0xd944b342418482 0xf40a983990686 0x1cb4395867f0482) (w 0x19340ec86a30a9e 0x187c30d862d0c92 0xefc33e840118fe 0x1cc0bf800f2016)) (w 0x11c414a829310ea 0x120cb5308f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,131945355190313),(3,222655534088210),(10,113945723106197227126054953),(11,2804229396314603192329),(18,1315105519970877477),(19,224855228514332),(26,222656339492894),(32,123156577083445),(40,126033542186047456325828627),(42,116558635663509),(43,905329640121639065),(44,873787398487720084),(60,136905372786869),(62,596757225156414555084433989785),(72,846835010684043062270151082008),(75,139101174407332),(77,596757225156455090229926371479),(82,968380583385489559),(83,999917328065290387),(85,129758010237125),(87,465523227511552005697920345700783280603160),(91,123710025162926),(92,1769956439361036347),(93,7822234731155253559447),(101,53332421386299),(102,119861130461267),(113,873801142920011931),(115,986394983572717723),(116,563016480854868028),(119,131957100691550),(129,76170813043325184521871513),(130,136904634491092),(131,121510263587013),(132,9445602263833278390421),(133,12148023453),(137,9298154414233064259749),(139,11437233557518980227103),(140,72544183298066368662560983),(141,10330604554030355259400),(142,1270064574820999191),(144,7018411948854286449054533474811925),(148,119853277519927),(151,9445737374571684036767),(160,84627943612281336904228872),(165,29017023774026831604449304),(179,6937391252185303855909118816043030),(180,1342130966160039973),(181,129358678485806842428817443),(183,11476992165),(207,123159329726664),(208,8634121188616904990914),(211,6896643254729257418522860743991316),(214,69823768117495332001464478),(219,136904701305001),(224,102763159162152673310318617),(225,93090424327064095132295193),(226,37782326334113491792052244),(227,131952670105653),(228,1342132618984276011),(229,10920940896786781118500),(230,50516667710399487297460785818942865416),(232,1116927346164015145),(242,4612100382032457539620),(248,8892389116999288594608),(252,13208377722364784074790),(256,15495828007607733780533),(261,1053937981793280162),(262,12618257546893115187255),(265,633898146676441610717519790248),(266,1878059873988919331),(268,15906611389),(270,7584178238),(273,534984030597854537199767943973984578928679),(275,7017946483097062294205434597572642),(284,127558852403371),(288,623993417177998960217692741801),(291,13577312602188096593961),(292,96718677547956825762406441),(293,111225344864161332294164521),(294,415985636301210345525792481339),(296,33852800929542432855785502),(298,8892375579258613211272),(300,8458666058925291032380770366095395),(301,1032479775828355160137720332309),(304,42540184515161372647941853069813596328),(306,1080969476504428716),(316,136355080093915),(320,4612231013362907709500),(332,8855446078258770772049),(333,4464535452037144838166),(340,1612345848116142118),(344,93696215424967663082061846),(345,1396148323769171990),(350,855784545655709849),(352,4612100385330925314068),(356,119859653820513),(357,62129319927895),(374,1468225710895726663),(381,6369374840931900075437192479227932),(388,69823288358016634351583384),(389,633900564269749809517091840085),(392,27771832019767212778682738855730255026156363653128),(403,596755109204247378553447342240),(404,112163139592379),(406,102816485318825),(407,869297544702107805),(413,837769047097696402),(414,14228742341),(416,1135019818724311220),(418,6715425574330449731637),(437,492747146356921428730651661436357268004906),(438,131957302050973),(448,1878059874324602930),(472,14021056788617881100317),(473,1085496718383702182),(476,127558852591710),(477,7261682063566814223793992525217878),(478,14965760055),(482,77380144857966262831554733),(486,131956831895734),(491,1711473423597674588),(492,117110606307485),(495,6912958543),(498,886399224120123071630772985897),(500,871585958027287738181166571552),(501,31133049908326391303356434),(503,31132533399492327435911186),(504,8892402623947866644649),(516,7527140876318724554900),(518,102762347536947974739910709),(519,1085491219281576092),(523,14630527038),(524,54500619714577705045194296600331272200),(528,12483723315),(532,1040449724912951465),(533,1414232549790023706),(534,264950604278852041168223092806),(537,15495828038394260734005),(539,1540282755446284355),(543,100615381065815),(551,105565600006254),(554,940940819941138015565172400156),(555,1486237360290619461),(558,1585320401457225797),(564,124523344331401877609070660),(565,1067470222628659348),(566,954865387798429759),(578,933444572132131420934735659054),(580,986394981894971547),(587,130568047225458517709766726),(588,5192893617573409530845895238336604),(589,1008921229187940551),(590,9445818463006825767088),(591,9445818463007429746864),(593,122609439637699),(595,127558852796623),(600,7139717694815128862210074102562846),(602,228706539601976),(603,127243279797535159152353305),(605,12987016787981570318413),(607,7382720591),(618,32946032777861764011687963),(619,4868367632043137927903439725592774),(622,31132976175410885589000222),(625,3858494480456550634180848156528324769718059026),(628,1878054926790574099),(635,12765570287955625025562),(637,9298244508768351772858),(640,940872212183290680807919091739),(643,940872211925049781172407099436),(644,29017208394613598349262876),(645,446469076701820559730231677749914520240153),(651,1071984270166769703),(652,131956831166551),(689,871612549930666696256699121741),(690,57491017589530227767376192838092308498),(694,126941232931663381042520114),(696,9187518980837935972488),(704,127558852468902),(710,93090424349585941761245209),(711,12482764855),(716,127558852468899),(717,123709890928812),(719,475425194748370543794914213908),(720,139103322218668),(726,9445746380121670418456),(728,12986944727638753140767),(746,123160269373654),(747,6308716599),(748,1711436585058926669),(751,14362075227),(755,1008926177526521949),(762,596758434229893701691321483425),(770,1765463286167887918),(774,12654718649889257062408),(775,92367097372725),(782,7895963121615360155688),(798,900812292571930729),(801,1765463285496799278),(812,111225344864159132801376304),(813,8634085149369223168093),(814,1008906379471880251),(821,1711436585058869325),(826,15385080012813586153546),(836,1711436585058607149),(845,139104127639708),(846,886434589627569891270956990502),(849,138554573168874),(850,3121521),(852,138554371817629),(854,105561236906039),(859,7951576108575361786147479936008270),(863,13208350699117684842537),(868,37782289553216984526004244),(871,132507192090782),(873,963870383198134326),(875,1058472919313989790),(881,68623484573631200623280618130997714962),(882,28714792440736857998065692),(883,105565331071033),(885,11363640238757300838436),(887,72846599242925462586622112),(890,9298167936026592124982),(894,8265096208206829166646),(902,11438021766069455618103),(905,237501088940082),(912,1080995317913739438),(927,15385147566806989807669),(935,272378244514564322817617862729),(941,9335137998564702781628),(951,213859441066002),(952,12544200348022960726041),(953,216058464321554),(954,216059135492124),(955,218257487577106),(956,220456510832658),(957,220457182003228),(958,224855362748446),(959,229256563753020),(960,194071923327032),(961,3481897),(962,188574365188152),(963,3547457),(964,873797844854800530),(965,213307940339721),(966,3252489),(967,873797844385079445),(968,27203708975719462916685852),(969,114852565049366588005195806),(970,217708402933788),(971,462799971675467593026881775148632824332316),(972,222656205258780),(973,129660651843928801602093075),(974,213860246470686),(975,9335137999113653026997),(976,217708537167902),(977,1071983718196240559),(978,99136381820408424284102681),(979,29017724957496355705962526),(980,36574175502958530512158776),(981,14362198113),(983,3219733),(984,3252501),(986,37782141979267693317365785),(987,3252503),(988,3615976216347537866802),(989,1121524415822520373),(991,3449113),(992,3514649),(993,3547417),(994,3186971),(995,3219739),(996,12544177830023884349465),(998,7139648369266160603111777978515480),(1001,3318049),(1002,227055728476210),(1003,3252517),(1005,3186983),(1006,3252519),(1007,67132017637903290322125572180225105928),(1008,2109625644049131889379999142412296),(1009,770095),(1010,102762273745468080341295129),(1011,1711436584052072507),(1012,3547433),(1013,3186987),(1014,3219755),(1015,1346600480524247074),(1016,12886425694),(1018,614085967448978315447620894901),(1021,231453774987314),(1023,29017651170518961221894172),(1024,3449141),(1025,12544222869319833788441),(1027,3547445),(1028,2547993),(1030,3449143),(1032,1544767111539646486),(1033,170980635459634),(1036,3383611),(1037,3416379),(1038,11474154070013546741802),(1039,255045269985462691974577700889),(1040,1711436584051974189),(1042,22971952030670855738851356),(1043,309507981736482249234144673822),(1046,23576414949485369715179550),(1048,12654934865557425012774),(1049,118789505945952442181124114),(1051,1044962120432017571),(1052,3383643),(1054,14295834648),(1055,3252549),(1056,37782916801080430097506354),(1057,3187015),(1059,3252551),(1061,257522661627167870579594543126),(1063,3449161),(1064,3481929),(1065,3514697),(1066,3187019),(1067,3219787),(1068,1396148323836420118),(1070,235302065684530),(1071,3514711),(1076,70126220861258183398899848),(1077,3449173),(1078,227807264501303328064137478169),(1080,819750800968704165),(1082,117110606307481),(1084,3514715),(1085,8052884166607562796324749555679273),(1086,3416411),(1087,229254751731762),(1089,9298113881829974696000),(1090,12987232960764153913429),(1091,3219821),(1092,4427168890484478487884139451902799893477351470),(1096,1139534415615500477),(1097,7139717694815055070730179637076012),(1102,113945280370823711748218962),(1103,3514721),(1104,99517077930132),(1105,1080961229026320552),(1106,28413151353713248679927833),(1107,93694961127440391994794022),(1108,7822320315492702863515),(1109,11585118262331840045082),(1111,3449191),(1112,3481959),(1115,23576414872910430543773720),(1116,3383659),(1117,3416427),(1119,1531274456948449348),(1121,14630445118),(1124,968380585264734377),(1125,33854018603831621241389086),(1126,968380584794800279),(1128,34156139382775537094877263),(1129,3481969),(1130,9445818460807802511536),(1131,123159933067357),(1132,131957099831405),(1133,1085498367583838409),(1134,136350717059177),(1135,1004420374849577106),(1136,105565600006238),(1137,13355951675504417628234),(1140,4464548965585208746009),(1141,1080992565643952187),(1145,1612347497450889254),(1146,76170148920002286040866968),(1148,207266331328572),(1149,1085498367583789254),(1154,4612172461069388365874),(1155,756688308402659385),(1169,9150269673678358126647),(1170,1013428126947328150),(1172,11363613216609780801565),(1184,2072666),(1187,14020390289414376366172),(1206,1035930181091246174),(1221,9150566962938932281464),(1226,42540326499454122751438858546780045464),(1231,1080990367291785275),(1235,77379554481075716529324191),(1242,123709890977964),(1266,1693489815440916601),(1272,8486358058452586397858),(1281,927842140230459543),(1283,1080992568865177662),(1284,9298240000219713241181),(1286,13208377722364716834889),(1288,123159665131702),(1289,136355549855849),(1290,131956832207062),(1291,206716307120231),(1292,61662338058802992224895112),(1293,1693419987928932408),(1294,4464580494080531169330),(1295,3121461),(1296,4612231013362907709496),(1297,215509513912350),(1298,2877989338365145890834),(1299,31132717844420014532444178),(1300,1040451924338966723),(1301,1711436585125814325),(1302,7382458423),(1303,3383607),(1304,3088695),(1305,158883859677202),(1306,2804202360970796040210),(1307,14351949731601798414357),(1308,75264229467180991491211424),(1309,2878034374362090684444),(1310,8892375584755768656008),(1311,1878051627853299732),(1312,7047376899518871273608),(1313,1008908583326974046),(1314,12544632746364417777746),(1315,64474697481076793869426940310706167833),(1316,131405465510046),(1317,132507192058014),(1318,1121523314097201315),(1319,1121523313090568350),(1320,2711877),(1321,112163139592373),(1322,3383655),(1323,118210252169375),(1324,1540287703517159503),(1325,179775386009630),(1326,1540281106178940998),(1327,136905372795073),(1328,4464440851153048338457),(1329,114856217869528184902123612),(1330,139104932921537),(1331,113945095781774238230585369),(1332,108202919607636519910236233),(1333,1711436584387829820),(1334,1085496718316462281),(1335,4464607518978239905862),(1336,3416405),(1337,2793801),(1338,123157383282747),(1339,563016480049340469),(1340,16979337311),(1341,3514709),(1342,139101912703165),(1343,27918278712),(1344,1396146674501828655),(1345,4464526443738177142804),(1346,9445818439364976648352),(1347,986406529182982294),(1348,6510305342),(1349,3416445),(1350,3121529),(1351,207266331197500),(1352,1040453574143271062),(1353,106115020071065),(1354,140754200354985),(1355,9445818439365110866080),(1356,9445872482560639410336),(1357,7584014415),(1358,227054990278735),(1359,932357836096700611),(1360,12618036865013413126166),(1361,647230),(1362,299610809463487925791524094008),(1363,3449209),(1364,1612347497383510054),(1365,7584145470),(1366,4464440851152175808532),(1367,139104396091548),(1368,3416373),(1369,663631),(1370,58488567355920094439897386552446386200),(1371,193520556695584),(1372,8265096213708481659032),(1373,58829979639870),(1374,187475121897532),(1375,113262516822174),(1376,8560329699376321839267),(1377,1085498367583903945),(1378,6510272574),(1379,1071984270166646953),(1380,106115422937238),(1381,3121493),(1382,169882935853116),(1383,6912983119),(1384,954862637811957911),(1385,8892199942722308874400),(1386,106115422920868),(1387,108202919607636519910301769),(1388,3383639),(1389,3468402264857574424596),(1390,3449175),(1391,6308765751),(1392,53332152950839),(1393,8781695141206379839646),(1394,1697908742404325446),(1395,12281241623),(1396,767594764003532456677125578802),(1397,4464580486933705687060),(1398,53332152901687),(1399,116556621914203),(1400,127005875265686),(1401,1531362417878671380),(1402,1085495069049020623),(1403,28253823080),(1404,136905372786913),(1405,27918278760),(1406,206716306726967),(1407,9445818439365111021737),(1408,139101174407316),(1409,84627500849882925092773908),(1410,84627500836372126210662420),(1411,131954818482281),(1412,1711436583582212125),(1413,16711950422),(1414,16710893654),(1415,1121513411713703991),(1416,968387181864665239),(1417,1067481769648562348),(1418,9150566961835326505053),(1419,8560329682332281020552),(1420,60479448293435),(1421,32342123319906909152313362),(1422,15237433993832704917578),(1423,93090424327067394069930009),(1424,1711436584052072501),(1425,36573843380487764587225113),(1426,12618036868861838114889),(1427,9445602257235134111805),(1428,12544200349122673680409),(1429,206716306628633),(1430,9445746396615687798879),(1431,213310356422684),(1432,7583703087),(1433,11363460092572981239833),(1434,7343049350197241128486661276581930),(1435,77380144857966262764544176),(1436,139104932995304),(1437,1085496718316200105),(1438,54504960150234700186573878032471498777),(1439,77378779596215884910428319),(1440,213860850753570),(1441,1693419987324444697),(1442,89464975092337560468619289),(1443,111225344864161882050404425),(1444,7382769751),(1445,1612347497450889286),(1446,1071983718196240547),(1447,1957982),(1448,479136183784248833237107495046275626401817),(1449,959378883769442473),(1450,1564766),(1451,7584178270),(1452,1531274456680013892),(1453,8892393620595224207441),(1454,111225344864161882050142249),(1455,27808651550417786673471513),(1456,12617996332616565317657),(1457,1693419985244192809),(1458,3088727),(1459,12986944728738600329241),(1460,126037194979183609986588754),(1461,3615985224646505578546),(1462,206716306726937),(1463,4612231013359887515701),(1464,12987016787982040137801),(1465,7342970122034726864140270297251879),(1466,93090424304546096995401753),(1467,4612231007314452848705),(1468,34156102475776039628357682),(1469,37782510954696409239478325),(1470,4612122919274463854624),(1471,14056689230934203318308),(1472,7584145502),(1473,12654975394655268208713),(1474,84672328654871),(1475,1711436584052023349),(1476,12617996334815924117529),(1478,1711436585461702748),(1479,36573843403010711197589529),(1480,9445818463005818880111),(1481,106389346379243693456040007),(1483,7382507579),(1484,1697907642758479940),(1485,4464580490782197825604),(1486,1957950),(1487,1071984270166532259),(1488,1616840100485316630),(1489,1076474123549687954),(1490,272378244514564324466885279817),(1491,69823657405494696363671704),(1492,106389641527147773230243913),(1493,37783101309053563436679236),(1494,11363464597822077575204),(1495,23576045938027306682605586),(1496,215509514051643),(1497,1544803397839364149),(1498,999917328065355935),(1499,102266796671027),(1500,136905372795105),(1502,140754200436905),(1503,633898146676441619514552549552),(1504,8633941019887496151101),(1505,106115154305177),(1506,77682044068788768980893832),(1508,1004408282839204014),(1511,5838979103),(1512,5838921759),(1513,1891580569482674205),(1514,4464575988282216226838),(1515,4464535452036138205206),(1516,1040435979809480854),(1517,819747501359702073),(1518,1008923977161588918),(1519,1414163272303042586),(1520,127006345191593),(1521,1711471770639016027),(1522,72846562326919315621159088),(1523,15532572889063621042201),(1524,1008923978503028819),(1525,1058459725174702275),(1526,7342541794781134122567354559209531),(1527,75264192573667551881756824),(1528,123156108107928),(1529,7382769755),(1530,7181492318),(1531,13208364209916567019555),(1532,1711436585126076507),(1534,50033618067511),(1535,9445800440359965671612),(1536,810731503931039785),(1537,9445818464106941358256),(1538,75264524615074074403963049),(1539,114859537981652103437107245),(1540,1711436585461702716),(1541,1540282755714834502),(1542,188022595969094),(1543,93090719474970923953963037),(1544,93091900048575593386844185),(1545,6510043167),(1546,6510010399),(1547,11437481256048577101871),(1548,1013423178809458849),(1549,1711436584051974173),(1550,1711436584387518493),(1551,812186592599899358982828531720),(1552,132507057873052),(1553,12987070831177568460873),(1554,77380144799411771899748512),(1555,963886874597425235),(1556,77379554418017075342049454),(1557,25569468472),(1558,563016481123041336),(1559,9445746381770938777757),(1560,42540326459839134726127979785744875713),(1561,1071983719337287846),(1562,14316384837784073576507),(1563,1896074272699867186),(1564,12617996332615760011289),(1565,117110941851805),(1568,7584096335),(1569,11437260581316170539046),(1570,123159933796447),(1571,1008923970718392411),(1572,1711436584052170821),(1573,12886425663),(1574,864790095776915513),(1575,57495804275338517997267879484906291226),(1576,1540282755714834454),(1577,32039412254177979615526942),(1578,7583785007),(1579,98967321780281),(1580,8892371098751414689994),(1581,111225344864161332294426697),(1582,113262651236535),(1583,22971951954095916701679640),(1584,153387106943006),(1585,1531271707766530077),(1586,1878054926186668085),(1588,93694961019345754533543961),(1589,27505866598602031528951835),(1590,12752183319),(1591,140754200436967),(1593,1531271707766693965),(1594,1531274456948449300),(1595,2878034383708946268188),(1596,4464494904794943995929),(1597,15100747862),(1598,1711436581904424997),(1599,1040449724778561682),(1600,89464606297072073175277576),(1601,1711436585461260333),(1602,13208350699117684908073),(1603,62129588101175),(1604,161083554103324),(1605,11363460092572981370921),(1606,118210252169369),(1607,14056842373115293614154),(1609,8523364145388058042551),(1610,37783396411918896480059445),(1611,1878054926790713394),(1612,1878059874593038386),(1613,693275741144456008227447054358),(1614,109962438058089),(1615,14630527071),(1617,4464553466435654320178),(1618,2072682),(1619,6308765755),(1620,218259165700130),(1621,871582328814331690534245572632),(1622,16711868440),(1623,213860716535842),(1624,118788325313792732328960025),(1625,1085496718383702214),(1626,1711436585461309485),(1627,446504633550722663928597685292693794922521),(1628,7181156399),(1629,11363739317399145783337),(1630,3099395315892465532956),(1631,123159530414173),(1633,11585118262331840045098),(1634,37782289553216984526004249),(1635,16108011631),(1636,99135754491495030840434713),(1637,232759024547773391920865624089),(1638,13909408017268712341533),(1639,732891938021731965830582026265),(1640,1711436584052023325),(1641,105565196853305),(1642,11363577187812761837597),(1643,1540282755446382614),(1645,1080992566315180096),(1646,16108044399),(1647,1008923976758190138),(1648,1711436584387567645),(1649,193520556802127),(1650,8523364145387386757278),(1651,1711436585461620813),(1652,71334925378498971968291012),(1653,940872212958153018792170864670),(1655,421968579764885573702909716409178833223698),(1657,94569275629715),(1658,124825649627337670794076230),(1659,1697925786579460155),(1661,1711436585461522509),(1662,1878046129221296178),(1663,4464580488033418657814),(1664,7870446469858007073146230054387744),(1665,69823546725023656029962390),(1666,4464503924089967542294),(1667,11437233557518980210713),(1668,120410751189076),(1669,216059739791394),(1670,72846562344937564031951017),(1671,1080992568462663776),(1672,1053965465556934752),(1673,70126220865768382243831944),(1674,1396146674501828639),(1675,16040845503),(1676,1080992565509873716),(1677,213862461562910),(1678,6912925775),(1679,873798943896707223),(1682,4612122914324849532953),(1683,1540292101295194191),(1684,3542180233401858375710),(1685,1540278906820091977),(1686,22972025781609006702493714),(1687,96718677547956825762471984),(1688,6107619390),(1689,90069069184355891866329122),(1690,108202919607636519910367311),(1691,14020088499304699224117),(1692,131948308340823),(1694,4132561623149539852316),(1695,1531292598890307604),(1696,1711436583985127484),(1697,210472778962622732014591377426),(1698,55834228730646468823211289026794692633),(1699,1540282755445907475),(1700,3121473),(1701,11363739314099805511700),(1702,1035932928931324066),(1703,968380035307593881),(1704,270367),(1705,12544348973408069525572),(1706,2804103279580172009500),(1707,1540284404982276118),(1708,72846082585455016682102953),(1709,1513271053890756684),(1710,77380144857966264442429647),(1711,188022595969046),(1712,7181492286),(1713,1540284404982276166),(1714,12618036870511374032969),(1715,1085498367583641769),(1716,75264155603631956639121576),(1717,117658147291287),(1718,1711499814493986876),(1719,1040437629345521833),(1720,72846304040963891955007624),(1721,1585320401323090000),(1722,1008927823371681944),(1723,1139515721300426910),(1724,1139516820744839325),(1726,544992736093814834),(1727,7382720599),(1728,12986944728738130567197),(1729,4132561623149070090268),(1730,215508440195105),(1731,309521583406484639259858272312),(1732,77380144848956864553558185),(1734,75264524520494633737224351),(1735,132506654728361),(1736,106115154436265),(1737,8855513644347206090934),(1738,7084306412612870471737),(1739,846849518089071388343602315330),(1740,954870333856481429),(1741,1035928530884771990),(1742,886435798775119776138411180090),(1743,77380144857966264442167465),(1744,16107036775),(1745,1783494179231195164),(1746,9298167937128117018710),(1748,11806407135271785529389),(1749,12986944728738600050713),(1750,206716307120201),(1751,37782141889190203077574681),(1752,1135039055815106663),(1753,113262651236539),(1754,1711436585125814331),(1755,1540278906819698713),(1756,93090424327065744601022489),(1757,7583752239),(1758,12544348966810664149065),(1759,8518921544236074624322248540332076),(1760,1711436583582310429),(1761,4464580490782332067908),(1762,1564782),(1763,1958079),(1764,12617996332616565383199),(1765,1540282755446358047),(1766,837759151493054619),(1767,103366241099939),(1768,1540287703517159497),(1769,14020390286112150356027),(1770,53332421386295),(1771,94569275646117),(1772,1585326998728319008),(1773,4612172460519297032262),(1774,1711436585126076501),(1775,963883583378350243),(1776,954862638013374616),(1777,918840439003750556),(1778,104465886945443),(1779,1711436585125765173),(1780,117110136406169),(1781,6913007695),(1782,11363577188362450542617),(1784,563016481123303480),(1785,4612231013362437890104),(1786,69521056871586679282237592),(1787,118209782268057),(1788,62129588412503),(1789,1585335794821455952),(1790,12617949205),(1791,12147204117),(1792,1396148323836420134),(1794,4612231011163078885432),(1795,8892344059559652171935),(1796,8892235963821471350937),(1798,1044962119962255526),(1799,104465886994601),(1800,96718677692073663307112473),(1801,102265051635863),(1802,1008923977161588846),(1803,127006345191599),(1804,8376912496917237589239450678476830),(1805,123710025195694),(1806,1071984270166646959),(1807,986406526565646483),(1808,8560329681232299581576),(1809,873787398823288983),(1810,9445818439364976681120),(1811,77380144848943669944123561),(1812,1794106),(1813,122609372487854),(1814,9445818463005819003055),(1815,1711436585126027349),(1816,963877533245440151),(1818,8892344068356080902325),(1819,62129319977047),(1820,968380583385440407),(1822,623996742056138889703606657116),(1823,37783396443450692820705333),(1824,92365486776373),(1825,103915929772194),(1826,1085494517682479270),(1827,32946032777861764011687964),(1829,126455112474729),(1830,4132548110150694977566),(1831,7896071247043240837177),(1832,7584047183),(1833,864791194214801465),(1834,127005875314838),(1835,1080961228892078247),(1836,1080961229026295973),(1837,8781695141206379913374),(1839,995412076083191954),(1840,8781650092016235233475),(1841,69823657405488098287272086),(1842,127558852468905),(1843,132506654793897),(1844,1071983719337189542),(1845,14698332270),(1846,990909029164458135),(1847,14020088496006164389941),(1848,954868686601961556),(1851,8560212598639050645640),(1852,8892371081156141301896),(1853,9445602261084499468448),(1854,13872496535614242856985),(1855,9298194960917522522197),(1856,72846488535439421625344175),(1857,1053968769125048378),(1858,32946106618881253572853788),(1859,32946217245302501107204124),(1860,58830785093719),(1861,15033163863),(1862,15034138719),(1863,15705358435),(1864,15705358430),(1865,1080987070233444447),(1866,1035951073959657567),(1867,1135030265761988703),(1868,12483149889),(1869,1080990366889853022),(1870,15705358447),(1871,15705358398),(1872,13208922725547043782760),(1873,1826878),(1874,105565196886077),(1875,113262651170966),(1876,1080990366889271354),(1877,112163139526820),(1879,72846377827944584504074421),(1880,77380144848943670346997936),(1881,102265185853589),(1882,123157786034344),(1883,990912328102305951),(1884,15705358527),(1885,72846562344933714600403120),(1886,1080990369440251966),(1887,15704318014),(1888,1008908583192756275),(1889,131957100331190),(1890,138554573144173),(1891,136352864542825),(1892,1139543211641413805),(1893,1135019818925662394),(1894,12214583355),(1895,9445746381770938777753),(1896,959373385405841557),(1897,1711499815500619836),(1898,9335137999663073337517),(1899,8892344059559652171936),(1901,15680786431424123699304),(1902,8634112172071532306536),(1903,954852741670437013),(1904,12483739742),(1905,963883583378350277),(1906,100065759666233),(1907,100067638714425),(1908,106663500767381),(1909,77378779596215884910551200),(1910,112163139526804),(1911,11585118260682169860122),(1912,113812272791734),(1913,15034138686),(1914,15034138815),(1915,1711473424000327772),(1916,77379554490089513994952861),(1917,873803341943267476),(1918,1053968770869657662),(1919,8855392020768249675860),(1920,963886880704323638),(1921,113262516879511),(1922,7010609525357037322408),(1923,1860040527677186101),(1924,71939388288306286689861830),(1925,131957100691518),(1926,105565600006207),(1927,8560329690578685337765),(1928,128658297061562),(1929,12544200348022960726045),(1931,8892344059559652171933),(1933,76473450412166856815542425),(1934,114857250887196314448920600),(1935,1080992565913108574),(1936,1826926),(1938,16106971230),(1939,864793395117137981),(1940,16108011614),(1941,12483018817),(1942,12483739758),(1943,12214296627),(1944,8265105231898758324310),(1945,36573843348960916988665881),(1946,846820508001989285834708910162),(1947,52178243255081260601996605983754985491),(1948,52177918696913520918137652931048202258),(1949,1080963973644009531),(1950,1711436585126076493),(1951,990912328102043799),(1952,9298167936026860560442),(1953,131957100642518),(1954,106663500800151),(1955,15034138734),(1956,1080966177231274096),(1957,111225787599531549674766384),(1958,14020534418896909189245),(1960,114855848934646710711058518),(1961,8265105220907736416314),(1962,128658296979515),(1963,12886392895),(1964,131953476304955),(1965,131953879056552),(1968,9298240005715527123068),(1969,131956093698230),(1970,959372836052836505),(1972,14020088508102268690485),(1973,15385080012813586153514),(1974,41210956487186993291531205094705529025),(1975,12215287859),(1976,7822239208911122407465),(1977,1711473424000327788),(1978,13872816333525359730792),(1979,126457260343401),(1980,1711491017931202620),(1981,12618036868861838139465),(1982,12886392926),(1983,12618608891993600540745),(1984,9298212978621948969053),(1985,12618608891993601409118),(1986,1878054926186668087),(1987,136355549610089),(1989,98964167204921),(1990,841863306497923736609925775414),(1992,1076488967493869762),(1993,1787985683558973458),(1994,1053968770869878868),(1995,12482699315),(1996,873797844787806359),(1997,9445818460807668277424),(1998,12544632746364417777715),(2000,136904768757953),(2001,1080994218401947820),(2002,1878129702909657138),(2003,127558852665510),(2004,9445854494552690688059),(2005,187475122028636),(2006,954868680427733051),(2007,93094372344644627551707189),(2008,136905372803144),(2009,1035933474257354811),(2010,103672067316312970254524498),(2011,596759038692803501859083255964),(2012,9445651806178294235296),(2014,102816619552937),(2015,113261979877526),(2016,2804229396314603225116),(2017,450664581570134280069286731830),(2019,136905372475561),(2020,93090424327064095132254233),(2021,11806208975238779568159),(2022,12617996332616766644249),(2023,13355938164705535516714),(2024,8892389100502520152220),(2025,127558852665547),(2026,1044962120969011358),(2027,1540354232226054214),(2028,8560194583139552927910),(2029,1121523314097250473),(2030,8855491125252242129094),(2031,1139547610426122409),(2032,8560329687829772050596),(2033,75264155603635255375331496),(2034,1044962120968954014),(2035,1040445327000658083),(2036,127558852419759),(2038,1044962120767660190),(2040,1071984270166810819),(2042,8781690621113876734121),(2043,4888650045273936068615042003173552),(2044,7121298999746992791705),(2045,8523382158137434161310),(2046,100063678767145),(2047,136355549347945),(2048,1693459025222631545),(2049,1697989016618508348),(2051,109959283810407),(2052,1080990367828877417),(2053,1040442578087477443),(2054,206718387560501),(2055,1693479915003781176),(2056,1085482422651699358),(2057,102766959772475376662183956),(2058,846820508370933181112338088030),(2059,13909853954454651879549),(2060,126457259958377),(2062,114855775120615281863065665),(2063,1044962121035882659),(2065,4464553466435654311989),(2066,67707668182699878059548776),(2067,105564391546937),(2068,52177918696913520918137652931182428178),(2069,1135030266031145053),(2070,12483018807),(2074,8560329687829772050568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c545873913f9 0x186e4c58f870e2e 0x1c8a30fcc5d17c1 0x186a33ec64d178a) (w 0x186e34186a30e56 0x19f430d86491479 0x1dc148801d0c3e 0xefc235840118fe)) (q (w 0x11ec238800f2016 0x904192830516a6 0x1ce03985028483 0x11ae324825f03b9) (w 0x5cc235867f0d45 0x1cc12081a502fe 0x5ce5a9847b08fa 0xe6c1a188c3139d))) (q (q (w 0x7642a787270ebe 0xcd414988750c9a 0x54c4d3839c8483 0x29943fa461b8ebe) (w 0x90481a803d0c36 0xefc00e840118fe 0x21d40bf800f2016 0x1cc0b983350526)) (q (w 0x11ec238847708fa 0x3b9438d407396a6 0x90609c8bb482e7 0x11de28e83fd0aa1) (w 0x2a1230dcaa702e5 0xa5403d836d0216 0x1d0403983350e4a 0x74c6c9862486db)))) (q (q (q (w 0x3f9233fc3a3073a 0x1b624b3c12d1de2 0x94c0e986251f4e 0x19fe33f89670736) (w 0x39544b3c7291d85 0x1c4029869b155e 0x19fa1b6c36d1602 0x1a6e04b83350e52)) (q (w 0xefc63f8c451e3d 0x3b3c23d87290e4e 0x76400786a71f46 0xa4c037821702fe) (w 0x1a6c1b683351602 0x38340ec83a280df 0x2f8458082930192 0xcd403781ab1caa))) (q (q (w 0x2e8c7ee406f86da 0x1ba064cc7f0c46 0x43478d406f8e82 0x97c3ae8aaf150a) (w 0x1c94037410d866a 0x18aa037c36d021a 0x3c3a086c62303aa 0x15d44ee41d983b2)) (q (w 0x1a6e64f89e886db 0x26f2353c5ab1355 0x129c7ea47418b56 0x85e10b81849317) (w 0x3be24d3c5fd192d 0x323c5fc49d78ece 0xd4c3a54a3d8ade 0x17c6a14b8b8d8e))))) (q (q (q (q (w 0x34fc2788dbd00ca 0x42c0ad4b9589b6 0xdc09a89f09747 0x2b2c69f49f19b36) (w 0x37ea5dace2f1597 0x2eee4de89bb0532 0x33480a81a71e69 0x335a5e2cadd10d6)) (q (w 0x16d4675460d8c1a 0x2dd61338b74978f 0x277c5af87291cfd 0x27a25e5c1051382) (w 0x22944874bcd8b56 0x22964c9894912be 0x157a5fdcb711359 0x36f439b8d4109aa))) (q (q (w 0x21ac545887d13fa 0x135626d889b1132 0x2a2c5798dff1a81 0x30f644d889910d6) (w 0x1c9450385b913b9 0x194c15b8a078686 0xae261fc64d020a 0x14d40828653140e)) (q (w 0x75461f4a078c9a 0x14d42a18a0715a2 0x28340468ba083ab 0x246c4fb896b07ce) (w 0x150c4fc89ad13ea 0x141429a8105019a 0x193432981d50e4a 0x281e5c18d6483ab)))) (q (q (q (w 0x283601c803b06dd 0x30ca5c1c3191b71 0x204c6214ba18daa 0x14fc3b6481384de) (w 0x12de25b889a9867 0x11b261fc5ab17e9 0x3a621c3430612 0x5740be407180e2)) (q (w 0x1be4084829482fb 0x2d82084c335155e 0x204604682cf1022 0xcd4633c75f0e89) (w 0x1d6e2ce875a98e3 0x1852647c5b9194d 0x32462ff887f02ca 0x97455785a118e1))) (q (q (w 0x1d7419a83a31526 0x95c73d4a9382b2 0x1d141c2849c992f 0x168419b8e24893b) (w 0x327e72b82b6866f 0x2f0c564809901d5 0xa410483030e5e 0x1c02104c399193e)) (q (w 0x340a64fc7050726 0x32866fb80a11786 0x33060ac87670745 0x8c611e82310e05) (w 0x247266bc5df13b9 0x14145864bcb9796 0x28e051800e99b3 0x33ae4ee84db137d)))))) (q (q (q (q (q (w 0x3292676c4e113b9 0x24e440788b1190a 0x18b432289f50ca6 0x1ca44c1480f9672) (w 0x203c1558351194b 0x194c49c82c30326 0x25ac59c864513ea 0x273a155c9551ede)) (q (w 0xb0e291872719da 0xb401485a51d91 0x24d426d89308b4b 0x26a426d89a4901f) (w 0x1d063a089ba926b 0xb0e39382c319d5 0x26a628280cb1619 0x3dfc43b87251db5))) (q (q (w 0x191431689a919ae 0x1c9c4ee8b390ca2 0x13ac4cc87291306 0x26a659c8651135a) (w 0x1d4a4ddcfb11671 0x17cc19b4cf18d36 0x33e600481b4866f 0xae415b80ad047a)) (q (w 0xe441c381531d76 0xadc67c88de8723 0x12742ed48df8572 0x325c51c88df06ca) (w 0x1d1453e84cf0722 0x1c9c59c86450ca6 0x26a419b85290a86 0x1be461743378eaa)))) (q (q (q (w 0x1d5419b8aaf0e86 0x33c219bc9a91672 0x1c9c32283919d3a 0xd0c59c83370e4a) (w 0x12764d48755073a 0x184c45684211f49 0x176e4fa8e8f1d3a 0x62415b83430721)) (q (w 0xb0c1c8c62d0bb6 0xcd439487250c8a 0x26a419b8b39093a 0x1c9c1c8449d8e4e) (w 0x191439287290586 0x1ea1c8c3371672 0xa4c08580cf19e6 0x12741c883351602))) (q (q (w 0x2ce432983370b4a 0x42e4d484eb0e4e 0x29543ea8f2f1b39 0x15a402d84f310ce) (w 0x4247478745052a 0x1d543948725066a 0x26a416186530c5a 0x42659c86450216)) (q (w 0x26fc084810b0555 0x20c459241098a46 0x3a745d2410b87ce 0x18b42dc87251d1e) (w 0x191416189bb139e 0x2ce432289f51672 0x426084872713ba 0x1c8436c8039174d))))) (q (q (q (q (w 0x27ac3f289568557 0x2562161c91d13be 0x270c48f89e11006 0x1dc4487433793da) (w 0x28fc3de43919322 0x246a0a0c1410aee 0x2b2c590449d8ee2 0xdc7f645a58bce)) (q (w 0x176e25286d91f22 0x682390c4030c45 0x3ad20d0c5db1fe2 0x3fec00745db8e5e) (w 0x8445f7876c8e87 0xb40c1829314a6 0x193439180790e4e 0xd444be4211820a))) (q (q (w 0x404c3a585af12ca 0x11fc25685690d56 0xf447e844510d6 0x169c74b813b0e72) (w 0x10c4296842f1e3e 0xe241ca801d084e 0xbc3b2867d1fc2 0x16c02a810f067e)) (q (w 0x2b4414b83051caa 0x1a8c762872f0526 0x1934391872700f2 0x25f2087c211020a) (w 0x8464b289d3190e 0xcfe687865d1301 0x3c7c74982110b5e 0xacc0698b848423)))) (q (q (q (w 0x20644b5898317be 0x62447e88f7101a 0x744fe81e10e72 0xe245f082110a5a) (w 0x1cbc18282910726 0x1c8c3b6810f1d8a 0x1c9c08280790c9a 0x1e43978ec2821f)) (q (w 0x43c14a80531caa 0x101c7ee4053820a 0x14a447a85671fa6 0x17bc29f85f10eca) (w 0x1cbc393800b00a6 0x414326872300f2 0x43e22381a080a7 0x3c08788f50acd))) (q (q (w 0x17c43b2801d1c42 0x1cbc39385ef0a7e 0x414326872300f2 0x84463f8fdc8567) (w 0x34732833b0072 0x41432680790e5e 0x1543c480530566 0x1ec3c4433b80a6)) (q (w 0x19340d0810f0056 0x84203dc10500f2 0x399477684790192 0x159c72f8789001a) (w 0xacc3b6872f0676 0x41403c864d0e46 0x1ee029807b0e4e 0x109c1fb8e21001d))))))) (q (q (q (q (q (q (w 0x129c08c8fdd0a92 0x1e402982b300f6 0x782029c1050c9a 0x1b6411a807b803a) (w 0x193480f81a50c4a 0x1b6411a8fd9020a 0x407c0d28a4d0c4a 0x326082864d001e)) (q (w 0x3f6c31481ab0555 0x343268c7f0e42 0xe401b86d88343 0x4143268a4f158e) (w 0x41c45485668423 0x1b6401c8a290a7e 0x1934087872f1c36 0xfdc03d4107820a))) (q (q (w 0x41c7ed81a91fd2 0x3240d08f430c9a 0xd145bf407b820a 0x19fa083ca2b0632) (w 0x390c0838cdb0eca 0x34645db864d02ea 0xd146a48d2e820f 0x3e847868cdb1456)) (q (w 0x346408381e30486 0x1cbc31183f7003a 0x3d0c006821100f6 0x41432680c90342) (w 0x1ee02987271d8a 0x193403d8fa1089d 0x4140d08f430422 0x1c9c7b0872f0192)))) (q (q (q (w 0x41203dc72f0422 0x163c3a540c9952a 0x1cbc20286230d56 0x4ea083c96b020a) (w 0x3f7401e851b01ca 0x6dc7a18119020e 0xe3403d81050c9a 0x94c0648765072e)) (q (w 0x101405381068193 0x1ec082864d0ba2 0x3963b28a94814f 0x7481a8e1f0079) (w 0x61c014807f0a5a 0x2402981050c9a 0x78c296801c8053 0x3947a180a70052))) (q (q (w 0x1ec082864d0192 0x266466e8e988053 0xa6014872f00f7 0x14c397853f1571) (w 0x274c2b6897c80ff 0x16343da859f1002 0x246c4b5831900ce 0x29e5db8999068a)) (q (w 0x26e44898daf12c5 0x2edc4fe80a71322 0x61a053c9551e1a 0x15c458b8ac1041e) (w 0x1fc00e80a70356 0x414326872f0e4e 0x14a455c407f80a6 0x3f1c397805300fe))))) (q (q (q (q (w 0x150c7a140298052 0xa429880291f8e 0x1aac0db844e80a7 0x1fe02981050e5e) (w 0x14c4029872f17b9 0x2b1c01485430052 0x14e082864d00fe 0x273a03fc7930e91)) (q (w 0x34444f540a78a46 0x39619983988193 0x18a44c582b51cc5 0xa1a083cc9306ca) (w 0x96c0d3410f959a 0x283c4f7856f14e2 0x28d208cc9c513c6 0x157c2ae80f10752))) (q (q (w 0xa9c1158bae830f 0x2b5c30a85bb0096 0x22b47bd8a590a26 0x1c3c1f384db10e6) (w 0x27404c87428097 0x68660b87a08133 0x39620d3c7e30909 0x177474942118466)) (q (w 0x94e38884f2846b 0xa9e01e86d515c5 0xaae26c8b990e35 0x1c6a159c4d91539) (w 0x276219dc4d915ca 0x2f1a1a2c9f31c6e 0x239c2d98a8b18aa 0x1dc21c9ca171702)))) (q (q (q (w 0x8441ce43958afe 0x16ac48b42118746 0x2d744c743979232 0xe5c6554407968e) (w 0x3aa21cbc9111232 0x2ed2217c749133e 0x253c4e5891500ce 0x11e62b984f28863)) (q (w 0x136c2b983c71735 0x2b600480ac890b 0x3aa004c00901d5 0xfc007400b8016) (w 0x3e070800e807f 0x31a2070c2d71705 0x15fc14040eb84de 0x129e38a81d08503))) (q (q (w 0x10b22c6c71513c9 0x1c3c43d442d8bf6 0x50603281408b3f 0x17e2007c00f00b1) (w 0x96c69f45ef82a6 0x16d46d5425b94e2 0x16d46a885e48be3 0x19761a6874a8c53)) (q (w 0xd3c5e7467d8d76 0x1d0e363865c8cff 0xaaa3aacd1b0e95 0x239c54585871892) (w 0x6bc05147898e36 0x1f960328a828f7b 0x29241cf480d8b12 0x275c0ab84ab025e)))))) (q (q (q (q (q (w 0x1a543508aaf1626 0x134432a83f10e16 0x5641d0412f84be 0x296404584188d43) (w 0x138442688730a26 0x2b2418c6bf07ce 0xadc15d884d826a 0x1692454c1af10f7)) (q (w 0x15d477b48df80ce 0x5643b38a9691eb 0x16fc1a7874c922f 0x1c143b3819e92b3) (w 0x262e324825f1b3e 0xb1c1908c0f1c09 0x1b1453449a984ce 0xb1c1338d149377))) (q (q (w 0x1c5c5468b089397 0x278e6a8814c93bf 0x279656786c51a69 0x138c6a38003189d) (w 0x2b64473887d09c2 0x4c400544e391ca 0x4c40044a179e8a 0x82c56a4131942e)) (q (w 0x4c4181823702e2 0xcbc1ae8ac9056e 0x16ac2eb4131864a 0x191c26487008417) (w 0x55c12e802e846f 0x1d9c529839d0736 0xb3c782896a942f 0x246a514c9391236)))) (q (q (q (w 0x212a167c939059e 0x13ee1f384fb19da 0x2e8c6cd85350175 0x97475583a30302) (w 0x1d8c03c802d0662 0x148c08287308303 0x6146eb82bb015a 0x13fc758847e9097)) (q (w 0x37d41c284c709fa 0x212c14982971d56 0xd743b18c6f0302 0x13f61b18365007a) (w 0x37d429184fb139d 0x18b45148dd7064a 0x20415b81891d1e 0x255434184fd0572))) (q (q (w 0x19444d68c6f13ea 0xb3c4b587630e46 0xb9c4fd8ec505b6 0x60227dc9391236) (w 0x13ec01683311b1a 0x27ec762868309fa 0x24e416d895505ce 0x2664167896b1236)) (q (w 0x60649c891b05c2 0x273c6228fb51649 0x33ac2ba85310a86 0x14f408289bf13ba) (w 0x151474789f5135a 0xb544fd895500f2 0x3b1449c899905c6 0x3232167c9fd0302))))) (q (q (q (q (w 0x31147c142e198ba 0x10b61f3842c89f7 0x3344fb89cf13ea 0x14c47bb810513ba) (w 0x27ec29e8545135a 0x60449c895505ba 0xb744fd876318de 0x24e41678ec512aa)) (q (w 0x414098873089fb 0x13ea098c0790a7a 0x212e066885d10be 0x273c4fa8a710095) (w 0x9bc4c183251f3a 0x150c03c81051096 0x26fc08289dd0aea 0x3ddc098896b0a7a))) (q (q (w 0x1e429889ad1d1e 0x6040588ec50a8a 0x12e27e89fd059e 0x3a82098c5c31b95) (w 0x14ec750485d8a82 0x60438b88ed1162 0x28a602589fb1c96 0x2176545885d1ef1)) (q (w 0x3a747238bed1ac1 0x370c23289f713ea 0xacc42e873518c6 0x22ec4588a29137e) (w 0x239c47688e514e2 0xb3c1b981810e2e 0x392c74784fd04f6 0x27f44e7804b13f6)))) (q (q (q (w 0x127c297865e90bb 0x28a41c282929453 0x32346a6816d05c2 0xe2414942e19bee) (w 0x37dc6a6816d05c2 0x3b14341885d191a 0xb444b582cf0302 0x13f449c804b13f6)) (q (w 0x2bac1e084a285c3 0x344320805b0f1e 0x14bc731801f135a 0x32840d789dd09b6) (w 0x31745e18df70142 0x21d44df838f05c2 0xb444b582cf0712 0x13f449c804b13f6))) (q (q (w 0x3b143b38ef30302 0x30c21c4c2cf0686 0x3bcc12e84cb136a 0x2cda1c7c8750746) (w 0x3a32251ca53070a 0x27742d3838f02b2 0xd0c4e78d310e9a 0x31741c484a3046e)) (q (w 0xb444b58bc31496 0x60449c804b13f6 0x3b1416784fd05c2 0x2a244f443898d06) (w 0xe24650852b13ba 0xb444b582cf0686 0x60449c804b13f6 0x2ac04c438985c2)))))))) (q (q (q (q (q (q (q (w 0x239456c8d5f13ba 0x1004311862d0e2e 0x20401e81af1a3e 0xae470b82b7139e) (w 0x2f0c5258389191a 0x27ec168896b05c2 0x60416789390096 0x275a025cec50d06)) (q (w 0xf1404cc02f136a 0x2620c0c76719d2 0x3c242e483c5088a 0x27a204cc7670996) (w 0x1a3451d42cf8ade 0x24e21c4c9f705c3 0x35bc3ee87f70622 0x260c3468da30eea))) (q (q (w 0x10444fb899913ea 0x25ac28a8bd50826 0x19fc1ac81230bd2 0x1b741c48c131aa2) (w 0x2b64476878311b2 0x1f8c3a688ef113e 0x27da188c71b11ca 0x1614188838f8d82)) (q (w 0x104674584670e92 0x308c2088ce30621 0x23bc553889f17a6 0xc4674589e90e36) (w 0xa0c13e819d02d5 0xd6409887dd1682 0x368c5978c77104a 0x1ccc02581b90712)))) (q (q (q (w 0x5ae3458375040e 0x26fc5f08f6502e5 0x3074631898312aa 0x19944cc816b19c2) (w 0x27dc4fa83750cd2 0x2a2c38b873b200e 0x227c4358add154e 0x12c205889b1132)) (q (w 0xd0c3f187330622 0x3a2c3a4838f0e9a 0x97c382416b93d2 0x2a9c38b862d1332) (w 0x12bc1bc838917a6 0x308c2f185e50b62 0x1d24355838f02d6 0x2364341874d0fc6))) (q (q (w 0xc440258e8b13d2 0x2f844b5416b8e66 0x2cbc1a18d1b17a2 0x5ac2c2874d0e92) (w 0x1a2c34689e91d16 0x27d4320893913ee 0x39520cec40b200e 0x169c28e42838142)) (q (w 0x38d438543758772 0xdd631683748773 0x1c8431381a51c71 0x23641ba809f1496) (w 0x26a1bac91b0c5a 0xf204dc403080a 0x1a6c2eb44119b1e 0x1224071852b1306))))) (q (q (q (q (w 0x27ec773878f00b2 0x100c141896b0a62 0x2364324891b0136 0x128e547871a8827) (w 0x96c53f44fd8ade 0x5fc23545b18aea 0x85613882148cd3 0x27746758575172a)) (q (w 0x26fc53889f70d1a 0x1cbc42c898290bb 0x239c472885d145e 0x28a604082d30e36) (w 0x292c01e82570e05 0x246c514896a946b 0x17342e78a349453 0x1c844664a3f8ece))) (q (q (w 0x2a441b8a499496 0x26b4295851f1452 0x14a44fd851d0a4e 0x28a634188d9147e) (w 0x125460b83170f2d 0x9bc1a8856d0bae 0x28bc39789831e5a 0x23945538a7110ba)) (q (w 0x27dc346871b11ce 0x25ac16989bf022a 0x38c24487308f2f 0x1e5c649813b17b2) (w 0x14ac28f89fb1236 0x100c28285dd0a52 0x1ccc0a983fd135a 0x28a42028a350a36)))) (q (q (q (w 0x23643b38683147e 0x2a745d8856c81c7 0x1ff440085890eea 0xc4c13481c310da) (w 0x13644fb868b0d1a 0x24e4399804b139e 0x21b657c88d88f2f 0x346c33d82250e95)) (q (w 0x4c41c484570e1e 0xacc42d8c790382 0x15d453888bb15b2 0x23940138b2f0e6a) (w 0x2cac4068a8311ce 0x1a2c34682df00ce 0x27720e0c4d913ee 0x2a2c6a084578e5e))) (q (q (w 0x1c6c40688e7104a 0xdcc4fb868b0d1a 0x273c0e082eb09b2 0xb4c6b7896a8383) (w 0x70639981c10096 0x1d9c5258d5d1469 0x73c3cb817c9453 0x7040088b451306)) (q (w 0x1ccc02589f70d1a 0xe720bec9390c82 0x70652980751482 0x9a41c08a370511) (w 0x16b251bcab10626 0x28dc4c183610652 0x246c0e0895504b2 0xdcc36e84d902fa)))))) (q (q (q (q (q (w 0x7c26781530ece 0x23b43c18b2f11ce 0x12c49c86410e3a 0x236426889ad0e66) (w 0x23146d187d7139e 0x1a3434580ed0f32 0x14dc48d417d93ee 0x26fc60f81c18022)) (q (w 0x368c428883f02fa 0xbc38e80ed11da 0x24e4121825d0c82 0x1a2c6cf87030096) (w 0x133c257876713ee 0x21b44fd84d1135a 0x1ccc34188d91452 0x346c5a440e381c6))) (q (q (w 0x5f64fb85e9027e 0x21940be8ab30981 0x1b745e98027165e 0x27dc345868d11b2) (w 0x1cbc0298eb482fb 0x186212cc10500f2 0x15740c3866702ca 0x29c443e88b11aa6)) (q (w 0x2b6c4398877008a 0xf9c4ee84fb1096 0x4144d685af09b2 0x27a465f89cf137e) (w 0x150c298853d0a8a 0x3a3c4fb868b0d1a 0x15d412d404593ea 0x13ee3b18c6e830f)))) (q (q (q (w 0x2fd466b85290d35 0x1f2c09045e993ee 0x194309877b0cce 0x2e5469f816504ea) (w 0x239c4768a711162 0x27ec31a87171afa 0x27dc345868d0bd2 0x27d47478ceb13ba)) (q (w 0x392a090c881137e 0x2c2a0b2c62d1b12 0x14fc4d68e9d0e9e 0x4144ee89f51d1e) (w 0x29c45ca45e9937e 0x17a431687228e9f 0x21b429a88d90ec6 0x1f5e27d88d88bd3))) (q (q (w 0x3314425c523137d 0x367a43bc5311236 0x329c35589990ec6 0x236432986830e92) (w 0x246a51bc5dd1d16 0x21de298887705ae 0x15fc4ee85ab16f5 0x148c25789bf0052)) (q (w 0x97c3b185310e16 0x273c46c86530d06 0x148c0294029946e 0xa44cc887713ba) (w 0xa67208a37139e 0x1b6a329c0451235 0x147243bc703093e 0x12a636d84a90ba2))))) (q (q (q (q (w 0x2a7a36dce9d1691 0x233401e83ff07a2 0x364415c8de50152 0x35441c44a3796a6) (w 0x227c5e987e30bca 0x16ac38b88ef154e 0x3aec31689e90ade 0x236412f86830e0a)) (q (w 0x246c2ba8120947f 0x27a428f852b137e 0x1c5c55389dd17e6 0x381c3b383b88243) (w 0x3b9c4cc819d04be 0x2364341871b15fa 0x676320893912d6 0x1c6c3168e650095))) (q (q (w 0x1f7a1dcc7330e2e 0xd412886410022 0xd4c48d89390096 0x260c1b98bc317c2) (w 0x335c2e0872f1896 0x1e0c3a587490686 0x1b7439983b911da 0x273c08a860711b2)) (q (w 0xee64fb868d053a 0x9547fa84250e09 0x4d401e8a4b0466 0x39143238be11caa) (w 0x359c46c42558356 0x23643418254884b 0x1dac1c6870484ab 0x14b449282370992)))) (q (q (q (w 0x189c0d882b5157e 0x191c1fe82411496 0x1ccc34188d90572 0x9040548a488483) (w 0x236432383fd106e 0x236452588fa8483 0x1f7e7458748871b 0x35fc2b48f3f13b9)) (q (w 0x26fc19e83c10556 0x14fc2998d7113f6 0x1aac4e788d90fbe 0xe3404e801b0c46) (w 0x95402588d90c8e 0xada04ec2410e66 0x31743b18a350f7a 0x273c7458bd6867b))) (q (q (w 0x35fc4ee438d8102 0x1c2c355825d136a 0x54c09b87010bf2 0xe3451484d10ece) (w 0x191c341833d13f6 0x1ccc12a804b11b2 0xfec1ee8241139e 0x26fa09bc09d07ee)) (q (w 0x3a2c26c833d8a66 0x34144728ad90a2a 0x143a1c6c0810e36 0x16a4270856f1766) (w 0xa44c1872f13ba 0x14fc04089cf13d2 0xe344fd807912aa 0x2741ee81371332))))))) (q (q (q (q (q (q (w 0x1ccc12a804b11b2 0xafa04ec241139e 0x1aac09bc6211b8a 0x2a0a1c6c09d057f) (w 0xe0c1be80b30e6a 0x17043c48389069a 0x341419d880d0116 0x1c6c478878709b2)) (q (w 0x1d9c1218999067a 0x27ec1c687010e0a 0x12c32386830a7e 0xf7412089cf0e66) (w 0x236426882551236 0x219c56c8a5c867b 0x1cbc26c839513ba 0xe360148983137e))) (q (q (w 0x13842b78bb30a19 0x255429c838c872b 0x273c4f488d900f2 0x3a2c0be438d8482) (w 0x1c6c4778aa7113e 0xcf44f4838d13f6 0x1ccc12a804b1236 0xf744d68241139e)) (q (w 0x273c21f89e882fb 0x5f42a0809d0482 0x1aac47d417d935a 0x27415c83430e96) (w 0x2764d6817d11b2 0x1d220bec6d111b5 0x260c397824199ae 0x9564df891b0f2e)))) (q (q (q (w 0x1aac04e83b913f5 0xcf646c85051496 0xcf212ac54304a9 0x1aac3ef433d90da) (w 0x4dc543433d867a 0x2a43558bf313ba 0x2364525833d139e 0x273c05482be826f)) (q (w 0x147446c8a4b067a 0x2a409b89e90b9e 0x2364525833d139e 0x17b4740803c826f) (w 0x105a15fc5cf0b9a 0xae41a18c5d0ba2 0x1a0c28e82bf13d2 0x1f8c1c442bf91b2))) (q (q (w 0x4fc23385e1067b 0x1d9c18289e91c0a 0x4f407b83a10732 0x73c06180c50486) (w 0x23b447787830f82 0x27ec00884810e3a 0x12c0c482b5007a 0x1e8c31686451272)) (q (w 0x246c3908d670c56 0x20405480a1119a 0x27446c8733057e 0x246a07bc137169a) (w 0xafe04080a11936 0xd3c1c6c38f0711 0x1d243f18c230e9a 0xafc28e85a717a6))))) (q (q (q (q (w 0x23bc55387c1113e 0x1ccc49c804b16c6 0xafe04e80f71332 0xee632481ab0c4d) (w 0xafe46c8137057e 0xafc4fd86450c45 0x277215fc8d9026e 0xdec4df84491a82)) (q (w 0xf40e7851f18b2 0x31431587a30312 0x4404080a9119a 0x246c32080f71332) (w 0x239c5458b4d0a56 0x23bc3e088ed0f06 0x12c29489fb16c6 0x27439982bf13d2))) (q (q (w 0x236409b83b91272 0x14743d180b6818b 0x4dc15f89e9018a 0x3de15a862a818b) (w 0x1e44c1802912a9 0x119c7e583888053 0x1e1c77b8aa30e6a 0x239c4788ccd1516)) (q (w 0x24e44cc809d16c6 0x27ea15ac7330096 0x236432482b50c8a 0x6c41b38625056b) (w 0x324c1a181370436 0x4dc31241b1818a 0x1d3444785c4857f 0x29c43db8d3f1546)))) (q (q (q (w 0x1c6c55688e7012a 0x147c48d89fb137e 0xa742ee852b0a52 0x1daa04ac1150a0a) (w 0x2544f482610052 0x12c01f805900b6 0xafc0d581af1272 0x4dc04e840b11b2)) (q (w 0xda405483430806 0x10140d8803d0266 0xa60628c930e66 0x1e1c77b873506f9) (w 0x91447388f11516 0x24e402582b516c6 0xa4322864913f6 0x26640d8803d06d2))) (q (q (w 0x236439983431926 0xa60628405013a 0x339415b403f94ae 0xa601480c5007e) (w 0x260a01fc1370849 0x15d456d409588ae 0x150c4df891b00ce 0x16e41ca89e90a6a)) (q (w 0x25544cc872f13ba 0x273c31183dd00f2 0x236432281370052 0x1fec33289f6818b) (w 0x13646978255106a 0x14d438189bf0486 0xd1c53a82690ec2 0x19144aa80c51306)))))) (q (q (q (q (q (w 0x4dc46c868300f2 0x12c4cc8029139e 0x26fa062c733007e 0xacc559841b0382) (w 0x246a0d8c64107c6 0x3fc4df85371606 0x6c41c48dc101f6 0x239c545831108ce)) (q (w 0x23bc3e088ed10a2 0x7065b188e50cfe 0x381212ac68b13ed 0x9540e08389063a) (w 0x21440d8867f0c82 0xc445b188e511da 0x73c008814a8383 0x33343a582490456))) (q (q (w 0x704122834d0706 0x17743c187870cfe 0x2d8c18888ed11e2 0x12c06289fb0c82) (w 0x9544cc803f1272 0xa44e78733013a 0x16b40ac8326807f 0x260c0e780111236)) (q (w 0xd0c63b821f0452 0x2cbc4fb8d1b0e96 0x16e44ee81cb040a 0x1d9c3c187e30b4e) (w 0x19045b1831111da 0xdcc4e7825511b2 0x1f5c01f40c58066 0x14dc582891a8297)))) (q (q (q (w 0x38144df80fb01fe 0x706320832113be 0x16c70280fb018d 0x441498297060a) (w 0x2ac0c040c78c82 0x28a404c84cb0942 0x31c48d8bc3007a 0x5d44ee81c112aa)) (q (w 0x1f8c0e585a70b72 0x23b447787830f82 0x3143208b630622 0x273c10d814b13f6) (w 0xfc6b3804b1272 0x236404e81370052 0x3812062c7330d06 0x14dc2b489bf18c6))) (q (q (w 0x56446c87670bf2 0xd0c6368d5e8397 0x169c2e4874d13ba 0x325c757803d0396) (w 0x19045e181591452 0x29c44e783110ece 0x2d8c4728ad911ce 0x359c49c87330096)) (q (w 0x236404e81370052 0x2d120e5c03f0d06 0x246c063817504a2 0x6c41c480210396) (w 0x3141b982550dba 0x1e0c47289cf0622 0x23bc3e088ed10a2 0x24e4399804b16c6))))) (q (q (q (q (w 0x4dc014803f1ace 0x2c12010c8d9013a 0xc840318e0501f6 0x2acc20d40638c82) (w 0x44031838907c6 0x23b4428864104aa 0x31e5b188ef0f82 0x7441ad87b71055)) (q (w 0xf8c2e08aa30122 0x7041c440fb8e2a 0x844aa80c701f6 0x23944778ad90f82) (w 0xa7412a8b630622 0x12c49c8373139e 0x4dc014803f1ace 0x31439988d9013a))) (q (q (w 0x2643d1803c8043 0x138428a89dd07ba 0x2b643a681310246 0x8447281150b86) (w 0x52c4fd8b630622 0xfc6b389390096 0x27409b8029139e 0x8646c86830e66)) (q (w 0x26a4014ca1712a9 0x261c0ac8eea807f 0x1d243d286c11236 0x23b442882570bae) (w 0x27646c87670e32 0x1d1c2de8e6b13b9 0x844b58aa3013a 0x18b432389ad1272)))) (q (q (q (w 0x133c39986490096 0x27646c86831d02 0x133c04e803f0711 0x25ac12a86831d02) (w 0x239c558821b0042 0x1924025862d0e32 0x1d2201fc73311b2 0x25204ec5b3071e)) (q (w 0xe245e98ce10b56 0x95401f89e9013a 0x239c5458aa70436 0x1924025862d0e32) (w 0xe7a01fc73311b2 0x3a042678a530bee 0x272c4f489550ece 0x2394517803f182a))) (q (q (w 0x844b586830e32 0x1ccc324804b0c5a 0x260a01fc8d904ae 0x9542da838919c2) (w 0x393204ecaa30e9a 0x34541c483170ada 0x28bc551898304de 0xd7c38c88e5154e)) (q (w 0x1b7410d803f0686 0x844b5860704aa 0x2364324804b0c5a 0xc5c170403f8e66) (w 0x28bc2b68aa31502 0xdc44728aa7022a 0x95413783430e32 0x844fb896b1306))))))))) (q (q (q (q (q (q (q (q (w 0x1924399804b007e 0x262062c62d11b2 0x273c4ee89e9080a 0x1a0c5e885bf182a) (w 0x31e010896b11b2 0x132c04c84a10301 0x94c7b289be8133 0x20406082ad1236)) (q (w 0x381428e80f901fa 0x27a47468585080a 0x29c434180ab0132 0x169c47787c1145e) (w 0x1b0c17089a912aa 0x1d3406382550e96 0x27dc4728a4b0686 0x25ac1b0803d0902))) (q (q (w 0x239c55880c50042 0x1ccc025803f0e32 0x3ee31688d90c92 0x11441c5846f0bf1) (w 0x132c0d68c590e0e 0x3ec34d8cd70ece 0x292c01e874d0b4e 0x1a0c1a180c506c2)) (q (w 0x31646c803f0042 0x14ac28f885d1235 0x844b585b9139e 0x31644e740fb93ba) (w 0x15842af843509c2 0xe242bd8e0501e6 0x3ec3f1874d06b2 0x21f4010896b04aa)))) (q (q (q (w 0x191c4d6871911ce 0x277431686490096 0x3ee46c84810e66 0x4de12a8c150679) (w 0x2a9c010896b17a6 0x192402587190902 0x27a4399862d11b2 0x3ec4f485ab01f6)) (q (w 0x1b0c4fb40fb93ba 0x6061ab874b0297 0x15ec70283050739 0x1d9c0a981810712) (w 0x9542d585bd13d2 0x1924025802112d6 0x2774062862d11b2 0x3ec01e81150e66))) (q (q (w 0x199c62940c5807e 0x15842af83b5091e 0x6b62bd8e0501e6 0x9543f18749071a) (w 0x12c38c88e710fa 0x277431688d90c92 0x3ec01e81150e66 0x38a2062c0c5007e)) (q (w 0x844b580c50bae 0x27a46708e2881f7 0x120406380990712 0x2a2c12a8a4b007a) (w 0x60434180ab11ce 0x12c01f8719018a 0x25ac31688d90c92 0x3ec2d387330042))))) (q (q (q (q (w 0x9bc18b856c807f 0x266397898306a2 0x2641c486c11cd5 0x2a9c12a803f022a) (w 0x12c38c80c50302 0x25ac31688d90c92 0xfe4fb87330042 0x2a2c5e8879313ed)) (q (w 0x27a45a4871b11ce 0x25aa04cc96b058e 0x1c12062c9e915da 0x292c56140c7a022) (w 0x1cbc4c180c5139e 0x1a0c46c803f1452 0x2a0404e40fb8042 0x239c4728a8b145e))) (q (q (w 0x24e40258b63013b 0x260c137835113d2 0x606399802112d6 0xd444f4809d0e35) (w 0x844b5898304de 0x188c2028410813b 0x26b40c088d91496 0x260c06289cf01f6)) (q (w 0xfc51480210e5e 0x277207dc68311b2 0x28a44f480fb0416 0x25ac34188d9007e) (w 0x13544df41b18042 0x25547048f65135a 0xb4c16381a91236 0x226c553871b0096)))) (q (q (q (w 0x95c38284af1bf6 0x15bc1b9802112d6 0x260c07d89dd0b56 0x28a44f487330362) (w 0x23645258683007e 0x236401f8af48353 0x2b520e0c1a9007a 0x13247228a3f10e2)) (q (w 0x2640b58955135a 0xf424081c1139e 0x15bc0d889830352 0x28a44f480fb13ba) (w 0x95446c86831496 0x4da04cc03f0042 0x2a9c44f8bd319c6 0x3ee2d5856f11de))) (q (q (w 0x273c292825b137d 0x26b46fd816b1132 0x246c382807d095e 0x1c6c02582d304be) (w 0x1b74341856f01f6 0x1ccc010896b11b2 0x177404c8039007e 0x6a65cf8488826f)) (q (w 0x273c2e987210276 0x11d40b58f3f1d6e 0x1f40cf84d3135a 0x97c48d870502a2) (w 0x2364341804b05a6 0xfc399802112d6 0x27209dc0990072 0x27742ee813b0e5e)))))) (q (q (q (q (q (w 0x6a42b3413b826e 0x14844d681811316 0x3144e785d30e42 0x15fc4df872f1306) (w 0x4dc4ee813b0ad2 0xfc01088d90d06 0x1c02062c5dd0132 0x3144f4876701c6)) (q (w 0x31601f88d90d06 0x1d9c37b84cf167d 0x3f41c440e382a6 0x26fc4ee8d3f0b7a) (w 0x97439d859b136a 0x38c2fc870b0ad2 0x1d2c4c185a706ae 0x29c45458a2d0e92))) (q (q (w 0x45412a868311ce 0x54c46c87670d56 0x38c025871a81c7 0x25ac01f8099018a) (w 0x255209bc7330042 0x1c6c16383a314a6 0x4dc12f870b099e 0x1a0c3b3815301c6)) (q (w 0x26401f802112d6 0x19a2071c8d9018a 0x273c1ba84130c42 0x3b9c0ce804b05a6) (w 0x844b5871b0e2e 0x23640628099007e 0x28b471441378e66 0x246a09dc0fb13ba)))) (q (q (q (w 0x12c16989ad00fa 0x25ac09d871b026e 0x26401c803f0042 0x1ccc46c80c50d56) (w 0x115a01fc0e313d2 0xfc4cc8afd01f6 0x27203ec02112d6 0xfc4cc85dd059a)) (q (w 0x1f603e802112d6 0x6fc20d83a70839 0x218c0cd8d5b0c82 0x2cbc3ba87db0ede) (w 0x26429389ac8133 0xe0c158827304e2 0x35440928d15139e 0x236436e83890cfe))) (q (q (w 0x27a4166860704aa 0x2b7c7ab8aa300fa 0x239451788ed10a2 0x266457e88f10f0e) (w 0x52c010896b007e 0xfc0108f570e96 0x23c43c38da880fb 0x25ac1668afd00fa)) (q (w 0xfc0108f571332 0x1f46668afc80fb 0x844b582cd1eae 0x27ea01fc03f1332) (w 0x1f646c803f18de 0x844b582590251 0x1d844f487631332 0xfc4fd88d900fa))))) (q (q (q (q (w 0x84587896a8133 0x1d844f487631332 0xfc4fd809900fa 0x14ac750402191b2) (w 0x406438b88ed1162 0x6b201fc5410042 0x123c1f883890096 0x13dc2ae86ab023e)) (q (w 0x20e43a4874d0fc6 0x15d412a88d90e66 0x8474f407d89b6 0x1d9c1d080998686) (w 0x273a04ec8d904be 0x27744d68d7f0242 0x1c2c35582790caa 0x8434181651d76))) (q (q (w 0x236412f87670e2a 0x38e01089f4818b 0x1e9c07dc57b1835 0x2d2c56b81270dca) (w 0x27dc5fa86bd1ac2 0x23b454588b113ca 0x406438f821b11ce 0x26b401e81f512aa)) (q (w 0x1344265802f1ab2 0x3a3c12a80c5099e 0x23642ee80e30042 0x27604e815702a6) (w 0x1d2c2bd83550711 0x22c439d89bb1716 0x1c5c47388ed1516 0x9e432a89dd135a)))) (q (q (q (w 0x59475d870b0d56 0x294c19284cf1306 0xb7c1cd8955060a 0x3a3c12a8683013a) (w 0x1d9c38a80e30042 0x236412f803f1236 0x3162688e26813b 0xa204cc0990139)) (q (w 0x1d2c093838900c6 0x1aac10d823f0e92 0x1c2c3818877099e 0x23643b382550d06) (w 0x38c4f288ef0f82 0x23b445880211d1e 0xa601f891b0e32 0xf407681151475))) (q (q (w 0x81426784cb005e 0x20b413b84e880c7 0x184409383ef0f4e 0x1aac3a4874b15ae) (w 0x64c0c880630e02 0x95c5a281cf02ba 0x197c014824304ba 0x954341840b0022)) (q (w 0x1d9c2ee871506e6 0x24e401f891b11b2 0x38c4f2878311ce 0x1c6447688b11d1e) (w 0x8472587330096 0x18e29389ce8053 0x14cc4df880d09b2 0xe2435f89f6813b))))))) (q (q (q (q (q (q (w 0x2d2a076c0e304aa 0x1a345fa8d610dca 0x1aac13c87008243 0x16fc3a5812593ba) (w 0x4a638a8683024e 0x4a43a4807d0249 0x14cc4df809d01da 0x246c3b387150d06)) (q (w 0x23944f28939007e 0x23b44588e8f01c6 0x392c399804b0e32 0xa44d684d10042) (w 0x312014c8d90132 0x3b9a01fc76704be 0x27da03ec1730206 0x3a2c04cc0e317ea))) (q (q (w 0x1b6a062c029013b 0xa8c43f40ed8042 0x3384424882d05da 0x16d411486e50efa) (w 0x2fd44798d611696 0x22c46f589f70d1a 0x95447388ed1516 0xdcc07180211d1e)) (q (w 0x1c5c205802913d2 0x159c61f89dc8207 0x391a092cbf11aea 0x2a2c094cf791716) (w 0x17ac2da88990f3a 0x3a744f483730e92 0x2cbc0148cbf0042 0x1a343ba88630982)))) (q (q (q (w 0x236436e80e313ee 0xf2209bc40b04aa 0x21ac12984f9186e 0x4ec47e81288277) (w 0x4dc05e813f0f3a 0x9546d18b2f107e 0x1a3420589e906e6 0x38c65f89bf13ee)) (q (w 0xd0c56940bd8052 0x23f47bc8d61060a 0x2fa094c0e311b2 0x30dc00b84a90102) (w 0x34fc12984f913ba 0x194094886b0f7e 0x32fc09280bd0286 0x12ac2528521137e))) (q (q (w 0xec24084c90e0a 0x27a412a86830072 0x3144e7840b0052 0x392c12f86370c5a) (w 0x40c4fb88d90042 0x2c4200bc91b01c6 0x5c62e8ea71c1e 0x273c38d852f201a)) (q (w 0x840818e4b018a 0x5c03e871a802f 0x840818e4b0e66 0x19629789ce802f) (w 0x1614523407d818a 0x236436e83890f3a 0xdac33d40bd84aa 0x2f411482251552))))) (q (q (q (q (w 0x16ac2da807d1236 0x227c6f58bf51ac2 0x23b447788bb1162 0x27dc74e801711ce) (w 0x84747840b018a 0x5e01489e901c6 0x1b943218ce10445 0x35845f9822907c2)) (q (w 0x3a744798b4b17ea 0x8474782551376 0x239c45d8a8b01c6 0x1a3438b88ed1162) (w 0xa44f489ad13ee 0x5e0718017200e 0x27a2014c0210089 0x16bc05340458bd2))) (q (q (w 0x27ec022801713f6 0x16ac022407d802e 0x8403e810513ba 0x5e04c801713f6) (w 0x1d8c022c6510e45 0x34b407f8b2080fb 0x1c4427282870512 0xc6412a810b086e)) (q (w 0x2ac454580171332 0x1854459885f115a 0x24e407183e71d1e 0x102c7bb87330096) (w 0x161459040a78042 0x27dc12282e10a16 0x207c08d81cf090e 0x95446c86dd0022)))) (q (q (q (w 0x22b454580171332 0x1fa445988530f82 0xf9c7478615116a 0x1ccc025893901c6) (w 0x194c010840b1eee 0x142a053c021014e 0x22cc1a788531a3a 0x3b41f38b4b1ac2)) (q (w 0x644014891b13ee 0x1b7449c8f77014e 0x5c4cc802111b2 0x2ef2053c0e30816) (w 0x29c07689e90ec2 0x1a343a740a791b2 0x42c4fb8873031a 0x8474780e31ef6))) (q (q (w 0x6443f040bd8aea 0x2f42db85bb0712 0x37d44ee81750282 0x444df8105019a) (w 0x24e40258f770a6a 0x1d842a18bbd1236 0x3a3c12a88d90e66 0x102c00b89990042)) (q (w 0x255407183e70a0a 0x34c204ec09d014e 0x29e04e80171eae 0x414570853513d1) (w 0x277400b89990042 0x27604e896b014e 0x273c01085230209 0x16ac2f240a7813a)))))) (q (q (q (q (q (w 0x51c46f8955187a 0x26fc48d89e90bce 0x266429185310a52 0x277404e89cf002e) (w 0x184204ec733014e 0x3b72053c6150456 0x8404e89fb2032 0x1e9c04c40bd8816)) (q (w 0xc7439d857b0b0a 0x2f428282550712 0x22c44dd88e71516 0x8480c8e8f11da) (w 0x2744fd87430816 0x26607180171332 0x1c5c04c834f1d3d 0x27ec80c80171332))) (q (q (w 0x2662058021013a 0x26b438d82e51079 0x27600b89990132 0x15044f48b7700c9) (w 0x2db448d8099135a 0x5c4cc809d137e 0x1cec2bd845680cb 0x2a2c6b08c4b063a)) (q (w 0x38c4fb806511ce 0x2aa204ec0171332 0x1b943f5848d16e6 0xd3c04e8b2f0712) (w 0x1a346b08bf5172e 0x3a3c12a89f71d3a 0x22c447388bb0042 0x2664032874311da)))) (q (q (q (w 0x1442032c0e3002e 0x27627085bb0116 0x2644d6804511b1 0x2262022c06513f6) (w 0x51c4aa85e516d2 0x1143b089e911be 0x3a3c46c89cf0b72 0x4144ee84db0aea)) (q (w 0x1944fd802109d6 0x27ec29680171332 0x5e04c89ad00ca 0x26b400b8539137d) (w 0x5e03289fb0132 0x27ec00b80291235 0x22b4418401780ca 0x3a747a340298022))) (q (q (w 0x297c3228523008b 0x19bc48240658a6a 0x2662b784e1147a 0x1f9a05ec5751729) (w 0x8fc78140bf8aea 0x38e2bd8794818b 0xf8c21d85b7092d 0x1d2a076c4b30d62)) (q (w 0xa2a081c9f51b42 0x33743a4410b9a5a 0x2082092c72d0237 0x2b9c53041298ade) (w 0x479b4137955a 0x346c25f413b80da 0x2d0a09fc9590f3a 0x84414941418c82))))) (q (q (q (q (w 0x193c58b4143866a 0xc7c63e86ea8297 0x14a42918cbe82bb 0x317470b803c82cb) (w 0xf24528844082d7 0x2dc422e83a90906 0x6062d5855d1bf6 0x81c2f885ab0961)) (q (w 0x23f41cb873b0e6e 0x13c4538886b1132 0x18fc25b418d89b6 0xa644e289311776) (w 0x3720c6c18d1226 0x215463b84410006 0x81c59787510f8a 0x1cdc67d84830dc2))) (q (q (w 0x15742f185f10e76 0x226447e8bd309ee 0x219c538886b1072 0x24d44d2891109e2) (w 0x6460c689b30d4e 0x220447e8b8d0301 0x20e45ab81808337 0xa541828d4111ee)) (q (w 0x200c69f894b00b6 0x6420c0c19b10d6 0x269449a89b31756 0x1cec6ff894a8323) (w 0x21ac54588031a7e 0x6440c0889b1132 0x1a9c49a89a51222 0x122c22041819366)))) (q (q (q (w 0x4431f885b0836 0x16c14a8927004e 0x32f425e88031a7e 0x157c2ae80f30752) (w 0x210c59e4191860a 0xf2c35986b91076 0x203c26d87490c7e 0x81c347819109ce)) (q (w 0x21f439d8737171a 0x2264435884f1516 0x12f42d58dfb1136 0x33640c0818d0a0a) (w 0x14b4298852902ca 0x14c448d89f90a46 0xc4c6f6418193ba 0x6466d88a04831b))) (q (q (w 0xf20cdca8b1a81 0x385c15b82b90f7a 0x35a47f183f718ba 0x6a645488a0833b) (w 0x22e04580871449 0x34fa0d6c1c71305 0x7120d8cd411bfe 0x33220dfc9830626)) (q (w 0x2b47cc41c194e6 0x366c29c8de08397 0x38c40e541cf8576 0x2ea0e5c365039e) (w 0x29400741cf9bc2 0x2966198722801f 0x31120fac3430611 0x2592105c7490e56)))))))) (q (q (q (q (w 0x260c621835115b6 0x3114815872d0e9a 0x674450872b00b6 0xf7420f84231bc2) (w 0x82c35586230c4a 0x3d0c2a28a650a5a 0x1cb474d419d8a5a 0x73c15c420b988a)) (q (w 0x41410581cb056e 0x14b47a18545033a 0x72e5c089f4833b 0x192c082869b1e51) (w 0x335a0cec53f033a 0x73e79481050a5a 0x246c4b58fcd139d 0x84656e820b99ae))) (q (q (w 0x73c0ce864b0149 0x4863458120814b 0x73e70b8a030571 0x38120c5c18b055d) (w 0xeac67e421f861a 0x8ae3248d9e8447 0xa3416a815f1aa9 0x155c58c42438512)) (q (w 0x5a401886bb01be 0xbac0dc8f491ed2 0x5ec59080f504f6 0x72443f424582be) (w 0x2fc27680df0062 0x9145d682d700da 0x1f643f987b10f8a 0x10c3cc8795165e)))) (q (q (q (w 0x301c55883130486 0x28ac2338cc304d2 0x206c1a388ab01ea 0x5a05fca8b1642) (w 0x1e6446286930cc6 0x28ac2338269180e 0x206c1a388ab01ea 0x2fc36e8a8b1642)) (q (w 0x2a2c1898d40817f 0x24e2121c9dd137e 0x744b581750ae2 0x14fc0c68fc90386) (w 0xc4c13485431236 0x26fc12181051562 0x26fc69b89e88387 0x27720e1ca8b0386))) (q (q (w 0xc4c4f48a6b1ada 0xc406f42439516 0x140c0558722848b 0x34f4102828d00b6) (w 0x198c4cc89dd0ec6 0x2fc5588269002e 0x29ac12186dd0386 0x379c2338683183a)) (w 0x2a2c189873b0ad2 0xab93d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,131945355190313),(3,222655534088210),(4,981874339568910491),(5,981891931754954907),(7,7932973739093930516628),(10,113945723106197227126054953),(11,15704498285),(16,128658363621485),(18,1315105519970877477),(19,224855228514332),(20,566248469918857942277558134339094362529817),(26,222656339492894),(31,8892393616748611903657),(32,123156577083445),(34,128658297323734),(37,1135035760232996921),(40,126033542186047456325828627),(41,1121524964774281385),(42,116558635663509),(43,905329640121639065),(44,873787398487720084),(49,15101141078),(50,1121528814071619777),(55,9335119981415266427049),(56,873797844385112213),(57,8744797139563191902377),(60,136905372786869),(61,131957100380346),(62,136905372541121),(63,114852565031346691736248350),(69,26297014565956549695709207),(72,846835010684043062270151082008),(74,737338),(75,139101174407332),(76,2535576055790125327142042586505266),(77,72846340961481333786484887),(78,1540281106178498585),(81,873798943896756375),(82,76171514195250817655021736),(83,13208337187768711561263),(85,15385706076934672703541),(86,963859941059395735),(87,465523227511552005697920345700783280603160),(91,123710025162926),(92,1769956439361036347),(93,7822234731155253559447),(94,841837009003611811611706408985),(98,131405465510039),(99,596759038729728511354462388382),(100,1053968771675185248),(101,53332421386299),(102,119861130461267),(112,93091900179186579851739161),(113,14610384307464784412716),(114,7121298995898702102685),(115,986394983572717723),(116,563016480854868028),(117,11437373171306854801433),(118,130568157964475802973757513),(119,131957100691550),(123,8781690619464139595927),(125,1711436583984865309),(129,16108011582),(130,136904634491092),(131,8560329699925608095927),(132,16980582641),(133,51176819464274150736473667243469864978),(134,1071983718196125861),(135,37782326334113491792052260),(137,9298154414233064259749),(139,11437233557518980227103),(140,8458388799046360698569706045308952),(141,16108044382),(142,1270064574820999191),(144,886402851082067384399810641948),(146,16107659358),(148,14020088499305101828141),(151,633901773564549390001686151337),(152,188022327492639),(155,55312820688220437656838164),(157,3501622658611193589859203467763243903359320085),(159,1751959085026648110),(160,1693419985244069913),(161,77380587588807589803393184),(165,8523301086196040802440),(174,114859316620743559686299693),(178,136903627087965),(179,6937391252185303855909118816043030),(180,1342130966160039973),(181,1040444776573755550),(183,11476992165),(185,206720401080441),(190,132506654990537),(192,9187559532479122833533),(195,15385147569005946118168),(197,93693817303195486557331478),(198,93091900179183281451212825),(200,1135039062928752751),(205,1878069770197835836),(206,75264487663039681584865448),(207,123159329726664),(208,980542206960569807405618446366),(211,113945870621598073844572224),(212,69823362113466631414022292),(214,131953878958133),(216,14021056819406756864085),(219,136904701305001),(223,56219662712460639612583956),(224,103064763405242575658229785),(225,15385706070337602936885),(226,37782326334113491792052244),(227,131952670105653),(228,1342132618984276011),(229,15435964510),(230,50516667710399487297460785818942865416),(231,1040444776372428953),(232,1116927346164015145),(234,626472924107869587993202597975),(236,1040440377453387941),(242,4612100382032457539620),(248,8892389116999288594608),(250,69823288326490336575815743),(252,13208377722364784074790),(256,15495828007607733780533),(260,4868256207162478308273798868369561),(261,12618554848796059304021),(262,12618257546893115187255),(264,15533140412442168459349),(265,633898146676441610717519790248),(266,1878059873988960291),(267,130303403532450),(268,15906611389),(270,7584178238),(271,37783396443447942565027896),(273,229252805451826),(275,7017946483097062294205434597572642),(277,77380144857966264375058601),(280,9445818463007429484711),(282,1080981565830078559),(283,77380144857966264375173321),(284,127558852403371),(288,14631485550),(290,10404369007379052978194),(291,13577312602188096593961),(293,111225344864161332294164521),(294,415985636301210345525792481339),(297,1531274456545517588),(306,1080969476504428716),(320,37783396461468940291973180),(321,1040449723704877209),(332,8855446078258770772049),(333,4464535452037144838166),(339,8671014676764122529950),(340,1612345848116142118),(341,4464526444837890195512),(345,227054990303311),(350,855784545655709849),(352,4612100385330925314068),(353,6896588785367528708635392838639698),(356,119859653820513),(357,62129319927895),(359,123153691680859),(381,6369374840931900075437192479227932),(388,69823288358016634351583384),(389,633900564269749809517091840085),(404,112163139592379),(406,102816485318825),(407,869297544702107805),(411,841869957139629289039084060778),(413,4464535452037144952888),(415,8855491120851175522400),(416,1135019818724311220),(418,9298167937122211602535),(438,119855156797525),(448,1878059874324602930),(456,841863306866732484308530364469),(457,4612231016111619711035),(459,871582331471207830981475794968),(472,14021056788617881100317),(473,1085496718383702182),(477,7261682063566814223793992525217878),(478,14965760055),(482,77380144857966262831554733),(486,131956831895734),(491,1711473423597674588),(492,117110606307485),(495,6912958543),(498,886399224120123071630772985897),(500,871585958027287738181166571552),(501,31133049908326391303356434),(503,31132533399492327435911186),(504,8892402623947866644649),(515,7464421968192137669240746486276137),(516,7527140876318724554900),(518,102762347536947974739910709),(519,1085491219281576092),(520,1085494517615108254),(524,54500619714577705045194296600331272200),(528,12483723315),(532,1040449724912951465),(533,1414232549790023706),(534,32342603061379457247494217),(535,1080990367292538974),(536,539806541301287664922389037141),(537,15495828038394260734005),(551,105565600006254),(554,940940819941138015565172400156),(555,1531994),(564,124523344331401877609070660),(565,8892371081156141301924),(566,954865387798429759),(571,614088083216772623535688581270),(572,12544195844423333552148),(578,4464580490232441970761),(580,986394981894971547),(588,5192893617573409530845895238336604),(589,1008921229187940551),(590,12544470567849095217205),(591,9445818463007429746864),(593,563016480049299512),(595,544970193487962153),(602,228706539601976),(605,12987016787981570318413),(619,4868367632043137927903439725592774),(622,31132976175410885589000222),(625,513200642121769508903261387502628490395694),(635,12765570287955625025562),(637,136905372786881),(638,4612231007314721079352),(640,940872212183290680807919091739),(643,940872211925049781172407099436),(644,29017208394613598349262876),(645,446469076701820559730231677749914520240153),(651,1071984270166769703),(652,131956831166551),(689,871612549930666696256699121741),(690,57491017589530227767376192838092308498),(704,127558852468902),(710,206724293787769),(711,12482764855),(716,127558852468899),(719,983018086744087255410736029737),(720,139103322218668),(722,4543799557152783136232113650966548),(728,37783396479476191170330648),(746,123160269373654),(747,6308716599),(748,1711436585058926669),(749,123160000626856),(751,14362075227),(759,77379554490089513994952863),(762,596758434229893701691321483425),(770,1765463286167887918),(774,232759024658426817720713641992),(775,92367097372725),(781,231459412705401),(782,7895963121615360155688),(783,1040444776573755561),(788,193520556802079),(798,900812292571930729),(801,1765463285496799278),(812,111225344864159132801376304),(813,8634085149369223168093),(814,7382507567),(820,72846303896837706816471203),(821,1711436585058869325),(826,15385080012813586153546),(830,7583834159),(836,1711436585058607149),(845,15034171487),(846,886434589627569891270956990502),(848,9445746381771072995481),(849,138554573168874),(850,3121521),(852,138554371817629),(854,105561236906039),(859,7951576108575361786147479936008270),(863,13208350699117684842537),(868,37782289553216984526004244),(871,132507192090782),(873,963870383198134326),(875,1058472919313989790),(881,68623484573631200623280618130997714962),(882,28714792440736857998065692),(883,105565331071033),(887,72846599242925462586622112),(890,9298167936026592124982),(894,8265096208206829166646),(902,11438021766069455618103),(905,237501088940082),(912,1071984270166909123),(927,15385147566806989807669),(928,1008926177526276180),(929,6912745519),(938,213862192758814),(941,9335137998564702724284),(951,213859441066002),(952,12544200348022960726041),(953,216058464321554),(954,216059135492124),(955,218257487577106),(956,220456510832658),(957,220457182003228),(958,224855362748446),(959,229256563753020),(960,194071923327032),(961,3481897),(962,188574365188152),(963,3547457),(964,4612231001816760426552),(965,213307940339721),(966,3252489),(967,873797844385079445),(968,27203708975719462916685852),(970,217708402933788),(972,222656205258780),(973,129660651843928801602093075),(974,213860246470686),(975,9335137999113653026997),(976,217708537167902),(979,29017724957496355705962526),(980,36574175502958530512158776),(981,14362198113),(983,3219733),(984,3252501),(986,37782141979267693317365785),(987,3252503),(988,3615976216347537866802),(989,1121524415822520373),(992,3514649),(993,3547417),(994,3186971),(995,3219739),(996,12544177830023884349465),(998,7139648369266160603111777978515480),(1001,3318049),(1002,227055728476210),(1006,3252519),(1009,770095),(1010,36573400627103147153924121),(1013,3186987),(1014,3219755),(1015,1346600480524247074),(1016,12886425694),(1018,614085967448978315447620894901),(1021,231453774987314),(1023,29017651170518961221894172),(1024,3449141),(1025,12544222869319833788441),(1027,3547445),(1028,2547993),(1032,28412966863740219796299801),(1033,29621708125842119395303462),(1036,3383611),(1037,3416379),(1038,11474154070013546741802),(1042,22971952030670855738851356),(1043,309507981736482249234144673822),(1046,23576414949485369715179550),(1049,118789505945952442181124114),(1052,3383643),(1054,14295834648),(1056,37782916801080430097506354),(1059,3252551),(1061,16711868500),(1062,963875334557728919),(1064,3481929),(1067,3219787),(1068,1396148323836420118),(1076,70126220861258183398899848),(1077,3449173),(1082,117110606307481),(1084,3514715),(1085,963870936712634520),(1086,3416411),(1087,229254751731762),(1089,9298113881829974696000),(1090,12987232960764153913429),(1091,3219821),(1092,4427168890484478487884139451902799893477351470),(1096,1139534415615500477),(1097,7139717694815055070730179637076012),(1102,113945280370823711748218962),(1103,3514721),(1104,99517077930132),(1105,1080961229026320552),(1106,4340911079169309361681262508154944),(1107,93694961127440391994794022),(1108,1040449173949014168),(1109,11585118262331840045082),(1111,3449191),(1112,3481959),(1115,23576414872910430543773720),(1116,3383659),(1117,3416427),(1119,1531274456948449348),(1121,14630445118),(1124,968380585264734377),(1125,33854018603831621241389086),(1126,968380584794800279),(1128,34156139382775537094877263),(1129,3481969),(1130,9445818460807802511536),(1131,123159933067357),(1134,136350717059177),(1136,105565600006238),(1137,13355951675504417628234),(1140,4464548965585208746009),(1141,1080992565643952187),(1145,1612347497450889254),(1146,14020390289410685100117),(1148,207266331328572),(1149,1085498367583789254),(1154,4612172461069388365874),(1155,756688308402659385),(1163,8892344059559786389657),(1169,9150269673678358126647),(1172,11363613216609780801565),(1184,2072666),(1187,14020390289414376366172),(1196,6107439135),(1203,139104328958134),(1206,1035930181091246174),(1226,42540326499454122751438858546780045464),(1231,1080990367291785275),(1235,1878057675569782834),(1253,1396182408629755935),(1259,72846082666534654589804701),(1263,4612231011162609066013),(1265,1297089473536073756),(1266,1612345848116297807),(1272,1035928530884771999),(1283,279805582297442758076719095881),(1284,9298240000219713241181),(1286,113812339941562),(1288,123159665131702),(1289,136355549855849),(1290,131956832207062),(1291,8892344065607301841077),(1292,61662338058802992224895112),(1293,1693419987928932408),(1294,4464580494080531169330),(1295,3121461),(1296,4612231013362907709496),(1297,215509513912350),(1299,31132717844420014532444178),(1300,72846488539946320928448670),(1301,1711436585125814325),(1302,7382458423),(1303,3383607),(1304,3088695),(1305,158883859677202),(1307,64987621986560912378994857),(1308,75264229467180991491211424),(1309,2878034374362090684444),(1310,37782916796577929981739082),(1313,1008908583326974046),(1314,12544632746364417777746),(1317,132507192058014),(1321,112163139592373),(1322,3383655),(1323,118210252169375),(1325,179775386009630),(1327,136905372795073),(1329,114856217869528184902123612),(1330,139104932921537),(1331,113945095781774238230585369),(1333,1711436584387829820),(1334,1085496718316462281),(1335,4464607518978239905862),(1336,3416405),(1338,123157383282747),(1339,563016480049340469),(1340,16979337311),(1341,3514709),(1342,139101912703165),(1343,27918278712),(1344,1396146674501828655),(1345,4464526443738177142804),(1346,9445818439364976648352),(1348,6510305342),(1349,3416445),(1350,3121529),(1352,1040453574143271062),(1353,9335137992515241025689),(1354,140754200354985),(1355,9445818439365110866080),(1356,9445872482560639410336),(1357,7584014415),(1358,227054990278735),(1359,932357836096700611),(1360,12618036865013413126166),(1361,647230),(1362,299610809463487925791524094008),(1363,3449209),(1365,7584145470),(1367,139104396091548),(1368,3416373),(1370,58488567355920094439897386552446386200),(1371,193520556695584),(1372,8265096213708481659032),(1373,58829979639870),(1374,187475121897532),(1375,113262516822174),(1378,6510272574),(1379,1071984270166646953),(1380,106115422937238),(1384,954862637811957911),(1385,8892199942722308874400),(1386,106115422920868),(1388,3383639),(1390,3449175),(1392,53332152950839),(1396,767594764003532456677125578802),(1397,4464580486933705687060),(1398,53332152901687),(1399,116556621914203),(1400,127005875265686),(1401,1531362417878671380),(1402,1085495069049020623),(1403,28253823080),(1404,136905372786913),(1405,27918278760),(1407,9445818439365111021737),(1408,139101174407316),(1409,84627500849882925092773908),(1410,84627500836372126210662420),(1411,131954818482281),(1412,1711436583582212125),(1414,16710893654),(1416,968387181864665239),(1418,9150566961835326505053),(1419,8560329682332281020552),(1421,32342123319906909152313362),(1422,15237433993832704917578),(1423,93090424327067394069930009),(1424,1711436584052072501),(1425,36573843380487764587225113),(1426,12618036868861838114889),(1427,9445602257235134111805),(1428,12544200349122673680409),(1430,9445746396615687798879),(1431,213310356422684),(1432,7583703087),(1433,11363460092572981239833),(1434,7343049350197241128486661276581930),(1437,1085496718316200105),(1443,111225344864161882050404425),(1444,7382769751),(1446,1071983718196240547),(1447,1957982),(1448,479136183784248833237107495046275626401817),(1449,959378883769442473),(1450,1564766),(1451,7584178270),(1452,1531274456680013892),(1453,8892393620595224207441),(1455,27808651550417786673471513),(1456,12617996332616565317657),(1457,1693419985244192809),(1458,3088727),(1459,12986944728738600329241),(1461,3615985224646505578546),(1463,4612231013359887515701),(1464,12987016787982040137801),(1466,11363577185613537116185),(1467,4612231007314452848705),(1468,34156102475776039628357682),(1470,4612122919274463854624),(1472,7584145502),(1475,1711436584052023349),(1476,12617996334815924117529),(1477,6912696367),(1479,36573843403010711197589529),(1480,9445818463005818880111),(1481,106389346379243693456040007),(1483,7382507579),(1485,4464580490782197825604),(1486,1957950),(1487,1071984270166532259),(1488,1058472920455176358),(1489,1008905833139126424),(1492,106389641527147773230243913),(1494,11363464597822077575204),(1495,23576045938027306682605586),(1496,215509514051643),(1498,563009333156814868),(1499,102266796671027),(1500,136905372795105),(1501,871582331471207837581767057492),(1502,140754200436905),(1503,633898146676441619514552549552),(1504,8633941019887496151101),(1505,106115154305177),(1506,69955735014921443993427329961234776084),(1507,940872212958153028139294875694),(1508,1004408282839204014),(1509,5050889507807305416951457091346485),(1510,15033163867),(1512,5838921759),(1513,1891580569482674205),(1514,4464575988282216226838),(1517,819747501359702073),(1519,1414163272303042586),(1520,127006345191593),(1521,1711471770639016027),(1522,72846562326919315621159088),(1523,15532572889063621042201),(1524,1008923978503028819),(1525,1058459725174702275),(1528,123156108107928),(1529,7382769755),(1530,7181492318),(1531,13208364209916567019555),(1532,1711436585126076507),(1533,12987408609945915736156),(1534,50033618067511),(1535,9445800440359965671612),(1536,810731503931039785),(1537,9445818464106941358256),(1538,75264524615074074403963049),(1539,114859537981652103437107245),(1540,1711436585461702716),(1541,1540282755714834502),(1542,188022595969094),(1544,93091900048575593386844185),(1545,6510043167),(1546,6510010399),(1548,1013423178809458849),(1550,1711436584387518493),(1552,132507057873052),(1554,77380144799411771899748512),(1555,963886874597425235),(1556,77379554418017075342049454),(1557,25569468472),(1558,563016481123041336),(1562,14316384837784073576507),(1564,12617996332615760011289),(1565,117110941851805),(1566,13024536322659232473173),(1567,58830785093723),(1568,7584096335),(1570,123159933796447),(1571,1008923970718392411),(1573,12886425663),(1574,864790095776915513),(1576,1540282755714834454),(1577,32039412254177979615526942),(1578,7583785007),(1579,98967321780281),(1580,8892371098751414689994),(1581,111225344864161332294426697),(1582,113262651236535),(1583,22971951954095916701679640),(1584,153387106943006),(1586,1878054926186668085),(1587,9335115474518916210876),(1589,27505866598602031528951835),(1591,140754200436967),(1592,9335115474518916210869),(1593,1531271707766693965),(1594,1531274456948449300),(1595,2878034383708946268188),(1596,4464494904794943995929),(1597,15100747862),(1600,89464606297072073175277576),(1601,1711436585461260333),(1602,13208350699117684908073),(1603,62129588101175),(1604,161083554103324),(1605,11363460092572981370921),(1606,118210252169369),(1607,50033618067515),(1608,126043725032012859100938275),(1609,8523364145388058042551),(1610,37783396411918896480059445),(1611,9445818439364641153184),(1612,1878059874593038386),(1614,109962438058089),(1615,72846562344937562891100349),(1617,4464553466435654320178),(1618,2072634),(1619,6308765755),(1620,218259165700130),(1622,16711868440),(1623,213860716535842),(1624,118788325313792732328960025),(1625,1085496718383702214),(1626,1711436585461309485),(1627,446504633550722663928597685292693794922521),(1628,7181156399),(1629,11363739317399145783337),(1631,123159530414173),(1632,8892344059559652229273),(1633,11585118262331840045098),(1635,16108011631),(1637,232759024547773391920865624089),(1638,13909408017268712341533),(1639,732891938021731965830582026265),(1640,1711436584052023325),(1641,105565196853305),(1642,11363577187812761837597),(1643,14631485535),(1646,16108044399),(1647,1008923976758190138),(1648,1711436584387567645),(1649,193520556802127),(1651,1711436585461620813),(1655,421968579764885573702909716409178833223698),(1658,124825649627337670794076230),(1659,1697925786579460155),(1661,1711436585461522509),(1663,4464580488033418657814),(1664,7870446469858007073146230054387744),(1666,4464503924089967542294),(1667,11437233557518980210713),(1668,120410751189076),(1669,216059739791394),(1670,72846562344937564031951017),(1673,70126220865768382243831944),(1674,1396146674501828639),(1675,16040845503),(1677,213862461562910),(1678,6912925775),(1679,873798943896707223),(1682,4612122914324849532953),(1683,1540292101295194191),(1684,3542180233401858375710),(1685,1540278906820091977),(1686,22972025781609006702493714),(1688,6107619390),(1689,90069069184355891866329122),(1691,14020088499304699224117),(1692,131948308340823),(1694,4132561623149539852316),(1695,1531292598890307604),(1696,1711436583985127484),(1698,55834228730646468823211289026794692633),(1701,11363739314099805511700),(1703,968380035307593881),(1704,270367),(1706,2804103279580172009500),(1707,1540284404982276118),(1708,72846082585455016682102953),(1711,188022595969046),(1712,7181492286),(1713,1540284404982276166),(1714,12618036870511374032969),(1715,1085498367583641769),(1717,117658147291287),(1719,1040437629345521833),(1720,72846304040963891955007624),(1721,1585320401323090000),(1723,1139515721300426910),(1724,1139516820744839325),(1726,544992736093814834),(1727,7382720599),(1728,12986944728738130567197),(1729,4132561623149070090268),(1730,215508440195105),(1731,309521583406484639259858272312),(1735,132506654728361),(1736,106115154436265),(1738,7084306412612870471737),(1739,846849518089071388343602315330),(1740,954870333856481429),(1741,1035928530884771990),(1743,77380144857966264442167465),(1744,16107036775),(1746,9298167937128117018710),(1748,11806407135271785529389),(1750,206716307120201),(1753,113262651236539),(1754,1711436585125814331),(1755,1540278906819698713),(1757,7583752239),(1758,12544348966810664149065),(1759,8518921544236074624322248540332076),(1762,1564782),(1763,1958079),(1764,12617996332616565383199),(1766,837759151493054619),(1767,103366241099939),(1768,1540287703517159497),(1769,14020390286112150356027),(1770,53332421386295),(1771,94569275646117),(1772,1585326998728319008),(1773,4612172460519297032262),(1774,1711436585126076501),(1775,963883583378350243),(1777,918840439003750556),(1778,104465886945443),(1779,1711436585125765173),(1780,117110136406169),(1781,6913007695),(1782,11363577188362450542617),(1784,563016481123303480),(1785,4612231013362437890104),(1786,69521056871586679282237592),(1787,118209782268057),(1788,62129588412503),(1789,1585335794821455952),(1790,12617949205),(1792,1396148323836420134),(1794,4612231011163078885432),(1800,96718677692073663307112473),(1801,102265051635863),(1802,1008923977161588846),(1803,127006345191599),(1804,8376912496917237589239450678476830),(1806,1071984270166646959),(1809,873787398823288983),(1812,1794106),(1813,122609372487854),(1814,9445818463005819003055),(1815,1711436585126027349),(1816,963877533245440151),(1818,8892344068356080902325),(1822,623996742056138889703606657116),(1823,37783396443450692820705333),(1824,92365486776373),(1827,32946032777861764011687964),(1829,126455112474729),(1830,4132548110150694977566),(1831,7896071247043240837177),(1832,7584047183),(1833,864791194214801465),(1834,127005875314838),(1837,8781695141206379913374),(1840,8781650092016235233475),(1841,69823657405488098287272086),(1842,127558852468905),(1843,132506654793897),(1844,1071983719337189542),(1846,990909029164458135),(1847,14020088496006164389941),(1848,954868686601961556),(1851,8560212598639050645640),(1852,8892371081156141301896),(1854,13872496535614242856985),(1856,72846488535439421625344175),(1857,1053968769125048378),(1858,32946106618881253572853788),(1859,32946217245302501107204124),(1860,58830785093719),(1862,15034138719),(1863,15705358435),(1864,15705358430),(1866,1035951073959657567),(1867,1135030265761988703),(1870,15705358447),(1872,13208922725547043782760),(1873,1826878),(1874,105565196886077),(1875,113262651170966),(1881,102265185853589),(1882,123157786034344),(1884,15705358527),(1885,72846562344933714600403120),(1886,1080990369440251966),(1887,15704318014),(1888,1008908583192756275),(1889,131957100331190),(1890,138554573144173),(1891,136352864542825),(1892,1139543211641413805),(1893,1135019818925662394),(1894,12214583355),(1895,9445746381770938777753),(1896,959373385405841557),(1897,1711499815500619836),(1898,9335137999663073337517),(1899,8892344059559652171936),(1903,954852741670437013),(1904,12483739742),(1905,963883583378350277),(1906,100065759666233),(1907,100067638714425),(1908,106663500767381),(1911,11585118260682169860122),(1912,113812272791734),(1913,15034138686),(1914,15034138815),(1915,1711473424000327772),(1917,873803341943267476),(1918,1053968770869657662),(1919,8855392020768249675860),(1920,963886880704323638),(1923,1860040527677186101),(1925,131957100691518),(1926,105565600006207),(1928,128658297061562),(1929,12544200348022960726045),(1931,8892344059559652171933),(1934,114857250887196314448920600),(1935,1080992565913108574),(1936,1826926),(1938,16106971230),(1939,864793395117137981),(1940,16108011614),(1941,12483018817),(1942,12483739758),(1944,8265105231898758324310),(1945,36573843348960916988665881),(1948,52177918696913520918137652931048202258),(1949,1080963973644009531),(1950,1711436585126076493),(1952,9298167936026860560442),(1953,131957100642518),(1954,106663500800151),(1957,111225787599531549674766384),(1958,14020534418896909189245),(1960,114855848934646710711058518),(1961,8265105220907736416314),(1962,128658296979515),(1964,131953476304955),(1965,131953879056552),(1969,131956093698230),(1970,959372836052836505),(1973,15385080012813586153514),(1974,41210956487186993291531205094705529025),(1975,12215287859),(1976,7822239208911122407465),(1977,1711473424000327788),(1978,13872816333525359730792),(1979,126457260343401),(1980,1711491017931202620),(1981,12618036868861838139465),(1982,12886392926),(1984,9298212978621948969053),(1986,1878054926186668087),(1987,136355549610089),(1989,98964167204921),(1990,841863306497923736609925775414),(1993,1787985683558973458),(1994,1053968770869878868),(1995,12482699315),(1996,873797844787806359),(1997,9445818460807668277424),(2000,136904768757953),(2003,127558852665510),(2004,9445854494552690688059),(2005,187475122028636),(2006,954868680427733051),(2007,93094372344644627551707189),(2009,1035933474257354811),(2011,596759038692803501859083255964),(2012,9445651806178294235296),(2014,102816619552937),(2015,113261979877526),(2016,2804229396314603225116),(2017,450664581570134280069286731830),(2019,136905372475561),(2023,13355938164705535516714),(2024,8892389100502520152220),(2025,127558852665547),(2027,1540354232226054214),(2031,1139547610426122409),(2035,1040445327000658083),(2036,127558852419759),(2043,4888650045273936068615042003173552),(2044,7121298999746992791705),(2046,100063678767145),(2047,136355549347945),(2048,1693459025222631545),(2049,1697989016618508348),(2051,109959283810407),(2052,1080990367828877417),(2053,1040442578087477443),(2054,206718387560501),(2055,1693479915003781176),(2059,13909853954454651879549),(2060,126457259958377),(2062,114855775120615281863065665),(2065,4464553466435654311989),(2066,67707668182699878059548776),(2067,105564391546937),(2068,52177918696913520918137652931182428178),(2069,1135030266031145053),(2070,12483018807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae05585350385 0x2fe1028c890049 0x1564654815f1ddd 0x3fa46ef81b28387) (w 0x189431184cb09a2 0x26fa121c7010e06 0x2ac4fd424986da 0x95605f887e84a3)) (q (w 0xbe4777822502d1 0x9520b4c31304d2 0x119c40d82690386 0xc4c39d857b1bce) (w 0xb7c09d41c39516 0x140e18bad051a 0x1e643ca87b30fe6 0x35042bd8b150ef6))) (q (q (w 0x206c55882690aa6 0x379c2338c831812 0xc4c05586dd0e76 0x9140e442559516) (w 0x40a2122ccc31156 0x7261a983550392 0x13b4030887f048a 0x1ecc3f9813b00c3)) (q (w 0x3fc3bd87990f96 0x9a45d6828d05be 0x320c604881b1562 0xc4c39d8de708ce) (w 0x57c79c42459516 0x21fc0bd8169009e 0x2fc3e587d90fe6 0x206c134877b0f32)))) (q (q (q (w 0x1cec2338c831812 0x13e5458de70626 0x3bbc0b4815f0fdd 0x140bdc04f01ea) (w 0x302439d881b048a 0x2a2c36e8c830626 0x184146425984aa 0x2ac41348005009e)) (q (w 0xc4c39d8de71036 0x1fac3e28b0904aa 0x96436e89c7186a 0x5ea027ca8b0156) (w 0x1cec6418c091036 0x9441228a8b0626 0x24a42ee87fe80c3 0x1840dc82dd14ea))) (q (q (w 0x320c558827b04a2 0xc4c39d8de708ce 0x18602784eb1516 0x9a443f80050049) (w 0x1fcc0b485590fb2 0x379c233857b0f32 0x1b746048c830e76 0x18440d8a8b0626)) (q (w 0x9616f89fa800b 0x1e643d987f30276 0x145d6828d0ef6 0x13c27580610af6) (w 0x1cec6048c8308ce 0x2a2c18982691bce 0x16055881b1562 0x3504036404f93f2))))) (q (q (q (q (w 0x1f2c3d987f30392 0x17fc2fe8779000e 0x2cec17e89f50086 0x3b9c0fe8c071272) (w 0x9ec4fd8d3d05ba 0x2eb400280ab1036 0x1cec07f8467009e 0x198c5588313051a)) (q (w 0x21fc5458de7002e 0x2eb4055802504d2 0x37a003cab10626 0x301c17e83550ab2) (w 0x1ecc3e2877b03fa 0x119c40d82690f5a 0x2a2c189873b1bce 0x184012806c80c3))) (q (q (w 0x2ac00384ed008e 0x2a2c39d80ff175a 0x2ac41348313051a 0x963b386a0800f) (w 0x21fc0e8866d1985 0x379c055881b04d2 0x86437740479516 0x132c24f870911aa)) (q (w 0x2ae2ac87fe80c3 0x1860ac80611981 0x1cec23381c301c5 0x2a2c6f382050626) (w 0x13b405540e3800e 0xa244948d3d008e 0x9a425382dd1156 0x119c002881b1562)))) (q (q (q (w 0x379c10283130e76 0x1ffa023c0071516 0x2ac414484ed01c6 0x2fc43f82050bba) (w 0xc4c39d8de708ce 0x24a413480071516 0xb7c6088d3c8157 0x8140028ab104d2)) (q (w 0xc4c39d8467000e 0x94448d8a8b1bce 0x2a2c6f380170cc6 0x156465787fe800b) (w 0xd0c66188ab02be 0x2fc43f8939152e 0x17743b38159008e 0x13c002881b04d2))) (q (q (w 0x1cec2338205165e 0x1c5458de70626 0x1cec2338d54817f 0x2a2c6f382050626) (w 0xd5406f40ff800e 0x40af82f705fa 0x6e406fc0e301fe 0x1dec3e580bf0082)) (q (w 0x1c102881b04d2 0x379c189873b08ce 0x944f440bf9516 0xbe449c834304be) (w 0x2fc2c280f5008e 0xc4c134873b009e 0x944002881b1516 0x1dec3e580de800b)))))) (q (q (q (q (q (w 0x1c102881b04d2 0x379c189873b08ce 0x312c17c40079516 0xbac0dc800701ea) (w 0x1439d881b04d2 0x2aa003ca8b0626 0x39046268041008e 0x1439d8ab104f6)) (q (w 0x1c1288a8b0626 0x1e5338140800b 0x9600282dd0969 0x1d2a020c0671609) (w 0x29f2023c47d1722 0x13e01f812f0d3e 0x2a2c39c8b270e95 0x3f1c4f740ab91ce))) (q (q (w 0x9241eb40bf932e 0x25ac5af891a81bf 0x26346a0897e81c7 0xbc43a640f592f6) (w 0x3cc69e40ff8abe 0x15742af820708b6 0x4be2b78bf90e76 0x4ee29885231be9)) (q (w 0x5065e18a4b1cb5 0x5a67fe80571271 0x5ee26d856b1505 0xbdc17f80f30239) (w 0xc1419280f481e7 0x175c3a683430736 0x138a07ac7150ed2 0x1abc3be84bb10b6)))) (q (q (q (w 0x25f44bd83590d72 0x1f8c521898912fe 0x227c2eb874d0e92 0x47638d8c4511de) (w 0x239c54580f50e52 0x278207acc450e36 0x464396855f16ae 0xc0c39480d32056)) (q (w 0x98c43e835f045e 0x47407a88e7064a 0x2c429d80cd0e36 0x31144b5816900ae) (w 0x83c56a41198a82 0xcc443a811d01ea 0x15044b581690232 0x1f8c5e987cc81eb))) (q (q (w 0x26f40c389da8233 0x3c445b411d8232 0x13dc54e817b07d2 0x279c4ec89c913e6) (w 0x1d343f18359023a 0x23bc553887d113e 0x40ac38d88e711ca 0x260208ec0cd188a)) (q (w 0x2a644bf897b110a 0x227c3a683430e52 0x1d7438d85d711de 0x31140588373023a) (w 0x5a407a853b0dba 0x1c9c07ac54112d6 0x2f442d78118823b 0x5ee4dc89bd1392))))) (q (q (q (q (w 0x2d641d68c730791 0x239c5388ca31ae6 0x227c671879d1076 0x28bc5408d1511de) (w 0xf220e1c71b11ca 0x29c4278822308ca 0x342c049818a8393 0x27646f981c909be)) (q (w 0x20ec3db81c31266 0x338c3ce87a11446 0x3454477889f11ce 0x1c6c4728a2f1502) (w 0x1cdc1d88e848127 0x27cc15987890e76 0x34545408093139a 0x28bc4738a8b14e2))) (q (q (w 0x59a049c71b11ca 0x20cc7eb408f811e 0x59e13982711446 0x5ec049826f1c51) (w 0x23bc44f8aa706e6 0x1ac0b340938e36 0x1d2c3618d1b0f5a 0x59e13980b104f6)) (q (w 0x144c3d6806b1065 0xd5c152879d1446 0x2c413d858902ce 0x9cc138871117a2) (w 0x2b14152851082cf 0x27ca0bdc7110b5e 0x2a740bd89bd02ce 0x3e046d28ad90e22)))) (q (q (q (w 0x2124047877682cf 0x180c2fd877d0f42 0x2b6465182b309b2 0x23e5178a8117a2) (w 0x1b0468d88b71a01 0x16bc5a485850b06 0x23c4de89c91bf2 0x2f440b38a810702)) (q (w 0x1cac0498da51f02 0x23bc5388a2f113e 0x47438d88e711ca 0x15c05883730816) (w 0x3d42a0896b02d2 0x8bc451408f8a76 0x23e297808e8127 0x2f7c17f81fb1a65))) (q (q (w 0x13402487f310fe 0x345424a8cef006a 0x175c1a888591502 0xd640d826f145a) (w 0x23f2024c00119dd 0x16e4408404d8c36 0xadc2a1884c81eb 0x846f8411d8576)) (q (w 0x265c2d789928043 0x1ed4698895082cf 0x4244fe41698696 0x175c280418b93f2) (w 0x220447e855f0aba 0x72614881e28387 0x4620e1cadd0385 0x70c6ab41199136))))))) (q (q (q (q (q (q (w 0x70e270808d15c2 0xb4400a859f0341 0x5638788e5145e 0x2cba0d0cf6b119d) (w 0x1cda0e8c68d0d16 0x392c38b41e3802e 0x81608087fe83fb 0x3d2a111c17f15a9)) (q (w 0x87459882250342 0x1dd20d0c5fb0d66 0x1cdc08081fb08b2 0x6f40cc422f8e72) (w 0x1c64374829f02c6 0x22bc55388d311e6 0x3f3c11788fd11fe 0x1f7451186b311c6))) (q (q (w 0x68455581270f42 0x2bdc45e41638c5e 0x58e3178b5702c6 0x58c35988d10e91) (w 0x1e045b841638c5e 0x292c70e803c8333 0x18e44f541a195ea 0x8344b541bd9356)) (q (w 0x27c4718420d93ba 0x4ac1cc422f9da2 0x94653e8c66848b 0x37d212ac6b91445) (w 0x96657c85350a86 0x77e0ef820f03c1 0x27a20f0c3ff17d5 0x2d1c497425b97e6)))) (q (q (q (w 0x5b40da4261880e 0x9c61a28a0e84c7 0x9ce2258e6109ad 0x288a13cc72b00a5) (w 0x31da143c9590fc6 0x1d4c43383e308f2 0x16e41348f0716d6 0x12e421c8468851b)) (q (w 0x31c214fc573078e 0x50c45485f3042e 0x20440ea89388547 0x25ac48d89cf19ae) (w 0xa8c4fa42a58a86 0xa9421681d5012e 0x3344d689cf13ee 0x14d47d085290c5a))) (q (q (w 0x1c942a187570212 0x2ec20eac72713ba 0x1d4c28686031066 0x2b647838a7b01da) (w 0x3b63fe8805100e 0x1a1c21c8b1d053d 0xa343008d2d0ae6 0x3b41458c8b19aa)) (q (w 0x4416d860d010e 0x10b44fa8a951272 0x27dc4df826900ce 0x62c4d689cf19ae) (w 0x33742a189551236 0x1c9c4ee81090e4a 0x1c8c316853f03aa 0x266429a89fd0eae))))) (q (q (q (q (w 0x13844e740ed9306 0x1c9c4ee80ed03ab 0x202406140ed93fa 0x14a4076428d855a) (w 0x27f2076c9fd0e52 0x33745cb429f8e52 0xa7c4c187250212 0x31da076c9fd01da)) (q (w 0x2b8448a42a3862e 0x3a344528d251f86 0xa9613d89e90afe 0x264a158cdd512d5) (w 0xac4487895f0386 0x16ac2a2857f0a5a 0x3b820e1c9e913ba 0x1d2466e872d0b56))) (q (q (w 0x27742d581c31f8e 0x3a3476641c393d2 0x70c39789830a5a 0x3c042a28f8c8387) (w 0x9ec2bf8e8d0bae 0x34dc47e886b09d6 0x260c29689e90386 0xa962a282a48563)) (q (w 0x97c3b18b4f0931 0x27742d586570afe 0xad64f482b10e5e 0xac415a872d1e85) (w 0x70c29682a50a5a 0xa966ed84308387 0xa94158c72d002d 0x5ec04c42a587ba)))) (q (q (q (w 0x2b747c683370e92 0x78c21888fd10d6 0x3341528cb3002e 0x29d44c1872f13ba) (w 0x13ac2bf80790a8a 0x3a3432581c313d2 0x3363968eb48133 0x13ac04c8f43014a)) (q (w 0x26629681c30e66 0x4144ee85ab1e51 0x78a0bdc4eb014b 0x84447e41c38e5a) (w 0x27a403e817a854b 0x16ac7be417b8132 0x13ac08282c8856b 0x2660bd89e90132))) (q (q (w 0x32b20bdc72f1ded 0x25ac4cc89cf1c22 0x3c344818ac50f0e 0x2774397817b1306) (w 0x5ee4f4857f056a 0x1cbc08280791ec5 0x14c40c6891a857f 0x255469b88fd1002)) (q (w 0x27a42eb8e8d057e 0x25ac275872f1306 0x227c5fd89f8831b 0x25ac61e8892857f) (w 0x1cec39b8207135a 0x163a164c57f0e66 0x227c5b889610e5a 0x1d344fc82c91202)))))) (q (q (q (q (q (w 0x16ac2bf80790236 0x15fc15f89008593 0x307451d42bf8b56 0x33ec4b58955182a) (w 0x1cec39b82070d72 0x1f8c15f89f90afe 0xafe16485ab0e92 0x67c0d981710d01)) (q (w 0x1b2c1d987010462 0x1cdc0f186831f8e 0x1fea0b8c7630c8a 0x123c33787a11112) (w 0x2fcc3a687e31c32 0x15744b58c150bae 0x5c447e88f71072 0x15fc30382bf0dba))) (q (q (w 0x16ac26d817b0132 0x5c64f4818d13ba 0x1a4c48082070e75 0x11042ae8a3d10f2) (w 0x288c1e18857110e 0x27d46de8deb09e2 0x1f8c26d86dd135a 0x1d2474e8663182a)) (q (w 0x331c4f4857f0b56 0x5ee4f485ab0e92 0x5ec43588fd0385 0x16ac2bf85d71306) (w 0x27740b8896b13d2 0x37204cc099031a 0x252a0b8c04301e2 0xe5c2d5880316e2)))) (q (q (q (w 0xb0a0bdc9dd13f2 0x2dc444d886b1702 0x16ac26d857f13f2 0x27a4275810513ba) (w 0x26bc5c089b2831b 0x4144ee85ab031a 0x13ac2968531036e 0x78a0c6c09913d2)) (q (w 0x6344f4857f019a 0x14b42ed817a819b 0x2404435889f0a62 0x15fc0c680cd11fa) (w 0x7d43a540cd93d2 0x337404c84eb02f7 0x27a42d589dd0e56 0x26429880cd036e))) (q (q (w 0x6345aa8308831b 0x33427581b70a62 0x27a427580a50132 0x33628c89ce814b) (w 0xae20c6c0a51429 0x1d3445483430176 0x12bc61e8dfa833f 0x17542258401095a)) (q (w 0x6bc3958d1f13ba 0x337415c82b7039e 0x1d343a483430d56 0x26474689e9033e) (w 0x2942758733031a 0x63604c818d036e 0x19340d58fa718b9 0x6ac54a876d056e))))) (q (q (q (q (w 0x35fc4e7419f8e66 0x1c8a0fac6ab0367 0x1cb47ad42318eda 0xafe04c818d033e) (w 0xafc0d9ccdd0365 0x67c7ad872f13ba 0x63604c80a5031a 0x3320cfc72d1305)) (q (w 0x2964f480a5031a 0x157c08f848f1059 0x1692066c7e30aba 0x123c51187c702e2) (w 0x1f8c4ac855d0abe 0x2c8447b87491072 0x16ac26d857f09d6 0x1d340668748823f))) (q (q (w 0x354462f40cd9072 0x15144c78dbd0bca 0x136c4018391183a 0x81c44b88670b56) (w 0x23dc39b84eb0e76 0x25220c6c9e90afe 0x1cec182818d148a 0x15fc066886711ee)) (q (w 0x16ac26d8099053a 0xc14522418d93d2 0x219c47b873b128e 0x1dca15fc9e90afe) (w 0x19bc1db8e190bfe 0x36c17a8a230faa 0x304c2ae855f091e 0x20e43a687490fc6)))) (q (q (q (w 0x16ac0c682eb057e 0x1b744f4857f09b6 0x9e453a418d814a 0x41439780791306) (w 0x13ac0c689dd057f 0x13ac15f418d814a 0x47c4aa42bf814a 0xafc4ee85ab194e)) (q (w 0x1aa08fc9e9031a 0x157c5b38d810086 0x21ac41c889f09e6 0x136c47e88f71202) (w 0x1ae54581c28087 0x1ec402142c38afe 0x338c1bb87a11a82 0x256416188990bca))) (q (q (w 0x16ac2bf874d0fc6 0x329c4c1811f04f6 0x63415f89dd0b56 0x2f1447e404393d2) (w 0x4ec182805b1a82 0x3f1c3998293052e 0x4144ee85ab0ca2 0x29404c8a5f0c8a)) (q (w 0xada08fc9e909d6 0x325c08f826316aa 0x15fc61e85e5027a 0x16ac7e387630e66) (w 0x297c322810513ba 0x13ac05280990086 0x23dc0e1411f93d2 0x47c53a8983019a)))))))) (q (q (q (q (q (q (q (w 0x4144ee84db0b56 0xdcc52f8fc70c8a 0x27a4275857f0086 0x10e0528099053a) (w 0x98204cc0f70a39 0x78c352862d002e 0x273a052c64d19ba 0x20e427b411f841a)) (q (w 0x273c2dc81248277 0x38c4e7412593ba 0x10a071c9dd0aea 0x2d7c4af418d8a7e) (w 0x2f9c4b241c39326 0x70c73782c111fa 0x242a0e1c57500ce 0x70c48a890f17fa))) (q (q (w 0x24240b489448387 0x154c0e18949129e 0x2ca4066886682d3 0x83629480428387) (w 0x25540e387bb1771 0x41439780531306 0x10c106816913ba 0x14e021854309d6)) (q (w 0x2772106c5430085 0x14a40b482618e56 0x14e0218053041a 0x14c082876518dd) (w 0x90a0b4c4eb0086 0x90e32286cb0a52 0x2f423284610381 0x26b448d89391a7a)))) (q (q (q (w 0x3ddc4fa8b090bfe 0x1b743b2824312aa 0x198c029818d180a 0x81c341857503c6) (w 0x5a44ee8e2f1a82 0x11943dc40bd8086 0x198c5848f6f1a7a 0x81c05e895503c6)) (q (w 0x136c36e8e2f1a82 0x2f60b489dd0aea 0x23f4435849d12a9 0x27742ba84db017a) (w 0x14a407140bd82d2 0x25540e389830e5e 0x2f2a071c0bd0086 0x273c2ba81bf0596))) (q (q (w 0x27e403382c504ce 0x25ac4aa852913ba 0x38c54a81051236 0x14c3b284eb017a) (w 0x14e02185430086 0x21ac47e8b87033d 0x19c5da8af3002e 0x277448d89550aea)) (q (w 0x834275873304f2 0x246c4358770817b 0x37e27580df11fa 0x3d645868cd70385) (w 0x37c1b985291236 0xa7402185dd12aa 0x136c05e820d00a6 0x3d6a06fc9dd0aea))))) (q (q (q (q (w 0x2f605e80df0e5e 0x23f44008faf12a9 0x1cac79380171ba6 0x1cbc32289831f42) (w 0x10c10684eb020a 0x2b244cc40df817a 0x23f40618b210102 0x260c437886b0f86)) (q (w 0x19c16d86c915e6 0x26b448d89390022 0x37c4ee857512aa 0x83405e8761177a) (w 0x634021873300a6 0x2f61528e2e80a7 0x41406fccd71ef9 0x38e0218af909d6))) (q (q (w 0x38c7df80ad0175 0x1d842a18bbd09d6 0xdc01d804300a6 0x3ee20b4c0430a52) (w 0x85a0e0c5f7099e 0x2f412c8ea7015a 0x95c0e087070d06 0x150c5de81690a52)) (q (w 0x2be408289dd0ec2 0xec27580530086 0x14a41dd403b806e 0xadc47e88af1afe) (w 0x1b3c11e823f03c6 0x15d401b803b0d56 0x3ddc275810513ba 0x10c3b08bbd15f2)))) (q (q (q (w 0x14a4071403b831a 0x47405d40ad8086 0x38e12c82630576 0x2be42758529015a) (w 0x14c3b08543177a 0x38a056c03b0086 0x1d842a18bbd15f2 0x169c37f8a3881c7)) (q (w 0x55c08880ff0746 0x1d843968edf1306 0x2e7475d4111860a 0x97450b81c10686) (w 0x177c07f402d805a 0x4440c28ad51306 0x3504182802d052a 0x5c108888111fa))) (q (q (w 0x14a407180bd0d06 0x2ef401d80ad0e46 0x15d426d87610a86 0x10c57c810513ba) (w 0x6c2016c4eb00a6 0xee0298a711516 0x1cac66e8b971331 0x37c016872f1306)) (q (w 0x5c66e824c815b 0x9e44c1872b160e 0xb40c684eb0e5e 0x21ca05ec9991186) (w 0x312a01dcd5f0076 0x20401d89dd0e5e 0x2b405e83430572 0x14a44e7802d13f2)))))) (q (q (q (q (q (w 0x16c0d4403b8086 0x21ac56e8af30416 0xbc428040ad93ba 0x13dc2ae8d411a62) (w 0x2a54056888111fa 0x335c12482cb13ea 0x9ec39984eb13ba 0xb44fc876506e6)) (q (w 0x14a44e784d90a86 0x25aa056c0530086 0x33744fb8c8702f6 0x1cbc3958a951306) (w 0x13ac4fc80ad020a 0xec3b28543005a 0x25aa016c04300a6 0x26fa01dc91b01d6))) (q (q (w 0x160c2ec4043805a 0x71413680dc80a7 0x1f1c654855f02e2 0x1f8c18c82870f42) (w 0x23dc41c874d069e 0x2d9c03640ad9642 0x2b4000826b0512 0x227c47e88010632)) (q (w 0xa1c3d78b211202 0xe6437d839c8003 0x2f612f8ece80db 0x285a06eced50b41) (w 0x37e26784cb18ba 0x38e477889f0c51 0x44621c85730ab9 0xd741ce87670411)))) (q (q (q (w 0x333a08ec159064a 0x2afc50c416985ce 0x294c542812d02ae 0x132c26787671ab2) (w 0x6366b5830282f7 0xa240b0831f1aa9 0x16242c38ab10516 0xd2408b837e82c3)) (q (w 0x23c43c388e5145e 0x6a61038d82822f 0x36520d8c0031f81 0x1f1c0b841c1920e) (w 0x1cec22a8e868387 0x23f45e985e30e6e 0x123c056420b9136 0x157c2ae874901e2))) (q (q (w 0x794147871104d6 0x2c8450f8319021e 0x367c0968a4a815b 0x3c612f839b150a) (w 0x43e12f81f116a5 0x46655380e30231 0x227c0718ce31059 0x1b2c38241e591de)) (q (w 0xc0c11c81f2841b 0x8e61fe851c8423 0x2a0c06181bb02c1 0x2ac4133806716ea) (w 0x1c6c47787c111ce 0x3414372829a82c3 0xab40b089150f12 0x21fc0ae8b09055e))))) (q (q (q (q (w 0x2a044738ab11516 0x99c38d88e5145e 0x2a743c48a3a82c3 0x239a0ddc71b11ca) (w 0xaac38d84650e7e 0x28aa11ec58705b2 0x3f44124243802e 0x57e0af81ec81fb)) (q (w 0x1c5a0f6c25f1981 0x1e7461a42498c6a 0x4ac753424d98aa 0x96662e83991746) (w 0x180422c848d0f21 0x2aba13cc6770cf2 0x1d9c06e874513ae 0x89611282788513))) (q (q (w 0x35845fa81271059 0x1afc2fd89e5190a 0x99c540428f8c6e 0x341c0428a2684cf) (w 0x309412842a590b2 0x345c2fc42ab8ece 0x29f42d18157073e 0x1bcc3b3869f155e)) (q (w 0xd0c10e42ad8de2 0xafe272887e855f 0xf9c3ce878b0831 0x89611682248583) (w 0xb0e34683151859 0x1a4a164c3250529 0x208c46083230046 0x2143714023840e)))) (q (q (q (w 0xb6635a86b685af 0xa0618f86910501 0x184c30b85fd07d9 0x6ac5d0861e85b7) (w 0x239c545807e85bb 0xd1c5528ca680ff 0x9bc024803485c3 0x2a443c740359546)) (q (w 0xbea024c1af1142 0xdec3e3877503ee 0x3cf20fbc3471b0a 0x9b415f42ed9bb2) (w 0x10c4fe42bf87d6 0x41bc874c85e3 0x1d245be86c5028a 0x1ca417842f98632))) (q (q (w 0xbf62d58b8085f7 0x35421e81770ee5 0x157c2ae80ad050e 0x1d2441c86c10002) (w 0x659082d511ee 0x273a056c18113f9 0x1cb44fb40d58596 0x60629a82fa82ef)) (q (w 0xbec03c85230249 0x27a42d5811a824b 0xbea165c72d0237 0xc644cb42d58a46) (w 0xc265fc873912a6 0x273c4fb84e10001 0x2422000c56f1272 0x62b7800116ce))))))) (q (q (q (q (q (q (w 0x44c984e10199 0xb5474689e90ade 0x6dc275829d05d6 0x227c47b82fb0a7a) (w 0xac409283091202 0x639689dd0302 0x277400084fb0595 0x16ac07740018302)) (q (w 0x27a42d58e90819b 0x60400089dd0e5a 0x273a000c72f053e 0x2e244e641259a62) (w 0xb2e5c4891a8563 0x115c39681810235 0x27f40c088d68237 0xb562a9811b0212))) (q (q (w 0x47a184c53d05f5 0x154c17d80010a46 0xb5439b88fd15ba 0xc2408d810913fa) (w 0x622b818113d2 0x43968017053d 0x46e08482f08003 0x26fa08fc0cf1745)) (q (w 0x606076802d0a6a 0x3ad2021c04301d9 0x1a6c653429f8002 0xb442542d59332) (w 0x27a217dc10913fa 0x8bc6cd43098302 0xb544c1422f9142 0x385216ac0010302)))) (q (q (q (w 0x1cac0c0800119ba 0xb5603c82d50a0a 0xb416a85391371 0x8c2188c52d13fa) (w 0x292118c0790302 0x148c0b289c50e56 0x27f40168309015a 0xc4403c82310c9a)) (q (w 0x1d42052c2d5139e 0x260c4cc83470b56 0x1c9c4ee83090002 0x2fcc4ee40ad814a) (w 0x4243928cdc82cb 0x3eb2052c0a5015a 0x260c4fe853d005a 0x1cac62287250002))) (q (q (w 0x10ba056c1810a62 0x82a118c5ab0002 0x264c4c78d6515ba 0x1cac4ee856f0196) (w 0x260c13d83091f66 0x60474680a50002 0x43f842d593fa 0xbee17d81811d1a)) (q (w 0x14e4392852305a9 0x41411889dc85ab 0x29416a82318612 0x51c2d58b7c8623) (w 0xb44c88913061a 0xc4408489fd2056 0x277405683090302 0x260c05282d5020a))))) (q (q (q (q (w 0x60402240ad8002 0x329a022c0ad014a 0x41401689910e82 0x260c084852313fa) (w 0x11405281810002 0x2b42918230815b 0xa7c022c0a5008a 0x267a052c1b70302)) (q (w 0xbec00089830b5e 0x2b64e780a50612 0x2b2118c2fb13f1 0xbf411840ad9096) (w 0x29408289dd13ea 0x296056830909d6 0x40c085311571 0x273a022c523008a))) (q (q (w 0x44c1804515da 0x116052896b0612 0x26b2052c00510e5 0x16cc5e340ad8a72) (w 0x8c60768a748303 0x11432b8a6505e1 0xb5403e819c85ab 0x1ccc118407d808a)) (q (w 0x1f4000898305e2 0x1f64d680ad05aa 0x62a056c0cf0529 0x16ac067c02d0396) (w 0xb407689e913ba 0x144398b248317 0x1c9427089fd1d1a 0x260c4a989eb139a)))) (q (q (q (w 0x6764ee807d0002 0x62c6e885351371 0x3b4002887313ba 0x72e03e80011306) (w 0x62c0e585351381 0x6760ce89550397 0x6f431880bf126d 0x1f4205804506e6)) (q (w 0x1401441bd93d6 0x2fc084893713fa 0xdcc000898313de 0x6f45bc807d008a) (w 0x14f427083e71232 0x27ac76089cd13da 0x1f400089bd12a6 0xa64ee819d0316))) (q (q (w 0xa40e585351299 0x62c4df40298316 0x2ea2014c0290a46 0x274450080051132) (w 0x1f4000898312ae 0x2fe4ee80290ade 0x281c6b280a512b5 0x44c180bf139e)) (q (w 0x27742b785ab00fa 0x1d8c7d440a58052 0x44c189fd014a 0x11429180290bba) (w 0x1c9406689dc814b 0x26fc05280290212 0x148c74640298316 0xa42ee8105014b)))))) (q (q (q (q (q (w 0x14d408240bf81de 0x2fe01480bf13d2 0x2fe05f872b0051 0x44c1853514e9) (w 0x41405f8fc7019b 0x40b2014c0450052 0x14d44b58e8d0002 0x148c01480cd036e)) (q (w 0x3bfa066c11b017f 0x2fc4fe802d0002 0x2cc0df4105819a 0x25ac2f582c510b2) (w 0x14c40db8cbf1226 0x102c14c8029020a 0x9a44de80cd00fa 0x253400288991016))) (q (q (w 0x260c4fe80bf005a 0x2d5c68440b38002 0x22640598e8d1776 0xb44a689c5000a) (w 0x102c000898313fa 0x2ce06680bf00fa 0x2cc0148fdf053d 0x2a5477f40b3808a)) (q (w 0x33402287650052 0x2cc07680bf005a 0xc2c06740298002 0x4244fc89e90d36) (w 0x152439389dd0eb2 0x1144df802d13fa 0xb6021807d0816 0x1d6401680ad0285)))) (q (q (q (w 0x11401482f1066a 0x311406789be815b 0x10c393802d0a62 0xbc453280ad0c9a) (w 0x27a2016c11b008a 0x21cc545887d025e 0x1f436e8dd1085a 0x4244fe85231d1a)) (q (w 0x297c316802d0a6a 0x148c4e789dd008a 0x23dc5f14043805a 0x2740b68e190526) (w 0x8bc3318add10f6 0x15bc4b580650416 0x24ec4f589d11022 0x44c18043123a))) (q (q (w 0x2ef436e827b06e6 0x27f4746853d0ec6 0x1e44ee85350212 0x11401680290a46) (w 0xb429189dd03aa 0xb439580648087 0x292021c043008a 0x3c94032c02d0a6a)) (q (w 0x148c01640798086 0x1e603c89f4813b 0x29600080651dc1 0x10c3958cdd0f55) (w 0xb429a89e9013a 0x10c66e8165015b 0x2b412040b38612 0x9cc75340bf813a))))) (q (q (q (q (w 0x30346af83dd0102 0x2b42ea89dd0086 0x6dc29a88a11da2 0x1aac45480450166) (w 0x27403e840b017e 0xa401680790a7a 0x21f407f8a6a8053 0x138401488731516)) (q (w 0x15bc00080651306 0x2cc39289fd0612 0x2744e780ad13ba 0xa64fd8001814a) (w 0xb64f48bf913f9 0x394c4b989231341 0x3e2c38d40438002 0x1960548af0808b))) (q (q (w 0x197a03cc0011425 0x4330407d8002 0x2960008550813b 0x153a056c0010a99) (w 0x43b540b38002 0x3360008768817f 0x151a067c0010a95 0x47b640ed8002)) (q (w 0x41600087f481ff 0x38f2084c00111b9 0x4763411b8002 0x50e0008f86825f) (w 0x11da0b2c0011329 0x47ff416d8002 0x283c5c08a048003 0x67631786128317)))) (q (q (q (w 0x52c0ef826517c1 0x1b1c630414b8356 0x2b6467a80910d8a 0x18d412483e711ca) (w 0x6de2b389dc8123 0x6600c864f0295 0xa20a5ca4b1acd 0x102c80c41bd9dce)) (q (w 0x13e3af804e837f 0x8da0e5c21917fd 0x193c73241d58da2 0x86631983e483bf) (w 0x662003c641000d 0xb9c58141998c76 0x5a63208168845f 0x502088c4db0221))) (q (q (w 0x1d9c03041418c8e 0x8c618a82a280c3 0x46a11bc2c704cd 0x11d4023411b8e66) (w 0x90636e8078808f 0x2772132c44513b9 0x11344ee42678ba2 0xa662c889dc84e7)) (q (w 0x277214fc59313b9 0x171c4ee42a38b2a 0xb562e489dc858b 0x2772178c5cb13b9) (w 0x111c4ee42fb8ba6 0xc262cb89dc85fb 0x2772185c44913b9 0x12244ee40e781ce))))))))) (q (q (q (q (q (q (q (q (w 0x2e2a9800a8623 0x1cc2004c5530011 0x1a140b143198aa6 0x8261ae820882c7) (w 0x3c20d3c5af034d 0x8ec64640f18c92 0x1184376423b9bee 0x191c2c0431d8dd2)) (q (w 0x364460c83a08647 0x5c4fe432784be 0x24fc32089b2866f 0x364511433d8c7a) (w 0x2e617b82ff0172 0x37dc0508bc90091 0xf2024cc8d0476 0x219a06cc2fb04ce))) (q (q (w 0x16ac105413b8276 0x39e073805885f7 0xd1626582d50bf1 0x292a1a4c00b1e89) (w 0xa8c017434f82a6 0x16e47bd43578532 0x385c58882b886b3 0x15a463a829e86bf)) (q (w 0x35c09d84f0853f 0x148474640d78aee 0x365c6938a5a8277 0x13846bf87e30262) (w 0x38b471582aa86cf 0x2abc44884cf1de2 0x1d9c53e83390656 0x16ac2b781188657)))) (q (q (q (w 0xdae6d9839a8673 0x178a1b6c5750689 0x288a1bac74916b6 0x5a1bbc2b317a2) (w 0x22dc6ec437b84c2 0x81c011869319c2 0x1df4463879d1bba 0x305412a87488047)) (q (w 0x1aec12a43839b76 0xc401985c484ab 0xc63fb888d049e 0x184c308819707dd) (w 0x65e5fb8f9317ee 0x3fe2127c32b122d 0xd146d9432b86c2 0xd063b382990682))) (q (q (w 0xbfa1b0c5751081 0x373c768438983d6 0x77432a801c871b 0x17d41d141dd83b6) (w 0xd5c529825d0d32 0xe2c7db438f8532 0x3eac579439182ae 0x2422b43958aea)) (q (w 0x402a004c3250606 0xbd42af4397879e 0x49c6e442f58e22 0x4d4119836e873f) (w 0x68c6f282bb03b6 0x8ce0d1887a83b7 0xaee4cc82e51235 0x6fe3168e65037d))))) (q (q (q (q (w 0x3b4427f851b153d 0x76e0bf81da86df 0x27321d5c79f0eb5 0x8721d6ca891a62) (w 0x6fc4d7434b8696 0x27d20dfd0071cca 0x27a44d689cf1aca 0x27a46258a88876b)) (q (w 0x1d242d589cc876f 0x34c44ea43b99afe 0x5140fb890c8777 0x354411087a7028e) (w 0xdfc3a6874b1546 0x23c440d878706fa 0x177c3f8414591ce 0x147c0a3c9410e52))) (q (q (w 0xc1d7856483ef 0x1ca41db89408007 0x2b641da41f783ee 0x37444e6437f91ca) (w 0x17404280c0875f 0x27e41a5896a80bb 0x872060c99913ee 0x1ca41a5c9f91896)) (q (w 0xede2bb87e4876b 0x3caa1dac3b513ed 0x142437643c98b86 0xed639283b48797) (w 0xf2a1e7c2f10079 0x35fc4ea431d863a 0xf5e63985088797 0x25043948f0d0249)))) (q (q (q (w 0x32a42ad8388824b 0x1b0c13787a110fe 0xe2640d89c312f6 0xe2426d8f9710fd) (w 0x26b424280b88713 0x393433889bf1306 0x1c3c5748a810c5a 0x2a8c4ac86ab0712)) (q (w 0x206c517844f11c2 0xb3430388e711ca 0x25ac36e82cd0e36 0x25040fb85271332) (w 0x1ca47868125076a 0x136c7c28e828173 0x3c344738efd089e 0x1ca40fb89410e36))) (q (q (w 0x25ac35680b91d1e 0x2ea05cc0290e4a 0x169c1ee851d169a 0x1aac36086c30a16) (w 0x24c47388913194e 0x17744e1897b134a 0x70438e88ed10a2 0x446404125993a)) (q (w 0x24f448f88cb1362 0x12142618cb6859b 0x211c49c89ad1236 0x1b0c68d87a110c2) (w 0x1e0c3a58aa3059a 0x1c744ac88ed10a2 0x25640928c4b193a 0x70428286070bba)))))) (q (q (q (q (q (w 0x7dc73380491332 0x149c4a087290dba 0x49605c83b5028e 0x255448d8307163d) (w 0x1c6c4738ab11306 0xbda166c28319a6 0xc1c1348c650ce2 0x260c4aa8c4b172e)) (q (w 0x3dd4473881b13ee 0x26fc26d82cd193a 0x51c09289990a4e 0x2e40fb87291282) (w 0x136c2bb8f128173 0x273c74e8d7e824b 0x1ca405c8f10828f 0x205cc0290e4a))) (q (q (w 0xa1a166c62d158e 0x5b20e1c4f70386 0x216401a80810162 0x20647388e5145e) (w 0x5b605c8bcd1281 0x136c36081c309e5 0x27a44df89f70ad6 0x29c40fb8959194e)) (q (w 0x5b43a488e710fa 0x70e4cc89410172 0x21f4279817109ed 0x1f1c44d889910d6) (w 0x1b041bc82870bca 0x1d243a68959194e 0x27dc38d856b09b6 0x2e40fb89e9137e)))) (q (q (q (w 0x26640e1894102da 0x3a244cd40b98052 0x158a0b6c9971326 0x1c9405c41718afa) (w 0xf7c1d48c528173 0x5c4278855d0fc6 0x29c443e8e19113e 0x239c47288ef01c6)) (q (w 0x15ac0b8c5ab09b6 0x7de3578f2c8387 0x6ce4a087250365 0x21c51942878a3e) (w 0x4411780c3029a 0x2742cc82168187 0x1be05c809700de 0x6b217bc4db184d))) (q (q (w 0x48c46541ad97c2 0xcec14d822d0926 0x16e44e283cb1a62 0x149c0a1429b93aa) (w 0x31c4293806e860f 0x1c5c4738a71053e 0x2e4580805b060e 0x1dcc5d8821c80df)) (q (w 0x9d413b8491074e 0x2bac6be8a6f1702 0x1bc03c8e8f13ea 0x2c0426d898300b6) (w 0x6cc05c89410e52 0x337414389bf12ce 0xc72037c9f713f2 0x2cc4114824b02d2))))) (q (q (q (q (w 0x353c41689391236 0xa741b982eb1ade 0x6b45ab821d024e 0x25041a185bd024a) (w 0x234c3c1821d16ae 0x1c5c47388ed14e2 0x259c0d980b90bba 0x27dc66e8287137e)) (q (w 0x5a6037895513f2 0x5a400084290285 0x3c1a0b4c9670366 0x49c41687a709b6) (w 0x22c40fc821d0452 0x2e0447688e50922 0x3a3c4fa871714de 0x1bc4aa816900f2))) (q (q (w 0x26fc4fc8cdd13ee 0xa1c2ee80b906e6 0x259c14e81b30a0a 0x2ec417f406f8e4a) (w 0x1dd4635843b0ce6 0x32ec0888603044e 0x21f46328381024a 0x16e45388ab11036)) (q (w 0x17c028416984d2 0x9bc26d80db010a 0x17e600893880a3 0x36e4b58bcd2059) (w 0x28b41a885a70101 0x2462040c5050bae 0x2d5a0d6c9690562 0x27a439289f714f2)))) (q (q (q (w 0xd0c5f0406f80de 0x73e62e81ce8367 0x7e611d82631bed 0xa4037c06f13f1) (w 0x1b2c34a822a844f 0x11aa115c0b90eba 0x7458b424b82ea 0x80c6aa42638506)) (q (w 0x15cc5588b751bda 0x1c7459188e70aee 0x624125420389b6 0x201c700824b96ea) (w 0x9d6433886f145e 0x380418781e71039 0x18943b78189165e 0xaac14682ad010a))) (q (q (w 0x49414f83c7082a 0x19241a8827509ea 0x54c03384db0172 0x363c57a8203007a) (w 0xf0c32481b90c06 0x9d403384db09ea 0x92a042c0b9044e 0x4963898813100e)) (q (w 0x4940428d8f016d 0xd4411380b909b6 0x26b439489831282 0x27dc48d8f6f12aa) (w 0x98c0de822b12d6 0x14ac014825f0c92 0x26fc11380b9009e 0x36c4a040858a3e))))))) (q (q (q (q (q (q (w 0x39940f3c729024b 0x21611380850c92 0x80e0a983650741 0x246c4aa8e7d1359) (w 0x3a3c43f88e713ea 0x1ca4210422b89b6 0x2e4014804f0456 0x2141138725137e)) (q (w 0x8ae295851f1282 0x25020e1c1c30e2d 0x2143928e9d04b6 0x168408f40858456) (w 0xa543a282930306 0x2a146bc812d155e 0x2e43ae833515fe 0x332a042c227010a))) (q (q (w 0x93c05e412d86a2 0x2140a3418382b2 0x89c3928e671282 0x2e419a83aa8457) (w 0x1ca411581248497 0x93e700896a824b 0x60e05c875d0305 0x260c4b5812d1235)) (q (w 0x8ac0c18bb7037a 0x16e42708227024a 0x38b46bb412d9282 0x35e40bd8153155e) (w 0x1d7419a8a8515fe 0x4b44e742758172 0x60c00e8275010a 0x89c09280b9009e)))) (q (q (q (w 0x3ad4027c7290456 0xd0c54440858e52 0xe6c12e8dd6824b 0xcd43ae804f056e) (w 0x494096c0b9012e 0x89c042894113d2 0x392c7478a1c810b 0x21604281e6824b)) (q (w 0x6c4041814d0081 0x32c469687cf0f36 0x1f0427a8cbb0516 0x23bc5388ab11932) (w 0x1c742bb857311ce 0x9a403384db1646 0x444300810a8107 0x21bc41c8f07100e))) (q (q (w 0xf0427a80d710ce 0x31441ee80871ae2 0x16e40b48873181a 0x20c64e8527139e) (w 0x136c0338269024a 0xdcc4aa89bf1306 0x17c00d85dd0172 0x246c0428729009e)) (q (w 0x20e027893913ee 0x273c47381691949 0x15044d6852b16c6 0x27dc4df860f09b6) (w 0x214041804f12aa 0x30a2041c04f1272 0x20c4a040d79b66 0x20e11387250052))))) (q (q (q (q (w 0x26b2085c5271939 0x94400382ad11f6 0x1e54229845f08c6 0x21c58d87770aba) (w 0x180c6058c5107ba 0x319456c8cbb1666 0x2394558887d1932 0x246c4fb893911ce)) (q (w 0x273c27081250b72 0x260c13487251282 0x17c4aa859d0e52 0x2e4042806f0a6e) (w 0x3272003c04f0106 0x1c72088c04f0a66 0x13c29b805f000e 0x147c04280830222))) (q (q (w 0x1e01480850106 0x3e6406e86d11b35 0x37c62e8edf1b32 0x2a4c027812d1602) (w 0xa22041c5a30172 0x4b406f8363016e 0x21ea05bc0b9066a 0x25c05b82171bae)) (q (w 0xab47648a93009e 0x1e8204bc0b918e2 0x2aec7008d07031e 0x14464c8a2f0eee) (w 0x1c7447388e5042a 0xd4407a89cf0216 0x24e417384db04de 0x25ac041809680a3)))) (q (q (q (w 0x26fc4c1891b00a2 0x1ca4549824b13ee 0x2e4392804f00de 0xa404280071282) (w 0x252027c337000f 0x246c0338b6f176a 0x17c003804f13fa 0x13e4aa89bf03be)) (q (w 0x14612f8649162d 0x13646db814d045d 0x273c4d687cf00ce 0x161c3ba89391236) (w 0x17c6168321063e 0x23bc3e088e515b2 0x26fc64e80170e2e 0x27f402f89550042))) (q (q (w 0x1774027801d00a2 0x27f2027c00706e6 0x28c15c406f800e 0x31741fb81af054e) (w 0x5f447d83b31c3a 0x30a041c6cb0c8e 0x13640988d4b0786 0x273c4d680670f92)) (q (w 0x29c44ef89391236 0x239456c88e71562 0x327438b88ef0f82 0x216003805f13fa) (w 0x2cec0418955137e 0x13e1b985dd009e 0x1d9c12f82030295 0x13e0278028812f)))))) (q (q (q (q (q (w 0x1c4cc824313f9 0x1c6c4738a8b016f 0x25da05cc95519a6 0xae41a183690866) (w 0xfdc0d782a70146 0x191c47d83b31c3a 0x5e469e40a38d96 0x273c51580e1047a)) (q (w 0x28c04289391236 0x143318aa70dba 0x2ac459d806f1612 0x334c38d88e71516) (w 0xa44df80b912aa 0x582027c5dd009e 0x273c4b584d9011a 0x26fc03781bd1236))) (q (q (w 0x13e014804f12aa 0x19c5b783950129 0x27f448d801705be 0x144fe4085800e) (w 0x239c39680071306 0x2cec02f8c9d0e3a 0x25544df8527010a 0x57c13c404f809e)) (q (w 0x2cbc68d87f30e92 0x2dd44e582370f32 0x22ec51781e30cd6 0xc7c1908a8b1562) (w 0x30b45da88e711ca 0x5c033871b16de 0x27f44fb891b12d6 0x1c4aa804f037a)))) (q (q (q (w 0x31e4189819e80bf 0x17c4fe891b1ede 0x26fc0038955009e 0x25c307404f8052) (w 0x239a02fccd3037a 0x61c22b4085830e 0x1c6c5b788e71306 0x2c436e806f002e)) (q (w 0x2364aa805f009e 0x2c436e85b104c1 0x255402f808d009e 0x140cf404f80de) (w 0x2b6409881ba80bf 0x26fa046c71b11ca 0x15a41b6404f809e 0x13e0278028812f))) (q (q (w 0x2aa042c0850e2d 0x308435586cf029e 0xfc12f83f10d06 0x34fc22b40a38ece) (w 0x144c18a7100ce 0x2ebc67f40ab91ce 0x408c38b88e7057e 0x13646be826d04d6)) (q (w 0x30e2ba84568173 0x2a2c002819f016d 0x246c055900c81bb 0x25542a0800713fa) (w 0x2cbc0ae80a68157 0x21c1e1876f0116 0x2a2c4ef82df1e66 0xf9c47688b11562))))) (q (q (q (q (w 0x36f44728ad91542 0x1c5c4738a7109b2 0x22e05380b8810f 0x86c04b830501ad) (w 0x34f40468a21185a 0x277c36e860f02ba 0x144c18ab11516 0x4c40458a711b7a)) (q (w 0x5643b388e515b2 0xf9c64880871236 0x1c5c47388ed1162 0x1c4fe84d91a3a) (w 0x2f41a08328812f 0x1d9c0ac8097122e 0x2b641ac80051306 0x3244043891b11ca))) (q (q (w 0x239c47688b107ce 0x27f426c8d1d0e2e 0x5746df4097800e 0x22c04b899919a6) (w 0x198c6de8c91010e 0x13641f38d1d0262 0x2a9c4fa89cf1d42 0x239c5588a8b14e2)) (q (w 0x239456c88ed1162 0x40644fe89ad0e2e 0x2bcc22b4087800e 0x144c18a7100ce) (w 0x27f480c871711ce 0x14ac48d4067800e 0x2554055808700ce 0x48c5ea404f809e)))) (q (q (q (w 0x26fa033c5c30e9a 0x1a40e2404f809e 0xa2034c3210b12 0x1ac473404f809e) (w 0x27a464a871b1306 0x2554035c9fd197e 0x26fc043c007009e 0x9f455e82528117)) (q (w 0x2daa04bc57f04fe 0x38fc3a4860b0c12 0x273c4f489fd1d1a 0x27d429780a7800e) (w 0x183c16f81df1236 0x27f44f48955012e 0x1c04581bd009e 0xd9415e408b937e))) (q (q (w 0x14400e81ab0296 0x29c6a789828157 0x27d412488e7000a 0x183c16f80ab1236) (w 0x27a44aa89ad012e 0x21c66981bd13fa 0x26fc003804f0116 0x77c307404f8052)) (q (w 0x91c0464087837a 0x239426c82b307ae 0x23b446988e714e2 0x4031808b8e36) (w 0x320c4c18d6f1272 0x239c54580051612 0x27f420585dd0e36 0x18a04bc00713f2)))))))) (q (q (q (q (q (w 0x33ec6dd877506ee 0x239c4728a8b1906 0x1a438d800713fa 0x27e404b896b1ede) (w 0x2554027808713fa 0x35fc22b4063800e 0x273c26c813104aa 0x144c188e515b2)) (q (w 0x2a2c6418cfb0eea 0x277c4fc8dad11ce 0x27f40278143135a 0x10448d4069800e) (w 0x1066b78d4f1272 0x12cc728837b0f51 0x36ec4e58a3b04aa 0x28bc034804112d6))) (q (q (w 0x144c188ef0f82 0x33ec3ba87cf13c6 0x23944738a8b1906 0x26b44ef89f91b5a) (w 0x27f4031814312aa 0x1c2ee8373009e 0x6f46b7860e8083 0x239c00289830082)) (q (w 0x27f44d689f91b5a 0x1c4aa804f00c6 0xb7c2a0891a8083 0x2cc418e406392aa) (w 0x64c01840698066 0xddc30b86ed07be 0xd6c32186051476 0x1d24093882900d2)))) (q (q (q (w 0x33ec6d08aab0eea 0x22c40028b091906 0x27e44fa8a8b11a6 0x239c47688e513fa) (w 0x177420580630e32 0x10403c895506e6 0x1712018c007009e 0x185c1f3840d0aea)) (q (w 0x2cc411486ed033a 0xce3a581270066 0x86400982c700b9 0x181451d81970836) (w 0x278c019835b0c86 0x1e3444a882f0fa2 0x1e643bd8775024e 0x33ec3a58795004e))) (q (q (w 0x214445887c11906 0x29c4545800511a6 0x277c47388ed11de 0x27d46d68da11702) (w 0xc44fe89ad13f2 0x13c4aa804100f2 0x4e00383730bba 0x27f438c80dd11cd)) (q (w 0x2a6c4e74031800e 0x320c67d85070a4e 0x239c5538a8b0402 0x50c4cc89f913fa) (w 0x334c018871b000e 0x26fc027801312aa 0xc6003806a8027 0x1447381df0b19))))) (q (q (q (q (w 0x6f43078d6f1306 0x255453b89990062 0x13c00989fd197e 0xb6a018c9bf000e) (w 0x28ec1148b310cb2 0x34e40718aab1882 0x211447688b111a6 0x2a2c39b877505b2)) (q (w 0x23bc44f89fd11ce 0x246a019c00713f2 0x33ec01940419a9e 0xa044ef88e71516) (w 0x25544fc89f50e2e 0x4c4fe8cbf13d2 0x1c027803100f2 0x1c02009c029137e))) (q (q (w 0x232a018c4d10c8e 0x35fc0988d2b045a 0xce56c84e11a62 0x13e0198d1b1afd) (w 0x197202ec0f91c8d 0x18e4ac813f1a36 0x5c49c8025033d 0x2392012c00713fa)) (q (w 0x15bc38d80e31c32 0x16e427089fd13d2 0x29b42998007139e 0x5c3318025193a) (w 0x27e44fe86070026 0xe7c6984025800e 0x1a656c84e1009e 0x4411782850399)))) (q (q (q (w 0x1a44e7852b1236 0x2cbc3fc87cf13c6 0xc7c4d687990eea 0x1f044f487390a66) (w 0x15e42bd8a8b0f06 0x23b447288ef0ade 0x181c38c8a2111ce 0x1c1b9893913fa)) (q (w 0x27a46158bf88023 0x27f40088c9d0a66 0x3a946164011800e 0x4c4fe80250022) (w 0xd9a008c00712aa 0x1b2c68640038006 0x963248683002e 0x2a7409887e31195))) (q (q (w 0x2b6427085b91afe 0x15bc341837480d3 0x227c4738a8b17f2 0x126c311406b91de) (w 0x5c10686cb03e2 0x2f416540978d06 0x30b4472830515b2 0x399c4b585b90e36)) (q (w 0x1c3b389fd004a 0x16f43608748804b 0x8dc4e585791476 0x28bc07d87370d12) (w 0x27f447388e51516 0x147c4e740a7800e 0x12c013004a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107503721),(1,258939178791412112119197748763846202903336467724451886),(2,229256563482677),(3,253),(4,477902286040486009566215258268),(5,878288799226093659),(7,7932973739093930516628),(8,69822107667282635646525496),(9,1736884),(10,7646768033199679514113987288834078),(11,15704498285),(12,72544072477968894795260057),(16,8634116626737590403128),(17,284381912989070790652692477252286387857030728688844824),(18,4888632710787401025134483699621944),(19,224855228514332),(20,120),(22,1711506411899158619),(24,77380144857966264375320777),(25,124825723423320614929883209),(26,69292297102114554807080510527889457176),(29,11437801064400826097720),(31,8892393616748611903657),(32,968380035307593752),(33,105565331324985),(34,206720266608705),(35,9445818454759280345150),(36,571993284997037467774156603545),(37,1135035760232996921),(38,209469180149881),(39,1022656044618211719460466270238),(40,8892371081157080850568),(41,1711436585058967629),(42,116558635663509),(43,905329640121639065),(44,873787398487720084),(46,32946032777861764011687969),(47,229263945998389),(48,72846340934455337573286041),(49,213862192996417),(50,1040449723704828063),(51,544992185599729695),(52,15237515066323317252183),(53,933479635961890461143351935067),(54,8892398102755314991264),(55,124),(56,873797844385112213),(57,8744797139563191902377),(60,16108011625),(61,131957100380346),(62,128108541313192),(63,113945870666635719855218718),(64,7647040416582608548681606375071774),(65,8892389116447519416503),(66,37783396479483338398801944),(67,8523301084543081455669),(69,1393961290351208729333799959481298268786597916),(70,2535600808243238757456606029774876),(71,7416460412427028340857),(72,299612622815296842387612221464),(73,131953275003048),(74,737338),(75,596757225156495619326829633645),(76,71939609662749817773220023),(77,72846340961481333786484887),(78,131957033337000),(81,933479636072791643755235319933),(82,123159531028632),(83,113945723097192227163004981),(86,117661972889752),(87,465523227511552005697920345700783280603160),(89,123159665246360),(91,208922914324533),(93,7822234731155253559447),(95,141304157438144),(96,131957100380342),(97,102812726566997),(98,131405465510039),(99,596759038729728511354462388382),(100,1053968771675185248),(101,53332421386299),(102,141304157569248),(103,123159665344664),(106,117655328317531),(108,122609976328282),(109,123157786050651),(111,8892344068356080853173),(113,207264452149279),(114,7121298995898702102685),(115,7158178962800133701722),(116,563016480854868028),(117,11437373171306854801433),(118,123159665344712),(119,131957100691550),(120,77380144848956313791070377),(121,777511577262194832877031866391),(123,8781690619464139595927),(126,22971952030670855738851349),(127,4888617854601231513186226014847169),(129,16108011582),(130,67707963429699097655279797),(131,8560329699925608095927),(132,11275214953),(134,1071983718196125861),(135,596758131887785350791488250025),(137,9298154414233064259749),(139,113943656845655149616971807),(140,113945870621598074179944472),(141,8855491124145616265308),(142,68009198638809090744451225),(143,1008905833139126421),(144,886402851082067384399810641948),(148,14020088499305101828141),(151,13422698601),(152,188022327492639),(155,55312820688220437656838164),(157,123159598145631),(160,8892371085555798565017),(161,16107765865),(162,62643642205911415668169984618227269688),(163,128658297241691),(177,563016481458970727),(178,5192893613644031880424195819307160),(179,1008923977160843328),(181,1040444776573755550),(182,8486511197883554684992),(183,11476992165),(184,113945391046786203645599829),(185,206720401080441),(187,1532010),(189,72846082607973014214877320),(190,132506654990537),(192,114852565058368289567629358),(195,15385147569005946118168),(197,1135039062928752734),(198,64684541958910216168997015),(200,1135039062928752751),(204,36574175444404037969584184),(205,1878069770197835836),(207,1925178),(208,8892375605649576747166),(211,13909408034862576345152),(212,4132561623149070229532),(214,846818694613124729513980969051),(217,127005875314751),(219,999920077112557658),(221,20771641821128611901084516595915800604),(222,12215287865),(223,8560190070743362379881),(224,864783497633407033),(225,36574138591453785090646101),(227,131952670105653),(228,70124671222156655263391880),(229,1153051811567378622),(231,1040444776573755545),(232,1747465382212231196),(234,9445818463007362638025),(236,1040440377453387941),(237,58035302354555869292945544),(238,8892123369982295048344),(239,127007083389097),(240,1058464123825193155),(241,208922913775708),(242,933436109466791556608644530222),(246,8892344059559652171929),(248,8892389116999288594608),(250,16040771675),(251,102266796122219),(252,8486470648442867982489),(254,206723622436985),(257,9445746381770603233439),(258,29017651170518961222033452),(260,594269556464596983270958432409),(261,126941823182455337808035892),(262,72846488553457669969150128),(264,4746658321255195987923600290365594),(265,633898146676441610717519790248),(267,130303403532450),(270,7584178238),(271,37783396443447942565027896),(273,869297544567791779),(274,60149757574452521456090038366347034652),(279,84629271813875194875027476),(280,4612037340983993016379),(281,963870936913961112),(282,1080981565830078559),(284,1040453574143320214),(285,118209782341785),(288,15435964521),(290,7121298999746992791703),(292,206716307038281),(294,114852565058361691357011998),(295,1396215944002863142),(300,554659404400850506356599685272),(301,15033286747),(304,1925210),(305,70126220901794429275603113),(306,113813212455002),(307,122609976598618),(312,9298240000219847557223),(313,129206509461594),(316,60149798141751235689260992635097923612),(321,1040449723704877209),(327,108203325449516938120609833),(332,123709890863194),(333,4868308207290748100607620332347448),(337,123709890469978),(338,51509674117993261778587186935177207833),(340,1612345848116142118),(343,12818718827),(345,227054990303311),(346,105565330874459),(349,105563317805113),(352,3657474676341456046747356415732113597788307480),(353,4612231012810131701805),(354,123710025162842),(356,106115422920852),(358,1080994767956271209),(359,123153691680859),(362,123710025097306),(363,68623484573631200623280618130997714967),(366,8671010164367865340073),(368,36573585130563335688249400),(374,14021110831814080569376),(376,123710024704090),(378,104575551798932478733279283),(379,117661971996755),(380,20771276762517267408911152312297668661),(381,126941823182454238229299252),(382,112713566543962),(388,121510330736730),(389,113813078171738),(392,873787398823305306),(396,138554170097755),(401,1085494517279678630),(403,633898146196709162964288463017),(405,7121289991997982236825),(406,102816485318825),(407,869297544702107805),(412,13909408034862844608536),(414,1080973873006977129),(415,8855491120851175522400),(418,77380144799410671515336794),(420,5977456734395329339483),(421,131954281758827),(423,8892407130847639511201),(427,123709890592858),(431,1040449725248553143),(432,4612172461069321281586),(437,9445660813378018828464),(439,532378599830483381166217027733),(445,8389501018),(447,13909880982650962378843),(449,1765473182846533687),(454,7859186777094219964565),(455,633898146565729628224763633754),(456,596759038692803501859083378849),(457,4612231016111619711035),(459,1040448625468580035),(470,123159664353342),(471,103371422682222767865815113),(472,14021056788617881100317),(473,1085496718383702182),(475,36573363733614999734820889),(476,123159664509019),(477,1080981565830029374),(478,14965760055),(482,77380144857966262831554733),(484,102260420386847),(486,131956831895734),(487,1013432525530710106),(492,117110606307485),(495,6912958543),(504,8892402623947866644649),(516,7527140876318724554900),(519,1085491219281576092),(520,1085494517615108254),(532,1040449724912951465),(533,1414232549790023706),(555,1531994),(566,954865387798429759),(589,1008921229187940551),(593,563016480049299512),(622,31132976175410885589000222),(638,4612231007314721079352),(651,1071984270166769703),(710,206724293787769),(716,127558852468899),(728,37783396479476191170330648),(747,6308716599),(759,77379554490089513994952863),(775,92367097372725),(782,7895963121615360155688),(783,1040444776573755561),(813,8634085149369223168093),(820,72846303896837706816471203),(826,15385080012813586153546),(830,7583834159),(836,1711436585058607149),(846,886434589627569891270956990502),(849,138554573168874),(852,138554371817629),(871,132507192090782),(873,963870383198134326),(875,1058472919313989790),(883,105565331071033),(890,9298167936026592124982),(894,8265096208206829166646),(902,11438021766069455618103),(912,1071984270166909123),(929,6912745519),(938,213862192758814),(954,216059135492124),(958,224855362748446),(959,229256563753020),(962,188574365188152),(963,3547457),(964,4612231001816760426552),(967,873797844385079445),(974,213860246470686),(976,217708537167902),(979,29017724957496355705962526),(980,36574175502958530512158776),(992,3514649),(995,3219739),(1001,3318049),(1002,227055728476210),(1009,770095),(1014,3219755),(1036,3383611),(1037,3416379),(1042,22971952030670855738851356),(1043,309507981736482249234144673822),(1046,23576414949485369715179550),(1052,3383643),(1054,14295834648),(1059,3252551),(1064,3481929),(1067,3219787),(1068,1396148323836420118),(1076,70126220861258183398899848),(1077,3449173),(1082,117110606307481),(1086,3416411),(1087,229254751731762),(1089,9298113881829974696000),(1102,113945280370823711748218962),(1103,3514721),(1104,99517077930132),(1107,93694961127440391994794022),(1108,1040449173949014168),(1112,3481959),(1115,23576414872910430543773720),(1116,3383659),(1117,3416427),(1119,1531274456948449348),(1124,968380585264734377),(1125,33854018603831621241389086),(1126,968380584794800279),(1129,3481969),(1136,105565600006238),(1140,4464548965585208746009),(1141,1080992565643952187),(1146,14020390289410685100117),(1148,207266331328572),(1154,4612172461069388365874),(1163,8892344059559786389657),(1196,6107439135),(1206,1035930181091246174),(1235,1878057675569782834),(1266,1612345848116297807),(1284,9298240000219713241181),(1286,113812339941562),(1288,123159665131702),(1291,8892344065607301841077),(1293,1693419987928932408),(1296,4612231013362907709496),(1297,215509513912350),(1300,72846488539946320928448670),(1302,7382458423),(1303,3383607),(1304,3088695),(1307,64987621986560912378994857),(1309,2878034374362090684444),(1317,132507192058014),(1321,112163139592373),(1322,3383655),(1323,118210252169375),(1329,114856217869528184902123612),(1334,1085496718316462281),(1336,3416405),(1339,563016480049340469),(1343,27918278712),(1344,1396146674501828655),(1348,6510305342),(1349,3416445),(1350,3121529),(1352,1040453574143271062),(1361,647230),(1363,3449209),(1365,7584145470),(1370,58488567355920094439897386552446386200),(1371,193520556695584),(1375,113262516822174),(1378,6510272574),(1380,106115422937238),(1384,954862637811957911),(1385,8892199942722308874400),(1386,106115422920868),(1388,3383639),(1390,3449175),(1398,53332152901687),(1399,116556621914203),(1402,1085495069049020623),(1405,27918278760),(1407,9445818439365111021737),(1416,968387181864665239),(1430,9445746396615687798879),(1431,213310356422684),(1432,7583703087),(1434,7343049350197241128486661276581930),(1437,1085496718316200105),(1444,7382769751),(1448,479136183784248833237107495046275626401817),(1449,959378883769442473),(1451,7584178270),(1456,12617996332616565317657),(1458,3088727),(1467,4612231007314452848705),(1472,7584145502),(1476,12617996334815924117529),(1477,6912696367),(1479,36573843403010711197589529),(1481,106389346379243693456040007),(1483,7382507579),(1485,4464580490782197825604),(1487,1071984270166532259),(1496,215509514051643),(1498,563009333156814868),(1503,633898146676441619514552549552),(1504,8633941019887496151101),(1505,106115154305177),(1508,1004408282839204014),(1512,5838921759),(1513,1891580569482674205),(1514,4464575988282216226838),(1517,819747501359702073),(1520,127006345191593),(1521,1711471770639016027),(1522,72846562326919315621159088),(1524,1008923978503028819),(1528,123156108107928),(1529,7382769755),(1530,7181492318),(1532,1711436585126076507),(1537,9445818464106941358256),(1539,114859537981652103437107245),(1545,6510043167),(1546,6510010399),(1550,1711436584387518493),(1552,132507057873052),(1557,25569468472),(1558,563016481123041336),(1564,12617996332615760011289),(1565,117110941851805),(1567,58830785093723),(1568,7584096335),(1571,1008923970718392411),(1573,12886425663),(1578,7583785007),(1579,98967321780281),(1580,8892371098751414689994),(1581,111225344864161332294426697),(1582,113262651236535),(1595,2878034383708946268188),(1597,15100747862),(1601,1711436585461260333),(1606,118210252169369),(1607,50033618067515),(1609,8523364145388058042551),(1611,9445818439364641153184),(1614,109962438058089),(1615,72846562344937562891100349),(1619,6308765755),(1625,1085496718383702214),(1626,1711436585461309485),(1628,7181156399),(1631,123159530414173),(1632,8892344059559652229273),(1638,13909408017268712341533),(1640,1711436584052023325),(1641,105565196853305),(1646,16108044399),(1647,1008923976758190138),(1648,1711436584387567645),(1649,193520556802127),(1651,1711436585461620813),(1659,1697925786579460155),(1661,1711436585461522509),(1669,216059739791394),(1670,72846562344937564031951017),(1673,70126220865768382243831944),(1674,1396146674501828639),(1677,213862461562910),(1678,6912925775),(1679,873798943896707223),(1683,1540292101295194191),(1684,3542180233401858375710),(1688,6107619390),(1694,4132561623149539852316),(1695,1531292598890307604),(1696,1711436583985127484),(1698,55834228730646468823211289026794692633),(1711,188022595969046),(1712,7181492286),(1713,1540284404982276166),(1719,1040437629345521833),(1727,7382720599),(1731,309521583406484639259858272312),(1735,132506654728361),(1736,106115154436265),(1748,11806407135271785529389),(1753,113262651236539),(1754,1711436585125814331),(1762,1564782),(1763,1958079),(1766,837759151493054619),(1768,1540287703517159497),(1771,94569275646117),(1774,1711436585126076501),(1777,918840439003750556),(1780,117110136406169),(1781,6913007695),(1785,4612231013362437890104),(1787,118209782268057),(1788,62129588412503),(1789,1585335794821455952),(1790,12617949205),(1792,1396148323836420134),(1794,4612231011163078885432),(1801,102265051635863),(1802,1008923977161588846),(1806,1071984270166646959),(1809,873787398823288983),(1815,1711436585126027349),(1816,963877533245440151),(1818,8892344068356080902325),(1829,126455112474729),(1830,4132548110150694977566),(1831,7896071247043240837177),(1832,7584047183),(1834,127005875314838),(1841,69823657405488098287272086),(1842,127558852468905),(1843,132506654793897),(1844,1071983719337189542),(1846,990909029164458135),(1848,954868686601961556),(1851,8560212598639050645640),(1852,8892371081156141301896),(1856,72846488535439421625344175),(1857,1053968769125048378),(1862,15034138719),(1863,15705358435),(1866,1035951073959657567),(1867,1135030265761988703),(1870,15705358447),(1872,13208922725547043782760),(1873,1826878),(1874,105565196886077),(1875,113262651170966),(1881,102265185853589),(1884,15705358527),(1886,1080990369440251966),(1887,15704318014),(1889,131957100331190),(1890,138554573144173),(1893,1135019818925662394),(1896,959373385405841557),(1897,1711499815500619836),(1899,8892344059559652171936),(1903,954852741670437013),(1905,963883583378350277),(1906,100065759666233),(1908,106663500767381),(1912,113812272791734),(1913,15034138686),(1914,15034138815),(1915,1711473424000327772),(1917,873803341943267476),(1925,131957100691518),(1926,105565600006207),(1931,8892344059559652171933),(1934,114857250887196314448920600),(1935,1080992565913108574),(1936,1826926),(1942,12483739758),(1944,8265105231898758324310),(1949,1080963973644009531),(1952,9298167936026860560442),(1957,111225787599531549674766384),(1958,14020534418896909189245),(1960,114855848934646710711058518),(1961,8265105220907736416314),(1962,128658296979515),(1970,959372836052836505),(1975,12215287859),(1976,7822239208911122407465),(1977,1711473424000327788),(1980,1711491017931202620),(1982,12886392926),(1994,1053968770869878868),(1997,9445818460807668277424),(2014,102816619552937),(2023,13355938164705535516714),(2024,8892389100502520152220),(2025,127558852665547),(2027,1540354232226054214),(2035,1040445327000658083),(2043,4888650045273936068615042003173552),(2044,7121298999746992791705),(2046,100063678767145),(2048,1693459025222631545),(2049,1697989016618508348),(2051,109959283810407),(2052,1080990367828877417),(2055,1693479915003781176),(2059,13909853954454651879549),(2060,126457259958377),(2062,114855775120615281863065665),(2066,67707668182699878059548776),(2067,105564391546937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a42d5806b0e35 0x19244fe825f004a 0x96003801113f2 0x2a2c05b8b3b1ef9) (w 0x273c2dc871b11ce 0x2ae009851f13f2 0x2ac4f4856f14ed 0x444fe80251332)) (q (w 0x252008c00712aa 0x1c6c012c8e7000a 0x4400389fd12aa 0x2ae2dc8b888023) (w 0x209a05bc5330025 0x316c7a585bf1662 0x3b4c0538b57043a 0x1b744fb8ec519ba))) (q (q (w 0x23b446988e71516 0x15e451040a7800e 0x1cb405340b98d1e 0x1bc00289ad1306) (w 0x2dc0a1871911ce 0x29e00886dd12aa 0x16ac27080031ac5 0x33dc43e8ad91512)) (q (w 0x1ae438d88e711ca 0x14844e783b90d76 0x15bc2d58199135a 0x4c053806f13d2) (w 0x252001c0110c0e 0x4436e8955038e 0x81476940958006 0x239c22f8a8b1906)))) (q (q (q (w 0x3b1438c8a210f52 0x3b0a053c0070dba 0x29c097845703be 0x2542ee86dd19ba) (w 0x2554008800300de 0x1c6204ac01309d6 0x1bc4aa8025804a 0xc1308094814f)) (q (w 0x160c3ba8382812b 0xb3439b8c8312d6 0x1aac36f8a8b17a6 0x1c6c5a488e7154e) (w 0x4bc290813b139e 0x1bc04a89e9004a 0x1b744aa80130006 0x11846fd40038022))) (q (q (w 0x2fe40948c3f1a7a 0x2a2c44f8c1d014e 0x255438c88e711de 0x27f436e800313ea) (w 0x89451d4011800e 0x1d2c02986890b6a 0x27dc0f180170e92 0x2a2c60e88bb1d3a)) (q (w 0x27f44fa8deb11ce 0x25541308053800e 0x25600189e90e36 0x1c6c04a85ab00d5) (w 0x443168e4b04be 0x1c4f489fd0006 0x14c170819e8023 0xc4aa804514ee))))) (q (q (q (q (w 0x44752899913d2 0xbe2022c00713fa 0x1142d5856f0196 0x13ac4f480111332) (w 0xc4fa89550026 0x27f2008c00713fa 0x401a012c007004a 0x4c01280458a66)) (q (w 0x4400189f512aa 0x239c2aa8674804b 0x14e38c87491442 0x1ae008851f0025) (w 0xdcc14e81311059 0x5443f4095939e 0x2544b58f6f17a2 0x37444d680a31272))) (q (q (w 0x1b143638ad91a62 0x27d438c874911ca 0x13842dc80110006 0x14012806b139e) (w 0x239c00389fd12aa 0x27d400980450e32 0x1ac0a380110006 0x2552008c003004a)) (q (w 0x29fc00389fd00be 0x260c0a38456802b 0x1ac00a8e9d172e 0x4600180111332) (w 0x5da00ac0070059 0x239c002898302c6 0x27d400889f91436 0x1c4fe89550006)))) (q (q (q (w 0x46003898c8007 0x1a8a012c0071285 0x1c4ec402d800e 0x17e00389b6808b) (w 0x268a035c0071409 0x1c4ba4095800e 0x29e00380be8147 0x282a05bc0070199)) (q (w 0x1c35440bd800e 0x3360038eca817f 0x3d0206bc0071d89 0x1c50440dd800e) (w 0x3d60038e9681c3 0x1bd207cc0071e39 0x1c44140fb800e 0x44600381908217))) (q (q (w 0x12a089c0070225 0x1c138404b800e 0x496003818a8247 0xa2003c0070631) (w 0x16fc3a641278006 0x4b60b6899c8253 0x1ac07a8bf50179 0x2a243f181e4817b)) (q (w 0x3582097c5ab0ade 0x69c4be413b98ee 0x82a008c97b0022 0x38c67188cb00fe) (w 0x2a9c2d587490fc6 0x1fe2b788ef113e 0x74459785790e6d 0xd1462e83a081c7)))))) (q (q (q (q (q (w 0x18d4497413f8ece 0x2e2c69441478c6e 0x92208bc347022e 0x25f44bc8dd116ca) (w 0x1e146e8414b930a 0x2e2c090414d8c6a 0x381447683171162 0x1dfa090c7191442)) (q (w 0x34c468e88e70462 0x53e2ba87890e36 0x25f20aec36914ad 0x57e3698d7f145a) (w 0x246a0b0c56f1379 0x4c292812705be 0x3174464416992aa 0xa20b6c3f507f2))) (q (q (w 0x19c048416982d2 0x25f466f897900cf 0x4bc1d789aa8123 0xdcc14e809108ae) (w 0x5de38b88e515b2 0x27444d7803308ad 0x1b740028177130a 0x198c38b88e511ce)) (q (w 0x1ac033805e82ef 0x3a82022c0f5008a 0xb7c14e804502ee 0x406438b88ed1162) (w 0x334c0de8013107a 0x255409382df02d2 0x14dc009405f8052 0x17c09382df1236)))) (q (q (q (w 0x315a009c02912aa 0x49c00981bd1cce 0xd543a640138052 0x4c4fc405f8b86) (w 0x1ba40ff873881eb 0x1457d41278d22 0x3d431780059306 0x6f20bbc45702d3)) (q (w 0x5a406a80030082 0x3d400182df02ee 0x10603789f512aa 0x2e672880b91475) (w 0x31045118ce70ee9 0x25940d3896281ab 0x1cdc2ba89bc81eb 0xec4046416997f2))) (q (q (w 0x2484055897082ef 0x7bc079417993aa 0x4a61aa812881e7 0x35bc00981430009) (w 0x6f402080870c1e 0xa403789550006 0x146698002800b 0x1613d80038052)) (q (w 0x4ea009c2cf1c09 0x27dc18b831513ca 0x5c747873913ea 0x2a2c5a9845304c2) (w 0x260c4cc80418006 0x78462e8a36810f 0x60e0018b5307a2 0xe340c180170029))))) (q (q (q (q (w 0x4c18282951332 0x23b44588a8b010e 0x148480c871911ce 0x4c13040158006) (w 0x260c6da830d002e 0x1c644738a8b002a 0x261a00ac5212032 0x2614495828f04c2)) (q (w 0x27942c1813a8307 0x27a44fb8317062a 0x3a3c0f1873913ea 0x392c5458261002e) (w 0xc0fc8de88277 0x60e09d81828317 0xbea097c12f1301 0x144f4818f8ade))) (q (q (w 0x22c455381830323 0x5480788e711da 0x14141a381448327 0x2a2c6da8467061a) (w 0x239c0c58983043e 0x64c00a8e4b201e 0x64c4c1830d0026 0x4e03780151c96)) (q (w 0x301c3e387ed01e5 0x21641a88a23032a 0x37ac609826f1c02 0x27d44f4896b1716) (w 0x2394517881b1516 0x3d54331871911ce 0x148480c40158026 0x260c06d801501e7)))) (q (q (q (w 0x3d52009c06f0026 0x147c009401584c2 0xd44d382a48027 0x3cb413783511c02) (w 0xd609483df12d6 0x12b200ac0151305 0x70c13040db84e6 0x26fc65f812103c6)) (q (w 0x2a2c36e89f513d2 0x4c4c1871911ce 0x27d41c989f88243 0x4864c1812113d2) (w 0x147405486cf018d 0x37cc0f180d90d06 0x27a44df8cbf0322 0x406403c862d0026))) (q (q (w 0x1c6c4738a8b154e 0x1e480c825f02da 0x31e1b98d910242 0x31c090d0170e35) (w 0x16ac13040c78026 0x27a465f820b03c6 0x2a2c553801306e6 0x14063900f11ce)) (q (w 0x403c4738a8b1e9a 0x31e0378013018e 0x1a0c00b86cf0e0d 0x37c3b38203028b) (w 0x149c80c418b8006 0x6561308ebe8327 0x1ce424085870462 0x62c01e8a211c5e))))))) (q (q (q (q (q (q (w 0x2a2c3b3825f0406 0x65e6c8871911ce 0xadc3d381890551 0x2aac5c0834306aa) (w 0x65c0ccc9f919ee 0x23b445885dd0a0a 0x28ea0cbc7191716 0xc5c18a84f108ca)) (q (w 0xf7c26d81290aea 0x6764fa837b1a82 0x219411784ef1a89 0x17e401389ad027a) (w 0x16241628527062a 0x38bc39c85690b0e 0x37c48d819d1442 0x177436e852b0ece))) (q (q (w 0x21444738a8b14e2 0x2e2c47787c111da 0x27d40cb89390e32 0x22c45c581990006) (w 0x260c4df871911da 0x4c282819313ea 0xdea013c0c70bba 0xc342518c2d0aea)) (q (w 0x9c4cc8983137e 0x1e9a013c06f0026 0x137416b40c79a2a 0x216435e873b0046) (w 0xe4c6f5826f1c02 0x26fc65f8b8b182a 0x27a44c1896b1e5a 0x2a2c517889f13ea)))) (q (q (q (w 0x1c6c47388e511de 0x141b980270026 0x350407e8d3e8047 0x17bc0a240fd800a) (w 0x5c12f817b071e 0x31a0a2c0030ece 0x28bc2eb8a811546 0xd4063c35104de)) (q (w 0x1c6c47388e5145e 0x17744fa898312d6 0x8e01385050046 0xd64cc8d871ef9) (w 0x1c6c473819b022d 0x26fc186826f006a 0x27d44cc898312d6 0x141403780231e1a))) (q (q (w 0x5da009c0270026 0x8e4e689bd17d2 0x3a72013c58919a1 0x273c4f48b4904c2) (w 0xc5c2c540358026 0x285c510873908a6 0xc2ee84eb06f6 0x5de1a18194822f)) (q (w 0x58c0cac26113ed 0x45c299901882c7 0x222c0bb816313f2 0x2e2c68e805f0efa) (w 0xd438d88e71516 0x4c4e7898313ea 0x1c6c553820a806b 0x273c2dc89e90ade))))) (q (q (q (q (w 0x5344d68533000a 0x273c4fa8373006a 0xb0c0ca40358026 0x2a2c0138b8b011a) (w 0x1c6c0a784d911ce 0x260c4e78035137e 0x25b2009c01313ea 0x28c407540279d2a)) (q (w 0x4c03740358e36 0x3ae1a38ccc8027 0x35846d484671a79 0x2a2c3c38ef71b6a) (w 0x266447388f101d6 0x2aac38d8c4b1306 0x1bc00989f51896 0x3ae002818e8027))) (q (q (w 0x24ea08bccf712e1 0x51e0a389af0c82 0xa8c50b834518b9 0xc3b3802b02ae) (w 0xb546e681b68057 0xc5c39e40398072 0x239c5458168829b 0x28846da810a829f)) (q (w 0x5de042891282c7 0x3e648c856f01f1 0x27120c7c2cf1ded 0x400c38c4195810a) (w 0x6660c389c4832f 0x66e0c2820f04b1 0x1664732829302fa 0x5f600181410c8e)))) (q (q (q (w 0x1a0c00b86cb193d 0xc145298c2d099a 0x676001864702fa 0x1aac1ee8517114d) (w 0x25f43a48b611872 0x67e4868cdf12ba 0x24644858aed1229 0x4c0ce896a834f)) (q (w 0x67c0d389cf006a 0x1c6c4728a2f15b2 0x191c0ce808f0a42 0x244a0cec0030026) (w 0x3a9a0d8c9191bba 0x5a405d823904ce 0x5045368429002e 0x33c00186470b32))) (q (q (w 0x1c6c4738a8b0282 0x6c40448080837b 0x5c06e86fd10b2 0x239c545801303c6) (w 0x29b438d88e5145e 0x67400981bd011e 0x3d44b440818006 0x1c6c4e780350113)) (q (w 0x2b64040819f034e 0x23c38d88e5145e 0x191c1b9819d037a 0x2282040c0030026) (w 0x108c10940dd8b32 0x1b2c59d8cb31c3a 0x1b045a840f58c8e 0x59c70a85830fc6)))))) (q (q (q (q (q (w 0x260c6da8315132e 0x5c39c8bc10202 0x14ec48d80f51dee 0x239c4778a8b113e) (w 0x1b7420585210e36 0x3d604080a70026 0x3d4090c0810241 0x59c1bd8db481eb)) (q (w 0x239c54588e1075a 0x14847a98f0d0e36 0x206090808101ea 0x75207ac14f0e35) (w 0x2ec1498ea7042e 0xc32385990282 0x20c00b8c2d060a 0x4c3b381df0a66))) (q (q (w 0xef44b140838102 0x15a42ba816512f6 0x1a0c610873702ae 0x14cc36582610062) (w 0x3b5a018c5270ece 0x592090c3f1069e 0x5963b3815305e2 0xbc01e847b1a25)) (q (w 0x2f9405f825704ba 0x59e3238a4b1452 0x270c5978d1b02bd 0x4540b285750af2) (w 0x6c4c1831502ce 0x15a408083050242 0x149c00b81e3185a 0x1c6c4738a8b0062)))) (q (q (q (w 0x204041808f0a66 0xc8a00dc0030026 0x7a413c40318356 0x13640dd87e30d86) (w 0xc544c9899100be 0x22ec54589831b6a 0x30b4080871b11ce 0x25ec64789b88107)) (q (w 0x20208ac10b0aea 0x4547a841678a66 0x2394545826100d2 0x198c536871b11ce) (w 0x6c00986dd0c0e 0x149c041419d82ce 0x20600d81670102 0x20408585752039))) (q (q (w 0x239c5e08a8b1dee 0x67400b871b185a 0x65a00dc1670036 0xc141988dd70dae) (w 0x15c43a8de90002 0xc0e783fb1786 0x20e67b89828103 0x1c6c47382610332)) (q (w 0x8a0b3c0b10036 0x3cc432d8c551bf2 0xc542a0802381c2 0x239c5388a8b1306) (w 0x5c38c81971442 0x6c04080570002 0xc04780130a5e 0x260c67b89c481c3))))) (q (q (q (q (w 0x3820cec5750333 0x4c047808102ce 0x27ba040c0030036 0x2a9c0978cf701d6) (w 0x438c82610a66 0x77c14e801b06e6 0x20c14d40e18026 0x4c30381910a4e)) (q (w 0x6c38d8aa70cc6 0x4be1b980e104c2 0x4bc29985211421 0x2574055897c82cf) (w 0x5e40cfccf7121a 0x260467b89ee834f 0x45a0d8caa701d6 0x28bc00989830e1a))) (q (q (w 0x4c1fe811791ca 0x20c38d41bb8036 0x239456c819e837b 0x6ec0de829a833f) (w 0x4bc13081670e36 0x6c00986070cc6 0x1314184847e825f 0x187c5a9826507a6)) (q (w 0xc2c0cd41678006 0xc141cb82930a66 0x445081971da2 0x6c29088a902ce) (w 0xc09780130102 0x274c01a896e82cf 0x260c4fc81f7123e 0x20400d81670a42)))) (q (q (q (w 0xd60978007025e 0x149c040ccbf03c5 0x274c045893c82cf 0xbbc13c408b9386) (w 0x22c3578b57043a 0x40438d88e71176 0x8c2ee89f9062a 0x77c0008983062a)) (q (w 0x102c00b81e31da6 0x239c545816714e2 0x6c09780350e36 0x6c76140238026) (w 0x78a011c12f0046 0x2a2c01181990aea 0x4bc01a871b11ce 0x93c4c140238036))) (q (q (w 0x6c130802c806b 0x3840cc408b8046 0x438c8a210aea 0xb4045868303be) (w 0xb6009801b0046 0x239456c8521034d 0x4c03980010e32 0x23c04580230036)) (q (w 0x1cda016c003005a 0x1c6c4738a8b033a 0x8c341801b005a 0xd2c5e040238116) (w 0x77c0008261032e 0xb600d80230026 0x20c045c06913a9 0x1c6447280e18c0e)))))))) (q (q (q (q (q (q (q (w 0x198c00d81df0002 0x1c009802d0a42 0x149c08a412f805a 0x239c5458ef7031e) (w 0x4c0ef80010e32 0xb4097801b0046 0x40040cf83ba805b 0x8c0168f0d0036)) (q (w 0x4be13085210a76 0xff413081170e35 0xb6009802d0036 0x98208bca8b1ee5) (w 0x2a2c08acef7022a 0x4bc016871b11ce 0x6c03d402d8046 0x393200dc02d0046))) (q (q (w 0x9bc1a88a811a2a 0x3bea016c96b0047 0x37dc0d78abf0f1e 0x25c203dc003191a) (w 0x7c4269412f8046 0x97c28f8af5041a 0x2a9c0c841678c92 0x147c0cfc7190337)) (q (w 0x69e00d8c9d06e6 0x181c4b480231301 0x1c644728a2f0026 0x6c0b381a68377) (w 0xf620b3c2610026 0x69e34b8c2114a6 0x3fda0b3c00302ce 0x97c57a8d0d03e2)))) (q (q (q (w 0x5820dec6cb0c92 0x3f9c01e41618aea 0x5bc0c2868100ca 0x2b441c282b880cb) (w 0x1c1c74080650526 0x1d9c06f852b078a 0x1b2c1b98261033e 0x4c0de8c9d02ce)) (q (w 0x258a032c0030036 0x4c303897b0046 0x1b74303802c830b 0x260c38c88e5145e) (w 0x6f464e80650cc6 0x682016c0130036 0x285c1d183650df2 0x32740cf876702ae))) (q (q (w 0xdcc130801b1676 0x1a5c5298c210026 0x3a032c003005a 0x2e7c390803d00e2) (w 0x1b2c3248d8f15ea 0x612007c0031842 0x28844728575145e 0x1940078c9d0e32)) (q (w 0x6c0b3802d0d06 0x4c36e82610cc6 0xc324810e801f 0x1960118964805b) (w 0x7c4382849b1965 0x1b2c324825f1a1a 0x269401989b880e3 0x55e03489ce821f))))) (q (q (q (q (w 0x1c464e871d11ca 0x984331801b0c0e 0x59e00780130dba 0x3d20cfc003034e) (w 0x38bc08741a19e2e 0x1c7447388e51516 0x294c0cf81a1193a 0x59c34186971842)) (q (w 0x4c30386dd001e 0xc13086630036 0x260c67b812e801f 0x98433180130c0e) (w 0x50c38c88e5145e 0x4c16e810f8036 0x1b54390412f801e 0x50c041871882cf))) (q (q (w 0x59c46640838036 0x166408382b906be 0x6c097809d021e 0x382083c013001e) (w 0x1c6447282610cc6 0x6c08381430026 0x16ac5c7400f801e 0x3864bb89810ade)) (q (w 0xb3c531821f00fd 0x4c30380f901c2 0x239c54586dd04c2 0x3c00d8c9d0e32) (w 0x4c59d80490a3e 0xa5a024c003001e 0x29c5df8ed103a6 0x2bd41d98b9f0e42)))) (q (q (q (w 0xc36586490a3e 0x198c54481ba814f 0x327428f8f0d0dba 0x98400d8049014e) (w 0x612024c013001e 0x23945458a2f11ea 0x198c59d871b11ce 0x4c00786dd04c2)) (q (w 0x88446540a78092 0xd1c653837d092a 0x15d408587351ce2 0x4c3038ef70252) (w 0x23c43c386dd0cc6 0x2a2c024898302c6 0x29c64e871911ce 0x126130800f0036))) (q (q (w 0x28bc698806512f9 0x1c6a032c0130c0e 0x2cec786806511ca 0x19636e86630026) (w 0x198c009860702ad 0x327438c88e50dba 0x6c130804900ca 0xcc4ea4049801e)) (q (w 0x66428f80831366 0x3c0c78ef70aea 0x181c331826111ca 0x50c38c88e71516) (w 0x3e00980490036 0x1c6c4728a2f0069 0x4c0288e790312 0x24f2019c01b003a)))))) (q (q (q (q (q (w 0xd64d8891f026e 0x26b449c81371235 0xa4c14a817500b6 0x8c4b740498006) (w 0x1b0c2c18a3a8047 0x3cb40638c150d82 0x4c303802312d6 0x1c644728a2f0202)) (q (w 0xca011c315001e 0x5c39c830510ea 0xce6158003001e 0x12600188750091) (w 0x8a032c8750005 0x3c00b8a210076 0xc1402480650077 0x23945178c2d1306))) (q (q (w 0x327400780170e3a 0xce36e80330036 0xcc003c00f000d 0x5c65f8a208067) (w 0x29e77888688107 0x3b5c57f801d02a6 0x32fc3b380c783da 0x239c1828a8b03c6)) (q (w 0x6c131871b185a 0x1924019800f002e 0x29a070c25f0026 0x7b40b28aff003a) (w 0x78c2b48cbf0ece 0x239c1828a8b1cca 0x6c070871b185a 0x1924019800f002e)))) (q (q (q (w 0xc1461640a78026 0x4c324801b018e 0x18400e40c78ece 0x3d406380510c3e) (w 0x4c324825f014e 0xcc00780170036 0x186649809880a3 0xd7c50b826518b1)) (q (w 0x17e40a98a4b00c2 0xc162876701be 0x2a2c011873880c3 0x3c00b871911ce) (w 0x15a436e8cbf00c2 0x32744c185050042 0x6c007803300a2 0xcc0108aef0026))) (q (q (w 0x5aa011c00f0026 0x37c07f82f105aa 0x1d420740618006 0x4d417880d101fe) (w 0x9741a2839d007a 0x1d9c660815904ae 0x18401d80758006 0x15a400f86dd197e)) (q (w 0x239451780130042 0x260c00b8739060a 0x327438c88e71516 0x6c011800f00a2) (w 0x13c59740618066 0x15e409489a51372 0xc5401180610aea 0x2a2c4c18739062e))))) (q (q (q (q (w 0x8438c88e711ca 0x4c3038051193a 0x1b7400780170036 0xc3461640218066) (w 0x3c00b89831332 0xc6c07140218042 0x5c08b402380c6 0x2d4c0bf836e8067)) (q (w 0x395430f8293052a 0xc140098ec30006 0x3c00d8143032e 0x31540c0404f8042) (w 0x12401d88eb067e 0x28bc0cb8305009e 0x239c545898311ca 0x6c0a185250e32))) (q (q (w 0xee28f800f0042 0x3c7c1a18be10091 0x273c4f485af158a 0x3c0cb83050026) (w 0xec010801b0286 0x13e5a980028077 0x114c02780491d85 0x288401d85dd040a)) (q (w 0x260c18a8017060a 0x3c00d8143032e 0x1e00384eb0042 0x33743a581b31d85) (w 0x6dc75982948077 0x73c5e18fd305aa 0xabc01a40518006 0x2ec02d81750572)))) (q (q (q (w 0x14400182950526 0x2744fc8ec30b32 0x15a418280130076 0x2040cb80171442) (w 0x50c38c88e71516 0x8400780070036 0x288438c8007033a 0x5c010801b0286)) (q (w 0x1c644738033001e 0x3c00d80210286 0x3e2bd814c800f 0x2e2009c4d90119) (w 0x31dc3aa401b92b2 0x22740b84021965e 0x136c2d5856b0e36 0x1e003806e806b))) (q (q (w 0x39a400e81db1199 0xc0d58e550506 0x18636680da80a3 0x160c18a8c130041) (w 0x33840f187390cb6 0x3b7c7744021802e 0x2fc238830b0812 0x18412f8705095a)) (q (w 0x342c3ea408d8006 0x270459a82f303d6 0x211c1f6861913fe 0x1e8442b83a50312) (w 0xd4c5d888c9056e 0x1414609874b0686 0x27a474788b914aa 0x6dc02a82948133))))))) (q (q (q (q (q (q (w 0x78c39c8569060a 0x1aac252809911ee 0x13240308017011a 0x1474054803d0902) (w 0x102c6c8852101b2 0xc297816d0caa 0x179409e806c80c3 0x227c54485ab0686)) (q (w 0x30845fc83331202 0x1c12036c0030d06 0x3a9a046c4c90d9a 0x1b404640999622) (w 0xbd41b08f9480db 0x20e45448bf30b56 0x3a3c00b81e311ee 0x14840b089e900da))) (q (q (w 0x26412f865500c2 0x8434e40619b22 0x14741ee82611d1e 0x12046fb80a10312) (w 0x1b66c880d90132 0x2a2c1b98087014a 0x1c5c47688b111ce 0x6444c180612032)) (q (w 0x18480c8717154e 0x82030c98306e6 0x22c409d402184c2 0x260c0fe88e711da) (w 0x66c38b408780c2 0x2a244de408d9c96 0x1840468086814f 0x5600a806186e6)))) (q (q (q (w 0x21e08c85d701f5 0x25aa010c5b30041 0x11b405340a985a6 0x5480c80850a4a) (w 0x1c77280b1011e 0x5600180610dba 0x18649b82d112d1 0xc14053c37b0e71)) (q (w 0x27d205cc00310ea 0x52455b879d1716 0x2e40088c1319c2 0x239c4778a8b113e) (w 0x205440b87170fa6 0x2c402b82e92032 0x6e414e8373000e 0xf2008c003000a))) (q (q (w 0xfcc7538c5d048a 0xe3417e8d91077e 0x2d4c18483d30a06 0xbf41df40b98006) (w 0x77421381a31da2 0x140c05c82910392 0xc2412f865507a6 0x2cc05cc00316a6)) (q (w 0x27a400a8011019e 0x22c41b981828167 0x1c5c05fc8e711da 0x24e2059c0b31c96) (w 0x1c5a063c91b05ce 0xc02b901906fe 0x34655380ea819f 0x308438286ab0771))))) (q (q (q (q (w 0xbd41d640d984be 0x2fcc47b8e831072 0x3a3c00b81e3120a 0x406427084cd01b2) (w 0x34438b89cf0c5a 0x2cc1b985ab0ade 0xc5a98c3b002a 0x2d469f89be81b3)) (q (w 0x246c4358add1abe 0x15bc06c820b139e 0xdcc00389e90b56 0x1400a80b3019e) (w 0x2361b980b3011a 0x25e43a682a117a9 0x1c66f897d0122 0x9bc1a88c068123))) (q (q (w 0x205417682e9156a 0x2e2c609879d116e 0x2c4047809119c2 0x206c5458373000e) (w 0x37ac477889f11ce 0x9e0018005004e 0x27a2048cee5000d 0x23c80c8717004e)) (q (w 0x6e404880278006 0x9a048c08d002a 0x2440038bdb1ffa 0x2bfa00ac015011a) (w 0x1ce418282611d72 0x1d9c38b88e71516 0x9e0c9825f0316 0x239c5458e2f137d)))) (q (q (q (w 0x9c048c717011b 0x147c12f81930316 0x378c0014027802a 0xa541c382b88167) (w 0x9940db80551c26 0xac12f813f0166 0xe4474e40558006 0xd0c1b8874b047e)) (q (w 0xc142fc8aff02a6 0x2a2c39b87390ad2 0x40643b3871711ce 0xc00a801d02f6) (w 0x14ac293801d028a 0x2ce0138015058a 0x149c80c80a902ed 0x9c059852b0a3e))) (q (q (w 0x9e00a86dd000e 0x2a63848dc70735 0xadc13280390369 0x9741c58099005e) (w 0xc142fc80a904ae 0x2a2c39b87390ad2 0x37c3b381fd11ce 0x149c03e82c50056)) (q (w 0x262015c00306f6 0x62c38082570d9a 0x7f404686830096 0x147c015852700fa) (w 0x543b3800701be 0x2f6a015c003004e 0x1c013802b0a56 0xa645294027802a)))))) (q (q (q (q (q (w 0x97c0ac81ed027e 0xc544c1402b8006 0x2a2c39b8739040a 0x406438b845311ce) (w 0x177427580b916a6 0xc015825f0316 0xe616a8c5c805f 0x1d242d38055064d)) (q (w 0x4fc0158767070e 0xb5402a407d84be 0x1d9c03e8aff18ba 0xae1f886ab0056) (w 0x1aac0158dc50395 0xae3b383f1007e 0xc1407f803915fd 0x2a2c39b87390ad2))) (q (q (w 0xac80c871711ce 0x62c06f8767005e 0x54013800304be 0x346c1c889d28057) (w 0xd0c3a58d310d56 0xc545978ed715fe 0x1ce40078129060a 0x52c38b88e71516)) (q (w 0x2d4c29984532032 0x97c0c580df0ece 0x7d45f2400f8006 0x3c048862d2032) (w 0x54015825f0316 0x3a8c07f400f804e 0xd0c5298299099e 0x23c29b891703da)))) (q (q (q (w 0xc0078027002a 0xae00780071dca 0x1d3404285b91371 0x245c80c8343005f) (w 0x1b74058808f0a6e 0xac0078027002a 0x1c0078ee50006 0xae16a83ce801f)) (q (w 0xd5c529825d1981 0x325c01585f90532 0xc06f876702b2 0x3c00a80c70073) (w 0x38d407f4055800e 0x974015835700ea 0xae001853704ae 0x11c2678b2d0e99))) (q (q (w 0x33041d08a530686 0x56400f80478056 0x1c02a8bdb011e 0x3c01380150ece) (w 0x150400a40558006 0x26942dc806680eb 0x1b7404289c11372 0x37444d24067828e)) (q (w 0x2b6404289c11372 0x19a03ec71711ca 0x9c058853700ea 0x5414e8055001e) (w 0x3c063800680cf 0x51c03e406780ce 0x2f6c058808f0a6e 0x9c007805500ce))))) (q (q (q (q (w 0xc36e8007002a 0x2a2c053400f80de 0x4064182871711ce 0x56001853b10ea) (w 0x9e00780070576 0x98480c803315f5 0x1a02ac00f0a5e 0x15415d40678576)) (q (w 0x409202ac00f000e 0x182c7eb4075801e 0x27445bb899a80fb 0x385403e89eb1382) (w 0x1d47a688fd15ba 0x3c013805500eb 0x24340658918804f 0x1c292899905ca))) (q (q (w 0xaea02ac027001e 0x1c81290190a5e 0x21d202ac00f00aa 0x2a2c03389e917c6) (w 0x236001871711ce 0x23480c853b0575 0x1d4013800f000e 0x9e037800f00aa)) (q (w 0x24b449b8b771261 0x254171802480ab 0x1c29b82ba80eb 0xaea04ac027001e) (w 0x1c00780270a56 0x17741e482c0814f 0x26fc4e789ad0566 0x23b442889990e86)))) (q (q (q (w 0x40644fa871711ca 0x3c36e80b10a82 0x29c04a81b9004e 0x1a013c00f00ce) (w 0x3e0078027204e 0x1924214825f04c5 0x1d342d38e62804f 0x2f0c6fb80a10686)) (q (w 0x3c01380c7191a 0x12c39c4027800e 0x3f9c4738a8b1fa2 0x2284182816f0e2e) (w 0x1dc43a8de9193a 0x30ec0a081cf1786 0x399c06380031cce 0x19e007800700de))) (q (q (w 0x114c4c182311ef1 0x120418583bf07b6 0x26f204ac4011516 0x347a053c18701d6) (w 0xadc15c81af012a 0x29c77981cf0686 0x327438b88e7154e 0xdcc36e80b10282)) (q (w 0x19c00780271cce 0x3c7338007018e 0x61c4df402780de 0x1b7404ac71711ce) (w 0xe464e806f0153 0x9c73380b10282 0x399c0638067001e 0x312013c00f000e))))))))) (q (q (q (q (q (q (q (w 0x2f8472a8051141a 0x2a4403d40318062 0x8ec5068bc90142 0x1c01881c1191a) (w 0x2662018c027001e 0x41201cc05505c6 0x340d7832307aa 0x37a445080cd0226)) (q (w 0x70401c807710ea 0x3c73380751c9e 0xc0188007004e 0x239c1308032801b) (w 0x150464e80a90e2e 0x70429b80750162 0x9c0078e67001a 0x192457a400d800e))) (q (q (w 0x23dc40c842a804f 0xc447fc8169060a 0x1e3c02c80d30266 0x1aac79040318006) (w 0xc420187210a3a 0x192404b80270822 0x9e001825f00ae 0xc600181a50cd1)) (q (w 0x9e018802700dd 0x27c04d8a4b0c45 0x149432480270073 0x9e007800d0a56) (w 0x14636884c70e09 0x1c00680271dc9 0x9416880a2804f 0x1c2928bda804b)))) (q (q (q (w 0x344545802080ab 0x15438b88e7010e 0x2c44c18373193a 0x1840128bdb011e) (w 0xc003800d004e 0x1c0138bdb0a56 0x347724021801a 0xc006808f000e)) (q (w 0x11d42398104804f 0x3bc407240558006 0x15420484d302aa 0x3fe202ac00300ee) (w 0x19e0018a531b8a 0x388c02c815f0621 0xc2202cc00300ee 0x1641e8810502be))) (q (q (w 0x1aac52580670006 0x192403980550e0a 0x3c013803104be 0x156001800d0042) (w 0x9c02a802101d9 0x1563418070804f 0x1c00680271dc9 0x292c09c80fe804f)) (q (w 0x294c2678c031f36 0x15c29b891703da 0xc3b3825f0c92 0x292c0af816480b3) (w 0x14cc529847d0d56 0xc090803f07e2 0x1c2c03980ac807f 0x16401f801d02f6))))) (q (q (q (q (w 0x192412f80270ece 0xc010800d001e 0x1ce41828064801f 0x34454582610096) (w 0x1c64e871711ce 0xb4430e401d86e6 0x9e03080250112 0x740138c9d0e2d)) (q (w 0x260c010837300c2 0x1c5ed808f004a 0x76001800f001a 0x2c464e80a9008d) (w 0x5643b3801f004a 0x2f6c047801d0a6e 0x840068007001e 0x1c00686e70006))) (q (q (w 0x6c40368982801b 0x2a2c458874b0222 0x149438b88e711da 0x40241b98c8d0686) (w 0x3e001800d00ae 0x1c5c02283390021 0x4024058837313d2 0x3c14e800d00ae)) (q (w 0x341e6400f8006 0x492007c00f0023 0x27e200ec5ab01d6 0x1bc6098021849a) (w 0x2642408521137e 0x239c4c18a8b1b22 0x344f480790e2e 0x16bc13080ee804f)))) (q (q (q (w 0x2a9c00e8027139e 0xdcc03c89e90e2e 0x1040374027801a 0x7447688b1014a) (w 0x402438b8aa711ce 0x344c1837313d2 0x3c772800f004e 0x324c07b400f800e)) (q (w 0x1d343a586ab1d1a 0x3c5f08e550686 0x9845458080801f 0x3b9200ec1b111ce) (w 0xc0078007011e 0xfe0068ec2804f 0x1c5c01f81b104c1 0x9c037800d0286))) (q (q (w 0x1a2007c373001e 0x198c1308dd119ee 0x26b475088e515b2 0x23b4458851f139e) (w 0x3c29989830e2e 0x9e037800d00f2 0x8c201fccf713f1 0x46c7858ed30b0e)) (q (w 0x239c545803f04c2 0x26fc24080790e2e 0xfe6c8809900de 0x2a2c159805f0041) (w 0x1c5c47388e50043 0xfc4e7806f00f2 0x344c18027137e 0xfe47c8716804f)))))) (q (q (q (q (q (w 0x3c00385371dc9 0x460138010801f 0x33dc013c2610075 0x77c2c6898313f2) (w 0xee0378011001a 0x61c013400f801e 0x239c0588011138a 0x15c00681430e2e)) (q (w 0x3b0a007c003001e 0x260c0078cf704c2 0x15c0a1803b0e2e 0x3b940378003001a) (w 0x2fa007c0070076 0x14ec19e87170362 0x460068373001e 0x3cea013c0dd0005))) (q (q (w 0x32d406a403b846a 0x3384609803b18aa 0x44013898300c2 0x239c545809d00ee) (w 0x14ec19e85250e2e 0xc006800f000e 0x48c013806a8023 0x1dc2928011004a)) (q (w 0x3c003853b013a 0x31c29b8003001a 0x40a008c00f000e 0x960068c8d0686) (w 0x3c000801d0e2d 0x1bc1b98011001a 0x239c010806e803b 0x4010c71711ca)))) (q (q (q (w 0x344c18c7b137e 0x31c00e8011001e 0x24c2007c00f000e 0x23400a40119ee2) (w 0x14dc29d8143008a 0x2c4007800d0a4a 0x9475e4015853a 0x260c0078999068e)) (q (w 0x844e7401d801a 0x1e44df801d0a56 0x5600a800d1306 0x37a443a81131cd9) (w 0x454019401d8006 0x1c5c4738a8b001e 0x74037800d0286 0x2834062862b1dc6))) (q (q (w 0x640d58be11caa 0x3c00680150506 0xaec003800f0dce 0x3c8138007001e) (w 0xc1401f4007800e 0x3e0a78716801b 0x21400ac457000d 0x15439b40198dba)) (q (w 0x6465f901903c6 0x26fc38d88e71516 0x2c402b81ed00de 0xc0038f65064a) (w 0x392c39680828033 0x3d940478141023a 0x7600180070032 0x1b741b980a70029))))) (q (q (q (q (w 0x14ac017802a8043 0x1d9c660839d0686 0x239c553802102b2 0x7400f8c9d0e3a) (w 0x1b747b283250162 0x1bc00180070032 0x239c55380208033 0x1e3c073401d8e2e)) (q (w 0x8600187210072 0x3a344d68b931fad 0x240456e889f0042 0x18b41bd873711fa) (w 0x292c01889e9197e 0x3d940f6801d2032 0x97c19580570162 0x860018007064a))) (q (q (w 0x2ed2012c72d000d 0x8401280171bfa 0x1c1928f65137e 0x115a010c06f0006) (w 0x1c5c4738aa7014e 0x23c0a0811d1c96 0x1b747b283730162 0x9e00180070042)) (q (w 0x4429580850055 0x327400e811d1982 0xc940588027003e 0x8400c86dd1eca) (w 0x460378003000e 0x209466e812713f1 0x78c76985890b0e 0x23b454588d3004a)))) (q (q (q (w 0xdcc175858d11ce 0x50c0038f65137e 0xc002801100ae 0x3f43488e2e8033) (w 0x26b41e38a711516 0xbac2c68b9b11ce 0x15d426d8143000e 0x29c454580fc803b)) (q (w 0x6600c806e803f 0x115c14a800b0f1d 0x54404983030012 0xd7419782090736) (w 0x17aa005c003064a 0x12f40748cfb00ba 0x27a465f89f91bba 0x26b4002800705d6))) (q (q (w 0x23bc545889f137e 0x2c047858d11ce 0x1c7b28373016e 0xc00880190002) (w 0x65400e89be8017 0x2c08e808f002a 0x1c7b283730162 0xc00880190002)) (q (w 0x18b40df400b80de 0x663738c2c8023 0x7638d8a8d03c5 0x349c116807d015d) (w 0xeb41dc85b90262 0x61c4e7887305ee 0xa7429789bf010a 0x14ec20586dd0162))))))) (q (q (q (q (q (q (w 0xad44f44021802a 0x8600a80210016 0xc14013c2cf01d1 0x254001801110ea) (w 0x5436e80b10022 0x13f44f4402b8042 0x2c43a83050dce 0x2c404a402f8006)) (q (w 0x26fc01a8df28063 0x1b7401786e713d2 0xae01580150016 0x1b74018402f8a82) (w 0x1b9c2d840338a6e 0x2c40198011137e 0xbc29b86dd0016 0x4603780150056))) (q (q (w 0xc143968017007d 0xc64e800710ea 0x25400880210057 0x2c40108c9d002a) (w 0x1504010c0110dba 0x14dc64e8030805f 0x8400886dd002a 0x3d2008c06f005e)) (q (w 0xc1400c40218dce 0x66001800b10ea 0xa017c3250005 0xcbc0014031852a) (w 0xd619680028067 0xa002c0051049 0x1cc00140398176 0x10676880028077)))) (q (q (q (w 0xa022c2930005 0x88c001404795aa 0x15616480028097 0xa02bc11f0005) (w 0x1cb406b40038012 0x15fc396811a8013 0x4400389bf13d2 0x1e401340598a4a)) (q (w 0x19418280150022 0x273c5bb8998804f 0x9c02c89bf13d2 0xc045f040278016) (w 0x14ec015405980ca 0xae003802700b2 0x9c5f082831de9 0x4004800e804f))) (q (q (w 0x9c00a8011000e 0x2400c400f8056 0x660078011000e 0x2600380110011) (w 0x54007800b0042 0x3e29b800b8032 0x5400780090121 0x442a081428013)) (q (w 0x2603780090016 0x14a005cbf115a5 0x244fb8e9d0576 0x2ac4b5400f9d1e) (w 0x7a008c91b139e 0x2e6c473820708ca 0x1c175871701d2 0x3f3a00cc4db0aea))))) (q (q (q (q (w 0x7ec4fa89f71d3a 0x6439b401f800a 0x1c5c4738a8b0aea 0x2462381ac8033) (w 0x15e42bd801e8043 0x239c54588bb03c6 0x1c1758717007e 0x541b98025002e)) (q (w 0x540128017001e 0x1d9c0058210801f 0xec02880f11b66 0x12c027803504be) (w 0x1c01780090c92 0x2a9c0c884568017 0x7e1b980070e2e 0x464728ad90021))) (q (q (w 0x12400a80090e2e 0x2c00f85330a3e 0x1c017800f004a 0x5400c89be803f) (w 0x265a00cc373003e 0x2fe42bd89ed0046 0xfc4738a8b03c6 0x9400b80190e2e)) (q (w 0x2ac4c9401f802a 0x8e004890f12be 0x2cbc031806913a5 0x15e401180278636) (w 0x2b640f18e650af6 0x239c472803f1516 0x5400f851f0e2e 0x1b7400786070c92)))) (q (q (q (w 0x7e01280170032 0xc6c597806313ed 0x2a2c39c81011332 0x542bc871911ce) (w 0x2400f81c11442 0x7e01280170032 0xc6c4e18063165d 0x542bc810b0aea)) (q (w 0x239c54581e30202 0x5c00f8717007e 0x6a00cc019004a 0x4438c401b8cfa) (w 0x96a008c00917b6 0x101428f80f70d56 0x2f847de815d007a 0x3c00a80071caa))) (q (q (w 0xdc28f8056803f 0x110c6d986d90732 0x100c1df81d9021a 0x11c018804107a2) (w 0x304017804b009e 0x640078007003e 0x34018401f804a 0x8cc1b48e310082)) (q (w 0x240038e5517c2 0x1466e8126801b 0x2b640f181790af6 0x239401f8a8b11a6) (w 0x114c38b88e711da 0x1c1758373009e 0x3400a80190012 0x3c0128017003e)))))) (q (q (q (q (q (w 0x3c00f800d0182 0x1601280170032 0x5bc18180030691 0x1141ae8ac902ba) (w 0x27ba001c02f0066 0x266418d851f0036 0x28840cb857b0ade 0x5c00c80090382)) (q (w 0x360028015004a 0x28842b7851f13d1 0x1c006800317b6 0x5401280170012) (w 0x5bc0c64003800a 0xbc022835d1592 0x22a006c009000e 0xc6c597801b00c6))) (q (q (w 0x23942bd85791332 0x70438c8a21032e 0x6400786070012 0x1400a8025002e) (w 0x34008400f8006 0x540028003001e 0x78c57780148007 0x1c5c4738a8b004a)) (q (w 0x32e2001c06f0006 0x136c1db4005869a 0x247c61f8918801b 0x15bc474400f923a) (w 0x4b41dc800f0192 0x7cc181400f8012 0xd745698d9117e2 0x12c01a802f0012)))) (q (q (q (w 0x2fe40104011800e 0x239c545801708ae 0x440b988e515b2 0x14cc0048521004a) (w 0xc72580792032 0x14cc29080bd000e 0x460019019004a 0xaea00cc0f30005)) (q (w 0x3c22b401b8012 0xc80c80070a66 0x3e00c80250022 0x5740c9815b15a5) (w 0x1e4004803306ba 0xc7258007005e 0x32fc02681e28023 0x66037800f0012))) (q (q (w 0xc80c80110a4e 0x4ac5644011804a 0x2bfc569876702b6 0xbc004803306ba) (w 0x34c422b401f800e 0x1d9c57f8343000e 0x444e7801f0032 0x1e4003802f004a)) (q (w 0x6a2008c0031c96 0x22fc6a08e2f001a 0x198c22b8575030e 0x239c5458a71000e) (w 0x38bc22b400d8e36 0x2a2c0068019802e 0x904003871b11ce 0xc037800f137e))))) (q (q (q (q (w 0x2a007c0110036 0x3992005c00f005a 0x4600780030c5a 0x4004616802711c9) (w 0x9400b80110086 0x15e44cc89e90a3e 0x181c004857b0ade 0x5400586dd001e)) (q (w 0x7e004891a8037 0x7c011c2e50039 0x2c00d8999004a 0x239456c80208017) (w 0x3c303871b00fe 0x2ed402d80308037 0xbc00a8025002e 0x86003800b137e))) (q (q (w 0x2cec021800d137d 0x24007800b0dba 0x15d4011400d8042 0x344cc89bf003e) (w 0x2e0058021002a 0x39dc22181d706d5 0x10405b83f7072e 0x11c02780550a66)) (q (w 0x18b4003802f0096 0x360018143001e 0x2c00680110181 0x2a2c00c400d804a) (w 0x1c6b7817311ce 0x26fc004800f004a 0x77c060400d801a 0xc0a18025001a)))) (q (q (q (w 0x115a005c00b001e 0x5f45ed85210036 0x1c1b9802f0a66 0x32740008009001e) (w 0x600580030212 0x70401282cf0039 0x5400580090002 0x2c0018c9d0a66)) (q (w 0x2b242cc80388003 0x3c001862d0012 0x30c00e400d800e 0x94003800d17b6) (w 0x2c00089bf0012 0x27dc0028012800f 0x149c4cc831b139e 0x30b400e89e90202))) (q (w 0x26fc00381c11be6 0x2401280170002 0x1bc0058003193a 0x52) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h50 h58 h59 h63 h64 h92 h108 h114 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1073 6),Z4154,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,(R u57 Z2505 57)⟩,⟨⟨Z474,Z3737,Z474,Z474⟩,Z1275,Z1958,(R Z2749 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3878,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u125 Z1458 125),Z2161,Z2906⟩,⟨⟨Z876,Z4082,Z876,Z876⟩,(R Z1611 u64 64),Z2342,Z3333⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3596,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),Z1828,Z2639⟩,⟨⟨Z510,Z3763,Z510,Z510⟩,Z1328,(R u71 Z1997 71),Z2794⟩,⟨⟨(R u7 Z701 7),Z4028,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,(R u108 Z2251 108),(R u108 Z3095 108)⟩,⟨⟨Z925,Z4099,Z925,Z925⟩,(R Z1638 u92 92),Z2369,Z3385⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R Z1875 u5 5),Z2667⟩,⟨⟨(R Z550 u44 44),Z3810,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1376,(R Z2034 u8 8),(R u63 Z2820 63)⟩,⟨⟨Z751,Z4045,Z751,Z751⟩,Z1532,(R u108 Z2267 108),(R u125 Z3186 125)⟩,⟨⟨Z962,Z4117,Z962,Z962⟩,Z1693,(R u63 Z2399 63),Z3437⟩⟩,⟨⟨⟨Z431,Z3689,Z431,Z431⟩,(R Z1210 u72 72),(R u6 Z1921 6),(R Z2699 u114 114)⟩,⟨⟨Z607,Z3841,Z607,Z607⟩,Z1392,(R u57 Z2076 57),Z2862⟩,⟨⟨(R u1 Z802 1),Z4065,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1563,(R Z2300 u61 61),Z3307⟩,⟨⟨(R Z1002 u92 92),Z4135,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1749,Z2439,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u67 67),Z2595⟩,⟨⟨Z480,Z3746,Z480,Z480⟩,(R Z1292 u58 58),(R u7 Z1968 7),Z2757⟩,⟨⟨(R u70 Z670 70),Z4016,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,Z2185,Z2910⟩,⟨⟨Z898,Z4086,Z898,Z898⟩,Z1617,Z2348,Z3341⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3608,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R u108 Z1836 108),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z519,Z3773,Z519,Z519⟩,Z1339,(R u71 Z2003 71),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z714 71),Z4033,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,(R u108 Z2255 108),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z931,Z4104,Z931,Z931⟩,(R u1 Z1647 1),Z2383,Z3403⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3651,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1174,Z1889,Z2680⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,Z1380,Z2043,Z2829⟩,⟨⟨(R Z760 u8 8),Z4050,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1540,(R u108 Z2271 108),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z972,Z4121,Z972,Z972⟩,(R (R Z1716 u2 2) u50 50),Z2410,Z3445⟩⟩,⟨⟨⟨Z440,Z3708,Z440,Z440⟩,(R u57 Z1223 57),Z1926,Z2704⟩,⟨⟨(R Z627 u69 69),Z3860,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1396,(R u57 Z2083 57),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z811 1),Z4069,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,Z2329,(R Z3311 u127 127)⟩,⟨⟨Z1019,(R (R Z4140 u50 50) u114 114),Z1019,Z1019⟩,Z1760,(R (R Z2460 u44 44) u64 64),Z3515⟩⟩⟩,⟨⟨⟨⟨Z161,Z3578,Z161,Z161⟩,⟨(R u70 Z1097 70),Z4165,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1805,(R Z2615 u59 59)⟩,⟨⟨(R Z495 u3 3),Z3754,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1312,(R u7 Z1976 7),Z2768⟩,⟨⟨(R u70 Z677 70),Z4020,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,(R (R Z2193 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z905,Z4091,Z905,Z905⟩,Z1627,Z2357,Z3372⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),(R u108 Z1843 108),Z2653⟩,⟨⟨Z527,Z3789,Z527,Z527⟩,(R Z1347 u59 59),Z2016,Z2809⟩,⟨⟨(R u71 Z723 71),Z4037,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,(R u108 Z2259 108),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z942,Z4108,Z942,Z942⟩,(R u1 Z1655 1),Z2389,Z3415⟩⟩,⟨⟨⟨Z391,Z3656,Z391,Z391⟩,(R Z1187 u8 8),(R Z1903 u69 69),Z2690⟩,⟨⟨(R Z574 u92 92),Z3828,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1384,Z2054,Z2838⟩,⟨⟨Z771,Z4054,Z771,Z771⟩,(R u63 Z1547 63),(R u108 Z2275 108),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z977,Z4126,Z977,Z977⟩,Z1724,Z2419,Z3472⟩⟩,⟨⟨⟨Z453,Z3716,Z453,Z453⟩,(R u57 Z1231 57),(R u70 Z1941 70),Z2713⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R (R Z2138 u44 44) u58 58),Z2888⟩,⟨⟨(R u65 Z830 65),Z4073,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1586 u127 127),Z2333,Z3318⟩,⟨⟨(R Z1051 u69 69),Z4144,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1772 u3 3),(R u108 Z2473 108),Z3522⟩⟩⟩,⟨⟨⟨⟨Z187,Z3589,Z187,Z187⟩,(R u70 Z1103 70),(R Z1823 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z503,Z3759,Z503,Z503⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1988 71),Z2783⟩,⟨⟨(R u7 Z694 7),Z4024,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1494,(R u108 Z2203 108),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z919 u3 3),(R (R Z4095 u50 50) u114 114),(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1634 u92 92),Z2362,Z3378⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z1860,Z2657⟩,⟨⟨Z533,Z3801,Z533,Z533⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2023,(R u63 Z2814 63)⟩,⟨⟨(R u71 Z732 71),(R (R Z4041 u50 50) u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,(R u108 Z2263 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z951,Z4113,Z951,Z951⟩,(R u65 Z1670 65),(R u63 Z2394 63),Z3427⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3666,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1200,(R u6 Z1914 6),(R Z2694 u114 114)⟩,⟨⟨Z596,Z3835,Z596,Z596⟩,Z1388,(R u57 Z2067 57),(R Z2856 u127 127)⟩,⟨⟨Z784,Z4058,Z784,Z784⟩,(R u63 Z1553 63),Z2283,Z3303⟩,⟨⟨Z990,Z4130,Z990,Z990⟩,(R (R Z1744 u66 66) u114 114),(R Z2433 u127 127),Z3495⟩⟩,⟨⟨⟨Z466,Z3722,Z466,Z466⟩,Z1237,(R u70 Z1949 70),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),(R (R Z2143 u44 44) u58 58),Z2898⟩,⟨⟨Z856,Z4078,Z856,Z856⟩,Z1593,Z2337,Z3323⟩,⟨⟨(R u6 Z1063 6),(R (R Z4149 u50 50) u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1777,Z2485,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,(R u57 Z2506 57)⟩,⟨⟨Z475,Z3739,Z475,Z475⟩,Z1280,(R u7 Z1962 7),Z2753⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1475 u89 89),(R (R Z2168 u105 105) u122 122),Z2907⟩,⟨⟨Z882,(R (R Z4083 u50 50) u114 114),Z882,Z882⟩,(R Z1612 u64 64),Z2343,Z3335⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3598,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1122 7),(R u108 Z1830 108),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,Z1333,(R u71 Z1999 71),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z703 7),Z4029,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1502,(R u108 Z2252 108),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z926,Z4100,Z926,Z926⟩,(R Z1639 u92 92),Z2371,Z3386⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3642,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,Z1879,(R Z2668 u50 50)⟩,⟨⟨(R Z551 u44 44),Z3811,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1377,(R Z2035 u8 8),(R u63 Z2821 63)⟩,⟨⟨Z752,Z4046,Z752,Z752⟩,Z1534,(R u108 Z2268 108),(R u125 Z3193 125)⟩,⟨⟨Z965,Z4118,Z965,Z965⟩,Z1695,(R u63 Z2401 63),Z3439⟩⟩,⟨⟨⟨Z433,Z3690,Z433,Z433⟩,(R Z1212 u72 72),(R u6 Z1923 6),Z2700⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1393,(R u57 Z2078 57),Z2863⟩,⟨⟨(R u1 Z804 1),Z4066,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1565,(R Z2301 u61 61),Z3308⟩,⟨⟨(R Z1003 u92 92),Z4136,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1751,(R (R Z2456 u44 44) u64 64),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1089 70),Z4160,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2600⟩,⟨⟨Z481,Z3749,Z481,Z481⟩,(R Z1293 u58 58),(R u7 Z1971 7),Z2761⟩,⟨⟨(R u70 Z673 70),Z4017,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1484,Z2188,Z2911⟩,⟨⟨Z900,Z4087,Z900,Z900⟩,Z1621,Z2351,Z3351⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3609,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),Z1837,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z521 u67 67),Z3784,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1344 u59 59),(R u71 Z2004 71),Z2806⟩,⟨⟨(R u71 Z717 71),Z4034,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1511,(R u108 Z2256 108),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z933,Z4105,Z933,Z933⟩,(R u1 Z1649 1),(R u63 Z2385 63),Z3408⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3652,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1176,Z1890,Z2681⟩,⟨⟨(R u108 Z557 108),Z3824,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1381,Z2045,Z2833⟩,⟨⟨(R Z761 u8 8),Z4051,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u63 Z1541 63),(R u108 Z2272 108),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z973,Z4123,Z973,Z973⟩,(R (R Z1718 u2 2) u50 50),Z2412,Z3446⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3710,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2706⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2117,(R Z2883 u64 64)⟩,⟨⟨Z814,(R (R Z4070 u50 50) u114 114),Z814,Z814⟩,(R Z1582 u127 127),Z2330,(R Z3313 u127 127)⟩,⟨⟨Z1022,Z4141,Z1022,Z1022⟩,Z1763,(R (R Z2461 u44 44) u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3579,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1099 70),Z1806,(R Z2616 u59 59)⟩,⟨⟨(R Z496 u3 3),Z3756,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u7 Z1977 7),(R Z2776 u50 50)⟩,⟨⟨(R u70 Z679 70),Z4021,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1488,(R (R Z2194 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z907,Z4092,Z907,Z907⟩,Z1628,Z2358,Z3373⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3615,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1144 71),Z1848,Z2654⟩,⟨⟨Z528,Z3791,Z528,Z528⟩,(R Z1348 u59 59),Z2017,(R u63 Z2811 63)⟩,⟨⟨(R u71 Z726 71),Z4038,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,(R u108 Z2260 108),Z3158⟩,⟨⟨(R Z945 u67 67),Z4109,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u1 Z1656 1),(R u63 Z2390 63),Z3417⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3658,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1194,Z1905,Z2691⟩,⟨⟨Z580,Z3829,Z580,Z580⟩,Z1385,(R Z2059 u72 72),Z2839⟩,⟨⟨Z775,Z4055,Z775,Z775⟩,(R u63 Z1549 63),Z2276,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z978,Z4127,Z978,Z978⟩,Z1730,Z2421,Z3473⟩⟩,⟨⟨⟨Z457,Z3718,Z457,Z457⟩,(R u57 Z1232 57),(R u70 Z1944 70),Z2719⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1439,(R (R Z2140 u44 44) u58 58),Z2889⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4074,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1587,Z2334,Z3319⟩,⟨⟨(R Z1053 u69 69),Z4145,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,(R u108 Z2474 108),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3591,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1110,(R Z1824 u44 44),Z2626⟩,⟨⟨Z504,Z3760,Z504,Z504⟩,(R (R Z1321 u92 92) u122 122),(R u71 Z1991 71),Z2787⟩,⟨⟨(R u7 Z695 7),(R (R Z4025 u50 50) u114 114),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1496,(R u108 Z2205 108),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z921 u3 3),Z4096,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1635 u92 92),Z2366,Z3380⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z1866,Z2664⟩,⟨⟨Z538,Z3803,Z538,Z538⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2025,(R u63 Z2815 63)⟩,⟨⟨Z735,Z4042,Z735,Z735⟩,Z1529,(R u108 Z2264 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z954,Z4114,Z954,Z954⟩,(R u65 Z1673 65),Z2395,Z3432⟩⟩,⟨⟨⟨Z421,Z3670,Z421,Z421⟩,Z1202,(R u6 Z1915 6),(R Z2695 u114 114)⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,Z1389,(R u57 Z2070 57),(R Z2858 u127 127)⟩,⟨⟨(R Z787 u72 72),Z4059,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1555,Z2289,Z3304⟩,⟨⟨(R Z998 u92 92),Z4132,(R Z998 u92 92),(R Z998 u92 92)⟩,(R (R Z1745 u66 66) u114 114),(R Z2434 u127 127),Z3498⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3724,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1269,(R u70 Z1950 70),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3875,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1452 u61 61),(R u108 Z2154 108),Z2900⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4079,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1601,Z2339,Z3325⟩,⟨⟨(R u6 Z1065 6),(R (R Z4150 u50 50) u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1778,(R u57 Z2499 57),Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1076 6),Z4156,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,(R Z2511 u50 50)⟩,⟨⟨Z477,Z3742,Z477,Z477⟩,Z1286,(R u7 Z1965 7),Z2755⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2170,Z2908⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4084,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1615,Z2345,Z3337⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3602,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),Z1832,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z513,Z3769,Z513,Z513⟩,Z1334,(R u71 Z2000 71),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z704 7),Z4030,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,(R u108 Z2253 108),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z928,Z4102,Z928,Z928⟩,Z1640,Z2377,Z3388⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3644,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1168,Z1880,Z2678⟩,⟨⟨(R Z552 u44 44),Z3816,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1378,Z2038,(R u63 Z2823 63)⟩,⟨⟨Z755,Z4048,Z755,Z755⟩,Z1535,(R u108 Z2269 108),(R Z3210 u122 122)⟩,⟨⟨Z966,Z4119,Z966,Z966⟩,Z1698,Z2404,Z3441⟩⟩,⟨⟨⟨Z434,Z3696,Z434,Z434⟩,(R Z1213 u72 72),(R u6 Z1924 6),Z2701⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,Z1394,(R u57 Z2080 57),Z2865⟩,⟨⟨(R u1 Z806 1),Z4067,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1566,(R Z2302 u61 61),Z3309⟩,⟨⟨Z1009,Z4137,Z1009,Z1009⟩,Z1752,(R (R Z2458 u44 44) u64 64),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1091 70),Z4162,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2606⟩,⟨⟨Z484,Z3752,Z484,Z484⟩,(R Z1294 u58 58),(R u7 Z1973 7),Z2762⟩,⟨⟨(R u70 Z674 70),Z4018,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1485,(R (R Z2191 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z902,Z4088,Z902,Z902⟩,Z1622,Z2353,Z3353⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3610,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R u108 Z1839 108),Z2647⟩,⟨⟨(R Z522 u67 67),Z3786,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1345 u59 59),Z2005,Z2807⟩,⟨⟨(R u71 Z720 71),Z4035,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,(R u108 Z2257 108),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z937,(R (R Z4106 u50 50) u114 114),Z937,Z937⟩,(R u1 Z1650 1),Z2387,Z3412⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3653,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1181,Z1892,Z2682⟩,⟨⟨(R u108 Z560 108),Z3825,(R u108 Z560 108),(R u108 Z560 108)⟩,Z1382,Z2049,Z2835⟩,⟨⟨(R Z763 u8 8),Z4052,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u63 Z1543 63),(R u108 Z2273 108),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z975,Z4124,Z975,Z975⟩,Z1720,Z2413,Z3469⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3713,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1226 57),(R u70 Z1938 70),Z2707⟩,⟨⟨Z633,Z3862,Z633,Z633⟩,Z1429,Z2124,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4071,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1583 u127 127),Z2331,(R Z3314 u127 127)⟩,⟨⟨(R Z1025 u5 5),Z4142,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1768 u3 3),(R u108 Z2466 108),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3581,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1100 70),Z1815,(R Z2618 u59 59)⟩,⟨⟨(R Z500 u3 3),Z3757,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u7 Z1978 7),Z2781⟩,⟨⟨Z686,Z4022,Z686,Z686⟩,Z1490,(R (R Z2195 u44 44) u59 59),Z3052⟩,⟨⟨Z913,Z4093,Z913,Z913⟩,Z1629,Z2359,Z3375⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3616,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1146 71),Z1852,Z2655⟩,⟨⟨Z530,Z3792,Z530,Z530⟩,Z1365,Z2019,Z2812⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1520,(R u108 Z2261 108),Z3178⟩,⟨⟨(R Z947 u67 67),Z4110,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u1 Z1658 1),(R u63 Z2392 63),Z3422⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1196,(R u6 Z1909 6),Z2692⟩,⟨⟨Z587,Z3830,Z587,Z587⟩,Z1386,(R Z2061 u72 72),Z2844⟩,⟨⟨Z777,(R (R Z4056 u50 50) u114 114),Z777,Z777⟩,(R u63 Z1550 63),Z2278,Z3301⟩,⟨⟨Z981,Z4128,Z981,Z981⟩,(R (R Z1742 u66 66) u114 114),(R Z2429 u127 127),Z3485⟩⟩,⟨⟨⟨Z459,Z3719,Z459,Z459⟩,(R u57 Z1234 57),(R u70 Z1946 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1440,(R (R Z2141 u44 44) u58 58),Z2893⟩,⟨⟨Z845,Z4075,Z845,Z845⟩,Z1588,Z2335,Z3320⟩,⟨⟨Z1057,(R (R Z4147 u50 50) u114 114),Z1057,Z1057⟩,Z1774,Z2476,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3593,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),(R Z1825 u44 44),Z2627⟩,⟨⟨Z506,Z3761,Z506,Z506⟩,Z1322,(R u71 Z1993 71),Z2788⟩,⟨⟨(R u7 Z697 7),Z4026,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1497,(R (R Z2222 u105 105) u123 123),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z923 u3 3),Z4097,(R Z923 u3 3),(R Z923 u3 3)⟩,(R Z1636 u92 92),Z2367,Z3382⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3633,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),Z1869,Z2665⟩,⟨⟨Z539,Z3805,Z539,Z539⟩,(R (R Z1373 u92 92) u123 123),Z2028,(R u63 Z2817 63)⟩,⟨⟨Z739,Z4043,Z739,Z739⟩,Z1530,(R u108 Z2265 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z956,Z4115,Z956,Z956⟩,(R u65 Z1679 65),(R u63 Z2396 63),Z3433⟩⟩,⟨⟨⟨Z424,Z3671,Z424,Z424⟩,Z1204,(R u6 Z1918 6),(R Z2696 u114 114)⟩,⟨⟨(R Z601 u5 5),Z3839,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,(R u57 Z2072 57),Z2859⟩,⟨⟨(R u1 Z795 1),Z4063,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,(R Z2297 u61 61),Z3305⟩,⟨⟨(R Z999 u92 92),(R (R Z4133 u50 50) u114 114),(R Z999 u92 92),(R Z999 u92 92)⟩,Z1746,Z2435,Z3501⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3733,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1270,(R u70 Z1951 70),(R u125 Z2728 125)⟩,⟨⟨(R u6 Z650 6),Z3876,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R u108 Z2156 108),Z2903⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4080,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,(R Z1609 u64 64),Z2340,Z3328⟩,⟨⟨(R u6 Z1067 6),(R (R Z4151 u50 50) u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1780,(R u57 Z2502 57),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3570,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1077 6),Z4158,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1794 u67 67),Z2594⟩,⟨⟨Z478,Z3743,Z478,Z478⟩,(R Z1291 u58 58),(R u7 Z1967 7),Z2756⟩,⟨⟨(R u70 Z667 70),Z4015,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1482,Z2181,Z2909⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4085,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1616,Z2346,Z3339⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3606,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1126 7),(R u108 Z1834 108),(R Z2643 u113 113)⟩,⟨⟨Z516,Z3771,Z516,Z516⟩,Z1336,(R u71 Z2002 71),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z706 7),Z4032,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,(R u108 Z2254 108),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z929,Z4103,Z929,Z929⟩,(R u1 Z1644 1),Z2382,Z3390⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3645,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1170,Z1883,Z2679⟩,⟨⟨(R Z553 u44 44),Z3817,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1379,Z2040,(R u63 Z2824 63)⟩,⟨⟨Z758,Z4049,Z758,Z758⟩,(R u63 Z1538 63),(R u108 Z2270 108),(R u63 Z3231 63)⟩,⟨⟨Z969,Z4120,Z969,Z969⟩,Z1704,Z2409,Z3443⟩⟩,⟨⟨⟨Z437,Z3707,Z437,Z437⟩,(R u57 Z1220 57),(R u6 Z1925 6),Z2703⟩,⟨⟨Z625,Z3859,Z625,Z625⟩,Z1395,(R u57 Z2081 57),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z808 1),Z4068,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1571,(R Z2324 u105 105),Z3310⟩,⟨⟨Z1013,Z4138,Z1013,Z1013⟩,Z1754,(R Z2459 u64 64),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3577,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1095 70),Z4163,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1802,Z2607⟩,⟨⟨Z490,Z3753,Z490,Z490⟩,(R Z1295 u58 58),(R u7 Z1974 7),Z2767⟩,⟨⟨(R u70 Z676 70),Z4019,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,(R Z2192 u44 44),(R u57 Z2927 57)⟩,⟨⟨Z903,Z4090,Z903,Z903⟩,Z1623,Z2356,Z3359⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3611,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1139 71),(R u108 Z1840 108),Z2652⟩,⟨⟨(R Z526 u67 67),Z3787,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1346 u59 59),Z2011,(R u63 Z2808 63)⟩,⟨⟨(R u71 Z721 71),Z4036,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,(R u108 Z2258 108),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z939,Z4107,Z939,Z939⟩,(R u1 Z1653 1),(R u63 Z2388 63),Z3413⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3654,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1184 u8 8),(R Z1901 u69 69),Z2683⟩,⟨⟨(R u108 Z566 108),Z3827,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1383,Z2051,Z2836⟩,⟨⟨Z768,Z4053,Z768,Z768⟩,(R u63 Z1544 63),(R u108 Z2274 108),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z976,(R (R Z4125 u50 50) u114 114),Z976,Z976⟩,Z1721,Z2415,Z3470⟩⟩,⟨⟨⟨Z450,Z3715,Z450,Z450⟩,(R u57 Z1229 57),(R u70 Z1940 70),Z2712⟩,⟨⟨(R u6 Z635 6),Z3863,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2135,Z2887⟩,⟨⟨(R u65 Z824 65),Z4072,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1584 u127 127),Z2332,Z3317⟩,⟨⟨(R Z1027 u5 5),Z4143,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1769 u3 3),(R u108 Z2467 108),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3586,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1102 70),(R Z1821 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z501,Z3758,Z501,Z501⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z1979,Z2782⟩,⟨⟨(R u7 Z691 7),Z4023,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,(R u108 Z2201 108),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z916,Z4094,Z916,Z916⟩,Z1633,Z2360,Z3376⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z1858,Z2656⟩,⟨⟨Z532,Z3799,Z532,Z532⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2022,Z2813⟩,⟨⟨(R u71 Z730 71),Z4040,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,(R u108 Z2262 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z950 u67 67),Z4111,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u1 Z1659 1),Z2393,Z3425⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3663,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1198,(R u6 Z1912 6),Z2693⟩,⟨⟨Z590,Z3833,Z590,Z590⟩,Z1387,(R Z2063 u72 72),Z2845⟩,⟨⟨Z781,Z4057,Z781,Z781⟩,(R u63 Z1552 63),Z2280,Z3302⟩,⟨⟨Z989,Z4129,Z989,Z989⟩,(R (R Z1743 u66 66) u114 114),(R Z2431 u127 127),Z3491⟩⟩,⟨⟨⟨Z463,Z3721,Z463,Z463⟩,(R u57 Z1235 57),(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),(R Z2142 u58 58),Z2895⟩,⟨⟨Z847,Z4077,Z847,Z847⟩,Z1590,Z2336,Z3321⟩,⟨⟨(R u6 Z1060 6),(R (R Z4148 u50 50) u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1775,(R u108 Z2479 108),Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3595,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),(R u108 Z1827 108),Z2630⟩,⟨⟨Z507,Z3762,Z507,Z507⟩,Z1327,(R u71 Z1994 71),Z2793⟩,⟨⟨(R u7 Z700 7),Z4027,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,(R u108 Z2250 108),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z924 u3 3),Z4098,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1637,Z2368,Z3384⟩⟩,⟨⟨⟨Z368,Z3635,Z368,Z368⟩,(R u71 Z1156 71),(R Z1874 u5 5),Z2666⟩,⟨⟨(R Z549 u44 44),Z3806,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1374 u89 89) u123 123),(R Z2033 u8 8),Z2819⟩,⟨⟨Z746,Z4044,Z746,Z746⟩,Z1531,(R u108 Z2266 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z957,(R (R Z4116 u50 50) u114 114),Z957,Z957⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2398 63),Z3434⟩⟩,⟨⟨⟨Z425,Z3688,Z425,Z425⟩,Z1207,(R u6 Z1920 6),(R Z2697 u114 114)⟩,⟨⟨(R Z602 u5 5),Z3840,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,(R u57 Z2074 57),Z2860⟩,⟨⟨(R u1 Z798 1),Z4064,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,(R Z2299 u61 61),Z3306⟩,⟨⟨(R Z1001 u92 92),Z4134,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1748,Z2437,Z3505⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3735,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1272,Z1952,(R u125 Z2735 125)⟩,⟨⟨(R u6 Z651 6),Z3877,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1454 u61 61),(R u108 Z2158 108),Z2904⟩,⟨⟨Z873,Z4081,Z873,Z873⟩,(R Z1610 u64 64),Z2341,Z3331⟩,⟨⟨(R u6 Z1071 6),Z4153,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1783,(R u57 Z2503 57),Z3564⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
