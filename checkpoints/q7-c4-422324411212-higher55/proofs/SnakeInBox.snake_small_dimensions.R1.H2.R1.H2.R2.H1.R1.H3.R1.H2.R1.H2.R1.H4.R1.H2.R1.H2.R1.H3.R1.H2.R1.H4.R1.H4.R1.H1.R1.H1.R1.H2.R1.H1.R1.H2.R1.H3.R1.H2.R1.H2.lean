import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2473926 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1105925) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 1695879) (lf 10201735192) (lf 1695879) (lf 1695879)) (lf 106114751766697) (lf 120960574849172) (lf 141303956250849)) (node (node (lf 31338296188949) (lf 16644472884) (lf 31338296188949) (lf 31338296188949)) (lf 34638576050203) (lf 9298167940976811344028) (lf 3162411)) (node (node (lf 123708011454623) (lf 138554169589866) (lf 123708011454623) (lf 123708011454623)) (lf 5570617411) (lf 136904835915945) (lf 3539285))) (node (node (node (lf 1089541) (lf 13422862408) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 5302214727) (lf 13577312605488510795824)) (node (node (lf 1812127763) (lf 14630920282) (lf 1812127763) (lf 1812127763)) (lf 31339638579237) (lf 16711950549) (lf 3547567)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (lf 11658617006051033448476) (lf 14967070927) (lf 3359031)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 61030076801099) (lf 3391845))) (node (node (node (lf 1630343) (lf 16912523388) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 62127843434569) (lf 811059)) (node (node (lf 46732801155093) (lf 12886147096) (lf 46732801155093) (lf 46732801155093)) (lf 12617949332) (lf 12765570287955624935450) (lf 3227925)) (node (node (lf 10537361557) (lf 116561655005256) (lf 10537361557) (lf 10537361557)) (lf 4228341815) (lf 123709890896033) (lf 3277119)) (node (lf 810742502000967812) (lf 44535120453701) (lf 8389533805) (lf 3162479))) (node (node (node (lf 1679493) (lf 14228185172) (lf 1679493) (lf 1679493)) (lf 11879702695) (lf 6107603027) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 123156577386536) (lf 30238650343447) (lf 30238650343447)) (lf 12282282134) (lf 68725987057741) (lf 3178785)) (node (node (lf 6375858207) (lf 126458467762266) (lf 6375858207) (lf 6375858207)) (lf 141300197744817) (lf 1603340847549022244) (lf 3260747)) (node (lf 127005875314855) (lf 113813212455107) (lf 1135039063399415980) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 10201636888) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 14027432133) (lf 132507192058063)) (node (node (lf 927837191354318982) (lf 12080783412) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 14899789974) (lf 1157563658807279808)) (node (node (lf 10330428900450345598984) (lf 109963377180726) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11584834534455803985946) (lf 6510338139) (lf 3309867)) (node (lf 7084274890716363292816) (lf 111063963566275) (lf 132506789159081) (lf 3490139))) (node (node (node (lf 565253) (lf 14630821978) (lf 565253) (lf 565253)) (lf 3288703019) (lf 7449862223) (lf 132507192107217)) (node (node (lf 82814444134824463330082835) (lf 15436226662) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 29140480991253) (lf 16711950537) (lf 3195149)) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 53332690051105) (lf 3178809)) (node (lf 29139809902627) (lf 1630279) (lf 13355938164155175485482) (lf 3539301))) (node (node (node (lf 110512261243017) (lf 11275395112) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 62128917192781) (lf 17181909224)) (node (node (lf 83418980840616371454885892) (lf 123155503644696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1499191) (lf 53332555817045) (lf 3277079)) (node (node (lf 14832378013) (lf 128656283091016) (lf 14832378013) (lf 14832378013)) (lf 4228309023) (lf 811075) (lf 3227973)) (node (lf 56627600613411) (lf 1477224663142154248) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 918828892453732484) (lf 15033491552) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 6107586579) (lf 1153060608667254972)) (node (node (lf 10671562903) (lf 16644374568) (lf 10671562903) (lf 10671562903)) (lf 31339772813337) (lf 105180088500219139439820828) (lf 3359011)) (node (node (lf 10671579287) (lf 138553095848026) (lf 10671579287) (lf 10671579287)) (lf 869299194305052832) (lf 1612349146651181094) (lf 3211601)) (node (lf 8486285992611741450374) (lf 120410416439491) (lf 62129856929895) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 12080685108) (lf 1597573) (lf 1597573)) (lf 32438613270563) (lf 15906480325) (lf 1080995317913600174)) (node (node (lf 663569) (lf 12483436602) (lf 663569) (lf 663569)) (lf 3557187619) (lf 1745049) (lf 3219847)) (node (node (lf 10805780629) (lf 126456051843126) (lf 10805780629) (lf 10805780629)) (lf 1548349) (lf 6376087631) (lf 3244337)) (node (lf 2885984291) (lf 4899512387) (lf 1117024664621220008) (lf 3342687))) (node (node (node (lf 1613957) (lf 15436128358) (lf 1613957) (lf 1613957)) (lf 7315267629) (lf 13893198023) (lf 132506789224625)) (node (node (lf 84672462880915) (lf 16107315312) (lf 84672462880915) (lf 84672462880915)) (lf 33538661720085) (lf 1117015867118911640) (lf 3326221)) (node (node (lf 6241361947) (lf 14228652116) (lf 6241361947) (lf 6241361947)) (lf 139101174472885) (lf 1585320401457348640) (lf 3391803)) (node (lf 3020234789) (lf 12027736546106338197510) (lf 7584194667) (lf 3457383))) (node (node (node (lf 630801) (lf 12214919222) (lf 630801) (lf 630801)) (lf 7449485359) (lf 101553901350691461298487312) (lf 1925339)) (node (node (lf 99516339658901) (lf 16644243480) (lf 99516339658901) (lf 99516339658901)) (lf 34638307581975) (lf 51133398294605) (lf 3490073)) (node (node (lf 2214846491) (lf 119860995244116) (lf 2214846491) (lf 2214846491)) (lf 106115691405471) (lf 6913024035) (lf 3342663)) (node (lf 56628540137507) (lf 15638012101) (lf 139104396091627) (lf 3359091))) (node (node (node (lf 385055) (lf 15704580202) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 51132995624981) (lf 25636356158)) (node (node (lf 12282159251) (lf 12886376500) (lf 12282159251) (lf 12282159251)) (lf 1405154423310975000) (lf 121510733455565) (lf 3227941)) (node (node (lf 8191210140627843104918) (lf 16644833376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620231053472) (lf 130857454854310) (lf 3227987)) (node (lf 31339370061861) (lf 5436448843) (lf 7584211023) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 12483338298) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 5436465227) (lf 62129856716849)) (node (node (lf 1712273) (lf 13422960712) (lf 1712273) (lf 1712273)) (lf 3691405331) (lf 2040009) (lf 3416479)) (node (node (lf 50031738740763) (lf 138550679928886) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860077) (lf 123710025195727) (lf 3424565)) (node (lf 3422871587) (lf 46734412161093) (lf 61030211084331) (lf 3473761))) (node (node (node (lf 581639) (lf 16107217008) (lf 581639) (lf 581639)) (lf 90673421238059478307651620) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 46731190509587) (lf 16912621692) (lf 46731190509587) (lf 46731190509587)) (lf 11363464594523139899412) (lf 52232909905947) (lf 3260687)) (node (node (lf 4093878293) (lf 15705047146) (lf 4093878293) (lf 4093878293)) (lf 9298010295745849426076) (lf 123710025212065) (lf 3522875)) (node (lf 99517145063587) (lf 13893165251) (lf 7315742797) (lf 3441003))) (node (node (node (lf 1417361) (lf 1572999) (lf 1417361) (lf 1417361)) (lf 4228243495) (lf 132505178579145) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 12886278184) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3244315)) (node (node (lf 4228112411) (lf 131955623329876) (lf 4228112411) (lf 4228112411)) (lf 864796144299262110) (lf 7315431461) (lf 3490121)) (node (lf 100616656707747) (lf 58829979639883) (lf 139104127639725) (lf 3506547))) (node (node (node (lf 1433745) (lf 2031751) (lf 1433745) (lf 1433745)) (lf 11216124826914660876304) (lf 1531270608053633044) (lf 141304224751809)) (node (node (lf 18143619768341) (lf 123157382692916) (lf 18143619768341) (lf 18143619768341)) (lf 33539064487979) (lf 139103053717709) (lf 3424553)) (node (node (lf 53328528777241) (lf 16644882534) (lf 53328528777241) (lf 53328528777241)) (lf 5033730115) (lf 136905372803303) (lf 3391829)) (node (lf 10920724715757726105608) (lf 5436448837) (lf 7449960527) (lf 3441023))))) (node (node (node (node (node (lf 548871) (lf 1089543) (lf 548871) (lf 548871)) (lf 128104984289445) (lf 7315628109) (lf 132507192090855)) (node (node (lf 1433759) (lf 11274616849) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 1827015) (lf 141303956250817)) (node (node (lf 10330320810210796666888) (lf 138550545711156) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 32439015923739) (lf 9298167940976811278492) (lf 3195179)) (node (node (lf 106113677893785) (lf 16644964464) (lf 106113677893785) (lf 106113677893785)) (lf 5570650179) (lf 128108608430249) (lf 3359067))) (node (node (node (lf 73733) (lf 14227767301) (lf 73733) (lf 73733)) (lf 1053944579064430763) (lf 6375989323) (lf 1657386792661942320)) (node (node (lf 5570224147) (lf 15033171985) (lf 5570224147) (lf 5570224147)) (lf 31339638579221) (lf 15101239449) (lf 3383707)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 14967070879) (lf 3408183)) (node (lf 11476983971) (lf 117111747289283) (lf 61030076801067) (lf 3424613))) (node (node (node (lf 40134926082057) (lf 10200743943) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 62128917192783) (lf 679987)) (node (node (lf 46732801187861) (lf 109961363914776) (lf 46732801187861) (lf 46732801187861)) (lf 12148048020) (lf 12765570287405265141786) (lf 3277077)) (node (node (lf 12684861595) (lf 119860189937736) (lf 12684861595) (lf 12684861595)) (lf 4228341807) (lf 9445746397716005126304) (lf 3350935)) (node (lf 810742502202318980) (lf 1477224663142154308) (lf 7584194637) (lf 3285391))) (node (node (node (lf 1417373) (lf 14630469639) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 5704933443) (lf 17249050861)) (node (node (lf 10256524826167014998022) (lf 126455112319016) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104465886920854) (lf 68725987057693) (lf 3211553)) (node (node (lf 10805829783) (lf 128657491050586) (lf 10805829783) (lf 10805829783)) (lf 106115557105825) (lf 195720318058532) (lf 3293515)) (node (lf 127005875298467) (lf 120410416455883) (lf 1080994218401956012) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274616837) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 14832771277) (lf 132507192058031)) (node (node (lf 139273) (lf 12214255633) (lf 139273) (lf 139273)) (lf 8855301943827497320592) (lf 1843413) (lf 3162371)) (node (node (lf 10330428900450345582600) (lf 116560447045686) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11584825526706189451290) (lf 53332690034719) (lf 3457325)) (node (lf 8264866511433774596240) (lf 1613893) (lf 136904835670185) (lf 3539291))) (node (node (node (lf 1122437) (lf 15033171973) (lf 1122437) (lf 1122437)) (lf 3020251173) (lf 14027448523) (lf 132507192107185)) (node (node (lf 10134659219) (lf 15704342545) (lf 10134659219) (lf 10134659219)) (lf 33538930286629) (lf 15101141145) (lf 3244301)) (node (node (lf 2214830107) (lf 16644522042) (lf 2214830107) (lf 2214830107)) (lf 103916399665309) (lf 53332689952801) (lf 3211577)) (node (lf 2751766563) (lf 56629748359235) (lf 15906726059) (lf 3359079))) (node (node (node (lf 7379382255801213173892) (lf 12080021511) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719403) (lf 62128917192777) (lf 2072811)) (node (node (lf 99516071190675) (lf 126454038577176) (lf 99516071190675) (lf 99516071190675)) (lf 34638441930791) (lf 53332555817037) (lf 3408153)) (node (node (lf 12684861589) (lf 131954818023496) (lf 12684861589) (lf 12684861589)) (lf 11732412989545260630046) (lf 811043) (lf 3162439)) (node (lf 56628003282983) (lf 1477224663142137864) (lf 8389501005) (lf 3441009))) (node (node (node (lf 253969) (lf 15435874311) (lf 253969) (lf 253969)) (lf 16040452263) (lf 12470404363979179180050) (lf 7449862207)) (node (node (lf 12282175639) (lf 138549740404776) (lf 12282175639) (lf 12282175639)) (lf 31339772715033) (lf 123709890977997) (lf 3391779)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 1153027620231151792) (lf 1612345298024710182) (lf 3244369)) (node (lf 1384489) (lf 129206509461699) (lf 7584211051) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 12214255621) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 1187977) (lf 1572881) (lf 1187977) (lf 1187977)) (lf 3557187603) (lf 1843401) (lf 3227907)) (node (node (lf 10805780617) (lf 128655075131446) (lf 10805780617) (lf 10805780617)) (lf 33539064504365) (lf 6376087583) (lf 3309873)) (node (lf 3422855203) (lf 46734412128323) (lf 1925227) (lf 3375457))) (node (node (node (lf 73735) (lf 15704342533) (lf 73735) (lf 73735)) (lf 4094009381) (lf 16040714443) (lf 9445818464107210014928)) (node (node (lf 1220629) (lf 2031633) (lf 1220629) (lf 1220629)) (lf 11363464596172608782372) (lf 1794139) (lf 3162383)) (node (node (lf 2214830101) (lf 14631305306) (lf 2214830101) (lf 2214830101)) (lf 139101174472877) (lf 12986944728738600452128) (lf 3440955)) (node (lf 3557105701) (lf 127007083520195) (lf 68727060930667) (lf 3506535))) (node (node (node (lf 368669) (lf 12482723847) (lf 368669) (lf 368669)) (lf 3154468903) (lf 132505178595533) (lf 1925307)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835947558) (lf 68725718605909) (lf 3522841)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 106115691372719) (lf 7181459523) (lf 3408201)) (node (lf 56628540203047) (lf 1663051) (lf 132507057873101) (lf 3391859))) (node (node (node (lf 647199) (lf 16107044871) (lf 647199) (lf 647199)) (lf 62125695672361) (lf 46734814781461) (lf 210014103650366)) (node (node (lf 12282224791) (lf 109963242962996) (lf 12282224791) (lf 12282224791)) (lf 1531963) (lf 139103322218709) (lf 3227943)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 1153027620096835744) (lf 1071984270166769830) (lf 3277139)) (node (lf 31338833158153) (lf 5167996997) (lf 7584210991) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 1572869) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 5436465223) (lf 1657386792662171728)) (node (node (lf 1812111379) (lf 14227767313) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 1646745) (lf 3449251)) (node (node (lf 50031738707987) (lf 12886425658) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860061) (lf 123710025195679) (lf 3473717)) (node (lf 6644129827) (lf 5167980613) (lf 59930565173323) (lf 3490145))) (node (node (node (lf 1122439) (lf 2031621) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 8781650092566125297862) (lf 9445818464106941382832)) (node (node (lf 46732801122323) (lf 92369177608216) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608667668) (lf 50033349713947) (lf 3293455)) (node (node (lf 6241361941) (lf 16107700336) (lf 6241361941) (lf 6241361941)) (lf 1564735) (lf 17248821471) (lf 3195197)) (node (lf 99517413531813) (lf 15503777987) (lf 7315742765) (lf 3457387))) (node (node (node (lf 1679505) (lf 13422362631) (lf 1679505) (lf 1679505)) (lf 7449468967) (lf 132506252353741) (lf 208915598770268)) (node (node (lf 7822230220957885309060) (lf 109962437656616) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105015642742935) (lf 53332555767885) (lf 3277083)) (node (node (lf 6375596059) (lf 16644735060) (lf 6375596059) (lf 6375596059)) (lf 860289795624386718) (lf 195720318304324) (lf 3162443)) (node (lf 127004935774371) (lf 58829979607107) (lf 139104396091597) (lf 3539315))) (node (node (node (lf 1695889) (lf 16912449543) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 12544200348022960848916) (lf 141304224686305)) (node (node (lf 13745439023113) (lf 126455917625396) (lf 13745439023113) (lf 13745439023113)) (lf 33539064487963) (lf 139103053717661) (lf 3457321)) (node (node (lf 10625473221738958618640) (lf 138553901154406) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5570601027) (lf 132506789404873) (lf 3424597)) (node (lf 10920724719606218145800) (lf 6241787981) (lf 7449960495) (lf 3473791))))) (node (node (node (node (node (lf 286739) (lf 1089553) (lf 286739) (lf 286739)) (lf 792726454291169416) (lf 14027432139) (lf 132507192090831)) (node (node (lf 1695903) (lf 11275477032) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 1826967) (lf 141303956119745)) (node (node (lf 10330428900450345598996) (lf 102266795671606) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11584834534455804051498) (lf 1826911) (lf 3244331)) (node (node (lf 123708011454621) (lf 138554572243056) (lf 123708011454621) (lf 123708011454621)) (lf 6644392003) (lf 136905372803273) (lf 3391835))) (node (node (node (lf 172037) (lf 14228168788) (lf 172037) (lf 172037)) (lf 1053944579064422562) (lf 7449731147) (lf 1657386792527724592)) (node (node (lf 3422773267) (lf 15033573472) (lf 3422773267) (lf 3422773267)) (lf 33538661834789) (lf 16711852233) (lf 3227913)) (node (node (lf 837756402579759250) (lf 126456320278586) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187757) (lf 1843297) (lf 3424567)) (node (lf 93469629776035) (lf 117111747322053) (lf 13355938164705535475786) (lf 3457381))) (node (node (node (lf 79791760533807327459983364) (lf 10201653272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906349229) (lf 53331750395977) (lf 203416228479026)) (node (node (lf 83417800140907063963435012) (lf 116558433779736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241058964) (lf 999920078253801626) (lf 3211543)) (node (node (lf 10805813397) (lf 123158724870216) (lf 10805813397) (lf 10805813397)) (lf 4228341791) (lf 843875) (lf 3547567)) (node (lf 1368103) (lf 12101424440460528091144) (lf 7584194605) (lf 3309935))) (node (node (node (lf 1679517) (lf 14630838362) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 5704933395) (lf 16980484285)) (node (node (lf 10256632915856606773254) (lf 128654135607336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 104465886920854) (lf 68725718556749) (lf 3244321)) (node (node (lf 12819112095) (lf 131956025983066) (lf 12819112095) (lf 12819112095)) (lf 141300197728433) (lf 1892455) (lf 3342667)) (node (lf 127005875364007) (lf 129206509478091) (lf 1135037413930401964) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 11275378728) (lf 1204357) (lf 1204357)) (lf 1044931881915957384) (lf 15906513101) (lf 131407411994831)) (node (node (lf 270353) (lf 12215001142) (lf 270353) (lf 270353)) (lf 3691421747) (lf 1745097) (lf 3187075)) (node (node (lf 10268893333) (lf 119858981978166) (lf 10268893333) (lf 10268893333)) (lf 11584834533905444192282) (lf 6510338127) (lf 3178801)) (node (lf 1335331) (lf 42336097181763) (lf 1080992019110232232) (lf 3277149))) (node (node (node (lf 1220741) (lf 15033475168) (lf 1220741) (lf 1220741)) (lf 7315234859) (lf 14027448519) (lf 132507057856689)) (node (node (lf 10403094675) (lf 15704662122) (lf 10403094675) (lf 10403094675)) (lf 33538930286613) (lf 16711950489) (lf 3260685)) (node (node (lf 1946378261) (lf 138550948364346) (lf 1946378261) (lf 1946378261)) (lf 106115557138605) (lf 53332555735073) (lf 3277113)) (node (lf 3557072931) (lf 56630151028807) (lf 1071986469458493610) (lf 3408231))) (node (node (node (lf 237585) (lf 12080701492) (lf 237585) (lf 237585)) (lf 3288719399) (lf 101553310987325458780586000) (lf 2072795)) (node (node (lf 99516339626131) (lf 128653061865496) (lf 99516339626131) (lf 99516339626131)) (lf 34638441930775) (lf 68725987057755) (lf 3424537)) (node (node (lf 14832345237) (lf 16644636744) (lf 14832345237) (lf 14832345237)) (lf 106115691405495) (lf 7181492323) (lf 3211591)) (node (lf 56628540153895) (lf 13490512009) (lf 8389500973) (lf 3457393))) (node (node (node (lf 385041) (lf 15436144742) (lf 385041) (lf 385041)) (lf 16040583343) (lf 1744981) (lf 25636487262)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 31339638497305) (lf 139103322218715) (lf 3424547)) (node (node (lf 12819095703) (lf 128657893703776) (lf 12819095703) (lf 12819095703)) (lf 1153027620231151776) (lf 131407143297191) (lf 3342673)) (node (lf 26940786663461) (lf 1053955576194228418) (lf 7584211047) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 12214902838) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 8707854109071898132676) (lf 1974385)) (node (node (lf 1319057) (lf 1573009) (lf 1319057) (lf 1319057)) (lf 3959873587) (lf 2040033) (lf 3326211)) (node (node (lf 1269787) (lf 131953610063926) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 12913153249393756454942) (lf 3375413)) (node (lf 6644080675) (lf 5167947843) (lf 61030211084387) (lf 3408225))) (node (node (node (lf 188423) (lf 15704563818) (lf 188423) (lf 188423)) (lf 7315234853) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 29138736029715) (lf 2031761) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782356) (lf 52233044189211) (lf 3211535)) (node (node (lf 4093911069) (lf 15033958496) (lf 4093911069) (lf 4093911069)) (lf 139101174472861) (lf 1585320401457250336) (lf 3473723)) (node (lf 3557138469) (lf 127007486189767) (lf 62129722712141) (lf 3359083))) (node (node (node (lf 630813) (lf 12483354682) (lf 630813) (lf 630813)) (lf 4228243499) (lf 132505178595529) (lf 1794235)) (node (node (lf 117110136348821) (lf 98967321215016) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835947542) (lf 51133398294557) (lf 3162395)) (node (node (lf 6375612447) (lf 126458065109076) (lf 6375612447) (lf 6375612447)) (lf 106115691372703) (lf 7315677253) (lf 3424585)) (node (lf 88858040197222780681601030) (lf 58829040083011) (lf 132507057873069) (lf 3424627))) (node (node (node (lf 9961593105864873607174) (lf 16107233392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 1531274456545771588) (lf 210014103650366)) (node (node (lf 6715326495144419672198) (lf 116560312827956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638710399019) (lf 139103322218701) (lf 3375401)) (node (node (lf 53328528793629) (lf 128658296356966) (lf 53328528793629) (lf 53328528793629)) (lf 1597507) (lf 127558852591782) (lf 3342675)) (node (lf 10920724719606218145828) (lf 6241755211) (lf 7449960551) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 1572997) (lf 1597603) (lf 1597603)) (lf 10994736881380318609451) (lf 6376005711) (lf 1657386792662171696)) (node (node (lf 3422724115) (lf 14228267092) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 2039961) (lf 3482023)) (node (node (lf 10404224882845128286226) (lf 109963645616186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810925) (lf 15101321423) (lf 3506485)) (node (lf 87650737709102135901454371) (lf 5704851525) (lf 59930565173291) (lf 3514795))) (node (node (node (lf 1237127) (lf 2031749) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 12765570287955625001034) (lf 3326223)) (node (node (lf 6241624093) (lf 2031808) (lf 6241624093) (lf 6241624093)) (lf 34638576148527) (lf 17248821469) (lf 3277117)) (node (lf 774711505958748292) (lf 15503843527) (lf 68726792478797) (lf 3506539))) (node (node (node (lf 1286277) (lf 13422878792) (lf 1286277) (lf 1286277)) (lf 7449600047) (lf 132506252353737) (lf 208915598770236)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 12752183462) (lf 68725987057749) (lf 3490077)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 106115691421857) (lf 195720318304292) (lf 3195211)) (node (lf 100617059377319) (lf 12175256455500821782594) (lf 139104396091565) (lf 3252619))) (node (node (node (lf 1302663) (lf 16912539772) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 1531274456545656852) (lf 141304224686273)) (node (node (lf 31338296188951) (lf 128654940913716) (lf 31338296188951) (lf 31338296188951)) (lf 34638576115755) (lf 9298167940976811344076) (lf 3506473)) (node (node (lf 10625756950164884652048) (lf 131957099724906) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 6644342851) (lf 132506789404841) (lf 3473749)) (node (lf 10920724719606218129416) (lf 7315529805) (lf 7449927759) (lf 3506559))))) (node (node (node (node (node (lf 548883) (lf 10200743941) (lf 548883) (lf 548883)) (lf 1044931881915957412) (lf 15906480331) (lf 132507192090799)) (node (node (lf 1695919) (lf 12080021521) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 1630359) (lf 141303419248833)) (node (node (lf 10330428896601853558792) (lf 12886392886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11584834534455804051482) (lf 53332690034767) (lf 3260715)) (node (node (lf 123708011454617) (lf 16913465468) (lf 123708011454617) (lf 123708011454617)) (lf 13624729795) (lf 136905372803241) (lf 3440987))) (node (node (node (lf 303109) (lf 14630469637) (lf 303109) (lf 303109)) (lf 1417261) (lf 6375989319) (lf 141303419363565)) (node (node (lf 5570256915) (lf 15435874321) (lf 5570256915) (lf 5570256915)) (lf 33538661834773) (lf 16711852185) (lf 3178765)) (node (node (lf 981871590655615122) (lf 128655343566906) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 53332690051153) (lf 3473719)) (node (lf 1351717) (lf 918844288368394372) (lf 13355938164705535475754) (lf 3506533))) (node (node (node (lf 79791760605864921497911300) (lf 11274616839) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486564) (lf 62127843418185) (lf 17249018089)) (node (node (lf 83418980732527781374738436) (lf 119856968712216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366241058964) (lf 1810525) (lf 3227927)) (node (node (lf 12684894365) (lf 126457259802696) (lf 12684894365) (lf 12684894365)) (lf 4228309039) (lf 876643) (lf 3195205)) (node (lf 30239321546787) (lf 1477220814650114056) (lf 68727060930637) (lf 3375473))) (node (node (node (lf 1679533) (lf 15033171975) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 6107586627) (lf 16980353213)) (node (node (lf 100615985504407) (lf 131952670539816) (lf 100615985504407) (lf 100615985504407)) (lf 31339772813353) (lf 68725718556701) (lf 3277089)) (node (node (lf 14966595743) (lf 16644784218) (lf 14966595743) (lf 14966595743)) (lf 141300197630113) (lf 1612349146651181126) (lf 3178833)) (node (lf 6715398561535624495238) (lf 120410282221763) (lf 1957999) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 12080021509) (lf 1335429) (lf 1335429)) (lf 1044931881915941000) (lf 14832738501) (lf 131407411994799)) (node (node (lf 401425) (lf 12482723857) (lf 401425) (lf 401425)) (lf 3959857203) (lf 2040021) (lf 3195139)) (node (node (lf 10805780631) (lf 123157516910646) (lf 10805780631) (lf 10805780631)) (lf 855787295844155546) (lf 6510338079) (lf 3211569)) (node (lf 2617548835) (lf 46734143692867) (lf 1117020816129196200) (lf 3318163))) (node (node (node (lf 1351813) (lf 15435874309) (lf 1351813) (lf 1351813)) (lf 4094042157) (lf 16040730831) (lf 132507057660081)) (node (node (lf 10403111059) (lf 16107044881) (lf 10403111059) (lf 10403111059)) (lf 31339638464533) (lf 16711753881) (lf 3293453)) (node (node (lf 4093878299) (lf 13423345736) (lf 4093878299) (lf 4093878299)) (lf 106115557138589) (lf 1585320401457348688) (lf 3359035)) (node (lf 29140078370853) (lf 12027628456416746422278) (lf 1941613) (lf 3424615))) (node (node (node (lf 368657) (lf 12214255623) (lf 368657) (lf 368657)) (lf 4228259887) (lf 101553901283135817486237712) (lf 2072763)) (node (node (lf 117110136283283) (lf 131951596797976) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680295) (lf 53332555816989) (lf 3473689)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 106115691405487) (lf 6913024067) (lf 3227975)) (node (lf 56628003266595) (lf 14027399365) (lf 110016824881924623630434348) (lf 3482023))) (node (node (node (lf 647185) (lf 15704342535) (lf 647185) (lf 647185)) (lf 1450033) (lf 51132995625029) (lf 25636487230)) (node (node (lf 10671546515) (lf 102266661453876) (lf 10671546515) (lf 10671546515)) (lf 1405154423445192728) (lf 123709890977949) (lf 3457315)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 9445602264933595480224) (lf 130857454854342) (lf 3162451)) (node (lf 31338833174537) (lf 1679437) (lf 62129856897071) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 12482723845) (lf 1597575) (lf 1597575)) (lf 58827831861283) (lf 1695823) (lf 62129856946257)) (node (node (lf 1450129) (lf 13422362641) (lf 1450129) (lf 1450129)) (lf 3691405347) (lf 1843353) (lf 3350935)) (node (node (lf 50031738724379) (lf 16644489270) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 15101321435) (lf 3391797)) (node (lf 2886000675) (lf 5704818755) (lf 61030211084363) (lf 3440993))) (node (node (node (lf 319495) (lf 16107044869) (lf 319495) (lf 319495)) (lf 7315365933) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 46730922074131) (lf 16912449553) (lf 46730922074131) (lf 46730922074131)) (lf 11363446580124630417428) (lf 51133398278171) (lf 3244303)) (node (node (lf 6241394717) (lf 15436611686) (lf 6241394717) (lf 6241394717)) (lf 9298023808194401632412) (lf 1585320401323032608) (lf 3506491)) (node (lf 88253503491431971867082756) (lf 15503794375) (lf 8389501035) (lf 3391851))) (node (node (node (lf 9887797121271134814212) (lf 1572871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468971) (lf 132506252353743) (lf 138554170359994)) (node (node (lf 6641530511650192507012) (lf 102265856147496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437233557518980268054) (lf 68725718605901) (lf 3195163)) (node (node (lf 2080595991) (lf 128657088397396) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 7315677221) (lf 3457353)) (node (lf 88859811084653856798556166) (lf 58829979623499) (lf 139104127639757) (lf 3473779))) (node (node (node (lf 1302673) (lf 2031623) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 1531274456545771540) (lf 141304224751857)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (lf 34638710399003) (lf 139103322218653) (lf 3408169)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 4765294659) (lf 130857387475110) (lf 3375445)) (node (lf 10920688686960707141640) (lf 7315497035) (lf 61030076833871) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 13422362629) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 5570207763) (lf 14630469649) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 15101239497) (lf 3514795)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810909) (lf 15101321375) (lf 3522869)) (node (lf 11208532131) (lf 5704884293) (lf 59930564976683) (lf 3375461))) (node (node (node (lf 1368199) (lf 16912449541) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 53331750412361) (lf 811091)) (node (node (lf 46731190542357) (lf 102264782405656) (lf 46731190542357) (lf 46731190542357)) (lf 12617949348) (lf 12765570287955625000986) (lf 3473683)) (node (node (lf 85837127663781805736280084) (lf 16913006716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576148511) (lf 15101304993) (lf 3309885)) (node (lf 810740302977712260) (lf 1646665) (lf 68726792478765) (lf 3342701))) (node (node (node (lf 1417349) (lf 14227767303) (lf 1417349) (lf 1417349)) (lf 11879702699) (lf 8265082710607389065360) (lf 208915598639164)) (node (node (lf 30238247673875) (lf 119858042454056) (lf 30238247673875) (lf 30238247673875)) (lf 12752183446) (lf 53332555767837) (lf 3522845)) (node (node (lf 6375596055) (lf 123159932829786) (lf 6375596055) (lf 6375596055)) (lf 141300197744829) (lf 195719646969892) (lf 3244363)) (node (lf 127005338443943) (lf 12175328513094859710530) (lf 1135039063399416012) (lf 3449251))) (node (node (node (lf 1433735) (lf 10200743953) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 14832803989) (lf 141304224555201)) (node (node (lf 18143619751945) (lf 131953475846196) (lf 18143619751945) (lf 18143619751945)) (lf 34638576115739) (lf 8265136760400524181660) (lf 3522857)) (node (node (lf 106113677910169) (lf 16644915306) (lf 106113677910169) (lf 106113677910169)) (lf 5033746499) (lf 136904835915977) (lf 3490133)) (node (lf 97318121824421) (lf 6241755205) (lf 7449927727) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1faa4c4c1b90585 0x263632d898b8d36 0x1ad24c7c6b500e9 0x2c03a868f0fc6) (w 0x264e0e881d31323 0x19ba4cac39d1289 0x175c03449978682 0x1fd439045d78bb2)) (q (w 0x1a2c3f086a68bb3 0x2666005872180ae 0x15a2345c68b0015 0x1a44354499b8bd2) (w 0x1ad44cfc057133b 0x2c0da87209343 0x268e35187768e43 0xb4a4cac99512a5))) (q (q (w 0x1a743d249a5839a 0x11da4d4c55b134f 0x1f3c3d849ab8166 0x232406088f8935b) (w 0x26c63fa86f4935f 0x2224d9c5470b51 0x1fd43da49b584da 0x151c2db85a48f6b)) (q (w 0x76c2c08574936f 0x151c2d885a69373 0x26d621b89b49377 0x2a4dec24b0431) (w 0x1a46348868f0a92 0x15724dfc4610c89 0xe742af49c18a8a 0x27163fa87aa9387)))) (q (q (q (w 0x271e14783170565 0xdca383c7c30e0d 0x118441149c98662 0x273606e82e09397) (w 0x15d23a7c7dd0e9d 0x1a0c32449cf876e 0x274e3ef87f893a3 0xada3acc69f0eb1)) (q (w 0x1cba4eac027004a 0x275e182872f8d46 0x1bca4ecc6790c91 0x15142af46f38fba) (w 0x27761d6856693b7 0x1fca4efc4cd0cbd 0x269c38d49e18fea 0x279615b855f13c7))) (q (q (w 0x1c724f3c7e90ef1 0x27ae3bf89e98f3a 0x1f3c3be49ed856e 0x27c623c89ef8f4a) (w 0x1a7c3bf49f38abe 0x1a24fac4790d3f 0xa1c10649f78666 0x1c7e350871e93f3)) (q (w 0xb824fdc28706e5 0x193441f49fd83c2 0x27fe26484dd104e 0x123c06c4a0188fa) (w 0x67c15f82c3065e 0xb7c13481e90032 0x2006400802105c2 0x204a501c7e90fcd))))) (q (q (q (q (w 0x6841104a0585be 0x281e2c086488443 0x1bea504c4dd08f9 0x1f1c30e46fb8d3a) (w 0xdc2505c7f30d46 0xcc41b64a0d850e 0x28462c38836941f 0x1ad436bc7e30dad)) (q (w 0x19ba509c075023e 0x202a50ac6710852 0x15e42c3882f039a 0x1b563f086d4942f) (w 0x1b4250cc9d30cdd 0x177403446d18f3a 0x28763f487a09437 0x112c41b4a1f8ea6))) (q (q (w 0xa40118a170796 0x28863f48716942f 0x19d2511c41f0cd9 0x1fca512c5110bf2) (w 0x1a6c3cb49a39346 0x11f4225877b0a6e 0x28a61348088944f 0xaec515ca210d95)) (q (w 0x9c01280230216 0x28be4f08792945b 0xedc2b74a318cda 0x28d60f085709467) (w 0x15a251bc34d05bd 0x15aa51cc5450bda 0x15142b34a3b8a8a 0x262c3bd4a3d8bda)))) (q (q (q (w 0x29064c58718947f 0x18f250dc5db1435 0x9c4ed4a438bb6 0x14343394a458052) (w 0x29264f889c2948f 0x1e7a525ca410cbd 0x1f7c37c4a4d93c2 0x293e2fe866c8df3)) (q (w 0x1222350c6a10dfd 0x294628286ff8752 0x14ba529c5c10cb5 0x1d4c3ca83c514a2) (w 0x112c23e87790d32 0x1a0c41f883709ba 0x208c40f881b0cf2 0x125424784991056))) (q (q (w 0x37401480250046 0x1a643bc8a0094a3 0xf2a52ac10b0d96 0x8c52a452d8a5a) (w 0xf1252ac029004a 0x19c4282852b0dfe 0x1a8c34c87f30ea6 0x27fc23e87770ef2)) (q (w 0xa4012802314aa 0x123c4118499103e 0x203a1e2c4951056 0x112c50846ff851a) (w 0x285c0fc83cb1016 0x1bdc01480270046 0x2802508c6490ea6 0x2812500c029004a)))))) (q (q (q (q (q (w 0x28043bc86991422 0x208c40f83c50676 0x125424784991056 0x1e521e2c0dd14a2) (w 0x289a500c7790fd2 0x1a0c41f883709ba 0x206c01480250cf2 0x12644158823103e)) (q (w 0xf2a502c495091e 0x20dc2258a45143e 0x204a508c82f0b0e 0x15e4405880105d6) (w 0xf2c22588370b0e 0x11f43bc86990ea6 0xa4012802313fe 0x208c24a882b01ee))) (q (q (w 0x206c24c881f091e 0x281c50848018c92 0x200440782ed1016 0x20ac01480230c92) (w 0x281424c881f092a 0xf1606e83c501fa 0x1af2400c317060d 0x1e4434bc0750d2e)) (q (w 0x1e4619182be8d7b 0x27fe01480251411 0x288a502c32306d9 0xf1441d4a09883a) (w 0x28462e0865c878b 0x1d0239dc7e30e75 0x1d41a586b90f86 0x1d064e2879e8697)))) (q (q (q (w 0x1bda4d1c9a30cd9 0x12744034a178fd2 0x288e41d83c5143f 0x196c513c9e10fc9) (w 0x1a8c3f9867494a3 0x1a743d2855e94ab 0x16dc419469d8efa 0x295e19d86708f4b)) (q (w 0x1d5a52cc6090add 0xa1c1b547578f9e 0x1c5e50b871694b7 0x15ba50bc63f1385) (w 0xcc41604a5d876a 0x58c0b6836e94bf 0x298e284896694c3 0x10c0854a658c9a))) (q (q (w 0x12544a24a6785da 0x13dc2f24a698932 0x2962535c41300d2 0xcd44fb4a59877a) (w 0x29b60f0820c93ef 0x1f9435187f3132d 0x180c4bf4a6f8cbe 0x29c62a2854712f2)) (q (w 0x1d6a539c19f0585 0xf5c4cc475b8fc2 0x12f408b811b07b6 0x29d61098217097e) (w 0x180435d878f0f89 0x27bc23a47c580ea 0x29e61ce8a778ab6 0x156c53dc98d0f45))))) (q (q (q (q (w 0xad253fc39d14fb 0x16dc32d4a818182 0x1a2e346868a9507 0x11da346c39d0ab5) (w 0x1a9c02b4a858182 0x24c2c3820e8d4f 0x17d42b44a87812e 0x69c54388b49513)) (q (w 0x2a2e05e82b4950f 0xf72309c6130c71 0x2a362d485a707ee 0x25c049858b041d) (w 0x2a46247889c951f 0x22d45478899073a 0x16c43d081a70ab6 0x22b42a38a871162))) (q (q (w 0x26864d080748f43 0x2a1e22585eb0c35 0x156a347c7e30d1d 0x15ba547c5470b62) (w 0x28643924a938bce 0xc4415f4a1985a6 0x16dc32e4a958cba 0x2a6605982c2952f)) (q (w 0x15e454dc6770c91 0x16e41cf855a953b 0xcc444a4a9f8a8e 0x6cc44481a7057e) (w 0x2662550c7a1110a 0x2a52551c46308ca 0x22b455088b90b6e 0x6cc44487e7034e)))) (q (q (q (w 0x196a3d0c7a1110a 0x16dc3304a9589ba 0x2a961cd855a9543 0x186a553c44b0c49) (w 0x262c3d14aa98896 0x22c44cd88a89317 0x83c0e285870b02 0x24e04b8093040a)) (q (w 0x15a40f6c1ed0c39 0x16dc44285470bd2 0x184c458499b9152 0x25c03d80791336) (w 0x1f243d688ad0132 0x22d432387a10d32 0x266e14a82d48c27 0x17ac555c33b0cdd))) (q (q (w 0x179430985791162 0xdcc1b883311172 0x25402d80590c8e 0x6cc44487f7012e) (w 0x1eb445a8093110a 0x69c2a387a10d32 0x126444c4059915a 0x17ac30d844b00b7)) (q (w 0x1a0c45840938b62 0x192434288a50126 0x1a6445a87c900b2 0x2a5a02cc8ad0f42) (w 0x16444a40939316 0x1a6c3d1855c80b3 0x159a309c7eb0bcb 0x1e7c2ae47a18bea))))))) (q (q (q (q (q (q (w 0x2abe3f986a3155b 0x2ac6346839d13e1 0x19b2559c5470ab9 0x15da55ac5eb155e) (w 0x16c455a4ab783c6 0x17ac3364ab58a8e 0x2aee1ce84749573 0x276a55ec1b3056d)) (q (w 0xc4432f4abf8366 0x1a8c3e886449583 0x15140e885689587 0x25c04a89c8958b) (w 0xacc4f189c29393 0x1f7c3d74ac78366 0x1c92565c7f91593 0x2b363fc87258fbe))) (q (q (w 0x15a2567c44b0a5d 0x30415b4ad1839a 0x1a643bc8aba95a7 0x1fe433647798f2a) (w 0x270234dc7af0d36 0x280c3ca4ad58366 0x2b66298865f15af 0x19b256dc34d1121)) (q (w 0x2b7e32d8add944e 0x1f1a570ca270cbd 0x2b963f98ae38fea 0x26c43e84ae78c36) (w 0x196a3e8c64503f2 0x196a34cc6990fce 0x1a8e3d586a30fca 0x197a06ec0dd0161)))) (q (q (q (w 0x292c15949b1862e 0x2ba62d8855c9497 0x1e6a575c5b30cb5 0x28bc298479b8f3a) (w 0x2bb62f38638945f 0x1ae43e186e702f5 0x1ec42b34aef80ea 0x15e432447b18f9e)) (q (w 0x1ade35b807495e3 0xad2579c5b11565 0x1f324f4c77f13d2 0x1fec3118af58f9e) (w 0x17ac5738ab895ef 0x2bee19d82dc95f3 0x16dc31b86031159 0x2bf604c80970b5e))) (q (q (w 0x191433689d30fa9 0xdc24e9c5450bda 0x2bfe04b80950676 0x17d431c85d11159) (w 0x2c0604c80970bce 0x2c0e225839d0785 0xb72582c39d08f9 0x17043464b07838a)) (q (w 0x3d4244468d8a8a 0x186a584c01b0776 0x4d42984b0b8b82 0x1d563ef8754961b) (w 0x1a8c51e4b0f8fd6 0x1ec43fd46a38b82 0x2c463ef86cc8f63 0x196a589c7df0f45))))) (q (q (q (q (w 0x27bc2ad46138c26 0x186c34c87c8962b 0x26364c6877a8d33 0x2c661ce8b1788ea) (w 0x2c623bdc7df0ef5 0x1a7423a4b198b82 0x2c6e14782b28d3b 0x12023e0c7e10f81)) (q (w 0x156a58ec02d0062 0xaca3a0c5670e82 0x26a43eb4b1f93c6 0x1ace3f086b29353) (w 0x2c862a2854712e9 0x2c8e0d98b1f15a9 0x26a61ce89a9137d 0x2c96147828d1209))) (q (q (w 0x6cc593c39d0d39 0x2cae2308aba9653 0x1dfc4df879d0fb1 0x26fe01f8a288eff) (w 0x1912514c3c10a5d 0x118453b47d38fa6 0x161c3244a77873a 0x29e62a28a78965b)) (q (w 0xb7a597c40d08bd 0x362073c35501ce 0x2cc616182bf0296 0x2cce27a84f700d1) (w 0x2cd627d84f900d1 0x197a573cae7132d 0x1fac3cb84e3161a 0x19403185e2961b)))) (q (q (q (w 0x2ce64cb8906966f 0x2cee14a8341060d 0x257459ec64b12ad 0xb7259fc5c10b62) (w 0x15241d04b4183c2 0x1d2a5a1c55d0ac6 0x19c2f0474b8fc2 0x280c3e445df8bbe)) (q (w 0x2d1630e85e18cba 0x18ea5a3c5450ad1 0x255a5a4c68708ba 0x17044ac4b4b8ca6) (w 0x2d3e1f58388969b 0xdc41b581470315 0x1eaa100c6470402 0x28e430d87ab95c6))) (q (q (w 0x256422585ed167e 0x254c10086490d06 0x3cc24c8941092a 0x7140f0895512b6) (w 0x227451b80eb05ba 0x2b8e188865c8403 0x256a59fcb2d12b1 0x16c45a54b518932)) (q (w 0x2d562fa866c96a7 0x289c32e4b578a12 0x2d6e266865a96b3 0x255a5aec3a90add) (w 0x1f8c3a34b5f8b62 0x93c12682d28e8f 0x1aac3ee874896c3 0x1c3a3a4c0570742)))))) (q (q (q (q (q (w 0x9d44cec057133a 0x2d962668aea96c7 0xdba347c68f0015 0x17ac5a54b67830a) (w 0x25525a5c68312b2 0x1a25b4c5ed140e 0x18ec1938325081a 0x161c143863506d6)) (q (w 0x179c5a58b6912b2 0x2baa206c89d104a 0x133444ecab9144e 0x194c4a889570a12) (w 0x25644ae89530caa 0x2d2e34186790d0a 0xdaa2f0c5e10c35 0x2da619187910406))) (q (q (w 0xac429482d10209 0x197432d866f0cda 0x1f9c3f9855d1472 0x1fd43d186cd0f5e) (w 0x1f243e387df0fd2 0x15142e0861b0f96 0x254a158c44b05d2 0x23d415882d1892a)) (q (w 0x23142c08b6912aa 0x2d2c327895d093a 0x8044858941081a 0x2cfc5a5864916a2) (w 0x1f3458542019696 0x10363fd82b18f9e 0x1972366c4cd12a1 0x1f9c50847f38b66)))) (q (q (q (w 0x18fc2ad47e78fd2 0x15c3c786ae967f 0x2d462e08aa68d5f 0x2da605e831f0569) (w 0xd245b5c50f0ce1 0x97412d82d296db 0xc74270805696df 0x2dc632e865b063e)) (q (w 0x138c5b9c31f0cbd 0x806100895a96eb 0x1a2359c6b300e9 0x4122eac5d30baa) (w 0x116c2a14b77816a 0x16fc2de805696f3 0x1ad43f186a916e2 0x1aa65ba85f900ea))) (q (q (w 0x1c6235ac7e90f6d 0x1f3c3dd47198fbe 0x1eee5a5895a8f6f 0x28f45a5c3c10c35) (w 0x1e8c3d787cd0ab6 0x1fe43fd87df0f9e 0x8042f6833b0cde 0x2502100cb530a8a)) (q (w 0x25644ad82010932 0x10bc31e420192aa 0x1eec596442f8c6a 0x60c1b942018402) (w 0x806100895a8f47 0x256c10087bb140d 0x1ebe1de85768403 0x6f20dfc02f037d))))) (q (q (q (q (w 0xbc0e041bd805e 0xc601883a68383 0x70a0f4c03f03d1 0x25c14541c3805e) (w 0x36e01680da8517 0x3d20f3c03f03cd 0x1044da40f5807a 0x62e04a818a874f)) (q (w 0x12a3ddc2291379 0x2540c4404b8076 0xa2604b82888313 0x35a06cc02d01b1) (w 0x26422f40d7805a 0x1f3604c8b2e88bf 0x3124dac6791391 0x8c02340c5804a))) (q (q (w 0x113e048844e808f 0x112228c09108a1 0x24422640458046 0xe8601483a0889b) (w 0xeba1d8c0390761 0xdc0ea43af8072 0x75e01b81d683ab 0x6da072c03501c9)) (q (w 0x23c13a41b7804e 0x32601280c884eb 0x5f2063c025018d 0x2340bd417d811a) (w 0x9e6047827882f7 0x38a13bc08f04ed 0x5c58440e3806a 0x264e01b8992937b)))) (q (q (q (w 0x184a3a0c5450e81 0x151c4d446138b82 0x1a4e349800a9393 0x15a005c6950015) (w 0x1aac02b46958d5a 0x15e35880568d57 0x1d2356c6b900e9 0x1afc05440758d76)) (q (w 0x1ac636e813e8153 0x67209fc6df027d 0x1bb40ce46b98dd2 0x1afe375819c8d77) (w 0x8e20cec6ef0339 0x1dc423542398e16 0x1b7e3ba846a8dbb 0x11aa374c76f08d5))) (q (q (w 0x1f5c322446b8ee6 0x1bb63ea86448dd7 0x1912377c7d90c89 0x1f3c0ce46458fb6) (w 0x8e63e78238833b 0x1ac2385c79d0f11 0x1d1436946b18f3a 0x1ce63a287388da7)) (q (w 0x1e0a09fc745027d 0x1fd435c47458fea 0x1cc63f487308d73 0x1afa3b7c7e90f09) (w 0x1fa43e946bf8fd2 0x1aee3ef86ba8ee3 0x1c02376c7df0dd9 0x1f8437447018fc2)))))))) (q (q (q (q (q (q (q (w 0x1c0e3f187028dd3 0x1a923aec7e30eb9 0x1f7436046a58fba 0x1b1e3ee86c68d83) (w 0x1a4a378c7dd0de1 0x1f7436e46938fba 0x1d863e187608dbb 0x1ab234ac7c30d29)) (q (w 0x1e3c3b146ad8f86 0x1d63c780748ec7 0x15a005c7430015 0xf400f40578e86) (w 0x206040801e807b 0x7a01dc03b003d 0x10400f403f807e 0x1f603e801e8083))) (q (q (w 0x7a03fc07f003d 0x215400f474390ca 0x1dd6424801e8ee7 0x7a3c1c86d003d) (w 0x213400f4785908a 0x1e3e42e801e8f13 0x7a3cec871003d 0x21a400f47c390f2)) (q (w 0x1f4e43e801e8f9f 0x7a3eac851003d 0x218400f47d790b2 0x7e43a801e8fb3) (w 0x222009c0130111 0x5c0444015802a 0x11e0198046802f 0x11a022c0330089)))) (q (q (q (w 0x22c02240478116 0x12e015804a808b 0x1d0a01dc02b0075 0x20643b940899052) (w 0x1dce40687748e87 0x1e123bac8310f05 0x20443c447839012 0x1e26410878e8f0b)) (q (w 0x1f0a3c7c8350f39 0x20b43e7479d907a 0x1f3e42087d28f87 0x1f5a3e9c8150fa9) (w 0x20943ec47d5903a 0x7e41c801e8faf 0x24823ecc1b11381 0x1f6e32d8923099a))) (q (q (w 0xb0c16082410379 0x1f7e0d989c68fbb 0x1f86020803f0aed 0x1f7c3f1ca410cb9) (w 0x23da3f4c3170b82 0x197418b88f9099a 0x20d607882de8feb 0x1f6e3ed87f50cb5)) (q (w 0x23a449587e91201 0xbc01682c28feb 0x21261a08670908b 0x21362e085b712f9) (w 0x156a428c5470ab5 0x216659088558b6e 0x212448a8ab91225 0x2186424890690bb))))) (q (q (q (q (w 0x246a432c341120d 0x1534544486190c2 0x21b62bd856e90d3 0x21c648b88491255) (w 0x21d606a832f0581 0xf3e1e783d10c6d 0xf4622484431341 0x21e64b884cd12cd)) (q (w 0x25c243ec29505a5 0x152c4c84a6594ca 0x2c2636b898e9513 0x11dc597c77b0f0d) (w 0x5ec0958133097e 0x14c450486ad0dce 0x2d4e23084c90a5e 0x4645b8c6e102f5))) (q (q (w 0x26c09680c10d16 0x15242a584bf0a62 0x1dbc3cd8b7b88ee 0x1fdc3fe877b0dda) (w 0x2d4c4634b7d8ff2 0x2dfe421887f1192 0x1dc25c0c5491511 0x1a4c3af4b838a8a)) (q (w 0x15144aa4b8587be 0x2e261cf8474970f 0xc4c34586a709b6 0x15242a580c30176) (w 0x28843b882b71636 0x258a5c5c28f13ce 0x2e3e2a38b8d8c96 0x5ec1ef87610dcd)))) (q (q (q (w 0x5ec34a86e68ec3 0x2e4e325896c9723 0x1dc43fb4b958a8e 0x4725ccc849172f) (w 0x29d42d34b099612 0x1dc25cdc7450f6a 0x540444b9d851e 0x228645080170026)) (q (w 0x2e7e048808d0a69 0xdc25d0c44b0791 0x26625d1c26f02e6 0x15e447d4ba58236) (w 0x19b455c85f511fe 0x25945788960974f 0x2ea63368ab90bea 0x7f4126899d04ed))) (q (q (w 0x192c4bf4bab83f2 0xd141a189a0975b 0x2ec6216845e975f 0x19b25d9c64b12f9) (w 0xd0416a4bb58fee 0x3042648476976f 0x17b45188ace9773 0x255c55c89589777)) (q (w 0x2efe3ad86a6977b 0x2f064be844b1291 0x11a423381191321 0x2f160e688689787) (w 0x2f1e18981af0565 0x14ba5e4c0eb05bd 0x7244c84bcb888a 0x5ec29b4bcd8396)))))) (q (q (q (q (q (w 0x2f462338770979f 0x1ba43534bd38aa6 0xd4c0c5836e8dd3 0x91c48b82250106) (w 0x85c35f81bf038e 0x2cd43498285031a 0x260c33486ab09f6 0x22d443b88b3127a)) (q (w 0x12441888315107a 0xa3c1798b1b091e 0x16e42d78a210b26 0x157c014855d0b76) (w 0x13ee0d98547143a 0x123c5eac49111a1 0x13ea5ecc2ed17af 0xdec5ec82b7013e))) (q (q (w 0x287451087710abe 0x6cc55a8547051e 0x1c4c13b81fc89f7 0x25345ea80750086) (w 0x2f6e24788771166 0xd0c1a28b1b0626 0x26825eecbd90ce2 0x2f6a5efc8a710d6)) (q (w 0x1c6c4d3855d0b76 0xd140d9854717ba 0x2f642fc86710686 0x1bdc3fb848d0cda) (w 0x13ee0d98ab509f6 0x13ec284848f12cd 0x2f6e247898689f7 0x85c35f44fb89f6)))) (q (q (q (w 0x16c42258af88d7f 0x2f7624788e895f3 0x123c5d644fb89f6 0xddc1d84bad97b6) (w 0xf241e5874f17b7 0x1efa5f0c0430d6e 0x2eb22e7c5cf00ae 0x11a434944fb89f6)) (q (w 0x13ec24789008f7f 0x13ec247897089f7 0x11dc06088ba89f7 0x10945444bad893a) (w 0x4641c283431513 0x12f4338866d0236 0x1d144f08ac3097e 0x220c1478bad0eee))) (q (q (w 0x132423088471016 0x23a446f850911ba 0x2f8e2bc8954975b 0x2c6c18a83131755) (w 0x16e417687190df2 0x25040218ab50aba 0x226c24e8499118a 0x151c3b884611046)) (q (w 0x1fe458987f7051e 0x118459e4bab8366 0x2e2a5f2c7f70ee2 0x2e7c59e80c11086) (w 0x1e6c3fb863f093a 0xa3c15b89d50ffa 0xa3c5f287f90e32 0x132455d4be58366))))) (q (q (q (q (w 0x23144618abb88c2 0x2f94176849d0932 0x2eae3fc877b1756 0x250a5f2cacf119d) (w 0x1fe458984991386 0x2f2a5c7cb8f0366 0x11943454be789b6 0x2e3c4a84be988c6)) (q (w 0x2e3a5d5cbab171f 0x1bb25c7cbab0a12 0x1184264850916f6 0x256c41d887712ce) (w 0x1fe43bd828f171e 0x1ff43cd87f70ede 0x17d45f18bbc96f7 0x19b43248b3d0b26))) (q (q (w 0x3044f68a84967b 0x230a5c7c2ed13db 0x12645c78b7f0ef2 0xad23bcc1b3093a) (w 0x1d1438f84bf05ee 0x30454287770f02 0x1324230828f05da 0x1184264877896ff)) (q (w 0xd0c1a2828f167a 0x2f2446847798ce2 0x256c4388b7f167b 0x19c419d82f30ef2) (w 0x259c5d48b8c8ef3 0xbb44f247798ef2 0x278c15b48718366 0x2ea624e88c693cb)))) (q (q (q (w 0x18fc238846f10e2 0x2eae24c894290e3 0x1c7434f847d073a 0x6cc17680c1056e) (w 0x142414788711752 0x1b2c5338baa90e3 0x209c17680c11716 0x2ea40d9889f10c6)) (q (w 0x209e43885090a52 0x21c44138b8f1751 0x209e284828f0366 0x259a367c7570d9d) (w 0x1de42848951104e 0xa3c5be477996f6 0x1324230883f10f6 0x127446948278a12))) (q (q (w 0x209c3388b7f10e3 0x25744b489870a12 0x11cc2af47798ef2 0x2dee15b88278c7e) (w 0x267a5c5c28f178d 0x2eb25dec4df09b6 0x23223bcc4fb0ef2 0x2f1e1768bad893a)) (q (w 0xa3c15b80c11759 0x2b0a5f1c1b3178e 0xa3c5f18715172a 0x17ac4cb4b9591c2) (w 0x11845ca897297c7 0x13ec3bc895312be 0x2fae301856e972b 0x1de63bc8b9512e1))))))) (q (q (q (q (q (q (w 0xe7c08d84191709 0x151c25f84bd0a5e 0x1e6c23a85490a96 0x1ff43bd86ed0ede) (w 0x132423087f90fee 0x12f42a48a88970b 0x11d43bb87451586 0x22f447980b7073a)) (q (w 0xd141a1849d0932 0x203c5c286710cda 0x118428488871096 0x9cc11c4a898992) (w 0x1a9c22781b10b8a 0xbec20c868b0ece 0xe7c1ce8303022e 0x12fc25e852f072e))) (q (q (w 0x1dec3b7879b08ea 0x1fe43fb87fb0ffa 0xa7414d84c908c2 0x11d41ce88f28473) (w 0x12fc3c3877b0932 0x2a2411c867105fe 0x1424443884b101e 0xf7a11cc4c908c2)) (q (w 0x1a5c56187650a92 0x10941a182ff07e2 0x19c4336852f0232 0x12fc25e8649174e) (w 0x279c3a289e10f2a 0x212c11c84770eee 0x13242308509110e 0x240447a88f911ee)))) (q (q (q (w 0x8e627d877911aa 0x2572181c2571425 0x13ee11c864d091e 0x14ca3bcc1b30ac5) (w 0x10c1e54a1382f6 0xc2c04d811e9513 0x2e1636b87030436 0x2e5615a812d060d)) (q (w 0x2e9e00b8013007d 0x261a0b3c16706dd 0x13ee11c84fb0c9a 0xa3c18a80c30569) (w 0x186c13883d097db 0x12744044bef8c3a 0x2fce0608b0497e3 0x2fd649c85eb1275))) (q (q (w 0x23325fbc39d0ac5 0x12744404bf9893a 0x2ff6504852e97f7 0xe4e231839308e9) (w 0x1a9c5de839f08f9 0x1a9a5ffc6b3131e 0x300623e8be9073e 0x7d6128825b03e9)) (q (w 0x285e1ce8a1708e9 0x7f2601c54712fd 0x2e9a602c08b011e 0x2ab2603c1e3077a) (w 0x193411c4aad9586 0x302e24e89869813 0xdca606c1a3043d 0x299c0fe817304de))))) (q (q (q (q (w 0xbb424c894f0086 0x1a9c5de8392981f 0x1acc4c786b70d26 0xc446074c11838e) (w 0x1c74368871b0df6 0xbb4060828f056e 0x14b45334c0f8366 0x304021839d142e)) (q (w 0x1a7c38d8757134e 0x7f2296c71d0da2 0x253c0218a671746 0x2e8e19d82ed0932) (w 0x2e3a072c0a101c9 0x5e4294811f08ca 0x12644a74b8f82b6 0x263c36b8b8f14ce))) (q (q (w 0x19bc0ad82570a1a 0x2e8c18383050ce2 0x1c6c37d88b710f6 0x1b4438a89e10e5e) (w 0x261c60782b50e3a 0x30414782ed0966 0x118c232868e971f 0x24fc0d98b8e9747)) (q (w 0x30244758c0b11a6 0x25b227dc23909f6 0x25ca5c7c96f0bd6 0x13ee11c84fb0c9a) (w 0x1a3a348c54b0d21 0x2dc1c9c6a70726 0x15144e14c09817e 0x303e2bd8a329817)))) (q (q (q (w 0x23fa609c39d078d 0x240a60ac8fd0bd6 0x8e611c84fb0c9a 0xe4e3598393131d) (w 0xe4c27dc50d17f9 0x2ec43b88b317fb 0x2e2c4ea82b50352 0xa3c18b8b1b17da)) (q (w 0x1c643bd8343068a 0x1e6c3f289e10fd6 0x305e26e89b10fde 0x5ea60cc33b1791) (w 0x8fc37083390252 0x107c1b683710d66 0x14c4336852f02e6 0x306660c88d0883f))) (q (q (w 0x305c60dc2ed122e 0x307647489710682 0x307e43f884317f9 0x1fac3efc7190fbd) (w 0x1374611c9b11843 0x1a4441386ec984b 0x263c0d982b90176 0x13ec24e887f1086)) (q (w 0xd14147831713fe 0x1c643bd8b130686 0x1e6c3f289e10fd6 0xbb426e89b10fde) (w 0x172c4cc4827984a 0x6d45fe4c278b9a 0xad405d89e1035a 0xd141478b1b17da)))))) (q (q (q (q (q (w 0x211c40588830686 0xae40d68ba29853 0x1ca417780c1150a 0xa3c27d86b3131e) (w 0x1ca6423880b1106 0x27843cd88271852 0x1f943f7877b0e32 0xc5c26e89b10fd6)) (q (w 0x209e1a18341068a 0x1b8c0be8a6714d1 0x228c41585cd133e 0xa3c15a871d0da2) (w 0x197427284e7062e 0xad438f87f11362 0xc5c24e88c90182 0x23845e388e1051e))) (q (q (w 0x8e41a28c1d104e 0x119405d8476904f 0x11dc0d48ba2983b 0x30a608f80c30572) (w 0x22cc4c786d7183a 0xa3c18b89ff10ee 0x26c43f587190ef6 0x2ec08f4c2b89ba)) (q (w 0x30b61478bed056a 0x23a4615c4b31855 0x307a617c50d0a1e 0xad40d480c1093a) (w 0xa3c58d8bed1716 0x143c33782570e32 0x307e3bd8c1d0ce2 0x1ab44c786db1851)))) (q (q (q (w 0x30c606182b89853 0x210c6144c338366 0x307c176849d10fe 0x95c38c84b3051e) (w 0x19c4286850f0cde 0x2e8a60fc77b183a 0x30c15c84770322 0x1ab44c786db023e)) (q (w 0x307460f8883108e 0x1c643bd84b313fe 0xc1c3f7879b0fd6 0xa3c397830504ae) (w 0x1434287866f062e 0x26c43f289e10ce2 0x19c412b8c2f09ba 0x278418383050cde))) (q (q (w 0x13744d887e50e5e 0xc1a4ffc28f062e 0x1f9438c872f185a 0x1c5260fc28f0fd6) (w 0x275e5c5822d13ae 0x197427284e70d4e 0x1acc36d8c1f1362 0x307e14783170d5a)) (q (w 0x139461686d50d4d 0x2fb45c589b1060e 0x1fdc38c8a030e62 0x307c50a8c298ff2) (w 0xae2616c28f062e 0x14c0d7811f0176 0xc140cd85a30436 0x1c64376872f060e))))) (q (q (q (q (w 0x30d614787eb0fca 0x219c2598bc71859 0x25c447088a31056 0x30de3ef8732985b) (w 0xa3c18b8257060a 0x30e4614866e9873 0x228c415828f062e 0x23842598c2d178e)) (q (w 0x30dc1834c2992e2 0x30b6147831702b6 0x19c461bc7df0ff1 0x25c46148bc7185a) (w 0x8e441389ff11c2 0x28240bd8534904f 0x2f1e248895a93ff 0x1e5c37189ff131d))) (q (q (w 0x2423549ff8ff2 0x17344cf446b800a 0x26c36d811e9853 0xa3c5c582b50d2a) (w 0x2f1e5e388d0985b 0x143410d86a90cd9 0x1abc185898f0e12 0x2e2c61681a9133e)) (q (w 0xd1414783171636 0x26c42708b750686 0x25fa61dc7f90e66 0x267c2df8c3d8ca2) (w 0xd0c1a2850d131e 0x19b43548c3c987f 0x2dd41a18345187e 0xc5c32e89b109c2)))) (q (q (q (w 0x41a61ec8770ff2 0x275461fc71d0da2 0x30f40128023078a 0x22cc3ef828f178e) (w 0x123c42f4bc79842 0xa3c4ea8c3b187b 0x12744624c3b8fd6 0x16fc3288bf89883)) (q (w 0x14344c78a1f133e 0x30a22dfc343068a 0x138418b865d16ea 0x129c4034a1f9362) (w 0x16fc4ff8c41143e 0x19745ba8343068a 0x1fac4d884e1062e 0x217c25388428b7f))) (q (q (w 0x2dda2dfc5bf13ff 0x8b4185811f01ca 0x28b436d86c9133e 0x143429486ad131e) (w 0xd0c1a08345051e 0x123c32889568d93 0x19b41a183450d52 0x8c1e28106943f)) (q (w 0x1b2450f43c5804a 0xc5c32e8b750966 0x30f41e289b109c2 0x30ec38e86d10b7e) (w 0x12cc39987eb0ff2 0x16762ce821a878b 0x28242708b910a69 0x16922dfc50d09f6))))))))) (q (q (q (q (q (q (q (q (w 0x2e141ea85bd0aa6 0x1adc4c78693133e 0xa3c18b850d0cd6 0xf121eac343068a) (w 0x123c44d43c58fbe 0xae21e2cbc7078a 0xd0460d4553835e 0x16f611c8827078a)) (q (w 0xae2364c5f512f1 0x16fc4c747df8366 0x262c32e4a1f933e 0x2dde1768c40945b) (w 0x8e42de848f078a 0x13845e543c5904e 0x2e160da82b88b7b 0x2f2e3f7879b0a61))) (q (q (w 0xf145eecbdd11b9 0xa3c4eb43c5904e 0x1cc4616830693af 0x19bc3fc87f70e32) (w 0x275c4cf898f1872 0xc5c4d8865d09c2 0x306e286850f051e 0xc1433780b50605)) (q (w 0x1cbc4f082b5060e 0x306c3f587e50e32 0x1434287828f062e 0x2dd45208b689853) (w 0x19c46208c291873 0x208c259828f186e 0x2e5261bc85f1136 0x1fac3f287190e5e)))) (q (q (q (w 0x2ddc61b4b9596ea 0x21dc60d4b7792b6 0x424021844e9837 0x20ec60d4c378a6a) (w 0x86c2d98c369837 0x1cc0ab8151018e 0x1da4360870900e2 0x1abc0d4809b185a)) (q (w 0xc1c182899f0d56 0x1e6c4ea8b1b056a 0x1ff458887190e62 0x306c33887f90fee) (w 0x197427089d71166 0x12cc14783171362 0xc4598c289837 0x86c2d186ed0dba))) (q (q (w 0x1b6c3608707018e 0x95c287811f0db2 0x19bc33881a90136 0x2e2c15a8307060a) (w 0x1cbc4f089d51636 0x306c3f587e50e32 0xe259828f062e 0x168e14783171729)) (q (w 0x2ddc2d1848f0005 0x1c1e00a879c8dbb 0x1b765bb8bd90db9 0x1dca5bbc0710435) (w 0x1b745ee4b95802a 0xf164138239078a 0x2e2c118871703f9 0x1a543c641af835e))))) (q (q (q (q (w 0x28ac08544e989d2 0x13a409b813b16d2 0x26c432e8403035e 0x308436ec28f062e) (w 0x129446489450086 0x228c4158971094e 0x129c464471792a6 0x254c38b82ed12e2)) (q (w 0xad438c87328e2f 0x13a4098813b060e 0x26c432e840313ae 0x23823c6c28f062e) (w 0x12cc11c83c50e2e 0x56461643c5904e 0x55c050811e8e2f 0x10941c289908143))) (q (q (w 0x209e60b895a82af 0x25444ebc4cd1845 0x298c3384bd9984a 0x13744d887e513c2) (w 0x26c4513867094c7 0x259a60bc4cd0a12 0x4cc5b849d793ae 0x2e7c27d85310d66)) (q (w 0x2f6424789d696e3 0x308a4ebc3c50472 0x123c4a94bd989a6 0x257c4b88bd91837) (w 0x275e1e2823913ae 0x1bb425e819502ad 0x23725ecc4610176 0x19b44748bd9091e)))) (q (q (q (w 0x1d144f08b1b056a 0xd0c3f587e50e32 0x142460b89b1068a 0x202c42388df099a) (w 0xc5c4eb88e11106 0x202e1e2828f0472 0xf7c0bd83f10a65 0x1a5c35687650dce)) (q (w 0x10942d08385022e 0x1e6c25e84bf0cda 0x1fbc376874513c2 0x14244d887eb0fca) (w 0x21e443b88b308c2 0xd14147895b12ce 0x137436649d78686 0x14bc1fc87608d9b))) (q (q (w 0xe1408b84750a62 0x12f425f84250b42 0xd1414784610dda 0x24c21fcc5090ef6) (w 0xfe444d885f083e 0x1e6c5d485090cda 0x1f943f7874513c2 0x275c36689b10fd6)) (q (w 0xd1419d82f30cb2 0x8e41e28bd70686 0x25c21fcc80b05da 0xbb41fc8761975a) (w 0x2ea44b343f99016 0xbb41fc8761182e 0xfe640583c50472 0x14242308a85083d)))))) (q (q (q (q (q (w 0x1dec4f0879b17ba 0x1fac3f287ef11b2 0x26c419d83450686 0x211c46f84cd182e) (w 0x19641fc88e11106 0xf161e282f30472 0xfe64c785cb133d 0x172c0d58aa308e9)) (q (w 0x23f220fca17073a 0x19b42fc87618ca2 0x1434298879313c2 0x5cc2e5899f131e) (w 0xc4418c831b06da 0x212c407865f0cb6 0xd1419d84dd110e 0x22f2405c8f10686))) (q (q (w 0x6ac2b04ba9893a 0xe7c05b8c090d22 0x263c4cf86b317fe 0x203c4cf85cb17b3) (w 0x212c443898f09ba 0x2ffe24c88f297bb 0x1374604c1b1142e 0x4fc0728104984b)) (q (w 0x41618d80bf02f2 0xd0426e8c2517ba 0xd1444386b70d8e 0x2ea427d884b0686) (w 0x1dec58889e10f36 0x1f943f787f11626 0x137446a880b0fd6 0x30ee2fd8760986f)))) (q (q (q (w 0x212c407841f17fd 0x1fe4589877b110e 0x267c4c78c3b0cde 0x221c425880f0b96) (w 0x196c32f831b0632 0x23e4286850f09ba 0x203c61d83f897ff 0x143428788871096)) (q (w 0x30dc5ff43f991f2 0x30ee47c88d51202 0x4c00b80150f09 0x107c2274c3d9112) (w 0xd5461e841714a6 0x23c4425836d06a6 0x267c3b4853102e6 0x221c26e852f07fa))) (q (q (w 0x2fa423b441f901e 0xb5443e80f9038e 0x1a9c20f88ed052a 0x1e6c298852f07fa) (w 0x1ff4589877b0e4a 0x2ea461d86710ff2 0x196c18883190636 0x221c425880f0cbe)) (q (w 0x23544808c3709ba 0x2bc447f4c3b91f2 0x310e2ff85f311f6 0x221c425880f17b2) (w 0x143c26e88d507f2 0x302408283f991f2 0xb2462186b70d8e 0x1374443884b11aa))))) (q (q (q (q (w 0x11d2082c8f90a1e 0x2e8c34988f3071e 0x71c24c898f0d6e 0xb5443e8b6f01be) (w 0x22f408288ed052a 0x19c450a850f093a 0x2c4439289e10cde 0x1f943f88b130ef6)) (q (w 0x240461b8c3b0fd6 0x221c425880f11aa 0x117a082c8f909ba 0x2ea448048bd880a) (w 0x202c5ff86709753 0x2f6646a88f91202 0x40c0f981ef0d75 0x190c5d1830101ca))) (q (q (w 0x5e423b813f0c7e 0x30945ee831b017e 0x2c4c17584dd101e 0x1b1c4c78b110ef6) (w 0xd1444383430d6e 0x39626e84fb1096 0x6ac22785c10ab9 0x14dc31f8ba3073a)) (q (w 0x2fc0bc847708fa 0x1acc1fc876700aa 0x143c6218c09131e 0x13ec072866f0ce2) (w 0x1fc4589877b0f36 0x203c5ec87eb0fde 0x23e426e88871096 0x240446a81051752)))) (q (q (q (w 0xc6418d841e81cb 0x196c4058bff0622 0x1dec501879b0cbe 0x1fe43fb87fd1626) (w 0x2ea417588ed01ca 0x137446a81051202 0x2e0437640e591f2 0x12f408d82ff084a)) (q (w 0x1fac3f28745097e 0x1d143c984fa8207 0xbdc4cf84bf131e 0x197c11b85cb0636) (w 0xd141a181030fb6 0x203c17986710cda 0x142426e88871096 0x40e47b846111f2))) (q (q (w 0x166c1ef84190a5d 0x15c3768765070a 0x8dc1fb831b05f6 0x1f6c32f84bf097a) (w 0x1ff4501876f0f36 0x118408187f90fee 0x137407288f70a12 0x221c40788f905e6)) (q (w 0x40e2e6865c81cb 0xff44d041058632 0x196c29784fb0632 0x19c41a183450cbe) (w 0x7be1e28900827f 0x1f620f9c295176d 0x123c0f743f98b9a 0xf1411c80e511ea))))))) (q (q (q (q (q (q (w 0xd141a1898e81cb 0x8e62fe8ac483df 0x2f3a1e2cbc91085 0x19f449e441f87a2) (w 0x1b1e32888e48b37 0x2e2c15b81a917f9 0xa3c4f38a21183a 0x42c58887968fb7)) (q (w 0x244046808b0a6e 0xa3c18a8a8a9017 0xf161e2884e9517 0x12f41be83f307bd) (w 0x1dec376876f08ea 0x11845a987970f2a 0x56c181484f8eba 0xad418383050176))) (q (q (w 0x2e8442d4303851e 0xf2a588c0390066 0x2d4e02183c917b6 0x284a5c0ca65130d) (w 0x10c1e34a1387a2 0x2ea608b84be9743 0x16d622385b50c35 0x112c56781370a69)) (q (w 0x6cc55a897e8a6b 0x133c5d44ab58c96 0x23a455a89829753 0x2e044c380e50b36) (w 0x11b45e380028b37 0xe2368bc70b46 0x308a2d1c257185d 0x25c4474800310f2)))) (q (q (q (w 0x19bc2d186708007 0x1cbc4f08307060a 0x298c26e89b10fca 0xa3c001882712b6) (w 0xe4b888e9062e 0x23a400182ed17a9 0x95c61545a38b36 0xc1c1828a150a1e)) (q (w 0xa3c60c86710cde 0x1f944f0872f062e 0x209e4b884dd1362 0x209c4b389d7182d) (w 0xb9c48b85a312b6 0x23a44b8800305da 0x166e24780038b36 0xc4e14783130aa5))) (q (q (w 0x267a2a9c5091265 0x168e1768a8b1716 0x1892413c7450f25 0x2b3c5de8273035e) (w 0x6be22587970f96 0x168c4ebc3991511 0x6bc531c7190eaa 0xbb433685f103de)) (q (w 0x275a0d7c44b0086 0x5e43ed899f0ea6 0x188c1398bbd0a6e 0x30417687970f96) (w 0x2af23edca630896 0x275e06082ed051e 0x2a241e4838f0761 0x298e3a683ae871f))))) (q (q (q (q (w 0x2dfc2f8884f131d 0x19b455c83450686 0x215c449828f0ce2 0x13245be84c90a12) (w 0x206c42b850908c2 0x24ec14789311266 0x213e33c86770c9a 0x2ad65d380ed05bd)) (q (w 0xed40f181e50f9e 0x15fc2b785710766 0x234a420c8b91082 0x21044a781af1792) (w 0x24642f385ed12f6 0x19c4424866d0676 0x261441f88b710f6 0x112c3ed41af8d06))) (q (q (w 0x19ac0f78499129e 0x20fc45b887b0686 0x14342878683130a 0x20fe2bf8a328fb7) (w 0x275a1c7c043071d 0x112c1c787531442 0x25ec3a8883f129e 0x179c2f985ed0d2e)) (q (w 0x22dc43d87db0cde 0x14342878683130a 0x275a0d7c1af10e2 0x6bc43887f90e32) (w 0x166c427895d127e 0x23620d7c00301ca 0x3940d788eb0cf2 0xc5c50841af8006)))) (q (q (q (w 0xc2c0d4821a871f 0x4cc09582b90fb7 0xf42099c053051e 0x23429943d18122) (w 0x6a41ea483f8122 0x2bd431043d5816a 0x168c13985c90e36 0x1fa2420c1ef175e)) (q (w 0x9c15c484f85da 0x172430e49d7804a 0x1ec45274a1184e6 0x1f6a3d8c5fd075a) (w 0x1c6439889c70e2e 0x1c2433687f90fee 0x17245d786af0be2 0x226c42f89590b66))) (q (q (w 0x138426e84cd1046 0xd0c18b89b10cba 0x308414782ed1872 0x13745a6471785da) (w 0xc5c3edc9b10cba 0x2ebc2f889589467 0x20fa55ec4e109ba 0x2af241fc89b09ba)) (q (w 0x6cc5a14abd89c6 0x15409985330c2e 0x1d1c3738a13159e 0x17c40f786ad0e06) (w 0xd0c1a289591572 0x4ce336828f13ae 0xd142df8aef0a61 0xc5c38c89d70686)))))) (q (q (q (q (q (w 0x2af40998c33051e 0x1c644eb872f1626 0x19b414783170fd6 0x1e6c41f87e513c2) (w 0x2312099ca330fde 0xcec26e890b1792 0x4cc1898b710682 0x1fac38c8343068a)) (q (w 0x1fbc3cd87e513c2 0xd0419d83c51466 0x21044ac41338e2e 0x138426e85271046) (w 0xbb461c866b0a1a 0x2e2c1ea4313851e 0x1cbc4eb89c7056a 0x1fb43f287190f6e))) (q (q (w 0xc5c18989b10fd6 0xa3c1768c390a12 0x1374060880a8627 0x290415a43c59136) (w 0x137406089b107ab 0xbb41e2831310be 0x3102189c317051e 0x127446745bf89ba)) (q (w 0x1fbc3cd841e8e2f 0x1b9c3f5871913ae 0x30c28683430d5a 0xa3c4d88317068a) (w 0x1bb41be8474883f 0x107c1088ba30d26 0x2ec061811f0616 0x7bc35b86d70fbe)))) (q (q (q (w 0x1dec2868343068a 0x1c644eb87e50e5e 0xa3c18b89b10fd6 0x21fa108c5090e2e) (w 0x1274421437d893a 0x31041be8211083f 0x1a0c09983130b7e 0x8461768a808267)) (q (w 0x1c64108849d1181 0x24c426e89b10fd6 0x4ce18b828f0266 0x1abc616870916ed) (w 0x25640d484e10b66 0x26c432e8307060a 0x275c10889c71716 0x1fdc38c8a030e62))) (q (q (w 0xa3c61c83170ff2 0x30a2189c2ed078a 0x30e460b882310be 0xf1617683c5051e) (w 0x8442dfca411361 0x19c41e287df89ba 0x305c18b828f0626 0x1fdc50187da8627)) (q (w 0x31021e2c3170ce2 0x6a461847db8626 0x30d42328ba3023e 0x1ab44c787090db6) (w 0x1fac38c89d700ea 0x1cbc1828257060e 0xdf4405c28f0fca 0x1f944f0866f083e))))) (q (q (q (q (w 0x14343ed84dd1362 0xc5c18983c50a1e 0x1f7c4984313982e 0x202a1e2c317051e) (w 0x19bc0ad841f1126 0x27841838671142a 0x13744d887e50e5e 0xc4c34183c51262)) (q (w 0x3942cd8133182e 0x6bc18b8003051e 0xc4e3f387f68267 0x23621e2c5eb0d8d) (w 0xad220fc8e70d06 0x127445d80c10e52 0xa3c1a283410686 0x107c1e288de8d8f))) (q (q (w 0x1e6c3638c170cde 0x1fbc3bd871913c2 0x13744d887eb0fca 0xc5c099859b11ba) (w 0x4ce00180e5035e 0x2eb20d7c6791269 0x25bc4b988e1109e 0x3940018133035e)) (q (w 0xc4e1898670835f 0x24d20cdc19b0b39 0xc09981af0d06 0x2cc240400381ca) (w 0xf162308474835f 0x14ca20fc6a50d55 0x2f2c4d8459b8f36 0x1b1e56b85328b3b)))) (q (q (q (w 0x15a2394c0031201 0x19ba3edc5510392 0x19e447847df95ee 0xc07289030e52) (w 0xed455a803e8fcf 0x15bc0f181e50766 0x17b447d857f0ae2 0x202e44488110bce)) (q (w 0x294c27185c117dd 0x1fec5018af51422 0x23b4405866d0fee 0x203c19d83450682) (w 0x294a405c8871096 0x204625288f509ba 0x28e42e081ed1381 0x1fdc501881083db))) (q (q (w 0x202e479880b0ce2 0xc64408c5c90cb9 0x2c342de86a6907f 0x138c5d748418f2e) (w 0x203c41f8a5309c2 0x213e42588870be2 0x2ebc2e482730c49 0x2bd43cd85350b7a)) (q (w 0x203c42787ed0fde 0x17c422588871096 0x1f9c39488ff1016 0x14d600188d511f2) (w 0x112c29a840d0cd9 0x1f9c39488ff1016 0x103600188d511f2 0x2b3c266865111ed)))))))) (q (q (q (q (q (q (q (w 0x23e440585eb11fa 0x23fc33887fd0f36 0x19c43fd8af51616 0x2354405844b081a) (w 0xc47f872911f2 0xc6c32f440d8fce 0x196a405c4e30a6b 0x202c35384e10b8e)) (q (w 0xac43f6484f907e 0xd0c33586b3109e 0x143c443884b101e 0x1f7a158c44b0a1a) (w 0x1d823efc5f304e2 0x1f944f0866f0bd6 0xac43ef86b3109e 0x23dc24c88f30896))) (q (q (w 0x1034284850f0a1a 0x203c47c88d511fe 0x1f9c00188871096 0x1a0c47842b18e52) (w 0x39400187290562 0xe7c2e1877881cb 0xa3c18a8c308563 0x1ca602b876c881b)) (q (w 0x7f40fc824d04ed 0x1f7e2f5866e8ec3 0x186a3f3c64d1051 0x124c072480f8f92) (w 0x213e24b88d09053 0x6cc602488985da 0x28461ce8a8e93af 0xd0c509c5f30cdd)))) (q (q (q (w 0x24404786229467 0x2ad64d386ea9503 0x27844dd82f50cdd 0x270c563879f0f6a) (w 0x192c4bf85eb0a8e 0x2224245895b0366 0x261c14780e5129a 0x2ae2414c8291306)) (q (w 0x23a2547ca8f149a 0x27ac23c48299052 0x2bde1768ad2957b 0x19ba579c1b315e5) (w 0x1af428a4b43972e 0x1af65898af28a2b 0xe6453386cf1511 0x2fb42d1817d088e))) (q (q (w 0x392367c0c105da 0x1bba414c829092a 0x2d3623c8af38d3e 0x2dc608d8117018d) (w 0x1fc23fac2f30fe9 0x1d1425e4b778e72 0x13945d74b7d8fca 0x2dfe4d8883f09ce)) (q (w 0x1fd41768b3d122d 0x260c189833b0682 0x2a22189c829062e 0x111c1c6865d161e) (w 0x2d42d186930b8e 0x127c251894d11a2 0x22cc43b883b062e 0x1664337438d8d6e))))) (q (q (q (q (w 0x56c60f47f5860a 0x27841838a33142a 0x2c3e18b828f0e5e 0x1ce44c787ff1465) (w 0x135c26c8307133e 0xa3c4d8883f096a 0x1ffe2898511062e 0x253446880430db9)) (q (w 0x14944ad849f0946 0x299a36ec8b31076 0x234406082111456 0x124c24b817d129a) (w 0x1b7427386950dce 0x26c432e883f0b8e 0x20ec18b828f0a4a 0x213a36ec3451166))) (q (q (w 0x122c4ad82118422 0x1b74373c7eb0e32 0x2dfa36ec317051e 0x23444ad86cf1482) (w 0x124c24b848b129a 0x14440f786b30dc2 0x22cc43b883b0a4a 0x1b72367c343068a)) (q (w 0x842367c6cf1112 0x14943c68b0f0e2a 0x21dc41d8317051e 0x263a108c6cf1166) (w 0x256c0d4815b071a 0xad41838a33142a 0x1cbc4f08b0f138e 0x8443f587e50e32)))) (q (q (q (w 0x21dc41d8317051e 0x1ffa0d4c6cf1166 0x20ec18b828f0dce 0x84636788b310ee) (w 0x260c10888890351 0x6a641480e50626 0x201a108c5c10c49 0x8c51189d5187e)) (q (w 0x1fe43fa4313804a 0x12540d4438d8e66 0x125447441a981ca 0x644115821a8d9f) (w 0x3940d486ce8dbb 0x35e05580d68d9f 0x6ba370c461097d 0xf2c44b41af8716))) (q (q (w 0x15c2373c0910116 0x19444b3478d8c06 0x1ffe2888a4e8feb 0x201e00a80170079) (w 0x20a605a82930569 0xb5a427c1e10415 0x263a444c2d504b2 0x288e21389d582c2)) (q (w 0x11da07ac16901e9 0x18724f5c2b513d6 0x9641278a390f56 0x267a3d5c5ed0b82) (w 0x1eac511813d045e 0x1fb4337865b0cba 0x156c3cf89a713c2 0x186c30e84470782)))))) (q (q (q (q (q (w 0xe42f685450b82 0xf064cf8a22845f 0x8cc1cd813d0f56 0x291432d865d0cde) (w 0x280c4f089c10ab6 0x1f2c3e487c71626 0xe42f685450b82 0x20ac24a883a9447)) (q (w 0x288c30d822f0896 0x22ca117c5ed0b82 0x2c4c346889b091e 0x17b41178a810f96) (w 0x2bd45a5855a845f 0x19b43fc87fb1626 0x17b42a285c1045e 0x93409e8b62845f))) (q (q (w 0x2a0430e823307fe 0x28e40f6865b0cba 0x2bd44e0855b148a 0x1fec5898ac91406) (w 0x15142e087f90fee 0xddc1d741ed8bda 0x149c2264a23884e 0x269c3f6865b07f6)) (q (w 0x1d9c3a88a230ab6 0x2a0430d86b30d2e 0x1eac0b085450b82 0x109c11780390cde) (w 0xfee2f681ed0cda 0x222a1e0c0390781 0x119437682cf05ba 0xcec3a3868f0742)))) (q (q (q (w 0x298c1ff81c5031e 0xffc09e82330782 0x28e432d865d06ee 0x280c4e0855b148a) (w 0x1f2c3e48b131592 0xe4117842707f6 0x1eac33685450b82 0x8be2f681ed0cde)) (q (w 0x32408389ff10ed 0xcc56a81f1073a 0x9d42268001006a 0x1c4c360876d0d66) (w 0x15c3538a090a4e 0x4f411986af0d56 0x1974540861b0c3a 0x280c36887cb1382))) (q (q (w 0x2b2401483ff143a 0x1d0435187ad0f66 0x5843d5822f0ace 0x17b40f6866f0cda) (w 0x1dc2000c5c10a8a 0x40a01ac54b0522 0x71457d40c9863a 0x7b651c81038cde)) (q (w 0x1f0a0f8c1ad0e41 0x8be45280150026 0xaca167cab50ab5 0x1c642ae83778c82) (w 0x28743e443a19626 0xfee3b887228783 0xb02226c4611771 0x6d455946a381a6))))) (q (q (q (q (w 0x1d1e56187e48e43 0x26623d5c5c1003d 0x19724ffc39f072e 0x1f8c15a4a238fd6) (w 0x15242a589988fc7 0x290658f87789457 0x1dca4f4c9e908f9 0x15e42c38775157e)) (q (w 0x2916008800f001a 0x270c15b863f1579 0xa2a531c1b3073a 0xbc105820f04c2) (w 0xada145c05f0056 0x1a2a296c1b30a5a 0x270a559c5490a96 0x200c01082b11456))) (q (q (w 0x2bb2158c1b3100a 0x15a42d7826f087a 0x26b42ad81fb0796 0x1c9c50e86fb0eae) (w 0x15140e6887d0e46 0xbc143820e83f7 0x54c4d046fb8056 0x1dc42aa84748e4f)) (q (w 0x180c6074a2b93ce 0x17340d58aa2956b 0x139c237855b0abe 0x2014401802109ca) (w 0x28ac32d446f8c7e 0x2c743eb4a2b9406 0x3c00684c709ba 0x1c9c2984abd8022)))) (q (q (q (w 0x84335825d161a 0x291a393c8051006 0xd145b54a478be2 0xbc19882c4957f) (w 0x1cf4190402d805a 0xde41ee42c58d2a 0xb5409680a08e7b 0xba45f84aed856a)) (q (w 0x263c36b883d15da 0x2854183830504ae 0x1c944f0872f16da 0x29bc3f587e50e32) (w 0x305c18b8abd1362 0x3441688450f0a 0x20144018011001e 0x206440a8341052a))) (q (q (w 0x3424a879c84af 0x196a537c011001e 0x29bc12b4abd89ca 0x95c3f387ce84af) (w 0x1f9e006800f0022 0x2dbc07080df02ad 0x19d416a84bd032a 0x27842ec87451586)) (q (w 0x118454289ed0eee 0x201440180210992 0xba42848341052a 0x65624787d682af) (w 0x20b43f38bf102ae 0x20540168785092a 0x4412b87cf1032 0x343ce800d001e))))))) (q (q (q (q (q (w 0x296a016c011001e 0x193c3e741578cfa 0x1f9e07082d484af 0xc7440849ed8692) (w 0x29be329878e9023 0xd2416a815f0ce1 0xb562fc86b282bf 0x11bc53485fd0e4d)) (q (w 0x2b0c3cd856905a6 0x1c7438c89ad0bb2 0x17342e5871b0e2a 0x73456a89c3056e) (w 0x304174828d0366 0x161c37d446f8a8a 0x20e4237880d0e3b 0x1254416446f8002))) (q (q (w 0x1fac32d872789ba 0x300423b48398e32 0x1c9c32d87eb0ef6 0xc7441c82b7035a) (w 0x7c2e087e3063e 0x8400685810df6 0x20144018011001e 0x1c9e06082e9051a)) (q (w 0x3040d98839056d 0x29ba41cc28d05d2 0x1c9c3b988390b6e 0x1e443c2846f1062) (w 0x44017802d107a 0x11be40a800f001a 0x152406180bb184d 0x270c53187790a96)))) (q (q (q (w 0x200c01082e70366 0x861ce828d100a 0x2c6426e84ad1059 0x7c2e0855b0c7e) (w 0xe74010880d0e3a 0x11bc40484af1042 0x20f43c88785102a 0x34008802f005a)) (q (w 0x12b44044021801e 0x20c426e8727105a 0x7c2e080010cb6 0x44007800d0e3a) (w 0xadc0608bf088df 0x11bc3b982e70366 0x1ea44d3871f0fda 0x1e1440a828d0042))) (q (q (w 0xbc016883d0f22 0x86007800d0022 0x17403086550a05 0x1f5c58e86590942) (w 0x44016883d0042 0x14b2010c00f001a 0x8412b40618182 0x44007800d005a)) (q (w 0xb632687ce8043 0x11be3388a150a29 0x1e3a281c3970d25 0x1bcc0eb452d8c96) (w 0x1c9e213856683af 0x2072401c4dd1361 0x134c23b40218042 0x134c32f480588c2))))) (q (q (q (q (w 0x14dc20e844e902b 0x106e20d84509073 0x29a614c84650ee1 0x43e08784950315) (w 0x28da537c26903d1 0x5543384aed81d6 0x1604427415382a6 0xae010802b005e)) (q (w 0x1f3c2ad85b10a59 0x2084346839d005f 0x28742c3858b003e 0x3c01587750a8a) (w 0x20720aac011001a 0x27643e7452d8df6 0x14b400f828b0002 0x345a081550eea))) (q (q (w 0x8441e8011001e 0x137450b88208517 0x20b44f38a1d095e 0x4cc3a18257095a) (w 0x6cc40484ad105a 0x1e14145877305da 0x34008883d108a 0x12b40014133801e)) (q (w 0x5543b982ed1012 0x21143c286790c92 0x556007800d0022 0x134c3c786510111) (w 0x1f3c18b89b1152e 0x841a6881902aa 0x4441e88450f0a 0x2074099800f001a)))) (w 0x267 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8389533799),(1,1008905283852263477),(5,15089733908562725355524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(16,1491077),(21,136904701190277),(22,986394981894865020),(23,881471946850844738847945539652),(24,112163609419970),(26,229253677752355),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,145140366901257),(35,145140367032329),(37,109961364504713),(43,15089778950057228369924),(44,15704662053),(45,16711295048),(48,240186059988507449681533804569),(58,14942214005766452543494),(62,873787398823231620),(63,873794545850138756),(64,932351786366419076),(68,981891382267494490),(73,196271215042620),(80,1270064574820999191),(84,128149162370373057381564435),(98,10182836931263069331474),(99,10182981046451145187346),(100,208915598319661),(107,810733705035440277),(108,954848893111279762),(109,954862087519273109),(110,84672328654871),(113,1252017190694215698),(114,123157383282747),(115,106115154305177),(122,819740354534367378),(129,210019002728487),(130,208915598368813),(135,1121484828505768087),(153,1878209960748949561),(159,4259959620605636202423322158640991844914216964),(169,25635856415),(171,9335137974922853712041),(175,14094708618988599263263),(179,77379480572492335946268831),(189,1297054836638056472),(190,1297089471455674396),(196,864779649745649816),(197,1008894837821505688),(202,1121502970715979860),(205,10994750414719189090347),(206,128451984121095870547787811),(212,8855247895676448055337),(215,120960573808661),(219,10773132750418941878306),(222,94569275629730),(223,98967322140834),(224,98967590576290),(225,98967590600869),(234,10846928735012546469922),(235,14647174186978827886626),(243,819750800968704162),(244,1035923583082487970),(246,14094924861593594216551),(247,14462598669197799194630),(248,1541626553982344917482255098626052),(249,1396148323836420118),(250,10920972421984172711972),(253,348489188809682956153051139841527734673416),(256,954869236425367636),(264,1657393389933035568),(272,1053937981860438181),(279,8265069193209423577184),(284,1612345296749518883),(314,1369121227842879528),(315,1369155862660497452),(316,1369155862660481064),(324,1080961229026328744),(344,59153343652706183262011901897913630738),(354,188185324230183448801647394820),(359,486442641329258546),(360,136903425523796),(362,117572131616617501670113286),(385,1925044882429983957060518835195988198909772343714011807750),(393,684577933243072517),(421,193137688850243785514731831302),(443,11363640238757300838436),(446,16710303761),(454,126941232931663381042520114),(455,1711436585461309493),(457,31057935743269785079670584613980085083178251894788),(464,15532644931812305838116),(467,1076469725167599760),(471,1468216364308684866),(472,1468229558850871362),(480,3023205),(482,1531274456948449348),(487,8892402629995180630192),(488,2292152470062705267505270049783812),(490,14056689230934203318292),(508,1603350193733214249),(509,170980635459634),(518,11363577187812560371741),(525,12396716473473078755399),(527,9777116656828877504516),(535,9445818463007429746864),(550,12544222869319833788441),(551,12396716465226540220488),(552,12396716473473078771788),(559,1008921229322191048),(565,1801489334609272867),(567,945815207554394462858520952838),(628,1947341606001797778061369811271684),(637,1720568578212331599),(641,119989023854011543407607812),(650,237713202851774099552966148102),(666,1711436584052023325),(681,119859653124191),(717,15827743316089871400992),(718,37782510954696407830143008),(721,7971749568271073798052581579292676),(730,13577312605488443662409),(734,12987070831177568460873),(735,1391681010508718133),(743,2515296122368746694291070814126084),(746,8892398125842777112708),(747,9335119983611806351492),(748,3383607),(751,138554573168874),(752,4612194985665668710460),(754,231454446207012),(777,563012082405703716),(802,237501088940082),(837,14351864145614343290884),(838,13134644792563941941321),(839,14499438098204019703812),(840,1769969080590188548),(841,14647012050793696116740),(842,14794631044877875544068),(843,15089787958356128956422),(844,4612194985665668808784),(845,24092983390),(846,3615976216347537866788),(847,3514709),(848,3547433),(849,117110606307481),(850,3252489),(851,14315015698961427202052),(852,517249969158873018266992701427225173475332),(853,14610163604140780027908),(854,14794640053176776130566),(855,14942204997467551956996),(856,129660688624812113319378964),(857,14351918195407746891782),(858,3416427),(859,14610172612439680614406),(860,124825206662251983023669283),(861,127243058301481241373081635),(862,1896077572711030825),(863,1032474335145509418911721095203),(864,3252501),(867,14056855885013754445856),(868,136354877792363),(870,981901275388715101),(871,1080962877890191413),(872,3514649),(873,3547417),(874,3186971),(875,3219739),(878,1342130966160039973),(879,15052948534298516406290),(880,12765570287955625025562),(883,180333329285137),(884,14955518880508028857597636092471934980),(885,233103042428978),(886,231453774987314),(887,235302065684530),(888,3252517),(889,3252519),(892,3449129),(895,98959737905157),(896,3186987),(897,3219755),(899,74961001748459372992938128),(901,3514715),(907,136905304703000),(908,3449141),(910,1121528811319795845),(911,3547445),(912,1603340848152879149),(914,3449143),(915,13208364209366475989071),(916,12433447803443052937220),(919,3383611),(920,3416379),(924,3547451),(925,3219773),(926,12175256455500821782597),(928,495455339551440964),(929,873800593164091450),(930,3383643),(931,209463542431794),(932,1703910595355922394420617379184644),(933,3187015),(935,3252551),(938,3449161),(939,3481929),(940,3514697),(941,3187019),(942,3219787),(944,752757008528485587979675664392),(945,3318091),(951,3416411),(952,229254751731762),(953,873790697559441448),(954,1035934577795940454),(956,1603340845535633449),(957,3449173),(959,1535781355110703154),(961,873787398353469464),(962,873797294629208116),(964,900826588974825544),(966,1085496718383702182),(967,1053948976305422442),(968,106115422920868),(973,3514721),(974,136352462291090),(976,1612347497383739462),(977,9445602263833278390425),(978,128651249950725),(981,8855310942778535420013),(983,130857387548838),(984,463924643997802569),(986,3383659),(987,3481963),(989,1342104578082299938),(991,119989245278008415965200388),(992,3187055),(993,1008912980031717472),(994,2271904730338006148787891343589382),(998,1067476271016558792),(999,1135013769598091388),(1000,242661032745497172557686931464),(1001,873798394140835894),(1002,106665514123410),(1003,954869784503271508),(1004,1603340847884378153),(1005,1612349146650714147),(1006,99517077930132),(1007,210014305083454),(1008,8781690617263169880196),(1009,37782916629923850497703956),(1011,93694038668630720082337817),(1012,4612194957624632320041),(1017,1711436585461702716),(1018,16644923482),(1023,210013633863759),(1024,94905288805022433649508378),(1025,14020088499304699224117),(1026,1531292598890307604),(1027,62266099888742817472839812),(1029,1711436584387567645),(1031,1873559574775955536),(1032,1711436585461260333),(1034,1711436583985127484),(1043,2892123),(1044,11363464596172608577555),(1050,12752183443),(1052,7140240110045289810226628444880928),(1055,1711436585461309485),(1056,8519572712786697987837128723267588),(1058,1482885),(1060,210013029621815),(1062,131957099831405),(1064,195720318378052),(1066,1603350194002083908),(1068,13135135749246232125508),(1070,14094393464879741386811),(1072,1720480623255535710),(1074,105565330595899),(1076,196819762864166),(1078,1085498367583789254),(1080,138555176222744),(1082,117110941851805),(1084,1117015867520950365),(1086,11437260581316170539046),(1092,11437233557518980341782),(1102,563012083009699932),(1104,981897980142665818),(1118,1008921229322182856),(1220,99517145047188),(1221,3121509),(1222,187475122028636),(1223,14462598659850004201478),(1224,1582191371073917402547305542893572),(1225,2089281327771555914135819929124868),(1226,1008922878186094661),(1227,210014103363639),(1228,1541626551262151142884897198227460),(1229,11437260581316170539030),(1230,11252856182725641633796),(1231,14499483139698522718212),(1232,1582216129875072045039775274549252),(1233,22885023838),(1234,93695551328666912121307177),(1235,3481957),(1236,3984938122718229372978),(1237,1531305793096949842),(1238,3481959),(1239,8264952076524132671509),(1240,1711436584052023349),(1241,1630363545428901930),(1242,1139547607875887249),(1243,1630371791967707210),(1244,1121523314097201315),(1245,1630365194897940522),(1246,8523395668385687912600),(1247,927846537807249552),(1248,195720318345252),(1249,1603335349118509092),(1250,3383655),(1251,11363757331797856657444),(1252,3984978655114875707442),(1253,116554340130821),(1254,12282282007),(1255,127558852616358),(1256,136905372795073),(1257,508963389050601522),(1258,118478235554923072574324742),(1259,1333096279584350225),(1260,139104932921537),(1261,195719982514212),(1262,13208364209366475857993),(1263,1711436584387829820),(1264,3383679),(1265,2924853),(1266,13171227499348166475796),(1267,3416405),(1268,227806659411204222243425370132),(1269,227806659927713056307292815380),(1270,11437233557518980210713),(1271,2924885),(1272,1607831801718931476),(1273,3615944689499939045396),(1274,1932090974889607188),(1275,9334971341736573534340),(1276,8892375584755768672392),(1277,9445818439364976648352),(1278,127005875314838),(1279,1724175665335251888982071854546948),(1280,2892117),(1281,3416445),(1282,9445602264933528412320),(1283,140754200354985),(1284,25636249679),(1285,1724940787072729136),(1286,9445818439365110866080),(1287,9445872482560639410336),(1288,1603343596932210761),(1289,210014304714799),(1290,25636233278),(1292,4058562950183015301158),(1293,9335137999109827461252),(1294,3416421),(1295,34897276692587550453281043164595659307010538651652),(1296,3416373),(1297,230905831325756),(1298,1720433887635169342),(1299,3137917),(1300,106389051217826614434390085),(1301,15385147558010427162674),(1302,196271215050812),(1303,1724931989905834016),(1304,23690330206),(1305,210014304690223),(1306,1071984270166646953),(1307,106115422937238),(1308,196820165517350),(1309,196819494158374),(1310,196820165517382),(1311,3121493),(1312,267415602438437107638873694244),(1313,77380587593332631719747760),(1314,107603585509746316132515893),(1315,1720437186572705854),(1316,29621818896386251586568212),(1317,37782326334113491792052260),(1318,3137893),(1319,210013633888335),(1320,210564866211932),(1321,208915598811228),(1322,227056533880894),(1323,25637150814),(1324,132506722296015),(1325,9445818439365111021737),(1326,1071984270166843593),(1327,139101174407316),(1328,9445602263833278406807),(1329,881439000338334432079280152596),(1330,139104865747039),(1331,84627500836372126210662420),(1332,1878054926387961875),(1333,71637488901824698408632452),(1334,8560329682332281020552),(1335,1035932928931324066),(1336,136355617038435),(1337,99517010829460),(1338,470968576149796767899684002923542193684484),(1339,3984938123268387938377),(1340,3984960641266122113097),(1341,196271215050844),(1342,563009333626634308),(1343,4612172461069388390473),(1344,202317723713553),(1345,208915598762076),(1346,12544200348022960726041),(1347,13577312604388932198473),(1348,12101424440460393652249),(1349,11363460092572981239833),(1350,7343049350197241128486661276581930),(1351,62129588387908),(1352,16711295060),(1353,127558852591727),(1354,1711436585126076501),(1355,208915598762044),(1356,12148047893),(1357,139104932995304),(1358,139104932995303),(1359,195720251088973),(1360,1711436585058926652),(1361,1724210337328127398455371941068804),(1362,1603340847549096009),(1363,13577312604388260913200),(1364,13577312605488510935113),(1365,25637150830),(1366,486442641329111076),(1367,210563725279268),(1368,3984938119419493163028),(1369,1751954682080706564),(1370,132506923622601),(1371,1071983718196240547),(1372,210014305083486),(1373,1531277205727518793),(1374,1711436585125978189),(1375,210013230948383),(1376,208919893876828),(1377,227055728476210),(1378,1612349146650828835),(1379,242661940067096226279310377001),(1380,3449191),(1381,3137895),(1382,3137847),(1383,12987016787982040137801),(1384,13208364209366475661353),(1385,93090424309049696622772249),(1386,1603340847884443689),(1387,3121505),(1388,4612122919274463854624),(1389,869299743725068346),(1390,25569378398),(1391,563010433809367132),(1392,210564866080828),(1393,208919893876844),(1394,3137905),(1395,4169459615996366512183),(1396,1603343596932317220),(1397,1711436585461702748),(1398,106115422937241),(1399,193132549993065123368197554182),(1400,140754200436967),(1401,187473309876274),(1402,3481969),(1403,93090424295537247869239321),(1404,508965588275281993),(1406,8892375605644878651501),(1407,140750441553983),(1408,9445872508945898004583),(1409,12101573072443377524806),(1410,1531274456545697812),(1411,12752183335),(1412,1582171564033141253508066162376710),(1413,1657393389933281360),(1414,1891580569482674205),(1416,1477290636524396551),(1417,3449189),(1418,187473981096004),(1419,4612172457770383720516),(1420,4612194975768520573001),(1421,11363464597822077575204),(1424,15705358435),(1425,32644797429120939409686569),(1426,102266795630643),(1427,3615976216347537907748),(1428,29622077164319030540410921),(1429,1531274456948449353),(1430,140754200436905),(1431,2842965),(1432,7822234728955559166084),(1433,9335065932720770252932),(1434,9335047913924214259844),(1435,131957302050973),(1436,1720480622986510395),(1437,1414163272303042586),(1439,195720318181444),(1440,127006345191593),(1441,495449840583950386),(1442,4612194985665668546608),(1443,196819964190758),(1444,72846562326919315621159088),(1446,3615944689499939160084),(1447,1058459725174702275),(1448,13577366650332568428592),(1449,812187196989004174504354979865),(1450,210013902397534),(1451,1720433888440623195),(1452,210564866211900),(1453,1711436585126076507),(1454,130857454854215),(1455,1053958868621434964),(1456,11437233557518980358191),(1457,188181697009966716149051817988),(1458,14020088508102268952667),(1459,77379554359468630784475293),(1460,93091900048575593386844185),(1462,210013230915615),(1464,83419239239165634297397269),(1465,1711436584051974173),(1466,1711436584387518493),(1467,3121467),(1468,77380144799411771899748512),(1469,881506398395621404264207106084),(1470,14056842373115293614154),(1473,229255087276082),(1474,11363464594523139973140),(1475,126458065084500),(1476,1531274456545771597),(1477,11363460092572981370921),(1478,139102851514458),(1479,1080992568462663776),(1480,188180185373013794954013704196),(1481,139103254167648),(1482,510089935508051612032952303656),(1484,3615985221895981555762),(1485,37726237701609613682603340368872850858710633857028),(1486,1878054926186668085),(1487,193520556818449),(1488,12101392913613734617113),(1489,14499523693536048365572),(1490,123875410563966681466545386598760192196612),(1491,62266099929281262238433412),(1492,104575662488404121520398365),(1493,136903828127816),(1495,1582216135013560243774555336785924),(1496,1008921229187940551),(1497,139104327958634),(1498,27918188638),(1500,102762273745468080341295129),(1501,4169428084752600760393),(1502,118780540864369113610452996),(1503,12212086874558538317828),(1504,8855491107651666583633),(1505,15121652085187000624538223610226065412),(1506,1612347497383387177),(1508,12752183449),(1510,17115392637100354808231985657279463428),(1512,1878054926790713394),(1513,1878059874593038386),(1515,1744920),(1519,4665206772184756009858194104090628),(1520,446467414680003430744182654815005625679878),(1521,1720437187243630647),(1522,871582328814331690534245572632),(1523,12986944728738130665545),(1524,14351949740946371952644),(1525,1085496718383702214),(1526,11363577187812761837597),(1528,16711196696),(1529,12544200348022356746265),(1530,131957100380271),(1531,1603340846676647972),(1532,136904902000664),(1533,16711295000),(1537,16644915299),(1538,1333096278779002897),(1539,571988448961663563937520681092),(1541,1603338097897578532),(1542,837765199746654375),(1543,132507124949193),(1544,2084266527360022501582810748097318738259442585974062759940),(1545,1477227411921223688),(1546,1080992565509873716),(1547,4612122917623183138869),(1549,136904230830164),(1566,927840490963058740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473926,get4 s2473926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b20aac49d1079 0x1c743ba801f0bda 0xbb440687d50056 0x1fdc0aa81ed8f06) (w 0x21143c281330f5a 0x44007800d107a 0x2b240f641338042 0x1e1401087e513c2)) (q (w 0x4cc3f5883d108a 0x1274007800d0022 0x43e74133907a 0x44007800d0cf2) (w 0x1f5c247879c82ab 0x44007800d0266 0x7b61d583c68267 0x1f3a12bca031581))) (q (q (w 0x15242af428b8c96 0x17d4337452d8722 0x71416e833b0df7 0x5560aa86489013) (w 0xac38e8775003e 0x2036008800f001a 0x1741b88163021d 0x2c4c5fb882480bb)) (q (w 0x112c30d87cb091e 0x1a143e7882d0b82 0x8416f805d0cf2 0x1e1440687730366) (w 0x3c0068011108a 0x121c2b7405d8bce 0xb740f2828900ba 0xd3402f81551062)))) (q (q (q (w 0x7c3f48743146e 0x1e1440687730266 0x27643e78021108a 0x340078011103a) (w 0x190c0308bf08043 0x3400888450f0a 0x2744010405d801e 0x86410881d107a)) (q (w 0x6cc53186411385 0xbe346802e80bf 0x132426e802d0111 0x1e0c060847d005b) (w 0x1e143d3869f093a 0x3c0068011108a 0x7c2a2802f073a 0x44015871d0eea))) (q (q (w 0xe74416800f001a 0x2ec2e282b08057 0x17c3bc801f0186 0x44007800d148a) (w 0xb423a402f873a 0x17401787a70d3e 0x1e141ce802b0ee6 0x3c0068011108a)) (q (w 0x3424a8195105a 0x20740998011001e 0x343ce80211042 0x20f2006c011001e) (w 0x7b2006c00d0932 0x27c402f400f8086 0x15f451a4011873a 0xae31485428043))))) (q (q (q (q (w 0x10c544841b078d 0xbe2df89c6805b 0xada02ec0c10021 0x2d02044c1ad0522) (w 0x6ac4cc410f869a 0x15a20aac1b10267 0x4ca0cac1cb03ea 0x7c2099c9c10fb2)) (q (w 0x27520f6c39f072e 0x51416041f1883a 0xac60a4818a83eb 0x87a0fac33103e9) (w 0x50c092421f8476 0x16fe2088030883b 0xdec27084dd0e91 0x280c3b8865b16ea))) (q (q (w 0x175e00685d68d1b 0x27da034c00d00d1 0x3450d471d801a 0x1e760068a6a8e93) (w 0x17523ecc00d1661 0x3459945d5801a 0x20660068b34901b 0x1023f0c00d0fc1)) (q (w 0x3401f4041801a 0x2060068080807f 0x1f201ec00d0079 0x3403f407d801a) (w 0x20760068ba680ff 0x201a410c00d180d 0x4c3c1400d801a 0x201e4408015002e)))) (q (q (q (w 0x209601480270ac5 0x20b633e82870c79 0x5400980170fa5 0x4d44d04831911a) (w 0x16f42978531087e 0x21162e58aa4907b 0x213e2be81df0ae1 0x2c4c38c83770abd)) (q (w 0x5640988b0886ef 0x1dc2440c4c3097a 0x1a4c348811d0536 0x1ab435b898f0db6) (w 0x56404d812d04ba 0x12f43708671084a 0x119c3df49998ede 0xd6c04286108f7f))) (q (q (w 0x1c2c3fe49c784da 0x27c62ab877093ab 0x362127c24f1425 0x29bc16f49f78036) (w 0x16c42d24a1385c2 0x286e19a85d6942f 0xafa51ac2870c69 0xda4329825f0442)) (q (w 0xb040a08145061e 0x2232110c34d00c6 0x97e146828f15b6 0x156a446c4dd14fd) (w 0x112c1ce861b0782 0x291626e8aea8783 0x166456805915d1 0x2c5a456c4d30cb5)))))) (q (q (q (q (q (w 0x170453e4a638b66 0x29be3b4844e94d7 0x1572552c5cb0cb5 0x5dc2984adb8b6e) (w 0xb0c05587d895d3 0x2c260608ab095f7 0x19ba587c4951169 0x2c762f98b17868e)) (q (w 0xe66272839908e9 0x70258fc4e70cbd 0x2cc6107820d033e 0x17b445886771601) (w 0x2cce2e286a69603 0xafa59ac19f0379 0x2a5c2ae8311034e 0x2bf259ec5b70a8e))) (q (q (w 0x2bf62e088b10af2 0x16bc2c2888d1131 0x22e434186390c76 0x179c2f68b011162) (w 0x2c3c4528099012e 0x19ba04cc545112a 0xcec1888b0195c2 0x25c04a837106e6)) (q (w 0x426e88b10d06 0x26444a8b0f114a 0x2b1c1768bfa9697 0x2cb42c288851132) (w 0xdcc12f83110c92 0x151404b809506e2 0x22e44da8c3d0cf2 0x1e403b88951696)))) (q (q (q (w 0x192c02c425f80f6 0x151433787f91626 0x22e433c8aff0132 0x97c45888951696) (w 0xca4367889080b3 0x30f404b809506e6 0x1ec03c8077136a 0x22a444a8679140e)) (q (w 0x225433c8af100b2 0x11d203bc0591152 0x1dec02d839d167e 0x137432d87eb1626) (w 0x22a403b88b915fa 0x2a4458788a500b2 0x9645a34059916a 0xb0202dc5ff0cde))) (q (q (w 0x157203bc0b30622 0x42203cc54b031e 0x1374535407b81c2 0xa3416b4095873a) (w 0x2660ec82dc812f 0x2232070c1a10379 0xc5c32e418f8a8a 0x34e06982c284b3)) (q (w 0xad212fc50d149d 0x1f8a16bc0c105d2 0x6450947e3862e 0xb82442c7d915f6) (w 0x1334297488d81d6 0x54c41e48918a12 0x225632f8531046e 0xb7244cc34110f9))))) (q (q (q (q (w 0x1b4c3c048a59556 0x207600a881c9153 0x25e2458c059137d 0x1f8245ac8e903c2) (w 0x1640098017002a 0x5c3ea47e194ba 0x1f5602c80150026 0x5400980170ee9)) (q (w 0x2bc07a477580b2 0x6860d0821e81eb 0x66a10fc2671819 0x2440f8419b845a) (w 0x8b6305884e83e3 0x285a133c54d0f41 0x20bc5ef47a18a8e 0x22e60468aee909f))) (q (q (w 0x1b3a4dac0371799 0x9c0f646cf853e 0x556013815483db 0x14024dfc54514fd) (w 0x1c8227ec4fd00ca 0x164c42c45018b76 0xe14f80028e43 0x6a2030c2ed00c1)) (q (w 0x16440e41a983d6 0xe9a42cc26b103b 0x4c3e74a1782da 0x1f3e02c8015002e) (w 0x257a52ec1dd05b9 0x1b36366895309a6 0x3602c80130019 0x235a53fc0af0249)))) (q (q (q (w 0x1d1c32d4a918366 0x23bc14a88ec8e8f 0x21562a3885491db 0x1f12555c1e505b9) (w 0x19b425e825d084a 0x1f164f087450ce2 0x2ea418d852b0d61 0x1eec1ee811b0172)) (q (w 0x1c0c3ae8ba30d1e 0x110c12583d1131e 0x18741cb81910456 0x29ac54f855d0c36) (w 0x2c4c3f785b70a8e 0x1f943a28af50fd6 0x1fb43db89bb136e 0x2a0a1e8c4dd1506))) (q (q (w 0x1fdc33a452b95ba 0x2a7e1a086b18ee2 0x1d02577c1e50ae1 0x4840584741873a) (w 0x76c10540b181de 0x151c26e8a7c8417 0x2c62578c5b714fb 0x2bfe5358afd8c7e)) (q (w 0x2c3e1a0829505b1 0x22f259fc7f7132d 0x3bc03e442b8856 0x203438e866881df) (w 0x18d4319828508b6 0xa141b948bd80b2 0x2dae2c4863c9697 0x23f25b7c6871469))))))) (q (q (q (q (q (q (w 0x5a453f4b7f8bea 0x273e2c189ce82d3 0x19cc53fcacb168d 0xb8405587dc9703) (w 0x127c0184b978032 0x10fc1e440318902 0x285c2b8449f875a 0x285e02c82e10aea)) (q (w 0x2e5602c80171729 0x2a0a015c6270055 0x344160462789ba 0x2e9e2db89be81a3) (w 0x1c1e02c80170e0d 0x15ca56dc54715b5 0x2eb62bd8609076a 0x2ede23184651325))) (q (q (w 0x175a5e3c2370589 0x16403445d780b2 0xe9e02c83a680d3 0x1c72025c0590095) (w 0x1643a4471d80b2 0x1e7602c879c8e93 0x20322eac0590ba9 0x16440c480d80b2)) (q (w 0x5e02c80169033 0x52009c0590025 0x164410401580b2 0x16602c8a1a9043) (w 0x268250dc34d05b9 0xc940344bcb87ae 0xbe42d34325864e 0x1fe43fb86b50dda)))) (q (q (q (w 0x17d434d886885f3 0xcbc1968068864f 0x1a6e2be882c865b 0x14ca16ac5fb05a9) (w 0x8f41444a319462 0x15c40f287e0847b 0x1fc636987f08513 0x6f25e6ca0316b5)) (q (w 0x2f3e3ec80d900c6 0x106e1e3841b0795 0xe225eac14d01b1 0xf861f0843b0812) (w 0x10ee0f288210911 0x1020c4c1470311 0x2f661dd83bd0026 0x2f62378c6f10d55))) (q (q (w 0x341704bd9802a 0x2f6e1aa88b106a6 0x18e25eec0f10911 0x285c5a04bdf84c6) (w 0x2fc60f0857d17df 0x2f625fdc3bb0aed 0x2f661de835506a6 0x2ff6079835505c9)) (q (w 0x273a5ffc3bb0081 0x2ddc18349cf83c2 0x2e925bbc31704b2 0x6ec1634ba5822e) (w 0x300614e8ac2858f 0x832105c1b90415 0xdc2603c2870afa 0xcfc4c74c0986a6))))) (q (q (q (q (w 0x19c19c433d867a 0x137449a433f80ca 0x29342ad4c0d9262 0x1b26364897e9833) (w 0xafa526ca4d0df5 0xc9c4aa4c1d865a 0x30862a68568983f 0x492400c28f1001)) (q (w 0x1a1c31c41258282 0x30960d489009847 0x21344c085b11309 0x1940338336984f) (w 0x30ae00089829853 0x492616c84d0cb9 0x19f431c4125815a 0x6fe0df8246985f))) (q (q (w 0x91e4c085f512f5 0x30c649487e311fd 0x23ba5bfcb7f11f5 0x17d433a48ef9522) (w 0x249c2d989289523 0x2bee57d82e09867 0x24ac480828f060d 0x23ac0d48902986b)) (q (w 0x30944744c37925a 0x127407a4c259256 0xa3c5bb40f58912 0x261c615897896ef) (w 0x30e62db89389857 0x2c82617c285185d 0x21c1ad4c3b8aee 0x30fe19682c0810f)))) (q (q (q (w 0x23c25efc26d17bd 0x2140434c41862e 0x23fc57588fc810f 0x1b3c47a4aeb9362) (w 0x30cc32d4c43923e 0x26c44804aeb95d6 0x2a244664c339256 0x17d44be4c459292)) (q (w 0x17ac4ba4c4792ee 0x24e2623cc470bda 0x640de4c499506 0x31360d989029897) (w 0x23b2627c3411215 0xc5c18548ed964a 0x3146000893a964b 0x23fa629c98b04b1))) (q (q (w 0x244262ac9291362 0x24a262bc9251092 0x315c2f689151092 0x316626e896a98af) (w 0x245a62dc0ab0079 0x1bc40db4c5d852a 0x1bc65cf88a2836f 0xc2c18382550435)) (q (w 0x188c118861a84ab 0x317e11f83388463 0xfe01e803f05c5 0x19b2171cab91251) (w 0x137448f4c5798ae 0xf2630c92d1246 0x1b3c47e40af815e 0x1b3c47f48fd924e)))))) (q (q (q (q (q (w 0xb8c4934c639252 0x16cc30e42e390ba 0x3106620891a90bb 0x31644bd4c658cbe) (w 0x261426e896e98b3 0x316662c895498cf 0x255a049c0930e41 0x319c4ac4c6989ba)) (q (w 0x31ae2f5898498cf 0x282a626cc4d11d5 0x261a636cab90bd6 0x23a2637c97f0126) (w 0x2ae449d4c718366 0x6cc46e4c739272 0x17ac1e04c7591ea 0x31e62d88c778a8e))) (q (q (w 0x25b263dc5471301 0x31dc4b94c6998d2 0x31de4c0894f12ba 0x31f648784dd1215) (w 0x261263fc4390c21 0xb0263bcc2718ee 0x31ba20ec125083a 0x24044c3892b062e)) (q (w 0x32064c58ada98df 0x320e46e81cd1215 0x2502642c54106dd 0x25fa643c9530896) (w 0x243a644c97904ce 0x322e470896d178a 0x2a52646c5ff0d65 0x255c4b684dd112a)))) (q (q (q (w 0x21bc41989811292 0x19c4336825d0de2 0x323e18e865e912b 0x1fca383c0130e0d) (w 0x29443374c919406 0x250426e894494a3 0x32563ae81ee9927 0xc1264bc3ef00d1)) (q (w 0x26d264cc317051e 0x1edc3fd49b5816a 0x2196432891a9937 0x327649489971229) (w 0x249a64fc0cf0901 0xb7a650c9250bea 0xbe46484ca397b6 0x40c61042f98fee))) (q (q (w 0x32960d98ada9923 0x1eb43fb880910d1 0x329e19486689013 0xe062138381075d) (w 0x2cf650e8a031679 0x4f42108bbf0e79 0x2a5c4db83ff0466 0x2c4c2958adb0e42)) (q (w 0x1fdc35a8a030ff2 0x108c39e4bbf8cda 0xe7c2e5855a8e7b 0x38611d80e09953) (w 0x2c7a11dc4e11549 0xdc2b54aa5863e 0x100c2ad40378072 0x72c2ff8b46963f))))) (q (q (q (q (w 0x14d627385348397 0x2eba227c767089d 0x4c5ca4cab9016 0x32b64c58a94972b) (w 0x32b2657c5cb1952 0x4ca656c3f90b9a 0x32a4541839709ce 0x28745018a690e42)) (q (w 0x16dc2a28bc50f5a 0x202659e88088267 0x25e44bf8133122e 0x32c641d88771166) (w 0x32c44808c5315a9 0x23a44bc86551256 0x256c4c3897f0b6e 0x19b45658c8898a7))) (q (q (w 0x17d4459883b177e 0x314a565c97912fe 0x19342c78651091a 0x2efe0c383728b1f) (w 0x19ba629c0c90d4d 0x202c65586a7191a 0x2a8a646c50d0a1e 0x2a8e23e84750186)) (q (w 0x71419d82dd122d 0x1fdc434866f132e 0x19544958b3d0f5a 0x32c64bc85f5130e) (w 0x1406280898b0191 0x19bc2138c9507b9 0x1edc4f08c890b4a 0x1fac3f687e51592)))) (q (q (q (w 0x31bc12c839b0722 0x32c448086551256 0x19444bf85b70bea 0x25e44a689870a8a) (w 0x162425988771166 0xcb41b5458f8b1e 0x32aa637c2870d0e 0xaa423c4c89820a)) (q (w 0x32ae0d68254992b 0x163c3288acb130d 0x23429b458f8966 0xa3c47c4acb8122) (w 0x20d401f4cb19246 0xe74373403f8132 0x19342c746e79136 0x32ce0dd82048b1f))) (q (q (w 0x1dc265ac01901b1 0x2dee50e8a2116f6 0x19a2117c017045d 0x2b0a65bc5dd0666) (w 0x5bc0b34cb9851e 0x2fa4600868a82cf 0x307265dc6a71803 0x1d2265ec0690376)) (q (w 0x19f433483730306 0x29761a98a5c997f 0x2572660c09f018d 0xb02661c9590002) (w 0x30aa662c145028e 0x1944623458f8b1e 0x3326000896e998f 0x280c32e82a50d19)))))))) (q (q (q (q (q (q (q (w 0x1a3659c891a854b 0x156a59ccb9d1769 0x2ed62a289c103da 0x7b22c7c64d0b1d) (w 0x93430e4ccb8176 0x26b457a85ef168e 0x26b60c28542849b 0x31a449886271269)) (q (w 0x31a44c04ccd9892 0x4b40c88cba999f 0x190c2318307060a 0x63c23a847d0b9a) (w 0x1cbc3bd839d1386 0x1fac5898ca90fca 0x32ee2a284dd0cbe 0x31521c9c2170725))) (q (q (w 0x543d54a5394a6 0x170449d47ab8026 0x223c1624c558cb6 0x10cc1c48080858b) (w 0xffc58f4cd1886e 0x9040a1806887ff 0x90621983ec8287 0x240258fc0c31995)) (q (w 0x17d44ab4ccb85ce 0x33562fa894899a7 0x1142627cc4f123d 0x300466bc3f10ece) (w 0x12542c74cd99512 0x21a4081890a99b7 0x2cf43d687f7178a 0x255c46e8cd301ca)))) (q (q (q (w 0x33644644103923e 0x65c470882b1246 0x26dc2d38a95093a 0x1ed43ac87ed10d2) (w 0xe41d683ab138a 0x1d043cf87a7134e 0xe742db85f50e42 0xd0417581fa8beb)) (q (w 0x323444a41fb8086 0x269c4f0879b0fda 0x69c4e1879f0f4e 0x2fe40fd8913110a) (w 0x3946568caf093a 0x21bc45588e512da 0x18542fa89271066 0x16140818b21073a))) (q (q (w 0x17d62c7858719b6 0x127444281a715b5 0x3943f589091626 0x24742db8a950266) (w 0x216c44b8949128a 0x40c2fa88db103e 0x163c2c38cdb0b0a 0x27844e28c908207)) (q (w 0x22140d389c30f3e 0x253c4ae849d01ca 0x24640fd88708beb 0x253c1ce88eb0bea) (w 0x24b44c0824712ba 0x2c842c385850206 0x2212081ccdb0b1e 0xe7453e4247893a))))) (q (q (q (q (w 0x25544a3897b0b6e 0x1614081896b12ea 0x163a081ccdb0b1e 0x163a081c103091e) (w 0x2922081c1030c8e 0xb0415f80b3034e 0xe740fd45f5873a 0x2b0c3cf89c28c8f)) (q (w 0x22561768ac690e3 0x25f2081c6510205 0x2a62404c0011012 0x170434c4a49834e) (w 0x40c328880894fb 0x239c09989149013 0x20dc43988af12b2 0x1944404800112fa))) (q (q (w 0x63c4b741338206 0x20260008cc31296 0x162c3288c27092a 0x4ce081858f0266) (w 0x163254ccc5b0fb9 0x2f16081858f0932 0x162c328849518ed 0x40c2c78133178a)) (q (w 0x31da099c58f091e 0x30da404cc271012 0x40c0998c630002 0x202632888088267) (w 0x163c099858b0206 0x163c247858f092a 0x69c12389108267 0x251c56d89970b16)))) (q (q (q (w 0x1f942258b1313c2 0x316454a86990fd6 0x25ec2d9895512d6 0x91c254858c848f) (w 0x25dc3288975188e 0x163c09989250206 0x11045d7866e848f 0x16d430d813d0632)) (q (w 0x1f243fb809314d6 0x162c4a38b3d073a 0x21ac4178b21048e 0x311c2d98955114e) (w 0x25dc4bd865112ea 0x163c09989250206 0x1b3c2c589468127 0x1fcc3f58b131422))) (q (q (w 0x19444ba8977062e 0x40c2c7809311f6 0x4cc4bd8955124a 0x112c59e880e8127) (w 0x19444a38975188e 0x17042c78bc50b16 0x4cc4bd810312ee 0x112c663861a848f)) (q (w 0x162c3f6894715ea 0x91c47d86cf04b2 0x163c2e084a112d6 0x25ec0498977124a) (w 0x11d2049c1030266 0x1934049410395e6 0x4ce0788a128127 0x1514123c39d0205)))))) (q (q (q (q (q (w 0x24bc5f988c08b17 0x16d600e81c08b1b 0x190c3f9c9ab0581 0x2b40a080d8901f) (w 0x24e04989d0815b 0xb041618c290285 0x2e9c49c4141815a 0x24fc49884dd125e)) (q (w 0x24dc04984990ca2 0x24e04989350126 0x50e04984991011 0x251c04acafd0129) (w 0x255462c89770932 0x50e0a1809312f6 0x20264b98cc912d5 0x2372049c0930286))) (q (q (w 0x50e47a89590fd2 0x1922417c2e91181 0xbb402e46818d02 0x229e661895480bb) (w 0x83a049c4950125 0x10bc22f49ab86ca 0x16c41e0442f8c7a 0x91e147824695fb)) (q (w 0x24a5d3c4070bc5 0x26c12a40938c9a 0x17bc0e78568978b 0x17be1f9873c839f) (w 0x208239ec67d196d 0xa3c59241e583ca 0x2c962ee8c2e9043 0x1f8a5f9c2811965)))) (q (q (q (w 0x1a1c45e47e3851e 0x1eae00b87aa917b 0x6a20e7c551039d 0x205c16241a9853e) (w 0x20f65cf883c858b 0x2662181c4290605 0x2e7c09f4999804a 0x8861958220827f)) (q (w 0x4ca068c32f01a1 0x16cc17c41338032 0xcae2fd86a885f3 0x2662152c0270549) (w 0x137c23b432f88c2 0x116452146a98186 0x5c00a87889333 0x17a457e4a438026))) (q (q (w 0x1a0c59680e48bd3 0x30a65138848973f 0x18d2617c29f173d 0x2b3a3e6c63b0f9a) (w 0x2b044074c3795ae 0x203e4f38a030ee2 0x1514560c2951731 0x31660bc85309733)) (q (w 0xa643494c5b89be 0xa6414b850298c7 0x140e3bd86ed08ea 0x2a125c0c33b1701) (w 0xf5432f4c8d95e6 0x32ce40e82e087ab 0x25bc4a28a1112d9 0x330e13e820c996f))))) (q (q (q (q (w 0x172663c0f30019 0xa340304cc98c86 0x24e32a809299b3 0x832605cc0b12f5) (w 0x2cb213ec27d03ba 0xba45694cdb8d06 0x1e0c66c878499bb 0x1dcc3c487d30f86)) (q (w 0x22ac4d047738fae 0x25523c1c83310de 0x314449b478599a6 0xb5e14682d68f13) (w 0x19c23e1c14506e5 0x15342d347d396b2 0x314666a894696b3 0x10de2b884370ae9))) (q (q (w 0x10c621984310add 0x33562ba88590add 0x832581cb031291 0x17ac4ab43cd879a) (w 0x16040ef857499b3 0x15bc135861099bf 0x19e45034ce18aea 0x25b4581897c99c7)) (q (w 0x169464d866e9607 0x33962f585b10a8e 0x335445883a70ae1 0x252c2f58948874f) (w 0x336666c895899cf 0x233c473805d1295 0x10d421c856e919f 0x2b86570866c886b)))) (q (q (q (w 0x1f7257ec54715f9 0xe1c66a4bcf979e 0x7845f74ce98862 0x33ae56788f297df) (w 0x15ba0dfc225037d 0x77c2b94225870e 0x25fc2db8986870f 0x33b618b85e08ae7)) (q (w 0x317e1b68c5f06e1 0x83a677c04b0411 0xc1a141c2830376 0x112c5854cf18c86) (w 0x33d635a8b5899e7 0x261447f83171251 0x32de65b895299ef 0xe1a643cc8712b1))) (q (q (w 0x151c65c43878b06 0x9140a3833899f3 0xdac1b88325065a 0x9161478b82828f) (w 0x253219cca111239 0x76c21b4b83873a 0x33f619c892699f7 0x1a6267fc2e907a9)) (q (w 0x34064ae8959190e 0x2af20a1c143123d 0x543c74abd8b8e 0x32ca3c7c0170026) (w 0x2e0c4ad400d801a 0x14842418ce09707 0x32ce2f587a08907 0x1f8e49587e31201))))))) (q (q (q (q (q (q (w 0xb1e19682c700d1 0x340e0ef827b0419 0x1a2682c331057d 0xd741604d0797e6) (w 0x10c41f64d0985be 0x2926524847887db 0x2572685c58117dd 0x1b344b489730992)) (q (w 0x31662678c589a1b 0x25c0fc80fb056d 0x1ea42ec86a10e3e 0x264207dc28d0f3e) (w 0xe82687c3ab075a 0x2cca688c1b30b82 0x16c430d45c38b86 0x344e2848ace9667))) (q (q (w 0x24ca68ac6531271 0x14244864d178caa 0x4bc5e34d19921e 0x346e32d865f07ee) (w 0x347606c814d0cd1 0x11e468fc39d129d 0x16dc4b14d21900a 0x15e43404d2392d2)) (q (w 0x254c4ca84749a4b 0x15e44e8893e9a4f 0x34ae3aa8a889a53 0x19a43a480d50581) (w 0x2a7469440d58cee 0x15e44e8848f181a 0x2ac5e74c0d9a4a 0x4fc68d4d298fba)))) (q (q (q (w 0x1fac3fc84bd097e 0x2a0c68a4d2d8f0e 0x78c50b82dc9507 0x20d45398bce942f) (w 0x345c4308b4105ba 0x118405986710676 0x20d624e847508fa 0xb02430c39d125d)) (q (w 0x20d405987f704ae 0x24fc24c886108fa 0x27446068a9d091e 0x1fac54142578af2) (w 0x303454e893f0ef6 0xb1241ac57913a2 0x20d442b881b027e 0x196c32f83fd046e))) (q (q (w 0x1e543f58b0d0a5e 0x1ddc4f3877b13c2 0x2a7449f829f04ae 0x24d42bc89d1181a) (w 0x24c42bc8d2513a2 0x95e247857913a2 0x349a162c50912d1 0xe7442a483588c2)) (q (w 0x1fac589892f1272 0x123c24c89311892 0x19442bc89d1181a 0x15e44e88a9d127e) (w 0x274412b89350aa6 0x288a12bcd250af2 0x27451545538742 0xa9c5598770813b))))) (q (q (q (q (w 0x1a54361809d018a 0x8dc09c84010d4e 0x118440a865b08ea 0x169204eca0313ce) (w 0x2bfa200c3d90bee 0x25441ce89691a1a 0x279c3ca8d128bef 0x118442ac39d08ea)) (q (w 0xc4440a48618992 0x288e52f82c1129e 0xe5c197c32f0cd9 0x1dec4f0847508ee) (w 0x11843cb87950f26 0x142442d88970992 0x9cc1388c1094e7 0x1fe437c81fd03f2))) (q (q (w 0x2dc07f8155065e 0x279c23a8477072e 0x5dc28484c908c2 0xcec50240ff85d6) (w 0x1fdc4248671123a 0x216c44b881f01fe 0x3fe49781730a12 0xb7416f81e31a51)) (q (w 0x11dc0598a2284e7 0x1fe43fb877b1406 0x2424139833b0ce2 0x1124221892f01fe) (w 0x29cc298852f18b2 0x127446188db0a12 0x215424c84c908c2 0x11da07fc4c908c2)))) (q (q (q (w 0x281c07f432f817e 0x215666d893e81ff 0x10440e85790ae9 0x236e00a80170026) (w 0xb4c23082450e45 0x1dd404981cd1142 0xd045ca82e7051a 0x4c3eb800d1062)) (q (w 0x1d0c46d8015002e 0x123c00a80170026 0x17424e8806848b 0x19544508461172a) (w 0x4c24787d7048a 0x12645218015002e 0x1d0e2c389f8848b 0x30f424e848f179d))) (q (q (w 0x4c01d8743048a 0xee40e8017002a 0x4c020881d0ae9 0x1f52020c015002e) (w 0x2c643e7403b8076 0x118426487d513b2 0x7c02080931142 0x4c24787d70076)) (q (w 0x12645218015002e 0x1e3a020c495045e 0x29e42f487ab0516 0x228423084c90a8a) (w 0x123c3eb87750126 0xec00f84991486 0x8bc00a8013002e 0x2f3c3b9401f892a)))))) (q (q (q (q (q (w 0x34020801f0b02 0x123c24c849d092a 0x3600a8013002e 0x4e14385891691) (w 0x2d6a006c00d0e0d 0x280459540158b82 0x132400fcacf002f 0x1061ce88c28077)) (q (w 0x8be22584cd0d31 0x916336825d0ce1 0x6da12ec4610e8d 0xc1426a89c30322) (w 0xc4408189a70e66 0x1bac37685b90b76 0x11844e485f5073a 0x1a4c1ed88808517))) (q (q (w 0x20f2383c2970532 0x1f9c4c74773848a 0x18742208b61067a 0x261a19ec2950c36) (w 0xed4436477595c2 0x182c304800c876b 0x2b4c4f1805e8f1f 0x3040d982e7051a)) (q (w 0x7842be878c80bf 0x16b410f878c8f57 0x174c31b84050ca6 0x32202c60300ce) (w 0x32f203fc08100fe 0x2ffc1c4408190ea 0x1f603e807e8f9f 0x192203fcbdb1681)))) (q (q (q (w 0x1f23eac5811356 0x104420387d78f9e 0xa1c10347e78102 0x16ac2ef48078afa) (w 0x76c0dc81a5100e 0x10442098c9f0fce 0x17ac4c145ab8102 0xafc0dc87d68bbf)) (q (w 0x104c64f85ab0662 0x101e0408411080e 0x104e24483b70961 0x25342a382950515) (w 0x25fc4b3895b1256 0xa7c459883b122e 0x160c101836b0676 0x1934671833103d6))) (q (q (w 0x2cdc66289fa8517 0xcc432582c101b2 0x15c22c1c663080e 0xdcc1b681ff138e) (w 0x59404383a68b57 0x15c421b8610874f 0xe9c1b5827b03fe 0x27f4327828b0b56)) (q (w 0x33405585d70e92 0x198c2c18a5f057e 0x1f3a066c331080e 0x1f42f18ba70822) (w 0xafc06582430372 0x32e066833114be 0x2ffc2b78cd119c1 0x27ec0a48cbe83ff))))) (q (q (q (q (w 0xcc4143867d0e92 0x52432580ca8293 0xd4400640cb819a 0x1834307800c819b) (w 0x25942fb89428293 0xe9e28489448517 0x30a2208c50912a5 0x10d466a45838a12)) (q (w 0x16ae2f588cc886b 0x2f420c4c35d0311 0x1a1c4d6454f8a9e 0x13345be8b5a8baf) (w 0x183e662818a8bc7 0x198e4568a3f1009 0x254c4a88c871121 0x1f5e1468cdc8f9f))) (q (q (w 0x252a3f3c50915bd 0x7c4a3481d9656 0x17dc4b2401f92ee 0x253c00089469063) (w 0x281c3c448819296 0x1e26327893f0d12 0x2052145c5090515 0x1fac586865b178e)) (q (w 0x20dc4c2881d0ef6 0x5c5678be70de2 0x3482145c28b1062 0xb043f580b30ef6) (w 0x23cc2308323002a 0xa2c4a58943129e 0x1264327865505e6 0x1dc40a428b8f12)))) (q (q (q (w 0x1e543bd8a031a42 0x29d43dd47898f2e 0xf7c2d88c6d1376 0x108434987050ebe) (w 0x1b8425e8a81014a 0x1fec3b786b515ea 0xdc33681990fee 0x28e42f68a3d0dda)) (q (w 0xe7c0148ac908c2 0x32052c545072e 0x18343d7419982de 0xa541fd887c8f5f) (w 0x1a3c1ca899e87f7 0x1eee5be865a872b 0xb960b2816305c9 0x181e30286070019))) (q (q (w 0x1e5a450c70b0e6d 0x18b41b948db9a56 0x41c0bb89b49357 0x334a084c2ed0212) (w 0x1f0c16049ad8c96 0x18b619887490c5a 0x12fa3e1c2bd1a39 0x19fc33449b593aa)) (q (w 0x1ef24eac331138f 0x17ac57349f98e16 0x10602088c49403 0xa143a4880d13a9) (w 0x19f4198837301a2 0xabc23c40d1830e 0x1e7c3bb89c3140b 0x9fc6044a239586))))))))) (q (q (q (q (q (q (q (q (w 0x20341998b4a9487 0x29ce2db88e48667 0xb7c50781630c1d 0x283e343837282c7) (w 0x17943e54a83830e 0x1d428985ee8bcb 0x108c10c87090ec6 0x9ac13086348433)) (q (w 0x17be1a08a908847 0x257c4a289c912a5 0x3b401e463592da 0x247c02e88be81db) (w 0x1744984763851e 0x2352548c8c111e2 0x23d246bc8d7051e 0x40a54ec8f708c2))) (q (q (w 0x17c4a84adf8992 0x250c46f88f7118e 0x2434323896095ff 0x237c463892112a2) (w 0x11fc06a46479286 0x1f6206ac3310582 0x1f0e52f862d0f86 0x19c03184ff0e79)) (q (w 0x231423088c68e7b 0x237c23088dc8fb3 0x250c2308940966f 0x258423089549697) (w 0x1046208895096c3 0x190c230806112bd 0x7144e6810896fb 0x1bdc3a981f9093e)))) (q (q (q (w 0x42617680430d96 0x1aac3df81c90d7d 0x247c321863f0b9e 0xe6c11b80bd0c9e) (w 0x2b542af82b3056e 0x185432c8a1d1442 0x16145a586430c7e 0x6cc176857916c2)) (q (w 0x226c54d8587166e 0x1934247895110be 0x25444a984670212 0xc4c0d98b7d1136) (w 0x4cc3e18a9d05da 0x15e45b08643092a 0x161c59b85851696 0x19dc24e87d91536))) (q (q (w 0x24c4084c64d091e 0x278c56941c9891e 0xbb40d981c91386 0x161c59b86430c7e) (w 0x1f6454d85851696 0x726326848f093a 0x11844e18a4d12c5 0x192c19d89310c7e)) (q (w 0x2f3c0d3819f05ba 0x72454e88850266 0x2d2c2c3849d0212 0x19342478b610b0a) (w 0x2b42084ca9b0af2 0x7e437a89c5135a 0x12743ec82eb0086 0x16145a58b370c7e))))) (q (q (q (q (w 0x2d840848c831216 0x2a6c2c385790c9a 0x341463a41c9891e 0x161c49881c9034e) (w 0x191a0e4ca9b091e 0x15e42c386770c9e 0x2a6c2c2864d091e 0x12740e484610212)) (q (w 0x11b424e8a908213 0x193c46b41c98212 0x30423c87771586 0x15140e488d51176) (w 0x4242c3849d073a 0x17446541c99536 0x7240fcc8fb11c6 0x42454d85790b0e))) (q (q (w 0x7ec46041c9893a 0x236448389371236 0x193c54d85790b0e 0xc4e24e8677073a) (w 0x23843ac843d1511 0x13243d38bdf1192 0x17d434e855f0cca 0x3cc1ac864b1642)) (q (w 0x2f3c0cf82e105ba 0x22140998495034e 0x161c33b849d0626 0x193c0848a9b0af2) (w 0x24cc23681c9073a 0x2a6c2c2892f0c9a 0x250c22688f28393 0xc4e236839d0082)))) (q (q (q (w 0x1fe43bd849f88ea 0x173e35886751962 0x1afe4a1876311ed 0x1bd646b8cb10a12) (w 0x40c34f83131329 0x173e2e786f50dde 0xcca37ac4f50e39 0x19944d543338a7e)) (q (w 0x2dfc1238ca08a7f 0x173c123cb2118a2 0x12742e7cb2108da 0x16142c3857914be) (w 0x192c32781090c9a 0x14fc33484c7092a 0x19dc1b6833b1536 0x4cc06c46658392))) (q (q (w 0x19a4332814d093a 0x14fc23685790b0e 0x14fe33b8a9b0392 0x349a0fcc1f9128d) (w 0x15a43d689e7093e 0x91e590846d048e 0x235c65884c90d7d 0x1844b6449f88da)) (q (w 0x31445bf8bf911ca 0x1dc43d6856910d2 0x7e45908247093e 0x179c24f8b42848f) (w 0xf400685cf07c2 0x2ff419d8485090e 0x71416e82e1034a 0x4242c28133048e)))))) (q (q (q (q (q (w 0x290c11185791642 0x1c74327864b0cee 0x161c29f83310386 0x72424a873d1536) (w 0x12f201ec64d08da 0x127401e4133965e 0x18d434f8312807b 0x127c2d786ef059e)) (q (w 0xd7415885cf0cd2 0x71416e82e50676 0x16142c3849d048e 0x19dc23681090c9a) (w 0x192c590864f0392 0xf424a8a9b0af2 0x44462580d8834b 0xcc452f82bf198a))) (q (q (w 0x125439e803d034a 0x11b43268a9b0b0e 0x12745ea403d8392 0xccc39e81bd0032) (w 0x18b433482c1057e 0x19342c386770662 0x69654d81c908da 0x322c26483130205)) (q (w 0x1a7c24e864703f2 0x2c843b886ef0f5a 0x19dc327864b11da 0x42432685850b0e) (w 0x2a6c2bc803d08da 0x1f4201ec495034a 0x31d464182ed0086 0x250446e88c511ea)))) (q (q (q (w 0x16142c38545091e 0x23b401e81091536 0x6942478954834b 0x193c01e8a9b0af2) (w 0xbac62783fa834b 0x231448f8c830a8a 0x2a6c2c388dd1216 0x123c327803d0212)) (q (w 0x255406a89368387 0x2a6c2bc81a50386 0x1bba0d2c49d007a 0x123c49841c3851e) (w 0x1f0a0fcc03d0393 0x2cd41708b97021a 0x19a415f83330e7a 0x297c06a83310c5a))) (q (q (w 0x19dc3268a9b0b0e 0x267206ac1a503f2 0x2e2c54582770736 0x1c540fe81cb0abe) (w 0x2b0c37b87ad0f3e 0x10c1478545173a 0x42430a88c505da 0x16144a0889b1046)) (q (w 0x23d42bc895511ba 0x35454d858718ea 0x127401e864f123e 0xf645e5403d891e) (w 0x112c5238be081ab 0x26f2084c7f70ea6 0x43663f8611010a 0x25844b58bb911f5))))) (q (q (q (q (w 0x1dfc22641a59196 0x24c454288c083f3 0x240c02e88ea8447 0x91e469895d129e) (w 0x238213bc341182d 0x2bd459942e580ba 0x20c67443138ff6 0x90621986110482)) (q (w 0xfb2199c3bb0add 0x2b9a112c241044a 0x2564643890b19b2 0x1d543ef8b028483) (w 0x243c63c89088777 0x24721f0c90b122a 0x247c491892918f2 0x9021f6c3e1052a))) (q (q (w 0xf84489443396be 0xdac0b282b087c3 0x12a402542b186e6 0xcb411f8689041e) (w 0x193403381bb057e 0x24c2c0864904ae 0x121624c804a847f 0xb0c0a583370faa)) (q (w 0x24c3268655057e 0x45406e414b847e 0x24a206ecb3b161e 0x374493891f0672) (w 0x2c4c392872f07c2 0x19740e287eb0fca 0x12640258c77041a 0xaf41b2835f1682)))) (q (q (q (w 0x52c61386550622 0x95c2c086490d12 0x252a06ec64d0126 0x11f41d4839d0776) (w 0x141466c848909ba 0x1dec1a082e3132e 0x319a11fcb13196e 0x280c32d8a950866)) (q (w 0x2c4c65b823f0fee 0x193463b8c270caa 0x319c2f58c68847f 0x1fac3fc865b132e) (w 0x19346138c77047e 0x27f405982570932 0x24c06e82c10156 0x95c24c83e0847f))) (q (q (w 0x151c30942bd8126 0x249c494892d18c2 0x195432682bd047e 0x27f40a581a704ae) (w 0x24c06e82c10156 0xf9c11240ab892a 0x3740a084c481bb 0x1a14025820b00fa)) (q (w 0x193429d84a90a7a 0x160432482570caa 0x2ffc67041418126 0x195400e841d010a) (w 0x2ac049858104ae 0x82e4c4807c8297 0x52e05580ad0296 0x37403280d90415))))))) (q (q (q (q (q (q (w 0x24c12b8581044a 0x30fc20781fe81b3 0x13145ea820b003a 0x19240a086890296) (w 0x193404982570b02 0x95c24180ab01b2 0x832055c0930b02 0x15c430882650096)) (q (w 0x24c2c08cfb03b6 0x15c43088265079a 0x1f467d81db1372 0x43206cc0930b02) (w 0xccc66f857503c2 0x36400e858117fe 0x281c049401d8126 0x2c4c67e892881b3))) (q (q (w 0x294468087eb0682 0x179c26284c715d6 0xef4218856f01ea 0x31dc61380930caa) (w 0x5c206ec64d07c2 0x338400684870242 0x342c24c848301ba 0x7405580930b02)) (q (w 0x364342836706c2 0x2f7406e40d984f6 0x14841de8499092a 0x7405580930b02) (w 0x340c058800c81bb 0x18c06d84990096 0x2ac04985810382 0x121410740638032)))) (q (q (q (w 0x160406c80dd00c6 0x186a00ec01d0126 0x32dc497844b17ea 0x1fac3f68b1315ea) (w 0x24ec49f8499199a 0x7424a864d184e 0x24c426e858c803b 0x1fac3bd893511e2)) (q (w 0x1934340893f199a 0x24c055801d0b02 0x127400e8cdb0932 0x158a031c48f003b) (w 0x194403140ab945a 0x3662648a768163 0x15d421a82db0875 0x2ab206dcbd906aa))) (q (q (w 0x259206ec28d0366 0x25f4326854715be 0x4364f7877881eb 0x48603880730c01) (w 0x1f9a0a0c1191341 0x98c11e414b899a 0x3430687e08383 0x28cc1388a0a83ff)) (q (w 0x83626e8a848417 0x7061b981c106d9 0x2f944648509118d 0x2aa2112c8c31192) (w 0x64093423f95ca 0x6e00d81268033 0x1f2078c0f100f9 0x1534200407d819e))))) (q (q (q (q (w 0x49e2a385e8819f 0x3fa07dc2eb01f5 0x149414540ff88da 0x9c65f6830284cb) (w 0x9ee4b9844b1309 0x8be2d985eb045d 0x5860ad81611869 0x15742ad81ad0729)) (q (w 0x190c5bd428b8d22 0x2ec15b42bd8c7e 0x27440242e38526 0x143c574409d93ce) (w 0xcde0a9817a8607 0x59c1b7826d0019 0x1e742eb81850872 0x18f42e885dd0e92))) (q (q (w 0xa1c22e85890026 0xce624a89228027 0x1ddc3a286e10a12 0x2f1c09c812f08ee) (w 0x223c32f865b0b96 0x134c230829f102e 0xd86325892c86bf 0xd962e281b117ed)) (q (w 0x94621482510d65 0xaf60d682bd0069 0x4721b3c7eb0029 0x1b643708c5b0606) (w 0x140c3b78a690f36 0x11843fc87f70ffa 0x32321cac5090992 0x2c341af8d2d11da)))) (q (q (q (w 0x140c49687970fd6 0x91462b86b7007a 0x214c1ca8b6d0ffe 0x11842a28817111e) (w 0x248c2648509124a 0x247c45f84950592 0xd7e0498921093a 0x1fe43bd80a508e9)) (q (w 0x2cb444288ee814b 0x1a7449481a70d06 0x126448e839d1776 0x127449284610a8a) (w 0x247c264835f120a 0x248424a89230a12 0x24821afc91b0126 0x123c1af43958c9a))) (q (q (w 0xeee1ca892c86bf 0x269c2fa87ed15c5 0xe5463043cd8a8e 0x11b419c85250992) (w 0xce4247891e8673 0x15e44e8891a8673 0x19ac084439586be 0xf862bc89d08213)) (q (w 0x276449180951259 0x123c48f8339092a 0x246c48e83951252 0x2c641b044018932) (w 0x11d43be89a719fa 0xe741ca89290672 0xd7c200857f123a 0xeea1b0c48f123e)))))) (q (q (q (q (q (w 0xce431f846114d6 0x24741ce83951252 0x123c48f835f0afe 0x67219cc40106c2) (w 0x1a1c506435f843a 0x1a1c2154361830e 0x15f41438a350c6e 0xeee2fe89dc872b)) (q (w 0x100652785fd0e4d 0x1a9c2e181b50ac5 0x6141428068881f 0x1a1c196836d06d6) (w 0x10762db894886db 0x25b2214c5b712ad 0x3ac4fe44318b6e 0x10d6205845e8867))) (q (q (w 0xce2241c1b9100d 0xf84426448581ca 0x127e2db8974890f 0xed21abc35705bd) (w 0x147c00643b58c12 0x121c61c44a98a3a 0x115622a800c890f 0x121e32c84870ae5)) (q (w 0x127a281c6550671 0x13645b9449f890e 0xa1c22e8b6a8a3f 0x123c2b9453b8d0e) (w 0x1254218453d8cb2 0x14f40498d230a12 0x14f632c8573090e 0x14fe32c84950ae5)))) (q (q (q (w 0x29cc21f800f07bd 0x2cb425e852f0eb6 0x1d143ab87951082 0x1ddc3be89e70ef6) (w 0x172c1ce8b2b17f2 0x2134341849f0f4a 0x348c23084d30a7a 0x15cc21484870126)) (q (w 0x173429f84310cb2 0x15ca214c5b71156 0x1072218c6590932 0x15cc24784310852) (w 0x140a20ecc390cb2 0x96c2b3442981ca 0x2db4195425b8ad6 0x2722195c7eb0ff2))) (q (q (w 0x27d40e14431851a 0x30421fc545073a 0x127e2698a6a890f 0x259438b844d11fd) (w 0x14f62698b188a07 0x2f1229fc4cd191d 0xafa002c0c7000a 0x24c2063c3310382)) (q (w 0x1954049814307c2 0x23d417686591a1a 0x50e26e88dd118a 0x70659e87c9150d) (w 0x25642e0865118d2 0x1274685814304ae 0x1b3404984991926 0x50e26e8495091e))))) (q (q (q (q (w 0x194463485b30481 0x24c072825712b2 0x90636686550672 0x1b3432880630d99) (w 0x1b3460680928ad3 0x1b322b5c495091e 0x161e24a848f0ca2 0xbac19e883f133d)) (q (w 0x23843928a0315ea 0x2324451882b10ce 0x13943fc87f70ff6 0x9044cb84dd09ce) (w 0x195419c8c9318fa 0x32da120c5690d9a 0x125424c87f91626 0x105c28a433d891e))) (q (q (w 0xb7c55580f3001a 0x1f7c55c833b068a 0x24c259820b067a 0x15a447088671146) (w 0x50c36686550672 0x31a42d985eb0482 0x19642b58c670b0e 0x123c24c849d092a)) (q (w 0x2c4c24c8cb68287 0x123c0a1865b0fd6 0x20d44a94241892a 0xcf632d87eb0ef6) (w 0x90419e865112bd 0x125424781430932 0x90624a896f0b82 0x2b3c43988370ee5)))) (q (q (q (w 0x196c11b83030a12 0x1e543f582250cbe 0x1ddc4f3877b13c2 0x1f3a19ec46108ea) (w 0x231464388dd11b6 0x1c08e433d867a 0x1b543ad8baf07be 0x185c11b86a70ce6)) (q (w 0x197c32d8abd0832 0x1b8425e852f0606 0x1d143ca87eb161a 0x1ddc4f3877b13c2) (w 0x2d2c4a088c308ea 0x252c1d3881f112e 0x2a003c33d10b6 0xf7c2ae87650a96))) (q (q (w 0x2ae41bc83671626 0x12f41e984150b5e 0x20543f289e10e8a 0xb0c188832d034e) (w 0x23cc05980b70582 0xd9c3bd844d100a 0x10f440f885b0716 0x24bc29784430892)) (q (w 0x252c5318006823b 0x23ca003c9411696 0x1134402865f00ee 0x1e5c3ca877b1406) (w 0x25044618007023a 0x13f44a583a71696 0x280c00a40078cb2 0x47622588910f2a)))))))) (q (q (q (q (q (q (q (w 0x12540a18241000e 0xb0e2478499093a 0xcf4161839d12b1 0x12540a18241000e) (w 0x1e2478499093a 0x125432c848f1061 0x1c161c4991286 0x196c3288c26800f)) (q (w 0x2f04622433d8cb2 0x84c1c9436791ca 0x2fc2d384fb1466 0x11d423e863f08ca) (w 0x250446183030bd6 0xd9c543885b103e 0xe7442843679596 0x252c4be841d06f3))) (q (q (w 0x17ac1e8439392b2 0x34021e9c39d1292 0x10418183d319b2 0x10744128b1106ce) (w 0x12641c98acb0cb2 0xce424a8241093a 0x1fac3aa877b1626 0x27843f687b715ea)) (q (w 0xcf43f7879b0fca 0x50c003848f0caa 0x90618b82d68083 0x30da19ec57f188d) (w 0xd9e266865b0a12 0x255a1c9c49512d9 0xf4e4be8095094e 0x16ac56783030211)))) (q (q (q (w 0x1fbc501879b07a6 0x2394455886f0cb6 0x31a2084c97d0be6 0x15942928109091e) (w 0x160419e8949184e 0x4261c98c471302 0x125432d848f18cd 0x31ac61389a70fda)) (q (w 0x25621e9c1090bd6 0xf4c428839d091e 0x309c19e85eb1296 0xd5430741098212) (w 0x20720b1c163018e 0x1274467433d8992 0x311c2c088fc87a7 0xa7c1e9864f0bd6))) (q (q (w 0x311c2bf85810212 0x135439443d399b2 0x16e407a81030836 0x10c1ce87530b76) (w 0x239c4a587711352 0x20dc457871712ca 0x42432685eb0a8e 0x3364623857f0b02)) (q (w 0x2fd40d38d0481eb 0x26a461d81c503ee 0xf1c30c86170752 0x179c37b87530796) (w 0x424326896312fa 0x12744668043073a 0x1604472857f1292 0x134435543cb988e))))) (q (q (q (q (w 0x2dc3498475017e 0xd9423c85490a96 0xf2c50e89e70ee2 0x23944a488cd073a) (w 0x21bc41988ab12c6 0x305424e80f512fa 0x1604084864d07a6 0x2fe66c8c470afe)) (q (w 0x3d62fa833117e9 0x28744f38a490abd 0x15fc07a8ce68797 0xf4c60a8641188e) (w 0x2fe66c80bf0212 0x3d64b285eb12c5 0x3d4230848f19b1 0x2fa084c1090c9a))) (q (q (w 0x276405fc109091e 0x333c04a410997ea 0x17ac084898119b2 0x12642478ce70a4a) (w 0x1021c9c5eb0726 0xf1a020cc471a16 0x156c3d3875916ba 0x2fc2f388e70086)) (q (w 0x25f42a38659184e 0x1264673839d0e2e 0x123c66c8393188e 0x40c13283ec817f) (w 0x12540a18461171e 0xe7405f806301ea 0x123c66c849919ce 0x25f42a38041053e)))) (q (q (q (w 0x1c641c640638726 0x33dc61882410682 0xa3406086590672 0x2bca05fc71705d2) (w 0x118433188050b2a 0xa3405f865501ea 0x3044be8041122a 0xe4c38b8063182a)) (q (w 0x2612020c48f19b2 0x1061c980410212 0xdcc0b281f50315 0x18e33c833106d6) (w 0xf52030ccc900c1 0x22b205fc339062e 0xcec13940f5944e 0xe365ed82728213))) (q (q (w 0xafc30780830479 0x12bc0318331018e 0x26c34840838cf2 0xf7a1c9ca6b08f6) (w 0x1d741c983f3072e 0x9142f88159131e 0x1fac3bd866d0ce2 0x170432d87e513c2)) (q (w 0x29ec6544393897e 0x194402043d38b96 0x23dc0d4892087db 0x4e408541a991be) (w 0xa6c5614135826a 0x109c25e41398a96 0x15f42c743f38842 0x220c685888a8843)))))) (q (q (q (q (q (w 0x11b404982ed0482 0x110e256887e884f 0xc5c14782b5084e 0x109c0608442884f) (w 0x134c451889f1166 0x280c4d88a2109ba 0x110e328841c884f 0x28d2224ca0304b2)) (q (w 0x122c44d44a78afa 0x227c4ef88a3084e 0x109e18b8a030892 0x26c2224ca03071d) (w 0x47a27eca030286 0x644410451580e2 0x5022b5c4b70f7e 0x32644008215022e))) (q (q (w 0x20ec43b84270e62 0x20ec4c8414189fa 0xcfc0a3458790ee 0x1b7464c414786d6) (w 0xa3c2b589f0867f 0xc5c32f82590e62 0x14540cd456b9406 0x47c0ac8c991002)) (q (w 0xa3c23880bb0ee2 0xc5c32f82590e62 0x9542698a03154a 0x1b6c3618709000a) (w 0x32401a86950d5e 0x942138731051e 0x197c09d82590806 0xc5c15c8a03062e)))) (q (q (q (w 0x96420e85931442 0x314a002c28f1406 0x1405a88771566 0x9427e84270ee2) (w 0x197c09d82590806 0xa3c18b82b91406 0x12dc3fa40059442 0x12cc2458878806b)) (q (w 0xd412a80090dd2 0x256c06486af0e12 0x164c0028471013e 0x13f42138731083a) (w 0x4ec12c8403004a 0xc5c15c8a030cbe 0x9f2002ca21051e 0x60429d800d0096))) (q (q (w 0xa1c5ed8371028e 0x18e414388e88013 0x5044bf86070366 0x110c4b384d9175e) (w 0x197c2d78403046a 0x109c501831704b2 0x105c0428005004e 0x1a1c22b84fd10ee)) (q (w 0x5062108c708277 0x2a820a3c1b30009 0x1c14355825509b2 0x1dc442287bf174a) (w 0x6d40d6854f0a8a 0x16242be894d12f2 0x5044b3814711d2 0x287418b828f10ee))))) (q (q (q (q (w 0x13f421387311406 0x47a0a0c005004e 0x1b6c349877108ce 0x9c34a86ab0aae) (w 0x82442c814f0b96 0x16bc51a853b0096 0xa1c43b8687034e 0xdd4018414791d2)) (q (w 0xc643b80270d26 0x25e45a481df19dd 0x1fe433a85ef0bce 0x27b400686dd0e4a) (w 0x47c0a7807102c2 0x135c01886d90e0a 0x69c14f82f307de 0x131c05988e9050e))) (q (q (w 0x64411581470cc2 0x245c59d83411932 0xad4060895b0e62 0x28844688b691052) (w 0x13f4002813b0282 0x280c18b828f084e 0x12dc2a487708063 0xc435584e90d26)) (q (w 0x64411581470cc2 0x245c59d83411932 0x9c21387311406 0x50409d8525000a) (w 0x3044148b6910ee 0x288418b828f056a 0x22018c4fd11a2 0xba401840098d0e)))) (q (q (q (w 0xbcc4748009122e 0x50409d8659053e 0x140d984fd11a2 0x2a5c01a82548013) (w 0x155c3b88573035a 0x25c45ba86af0e12 0x9c2138731051e 0x197c2018005046a)) (q (w 0x19640048259062e 0x13f44c18a0309fa 0x56419f40098892 0x954053811f00e2) (w 0x1b6c398828f152e 0x9c35787090d2a 0xc5c32f8403084e 0x145018259046a))) (q (q (w 0x61c19d8c5e8063 0x4c44b883070d0e 0xa7c179812909c6 0x1cc418b8659051e) (w 0xd627e84491306 0xad43b884711981 0xd040d9855705de 0x1b0c07b8a21051e)) (q (w 0x2401a86950e5a 0x197c2018235084e 0x9c5018259062e 0xc43b84129800a) (w 0x21dc14785570ad6 0x9c21386ab09fa 0x197c2018005046a 0x6445018259062e))))))) (q (q (q (q (q (w 0x197c01a81291932 0x143988a03062e 0x1627e893d0012 0x9d2004c8390a61) (w 0x194444f4031849e 0x4a6329888e806b 0x4c644b84a10dcd 0x4c209dc6851125)) (q (w 0x170431287cb0eaa 0x2442bc857f115e 0x4c645b88b3011e 0x1f2450180150069) (w 0x22bc44b85c1154e 0x228c45985790afe 0x192c04788b70262 0x7da098c78d006b))) (q (q (w 0x5060d9808f0116 0x50437b84270251 0x192c45b8131038a 0x2f6c16e4129910e) (w 0xb9c0e2888b086e 0x1be44eb81f71126 0xd4047808b0f96 0x170431288870366)) (q (w 0x23c0488129115e 0x227a01ac64b116e 0x2b2a094c88f0caa 0x842098c8a30286) (w 0x22bc098879915ea 0x23c0488257092a 0x192c45b80351166 0x4c62d88620806b)))) (q (q (q (w 0x22da0a0c08f0122 0x224c1888331152e 0x1e0c3e48a03057e 0x1b4026806b006a) (w 0x51e027806f00a2 0x1e0c30a80410281 0x144036804d00d6 0x22ba0a0c04f00de)) (q (w 0xd40a3814104ae 0x201409441479166 0x42c36589e7084e 0x128443f889b0182) (w 0x4a6045808d095a 0x1f2a0b0c2ed06f9 0x58409441918d7a 0x42c3f8865a8253))) (q (q (w 0x21fc44d80c109ba 0x4a4451849d091e 0x22c04685b702c2 0x1b4026806b0f06) (w 0x221c027806f00a2 0x502085c035028e 0x13403587830322 0x13c037805100da)) (q (w 0x22bc01a8147110e 0x22cc08588b7007a 0x22dc01e88ae8217 0x28743e58adb0c46) (w 0x23c04887530eaa 0x222c1c688928253 0x21fc17682eb110e 0xf2444b84a5095e))))) (q (q (w 0x10dc1d485e70252 0x22c04885750ae2 0x69c01a878303d6 0x1b4037804d0216) (w 0x714027805100d6 0x69c047808b03ee 0x142444f408b8216 0x1bc456d88b70c9a)) (q (w 0x1bdc37e8a1d0f36 0x192409d88a30116 0x42c0d380350f06 0x1ac036806f009a) (w 0x45c04f00a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389533799),(1,123156577083445),(2,229256563482677),(3,1121528263241695357),(4,871611341558262914637089013792),(5,15089733908562725355524),(6,13825851550),(7,99135717566478937183559705),(8,25692699261632521009700884),(9,633901773564549390001686151337),(10,1711436585461620827),(11,1589821252104265801),(12,981874339568910491),(13,981891931754954907),(14,1121524964774281385),(15,4868347817744526730097136465829973),(16,1085498367583641769),(21,72846599242925462586622112),(22,6815701749346197538292087801585689),(23,4612100382032457539620),(24,14094681628726513729576),(26,129208118747153),(27,196819494387719),(29,4169401061505367711817),(30,16980582641),(31,106665380077737),(32,136905305702511),(34,145140366901257),(35,145140367032329),(37,13423018121),(43,15089778950057228369924),(44,1139541013624791229),(45,210030746722351),(46,3136315827835799674905),(47,3136275285543548690457),(48,3579051196403711025177),(49,76473745578086434208088216),(52,13691617436),(58,14942214005766452543494),(59,12147204117),(60,195720317820963),(61,84626873656075871471214600),(62,959373385405841557),(63,1040444776573755561),(64,959378883769442473),(65,626472924366119501976070168744),(67,113812272791734),(68,1387139475112747028),(69,9187523510818325209105),(73,136904634491092),(74,4612194978517769429065),(75,11437233557519181594646),(76,104465886945443),(78,8458074317541219453231778263777284),(80,1270064574820999191),(82,948296226047458071979697545298),(84,128149162370373057381564435),(85,563009331613106212),(86,116558635663509),(87,106663500800151),(88,16711901353),(95,616550359226831837539376447508),(98,10182836931263069331474),(99,77380587588807589803393184),(100,208915598319661),(101,9335119981415266427049),(102,927847638929727662),(103,13355929156956256428111),(104,9335137992515241025689),(105,117110136406169),(106,17780270328602092265278209970992627716),(107,810733705035440277),(108,3984938126017167007817),(109,1044962120096538807),(110,3984938117768413618217),(112,11476992165),(113,1252017190694215698),(114,123157383282747),(115,106115154305177),(118,873798943896756375),(119,106663500832919),(120,106664910143639),(122,1724947384008138837),(125,107898658781167084682641433),(127,633900564269596687129761243221),(129,3615976216347537866802),(130,208915598368813),(132,69823288326490336575815743),(133,127004599197713),(134,1535786851125076009),(135,1040437629345521833),(142,563012082338586697),(144,13503521126143666995231),(146,102265185853589),(147,4169446102449846394953),(152,13577312605488443686960),(153,12581102847218529484874),(154,10330451431642890444808),(156,227054654545955),(159,520014602124711450491128193193480449736708),(161,16711131229),(164,131407411994782),(165,563010433809391707),(169,25635856415),(170,188186834760201105790816354310),(171,9335137974922853712041),(175,14094708618988599263263),(177,5192923328738520218467713192099992),(179,9445737374571684036767),(180,102265051635863),(189,1297054836638056472),(190,1297089471455674396),(196,860291443482411160),(197,1008894837821505688),(199,4612172463818503004233),(202,886454532439454422123831173156),(204,122609372487854),(206,128451984121095870547787811),(208,102266259726501),(210,6896588785367528708635392838639698),(212,8855419042366013898842),(215,120960573808661),(219,1541591888941272553707278082113540),(222,94569275629730),(223,39216972425023949205077171292744253602),(224,54708505532546536245567561),(225,1927594522087743541),(228,16711680084),(229,196819493969961),(231,1612350795918204963),(234,10846928735012546469922),(235,14647174186978827886626),(242,1040440927611838622),(243,819750800968704162),(244,1035923583082487970),(246,210470662604424519479910858758),(247,14462598669197799194630),(248,14462675240287337824262),(249,1396148323836420118),(250,1139516820744839325),(252,29622261658783013325389849),(253,5192893576766296567811674495852569),(255,8671014676764122529950),(256,954869236425367636),(261,4169459615994957127721),(262,102763306790157805840408601),(268,15786103801519406409080031750452805638),(271,102266125508775),(272,869297544702107805),(273,102766516951505430213443637),(274,871582331471207830981475794968),(278,132506654728361),(279,4612194984015663161417),(280,1657386792661942317),(284,1612345296749518883),(285,208915598680141),(286,1080961229026295973),(287,14130714927699797483593),(288,93091900179183281451212825),(290,25636356143),(291,623985860247779603681343668306),(294,1914091971288031279),(295,210014304608303),(296,117572131562575955409108998),(298,6369414459848786694579663816376346),(299,136905372786869),(300,1711436585125765173),(301,1612345298024710191),(302,37782916801080430097506354),(303,210013633912911),(306,5050914266608091201115400295850036),(307,196819762864198),(312,28685404098480700806685067872293032377716230455302),(313,69823288358016634351583384),(314,1369121227842879528),(315,4612122917622981779509),(316,1369155862660481064),(317,9298240000213807407177),(321,8892375578158967365768),(324,8781695141206379913374),(325,65305546098163960627262069445190795268),(338,567611759402302399128611075080575586181136),(344,77379517592082922199187608),(350,1878047777616207907),(353,1121528263241343066),(354,1135026961187086431),(355,7527140876318724554900),(359,486442641329258546),(360,136903425523796),(362,14352066847730554765318),(363,11363577188362450542617),(369,11363577186163292930067),(370,554647916026431890785581834265),(380,948299853193923863182257569851),(385,1585320401322631193),(393,1724940787072720976),(402,112163139592379),(403,58830785069094),(405,69787005354763570852198053846448128004),(406,112163139592373),(407,12544200348022960529433),(409,130857454854339),(411,1720533389544751128),(412,16711630906),(414,102767550005180365070360661),(421,193137688850243785514731831302),(427,102816619421846),(431,578529539658616447770048764928558920663075),(432,8892344059559786389657),(434,13134590733973237112873),(435,4612194984565418975305),(438,8892344065607301841077),(443,15532464787827211018276),(444,1603340848153141321),(448,1468225710895726663),(451,8781690621113876734121),(455,1711436585461309493),(457,31606366857680927796083677327327200708731223457796),(458,596759038729724008855957414057),(460,12544348966810664149065),(464,15532644931812305838116),(467,1008916274069856328),(471,1468216364308684866),(472,1468229558850871362),(474,132506654990537),(477,1612345298024783945),(480,34156213174252132622835785),(482,1531274456948449348),(485,15385399762888094793796),(486,883943896555271544264851079241),(487,8892402629995180630192),(488,20771479618803674140389415926234136580),(489,563003835665784909),(490,37782326334113491792052244),(496,136905372786881),(502,136905305579631),(505,12765561280206010441799),(508,1603350193733214249),(509,29621708125842119395303462),(511,195719647174733),(512,1720571877149917263),(514,8892389116999288594608),(515,8744797139563191902377),(518,11363577187812560371741),(519,7870456373679777930733653311225860),(520,1008926177526276180),(521,74961924220797439194628246),(525,831994842449487004186045874184),(526,15704498285),(527,9777116656828877504516),(529,9445818463007429484711),(532,1121519467215880360),(533,123159329726664),(535,633898146602654643219580125360),(536,32644945142701061795405877),(537,127005875314841),(538,1008927826593300680),(541,8523395661787611512982),(543,31132976170904537451110420),(545,14697865325),(550,12544222869319833788441),(551,14315177848892333588552),(552,12396716473473078771788),(554,1085482422651699358),(559,1008921229322191048),(565,1801489334609272867),(567,945815207554394462858520952838),(577,72846303896837706816471203),(578,1121519465001287848),(579,31132976170904537451110425),(591,4612194979067458134084),(595,77380144857966264375058601),(596,15101321390),(628,1947341606001797778061369811271684),(637,1720568578212331599),(638,1878137942200246325),(640,68726657818669),(641,841874491201748636660444962901),(655,1711436583984865309),(661,563010433742258268),(662,195717969240100),(666,1711436583582261277),(669,8892393616748611903657),(670,4612194975218764759113),(671,14020088499305101828141),(681,4612172440176251281444),(692,9187487471583462662237),(697,138555110015085),(705,1715924790449496119),(707,614041835974208503625103327248),(709,3800443657084633423922),(717,15827743316089871400992),(718,37782510954696407830143008),(721,7971749568271073798052581579292676),(730,107214464712869),(734,12987070831177568460873),(735,130305551278274),(746,132507057873052),(747,72846082666534654589804701),(748,3383607),(751,136355548881003),(752,4612194985665668710460),(753,37782916796577929981739082),(754,202867143884836),(759,14093794414105383624759),(762,6936790977129120153673),(763,76170591758967934468964425),(771,132507192090782),(775,1008905833139126424),(787,1711436585058967637),(802,237501088940082),(803,348489191385908021954627423479973012504666),(817,563009333156814868),(837,14351864145614343290884),(838,1720480623255535726),(839,14499438098204019703812),(840,1769969080590188548),(841,14647012050793696116740),(842,14794631044877875544068),(843,15089787958356128956422),(844,4612194985665668808784),(845,76473450484245342916714665),(846,3615976216347537866788),(847,3514709),(848,3547433),(849,117110606307481),(850,3252489),(851,14315015698961427202052),(852,12544222866021097578525),(853,14610163604140780027908),(854,14794640053176776130566),(855,14942204997467551956996),(856,4058725100662133604402),(857,14351918195407746891782),(858,3416427),(859,14610172612439680614406),(860,124825206662251983023669283),(861,127243058301481241373081635),(864,3252501),(867,14056855885013754445856),(868,136355147202671),(870,1008926177526521949),(871,131952670105653),(872,3514649),(873,3547417),(875,3219739),(878,1342130966160039973),(879,15052948534298516406290),(880,12765570287955625025562),(885,233103042428978),(886,231453774987314),(887,235302065684530),(889,3252519),(890,1139534415615500477),(892,3449129),(893,210013902397502),(895,98959737905157),(896,3186987),(897,3219755),(899,2433861836607928409737972631427313985704641059885557006340),(901,3514715),(907,136905304703000),(908,3449141),(910,139101912703165),(911,3547445),(912,1603407919570575428),(914,3449143),(919,3383611),(920,3416379),(924,3547451),(925,3219773),(928,4058770141606411051078),(929,9187564022331767832712),(930,3383643),(931,4612172461069388365874),(932,139104396091548),(933,3187015),(935,3252551),(938,3449161),(939,3481929),(940,3514697),(941,3187019),(944,752757008528485587979675664392),(951,3416411),(952,229254751731762),(954,9298275966336650412092),(956,1603340845535633449),(957,3449173),(961,579387977797812130688010534940),(962,1053968770869878868),(964,874061837441627045458747236434),(966,1085496718383702182),(967,132507192058014),(968,106115422920868),(973,3514721),(976,1630365194897940554),(977,9445602263833278390425),(981,1085496718316200105),(983,129208120107174),(984,463924643997802569),(986,3383659),(987,3481963),(989,37782916783066031587999818),(991,14647124667723489001476),(992,3187055),(994,562165081495519316631958159016609311752198),(998,633898146676441619514552549552),(999,871582331471207837581767057492),(1001,563009333357953084),(1003,11363577185613537116185),(1005,1612349146650714147),(1006,99517077930132),(1009,74960263815619088436625428),(1012,4612194957624632320041),(1017,12544632746364417777746),(1025,14020088499304699224117),(1026,1531292598890307604),(1027,8892371081156141301924),(1028,1135039062929571936),(1029,1711436584387567645),(1030,139103322218668),(1031,126037194979183609986588754),(1032,1711436585461260333),(1036,139103053717676),(1040,11585118260682169860122),(1042,23891640325),(1043,2892123),(1046,76473450484245892672528553),(1047,864774695164502069),(1054,3925101312243646365339898694696243487249055748),(1056,8519572712786697987837128723267588),(1058,1603350193397932105),(1060,210013029621815),(1063,569483248557709473859642834972),(1064,195720318378052),(1066,1135044011469643900),(1070,13577366650333441122352),(1072,508960090314416201),(1074,105565600006207),(1076,196819762864166),(1078,1085498367583789254),(1080,3615944689500274704420),(1082,117110941851805),(1086,11437260581316170539046),(1088,1135039062929375304),(1090,69521056871586679282237592),(1092,11437233557518980341782),(1094,12282282137),(1096,1585335794821455952),(1098,242661940067096224629841535001),(1100,1396148323836420134),(1102,563012083009699932),(1104,2842939),(1106,210019003187310),(1107,1135039062929473620),(1108,2793753),(1110,1711436585126027349),(1112,113262516822174),(1114,1116993324109840424),(1116,23575750731575332442406918),(1118,76473450493255292561400001),(1221,3121509),(1222,187475122028636),(1223,14462598659850004201478),(1225,2089281327771555914135819929124868),(1226,1008922878186094661),(1227,210014103363639),(1228,77380587593332631518388400),(1229,11437260581316170539030),(1231,14499483139698522718212),(1233,22885023838),(1234,93695551328666912121307177),(1235,3481957),(1239,8264952076524132671509),(1241,1630363545428901930),(1242,14130629349410131820570),(1243,1630371791967707210),(1245,1630365194897940522),(1247,4612172463818167459913),(1248,195720318345252),(1249,1603335349118509092),(1250,3383655),(1251,9335115474518916210876),(1252,3984978655114875707442),(1253,116554340130821),(1255,127007083389097),(1256,136905372795073),(1257,508963389050601522),(1258,9335115474518916210869),(1260,139104932921537),(1261,195719982514212),(1263,1711436584387829820),(1264,3383679),(1266,13171227499348166475796),(1267,3416405),(1268,227806659411204222243425370132),(1269,227806659927713056307292815380),(1270,11437233557518980210713),(1271,2924885),(1273,3615944689499939045396),(1275,954870333856481429),(1276,2974043),(1277,9445818439364976648352),(1278,127005875314838),(1279,1724175665335251888982071854546948),(1280,4169450608247355957303),(1281,3416445),(1282,102761830983068567139164197),(1283,140754200354985),(1284,25636249679),(1286,9445818439365110866080),(1287,8892344059559652229280),(1288,1603343596932210761),(1289,1035928530884771990),(1290,25636233278),(1291,127558852468899),(1292,4058562950183015301158),(1293,106115422937254),(1294,3416421),(1295,34897276692587550453281043164595659307010538651652),(1297,242661940399196172998576349234),(1298,1720433887635169342),(1300,106389051217826614434390085),(1301,15385147558010427162674),(1303,1724931989905834016),(1304,4058720597063177469984),(1305,210014304690223),(1306,77380144857966264442167465),(1307,106115422937238),(1308,196820165517350),(1309,196819494158374),(1310,196820165517382),(1311,3121493),(1312,267415602438437107638873694244),(1313,9445818439364641153184),(1314,14020088508102268952661),(1317,37782326334113491792052260),(1320,563010433809350718),(1321,14020606462196490149980),(1322,227056533880894),(1323,25637150814),(1324,132506722296015),(1325,9445818439365111021737),(1326,106115154436265),(1327,139101174407316),(1328,9445602263833278406807),(1330,139104865747039),(1331,84627500836372126210662420),(1333,563012082405703748),(1334,8560329682332281020552),(1335,14462751801482010001480),(1336,136355617038435),(1338,470968576149796767899684002923542193684484),(1340,3984960641266122113097),(1342,563012083211010128),(1343,210563859537958),(1344,202317723713553),(1345,8892344059559652229273),(1346,12544200348022960726041),(1348,12101424440460393652249),(1349,11363460092572981239833),(1350,7343049350197241128486661276581930),(1351,62129588387908),(1353,127558852591727),(1354,1711436585126076501),(1356,873797844787806359),(1359,33249076024624198285975602),(1361,462799306858620840592785710223284575977476),(1362,1711436583582212125),(1364,13577312605488510935113),(1365,127006345191599),(1367,210563725279268),(1368,3984938119419493163028),(1369,1751954682080706564),(1370,132506923622601),(1371,1071983718196240547),(1372,210014305083486),(1373,1531277205727518793),(1375,210013230948383),(1376,441404446032224311),(1377,227055728476210),(1378,1612349146650828835),(1379,242661940067096226279310377001),(1380,3449191),(1381,193520556802065),(1382,3137847),(1383,12987016787982040137801),(1384,13208364209366475661353),(1385,93090424309049696622772249),(1386,1603340847884443689),(1387,3121505),(1388,4612122919274463854624),(1389,195721459228708),(1390,25569378398),(1392,563010432869826620),(1395,4169459615996366512183),(1398,106115422937241),(1399,1071984270166646959),(1400,563008783803654212),(1402,3481969),(1403,93090424295537247869239321),(1404,508965588275281993),(1405,7822243745501602414744),(1406,4169459615447751761993),(1407,539805937576373744988202942519),(1408,563010432735363132),(1410,1531274456545697812),(1411,12752183335),(1412,32644613074284487991795737),(1413,1657393389933281360),(1414,1891580569482674205),(1416,1477290636524396551),(1417,3449189),(1418,187473981096004),(1419,210014103330863),(1420,4612194975768520573001),(1421,11363464597822077575204),(1422,210014304657455),(1423,25692219556204164505796614),(1424,15705358435),(1425,32644797429120939409686569),(1426,9335137999663073337517),(1427,3615976216347537907748),(1428,29622077164319030540410921),(1429,1531274456948449353),(1430,140754200436905),(1432,8560099994902725992584),(1434,94569275646117),(1436,4058725100662133579829),(1437,1414163272303042586),(1438,229260322119787),(1439,228705801035831),(1440,127006345191593),(1442,4612194985665668546608),(1443,196819964190758),(1445,981901280421765192),(1446,3615944689499939160084),(1447,1058459725174702275),(1448,13577366650332568428592),(1449,812187196989004174504354979865),(1450,210013902397534),(1451,1720433888440623195),(1452,13355938164705535516714),(1453,1711436585126076507),(1455,1053958868621434964),(1457,188181697009966716149051817988),(1458,14020088508102268952667),(1459,77379554359468630784475293),(1462,210013230915615),(1463,72846562344937564031951017),(1464,83419239239165634297397269),(1466,1711436584387518493),(1467,4612172441275964235802),(1468,77380144799411771899748512),(1469,126034132639500296744484900),(1472,860248008880275494),(1473,136353670561861),(1474,11363464594523139973140),(1475,126458065084500),(1476,1531274456545771597),(1477,11363460092572981370921),(1478,139102851514458),(1480,188180185373013794954013704196),(1481,139103254167648),(1484,463922444169076791),(1485,37726237701609613682603340368872850858710633857028),(1487,9187564039375808790587),(1488,12101392913613734617113),(1489,14499523693536048365572),(1490,15121510078609214046209153087049875460),(1492,104575662488404121520398365),(1493,136903828127816),(1494,1085494517682479270),(1495,1582216135013560243774555336785924),(1496,1008921229187940551),(1497,139104327958634),(1498,7220805245081456353340006162628614),(1499,2089298664070889265111775794298884),(1501,4169428084752600760393),(1502,118780540864369113610452996),(1503,9445746381770938777753),(1505,15121652085187000624538223610226065412),(1507,269893900405549592242462785540),(1508,12752183449),(1510,1878069771338784859),(1513,1878059874593038386),(1515,1744920),(1517,113262651236535),(1519,9445818463005819003055),(1521,1720437187243630647),(1523,12986944728738130665545),(1524,14351949740946371952644),(1525,1085496718383702214),(1527,127558852468905),(1528,132506654793897),(1529,7121258459103539544200),(1531,1603340846676647972),(1533,130857387450534),(1536,8377598313280522735265044985069572),(1537,16644915299),(1538,1333096278779002897),(1539,8892371081156141301896),(1541,107603696140611235883851812),(1543,132507124949193),(1545,1477227411921223688),(1547,4612122917623183138869),(1548,210563725279300),(1549,136904230830164),(1550,112163139526820),(1551,8486457095857577295910),(1552,1612349146919657510),(1553,72846562344933714600403120),(1554,1117024661466939560),(1557,138555110064358),(1558,1711499815500619836),(1559,9187564039375807799349),(1561,14020642490993509113948),(1568,864793395117137981),(1569,8855392020768249675860),(1571,131957100691567),(1574,1135006073419169829),(1576,1053968770064572488),(1578,1711499812682047580),(1580,12986944728738532925465),(1581,12986944728738130272281),(1582,136351656140851),(1585,119988322814695694584037380),(1586,14020390289414376366172),(1590,508966138702184496),(1591,72846082585455016682102953),(1593,1720507014755909726),(1594,954862088324022309),(1595,76171182126842490926989436),(1597,138554169589859),(1600,209465354575908),(1602,633893310345870262656795377840),(1603,8855446078258770772049),(1604,63140865341167904900768945786106986500),(1606,29622077164319029198209049),(1608,14094924861593392865383),(1610,102761830983068566870712357),(1611,11544002637),(1613,3137899),(1614,14094393438491462467694),(1617,113262651170966),(1618,1603350194001715241),(1619,9445872506202152771771),(1620,1603350193397997645),(1621,52178243255081260602010120081843200026),(1622,4612149942521025634345),(1623,563003836001329229),(1624,1008908583192756275),(1625,199019188805706),(1626,954852741670437013),(1627,107603253436822849469349984),(1628,1860040527677186101),(1629,170158299238519165949625360481938172854276),(1630,918840439003750556),(1632,10182981076687983411221),(1633,8892375574860164022408),(1635,113261980008599),(1637,1116991667460038697),(1643,14315177857138872139851),(1645,136905372475561),(1649,1139547610426122409),(1650,62129588224062),(1653,871570240589225271613673144372),(1654,37783101322573158076080181),(1656,11584929111147557642266),(1657,13577366650333441040457),(1658,15385080012813586194474),(1660,1860045475479511093),(1663,309512817329053221160864653332),(1666,139101174407332),(1667,61662338058802992224895112),(1668,7121267470700303794324),(1669,136904701305001),(1670,1135030266031145053),(1671,17115291237433247915540746219387142148),(1672,127244054709397895025958953),(1676,1008926175513010230),(1677,7707625162205517230153575222607876),(1679,1135017065582338117),(1680,102767992727026588422127636),(1683,102766959763461580337676370),(1684,7822234731155253559447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042d885e50c3d 0x2440458579115e 0x151c08581a7011e 0x13403580350f06) (w 0x13c037805100da 0x22bc02081308117 0x1f2c56d88b7007a 0x301437b86f9143a)) (q (w 0x1ac3c1808f0122 0x1bc028806d009a 0x42c0d3808b009e 0x1e2201ac8b3006a) (w 0x2b2c44f808b88c2 0x50c451889b0126 0x161432c8495091e 0x224c34180350c92))) (q (q (w 0x299c4548804811f 0x226c04980c1113e 0x225c24e848f10fe 0x23404788870932) (w 0x4427408d806a 0x1340288035011f 0x1ac036804f00de 0x222a046c08d115e)) (q (w 0x28e456881c5114a 0x27843e58ac90a8a 0x22bc2f68a810f8e 0x213c04688b7007a) (w 0x1bc0268051006a 0xd6035806d009e 0x236311864b0081 0x1c7201ac0351165)))) (q (q (q (w 0x4e29d80130bb6 0x201a048c4570019 0x2764449410b834e 0xd444188b30b02) (w 0x336c04a88ae8253 0x226c26e8499112e 0x220c4598893091e 0x4a609488b7006a)) (q (w 0x22cc09484951145 0x225c43088a28253 0x22bc44d889f092a 0xf4247864d0932) (w 0x4a404741319166 0x13c037804d00a2 0x22ba026c06b00da 0x220c459804d19b6))) (q (q (w 0x224c09888b7006a 0x8c20f8046806b 0x13945c44023806a 0x13604a8908808f) (w 0x13e3e6842d0c75 0x1464b2803d12cd 0x3232035c5891469 0xa5c631406d851e)) (q (w 0x23e33c885680df 0x4a6439868310ad 0x4c624e848f1109 0x216c2478c1310bd) (w 0x21dc01980390932 0x151401b87b30eb2 0x4ee3428856806f 0x1d543e583ed1551))))) (q (q (q (q (w 0x219c1b388631622 0x21ec2e086150276 0x23c094849910b6 0x194407f8862811f) (w 0x28744398a1110de 0xf1c425875304ae 0x219c42f839d00c2 0xe44238495091e)) (q (w 0x23c24c885b0066 0x1274421803710d6 0xdc435808f140e 0x39c3c782888067) (w 0xce0198876806f 0xe650184430cb5 0x27843a28ab90725 0x17043dd865b0fca))) (q (q (w 0xd401984d308c2 0x247c2088848811f 0x2e6448b40e79216 0x24aa094c92b12f2) (w 0x347c34e413b98ba 0x5064b4895d08c2 0x257463d8d1f0abd 0xd44c9414795b6)) (q (w 0xcc01a8a7482c3 0x66e01a86a68323 0x1aaa0fbc035133d 0xd402b4209806a) (w 0x84601a86ae80af 0x1d2115c0350d29 0x1ab203ac033006a 0x1a5a11ac033006a)))) (q (q (q (w 0x1aca13ec033006a 0x1ada144c0350066 0x263a15ac033006a 0x1a2a19fc033006a) (w 0xcc34943678066 0xcc01a8bc286fb 0xe4e019868e871b 0x4fa005c0330015)) (q (w 0xcc45c413f8066 0xcc01a8a1e878f 0xfb601a84e88793 0xfbe01a8033175d) (w 0x7be019803503dd 0x9c601a803304e1 0x168a201c0330d21 0xd45de441f806a))) (q (q (w 0x109e0198be88843 0x2102216c0331745 0xcc0f84437806a 0xcc01a81ec83e3) (w 0xcc01a815483db 0x110e019883c82ab 0x2e6a224c0330f7d 0x1f12238c033006a)) (q (w 0x2eda252c033006a 0xd45e344ad806a 0xd401983d089af 0xcc01a82d487a3) (w 0x13660198ab285ab 0x13a601980351749 0x145601a80331545 0x14ee01a80331975)))))) (q (q (q (q (q (w 0x2ed2152c0350549 0x2c7a2a7c0350066 0x32222b5c0350066 0x30022b8c0350066) (w 0xd45b145758066 0x6de01a81b68aff 0x27fa2c0c0351a35 0x343a2c6c033006a)) (q (w 0x1c1a2c7c033006a 0x8622cac0350066 0x27210cc033006a 0xd2a04ec033006a) (w 0x9421a5c033006a 0xa2a128c0350066 0x352145c0350066 0xcaa06ac0350066))) (q (q (w 0x11ba195c033006a 0x103a237c033006a 0xd45c8440f806a 0xd601a85868b47) (w 0x66a019c03300dd 0xd9c0cd406f8512 0x12f442485808b0f 0x1e1c3f587f9097e)) (q (w 0x23a466589168b03 0x112426782088b57 0x3522e1c4c30982 0x7145c045c59752) (w 0x25fa2e7c2e105be 0x107432d45df8bbe 0xfb609e83ec8bd3 0xac22efc0410bbd)))) (q (q (q (w 0x1d243348819050a 0x180610b84e88bd7 0xce211fc23f16ad 0x1d3c15a46118682) (w 0x18c10181628c27 0x58e01e8d050cf2 0x352101c21706cd 0x271a30bc2150426)) (q (w 0x209c62c46198e3a 0xbac4d2461f9752 0xad437981d48c43 0x189666d893283ab) (w 0x196423684950bed 0x18b653f866e8bef 0x2eac2fb862512c9 0x250c0938b8c8bef))) (q (q (w 0x25a402889610932 0x338c49941278bee 0x49e2fb8969024e 0x49c2fbc49512bd) (w 0x18962478950824f 0x193c0d44127824e 0x27620d4c03d024e 0x1274292893302c6)) (q (w 0xb0c4b446358352 0x11f403b865e8587 0x1e9c4d3869f0fda 0x23dc44281a713b6) (w 0x250c4b0839d00c2 0x24cc161849907c2 0x231c686812711be 0x11b431a8969093a))))) (q (q (q (q (w 0x194c20e40778a4a 0x95c4b08647031e 0x1a0c4a1849d15fe 0x11b448681270932) (w 0x2eaa03bc07712d2 0x343403b8965012a 0x24cc4b4846d0a4a 0x250a0d4c1a900ef)) (q (w 0x10457e89330106 0xf4292812712c6 0x1dc0d4864b00a2 0xcfa03bc62500a3) (w 0x1dc2fb40838be2 0x49e2f9820a80ef 0xeba0d4c07712cd 0xee45a7420b8c26))) (q (q (w 0x15f4027856e8587 0x30c2c3404f850e 0x118453c43b98176 0x67e0cf81e88bef) (w 0x25cc68682c5159d 0xb1632985de83d3 0x113e5048289089d 0x2574686801703d1)) (q (w 0x76328801c802f 0x336c00bc0171309 0x12540588077127e 0x24b2058c94f091e) (w 0x302c0fd81a70f22 0x9ec12b868312f6 0x1df44d387571512 0x1dc49f8d0d1656)))) (q (q (q (w 0x234c02f89031a3e 0x257448c80b111d6 0x31da0f4c94f091e 0x9ee049865104ae) (w 0x234c02f890303d2 0x257448c80b111d6 0x127424a894f091e 0x1254247827a8163)) (q (w 0x127457b88d283d3 0x26040a387a90e3e 0x744758c4d0ca2 0xce40f48903051e) (w 0x51e247895d0caa 0x7a63d687f71921 0x69c0a084951a19 0x2c42a288850283))) (q (q (w 0x9ee0a3848f12f6 0x123c4bd85450281 0x21544c24141828e 0x2bec309c1c51472) (w 0xf2c3d6827b0282 0x118468f897b0a8a 0x123c4ae814700ee 0x125400b41418162)) (q (w 0x51c03b814104ae 0x24fa00bc94f091e 0x10fc49686131436 0x1ddc4e28d0b12f6) (w 0x240c12380c108f2 0x347c4a788d3002e 0x51c03b84610162 0x126424e848f12ba))))))) (q (q (q (q (q (q (w 0xf5c1098586802f 0x16942d3829b07b6 0xcfa058c7b51586 0xbf41c986750a26) (w 0x144c3584141853a 0xcba0a3c1ef067e 0x1ddc0a381f709aa 0x85c10981411586)) (q (w 0xf641ed83d7042a 0x5a0a0c5a50b4e 0xc4c63941478c9e 0x24ec49c85090896) (w 0x193403b8935125e 0x125401e864b0082 0x1424517884883df 0x91e18d83ee8427))) (q (q (w 0x251213dc4610a79 0x9ec03b42fd9632 0x9ee4a2846d0126 0xbf6269846105f9) (w 0x23244a28cdb05c9 0x15a467f890e8627 0xce436783171a16 0x118403b80930caa)) (q (w 0x2324060846d0c86 0x27b4519846e865f 0xb921e5c2e90682 0x1fdc1e5890f1a16) (w 0xce465884fd0e46 0xbf413d80770caa 0x25bc14f88c9128a 0x1184189427b865e)))) (q (q (q (w 0x1b8a172c93504f6 0x4ac050817d0dae 0x1d0c59d88e114ce 0x21f438a81c50e5e) (w 0xb5c4f681f30682 0x32c419c80c105d2 0x28614f80770caa 0xc4c470863f1129)) (q (w 0x1c8c050890f1a16 0x32c418b84fd0d96 0x1dc04986550672 0x251414f827b05ca) (w 0x12c23688c9126a 0xce42ba87668143 0x1d5c3c8841b001e 0x1df40d381ab0b96))) (q (q (w 0x349c34e8a790eee 0x1b342a2804308c2 0x24c4b588e100ee 0x185412b8cdb132a) (w 0x11b446489451056 0x5f649a80a111f2 0x9ee0be82fd12dd 0x23e44b683cd196d)) (q (w 0x17044a2846d0142 0x1dc328817d12de 0x50c53540a184f6 0x28431f896f132a) (w 0x126424e817d08da 0x50e32984848143 0xca0bec6530bd1 0x2cac497403387b6))))) (q (q (q (q (w 0x9ee26e87f90ef6 0x1954620825718a9 0xb5e236865f0126 0x280c16b827b00ed) (w 0x110a13dc4dd0fee 0x54411b82451036 0x12fc298865b0cbe 0x1dec3a287950fd6)) (q (w 0x24bc595877713ce 0x9ec26e84610a12 0x9c424e882e82a3 0x24ec12b8c4111e2) (w 0x1c6419c8093120e 0xb5c3f2872f0fd6 0x9ec338868d09ba 0x544028865510ca))) (q (q (w 0x254050846d0932 0x126449780a109ba 0x137401c87f682a3 0x336c47f40398142) (w 0x1374479809501ca 0xce2138c4990142 0x230a13dc655173e 0x90438b849d012a)) (q (w 0x200c3f5871909ba 0x25448a42418142 0x137413d82411212 0xce413884990142) (w 0x132120c1510caa 0x19440208c9d132e 0xce401c824104ae 0x11b426e80930caa)))) (q (q (q (w 0x17a201cc4990142 0xcf2026c04115ba 0x1fdc3bd8a03002a 0x1dec2c042418ff2) (w 0x137419e8837122a 0x1842138c50908c2 0x1e6c56789090ca6 0x19c413880150fde)) (q (w 0xa7c12b804d0482 0x23a138c50909ba 0x1e6c19e8acf103e 0x13743f587ef0ef6) (w 0x2db4252427b8a12 0x5419e89150eee 0x904026859304f6 0x1594284846109ba))) (q (q (w 0x79c0d185ac84f7 0x1e3431984230856 0x17a42d78cdb0c06 0x68e34185790cb6) (w 0x24220a1ccdb0285 0x1bfc2ca41e79656 0x10942d082b50dda 0x52c3388245094a)) (q (w 0x10740f38b6d1092 0x27843a284bd0286 0x68c3f587e50ef6 0x1594138827b0c2a) (w 0x11840a8849909ba 0x28401c80770a12 0x194c5958c508287 0x212419c866d09ba)))))) (q (q (q (q (q (w 0x5f20a8c0a10a12 0xce40a8877b0fd6 0x28428484dd1092 0x2b04146832082a3) (w 0x8442a2873f0dda 0x8dc595881f128e 0x12f425f83f7025e 0x280c3b7865b0cbe)) (q (w 0x5443fc87f70ef6 0x284284846109ba 0x12fc0ac833e82a3 0x1d140fb8671048a) (w 0x1ec42e585cd13c2 0x26fc3bb877b161a 0x242448881e70a8a 0x14240a181511026))) (q (q (w 0x137401c807708c2 0x33aa01cc4990142 0x140c1128509089a 0x342c049814380ee) (w 0x1e6c3f5877b08da 0x6920a8c49d0fde 0x2b3c3cb877b1776 0x91418182888347)) (q (w 0x27843ca843704be 0x140c3bb89e70ef6 0x68c41b89770e2e 0x1dc284846109ba) (w 0x68e050846d0126 0x230c2f689a30899 0x68c4a3894b11e6 0x342c04980770a12)))) (q (q (q (w 0x196c32f8237093a 0x11b426e849902a2 0x294a0a8c0390142 0x28426e85e90ca6) (w 0x126421481428347 0x1fbc3bd879b093a 0x13740a881a30fd6 0x42452841438142)) (q (w 0xe405084dd08da 0x144328841d0082 0x50c68580a10a12 0x132084c039093a) (w 0x13605084dd0ca2 0x1dc1208a5704e5 0x127424c8109009a 0x50c050846d1a16))) (q (q (w 0x24c003404d8072 0x66c2e689be800f 0xa2441b871702f2 0xd145dd853117ce) (w 0x97c338808b0686 0xce44408241003e 0x142400382650932 0xa7c026809300ee)) (q (w 0x196423684dd0286 0x10941a540078142 0x91425e84bf02b2 0x12fc0ac834a809b) (w 0x1d14338824504be 0x19b2084c50913c2 0x27843a28671009a 0x1fdc0a985a2809b))))) (q (q (q (q (w 0x24bc1cc809d0a62 0x11341118b75095e 0x1ddc28484611036 0x11b432f82370f26) (w 0x28426e87e50cb6 0x2743f988f0813b 0x1ddc3f2865f0622 0xe416484dd009a)) (q (w 0x276050850908c2 0x197c63283110fe5 0x28426e87770fca 0x12942a883928287) (w 0xcfc56185a1070a 0x12fc212811b05fe 0x19b41228abf097a 0x50c4f087450ce2))) (q (q (w 0x1184284809d05e6 0x1c30a80a109ba 0x74072409d9036 0x24c32a82570672) (w 0x284236809d00a2 0x336c098401d800e 0x1c01c89d10af2 0x11d42aa865a80a3)) (q (w 0x1fdc3bd8a03101e 0xb7419d86710ff2 0x5cc5218051033e 0x196426e808b0a62) (w 0x11842c28cdb0d06 0x15e404980770a12 0x1c01c801d13a2 0x5f2028c0a108da)))) (q (q (q (w 0x39419c804d0fca 0x1dc230850900a2 0x274466d85790126 0x28423684dd003a) (w 0x1e00380390592 0x1a00ec7450dc1 0xdf43af4007892a 0x13600381c88073)) (q (w 0xdb2028cb251019 0x1de22d845717b6 0x22e1eb84d10979 0x222204ec0750e25) (w 0x22c468340a1851a 0xcb44fd8165030a 0x115c22d868718de 0x50e4e584488263))) (q (q (w 0x197c09f83fd09ad 0x1fe4586852f0cb6 0x242a09fc7970fd6 0xf448c8007091e) (w 0x242468c803a82a3 0x1934487890d0932 0x242c0038919092a 0xee0a88915091e)) (q (w 0x151451d825b03a9 0x28d40b2878e82a3 0x566143836b13f6 0x5ce14384050101) (w 0xb4a0d1c6030c6d 0xad203cc079052e 0xa1c54141a583ae 0x75e155865c8393)))))))) (q (q (q (q (q (q (q (w 0x12a42eb41e78aba 0x8962e581f68447 0x33211bc5c700dd 0x175c3a440cd869e) (w 0x90634380510cd2 0x22f430c86311909 0x2d9a12dc45b0d0e 0x90412d87490c5e)) (q (w 0xd8c31c425b8d0e 0x13d422d85db0a86 0x96e343825b0e3a 0x9963438b790c31) (w 0x9b40b784390019 0x13dc0c2836f0a86 0x1a1c2ed87490e3a 0x1222136c6290c56))) (q (q (w 0x3cc307427181e6 0x9ce5e482df06d2 0x1fa13dc2d5132d 0xdf203fc1e10f5e) (w 0xe41ee42d78526 0xb9600586de8073 0x161a17ec1f714dd 0x24aa189c3db07ae)) (q (w 0x1c0a3432f8672 0x25641f08c1e867b 0x343420881c5113a 0x195449884951436) (w 0x193c00b800712ae 0x20221a5c48f0ca6 0x8bc0a3434f8296 0x194c4ab86550352)))) (q (q (q (w 0x12544a0895312b2 0x1c443b041478932 0x71c1598143063a 0x1ea407d86a10e3e) (w 0x151c63a80dd194a 0x255c32a81a9083a 0xf400b86150ca6 0x95c47a82e7051a)) (q (w 0x127446280430076 0x250410088dd028e 0xcf4498834b0932 0x19540d440fb891e) (w 0x107407d834e8287 0x50c3298041002e 0x5c00388a70942 0xb420a3c64f01f6))) (q (q (w 0x19543c289510296 0x5c20e800701f6 0x123c3298147007a 0x446088860e81f7) (w 0x12120a3c6510351 0x464184420181f6 0xb461818442845f 0x5a173c50d0f61)) (q (w 0x19340d4404d809a 0x169219ec4610613 0x7ba1a5c5a70c2e 0x1302026c04d0932) (w 0x8fa0f7c5c30996 0x11c43cf423f96be 0xd8e27481ee869f 0x47a1c2ca8b0695))))) (q (q (q (q (w 0x294336411f80e6 0xe9c2648b4b0bda 0xf44a5864d0352 0x1c00b8495128a) (w 0x29624784991282 0x19e405280ff128d 0xf44a58495128a 0x1c00b864d0352)) (q (w 0x13424784991282 0x13467180e4814b 0x25040038495002e 0xce424c80a5091e) (w 0x151459c439981f6 0x23cc1cc89470bda 0x6a45a583a7014a 0x125401e864d1296))) (q (q (w 0x12644a08007002e 0x29607d8339091e 0x25dc38b848711fd 0x2cac4f38795159e) (w 0xf423080fb0672 0x2942648007002e 0x10fa1ccc1a90a12 0x118419c849d135e)) (q (w 0x25ac07d88f90352 0xe6605284950732 0xe9e1cc84951835 0xefc0268c2f0f9d) (w 0x143ca8525014a 0x8fa1e5c0fb0672 0x25540d489570082 0x192c01e8959014a)))) (q (q (q (w 0x5c1e583a68083 0x1041cc848f11ea 0x1061cc83a7091e 0x106020848f0125) (w 0x19a211fc5e51551 0xf8402643998562 0x3ec62143a78082 0xe9c2478017000e)) (q (w 0x7cc07c80be8797 0x231401d853705d2 0xf2c24e8d0b0ad2 0x2941df8c870082) (w 0x1c8c1478953074e 0x1c47a80050f2a 0x3ec19c8017091e 0x10467182008077))) (q (q (w 0xee24a804d0076 0x19444ab85b30381 0x2944ac89530076 0x4740d44041892a) (w 0x2944ac89530082 0x2bd40464041892a 0x58c13780e70ff6 0x5c32689d900c6)) (q (w 0xec02680fb0082 0xefc24a8c8712b2 0x1e6c1814041814a 0x7dc338833f0ffa) (w 0x3ec19c880b0ae2 0x19c462c83ee80c7 0x1f943f789e10f36 0x21141fc81cb00c6)))))) (q (q (q (q (q (w 0x1ec409f8b131592 0x255436681a90822 0x5c5c388dd0126 0xf43418b2d04ae) (w 0x208c4a988c50082 0xec14f80fb0672 0x1060528495009a 0x2eca031c4951725)) (q (w 0x3fc00f408d807a 0x18c284808d0992 0xf42fa85450a8e 0x2941df83310cf2) (w 0x5c32681a908c2 0xec0268041000e 0x117a003c48f093a 0x329200bc409079e))) (q (q (w 0x25c44808b651316 0x1c4c3897f11d2 0x120424685be803f 0x1e541f8852e8077) (w 0xf62e58bcd0bc6 0x51a020c653065d 0x1c2c8404d8a12 0x236003897880c7)) (q (w 0x2402049c00711a1 0x1c4ad40a5800e 0x39e00384b0817f 0x261a07cc0071299) (w 0x1c4c140fb800e 0x476003891681ff 0x24f20b1c00712fd 0x1c41d41c1800e)))) (q (q (q (w 0x806003897083e7 0x29c212bc00711d1 0x1c5324339800e 0xf2e00388b4874f) (w 0x30ca1e6c0071849 0x1c61543cf800e 0xf86003857287af 0x1f8a1f8c0071705)) (q (w 0x1c3ba43f7800e 0x10260038c0287fb 0xd2094c0070251 0x1c2094035800e) (w 0x4ee003813a8823 0x1b22209c0070b55 0x137404a4007800e 0x2d5464d89ba812b))) (q (q (w 0x311c07f808d02c6 0x108e26281a88837 0x622010c78f0041 0x19fc009418982ca) (w 0x9e01381b68027 0xee2014c0290b19 0x11840454025804a 0xde2bd80368117)) (q (w 0x5ca0dbc319048d 0x8ec2b842478b12 0xa2e412828a8773 0x165201ec4e10079) (w 0xf8c0d444258c86 0x10a629081a887c7 0x6a221cc4eb0351 0x13bc0d4444389da))))) (q (q (q (q (w 0x11c628b81a888bf 0x6a2242c5190351 0x148c0d444878a36 0xf9e1f381a8891f) (w 0x6a2091c1230351 0xfa40d4449589e2 0x6e259801a8353 0x13fa00cc4b30031)) (q (w 0x12cc32b43e98966 0x12762308d208933 0x9e20acc57d02b1 0xa5421240318062) (w 0x22341348bc884f3 0xe4c0e7827c84d3 0x73e1d7874d0ea2 0xa560b185b101fd))) (q (q (w 0x13a205bc0b70051 0x1dbc3b886e10536 0xebc1ed84bc875f 0x45c67843af8ede) (w 0x10963b787311752 0x8be2cc822f05a9 0x130408c811700dd 0x12862fc85fb0b2e)) (q (w 0x12f410b846706c5 0x193c19743638b52 0x12be2248208894b 0xe62258c13b153d) (w 0x19a440c82850922 0x80c18244b38cfa 0x1cc45e984690336 0xd043fb86b1084a)))) (q (q (q (w 0x180418242038bde 0x1fdc2338731060e 0x7ba183c6750d62 0x1316185859f042e) (w 0xd8a265c76f0e62 0x1ad426584bb096e 0x2c1c5a343638ede 0x151c0f983630f5a)) (q (w 0x130a1b1c5bb0b72 0x2ea406a85a90602 0x70c376870b0f72 0xcec1a1834506c6) (w 0xa3c101811d060e 0x12cc1888331014a 0x7cc2d7808d000e 0x16ec2dc85470402))) (q (q (w 0xcbc18483a702c6 0xa5405f81c10c9e 0xbb45b841c387c2 0x1ee438c8b1b0572) (w 0x8ac06a86c30b52 0x80e14781170602 0x1c642af81af0571 0x1e1c26241af9626)) (q (w 0x6cc0d782030e66 0xd1408e8bf104ae 0x7cc18383430682 0x2fc2dd85b90a8e) (w 0x6bc3994203851e 0x133c0cd83ef045e 0x16ec2dc85470942 0x6be0d985f9051e))))))) (q (q (q (q (q (q (w 0xc2c182811707dd 0x95c035804e845f 0x8bc39b870b035e 0x80c2f385f90b32) (w 0x199c19880a5051e 0x8040f985af0622 0xe9c33e85bb0b72 0x2fc327832f0612)) (q (w 0x1284450822e80d7 0xc1a0d7c5f90b32 0x7cc0d7836b0676 0xe9c2dd85b90a8e) (w 0x131c327832f0612 0x16bc3348819050a 0x27e425e41af8cfa 0x63422483131366))) (q (q (w 0x4641448249037e 0x58c1f7830d0236 0x7cc104819b065e 0x130417b8674837f) (w 0x1ef43db870b0ff6 0x58c0df83d91366 0x112435841bf865e 0x80e184821705ea)) (q (w 0x16a41ec83ef0ce9 0x1cd439887b70fee 0x58c2a38203037e 0xa142638309074e) (w 0xa7c33e86691032 0x193c19783150412 0x123421741bf83e6 0xa1427c81bf0afa)))) (q (q (q (w 0x6fe33e86691032 0x1e2c08c87390619 0x166425082d507de 0xc540cd81bf0bf2) (w 0x16ec2dc81f3035e 0x193c1978309074e 0x1ac33484c7017e 0x19f42d781630386)) (q (w 0x6be14a83e10382 0x6fe05286a30731 0x19a440c8285035e 0x16bc0b181c300d6) (w 0x70405f83e10cfa 0xa3c0df41af852a 0x19a440c8285035e 0x193c19781c300d6))) (q (q (w 0x16bc05f81c10cfa 0x1ae14a83e102c6 0x2cd40de888d1969 0xc240a683e900ce) (w 0xb04682866902b2 0x11b40acc67d0662 0xbcc09d828f014a 0x55c59a41af8382)) (q (w 0x1fdc33a833b05ba 0x5341f483af00ce 0x19a41d38309098e 0x19f419882c11a0a) (w 0x2940d780070382 0x7cc321813b051e 0xbcc23681630a8e 0xd142e284bc829b))))) (q (q (q (q (w 0x1bb435887870686 0x24a0d7c4610992 0x6bc18441bd85da 0x8040f98007035f) (w 0xa54035814d0a8e 0x58c2dc85bb07c2 0xcf456041bf8b5e 0x129a0e1c547023a)) (q (w 0x156428a42038cfa 0x1dec38c84df081a 0x19d421387f90336 0x8be10081f30d62) (w 0x1c6423d85590819 0x3e2124c0c30ef6 0x10cc12b8b290936 0x7cc2cc81ae85e7))) (q (q (w 0x6be2dd85470402 0xbde1768bc90125 0x118412487871751 0x35409943018992) (w 0xbcc0498301089a 0xd1418484610992 0x151c10081f30686 0x29543bb40d58b76)) (q (w 0x13241798093089a 0x4ce2a3820108c2 0x2a32180c5470d61 0x8ac3b286db023e) (w 0x1ad4206830d00ae 0x1fe43fb87190e62 0x118c1178675035a 0x354099830108ca)))) (q (q (q (w 0x16ec2dc854703e6 0x3e206ac1af0386 0x33e43cf89c3181e 0x70410182570366) (w 0x179c2a385af067a 0x10a400640d581aa 0x5640e0411f891e 0x6fc0e180d5014a)) (q (w 0xa54035814d08da 0x58c2dc85bb07c2 0x6b4216406b8b5e 0x10840fb8249081a) (w 0xe9c03540d58e32 0x182421a406b87c2 0xca4101869b0cd2 0x19f465341338cfa))) (q (q (w 0x56616a866e829b 0x1ae1f0806b0949 0x19b200ec01d0eed 0x6be3218509136a) (w 0x1aa09fc509027d 0x16644cb41bf8916 0x66a0e1c6ed0ff2 0xc14097811904f6)) (q (w 0x16e40f981c3061a 0x1fe432287390b76 0xc241a084610dda 0x2fc08e81630812) (w 0x4be09d832f037e 0xf820dfc2e90125 0x193c07d412f825e 0x4be097841d0387)))))) (q (q (q (q (q (w 0x8be22b84850a85 0x18e200dc01b015d 0xdba057c27f04d6 0xb72124c5390cce) (w 0x92430c845b015e 0x1a1c254835304fe 0x1ac09785af07c2 0x92637a83e0815f)) (q (w 0x3e4046833d087d 0x96c24980c10f1e 0x6040c381890126 0xcc4132832f014a) (w 0x1ac2d783e10652 0x6260358249015e 0x1a621c845f00d1 0x20341428189141d))) (q (q (w 0x1b2124c06b07c2 0x34a4170406d88c2 0x34140dd8cb5033e 0xcbc03680a514be) (w 0x24c236834d06a6 0x1e3c046854d030e 0xa3c252406d8302 0x904036836a84b7)) (q (w 0x13dc14282490a82 0x131c1f08443101a 0x1ac343812f02c6 0xf82036c189015e) (w 0x1ac343806d0cd2 0x2fa036c1890b5e 0x1ae035806d0916 0x50c197406d8382)))) (q (q (q (w 0x4be24980f8815f 0x331c16f4189875a 0x7423a42499556 0x1daa00ec4d5022e) (w 0x1b414a411786fa 0x1d2438e87a280db 0x19f4143882d0bb6 0x73e0e78a3c84d7)) (q (w 0x99213dc17f0f1d 0x116c0438bdf0332 0xcd419487490dea 0xc20ccc6870e3a) (w 0x188c118824f013a 0x8c6287850d0cd6 0xd041b48325065d 0xcd43d1424f8676))) (q (q (w 0x287450181e684cb 0xa56325840883cf 0x26ec5df805902c5 0x804137824b0cfe) (w 0x1ad457a8aa90c3a 0x17cc58e87f70ff6 0x28145fb40598b5e 0xa3414a877084df)) (q (w 0x177a14ac11d014a 0xa543e48aa90c96 0x3fc24b82010b5e 0x2fa14ac49b01f2) (w 0x3ec174c0950922 0x3fc24b8201052a 0x80214ac49b01f2 0xba607d80ff05d2))))) (q (q (q (q (w 0xba2182c461028d 0xba624d80f9092e 0x169c65982191571 0x2c4c35a89e10ab6) (w 0x1f243e381ad036a 0x2804554823f0f96 0x2942d781630bbe 0x47402c82950c7e)) (q (w 0xba424b82010896 0x126c07c80ff0382 0x158a02cc2e90c96 0x75e50e8a0303ae) (w 0x6fe08e81bf0149 0x16245988243041d 0x19f4132420f8092 0xfc210cc2870e92))) (q (q (w 0x164143820f0922 0x83e0e08413037e 0xf2211fc497037d 0x2dd433783470692) (w 0x1fb419580c90476 0x269c58989e10f36 0x58c428879f0f4e 0x7cc2d780f7023a)) (q (w 0x80410780fb014a 0x6fc02c8219047e 0x102107c1c10826 0x93c02687d3062e) (w 0x83c2e985d50306 0x29414385af023a 0x86411f820101f6 0x70420981bf00b2)))) (q (q (q (w 0x12e420186ec809b 0x56c19f846f0236 0x3084165866e80b3 0x19a4140880c82b7) (w 0x2d420c1c67f177e 0x168c387807104ea 0xf1a038c5bd03ee 0x2c745b6866d0be2)) (q (w 0x3dc0f58070841f 0x3fc07c820103e6 0x280c57a88110f36 0x83c3fb87fb0ffa) (w 0x80407d80ff01ee 0x171c2e485a280e3 0xf1c2f9834714a2 0x1c4294850f0a1a))) (q (q (w 0x3ec07f81f301ee 0xc45a840718402 0x3e428680750e26 0x83e07f89e1163a) (w 0xcbc10782c507f9 0x1f9457a872f1676 0x5d409b812b0fda 0x1c4029831f16ea)) (q (w 0x1c610080fb03d6 0x4ae5ba84e30d8d 0x204432d8b6d046d 0x17cc2f88a0313c2) (w 0x14cc51887950f26 0x20c33641378256 0x20a0bacb1d16da 0x1405740838be6))))))))) (q (q (q (q (q (q (q (q (w 0x80407d81750fee 0xd04057417581fe 0x7dc18e85c90fa6 0x4dc27084cd02ea) (w 0x112c07d81f30256 0x4ae07f80f90402 0x4de28481470bbd 0x8c2091c12302e1)) (q (w 0x1fb43f28af513c2 0x7dc18f8b751602 0x7ac34c85c70b92 0x3fc07c844b03e6) (w 0x6fc038812b026e 0x3ec1008413023a 0x17242f04171814a 0x138c27081f7063a))) (q (q (w 0x3e422581f302e2 0x1c4095813701fe 0x804209811d037e 0x3e20b8c0a501f6) (w 0x1fec57a80ff19e6 0x4dc0b8833f163a 0x1c4095850f0a1a 0x2940df84130402)) (q (w 0x1c607d80ff023a 0x4ae07d8a7d01fd 0x103c09bc4a307e1 0x1874389827500a6) (w 0x2c4c57a80750512 0x1fac3f683470692 0x111c2e0865b14a2 0x104c0f5812b0882)))) (q (q (q (w 0x47405281f3037e 0x1c407d80f901fe 0x6d409b80aa8257 0x2ae07d85c1063a) (w 0x19bc01883490139 0x2d143f289e1163a 0x7c433740318cba 0x102204ecb1d0cda)) (q (w 0x2743fb81e70ca6 0xc7c18b81f7065e 0x110422380ab0062 0x3ec2e080f903e6) (w 0xb34054837c8063 0x19bc1f68209096a 0xe6c31f854b0cda 0x79c4f08bf70a5a))) (q (q (w 0x1f1c57a8b1303ae 0xc7418f87cb0f92 0x178430d82ad0556 0x104c0f585c10062) (w 0x474052828d03e6 0x149407d80f901fe 0xc609581bf00e2 0x1fdc3e980590fd5)) (q (w 0x1418b838f16ee 0x1704329832f0682 0xc42ef85f30be2 0xa340f980710a4a) (w 0x3ec07f811d014a 0x47421880a48063 0x1c60b1806d01f2 0x280204ec2310cdd))))) (q (q (q (q (w 0x474325816300da 0xcbc07f80f90896 0x1c2054c0310c9e 0x6fc25180bf0c96) (w 0xc405482010612 0x6fa018c1bf0936 0x1459f40718936 0x1eb43fb815a8153)) (q (w 0x29408e854d03ce 0xc40e0806b02c6 0x2ae0e18007011a 0xd6c334843517bd) (w 0x21e33e835d010e 0x109459d81190695 0x17bc3fb87310d6a 0xc241a0854d0a12))) (q (q (w 0x1ac08e81f30622 0x3ec0b1808d000e 0x4ae10080310382 0xdcc1b5817f010d) (w 0xa1c02681bf0256 0x3ec33e832f0826 0xd82043c0310382 0x21c0c381830332)) (q (w 0x6fc20981c101f6 0xcbc0548031009a 0x47405280070156 0x1184180408780e2) (w 0x124421180bf0a12 0x10ac205816f02d6 0x10bc50685e70f1e 0x29414684a70c7a)))) (q (q (q (w 0x15f40b18071050e 0xc404384970402 0x70420981bf009a 0x2ae08e832f0682) (w 0x15bc211840b1761 0x4542828637072a 0x2ddc13b87d30bce 0x19f407d80a9062e)) (q (w 0x8042be8287014a 0x9ec05541158682 0x4741978115094e 0x21c24b806b00e2) (w 0x104c0df804d0062 0x19c59840ab8382 0x18dc2b78bb10226 0xa1c0bf857d0f1e))) (q (q (w 0xef42b74113892e 0x1e6c4488142822b 0xda4188865d0fde 0x18dc21e8115019a) (w 0x8042be806b050e 0x44c24b813301f6 0xc403880870156 0x70420981bf009a)) (q (w 0xd4408f8122819b 0x1e3c305814b01d2 0x3ec08980cd0bce 0x125c10080ab0266) (w 0x104c0e0806b010e 0x1c4018804d037e 0x10145d881a2810f 0xa1c2be849717d6)))))) (q (q (q (q (q (w 0x1bb456284ae8157 0x1fe456485450b96 0x336284814b0cda 0x3a611d898b1089) (w 0x8740d681d10d75 0x33438484490bfe 0x1bb413b82110412 0x1572066c28d0a8a)) (q (w 0x2c4c06685cd036a 0x1ba066c54501d2 0x1fe429f8b6d048a 0x3a417380cd0fd6) (w 0x872066c5090a8a 0x5840d686b90e06 0x119c5b68035067e 0x17fc37689e108d2))) (q (q (w 0x147c1fe87eb0fca 0x9dc0668053063e 0xa340f984cd0a12 0x14e2a282e701f6) (w 0xd1c2ff81d30c59 0x8040298146819b 0x164c07c80a5023a 0x21c055808d0c96)) (q (w 0x6fc026803100e2 0x6fc24b81c10826 0x1360a3806c8063 0x108a029c14702c5) (w 0x2834205816f02d6 0x5fc143863d085e 0x21e269825c80e3 0x81410385890095)))) (q (q (q (w 0x134c4c6849c8227 0x58c6408a94822b 0x82a091c41d0402 0x2d64287825306fe) (w 0x308413384010b4a 0x2340038b550a9a 0x50a095c06d02c6 0x66191830f0032)) (q (w 0x3e209bc3a715f1 0x122c1f8415b9552 0x164c036854d059e 0x122c19e80be82c3) (w 0xa3c197416182c2 0x5364ea814d014a 0xdcc03b827f0445 0x96c052864f0276))) (q (q (w 0x5343a48335030a 0x2fa0a6c67b02c2 0x131c22184f30bee 0x1b424980f9029a) (w 0x4ba0a6c08d0b26 0x586561879f06f2 0x2fc0b5ca7901f1 0x474258832e82df)) (q (w 0x190c17f84be82e3 0x5fe3ed803482eb 0x5fc10b8cf50f59 0x5fe2c9806d006a) (w 0xd620c1c50b067d 0xb84102816d04c6 0xf2a04cc1d90132 0x1f20ccc1c5064e))))) (q (q (q (q (w 0x6e404c41a387ce 0x6e614882d68133 0x270a0dfc4870019 0x28744f38771192a) (w 0xafc0dd880c8387 0xa464a855e83a7 0x2c43cf41d78526 0x29e42ad829d09aa)) (q (w 0x11842a689c9073a 0x141c0c140b181f2 0xcfc07180a08307 0xd2050c3930d8a) (w 0x2cc16341d986ea 0x9a40cf888c8167 0x79e130823c833f 0x2720f8cbdb0491))) (q (q (w 0x323429387cb0ff2 0x15142f689d30dda 0x97c55f81ce813b 0x1fea0e7c9e1138a) (w 0x156401a8a33049a 0x11f418181ad0a1a 0x30426f840d18b6 0x81e32783cc840b)) (q (w 0x80407f813701f1 0x192c0b18137891a 0x24c0fc83088417 0x2fc100849b041f) (w 0x1024052811d051a 0x82c05f8afd01f2 0x192c2ef81630402 0x316c2bf421181fe)))) (q (q (q (w 0x8a43fe839f0f36 0x2ae45478c6d0496 0x1b407f81f30836 0x8142a7421782c6) (w 0x1e7c3bb87930e2a 0x2742328463039e 0x24c327832f051e 0x8444e7849b011a)) (q (w 0x7ac03680a503e6 0x82c05f8afd01f2 0x192c2ef81630402 0x73e245809d81fe) (w 0xa3c09789c90611 0x73c05f864f065e 0x2740b1806d014a 0x74c4ea409d8c96))) (q (q (w 0x32e0e083310196 0xcbc05f81f30161 0x58c036864f0926 0x192c04683090bbe) (w 0x276245809d0196 0x2f8c3fc833d0dd9 0x58c4e7811d0276 0xf0407c864f065e)) (q (w 0x80407f85df017e 0x192c0368409013a 0x2c41d382168163 0xf0407c849b0126) (w 0x80407f81eb017e 0x10242ef806d013a 0x2be407c40b18c96 0x4dc05840cb81fe))))))) (q (q (q (q (q (q (w 0x27604e864b02c6 0x19f430185d1094d 0x42c2b040b18382 0x1bac1fd89a7038a) (w 0xcbc1a0833d025f 0xc408e828d0c9e 0x274058806b014a 0x12c53641378382)) (q (w 0x102409b41cf8866 0x73c05880bf07e2 0x274143857d0026 0x71408540138382) (w 0x176438f88990fae 0x4a085c7770f02 0x83c05f40138916 0x73c08e828d0402))) (q (q (w 0x70404e82870afa 0x4bc2308070826f 0x10ac197878f0682 0x86413581330406) (w 0x102408e828d026e 0x29405f83f100d6 0xc400980b10cfa 0x274143857d039e)) (q (w 0x37c08340718382 0x1f5c0da81ed0046 0x1c7c26d84df08f2 0x1914646869f0da2) (w 0x8e060828d0dde 0x41e53081670821 0x1e3c31d838708a9 0xedc4cc871d020e)))) (q (q (q (w 0xa1c33e80710936 0x4c04e857d0382 0x1c6435a838480e3 0xd0433a87f90fee) (w 0x47404983a7065e 0x29403581630812 0xc2432781c103e6 0x2fbc05881078062)) (q (w 0x179c0a784910afa 0x8b452c804f001a 0x15f40098071091a 0x4e0e0809d0cfa) (w 0x13e0c0835506e1 0x192c0e0814d02c5 0xe2038c013013a 0x1694582819707ea))) (q (q (w 0x1ed434f88690b4e 0x119423183ad138a 0x3043a0879f0f4e 0x23400388511612) (w 0xfc403581630126 0x7cc05280f9017e 0x96c0fc40399642 0x29405f82010126)) (q (w 0x4c3258b2100e2 0x2aec18440b18612 0xfc442887a70d3e 0x58c10080bf01f2) (w 0x27424d807100d6 0x2c632580b10382 0x41c2f78acd13d9 0xe9c0b18031023a))))) (q (q (q (q (w 0x294327832f051e 0x306433a41078126 0xdc4240833b0716 0xcd4333818b01ae) (w 0x16d408940d78382 0x1d240a282db0076 0xdcc0ab82b10bba 0x173c07980d70732)) (q (w 0xe9c0358b21050e 0x4c0468007020e 0x1c4058867d0c96 0x2c424881c1013a) (w 0x6ec40681108027 0x1d241608669057e 0x296c4fd81f502ca 0x4c0e0867d0662))) (q (q (w 0xee1038013813a 0xcec13981e705b9 0x1b42048aaf0cde 0x34140d3864b0bbe) (w 0x4c0e0803b0662 0x119c1a2817e8077 0x19d40e580cf08d2 0x27844e287b51586)) (q (w 0x2340038ad50f3e 0xaca038c28f02c6 0x169c19d82f505ee 0x2d4a04ec28f0cea) (w 0x1c3c3a5841f088a 0x10c5c587610e1a 0x2742fc8bd705da 0x1ed43ac86a10e3e)))) (q (q (q (w 0x1e7c3d387a913c2 0x185424680f90aba 0x192c0b1806b03e6 0x4c12b81b30382) (w 0xbcc049409d8aca 0x2fc264846103f2 0x95c1478071013a 0x704325806b0026)) (q (w 0x80418484a50a12 0x192c05284090076 0x2762a5855c80e3 0xe34189818303dd) (w 0x2c623384690726 0x19f435188750bd5 0x2cd2067c1c10662 0x4c16e836b050a))) (q (q (w 0x70468283310cfa 0x1c1a789c081af 0x36407c83b5011a 0x69c20480d717b6) (w 0x58c03581f31a0a 0xc2423084c90c96 0xe9c100832f0382 0x1c4067864f017e)) (q (w 0xc54058403b8076 0x2e2c15985fb038e 0x1c7c51286751132 0x1ea44f085d90e8a) (w 0xa342ae80dd0f3e 0xcbc1a085090366 0x95c0f983090c9e 0x1024036811d0026)))))) (q (q (q (q (q (w 0x80401d803102c6 0x672035c64b014a 0x46401a8155038e 0x12f425f83db0236) (w 0x1e1c0458ba90322 0x1bb437585fb0bf2 0x142409d832f02e2 0xc2432784c908c2)) (q (w 0x95c01d811d03e6 0x58c05f82010026 0x55201dc64b0812 0x33c01d407181be) (w 0x1234065406b80d6 0x80401d850900d6 0xee325830902c6 0x2b4c07c84ab0125))) (q (q (w 0x32e43cf87151386 0xec25281b3051e 0x1ae230801304ae 0x3e44e482a31561) (w 0x1ac17680930956 0x4c12b803b08c2 0x58c03680bf014a 0x122c32584090612)) (q (w 0x1824509406b8076 0x32d44fb8a9900a2 0x35c52f807717b6 0x13dc0e080d10026) (w 0xd4c254824080a3 0x70419880d700ee 0x22c13689d48117 0x582028c1c100a2)))) (q (q (q (w 0x14405f813b08c2 0x1024036864f0916 0x1ac184864b02c6 0x1ed40a040518076) (w 0x2abc0c3879f0126 0x34140d380c70aba 0x10240b1806d03e6 0x19fc32585df0026)) (q (w 0x144327832f0382 0x1ac18480bf08c2 0x4e01d848b0076 0x78c0ff80ed05bd) (w 0x1e345778bdb0766 0x180c2bd83b510da 0xa1c02780208077 0x50c1fb40218d0e))) (q (q (w 0x4c07d8051822a 0x1ae24980a50182 0xbb40e0802104ad 0x24c05f80a500d6) (w 0x30401880508043 0x8405280fb0926 0x4c04980bf00da 0xc5c31f8ac68043)) (q (w 0xcbc176805d051e 0x3ec3d5865304ae 0x4c55a80f9014a 0x16bc32983f680a3) (w 0x70412b8687094e 0x144018811d00be 0x843018ab501f2 0x29405f80930182))))) (q (q (q (q (w 0x2902010c01301f6 0x1460d985cd063a 0x942e5810d008d 0x44438854b0a92) (w 0x270a028c0510366 0x125c010405d93ca 0x7740488c228043 0xa1c02781130c0e)) (q (w 0xeac1e1405f8d0e 0x1db41b384510722 0x75a035c0570336 0xaf43b880c9154a) (w 0x22e50e89e71406 0x1fac15d85590cc1 0x2463c0877b0e3e 0xc7c27380c313d5))) (q (q (w 0x31e51f85148163 0xc7c273809108ed 0x139c06183d48123 0x13941e940cb863e) (w 0x11f44f78ca8819f 0x119421380290336 0x30c04880c681a3 0x190c02a8aa509ce)) (q (w 0x32403540558522 0x2c9c1bb84e50fd6 0x149406182a9054e 0x151405f80fb03e6) (w 0x4c14982910c86 0xd341b0805e8123 0x16bc03681a70382 0x4455889f304ae)))) (q (q (q (w 0xa3c19786150122 0xeec3a9828d023a 0x2fc32181c30f5a 0xa8c4f940118a8a) (w 0x4402fc6430542 0x1aa008c545017e 0x2ec1dd89c3035a 0x1eb4272879f0b9a)) (q (w 0x2b0c1678b4d0ea6 0x15140e1858b0162 0xb4c0ae80e280d7 0xaf40e88723012e) (w 0x172c0fb80250d8a 0x24606080c30b9a 0x2c606084970125 0x2ee18f84e713d1))) (q (q (w 0x6d406884e50411 0x1740d6837d0176 0x1ac23284630162 0x3ec0f985250c2a) (w 0x176009808d0a8a 0x125c0e081470071 0x4402e8a2308c2 0x29424980f907e2)) (q (w 0x840468545017e 0xcbc576811c8023 0x73a010c28f051a 0x2201cc2870afa) (w 0x1aa4372876b066e 0x17632181b9150a 0x17415b84730e8d 0x15841cb839f09ba)))))))) (q (q (q (q (q (w 0x1dec38c89e10f36 0x1fac3f287ef1626 0x2ad403684090bd2 0x80426e81f30c2a) (w 0x6cc00983bf01f6 0x1d1c23281ec80bb 0x58c204812315e2 0x3ec10084dd00da)) (q (w 0x32c55a806b8026 0x95c4e7811d051a 0x4c07d80a500ba 0x154014869c80bb) (w 0x15632182910526 0x2419f81770089 0x1da40ca84fb0ec2 0x1eb43fb86a50e1e))) (q (q (w 0x8240fb86f70f2a 0x32bc02a80cb16f6 0x151426e8cad0366 0x16c0ec803e8013) (w 0x1fdc1a684fb0606 0x22c19787950f5a 0x190c14782910526 0x4c2a280fb09ba)) (q (w 0x7e40a3806a807f 0x126c049803f0196 0x23400482570a8a 0x7cc07d8201077e) (w 0x50a022c0130c2a 0x15616487770212 0xa402482271661 0x83423a86a90126)))) (q (q (q (w 0xa44149832f00aa 0x13740528643051e 0x4c143858901f6 0xf5418b80ae8093) (w 0x80426e80c103f2 0x11202ac01301f6 0x1c6a022c0a500ba 0x2240e8870106be)) (q (w 0x3440cd8593035a 0x7cc65780cd00d6 0xc7418b80cb0a8a 0x80426e828d07aa) (w 0x8c044c01301f6 0x8e2a282010182 0x474011849b0125 0x7cc30a8009008a))) (q (q (w 0xefc07d8201014a 0x26009805d011a 0x8e5768003065d 0x2605f80110011) (w 0xcbc022caed0125 0x80412b800300c2 0x3e405280390007 0x144182806a8073)) (q (w 0x32c07c83f104ae 0x4c05f80fb051a 0x1fac32983ce80a3 0x11d4081877b0812) (w 0xcba02ec01301f6 0x1dec08587eb02fa 0x137404980c1160a 0x3e407d80bf0402))))) (q (q (q (q (w 0x6b405040618026 0x1e6c2b08b6d09f6 0x1fbc589872513c2 0x1b42f487eb0fca) (w 0x1ae00980fb03e6 0xcbc3f587251131 0x7142d786530cb6 0x3dc035878d0156)) (q (w 0x18fc232846300c2 0xa34028857d00ba 0x13740528039023a 0x2fc00483f101f6) (w 0x14600980110402 0x86010803f0125 0x2bb40d6802f065d 0x1540cd8093084e))) (q (q (w 0xc01080cb0b16 0x151465784dd03e6 0x3ec100818f0b9a 0x24404440218026) (w 0xa342c5846508c6 0x2340c78021023a 0x137405281f300a2 0x2fc00480f901f6)) (q (w 0x70400980110402 0xbb401180928013 0x4405289cf04ae 0x4401c80090062) (w 0x860048031017e 0x2b243db89e10255 0x17a43f587ed0fca 0x51c00980fb09ba)))) (q (q (q (w 0xbb412b804903f2 0x151401880a50126 0x2fc24d83bf011a 0x8400880090402) (w 0xc0c0d680348047 0x269c3ca805b1386 0x1df44f389e1138a 0x13740608b050eee)) (q (w 0x4c2a282e701f6 0xf3c06a87ea805f 0xbbc576872b065e 0xc0f5802f0126) (w 0x17342e5846508c6 0xfc40c7805f1446 0x2342a2802301f2 0x137405281f30042))) (q (q (w 0x3ec05f80110402 0x4c00480310592 0x152c01240038382 0x15ac1d0855d063a) (w 0x1dec0238475072e 0x22b433187eb1626 0x2ba004c46109a6 0x4600980fb071e)) (w 0x240a180b107ed 0x4c07d80a50b82 0x20c5048b0a8013 0x21867e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389533799),(1,16174973108),(2,229256563482677),(3,15705358447),(4,1013408879788859448),(5,1842008533760098308),(6,13825851550),(7,99135717566478937183559705),(8,208914793316405),(9,253),(10,1711436585461620827),(11,596759038729692486957503389872),(12,477902286040486009566215258268),(13,5977456734395329339483),(14,28413114451216253611106333),(15,76170960720853417929351259),(16,118488825292099363151396894),(19,22971509232241996432949276),(20,3136257265096450080786),(21,72846599242925462586622112),(22,6815701749346197538292087801585689),(24,12215287865),(25,119989835609852520901795844),(26,2877989338365145890834),(27,8892371085555798565017),(29,8892389116447519416503),(30,4612122919274396926029),(32,1925178),(34,106115422937112),(35,1531292598487629901),(37,13423018121),(38,893018),(39,9445746381770603233439),(41,868442),(43,1842014031989407748),(44,573098978479005656339619723143670795558916),(45,210030746722351),(49,131957033337000),(52,123709890592858),(54,1917037),(55,23576857594774246886965252),(56,188186835276727959201666768919),(58,222656339492894),(59,8892344068356080853173),(60,107605835413450544845873187),(61,84626873656075871471214600),(62,959373385405841557),(63,1058472918978584745),(64,959378883769442473),(65,215511863255070),(67,4612172461069321281586),(70,1884262),(71,4612194976868434878468),(73,1245208),(74,563012082338537545),(75,11437233557519181594646),(76,58035302354555869292945544),(78,195720317796387),(82,1474612),(84,563010430520713269),(86,116558635663509),(87,737338),(89,7527140876318724554773),(91,25692219515670119061856277),(95,1736788),(98,10182836931263069331474),(100,208915598319661),(101,4612068855185597153309),(102,6912663599),(103,68726054101069),(105,117110136406169),(109,1044962120096538807),(112,11476992165),(114,123157383282747),(115,123159531028632),(116,563003836001263689),(119,106663500832919),(120,106664910143639),(122,1724947384008138837),(124,1638472),(125,2064508),(127,1966192),(129,3615976216347537866802),(130,208915598368813),(135,1040437629345521833),(137,8892123369982295048344),(139,1517749360589422596),(142,1490998),(143,14966702170),(144,13503521126143666995231),(146,102265185853589),(147,508966135480573993),(148,1035930181091180626),(152,72846082607973014214877320),(154,10330451431642890444808),(156,227054654545955),(157,12483739699),(159,126941823182454238229200900),(161,1531994),(163,1925210),(164,131407411994782),(165,563010433809391707),(168,886396200846194710691126198302),(169,25635856415),(172,1752110268949184542),(173,13577704420305493917793),(175,14094708618988599263263),(177,1917034),(180,102265051635863),(181,7379184074874600202322),(183,7822320266558864851026),(185,596758131887785350791488250025),(186,104575551798932478733279283),(189,1297054836638056472),(196,123701970985031),(199,4612172463818503004233),(204,824250548211138600),(205,1747438439814627332),(207,1035928530884796569),(208,102266259726501),(209,64382863973879465500647514),(210,30830486299436118354182174),(212,113813078171738),(215,4058720595963598495770),(219,37781809897340870790176772),(222,83566709350441),(223,1013432525530710106),(224,192),(228,8892344059559652171929),(229,196819493969961),(231,8560329691678599676073),(234,23576045938032805247467550),(242,1040440927611838622),(244,1873598057682919527),(248,127007419015351),(249,5),(251,1769956437951479812),(253,5192893576766296567811674495852569),(256,1835104),(260,1783467236833591300),(265,3579082731497110036512),(271,102266125508775),(272,869297544702107805),(274,14499703851815465615364),(277,1805985234970443780),(279,77380144799410671515336794),(282,220457316237342),(284,1612345296749518883),(285,208915598680141),(290,25636356143),(291,596758131850810791253706711209),(292,127007418990775),(296,1751961284318208030),(298,6369414459848786694579663816376346),(299,1376296),(300,1711436585125765173),(303,210013633912911),(311,7221379650770842174934977385799733),(312,122059079737503),(315,4612122917622981779509),(316,540425889951718565415396725176370899304452),(318,224855362748446),(321,8892375578158967365768),(324,213860246470686),(325,118790096345335697382801426),(338,69288544848913867081129281626046824485),(346,217708537167902),(353,129206509404355),(359,486442641329258546),(360,479138343779741987956530602379912535023620),(362,213862461562910),(369,11363577186163292930067),(370,27203930368168594872877060),(371,463924644199129161),(380,948299853193923863182257569851),(382,277323052425806766473933455364),(385,1585320401322631193),(406,112163139592373),(407,1523770),(409,130857454854339),(412,16175194211),(415,215509513912350),(427,102816619421846),(434,13134590733973237112873),(435,1751936541212688388),(438,8892344065607301841077),(444,1603340848153141321),(446,1787965338231652356),(448,1468225710895726663),(455,1711436585461309493),(464,15532644931812305838116),(472,1468229558850871362),(476,114852564986300248021753860),(482,1531274456948449348),(486,131953879056552),(487,1711470125062791260),(488,309519166034514816707214950404),(490,37782326334113491792052244),(491,16913400038),(497,113813212455002),(499,112713566543962),(503,23576857671343687828996100),(504,14228717637),(505,12765561280206010441799),(507,6862999512079604842516),(508,1603350193733214249),(511,195719647174733),(512,1720571877149917263),(515,8744797139563191902377),(516,1917027),(526,15704498285),(529,999920077112557658),(531,1751946989861617668),(532,14966972506),(537,127005875314841),(539,1039986903416344969218399502340),(540,123709890863194),(541,8523395661787611512982),(548,1787979085415464964),(551,115456548208702953215082526),(559,123709890469978),(565,1801489334609272867),(568,15101321306),(577,72846303896837706816471203),(578,123710025097306),(583,14966579290),(586,121510330736730),(588,138554170097755),(591,4612194979067458134084),(596,15101321390),(598,255041340828965974745089818628),(620,213861655527428),(640,68726657818669),(661,563010433742258268),(666,1711436583582261277),(669,2535556245424138992274185426264068),(681,4612172440176251281444),(698,1022656044101626310457158811652),(703,22971398560786952654913540),(704,8518921546956674294852568243142660),(705,1715924790449496119),(709,3800443657084633423922),(711,255037713608641146354984435716),(717,15827743316089871400992),(718,37782510954696407830143008),(746,132507057873052),(747,72846082666534654589804701),(748,3383607),(751,16108044399),(752,4612194985665668710460),(753,37782916796577929981739082),(756,208922913775708),(771,132507192090782),(783,29319919523413264909443097),(784,93695551328666362029875225),(787,1711436585058967637),(844,4612194985665668808784),(864,3252501),(872,3514649),(873,3547417),(878,1342130966160039973),(879,15052948534298516406290),(886,231453774987314),(893,210013902397502),(897,3219755),(908,3449141),(912,1603407919570575428),(914,3449143),(919,3383611),(925,3219773),(928,4058770141606411051078),(930,3383643),(939,3481929),(940,3514697),(941,3187019),(951,3416411),(952,229254751731762),(956,1603340845535633449),(957,3449173),(966,1085496718383702182),(967,132507192058014),(973,3514721),(976,1630365194897940554),(981,1085496718316200105),(986,3383659),(987,3481963),(989,37782916783066031587999818),(992,3187055),(1005,1612349146650714147),(1006,99517077930132),(1012,4612194957624632320041),(1026,1531292598890307604),(1027,8892371081156141301924),(1029,1711436584387567645),(1040,11585118260682169860122),(1060,210013029621815),(1064,195720318378052),(1070,13577366650333441122352),(1076,196819762864166),(1082,117110941851805),(1086,11437260581316170539046),(1100,1396148323836420134),(1110,1711436585126027349),(1227,210014103363639),(1229,11437260581316170539030),(1235,3481957),(1243,1630371791967707210),(1248,195720318345252),(1250,3383655),(1255,127007083389097),(1261,195719982514212),(1263,1711436584387829820),(1264,3383679),(1267,3416405),(1270,11437233557518980210713),(1277,9445818439364976648352),(1278,127005875314838),(1281,3416445),(1284,25636249679),(1288,1603343596932210761),(1290,25636233278),(1291,127558852468899),(1292,4058562950183015301158),(1293,106115422937254),(1294,3416421),(1300,106389051217826614434390085),(1301,15385147558010427162674),(1305,210014304690223),(1307,106115422937238),(1309,196819494158374),(1311,3121493),(1313,9445818439364641153184),(1314,14020088508102268952661),(1317,37782326334113491792052260),(1320,563010433809350718),(1324,132506722296015),(1326,106115154436265),(1333,563012082405703748),(1340,3984960641266122113097),(1345,8892344059559652229273),(1348,12101424440460393652249),(1353,127558852591727),(1364,13577312605488510935113),(1367,210563725279268),(1370,132506923622601),(1371,1071983718196240547),(1372,210014305083486),(1373,1531277205727518793),(1375,210013230948383),(1376,441404446032224311),(1377,227055728476210),(1378,1612349146650828835),(1380,3449191),(1387,3121505),(1388,4612122919274463854624),(1389,195721459228708),(1392,563010432869826620),(1395,4169459615996366512183),(1398,106115422937241),(1400,563008783803654212),(1402,3481969),(1410,1531274456545697812),(1413,1657393389933281360),(1417,3449189),(1418,187473981096004),(1419,210014103330863),(1420,4612194975768520573001),(1422,210014304657455),(1425,32644797429120939409686569),(1427,3615976216347537907748),(1437,1414163272303042586),(1438,229260322119787),(1440,127006345191593),(1453,1711436585126076507),(1462,210013230915615),(1463,72846562344937564031951017),(1466,1711436584387518493),(1474,11363464594523139973140),(1488,12101392913613734617113),(1494,1085494517682479270),(1510,1878069771338784859),(1515,1744920),(1517,113262651236535),(1521,1720437187243630647),(1528,132506654793897),(1529,7121258459103539544200),(1531,1603340846676647972),(1533,130857387450534),(1539,8892371081156141301896),(1547,4612122917623183138869),(1550,112163139526820),(1558,1711499815500619836),(1611,11544002637),(1617,113262651170966),(1618,1603350194001715241),(1621,52178243255081260602010120081843200026),(1630,918840439003750556),(1632,10182981076687983411221),(1633,8892375574860164022408),(1635,113261980008599),(1643,14315177857138872139851),(1650,62129588224062),(1654,37783101322573158076080181),(1668,7121267470700303794324),(1672,127244054709397895025958953),(1684,7822234731155253559447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8e18e81b50741 0x7dc1458465008d 0x1de41718028804b 0x43c12b40298366) (w 0xc7c0618d1107ee 0x4c07d85c1014a 0xe64e783f0805f 0x2fc001800901fd)) (q (w 0x32c01280208013 0x22b40084021963a 0x4600980fb0b82 0x95c1e682ed0089) (w 0x11ea012c031014a 0x3e41f88bf7055e 0x11842698025139e 0x1dec58980fb0b82))) (q (q (w 0x3fc01880110fd6 0x4c05280bf0006 0xfe0a183cc804b 0x273c07c83f104dd) (w 0xe42ad4045817e 0x9401f80450c7e 0x443f58b130ef6 0x3fc2e080bf014a)) (q (w 0x4c01880fb0006 0x2600480118382 0x2c4c0d9809d0051 0x273c12b40258e32) (w 0x25407c802f004a 0x137432d87eb0046 0x170400480bf0402 0x3ec052800301fe)))) (q (q (q (w 0x2db401040258026 0x8c012811d051a 0x1dec58980a503e6 0x27843f68af50fd6) (w 0x80426e865b0fca 0x3fc2e08009017e 0x70400980fb0006 0x4c00183d70022)) (q (w 0x11742bd86328007 0x465ad81428013 0x16bc20e860316dd 0x1e40d240218afa) (w 0x8e1a08899142a 0x960e280a3012d 0x1572014c48b0005 0xbe2e6865d0466))) (q (q (w 0xa3c27180bd07a9 0x17341124039862e 0x6d4589828a807f 0xfdc2a987eb016a) (w 0x7cc01c803f0cba 0x3ec052832f062e 0x4b465540398026 0x1f941ea8a4b0e5e)) (q (w 0x173401f8b7509c6 0x3302022c317051e 0x1bb43978821025a 0x154c3f587e50dba) (w 0xe4022865d07ee 0x1d419f86c10e12 0x100402d8abf056a 0x1418b87ad0fee))))) (q (q (q (q (w 0x3ec0f9832f051e 0x194c0098545014a 0xe6100846d0b26 0x16c55f81ad03a9) (w 0x1fdc2a9840110d2 0xc5c0548b230f5a 0x2bc2a2828f000a 0x1b40b180070296)) (q (w 0x29407d85650072 0x3ea01cc0130402 0x4c1eb40458026 0x7e009801e808f) (w 0x2262009c0130931 0x2fc43c6811d038a 0x1439180e50afa 0x2340528045065e))) (q (q (w 0x12632980030072 0x2c36f82770239 0x214404f837b17e2 0x6b458986ed01ca) (w 0xc5c12c85530fd6 0x11b419783f7051e 0x29402281f30006 0x44022400b8402)) (q (w 0xb9401288068023 0x17e401a402588da 0x14240a58469048a 0x57c561837b004a) (w 0x6b45f8811d051a 0x2b6c4288257034e 0x2c4c39289e1194a 0xc00887eb0fca)))) (q (q (q (w 0x2c052804503e6 0x12403681630812 0x8040018039011a 0x5dc17e85328017) (w 0x2c5c144401180e6 0x28cc011402585aa 0x42e0811d157e 0x177c0ad4001808a)) (q (w 0x2c4c000807f139e 0x1c8c3e487f704ae 0xe3c00287e90fd6 0x602280ff0b82) (w 0x2bd44288aa90549 0x1fdc3fd8aaf1626 0x8e28085c10ff2 0x3a42f0831f0335))) (q (q (w 0x123401280f90896 0x8c5b68ab90a1a 0x58c20485df0a02 0x7cc087811d0ca6) (w 0xcbc02280ff0b82 0x8e10080470002 0xe610080010081 0x8c01c801f0285)) (q (w 0x2940018001065e 0x2c07f80470402 0x8ec5ba81f68003 0x194c0b1400b8192) (w 0x122c00081c0803f 0x2f6c1b840018006 0x330a011c687045e 0x3cc1ab403983be)))))) (q (q (q (q (q (w 0x12607a866c8083 0x29c15c81b504a9 0x7542c78869016a 0x1bb4397846b02a2) (w 0x2c3f587e50e32 0x2afc19f82350e06 0xc5c3d687f700b6 0x1514173828f000a)) (q (w 0xb2424680f9015e 0x8040f980450062 0x404982ed08da 0x2e140cd4005814a) (w 0x5e408087190512 0x16743f58343068a 0xf3c60b828f062e 0x24c05281f3065e))) (q (q (w 0x2e2848045099a 0x2c50d8199003d 0x123407c82e701d2 0xbb40e080050a12) (w 0xc2a284910126 0x29402280010062 0x160148201011a 0x2941768bd70005)) (q (w 0x140188bf104ae 0x6f405240038002 0x196c26989528017 0x54c03d401f96b6) (w 0x171c223869880a3 0x126c005825680ab 0x16e0008031139e 0xc42198aed0799)))) (q (q (q (w 0x17600280030002 0x1fc19785df19d9 0x1740058257021e 0x29402d80f90896) (w 0x1410080010062 0x11400180ff0b82 0xa7c000c1c10052 0x40cf80d28007)) (q (w 0x2e266813e800b 0x18e2014c03f067d 0x13c2d7841d0c0e 0xc600080770d0e) (w 0x6ac00781170059 0x2e001800a801f 0x13e20a81a30901 0x117c1b6822f17b5))) (q (q (w 0x43438065030a 0x42be817280b7 0x3c4306833280bb 0x285c06d82df0492) (w 0x186040800080bf 0xb7c244835503c9 0x1ae694806585c2 0x922039c063142e)) (q (w 0x56203dca5901b6 0x1ea044c19b07de 0x123c138407b8af6 0x264078408b876e) (w 0x27f42198bfb0096 0x18a048c00103c2 0x328a02fc05f00fe 0xf9c1c44063998e))))) (q (q (q (q (w 0x25e10f8112812b 0x342204cccbd0001 0xf8c21180ad02d2 0x16c14380230132) (w 0x2cc58240238002 0x16c01184c70872 0x18c25484970916 0x6fa011c00114ba)) (q (w 0xa14541405b890a 0x150c21c8069065a 0x1a1c0c38a4300b6 0x73a02dc00100ee) (w 0x1de2be89cf050e 0xef428e8ab700d5 0x122c03b81f10c12 0x120a035c001092e))) (q (q (w 0x18da04cc00103b6 0x120204ec60908a6 0x18dc03e840b002e 0x5e000809d0666) (w 0x15b42448013023d 0xa1c2be8081002e 0x27e000805d080e 0x3bc1d180130129)) (q (w 0x27400b800d0ada 0x101c143857d0102 0x3604f800100ba 0x179c0a58495009d) (w 0x422c83a50c6e 0x101c123841d0102 0x404c82870afa 0x14742498072809f)))) (q (q (q (w 0x202ec00103e2 0xc06240738646 0x25600183208103 0x204ec00305e1) (w 0x1f74000409f857e 0x28e43a80008143 0x2052c2210001 0x2cf400040a7983a)) (q (w 0x2ae5f980008153 0x9a056c2830001 0x34a400040278006 0x2ce20380008163) (w 0x160203ec07d0001 0x4c400040038006 0x600c8000816b 0x6628983490ce1))) (q (q (w 0x8ac23581930ee1 0x157401783ff004e 0x280c32e813d143a 0xc3c000801a804f) (w 0xd3451b804101c2 0x603980a5013e 0x6e0d584491585 0x58c00380a903d1)) (q (w 0xbe022808d028e 0x1bec52880270fed 0x51c0b1806d000e 0x4741a0808d0a8a) (w 0x7cc0f5846d065e 0x1ba013c02f008a 0xfe411d880b157e 0x17f450e8a030ff2))))))) (q (q (q (q (q (q (w 0x188450c87230e4a 0x3340e6834105d6 0x1065eb804503e6 0x804046802704ae) (w 0xbc09d811d065e 0x14d4082819a804f 0x28ea037c04503e6 0x2b2437684ad0702)) (q (w 0x9f43a8806f0fd6 0x2afc12f86710512 0x151406780cd0682 0xa22039c04503e6) (w 0x1bc18184270472 0x2b243768a030f36 0x1cc3fc87f70ffa 0x13742a280cd019e))) (q (q (w 0x126c049804503e6 0x1ce10080bf077e 0x1e6c23e83030101 0x2db43fc87fd0ef6) (w 0x7dc104833f0d82 0x3342e684650636 0xb9c074858b0a76 0x151407c83f1031e)) (q (w 0x7cc05f84dd0682 0x4ec0138073008a 0x234197802f023a 0x122c013c1430402) (w 0xfc458a8022805f 0x2fc2a2849301f2 0x2a242ba8cd68047 0x1ed43ac87db136e)))) (q (q (q (w 0xeac3cf87a7138a 0xfc43a083790312 0x14942a2849301f2 0x1140f98093017e) (w 0x1b4003802304ae 0x185402d814702c6 0xcbc0178027011a 0xf742eb8c968047)) (q (w 0xdf4055875f00d2 0x21a456285a5038a 0x11943cf89c50f6a 0xb3c39083ad0756) (w 0xfc40258741016a 0x125c238849301f2 0x2fc013808d0a8a 0x8c09d811d005e))) (q (q (w 0x51c003806d02c6 0x7ea02dc04503e6 0x24c24980f907e2 0x95c0468687092e) (w 0xcbc011811d00b6 0x8e0a1802f004e 0xf942d681a1012d 0x124452e80630c0a)) (q (w 0x1842e98067050e 0x58c003852a804f 0x3f41094007808a 0x74443e82d9013a) (w 0xfc0cd872b06ce 0x2f3411d880b020a 0x1fe43fb87251406 0xd04424846908ce))))) (q (q (q (q (w 0x9c08e813b0252 0x1424003808d03d6 0xcbc0118201099a 0x166a013c04503e6) (w 0xee41f787ef02f2 0x173455f8671089e 0xbe02281f30b96 0x1e6c40580110051)) (q (w 0xbc3fb87fd1406 0x1140f985cd0b96 0x5d400d82b48023 0x1d1455f86711382) (w 0x1fac3f287f71626 0x13342a28b5b179a 0x7cc2ff85fd0a12 0x5e456c401b808a))) (q (q (w 0x7cc02283ef036e 0x1e6c16889de8053 0x19c43fb87fd1406 0x17342e580110052) (w 0x13342fe85ff0036 0x7cc022832f0a12 0x276c51480108037 0x159c0d3844907e6)) (q (w 0x27c10481cb0fb6 0x2c4c564876f0f36 0x1fdc3fe83110636 0x2b842e685cb0ff2) (w 0x151400d814b0cda 0x7cc1978509099a 0x140494011808a 0x95c100808d0022)))) (q (q (q (w 0x47409d8040800b 0x18540138257000a 0xcbc0118201011a 0x2aec3bd800a800b) (w 0xf7a008c04503e6 0x1d7c03185e3082e 0x2dc1be8a5d0b9a 0xf1414e829b072e)) (q (w 0x1dec376861f100a 0x126c005803d0126 0x118428484cd0a8a 0x80405f801101f2) (w 0x6ba013c1f3008a 0x2c57086ed05f6 0x13342a280930036 0x118419782010a12))) (q (q (w 0x126c0f98045017e 0x4407c802704ae 0x1405f84610252 0x164c0468615065e) (w 0x8042668509000e 0x1c32980450046 0x8c10084cd0a12 0x1e2458005808a)) (q (w 0x2fc018849302d5 0x3e2005c045050e 0x124c00dc0bf0b16 0x1184269800b0276) (w 0x140468045017e 0x3a005c023000e 0xa743be85cb0eae 0x6c59383c514f2)))))) (q (q (q (q (q (w 0x125c07c83f10126 0x14942a286150926 0x95c05f846109a6 0x1402281f3011a) (w 0x2c0118007065e 0x194c036816e8017 0x234002800b0926 0x1c05f846109a6)) (q (w 0x160e080450046 0x12c01c800d180d 0x15f41008099009e 0x12440e08045000a) (w 0x6a423f8422800f 0x384053400b8852 0xb0c1f583a30b5a 0x1f400580130baa))) (q (q (w 0xef455b80a1024a 0x28c0f880850c12 0x222005c007000a 0x7cc1a08a1516da) (w 0x266c1bd8070801b 0x1c943768adb10a2 0x202c00687f91626 0x1141758341020a)) (q (w 0xdec06f82e4801b 0x1bb4428899b00f2 0x343f58b130e4a 0x102424680f901d2) (w 0x11b4026814702c6 0xbac19783410276 0x12440498257023a 0x2b02006c04503e6)))) (q (q (q (w 0x66c104844909b2 0x41440581c701be 0x280c169899b0476 0x21243fc87f70e4a) (w 0x7cc17583410a12 0x47409d800d008a 0xcbc24880930016 0x70400382570402)) (q (w 0x40a140078916 0x1c0e0800517e2 0xa1c05980168017 0x6342f3857d00c2) (w 0x1d1413c86ed0892 0x2d6c3f586710fca 0x1fdc5b682b50812 0x17e42fd8509179a))) (q (q (w 0x1b408e82010296 0x2c0a1865302c6 0x1140f98005000e 0x95c0d58ada801b) (w 0x9e43768449001a 0x1d145b68671056a 0x17e42fd87f71626 0x52c5e687eb0fca)) (q (w 0x10240a1850916b6 0x804329816300da 0x114003800b023a 0x1e24581c103e6) (w 0x2eb421480b10875 0x1c03b81f10116 0x142bd8a17006e 0x2fc57880528017))))) (q (q (q (q (w 0x2c006c3f10402 0x140358045000e 0xcbc54989968017 0x4741db857b0286) (w 0x2ad42f487e513c2 0x2fc10084dd000a 0x34022800b000e 0xaa006c045000e)) (q (w 0x18ec034878f0302 0xa1c05a80ad0c7a 0x12c23886870afa 0x3e0028493092e) (w 0xb450480250ecd 0x1b443ac80511512 0x33c3cf87a713c2 0x58c036840906f2))) (q (q (w 0x149405f8615028e 0x474175800707e2 0x3c12b80430016 0x124c07c84970126) (w 0x2e0e08045001a 0xf7c0bd837f1741 0x12f429886e30242 0xfbc3ad87c10ce6)) (q (w 0x1d143ab8795007e 0x1dec00e843713c2 0x14243bb877d13ce 0x80420b832f1576) (w 0x185403581f10ca6 0x2c26984610aca 0x172c2e685b7017e 0xfc407c87ab04ae)))) (q (q (q (w 0x1c002806d0076 0xf12006c04503e6 0x134c002803b07e2 0x11400380bf0016) (w 0x5e03d8004801f 0x340038379017d 0x1dec00781631626 0x3c00b80f8801f)) (q (w 0x2c269865b0fd6 0x1140068007017e 0x28fc55d400d8382 0x2ad407c400f803e) (w 0x2c00282010022 0x460368007017e 0x9440374017892e 0xc0fe89ed132e))) (q (q (w 0x1bdc39187f70fd6 0x40c515877b0aae 0x24c1758043078a 0x194c197813b002e) (w 0x2fc00584d308c2 0xfc400685cb023a 0x3e40108257000e 0x16bc00886870012)) (q (w 0x114002806d0c06 0x2db401a400383e6 0x17ec2fc89e107b6 0x1f9414c82970f76) (w 0x189c04385090296 0x1455a81630812 0x2fc00584d308c2 0xc006811d000e)))))))) (q (q (q (q (q (w 0x3e2004c0450402 0x2fc1008009001e 0x114001800b000e 0x2d43c7863a8013) (w 0x7244fd804b0302 0x1a1c002857d050e 0x226439d8094801f 0x15dc1d881c50e9a)) (q (w 0x2e8409a83a907e6 0x125c04982eb0086 0x3408e84610aca 0x1d5c3bb87450bb2) (w 0x158c0d887810da6 0x95c2ad85490672 0x1fac3308311001e 0x269c00180f90ef6))) (q (q (w 0x124c1f883c50efa 0x2c26980050012 0x7040228007017e 0x127a002c0ff0007) (w 0x11400280bf07e2 0x260018046800f 0x2e00285c10089 0x524048807f0011)) (q (w 0x273c4fe8b4102da 0x160c00a400d8012 0x802007c005008a 0x4608e800f0916) (w 0x361978147001a 0x2fc4e78b1901f1 0x5600280450012 0x2cec18683190435)))) (q (q (q (w 0x285404180590e06 0x265c42481390032 0x4ec1a0800f163a 0x27843978015023a) (w 0x134c45687eb0fca 0xcbc00680bf08c2 0x1140a3800b0b26 0x36329800503e6)) (q (w 0x1234197805f0021 0x7040018009028e 0x804284808e801f 0x7cc02280bf0926) (w 0x460078147000a 0x15436e866b0619 0x26c05c819b0e12 0x11ec1448075006a))) (q (q (w 0x1444289836517ee 0x49c589877b0e5e 0x19042a4854b011e 0x22b400387eb0fca) (w 0xfc40a3846109a6 0x3c05f801101f2 0x3412b8593065e 0x7cc02280050b82)) (q (w 0x360b180078ca6 0x112c58580a90f91 0x122c100848d01f2 0x1400680450bbe) (w 0xc0a007c0070006 0xf4452284dd15ae 0x24c2ef84930402 0x7c4214806501d6))))) (q (q (q (w 0x7cc002800d008a 0x4600380090006 0x217410a81eb0afd 0x1f242d3805d020a) (w 0x287427387b50fda 0x33c535879f134e 0x3e407383f11422 0x10a403280eb0022)) (q (w 0x2fc20485df03e2 0x114002800d03e6 0x1c00580030012 0x4c197800f0382) (w 0x4e0a18011800e 0x4c004810f0001 0x2b9a000c1c10022 0x15c3b283dd0832))) (q (q (w 0xfd461681050636 0x29446728a030706 0x2f8c1a087f705f2 0x1024000811d0bbe) (w 0x2c002800d0006 0x2bc003804503e6 0x1e8401980868013 0x22b43f687b70812)) (q (w 0x29441a38513056a 0x124288811d09a6 0x42ef800f017e 0x11400681f30012) (w 0xc00380050016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h92 h107 h108 h114 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473926 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,Z984,(R u6 Z1924 6),Z2829⟩,⟨⟨(R u71 Z310 71),Z3980,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1200,(R (R Z2168 u105 105) u122 122),Z3307⟩,⟨⟨Z539,(R Z4060 u60 60),Z539,Z539⟩,Z1442,Z2378,Z3517⟩,⟨⟨Z775,Z4160,Z775,Z775⟩,(R u1 Z1655 1),Z2682,Z3715⟩⟩,⟨⟨⟨Z35,Z3916,Z35,Z35⟩,(R Z1053 u69 69),(R u7 Z1971 7),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z379 1),Z3998,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1271,(R u108 Z2261 108),Z3339⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,(R Z1502 u32 32),(R u107 Z2419 107),Z3572⟩,⟨(R u65 Z824 65),Z1715,Z2712,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),Z2017,(R u57 Z2927 57)⟩,⟨⟨Z437,(R Z4019 u32 32),Z437,Z437⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2300 u61 61),Z3415⟩,⟨⟨(R u70 Z664 70),Z4102,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u63 Z1547 63),Z2476,Z3610⟩,⟨(R Z896 u114 114),Z1800,(R u50 Z2764 50),Z3818⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3958,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1142 71),(R u57 Z2070 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z480,Z4040,Z480,Z480⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2343,Z3469⟩,⟨⟨(R u7 Z706 7),Z4134,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1622,(R (R u50 Z2566 50) u58 58),Z3666⟩,⟨Z933,Z1879,(R Z2801 u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3904,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,(R u70 Z1944 70),Z2838⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3984,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1212,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z3314 u127 127)⟩,⟨⟨(R Z552 u44 44),Z4065,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1452 u61 61),(R u63 Z2385 63),Z3524⟩,⟨Z786,(R (R Z1687 u105 105) u113 113),Z2692,Z3739⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3922,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1060 6),(R u7 Z1978 7),Z2888⟩,⟨⟨Z391,Z4004,Z391,Z391⟩,Z1277,(R u108 Z2266 108),Z3373⟩,⟨⟨Z633,Z4086,Z633,Z633⟩,Z1511,Z2439,Z3581⟩,⟨Z847,Z1746,(R Z2726 u61 61),Z3783⟩⟩,⟨⟨⟨Z187,Z3946,Z187,Z187⟩,Z1110,Z2025,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z446,Z4024,Z446,Z446⟩,Z1322,Z2330,Z3427⟩,⟨⟨(R u70 Z674 70),Z4108,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u63 Z1553 63),(R u57 (R u50 Z2496 50) 57),Z3635⟩,⟨Z902,(R (R Z1824 u44 44) u52 52),Z2768,Z3827⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3964,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),(R u57 Z2083 57),(R Z3210 u122 122)⟩,⟨⟨(R u107 Z507 107),(R Z4045 u60 60),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1378,Z2351,Z3477⟩,⟨⟨(R u71 Z723 71),Z4138,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1634 u92 92),(R (R Z2616 u52 52) u59 59),Z3690⟩,⟨Z947,Z1889,Z2807,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1009,(R u70 Z1950 70),(R Z2856 u127 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3988,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1225 57),(R u108 (R u107 Z2253 107) 108),Z3320⟩,⟨⟨(R u108 Z566 108),Z4071,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1481,(R u63 Z2396 63),Z3547⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),(R Z2699 u114 114),Z3757⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3928,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1073 6),(R u71 Z1997 71),Z2904⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4008,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1286,(R u108 Z2275 108),Z3380⟩,⟨⟨(R u6 Z642 6),(R Z4091 u32 32),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1520,(R (R Z2458 u44 44) u64 64),Z3591⟩,⟨(R u50 Z858 50),(R Z1772 u43 43),(R u50 Z2754 50),Z3789⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3950,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),Z2035,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z459,(R Z4029 u60 60),Z459,Z459⟩,Z1339,Z2334,Z3437⟩,⟨⟨(R u7 Z688 7),Z4114,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1563,(R u57 Z2503 57),Z3651⟩,⟨Z913,(R u108 Z1839 108),Z2781,Z3833⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3970,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1170,Z2124,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u107 Z516 107),(R Z4050 u32 32),(R u107 Z516 107),(R u107 Z516 107)⟩,(R (R Z1401 u32 32) u60 60),Z2360,Z3491⟩,⟨⟨Z735,(R Z4144 u60 60),Z735,Z735⟩,(R Z1638 u92 92),(R (R Z2642 u113 113) u123 123),Z3701⟩,⟨Z962,(R u6 Z1909 6),(R u63 Z2814 63),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1025 u5 5),(R u7 Z1962 7),Z2869⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3992,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1232 57),(R u108 (R u107 Z2257 107) 108),Z3331⟩,⟨⟨Z596,Z4075,Z596,Z596⟩,Z1490,Z2410,Z3566⟩,⟨(R u1 Z806 1),Z1704,Z2704,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3932,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1079,(R u71 Z2004 71),Z2909⟩,⟨⟨Z428,Z4012,Z428,Z428⟩,(R Z1294 u58 58),Z2289,Z3386⟩,⟨⟨(R u6 Z650 6),(R Z4097 u32 32),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1532,Z2465,Z3596⟩,⟨Z873,(R u107 Z1783 107),(R u50 Z2759 50),Z3805⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3954 u32 32),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1127 7),Z2049,Z3158⟩,⟨⟨Z469,(R Z4035 u32 32),Z469,Z469⟩,(R Z1348 u59 59),Z2339,Z3445⟩,⟨⟨(R u7 Z700 7),Z4119,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1584 u127 127),(R u50 Z2560 50),Z3658⟩,⟨Z926,Z1866,Z2788,Z3840⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3974 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1189 u32 32),(R (R Z2141 u44 44) u58 58),Z3303⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,Z1433,Z2372,Z3510⟩,⟨⟨Z752,(R Z4155 u60 60),Z752,Z752⟩,(R u1 Z1647 1),Z2678,Z3708⟩,⟨(R Z975 u52 52),(R u6 Z1918 6),(R u63 Z2820 63),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3897,(R u1 Z11 1),(R u1 Z11 1)⟩,Z990,(R u6 Z1925 6),Z2833⟩,⟨⟨(R u71 Z311 71),Z3981,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,(R u108 (R u107 Z2201 107) 108),Z3308⟩,⟨⟨(R Z549 u44 44),Z4061,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1445,Z2379,Z3519⟩,⟨⟨Z777,(R Z4162 u60 60),Z777,Z777⟩,(R u1 Z1658 1),Z2683,Z3733⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3917,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1054 u69 69),(R u7 Z1973 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3999,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1272,(R u108 Z2262 108),Z3341⟩,⟨⟨Z622,Z4082,Z622,Z622⟩,Z1508,(R u107 Z2421 107),Z3574⟩,⟨(R u65 Z830 65),Z1724,Z2713,Z3778⟩⟩,⟨⟨⟨Z161,Z3943,Z161,Z161⟩,(R u70 Z1102 70),Z2019,(R u57 Z2928 57)⟩,⟨⟨Z440,Z4020,Z440,Z440⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2302 u61 61),Z3417⟩,⟨⟨(R u70 Z667 70),Z4104,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u63 Z1549 63),Z2485,Z3613⟩,⟨(R Z897 u114 114),(R (R Z1820 u44 44) u52 52),(R u50 Z2765 50),Z3823⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3961,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u57 Z2072 57),(R u125 Z3186 125)⟩,⟨⟨(R Z496 u43 43),Z4042,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1373 u92 92) u123 123),Z2345,Z3470⟩,⟨⟨(R u71 Z717 71),Z4135,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1627,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3668⟩,⟨Z939,Z1880,(R Z2802 u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1001 u92 92),(R u70 Z1946 70),Z2839⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3985,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1213,(R u108 (R u107 Z2250 107) 108),Z3317⟩,⟨⟨(R Z553 u44 44),Z4066,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1453 u61 61),Z2386,Z3531⟩,⟨Z787,Z1693,Z2693,Z3741⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3923,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1063 6),(R u71 Z1988 71),Z2889⟩,⟨⟨(R u65 Z396 65),Z4005,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1280,(R u108 Z2267 108),Z3375⟩,⟨⟨(R u6 Z635 6),(R Z4087 u60 60),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1513,Z2444,Z3582⟩,⟨(R u50 Z849 50),Z1749,(R u125 Z2735 125),Z3784⟩⟩,⟨⟨⟨Z189,Z3947,Z189,Z189⟩,(R u7 Z1113 7),Z2028,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z450,Z4026,Z450,Z450⟩,Z1327,Z2331,Z3433⟩,⟨⟨(R u70 Z676 70),Z4109,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1555 u32 32),(R u57 (R u50 Z2497 50) 57),Z3642⟩,⟨Z905,(R (R Z1825 u44 44) u52 52),(R u50 Z2770 50),Z3828⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3967,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),(R Z2086 u43 43),(R u63 Z3231 63)⟩,⟨⟨(R u107 Z510 107),Z4046,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1383,Z2357,Z3479⟩,⟨⟨(R u71 Z726 71),Z4141,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1635 u92 92),(R (R Z2618 u52 52) u59 59),Z3691⟩,⟨Z951,Z1890,(R u63 Z2808 63),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1013,(R u70 Z1951 70),(R Z2858 u127 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3989 u32 32),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1226 57),(R u108 (R u107 Z2254 107) 108),Z3321⟩,⟨⟨(R u108 Z571 108),Z4072,(R u108 Z571 108),(R u108 Z571 108)⟩,Z1486,(R u63 Z2398 63),Z3550⟩,⟨(R u1 Z800 1),Z1698,Z2700,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1074 6),(R u71 Z2000 71),Z2906⟩,⟨⟨Z421,(R Z4009 u60 60),Z421,Z421⟩,(R Z1291 u58 58),Z2276,Z3382⟩,⟨⟨(R u6 Z644 6),(R Z4093 u32 32),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1522,(R Z2459 u64 64),Z3593⟩,⟨(R u50 Z860 50),Z1775,Z2755,Z3791⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3951,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1122 7),Z2040,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z463,Z4030,Z463,Z463⟩,(R Z1344 u59 59),Z2335,Z3439⟩,⟨⟨(R u7 Z694 7),Z4115,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1565,(R u57 Z2505 57),Z3653⟩,⟨Z916,Z1852,Z2782,Z3835⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3971,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1176,Z2126,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u107 Z519 107),Z4051,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1428,Z2367,Z3501⟩,⟨⟨Z739,Z4145,Z739,Z739⟩,(R Z1639 u92 92),(R Z2643 u113 113),Z3703⟩,⟨Z965,(R u6 Z1912 6),(R u63 Z2815 63),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3913 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),(R u7 Z1965 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3993,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),(R u108 (R u107 Z2258 107) 108),Z3333⟩,⟨⟨Z599,(R Z4077 u32 32),Z599,Z599⟩,Z1491,Z2412,Z3568⟩,⟨(R u1 Z811 1),(R u50 Z1705 50),Z2706,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),Z2005,Z2910⟩,⟨⟨Z431,Z4015,Z431,Z431⟩,(R Z1295 u58 58),Z2294,Z3388⟩,⟨⟨(R u6 Z651 6),(R Z4098 u32 32),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1534,(R u108 Z2467 108),Z3599⟩,⟨Z882,(R u107 Z1786 107),(R u50 Z2760 50),Z3806⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3955,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1129 7),Z2051,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,Z1365,Z2340,Z3446⟩,⟨⟨(R u7 Z701 7),(R Z4120 u60 60),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1586 u127 127),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3661⟩,⟨Z928,Z1869,Z2793,Z3841⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3975,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1194,(R Z2142 u58 58),Z3304⟩,⟨⟨Z529,Z4057,Z529,Z529⟩,Z1434,Z2374,Z3512⟩,⟨⟨(R Z760 u32 32),Z4156,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u1 Z1649 1),Z2679,Z3710⟩,⟨(R Z976 u52 52),(R u6 Z1920 6),(R u63 Z2821 63),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3901,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z998 u92 92),(R u70 Z1935 70),Z2835⟩,⟨⟨(R u71 Z312 71),Z3982,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,(R u108 (R u107 Z2203 107) 108),Z3309⟩,⟨⟨(R Z550 u44 44),Z4063,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1450 u61 61),Z2382,Z3521⟩,⟨⟨Z781,Z4163,Z781,Z781⟩,(R u1 Z1659 1),Z2690,Z3735⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3918,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1056 u69 69),(R u7 Z1974 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z385 1),Z4000,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1274,(R u108 Z2263 108),Z3353⟩,⟨⟨(R Z627 u69 69),Z4084,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1509,Z2435,Z3575⟩,⟨(R (R Z840 u89 89) u113 113),Z1730,(R Z2721 u61 61),Z3780⟩⟩,⟨⟨⟨Z163,Z3944,Z163,Z163⟩,(R u70 Z1103 70),Z2022,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z442,Z4021,Z442,Z442⟩,(R (R Z1320 u89 89) u122 122),(R Z2324 u105 105),Z3424⟩,⟨⟨(R u70 Z670 70),Z4105,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u63 Z1550 63),(R u57 (R u50 Z2490 50) 57),Z3620⟩,⟨Z898,(R Z1821 u44 44),(R u50 Z2766 50),Z3824⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3962,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u57 Z2074 57),(R u125 Z3193 125)⟩,⟨⟨(R Z500 u43 43),Z4043,(R Z500 u43 43),(R Z500 u43 43)⟩,(R (R Z1374 u89 89) u123 123),Z2346,Z3471⟩,⟨⟨(R u71 Z720 71),Z4136,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1628,Z2594,Z3670⟩,⟨Z942,Z1881,(R Z2804 u114 114),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1002 u92 92),(R u70 Z1947 70),Z2844⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3986,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1220 57),(R u108 (R u107 Z2251 107) 108),Z3318⟩,⟨⟨(R u108 Z557 108),Z4068,(R u108 Z557 108),(R u108 Z557 108)⟩,(R Z1454 u61 61),(R u63 Z2390 63),Z3545⟩,⟨Z792,Z1694,(R Z2696 u114 114),Z3746⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3924,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1067 6),(R u71 Z1991 71),Z2898⟩,⟨⟨(R u65 Z399 65),Z4006,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1281,(R u108 Z2268 108),Z3376⟩,⟨⟨(R u6 Z638 6),Z4088,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1518,Z2450,Z3585⟩,⟨(R u50 Z854 50),Z1752,(R Z2749 u113 113),Z3786⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3948,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1116 7),Z2033,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z453,Z4027,Z453,Z453⟩,Z1328,Z2332,Z3434⟩,⟨⟨(R u70 Z677 70),(R Z4110 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1561,(R u57 Z2499 57),Z3644⟩,⟨Z907,(R u108 Z1834 108),(R u50 Z2771 50),Z3829⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3968,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),Z2117,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,Z1389,Z2358,Z3481⟩,⟨⟨(R u71 Z729 71),Z4142,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1636 u92 92),Z2639,Z3696⟩,⟨Z952,(R Z1901 u69 69),(R u63 Z2811 63),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,Z1952,Z2859⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3990 u32 32),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1229 57),(R u108 (R u107 Z2255 107) 108),Z3327⟩,⟨⟨Z580,Z4073,Z580,Z580⟩,Z1487,(R Z2404 u43 43),Z3563⟩,⟨(R u1 Z802 1),(R u50 Z1699 50),Z2701,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1076 6),(R u71 Z2002 71),Z2907⟩,⟨⟨Z424,(R Z4010 u60 60),Z424,Z424⟩,(R Z1292 u58 58),Z2280,Z3384⟩,⟨⟨(R u6 Z647 6),(R Z4094 u32 32),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1523,(R (R Z2460 u44 44) u64 64),Z3594⟩,⟨(R u50 Z863 50),Z1778,Z2756,Z3801⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3952,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1124 7),Z2043,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z466,Z4032,Z466,Z466⟩,(R Z1345 u59 59),Z2336,Z3441⟩,⟨⟨(R u7 Z695 7),Z4117,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1566,(R u50 Z2547 50),Z3654⟩,⟨Z919,Z1858,Z2783,Z3837⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3972,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1184 u32 32),(R (R Z2138 u44 44) u58 58),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z521,Z4052,Z521,Z521⟩,Z1430,Z2369,Z3508⟩,⟨⟨Z743,Z4153,Z743,Z743⟩,Z1640,(R (R Z2644 u113 113) u123 123),Z3706⟩,⟨(R Z973 u52 52),(R u6 Z1914 6),(R u63 Z2817 63),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3914 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1028 u5 5),(R u7 Z1967 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3994,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1235 57),(R u108 (R u107 Z2259 107) 108),Z3335⟩,⟨⟨(R Z601 u5 5),Z4078,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1499,(R u107 Z2413 107),Z3569⟩,⟨Z814,(R u50 Z1707 50),Z2707,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),Z2011,Z2911⟩,⟨⟨Z433,Z4016,Z433,Z433⟩,Z1312,(R Z2297 u61 61),Z3390⟩,⟨⟨(R u6 Z653 6),(R (R Z4099 u32 32) u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1545,(R u108 Z2473 108),Z3602⟩,⟨(R Z894 u114 114),(R u107 Z1789 107),Z2761,Z3808⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3956,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1130 7),Z2054,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z474,Z4037,Z474,Z474⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2341,Z3456⟩,⟨⟨(R u7 Z703 7),Z4121,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1616,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3663⟩,⟨Z929,(R Z1874 u5 5),Z2794,Z3854⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3976,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1196,(R (R Z2143 u44 44) u58 58),Z3305⟩,⟨⟨Z533,Z4058,Z533,Z533⟩,Z1439,Z2376,Z3514⟩,⟨⟨(R Z763 u32 32),Z4158,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u1 Z1650 1),Z2680,Z3712⟩,⟨(R Z977 u52 52),(R u6 Z1921 6),(R u63 Z2823 63),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3903,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z999 u92 92),(R u70 Z1941 70),Z2836⟩,⟨⟨(R u71 Z313 71),Z3983,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,(R u108 (R u107 Z2205 107) 108),Z3310⟩,⟨⟨(R Z551 u44 44),(R Z4064 u32 32),(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1451 u61 61),Z2384,Z3522⟩,⟨⟨Z784,(R Z4165 u60 60),Z784,Z784⟩,(R u65 Z1679 65),Z2691,Z3737⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3921,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,(R u7 Z1976 7),Z2887⟩,⟨⟨(R u1 Z386 1),Z4003,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1275,(R u108 Z2265 108),Z3372⟩,⟨⟨(R Z628 u69 69),Z4085,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1510,Z2437,Z3577⟩,⟨Z845,(R Z1742 u114 114),(R Z2722 u61 61),Z3782⟩⟩,⟨⟨⟨Z164,Z3945,Z164,Z164⟩,Z1105,Z2023,(R u108 Z3095 108)⟩,⟨⟨Z443,Z4023,Z443,Z443⟩,(R (R Z1321 u92 92) u122 122),Z2329,Z3425⟩,⟨⟨(R u70 Z673 70),Z4107,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u63 Z1552 63),(R u57 (R u50 Z2493 50) 57),Z3633⟩,⟨Z900,(R (R Z1823 u44 44) u52 52),Z2767,Z3826⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3963,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u57 Z2081 57),(R u125 Z3194 125)⟩,⟨⟨Z506,Z4044,Z506,Z506⟩,Z1377,Z2348,Z3472⟩,⟨⟨(R u71 Z721 71),(R Z4137 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1633,(R (R Z2615 u52 52) u59 59),Z3689⟩,⟨Z945,Z1883,Z2806,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1003 u92 92),(R u70 Z1949 70),Z2845⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3987,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1223 57),(R u108 (R u107 Z2252 107) 108),Z3319⟩,⟨⟨(R u108 Z560 108),Z4069,(R u108 Z560 108),(R u108 Z560 108)⟩,(R Z1475 u89 89),(R u63 Z2392 63),Z3546⟩,⟨(R u1 Z795 1),Z1695,(R Z2697 u114 114),Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3927,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1071 6),(R u71 Z1994 71),Z2901⟩,⟨⟨(R u65 Z405 65),Z4007,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1283,(R u108 Z2269 108),Z3378⟩,⟨⟨(R u6 Z641 6),(R Z4090 u32 32),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1519,(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨Z856,(R Z1768 u43 43),Z2753,Z3787⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3949,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),Z2034,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z457,Z4028,Z457,Z457⟩,Z1333,Z2333,Z3436⟩,⟨⟨Z686,Z4111,Z686,Z686⟩,Z1562,(R u57 Z2502 57),Z3645⟩,⟨Z911,(R u108 Z1836 108),Z2777,Z3830⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3969,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,Z2122,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u107 Z513 107),Z4049,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1400 u32 32) u60 60),Z2359,Z3483⟩,⟨⟨(R u71 Z732 71),Z4143,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1637,(R (R Z2641 u113 113) u123 123),Z3697⟩,⟨Z959,Z1905,Z2813,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3911,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,Z1958,Z2862⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3991,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1231 57),(R u108 (R u107 Z2256 107) 108),Z3328⟩,⟨⟨Z590,(R Z4074 u60 60),Z590,Z590⟩,Z1488,(R u107 Z2409 107),Z3564⟩,⟨(R u1 Z804 1),(R u50 Z1701 50),Z2703,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1077 6),(R u71 Z2003 71),Z2908⟩,⟨⟨Z425,Z4011,Z425,Z425⟩,(R Z1293 u58 58),Z2283,Z3385⟩,⟨⟨(R u6 Z648 6),(R Z4096 u32 32),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1531,(R (R Z2461 u44 44) u64 64),Z3595⟩,⟨Z866,(R u107 Z1780 107),(R u50 Z2758 50),Z3803⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3953 u32 32),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1126 7),Z2045,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z468,Z4034,Z468,Z468⟩,(R Z1346 u59 59),Z2337,Z3443⟩,⟨⟨(R u7 Z697 7),Z4118,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1572,(R u50 Z2548 50),Z3656⟩,⟨Z921,Z1860,Z2787,Z3839⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3973 u60 60),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1187 u32 32),(R (R Z2140 u44 44) u58 58),Z3301⟩,⟨⟨Z527,Z4054,Z527,Z527⟩,Z1431,Z2371,Z3509⟩,⟨⟨Z746,Z4154,Z746,Z746⟩,(R u1 Z1644 1),(R (R Z2646 u113 113) u123 123),Z3707⟩,⟨(R Z974 u52 52),(R u6 Z1915 6),Z2818,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1051 u69 69),(R u7 Z1968 7),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z377 1),Z3997,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1269,(R u108 Z2260 108),Z3337⟩,⟨⟨(R Z602 u5 5),Z4079,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1500,(R u107 Z2415 107),Z3570⟩,⟨(R u65 Z821 65),(R u50 Z1710 50),Z2710,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),Z2016,(R u57 Z2926 57)⟩,⟨⟨Z434,Z4018,Z434,Z434⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R Z2299 u61 61),Z3407⟩,⟨⟨Z656,(R Z4100 u32 32),Z656,Z656⟩,Z1546,(R u108 Z2474 108),Z3603⟩,⟨(R Z895 u114 114),Z1799,Z2762,Z3817⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3957,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1139 71),Z2059,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2342,Z3458⟩,⟨⟨(R u7 Z704 7),Z4132,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1617,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3665⟩,⟨Z931,(R Z1875 u5 5),(R Z2800 u114 114),Z3861⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3979,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1198,(R u108 Z2156 108),Z3306⟩,⟨⟨Z538,Z4059,Z538,Z538⟩,Z1440,Z2377,Z3515⟩,⟨⟨Z771,(R Z4159 u60 60),Z771,Z771⟩,(R u1 Z1653 1),Z2681,Z3713⟩,⟨Z978,(R u6 Z1923 6),(R u63 Z2824 63),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
