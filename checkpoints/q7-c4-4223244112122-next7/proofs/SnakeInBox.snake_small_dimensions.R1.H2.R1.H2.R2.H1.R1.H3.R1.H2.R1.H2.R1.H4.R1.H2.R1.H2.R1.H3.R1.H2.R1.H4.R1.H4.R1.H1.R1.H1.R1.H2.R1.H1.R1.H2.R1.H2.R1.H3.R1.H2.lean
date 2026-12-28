import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2475980 : Store4 := (node (node (node (node (node (lf 548899) (lf 33538661834789) (lf 876643) (lf 3441021)) (node (lf 1712273) (lf 35738356244535) (lf 61030076833839) (lf 16643981319)) (node (lf 10805829783) (lf 127008023109831) (lf 3162371) (lf 12214288438)) (node (lf 792726454291169416) (lf 14497259668) (lf 3522875) (lf 792726454291169416))) (node (node (lf 565253) (lf 11437233557518980268054) (lf 1612349146651181094) (lf 475141)) (node (lf 7822122132367603810436) (lf 11806208975238779568176) (lf 13577312605488510795824) (lf 1736721)) (node (lf 8264866511433774596240) (lf 8560262142083443753096) (lf 3195149) (lf 868410)) (node (lf 12685025453) (lf 136903762043093) (lf 3359063) (lf 12685025453))) (node (node (lf 110512261243017) (lf 66524279136297) (lf 136905372803273) (lf 16107217008)) (node (lf 100615985488019) (lf 4765294659) (lf 203416228479026) (lf 100065759117336)) (node (lf 99517413499043) (lf 7449862223) (lf 3277079) (lf 136352864600136)) (node (lf 16040468655) (lf 136904298930329) (lf 3457383) (lf 16040468655))) (node (node (lf 9961593105864873607174) (lf 11584834534455803985946) (lf 7315742765) (lf 12885426183)) (node (lf 720660063086346376) (lf 47833655337027) (lf 17248936127) (lf 14228455464)) (node (lf 127005875314855) (lf 123709085573325) (lf 3162411) (lf 15435907174)) (node (lf 106114751766697) (lf 15101321423) (lf 3473779) (lf 106114751766697)))) (node (node (node (lf 1597573) (lf 11363446580124630417428) (lf 6913024067) (lf 1105925)) (node (lf 82814444134824463330082835) (lf 35738356211743) (lf 16175194343) (lf 11274616849)) (node (lf 12819095703) (lf 44535120453701) (lf 3227907) (lf 117659958689846)) (node (lf 1044931881915941000) (lf 47834326425623) (lf 3440961) (lf 1044931881915941000))) (node (node (lf 1613957) (lf 12752183446) (lf 131407143297191) (lf 13422862408)) (node (lf 30238650343447) (lf 106115691421857) (lf 132507192074449) (lf 1835025)) (node (lf 2885984291) (lf 14027432139) (lf 3326221) (lf 14228652096)) (node (lf 15906349229) (lf 123709622509721) (lf 3490135) (lf 15906349229))) (node (node (lf 368657) (lf 66524816023605) (lf 1117024664621465800) (lf 1187847)) (node (lf 7895918115861830975622) (lf 111063963566275) (lf 25233924152) (lf 14228324376)) (node (lf 30239724216359) (lf 14966989007) (lf 3522847) (lf 1736810)) (node (lf 16040583343) (lf 778323) (lf 3441003) (lf 16040583343))) (node (node (lf 1433759) (lf 4362575931) (lf 892973) (lf 1736711)) (node (lf 3959676955) (lf 56630687883331) (lf 1827007) (lf 136350717116456)) (node (lf 127005875364007) (lf 132506252353741) (lf 3391797) (lf 16643981418)) (node (lf 7084346957107568115856) (lf 1008928926440472734) (lf 3375481) (lf 7084346957107568115856)))) (node (node (node (lf 1335443) (lf 12148048020) (lf 7315677221) (lf 1089553)) (node (lf 29138736029715) (lf 106115691372703) (lf 16175194287) (lf 12214255633)) (node (lf 1297054836638023696) (lf 114912455614661) (lf 3416479) (lf 131953610063926)) (node (lf 10994520702001000833058) (lf 1540282755446259734) (lf 3260741) (lf 10994520702001000833058))) (node (node (lf 319495) (lf 35737953558581) (lf 127558852591782) (lf 14362386518)) (node (lf 47832447049751) (lf 141300197728417) (lf 9445818464107210014928) (lf 868369)) (node (lf 1351717) (lf 15906513101) (lf 3293455) (lf 12885770304)) (node (lf 4228259887) (lf 123709622493385) (lf 3375461) (lf 4228259887))) (node (node (lf 1679505) (lf 35737953443865) (lf 13355938164705535475786) (lf 11274616839)) (node (lf 10330428900450345598996) (lf 112713432342723) (lf 141303956185305) (lf 10201415704)) (node (lf 56628540203047) (lf 14966972615) (lf 3195173) (lf 126458199326806)) (node (lf 62126769446959) (lf 614427) (lf 3342703) (lf 62126769446959))) (node (node (lf 1187857) (lf 4362575917) (lf 131957301805228) (lf 1835015)) (node (lf 12684894365) (lf 118210990497987) (lf 17249018049) (lf 109963242962996)) (node (lf 1384489) (lf 8855446076609906966672) (lf 3359031) (lf 1384489)) (node (lf 3959857203) (lf 123710025113761) (lf 3473785) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 31339772698647) (lf 195719646969892) (lf 12080021509)) (node (lf 117110136283283) (lf 12819292335) (lf 1974385) (lf 12885426193)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 3547567) (lf 1736762)) (node (lf 7315267629) (lf 118761685827734) (lf 3424585) (lf 7315267629))) (node (node (lf 1368199) (lf 35737953558569) (lf 132506789404841) (lf 15436128358)) (node (lf 118207768879251) (lf 1153027620231151776) (lf 9445818464106941382832) (lf 16643981329)) (node (lf 3557105701) (lf 6376005711) (lf 3195157) (lf 15034024008)) (node (lf 7449468967) (lf 119311307448473) (lf 3539301) (lf 7449468967))) (node (node (lf 918828892453732484) (lf 34638710399027) (lf 7584194667) (lf 12214255623)) (node (lf 88520954929301) (lf 954873085387358340) (lf 16712007896) (lf 100066832859176)) (node (lf 100616656707747) (lf 1712209) (lf 3227943) (lf 15436873830)) (node (lf 91880723694654925561987088) (lf 6376054815) (lf 3482023) (lf 91880723694654925561987088))) (node (node (lf 663569) (lf 106115557138589) (lf 62129856929839) (lf 868359)) (node (lf 4228128799) (lf 127008023060679) (lf 141303956250849) (lf 126455917625396)) (node (lf 10920724719606218129416) (lf 680003) (lf 3506487) (lf 10920724719606218129416)) (node (lf 3691405331) (lf 1153045214564843680) (lf 3219847) (lf 3691405331))))) (node (node (node (node (lf 9518817198302440767492) (lf 33538930286629) (lf 811075) (lf 3473789)) (node (lf 1543675923) (lf 35738356244527) (lf 13503521126143666798638) (lf 16644104312)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 3187075) (lf 105565330604086)) (node (lf 1044931881915957412) (lf 118761551593620) (lf 3277117) (lf 1044931881915957412))) (node (node (lf 1122437) (lf 11437260579666835849238) (lf 1612345298024710182) (lf 1089594)) (node (lf 1237015) (lf 11806208975238779568160) (lf 1657386792661942320) (lf 1736849)) (node (lf 8265006124671624773776) (lf 7181295691) (lf 3244301) (lf 16107044922)) (node (lf 15906250925) (lf 119311441764505) (lf 3408215) (lf 15906250925))) (node (node (lf 6198790635083801870468) (lf 66524279136281) (lf 136905372803241) (lf 16643981317)) (node (lf 118209782145171) (lf 5033730115) (lf 2039929) (lf 10201022488)) (node (lf 99517413531813) (lf 100949364644900102929465414) (lf 3424537) (lf 14363033686)) (node (lf 12819226795) (lf 136903761928345) (lf 3539303) (lf 12819226795))) (node (node (lf 1302663) (lf 11584834533905444192282) (lf 925805) (lf 12886007872)) (node (lf 972861642219094152) (lf 56629748359235) (lf 17248805055) (lf 117659019165736)) (node (lf 100617059360931) (lf 123709085573321) (lf 3244331) (lf 131956831289446)) (node (lf 132503030833321) (lf 15101321375) (lf 3506547) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 103915996881045) (lf 6913024035) (lf 1089543)) (node (lf 10134659219) (lf 34638576148527) (lf 132507192058063) (lf 11275477032)) (node (lf 14966579351) (lf 44535120437257) (lf 3293443) (lf 15033876534)) (node (lf 58827831877675) (lf 1540282755446358086) (lf 3522881) (lf 58827831877675))) (node (node (lf 1105927) (lf 12282282134) (lf 130857454854342) (lf 1736709)) (node (lf 47830836387863) (lf 106115691323553) (lf 132507192074417) (lf 1835153)) (node (lf 3422855203) (lf 13758980293) (lf 3162383) (lf 117660629778496)) (node (lf 8707709976289488486564) (lf 136903762043081) (lf 3539287) (lf 8707709976289488486564))) (node (node (lf 147337511043076) (lf 31339638497305) (lf 1117024664621465768) (lf 1105937)) (node (lf 7896026205551422750854) (lf 1613893) (lf 25233924152) (lf 117657945423896)) (node (lf 56628003282983) (lf 16040730831) (lf 3211553) (lf 16107864176)) (node (lf 1450033) (lf 778315) (lf 3457387) (lf 1450033))) (node (node (lf 1695903) (lf 4094124085) (lf 16108069068) (lf 1736839)) (node (lf 3959644179) (lf 56630687948871) (lf 140753462083774) (lf 100067638165556)) (node (lf 6715398561535624495238) (lf 132506252353737) (lf 3424565) (lf 136355548954736)) (node (lf 8855234388183685070992) (lf 123710025179345) (lf 3408249) (lf 8855234388183685070992)))) (node (node (node (lf 1597587) (lf 103366241058964) (lf 7315431461) (lf 10200743941)) (node (lf 1243022085866012676) (lf 12953575607) (lf 16040911055) (lf 12215001142)) (node (lf 1297071879269629968) (lf 128106595147973) (lf 3449251) (lf 136351656640566)) (node (lf 10994736874783114616866) (lf 122609976533143) (lf 3260743) (lf 10994736874783114616866))) (node (node (lf 581639) (lf 31339772813353) (lf 130857387475110) (lf 1835013)) (node (lf 84023517546408279781031942) (lf 141300197630113) (lf 9445818464107210014896) (lf 1187946)) (node (lf 2751766563) (lf 15906480325) (lf 3326223) (lf 131954281152576)) (node (lf 7449485359) (lf 136904298930389) (lf 3391845) (lf 7449485359))) (node (node (lf 1417373) (lf 66524816023593) (lf 13355938164705535475754) (lf 11275395112)) (node (lf 10330428896601853558792) (lf 117111478853827) (lf 140754200363224) (lf 131951596797976)) (node (lf 88858040197222780681601030) (lf 16040714439) (lf 3227941) (lf 14362165334)) (node (lf 62125695672361) (lf 6375956507) (lf 3408241) (lf 62125695672361))) (node (node (lf 139273) (lf 4094074925) (lf 1957999) (lf 1835143)) (node (lf 12684861589) (lf 127007083520195) (lf 17248952545) (lf 14228553780)) (node (lf 10920688686960707141640) (lf 712787) (lf 3408183) (lf 10920688686960707141640)) (node (lf 3557187603) (lf 1153045214564909264) (lf 3506553) (lf 3557187603)))) (node (node (node (lf 73733) (lf 30239992635415) (lf 195720318058532) (lf 12080685108)) (node (lf 99516339658901) (lf 12819292319) (lf 1657386792662171728) (lf 12886089792)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 3383707) (lf 14362001466)) (node (lf 4094009381) (lf 122060220711062) (lf 3457353) (lf 4094009381))) (node (node (lf 1630343) (lf 35737953558553) (lf 136904835915977) (lf 868357)) (node (lf 100615985504407) (lf 9445602264933595480224) (lf 811091) (lf 16644186232)) (node (lf 3557138469) (lf 7449747535) (lf 3227925) (lf 126457259802696)) (node (lf 7449600047) (lf 136903762026649) (lf 3359079) (lf 7449600047))) (node (node (lf 253969) (lf 34638710399019) (lf 7584194667) (lf 12214919222)) (node (lf 119307280507029) (lf 954875284410613892) (lf 892989) (lf 11274764328)) (node (lf 127004935774371) (lf 62127843434569) (lf 3309863) (lf 1835114)) (node (lf 106114751783081) (lf 123710025162959) (lf 3359091) (lf 106114751783081))) (node (node (lf 1187977) (lf 105565801250972) (lf 62129856897103) (lf 1106026)) (node (lf 6375612447) (lf 118211393151171) (lf 141303956250817) (lf 12080463924)) (node (lf 97318121824421) (lf 679955) (lf 3522871) (lf 97318121824421)) (node (lf 3959840803) (lf 9445746397715736690848) (lf 3375485) (lf 3959840803))))) (node (node (node (node (lf 1204357) (lf 11363464596172608782372) (lf 811043) (lf 3539325)) (node (lf 3422724115) (lf 35738356244511) (lf 13503521126143398363182) (lf 10200743953)) (node (lf 14966595743) (lf 8486466157489704943750) (lf 3195139) (lf 109963377180726)) (node (lf 1044928033423917192) (lf 14295793812) (lf 3350935) (lf 1044928033423917192))) (node (node (lf 1220741) (lf 105015642742935) (lf 1612349146650951718) (lf 12885426181)) (node (lf 30238247673875) (lf 11806208975238511067168) (lf 1657386792527724592) (lf 14362001425)) (node (lf 1335331) (lf 7181262915) (lf 3260685) (lf 16643981370)) (node (lf 12684992677) (lf 123709622509769) (lf 3424599) (lf 12684992677))) (node (node (lf 7379382255801213173892) (lf 35737953542185) (lf 132506789159081) (lf 16644087928)) (node (lf 118209782210711) (lf 13356277955) (lf 3080313) (lf 105563317338136)) (node (lf 774711505958748292) (lf 14027448523) (lf 3490073) (lf 1835220)) (node (lf 12819226791) (lf 9150562459341049888920) (lf 3359083) (lf 12819226791))) (node (node (lf 1433735) (lf 1548349) (lf 7584194605) (lf 13422362631)) (node (lf 972865490711134344) (lf 56630151028807) (lf 1958111) (lf 15033761832)) (node (lf 127005338427555) (lf 132506252353743) (lf 3211569) (lf 136354877866086)) (node (lf 132504104607917) (lf 14967038159) (lf 3539315) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 12617949348) (lf 7181459523) (lf 139269)) (node (lf 84672462880915) (lf 34638576148511) (lf 132507192058031) (lf 12080021521)) (node (lf 1318945) (lf 1477220814650114056) (lf 3318163) (lf 126456051843126)) (node (lf 58827831894059) (lf 1540282755446358038) (lf 3547567) (lf 58827831894059))) (node (node (lf 73735) (lf 104465886920854) (lf 130857454854310) (lf 1736837)) (node (lf 47832447000599) (lf 141300197744817) (lf 132507191877809) (lf 15435874321)) (node (lf 3422871587) (lf 15906480331) (lf 3211535) (lf 15033958464)) (node (lf 1433647) (lf 119311441666201) (lf 3318163) (lf 1433647))) (node (node (lf 1286289) (lf 66524279119913) (lf 1080992019110232232) (lf 10200743943)) (node (lf 1253401) (lf 4899512387) (lf 25233924152) (lf 15033630744)) (node (lf 56628540153895) (lf 14966972619) (lf 3277089) (lf 16644735096)) (node (lf 35737416622121) (lf 680011) (lf 3285391) (lf 35737416622121))) (node (node (lf 1695919) (lf 4094124077) (lf 16108069036) (lf 14362001415)) (node (lf 10604478619) (lf 98530627489893313900199942) (lf 17249018097) (lf 12080070708)) (node (lf 8486285992611741450374) (lf 8265082710607389065360) (lf 3473717) (lf 8486285992611741450374)) (node (lf 8855301943827497320592) (lf 123710025179297) (lf 3424633) (lf 8855301943827497320592)))) (node (node (node (lf 1597603) (lf 103366241058964) (lf 195720318304324) (lf 10201636888)) (node (lf 99516071190675) (lf 12953575599) (lf 16040911023) (lf 475153)) (node (lf 106113677910173) (lf 128107132035269) (lf 3482023) (lf 12885426234)) (node (lf 1417261) (lf 122060287959238) (lf 3375433) (lf 1417261))) (node (node (lf 1122439) (lf 31339772813337) (lf 136905372803303) (lf 1835141)) (node (lf 87421443301523) (lf 869299194305052832) (lf 8892402629997261095088) (lf 16107044881)) (node (lf 3557072931) (lf 1695823) (lf 3391763) (lf 136352327729216)) (node (lf 7449468971) (lf 123709622493337) (lf 3424613) (lf 7449468971))) (node (node (lf 1679517) (lf 66524816023577) (lf 13355929156955920744490) (lf 12080021511)) (node (lf 10330428900450345598984) (lf 117111747289283) (lf 17181909224) (lf 136349643374616)) (node (lf 88859811084653856798556166) (lf 16040845519) (lf 3162407) (lf 131955757547606)) (node (lf 62126769446957) (lf 1826911) (lf 3441009) (lf 62126769446957))) (node (node (lf 270353) (lf 11658630518499585720364) (lf 62129856929895) (lf 15435874311)) (node (lf 1302559) (lf 118211393167559) (lf 17248952513) (lf 117659824472116)) (node (lf 10920724715757726105608) (lf 5839151171) (lf 3424567) (lf 10920724715757726105608)) (node (lf 3959873587) (lf 1013431976446263456) (lf 3539321) (lf 3959873587)))) (node (node (node (lf 172037) (lf 11437260579666835947558) (lf 1892455) (lf 12214255621)) (node (lf 117110136316053) (lf 864796144030826654) (lf 1657386792662171696) (lf 13422362641)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 3227913) (lf 1835066)) (node (lf 7315365933) (lf 123709622509781) (lf 3359055) (lf 7315365933))) (node (node (lf 40134926082057) (lf 66524816023607) (lf 136904835915945) (lf 1089642)) (node (lf 118208171548823) (lf 1153027620231053472) (lf 811059) (lf 92369177608216)) (node (lf 88253503491431971867082756) (lf 6375989319) (lf 3277077) (lf 13422641224)) (node (lf 11879702695) (lf 136904298930377) (lf 3408231) (lf 11879702695))) (node (node (lf 385041) (lf 11584834534455804051498) (lf 893035) (lf 475143)) (node (lf 119307817394327) (lf 954875284611965060) (lf 25502253116) (lf 105564391079976)) (node (lf 100617059377319) (lf 1513271052884099088) (lf 3408169) (lf 16107962480)) (node (lf 132503030849705) (lf 15101321431) (lf 3391859) (lf 132503030849705))) (node (node (lf 1319057) (lf 103915929829532) (lf 62129856897071) (lf 16107044871)) (node (lf 6375596055) (lf 127007486173379) (lf 141303956119745) (lf 131953475846196)) (node (lf 128104447402149) (lf 14497259716) (lf 3359035) (lf 128104447402149)) (node (lf 3959840787) (lf 1153045214162190496) (lf 3391869) (lf 3959840787))))) (node (node (node (node (lf 1335429) (lf 11363464596172608782356) (lf 7181492323) (lf 3383707)) (node (lf 3422740499) (lf 35738356211759) (lf 13503516619794991923246) (lf 10201735192)) (node (lf 12819095707) (lf 1646665) (lf 3219847) (lf 14228570166)) (node (lf 1044931881915957384) (lf 1761367) (lf 3408193) (lf 1044931881915957384))) (node (node (lf 1351813) (lf 12752183462) (lf 131407277777063) (lf 12885991488)) (node (lf 47830433718291) (lf 11806208974138999439392) (lf 132507192107217) (lf 14362484822)) (node (lf 2617548835) (lf 13826097355) (lf 3293453) (lf 109964048269376)) (node (lf 15906218149) (lf 136904298930391) (lf 3473751) (lf 15906218149))) (node (node (lf 7379454313395251101828) (lf 35737953542169) (lf 136904835670185) (lf 139271)) (node (lf 6715326495144419672198) (lf 13624713411) (lf 25233924152) (lf 109961363914776)) (node (lf 1368103) (lf 14027448519) (lf 3522841) (lf 15436775526)) (node (lf 16040452263) (lf 9150593986187843141784) (lf 3391851) (lf 16040452263))) (node (node (lf 1695879) (lf 35738222026805) (lf 7584194605) (lf 13422878792)) (node (lf 972865490711117960) (lf 56630687899719) (lf 1958079) (lf 11275157544)) (node (lf 127005875298467) (lf 123709085556937) (lf 3375413) (lf 16107044970)) (node (lf 132504104607913) (lf 14967038111) (lf 3252619) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 12617949332) (lf 7181459491) (lf 1187845)) (node (lf 1220629) (lf 106115691372719) (lf 16175194319) (lf 12080783412)) (node (lf 35736342749209) (lf 1477224663142154248) (lf 3350935) (lf 12214681654)) (node (lf 58827831861283) (lf 1540278906820018198) (lf 3227973) (lf 58827831861283))) (node (node (lf 188423) (lf 104465886920854) (lf 1071984270166769830) (lf 14362001413)) (node (lf 47832446984211) (lf 106115557105825) (lf 132507057856721) (lf 15436226662)) (node (lf 11208532131) (lf 14027432133) (lf 3244303) (lf 126456722931776)) (node (lf 3288719399) (lf 136903762043033) (lf 3514795) (lf 3288719399))) (node (node (lf 1417361) (lf 66524279119897) (lf 1117020816129196200) (lf 10201653272)) (node (lf 31337759301641) (lf 1459205866317692932) (lf 25233924152) (lf 126454038577176)) (node (lf 56628540137507) (lf 16040714443) (lf 3178789) (lf 15034138710)) (node (lf 62125695688745) (lf 679963) (lf 3309935) (lf 62125695688745))) (node (node (lf 927837191354318982) (lf 4362575925) (lf 15906472108) (lf 14362402902)) (node (lf 10805813397) (lf 113812943986883) (lf 17249018081) (lf 105565196386356)) (node (lf 8486322024707295297670) (lf 8855378520966094717072) (lf 3522869) (lf 8486322024707295297670)) (node (lf 3691421747) (lf 141302345490641) (lf 3449251) (lf 3691421747)))) (node (node (node (lf 873787397950718084) (lf 1499191) (lf 195720318304292) (lf 11275378728)) (node (lf 117108257235091) (lf 12953575583) (lf 1080995317645164718) (lf 1187898)) (node (lf 106113677910169) (lf 128106595131529) (lf 3514795) (lf 13422362682)) (node (lf 3288703013) (lf 122060287959190) (lf 3408201) (lf 3288703013))) (node (node (lf 1237127) (lf 66524279136309) (lf 132506789404873) (lf 15435874309)) (node (lf 100615582834835) (lf 1153027620231151792) (lf 9445818464107209818288) (lf 16107315312)) (node (lf 3020234789) (lf 5436465223) (lf 3178773) (lf 14228717640)) (node (lf 4228243495) (lf 136903762026697) (lf 3457381) (lf 4228243495))) (node (node (lf 1679533) (lf 66524279021593) (lf 1941613) (lf 12080701492)) (node (lf 10330428900450345582600) (lf 117111747322053) (lf 17181909208) (lf 98967321215016)) (node (lf 96218610196643) (lf 8781650092566125297862) (lf 3211559) (lf 136353804124246)) (node (lf 62126769446953) (lf 6376054863) (lf 3457393) (lf 62126769446953))) (node (node (lf 401425) (lf 106115557138605) (lf 62129856929871) (lf 15436144742)) (node (lf 2214846487) (lf 127007486189767) (lf 17248821441) (lf 15033860148)) (node (lf 10920724719606218145800) (lf 5839151123) (lf 3473719) (lf 10920724719606218145800)) (node (lf 3691405347) (lf 1153045214564909216) (lf 3187075) (lf 3691405347)))) (node (node (node (lf 303109) (lf 11437260579666835947542) (lf 1612349146651181126) (lf 12214902838)) (node (lf 117110136348821) (lf 1581121) (lf 13577312605488510795824) (lf 13422960712)) (node (lf 7084274890716363292816) (lf 8560262142083443769480) (lf 3178765) (lf 15435874362)) (node (lf 11879686309) (lf 119311441764553) (lf 3342673) (lf 11879686309))) (node (node (lf 79790579942186610048679940) (lf 31339772715033) (lf 128108608430249) (lf 16107044869)) (node (lf 118209782161559) (lf 1153027620096835744) (lf 679987) (lf 98966247473176)) (node (lf 99517145063587) (lf 7449731143) (lf 3211543) (lf 131954818023496)) (node (lf 12819243183) (lf 123709622395033) (lf 3424615) (lf 12819243183))) (node (node (lf 647185) (lf 11584834534455804051482) (lf 7315742765) (lf 1105978)) (node (lf 119307280507017) (lf 1630279) (lf 2105535) (lf 109962437656616)) (node (lf 127005338443943) (lf 114912858317001) (lf 3457321) (lf 16644833400)) (node (lf 132504104607919) (lf 123710025162911) (lf 3424627) (lf 132504104607919))) (node (node (lf 1450129) (lf 1564735) (lf 61030076833871) (lf 16107233392)) (node (lf 86441664369572614550798358) (lf 127008023044291) (lf 141303419248833) (lf 136351522422836)) (node (lf 128104984289445) (lf 118761551593620) (lf 3391803) (lf 128104984289445)) (node (lf 1482805) (lf 843875) (lf 3416479) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1db611b823d0ddd 0x1db438182490dd5 0x1dc612487028edf 0x842266c23d0999) (w 0x2fc1cc4773827e 0x176c30385e88eeb 0x18023bbc4c1098e 0x14b403047798a26)) (q (w 0x14142fc852c8ef7 0x5443bec00300c2 0xbe41ca477f829e 0x1e0e13784dc8f03) (w 0x17a4262478588c6 0x181c2b847878a36 0x147a3c5c5e90f13 0x12c280878d8bee))) (q (q (w 0x1404001478f8006 0x1e4e23a84208f23 0x12c290c5070a41 0x872296c52d0f2b) (w 0x2b410f4797829a 0x16de28a85b68f33 0x17023cdc5f1082a 0x1e7e2bb879d8bb2)) (q (w 0x1e862d985ff0bd5 0x1ba3d1c4750eb1 0x181c2e241c98392 0x11423d2c5fb0b8b) (w 0x1ba3d3c40108ba 0x7223d4c49506a6 0x100c00141c986a6 0xe02283c5070a0a)))) (q (q (q (w 0xf0426b47ab8132 0x1ebe1ff84168f5b 0x8123d8c6070b75 0x134a3d9c1f104d6) (w 0xfea3dac43509f2 0x1ede27b83a507ba 0xe2a3dcc39f0731 0x1eee1b983d705d6)) (q (w 0x107a3dec4fb09a9 0x1efe175838b0682 0x1f0628a85f1099d 0x1f042af47c38b36) (w 0x1ee617c87b88f83 0x8ba3e2c1470455 0x146c2be47c78526 0x15662f385588afb))) (q (q (w 0x1f262cd85d90be1 0x107a3e5c3ff0831 0x17bc2ea47cd85ca 0x1ec42f447cf8bda) (w 0x15b62db856c8fa3 0x13223e9c4f109a9 0x14642b747d58bd6 0x1f5e0f382be8adf)) (q (w 0x1f661ce83dd072d 0x8aa3edc7c102e9 0x14442de47dd82c2 0x1f8614982288fbf) (w 0xe8426b46258c4a 0x1f961d084d88fc7 0x17ac3f3c5ff0bf9 0x1fae21e84d48fd3))))) (q (q (q (q (w 0xb541be47ed89e2 0x159c30385da8fdf 0x14542af47f18982 0x135c1d9862a8abf) (w 0x1fd627786328fe7 0x1eba3fbc1e70579 0x111c26c47f988c6 0x144c2f684c68ff7)) (q (w 0x16223ffc5890ffb 0x17b2400c5ed0bde 0xb5c1be48038a26 0x201e22084d2900b) (w 0x17cc404c5af0a89 0x20362ff85b29017 0x13222b4c5ff0ad1 0x1514407c5170be6))) (q (q (w 0x204e0e2806e9023 0x10aa40ac2550c49 0x584216481785f2 0x206e1ff84229033) (w 0x15aa40ec3ff083d 0x7c3e5481f8ef2 0xb1418147cb8042 0x208e3e586369043)) (q (w 0x1fce3fa87f30c65 0x18cc31787d90c55 0x18428785328c5f 0x14ce051862e8a1f) (w 0x18fa317c0a30fc1 0x137422d83f906ca 0xf8426f863b04d2 0x9a423184dc89bf)))) (q (q (q (w 0x1fd6173841e8c7f 0x137c0374825880e 0x182414d82990c42 0x43431982290c1e) (w 0x145c2fe854501ae 0x13242f585f30a22 0x190c051801d0036 0x14cc056861d0fe6)) (q (w 0x2b430e80a30c4a 0x2b430e88150a66 0x28c3f986430a66 0x145e30385a089bf) (w 0x18ea299c5ef0b49 0x17c4262454588ba 0x166a28ac59b0a2a 0x200c262459b8bb2))) (q (q (w 0x18862f584c48b4b 0x55c0c246258a22 0x1e863d084c48fe7 0xfca401c4370859) (w 0x1224215481587b6 0x20a617b842a904f 0x1c02415c11d01c9 0x12e2416c1ef03e2)) (q (w 0x5840c3482f891a 0x20ce09782109063 0xb1e163832b05b5 0x17f2195c56d082d) (w 0xa4c15e48358c4a 0x20e6173838a906f 0x6423c8c5030f21 0x147c0254191836a)))))) (q (q (q (q (q (w 0x1ec22181888a3f 0x11bc25b483b80fe 0x1fc028804f08e6 0x1e1c2dd483d8102) (w 0x6040a3883d0842 0x1fc03d883b0d76 0x1e1e09886b30802 0x1e1e3c384f30d55)) (q (w 0x1aaa41dc1ef043d 0x60241ec6a30766 0x146c2dd8421028e 0x20f435d84c50bd2) (w 0x11d4098807f00f6 0x1acc20087870d6e 0x11440c884548b77 0x14042b080030586))) (q (q (w 0x7e409e854f0a06 0x12d20c8c12b03ea 0x144027848908de 0xe3a161c08100fe) (w 0x10e416144b5815a 0x622280c5bb0d5e 0x140e098807f00f6 0x142c0aa850d0ab5)) (q (w 0xddc10f8003036e 0x142e324860f097e 0x554025878d0aa9 0x129424d81970366) (w 0x49c285838f0612 0x2b4324860f00e2 0xc240cb84a482ab 0x12fc0f7838f0322)))) (q (q (q (w 0x90c05681550442 0xed41ce86870d4e 0x10fc34f82cd0d46 0x1004324860f0a06) (w 0x104c35781710b8e 0x17a428d85a10ae2 0x13142f685130baa 0x64613284dc82ab)) (q (w 0x14120cbc52d00c1 0x55435543098bf2 0x1a4c0b0818082ab 0x1ec28086b702aa) (w 0x1abc09886b300fe 0x116435b41558b76 0x14062008439082a 0x140e20084590829))) (q (q (w 0x140428182c30d6d 0x1abc0aa86b30b66 0x10f40c441558b76 0x16ec35781550d76) (w 0x556098807f00f6 0x8320c8c1910419 0x7d426042c384ca 0x141609881908a03)) (q (w 0x104c09c868f0bfa 0x13720aac1550d16 0x117420a441388ba 0x1acc20081550a17) (w 0x11740c841558b66 0x14360a684228323 0x87a296c2cb0709 0xc322a7c0ad0502))))) (q (q (q (q (w 0x84a2adc2cd05c2 0x95c2674561813a 0x168631281548ae3 0x1aba2ddc7790b69) (w 0x110c21e86b70f26 0x1ec0c08189028e 0x7d410f45ed80fe 0x1a1c1dd86a28c4b)) (q (w 0x2b43434779847e 0x1aac1d383c10d4e 0x1a4c0fa8779043e 0x134415e827f0526) (w 0x1a5c2b9807f00fa 0x168435d85ed0d16 0x10040aa85110b7a 0x1aec3e986b30262))) (q (q (w 0x16ec20944d18b42 0x13413d820c8ef3 0x1a2c09c868f009e 0x134420081310bda) (w 0x14442de85a10d76 0x105a026c6b302aa 0x105a0aac5130b6a 0x14642c544d18b62)) (q (w 0x146620084168a27 0x17ac28885b3082d 0x59c21945118992 0x16863d084168b17) (w 0x11cc20f45b38802 0x1e1e0eb849c8bdb 0xe323c6c80f0b51 0x145c2f447a1815a)))) (q (q (q (w 0x20f60eb8176901f 0x20fe2d185ff0bb9 0x176c26048418a02 0x16bc2bc451b8a36) (w 0x99c12f45798b52 0xffc0a784209087 0x16fe2f785be908b 0x17722bac5ef0ae9)) (q (w 0x130421087df8fbe 0x5342104847829a 0x212e09c87ae9093 0x107a2f6c2df0bd9) (w 0x812426c475080e 0x1ff4300484f8272 0x214e04e80e690a3 0x1e8242ac4630d6d))) (q (q (w 0xecc26b485786e6 0x216e051821e90b3 0x107a42ec7a508a5 0xe2c2d385d90b82) (w 0xb9c1c745c185ce 0x14be297806090bf 0x134430c4590a31 0x13624486b70d66)) (q (w 0x175a359c2e71039 0xdcc41c45d78bb2 0x21963ce85a690c7 0x20722bdc58d0af5) (w 0xe7c3c0481d88e6 0x16662f7859890cf 0x135a434c4fb09ad 0x17bc2a1486b89e2))))))) (q (q (q (q (q (q (w 0x16d62f785b48a87 0x1eba436c1d70949 0xa41c2486f8262 0x20fc1c54871804a) (w 0x15b410248738982 0x14ae2fb852a90eb 0xb9c26087df083d 0x140441f87a08fbf)) (q (w 0xffc2008760907f 0x4e443a884a90ef 0x77424884b89097 0x204e01c881290eb) (w 0x140630385db0a01 0x13522edc5dd0981 0xa0410e45dd8886 0xdb243cc23903ea))) (q (q (w 0x9a439843318662 0x2ec114487b8e42 0x28243fc29110fb 0x2206108820d01e6) (w 0x89a441c4ed09a5 0x100c167488582c2 0x11b2443c4170836 0x174a235c46b00ae)) (q (w 0x11b624e84dd0fce 0x12e2444c3ff0841 0x11b2445c4ff06d6 0x116c3a4488d88c6) (w 0x22461b383f4911f 0x17f62ff85fd09b9 0x1292449c0ad0d91 0x6bc10e433b8676)))) (q (q (q (w 0x179c2c741b18362 0x12c29085648b1f 0xc2400141d983b2 0x148622d84dc8613) (w 0x149a2b2c5a50ba9 0x872293c04b0b5a 0x13aa2d2c1bb0372 0x14ac030489587c2)) (q (w 0x17f62fe85ea8a57 0x15aa2e3c5ff0b8d 0x104073456b8bde 0x17f62fe84c8912f) (w 0x17642e5489988b6 0x17661a3842a8b97 0xb1a44dc04101c9 0x9c0a242c78052))) (q (q (w 0x51601482dc804f 0x5b216dc02905b5 0xe40b7416d8072 0x48e03e812282df) (w 0x32a0f6c07f03d9 0xe40b540cb806e 0x32601b80c882d7 0x722063c037018d)) (q (w 0x1f409041c98076 0x11601a80448243 0x47a021c0350085 0x1fc0f4411f80fa) (w 0x7ae03f81ea83d3 0xdba012c0250141 0x2041b840a18102 0xdb6040836c85bb))))) (q (q (q (q (w 0xb62023c035008d 0xec18140298052 0xc0e01d830485b3 0xcc2182c03b1041) (w 0x1e41ae43318102 0xfe00d803e86bb 0xbb2167c021059d 0xc40a942ed8066)) (q (w 0x2ce01780b282a7 0x24a09ec01f0279 0x1d40884093803a 0x44e03a81128223) (w 0x20921b7c03b0f51 0xc43bf437188ea 0xe28480028eff 0x12a284c5250095))) (q (q (w 0x14a402545238a46 0x18629880608097 0x3fa044c5350111 0x16741a140ff8a92) (w 0x14962f084c08687 0x1302294c5df0981 0x179426045318bc6 0x14d62d785a88983)) (q (w 0x16022a3c58d0a8d 0x163407f45498b1a 0xd0e303834281ff 0x2222bfc5ff0afd) (w 0x17fc2ed40898bfe 0x14a62f785288b03 0x14e22aac5f70aa9 0x17e42a845398bf2)))) (q (q (q (w 0x14762f3851c8aa3 0x154a29dc5e70a75 0x179c00145538bce 0x16362e685908007) (w 0x14222c8c5cd0b25 0x16b403045098b9a 0x12e2c2804a80c3 0x5a01bc037002d)) (q (w 0x182400b406780ce 0xae01580168b0b 0x5a01ac035002d 0xec00b40398072) (w 0x18e03180168077 0x5a032c065002d 0x197c00b45938c96 0x16a632980168b3b))) (q (q (w 0x5a2d6c677002d 0x195c00b45af8c9e 0x176e33380168b9b 0x5a2efc67b002d) (w 0x19cc00b45e18d06 0x179632d80168bc7 0x5a2f3c663002d 0x19bc00b45ef8cd6)) (q (w 0x5e33f80168bef 0x1ba005c00b00dd 0x3c037400d801a 0x1cc016803e801f) (w 0x1160118044807f 0x11a021c0230085 0x642c240478046 0xae305802a8033)))))) (q (q (q (q (q (w 0x164a011c0230069 0x188c2ce40358c22 0x161630b85a880df 0x16ba2c9c6390b59) (w 0x186c2e6459d8c2a 0x16b631485da8b53 0x17822d7c63d0bbd 0x18d42f145cd8c8a)) (q (w 0x177e30f85e48bb7 0x17ba2f0c6270bcd 0x18c42fb45e38c5a 0x5e32080168bcb) (w 0x213a2f3c1370f5d 0x13622f7c1f1048a 0x17e61db85f78876 0x84410781a5004d))) (q (q (w 0x1eca303c0990bff 0xe2411046098272 0x10ca1c4c5810846 0x1372305c03b0072) (w 0x118c3048611903e 0x44303461584d6 0x185e06182288c0f 0x8e612882390d81)) (q (w 0x8e436c823b0d79 0x11e03d80468473 0xc6230dc7a30eb5 0x42c064461f85ae) (w 0x118c22e87668c47 0x18a620084148c4f 0x1142285c8770a15 0xd34164462d88ea)))) (q (q (q (w 0x594219434d86a2 0x18c622e870e82cb 0x18d612182410d79 0x18d436c82570d81) (w 0x18e605683908c6b 0x18f604f8279041d 0xa82320c7e90825 0xc7a322c28104d2)) (q (w 0x3a325c34906a2 0x872327c3e507ce 0x99c2f7465383ea 0x1b5c11b86d884cf) (w 0x90412686ea8bdf 0x93437745ef8bde 0x92436b46578dba 0xe3232bc65704a6))) (q (q (w 0xffc3a3465b86e6 0x135a331c5810cbf 0xeec26b46678786 0x19be075878e8cd7) (w 0x1602339c43509a9 0x3a43be46778802 0x8a233dc37b06f2 0xde42c0467f817e)) (q (w 0xe5a206c40d0d07 0x1ea61d187a3817e 0x1ece3568675032d 0xa3f4c657098d) (w 0x2c01c481f86f6 0x10043a94821801e 0x22762008768909f 0x5e6039807702f1))))) (q (q (q (q (w 0x227e0b383011041 0x141a268c51b09a1 0x10dc40b4507880a 0x228e20086fa9143) (w 0x1492452c33f0715 0xd1c25848a78f3a 0x6c26f80d29153 0x16ec26e401b803a)) (q (w 0x1a0226fc4630f5e 0x342e648ab8992 0x16160068584915b 0x2c007800d0b51) (w 0x11a426e45a98d1e 0x22c60b18226915f 0xb4018813902e9 0x22d60b484329167))) (q (q (w 0x22de05f83af01c9 0xe2a2fbc3c30bed 0xe7c1be48b986ea 0xb8617088b89177) (w 0x6ce0d981b902ed 0x22e6136846709b9 0x1e0245ec43509b1 0x91439a4781874a)) (q (w 0xea43d148bf849a 0x230e20385809183 0x2316019802f071d 0x231e03e808107f9) (w 0x128a464c13902f1 0x1492465c07900ee 0xf6c41045b78b6e 0x4e443048cd87be)))) (q (q (q (w 0xfda467c5b510c3 0x152430248d1823a 0x234e0d081ea8a93 0xae246ac4fd09ad) (w 0xda41fe48d7823a 0x236e165837c91b3 0x205246ec3510609 0x3c01b48df86ca)) (q (w 0x101c3c948e1801a 0x87c0db82208f27 0x9ce13988ae836f 0x1aac006800b0bb5) (w 0x16de2db8414915f 0x812471c105023d 0x15ac20b8205897a 0xa24295456b8b6a))) (q (q (w 0x174a472c21f036e 0x1052473c787101a 0x1f3c26348e991b6 0x16042b948eb8936) (w 0x23be1b9852891db 0x23c630085b50829 0x87a479c2c50605 0x1df247ac28111da)) (q (w 0x108a175c2e905d6 0x23de1c7886590ca 0x11be02a805308dd 0xa47cc09d041d) (w 0x5342048221015e 0x23f609d851891f7 0x17ea47fc39d0701 0x40409149018a36)))))))) (q (q (q (q (q (q (q (w 0x81a481c0e701c6 0x10143c846118c22 0x79c0c449058806 0x24261b98776920f) (w 0xe5a485c83509b9 0x101c423490d875a 0x21c42f1484788ea 0x160048007000a)) (q (w 0x12d2003c51b0bd1 0x160c13a400985ce 0x10043bb42758a12 0x21c62bd82208b07) (w 0x87a487c45d0bf9 0x5ac21940a98152 0x201e27d88069223 0x32a489c43d09b1))) (q (q (w 0x200415149158202 0x2c410f48018992 0x245e0f782310512 0xe0a48cc4390859) (w 0x7d4037491b8746 0x247e2bc838e923b 0x5b22c3c7e70b0d 0xa4c4424921838a)) (q (w 0x249627784d69247 0x28c3e249278766 0xc2e18584a48f8b 0xaf2494c1010579) (w 0x7c4037492b837a 0x24be062822e925b 0x3fe074828501fd 0x2162498c4391031)))) (q (q (q (w 0x314114485989fa 0x24d605680d09267 0x4dc49bc1330f1d 0x24ee23984329273) (w 0x2ac1c680fb01a1 0x1ebc2f3893681a3 0xe3c19e838c81f7 0x179e11e87fc867b)) (q (w 0x1004003c0070989 0x16600280588ffb 0x182a440c0051101 0x1401d460b800a) (w 0xe600280388077 0xda033c00500cd 0x140314037800a 0x196002806480c7))) (q (q (w 0x227a410c0051041 0x14470489f800a 0x1600288cc91c3 0x1bea0eac1d5032d) (w 0x2c2ce48cd88ea 0x1676343800d001e 0x106a102c4110409 0xff2208c021003e)) (q (w 0x11c249bc36b09fe 0x3c2ef44718872 0x24f6349800d0016 0x24fe27d81e5056d) (w 0x24fc15c811500b1 0x57c216411589f6 0xec41f9493f8872 0xde440f494186d6))))) (q (q (q (q (w 0x250e1d0837c903f 0x248611589210451 0xcae09c832b04cd 0xc824a2c1e70965) (w 0x822479c31f11e6 0xe02104c419097a 0x22c0654947813a 0x5d2072c0e701ca)) (q (w 0x15cc3cc49499272 0x8cc425494b8b02 0x253622e84169097 0x22020ccc1990541) (w 0x16824a7c2110116 0xd0424d495188b2 0x9a426e43398672 0x22961a088a492a7))) (q (q (w 0x119e13884670bf9 0x8a24aac4f70d35 0x13421949578146 0x7560e881d4809b) (w 0x1e841c6862f0d25 0x1a2c01e89488c5f 0x12e42198471028e 0xb7c12a8489096e)) (q (w 0xb8434d80a70d5e 0x18bc1c688390716 0x17c42f4855f0a2e 0x13c3078051098a) (w 0xf54324807f00e2 0xec434f83b50d0e 0x1f41fc83b30d76 0xe7435383730102)))) (q (q (q (w 0x20f2027c6a3118e 0x51c0b0868b007a 0x17ac406804c80a3 0xec434f88390d5e) (w 0x17a428b838b05be 0xf541d986bb098a 0x1f41fc86a706e6 0x1a8c463839d0102)) (q (w 0x1443f0869a809b 0x1340b0868b04ae 0x20e434980a30d5e 0x157c28b87a1071a) (w 0x1adc26285f10bd2 0xfe41ea8373009e 0xed4343808100fa 0xecc35d83b10d3e))) (q (q (w 0x1a8c463839d0d4e 0x214a027c955009b 0x924343868f076a 0x1a8c03e807b04aa) (w 0x1c61e5845080a3 0x215203dc4ef0099 0x1442fe804d09e6 0x1a5c134807b0d76)) (q (w 0x4bc013404d809e 0x146098820c809f 0x104c20b807b84ca 0x22f203ec45d0802) (w 0x1224401407f8776 0xb8620089508103 0x89a238c4590939 0xa4c113460f84fe)))))) (q (q (q (q (q (w 0x105a324c1470c5f 0x882093c405024e 0x4bc440468783de 0x134355468b8022) (w 0xee404e8896809b 0x189614086248d1f 0x242a349c159044d 0xffc474469784ca)) (q (w 0x1a7e278866a8d37 0x13722e1c8710b85 0x27410846a384d6 0x184613586108d4f) (w 0x22044a780111241 0x1abe0fa88c28d57 0x208235bc1f50441 0x13440946bb801a))) (q (q (w 0x3c006860a9007 0x20a4305c04d0016 0x2c00785e09027 0x164a2f0c04d001a) (w 0x134006800b001e 0x2086246893e8b27 0xbaa31bc6370f65 0x7c49c42eb8066)) (q (w 0x20a622f88fc8f67 0x215601c8037045d 0xe5a35dc04d0d75 0x71c35d48bd818a) (w 0x23f60208188918f 0xb6a49cc1090391 0xb6e18e831f065e 0x574113493f8606)))) (q (q (q (w 0x229e453884c9293 0xb724a8c0bd072d 0x1be216ec3450652 0x1052466c6fd119a) (w 0x2c470495587fe 0x118c39148e1809a 0x256e23186fc92b3 0x257637681f50dd5)) (q (w 0x6124afc1690859 0xa542d4496182b6 0x4741fd4963852e 0x5340a7813c92cb) (w 0x25a63f3863e92cf 0x1ff2428c85112a5 0x7d433b496b83ea 0x25be12186ea92db))) (q (q (w 0x47a4b8c2f50729 0x4c064497381de 0x25de061822e92eb 0x31a29cc5390a7d) (w 0x25ee1cb89798116 0x8ac21889390859 0x3c2c24939809a 0xeb40634585809a)) (q (w 0x254a1d6c3950736 0x193c2e645878b0e 0x1341f383e5001a 0xf9c1f2800a8b9b) (w 0x22b22e6c04d0b9a 0x2532456c04d001e 0x3c447c494d8802 0x10ac17b880292fb))))) (q (q (q (q (w 0x10ba4bfc4890102 0x13402c442f85ee 0x72602681c880b3 0x10a022c04d0089) (w 0x1341b74043809a 0x193e026864e86df 0x2a007c04d001d 0x134006400b809a)) (q (w 0x227e026889e801b 0x452002c04d0009 0x6740cc404d809a 0x6661738872822b) (w 0x1004209845d10b9 0x99c1ff87f0833b 0x1fc609f820c84cf 0x7ec0fe826d0f1d))) (q (q (w 0x89a130c26304c2 0x18223c7c29902d2 0xfca2b6c8610ada 0x1cc2439c3fd11c6) (w 0x1c0a471c6d104aa 0x1b024c0c2550486 0x26064c086c5047a 0x260e22383b709b1)) (q (w 0x135426b83c30899 0x9e413b8058930b 0x26260de81ea930f 0x262e249849511c1) (w 0x1f6a4c6c19f03d5 0x34a3edc257007a 0x95c01e84cf1016 0x9402980269017)))) (q (q (q (w 0x67c0f640539102 0x4820cfc187030a 0x123c46341ed84f2 0x5a444f839a84f3) (w 0x1aec24988949103 0xc04305489582d2 0x342f2489f8736 0x47a2f2c00f0016)) (q (w 0x2c01d411f81e2 0x11b24c7c2ff0602 0x13d4275499183ae 0x10a41cd49938912) (w 0x148a214c3e7018a 0x68c0f449958aa6 0x8aa0d1c4b90962 0xa44401828f11c2))) (q (q (w 0x10e449c88848523 0xf6c050499782c2 0xbfc219499987fa 0x267614d892e9337) (w 0x25dc4c5899b006d 0x262a4bbc99d045e 0xbfc01d498b818a 0x2466244891885ff)) (q (w 0x602217c493085d 0x263c219499b83b6 0x26744bb829909ce 0x26760ae822c931f) (w 0xa6c007464f8c9e 0xe7c4b8499f8532 0x268e13585209343 0x1a8c2a4c54904bd))))))) (q (q (q (q (q (q (w 0xe4c0b249a584d6 0x182c0b4822f12ee 0xf9c1f284e909ca 0x8bc214888082cb) (w 0x239a0b4c4eb1316 0x25e2214c86108b2 0xf9447044e581b2 0x13a643387b907ce)) (q (w 0x5aa163c2c70635 0x27448d431b838a 0x239e0a182149103 0x25824bbc3a3128d) (w 0xca41644961827e 0x26a614782bc934f 0x101c45349ab83b6 0x236627f88d8914f))) (q (q (w 0x26b60a584810841 0x26be145828d0ef5 0x9f24d8c4ff12c9 0x209a4d9c05500ae) (w 0x140c3a94827886a 0xb9c39f45038eaa 0x261c10649b58ec6 0x26e62038420936f)) (q (w 0x26ee14d82990019 0x131a4dec4ff096d 0xb1401449bf9302 0x15c13d40298626) (w 0xcbc0a242c580aa 0x189c26e4313862a 0x1db63b68770862b 0x1db438982310e69)))) (q (q (q (w 0x1dc621e89108edb 0x238406182fb0075 0x1bfa488c397072a 0x1c943b4876b1346) (w 0x27061ce89109347 0x210a4e1c06d0539 0x6c309484383e2 0x184e0f889a48037)) (q (w 0x83a2d9c45d0b65 0x9a437749a5930e 0x23403149c584d6 0x211a083c109020e) (w 0x13dc4b249c783ea 0x1c6c05686c292cb 0x1e6e3cd84c69393 0x6ae0e181bf0355))) (q (q (w 0x18a20dfc1df096d 0x38a0e1c70f0c62 0x181e0738607122a 0x238248ac8e10451) (w 0x8a4113803702c6 0x20b6416895c82c7 0x1b024aec1430419 0xda4e5c237049e)) (q (w 0x7d42c049cd8116 0x27460fa8712939f 0x1c324cac9950279 0x1c524e9c7051072) (w 0x26d425a49d584de 0x1b3a4dac6d30e22 0x1ce24ebc7510f42 0xaea4ecc7590fea))))) (q (q (q (q (w 0xed44a349db87e2 0x27144ea86ec93bb 0x21e60a6887893ab 0xc52285c7790a15) (w 0x117439847798fce 0x27864e9870893bf 0x14824f1c26f0a41 0x6fa42ec45b10ba)) (q (w 0x12da0dfc49109ea 0x1c1a1a4c34906aa 0x117439049e58482 0x27a60ef82ba93cf) (w 0x1c1a4f5c4070845 0x26e24f6c6e1029a 0x21fc48a49ef829a 0x1cd413786fe93e3))) (q (q (w 0xe1404e83c693e7 0xea44d849f586fa 0x22b600588ac9363 0x27de1f982b107e9) (w 0x13aa426c2df1099 0x123c25b49f9891e 0x27f61ae830e93f7 0x27fe12682570d7d)) (q (w 0x280613581f104b9 0x27f6287859f13f9 0x280e37982370e0d 0x2642502c0b7006d) (w 0x2641c2499184d2 0x282609c894c940f 0x282e40687e700f9 0x283601980310845)))) (q (q (q (w 0xbc4148861702c5 0xcdc20f416385ea 0x16160058584866f 0x283e03a80770549) (w 0x284627f81190fad 0x9ca509c11d057d 0xada139c8290b76 0x16ee0f384ff130e)) (q (w 0x1cc35282e7061d 0x7c437b4a1580f2 0x185c42a4a178e3a 0x50c0c046178d26) (w 0x96008802490ab 0x146a457c00f115d 0xee44a34a1983e2 0x287614789489437))) (q (q (w 0x287e07780f1041d 0x266a510c2490d7d 0x257402c415782ae 0x1cbc12486f892bb) (w 0x6940d081809337 0x44607b81109447 0x11f444481af0939 0x13720d7c79d0bae)) (q (w 0x254c3944889938a 0x1c743ad845d138b 0x108c10d851a944b 0x1ab450a869c8437) (w 0x5340fa8388942b 0x17c43ce85eb0482 0x212a1c4c5e90f12 0x1c1a425c1f504d6)))))) (q (q (q (q (q (w 0x27b638c89ed0ca6 0x1244513c29509d5 0x1c8c4a987329453 0x28b60f082b49457) (w 0x18b243ec87d1229 0x1a424b462d880e 0xb240334a2f80d6 0x270a1a7c353069e)) (q (w 0xb8439949c380d6 0x1c3c43c86e69463 0x2232519c7610e62 0x15220e8c1d108fa) (w 0x7d413489530502 0xa5414b88ac8a93 0x28de0f888a6946b 0x1bfa2e1c1f50b85))) (q (q (w 0x4c0634a398466 0x253251ec1091477 0x29063558a3f8262 0x181e04e83bb0c0d) (w 0x1ca2521c1f50e09 0x17fa522c6e11322 0x5b41134a47939a 0x7160e2816e9493)) (q (w 0x1c9c29782851401 0xb9c19f81930d3a 0x54c21184210f26 0xc18485630aae) (w 0x4ec294837506ee 0x283437b81f1026a 0x6bc2be84110ff2 0x180c2fd85b50b7e)))) (q (q (q (w 0xffc0b888890c02 0x223c522419388c6 0x8cc12586c0867f 0x155e22c86fa8467) (w 0x153a2b1c9010f09 0x24022a7c1f50476 0x224c3a1488f880e 0x81c50c85669127)) (q (w 0x283606d89209403 0x1ca4364854f0e0d 0x275c3864a458e86 0x292e43b858093af) (w 0x54624081511371 0x1db2526c47b0ef5 0x13d4514476d83fe 0x23061ee88c09453))) (q (q (w 0x184242ac1e110a9 0x10dc4bf461183e2 0x26b620389ac92ff 0x3ea443c411110d) (w 0x12544af40fb8822 0x21f64a4887c949f 0x1eba205c40b11f5 0x1492232c4650276)) (q (w 0xf0c44148fb8b96 0x111c26a48838882 0x294e23a874894a3 0x2c007800d0b59) (w 0x29561e188068b5b 0xcc625c83310965 0x15e63d085790a9d 0x14320ccc1f50331))))) (q (q (q (q (w 0x6f40b74a578b7a 0x66252cc189030a 0x24ac48a419987fe 0x2354148822707da) (w 0x11ec29744fd89fa 0xddc1758003083e 0x7bc48b852906ea 0x1fea46ac5bf0aea)) (q (w 0x13b42ee43c38786 0xadc07881208ff7 0xe41154915857a 0xccc0a24039806e) (w 0x8c6118883a828b 0x1b9241dc45d0df5 0x1c74396870b10f2 0x245e0ae818690f3))) (q (q (w 0x13ec2ee41dd83ba 0xec01b839a9257 0x19e435881968077 0xa3c48a463b8c76) (w 0xd4c21846b183be 0x231c2154915885a 0x7242164a5b8862 0x134a0e4ca5b1006)) (q (w 0x10b21f7c3eb07de 0x10aa0e0c1c1037a 0x17fa1aac35106aa 0x3bc1c0405380a6) (w 0x67a091c12309a7 0x13b43394a5d82c2 0x298622e876894bf 0x6224cec2991339)))) (q (q (q (w 0x23420c4c1e30286 0x1acc38d48d1876a 0x148437e4a638e2e 0xbcc1644a658df6) (w 0x11443d2831494cf 0x272c4b786be8f4b 0x1db43b786fe92df 0x77602081dc9397)) (q (w 0x1a12217c161085d 0xdc43a34a6981aa 0x29ae3a1874b0e6e 0x1b52536c401107d) (w 0x28643774a6f907e 0x3c413e4a718e2a 0xadc15e89870352 0xb1e16e82c681e3))) (q (q (w 0x1cb216ec1f51495 0x29ce38e870b0502 0x14ac3c880af0679 0x267c0058038867b) (w 0x2bc0db40398536 0x148c28f8003067a 0x21e643c8758867b 0x2462486c0bd1219)) (q (w 0x14d41c7491982b6 0x224c48f8a44933f 0x224e3a187190e0e 0x247e3cc840111d9) (w 0x17aa522c1170579 0x11c23bcc4c70ef2 0x7560ea852b08f2 0x3c005800d0b5d))))))))) (q (q (q (q (q (q (q (q (w 0x16be1ac886c88e3 0x8ec36a486d8bae 0xcfe19f874a94eb 0x3e607c80f7043d) (w 0x184639286110dfd 0x29de38086a30dd5 0x27c1dd897d01cd 0x160440f852281cf)) (q (w 0x1f9c20084130402 0x20344a681351052 0xc0c00980ca8403 0x4fc0ac81848607) (w 0x20a601b80cb030b 0x5bc03680690605 0x261c47380588607 0xc7408d832f11cf))) (q (q (w 0x25f60208897063e 0x76c0c388030569 0x5ba53cc06d00d2 0x29e40c382b5044a) (w 0xee41df8744856b 0x1f5e27a87d694f3 0x57e0af81db030d 0x28b64c38a2d00b1)) (q (w 0x26c18f831d065e 0x45c031889705e6 0x258453c80b50212 0x32a05ac43f0082) (w 0x2541a58819102e 0x238417b897d063e 0x10421f815f016a 0x78415a40b594f2)))) (q (q (q (w 0x2734168898700b2 0x20a417a82da856b 0x5409f87f3001a 0x32c0ed891685b7) (w 0xc7417782f111c2 0x36416d89cd056a 0x10404e80950136 0xea04ac0b514f2)) (q (w 0xc0c05c82f10726 0x23f40c3813f02ba 0x25f405a804103b6 0xaac27540cb94f2) (w 0x2dc0b781870566 0xbbc1a988290022 0x32c47082f50c96 0x10404a889712fa))) (q (q (w 0x1d1204ac0b514f2 0x50c02c83670d1e 0x2f447980bb14b2 0x10405a809b00d6) (w 0x25453c8117112e 0x2dc00a893e816f 0x1ac05e81170d1e 0x2d453c8041012a)) (q (w 0x42c4488744812b 0x225c04d8109145a 0x1d1205bca79022e 0x2dc07280cb823a) (w 0x2de50d8a790082 0x286c53c80cb112d 0x45e50d87448197 0x259414983e110f9))))) (q (q (q (q (w 0xace53c80b7022e 0xd9c470828f1459 0x36408b82b306c6 0x2dc05d80cb0136) (w 0x23841f283ac816f 0xb444e6813f02ae 0x10444b809b145a 0x2fc05e80b914f2)) (q (w 0x2dc50d80950052 0x45e3b980368197 0xb440b7885500b1 0x45e0368117002a) (w 0xb4401b813f02ad 0x46c08b88e111ce 0x2d402080cb01b2 0x2dc05e80bf0172))) (q (q (w 0xc641af89b68197 0x4fc0ab88e105ea 0x3645164117806e 0x46c473428f8136) (w 0xa3e53c828f112e 0x1dac3b287930ed1 0xc644d3828e8567 0x104065811705e2)) (q (w 0x2dc05e80b914f2 0xca41a283268197 0x225a147c3130592 0x5ba04dc09b0236) (w 0x1640a188550356 0xa3c18c82d1130e 0x254020801505e2 0x2dc05f8a1b016a)))) (q (q (q (w 0xe5204dca790136 0x55c47080b587ca 0xdc08b813f0052 0x1114020846b0136) (w 0x2dc50d80bd0172 0xa60658a79012a 0x38c04e882b0e89 0xa653c80290082)) (q (w 0x206a04ac2a9041d 0xfa204dc4c50fa2 0x103c2c040b78216 0x2f6271864e8173) (w 0x32e17182e50ef9 0x38e09c84630ad5 0x20ba08bc3dd07e5 0x2724111411b8382))) (q (q (w 0xdcc3a141398ca6 0x10d427c84d482af 0x88e2a7871c8357 0x4e52380130c45) (w 0x14e2ff808b00a5 0x1cb438582230d99 0xa3e09780528447 0x97215ac2270452)) (q (w 0x15c0f442d1831a 0x11fc22841e986da 0x161c32242db8646 0x8a40b3805285c7) (w 0x42c52d42e5844e 0x7a40d142ef8726 0xcbc1fc41e98662 0x42c3d580c885e3)))))) (q (q (q (q (q (w 0xc0e1b3861e85eb 0x11c2189c3b7100d 0x117423843198802 0xc7e3e385de863b) (w 0x99a194c925115d 0xecc2f1426783e2 0xca4006800f0016 0x11144454329915e)) (q (w 0x8c0c3434583ce 0x1aec006800f0016 0x8dc3bb418783ce 0x1aec3e3893d125a) (w 0xca4456837311c2 0x3c006800b07fe 0xd7e0c384390b26 0x474509820b01c1))) (q (q (w 0x90c3c684b481c3 0x16a40c080e10b3a 0x16b42c982e706be 0x79c0c384450872) (w 0x3c006800b0046 0x24f427b8329115a 0xdcc47086bb0f8e 0x7dc0cd89948047)) (q (w 0x11c418a87fd05c2 0x1f9c0b880350032 0x3c00b84c50bd6 0xca4456800d0016) (w 0x1aec3e3893d03fe 0x1602070c37311c2 0x8dc26585eb0632 0x8c07085a9125a)))) (q (q (q (w 0x1aec3e3893d06e6 0x3c006800b11c2 0xea011c329115a 0x2c01185e507ba) (w 0x2472011c00f001a 0xee007800d0016 0x1ba011c023115d 0x17ac3f3831d12a6)) (q (w 0x178419488ad098a 0x34007800b0046 0x386120831e8047 0x1eec1c4840b0a5d) (w 0xa2c14681f50a2e 0x17a43c4814d0ca6 0x1f6445741878482 0xac47081870bca))) (q (q (w 0x8c2c280350032 0x1bc19488ad098a 0x1be007800b001a 0x1bc2ef8039044d) (w 0x3c006800b0d76 0x3c006800b0bc6 0x94c07085e08073 0x3c00686bb0016)) (q (w 0x161419488ad11c2 0xf44fe406f8046 0x164c244860a81c3 0x11dc0ea41878072) (w 0x24f20eac4590f0e 0x7542f087e10076 0x23c04e859d01a2 0x1f642c085e50426))))) (q (q (q (q (w 0x147c29185e3103e 0x4cc2ed841304ca 0x105c2d48131026e 0x175c28b880910c2) (w 0x17a42f9880d0fce 0x116426585eb0be2 0x6401588e10802 0x161419488ad006a)) (q (w 0x5c238806f0046 0x34005800f030e 0x36199837c8017 0x2a007ca530e95) (w 0x1a1c32c40178536 0x2a00cc02f0062 0x8e14c829b085e 0x1dbc4c089470e51))) (q (q (w 0x28fc35387288057 0x1cac1b9851b0b62 0xea401540358e62 0x7d439680351302) (w 0x1c0c39884010e2a 0x5aa015c9810ede 0xdac08b4035825e 0x34601587d48077)) (q (w 0xdcc38a896d0e61 0x13aa068c0d10e06 0xe741ee83950bda 0xf74275416b89e6) (w 0x404272418789e6 0x13cc3ec83dd07ee 0x11743cd41d5873a 0xdf4165802b0802)))) (q (q (q (w 0x1cac394872d073a 0x1dea015c73101a2 0xd6c0d889af0152 0x2a60fa849b093a) (w 0xe0416b809f00b1 0x7d438440d186fa 0xdac1e2428b8e36 0x2a16bc3f907ee)) (q (w 0x226a170c48d0916 0xe1218cc11d077e 0x2a18ec9a50666 0x2572032c06700ca) (w 0xf1a033c63d130e 0x2c2358a5f1422 0x11417e82ff02be 0xcb453382c906fa))) (q (q (w 0x26447c80670666 0x57e106813f041e 0x11aa031c06300c9 0x4fc031815f0872) (w 0x196107820d0132 0x1142358439120d 0x299c18e809d0416 0x19c199832d00c6)) (q (w 0x79c0c1406580ca 0x56c09f846b0872 0x19c1998a0700ca 0x1c4412186d280cb) (w 0x57e1aa8a5a82b7 0xe02013c1a7004d 0x4041fa42c9813e 0xe64177839485fb))))))) (q (q (q (q (q (q (w 0x47a17fc39507b6 0xa5401c411f8552 0x10243414039852e 0x48650f81208553) (w 0x248403481091491 0xc7e1f3800a863b 0xca60fa88ed0ca5 0xcb623d83370935)) (q (w 0x35406b80830125 0xcde4cf85308667 0xd561a8810b0015 0xd6e1f083e30015) (w 0xd7e08e83bf07f9 0xfe21b1c1df1351 0x21fc005836507c2 0x1af41b6c11d06c6))) (q (q (w 0x6844c482268713 0xaf40d0c2b90526 0x1af408e83890526 0x195c2f7824f09ee) (w 0x117437343898dae 0xe261c486e48727 0x77c1ccc2950579 0xbd4013894e875b)) (q (w 0xf741f883ed037e 0x1f8451483631162 0x12b41fc40278526 0x123c4638119057a) (w 0x89c013835b09d6 0x1a435840278526 0x47427f82be85eb 0x5560aa85d4878b)))) (q (q (q (w 0xda1e3c65f107d 0xa5c15d40378182 0x23604680628183 0x1c221f3c37314d9) (w 0xa0419443f586e6 0x1026008816c8653 0x188a205c0c9038e 0x102611482270812)) (q (w 0x103e17388651071 0x65a217c1f10a61 0x26641fb41978646 0x26ec180858a8647) (w 0xb641a383f288e3 0x4641ef83f688f7 0x9bc07186008937 0x244a071c2450f0a))) (q (q (w 0xab444244ad8776 0xeec26c42ad9062 0x161604e890289cb 0x1d721d7c3af128d) (w 0x1eb43ae458789de 0xebc30345878b0e 0x230c52b43af808e 0xdcc3fe4593880e)) (q (w 0x8340bd898c8b3b 0x16a611382b7037a 0x231c1a7808b0421 0x5ec27582f1145e) (w 0x26241ad88850d26 0x89c3f082af037a 0x22e2d4898704ee 0xe5c1cd83a505b1))))) (q (q (q (q (w 0x1b342bc874e837b 0xabe38e870b0e5a 0x1b1436e823f0e05 0x2b436342398472) (w 0x275c4e9838d1072 0xbc62c386d285b3 0x3be47f80ef0645 0xcfa191c45b1321)) (q (w 0xd3e3a38719001e 0x31a064c0110191 0x25c03140118022 0x30e0618062812f) (w 0xb6a031c09900c5 0x10742854099880e 0xb6e1ff832c818f 0x103a16cc38705b1))) (q (q (w 0xf2c316432d87fe 0xd1c1ed8394872f 0x26bc16840a18142 0x7d400183090a5e) (w 0xd7e27b835e85a3 0xada285c39d07ed 0x4040f645798526 0xa4c3f085790fee)) (q (w 0xe520f6c1e709ea 0x111443a458787ba 0x16b608e82bc8b53 0x27f22edc9270e39) (w 0x168c1c787bb0156 0x177e17383730b2e 0x177a2edc5db0e31 0xcbc05045df935a)))) (q (q (q (w 0x8ac08480c88143 0x94441e45e1844e 0x17960b385e08bc7 0x89c115810912e9) (w 0x16415882c48bdb 0x11c0d280e710a6 0xeec33586a711f2 0x1ed20d2c5f9095a)) (q (w 0x10d43de42b18766 0x47427f87f68c0f 0x187e095813c8c17 0x302311c1bf06b5) (w 0xc041ca40c18232 0x13dc41b462d873a 0x12242ec84b08c7b 0x9042c145d989ea))) (q (q (w 0xd6c275464583ea 0x193e22e86d08c97 0x23da32fc393047e 0x14a341c2e706e6) (w 0x504090892110b2 0x9dc0f289b7057e 0x13427d8a5f00ae 0x1cf2026c05704ee)) (q (w 0xe843b087530d06 0x13402786ab08ba 0x89c11481470146 0x19cc22088770526) (w 0x189c27d84d510d2 0x92c41d825714c2 0x197c318864f0726 0xe4c327825113be)))))) (q (q (q (q (q (w 0x39c27c8902809b 0x1d2404e83bb0cd6 0x298441d8883008e 0x11743988253048a) (w 0x4861c9804d0c4e 0x1cf20a0c04f0429 0x11743a4421588ba 0x298427d866b057f)) (q (w 0x189c1c9883b049a 0x17fa32fc04d0242 0x20cc3174673941a 0x21a433987e101b6) (w 0xebc15f40db94be 0x1343138a5501b6 0x1d4a06dc65f0242 0xefc49b43af88ba))) (q (q (w 0x3640f281408ce7 0x8420a0c2b9056e 0x1d6a06cc7e101b2 0x1a9c3a2468388ba) (w 0xd8c037848f0c96 0x50413b804f01b2 0x13d414987e1044e 0x48432f887f0c4e)) (q (w 0x36c53082410c62 0x18ea026c04d0726 0x1f72037c45d08d2 0x7dc05c40d9817e) (w 0x2c0ef84b28173 0xa5c4c940db85c2 0x5063de81e88243 0x27ea0f4c45d0ec1)))) (q (q (q (w 0x123c313436389ea 0x1a1e24486268cbf 0x115c34384f30961 0x1a0c313836b086e) (w 0x734037468f842a 0x270415f41cd8542 0x31421988b5000a 0x1634386830b16)) (q (w 0x1a0c00283dd0735 0x5e14c8016800b 0x732002c0050602 0x17d428989df09b6) (w 0x140c38682839b 0x1a0a002c6870c4e 0x1a1c31384eb09e6 0x145c4ab838c8543))) (q (q (w 0x24c402684cb0bd2 0xf541b986870c4e 0x141d78a610542 0x70449881408b17) (w 0x12c4259835107de 0x162c21a84ed104e 0xc1c31384570542 0x209a0a0c6870d1e)) (q (w 0x70621a84ed1152 0x136c1c680f71001 0x13428b81cd07b2 0x131449885e90726) (w 0xebc19a827f06e6 0x2c0e08a61000a 0x189c34382990536 0x50414989df08ae))))) (q (q (q (q (w 0x16042b48204800b 0x132c41d882d0bd6 0xaec1b98265130e 0x61c1f88369075e) (w 0x13d44c981bf0d06 0x10e4026800508ae 0xa5431381df091a 0x15fc26d825e81ef)) (q (w 0x131c07481f50bd6 0x3a64f3827f0c62 0xa5c00583350c75 0x3a4329814908d2) (w 0x1431889e708ba 0x3dc26385e90f12 0x189c21c8393009a 0xf544c940e984fe))) (q (q (w 0x13d432586828283 0x3a431380f70912 0x13d42ec80da81d3 0x36e074862708ae) (w 0x1a0c074c3e30241 0x131a06dc0db0c4e 0x1f641d740f7809a 0xafc0518111015a)) (q (w 0x1e2426d86250546 0x1e542a584c70bd2 0x8f42a28a0f022a 0x4464ef868313ce) (w 0x18c408885e70b11 0xa0406d89df000a 0x18c406d89df13ce 0x297c53040db800a)))) (q (q (q (w 0x9e206dc62701b6 0x18f432582270232 0x4460f38293143a 0x12ca08ac36506c5) (w 0x6fc248836b089e 0xd6c0ef82950fee 0x13fc26180db08ae 0x13fc468811d0c4e)) (q (w 0x7a2090c2bf0c4e 0x4641fc414981b6 0x250415f41c18016 0x7a631384ff039b) (w 0x2c06287f5075d 0x13ac32f822f08e6 0x51c0a686310526 0xe4c026803d02ee))) (q (q (w 0x36c43b81cb03ce 0x157c3138a2909fe 0x85426285f10f3a 0x5240f481210c9e) (w 0xafc28583ae8243 0x46427584730fea 0x48408a800b0072 0x85426285f10f3a)) (q (w 0x21dc22b8a2903d2 0x189c27f814901b6 0xf7443183ae8243 0x17a428b83d50292) (w 0x7a60908215098a 0x4840f4836b0c45 0xc7a090c62708ae 0x48434141e987ca)))))))) (q (q (q (q (q (q (q (w 0x4844938a608243 0x8be1d0886a840b 0x81615f82050d05 0x19aa13cc3a110d1) (w 0x13b433542a189f6 0x135c1d982be8547 0xaee341862709f2 0x1e8c44088dd0ee9)) (q (w 0x954124864f1076 0xc1c10289df01b6 0xd0a18fc2bb14c2 0x1bc16f835908e6) (w 0xa141ca83f3030e 0xf74279827f0506 0xf341e7868304be 0x17a42bf89e70792))) (q (q (w 0x189c18f84c70bd6 0xaec530820513be 0x97e15f84db097e 0xafc34181d50701) (w 0xeba0eac62704be 0x6e420f425f86e6 0xe7434141b98846 0x75612f81d5057e)) (q (w 0x13342f582dd13cd 0x277c32788c10c62 0x36c15d8a61040a 0x25ca12fc68303aa) (w 0x1f641c083f7018a 0x7d431882bf073a 0x189c279820513ce 0x97c066800707ba)))) (q (q (q (w 0x36c15d8a6110ee 0x1ba12fc68303aa 0x1efc0dc883907b2 0x17c42f4879d0a2e) (w 0x97c1d784c505ce 0xaec530814910ee 0x22f206dc1d501b6 0xf6c4d041d587be)) (q (w 0x21d41ad81cc84bf 0x854222836b09e6 0x736341862701b6 0x7a44d0890d0015) (w 0xa9c0e584b68507 0xff41ad810d0922 0x251c41d826f07e6 0x115c341836b09e6))) (q (q (w 0x13406d82150c4e 0x73407b85f50a26 0xafc1dc820513be 0xa1606d82150c9e) (w 0xdcc1ec80ab0719 0x6b43dd806f054f 0xfcc08b835b075e 0x1a0c1b584f30762)) (q (w 0x36c10a81490c4e 0x73407b85e90a2e 0x2982037c2bf050a 0x1c2a06dc06f0576) (w 0x16f42ef40f7924e 0x12ac4944149807a 0x10240b684eb0192 0xbd414987e1044e))))) (q (q (q (q (w 0xe84064c43509f6 0x21643de88691256 0x20620e6c0f70546 0x5341944215887a) (w 0xaee1d98742850b 0x11cc4dc42bf874e 0x1e7416c83d509d6 0x7d429885250a6a)) (q (w 0x176c0ab8707029a 0x1b7a18fc407083a 0x11cc26a84430fbe 0x14d416c83d509d6) (w 0x1b62194c41d0a62 0xca42ed81f50ff6 0xc7e2038157063e 0x1b8215ac2b50d55))) (q (q (w 0x2822194c3b30ff6 0xcd62038a190b62 0x55c19a82b50de5 0xc7c19481710bb6) (w 0xe9c1d983c1077a 0xad620e82bf09de 0x13ac21a83eb0235 0xc7e27784890c96)) (q (w 0xad418f83b30e8d 0xecc3a583b30e92 0x13ac27e834e856b 0xc740b6806d038e) (w 0x8a44a7817d025e 0xf04277822709aa 0x107415a84990766 0xdc452188c2838f)))) (q (q (q (w 0x168c2d3879d0e92 0xc7e0fa8706863b 0x2438743299186 0x1cda004c73d0da2) (w 0x2419485bd06e2 0xef41e081c7063a 0xafc1d383b302ae 0x192a0e3c2b50bb6)) (q (w 0x1e3c11384d5084e 0x253c0be828e863b 0x5f611384d50452 0xae415e827703d5) (w 0x2c19f81eb8232 0xecc23984950926 0x1fac15a84990bb6 0x1e84383428f89de))) (q (q (w 0x5f414784eb07aa 0xf041d38157057e 0x71c3a384ef0766 0xecc1e086c90766) (w 0x7d4172870682fb 0x55c3f584010b02 0x13bc1e08749074e 0xecc2ed817d0b46)) (q (w 0x5f60e383b30e8e 0x1bca0e3c4ef0639 0x1baa147c6e10ada 0x8ce11986bf047e) (w 0x1fac3a4828f0dc2 0xecc1e084ef038e 0x71e0be82b50bb6 0xb9c3a48a370de5)))))) (q (q (q (q (q (w 0x5f40e387470e6e 0x55c1de85db056a 0x5f615f83a70766 0x1d520e3ca6b0e91) (w 0xffc420428f936a 0xa3e3b18711051e 0xe9c1d98157139d 0xecc38385a30bb6)) (q (w 0xdc400442b587fe 0xa3c15a85bd0e6e 0xecc1e083bd02ae 0x7d42c085db074e) (w 0x55c2ed83ff0e0e 0xecc3a383a70766 0x164c25a803e851f 0x147438382e703ea))) (q (q (w 0x1efc07e852f13fa 0xb9c1c781b9142a 0xfe46282d907fe 0x1e64495823f0dbd) (w 0x1c142a781f50e4e 0x16f4004803f0d8e 0x55c2b985970b46 0x55c16e40098932)) (q (w 0x176c14787470012 0xf041de817d04fe 0xecc38383a70766 0xfe3f389c48013) (w 0x71a07ec6270bb6 0x3f63fd80fd0b7a 0x29020e3c44d09a9 0x52419a86f3101a)))) (q (q (q (w 0x1cdc35086690dc2 0x126436487470e92 0xef41e080fd038e 0x176c1d383b302ae) (w 0x5f400484ef0526 0x1b22004c3a70576 0x1d2207ec3b30782 0x1b5a0e3c743123e)) (q (w 0x1c1c0e3823f046a 0x55c27787eb01fa 0x5f413f83a70766 0x1bca07ec82d0012) (w 0x1437084010656 0x124c10a87290e92 0xa4c14c829b0016 0x176c0be83b301fa))) (q (q (w 0xb7c44940058012 0x3f4273842a81fb 0x139c3b840fd82ae 0x8440798024838f) (w 0x139c2198035041a 0x1fac1e083b3038e 0x1a400484ef000a 0x1254219402582fa)) (q (w 0x944e1829d1006 0x2444982df01fa 0xecc1e0815702fa 0x15742f14025874e) (w 0x1d2c370803d007e 0x189c2ed87370d92 0x14c11581470e52 0xecc1e080250bca))))) (q (q (q (q (w 0xef427787eb074e 0x1600480050356 0x10040fa823f1295 0x1d2436487070dc2) (w 0xf0415f80050526 0x9fc1d383b302ae 0x13bc3f585db02fa 0x46400540058012)) (q (w 0x1600289248013 0xb9c25a850d0d79 0x9430486de804b 0x146c29a879d0ace) (w 0xffc1b9842f0a4a 0x1b8c102884a804b 0xdcc4a54025804a 0xfcc197837c806b))) (q (q (w 0x2932029c059007f 0xf741fb40fd88fa 0x202c3e287da82fb 0x4740d085ac8357) (w 0x1430d41a18526 0x2da147c43b040b 0x13ac204822900da 0x21ac14984f10756)) (q (w 0x143ae40b7800a 0xad2147c28f056b 0x39c2c24205840a 0x43c19940e78776) (w 0x14243ca853d0ef6 0x16d42a1894d026e 0xaee01e82510c02 0xaec15fc63f0bb5)))) (q (q (q (w 0x18cc35481ff0577 0xb6621e86e50ce2 0xb6436680e70e89 0x11dc23c87390e5a) (w 0x814147843d008e 0x1cb407186f6851f 0x1d7414782d98dca 0x143ad8205087a)) (q (w 0xc0400881c6851f 0x71e00584eb113e 0x7d40e380350e9d 0xa5414b870b047e) (w 0x13c4275827f0526 0x71e00280cd0bb6 0x4a16ec24b0ad9 0x20fc38587e10bca))) (q (q (w 0x334002838706e6 0xe843a2401387aa 0x1bdc43580130e9e 0x1421e81c705ba) (w 0x4e23982b50bb6 0x4c366869f0e89 0x10041478005040a 0x81421e80050dca)) (q (w 0x4c002875a8027 0x2ae05580fe8027 0x1f4a07fc9e30eb5 0x1f943a241c78026) (w 0x4c26c8013074e 0x1aa407182ba851f 0x1b9436686710c66 0x1d6c396847908ee))))))) (q (q (q (q (q (q (w 0x8142728215056a 0x1ce40e384730026 0x15d411140e38e8a 0x9c428f42238c02) (w 0x1aa4153852b0826 0x24d215dc6710c66 0x239408781f90126 0x148c28f853b0a56)) (q (w 0x104c13880ad0476 0xaec2d585470af6 0x1c2c366847908ee 0x1aa431986710eb6) (w 0xad40e3822301fe 0x24e0e3872d01c6 0x4c04984e50e89 0x8a2049c28f0e9e))) (q (q (w 0x204c1798167006e 0x4c215842d12be 0xde102809308e6 0x138c301886d06ad) (w 0x17e426a8a25058e 0xa6c00582f70c4e 0x17dc02180370532 0x24c102801308e6)) (q (w 0x176a01bc2b5053e 0xad40eb870b05c6 0x189c14f80370472 0x8142fb8092806f) (w 0x1cb201bc6e5006e 0x4e00980370fa6 0x221201bc9830e89 0xdc04940238046)))) (q (q (q (w 0xb92009c0050026 0x25c1c140378522 0x10140fd851a8127 0x13143e784a4812f) (w 0x1ee4085801081c7 0xa4c2d640ff90ce 0x1a24348868503ce 0x71e1268237049e)) (q (w 0x38a0fcc4391289 0x1435440e388c6 0x1af2111c6b9040b 0x7fc11986d9046a) (w 0x1f9c06d86a28467 0x8ee0c784548473 0x28a4275848f13e1 0x8944c7428f8526))) (q (q (w 0xa6414d8471113e 0x1df2112c3dd030e 0x2542148c6810c86 0x72418242bb8752) (w 0xdf40848365095e 0x1f644a08117072a 0x13cc1ee8187073a 0xe7425381168393)) (q (w 0xfe20e4c4f30392 0xb2c06342c78696 0x17ec2828416818f 0x201402c42dd8b62) (w 0x1dc03c80e285c7 0x9343e088c881c7 0x190426242e58d72 0x17c31d82c305e7))))) (q (q (q (q (w 0xbde024805b00ba 0x1dc03c84590941 0x174c3f38190860b 0x17c02e805b0c76) (w 0x4c18241918092 0x17402d863b0932 0x1ad2182c04900be 0x1ae40c8830514be)) (q (w 0xac4350419185ee 0x128446785d48563 0x1e415886b50026 0x16c31d845d00ee) (w 0x1aa4024805f00ba 0x1a3417281910d1a 0x20344a641918322 0x1a6217bc5970563))) (q (q (w 0x9443468691006e 0x17dc342824b047e 0xbdc187869d0bf2 0x1e4218891505be) (w 0x4c431d817100e6 0x16c02e805f0322 0x1cc0b981470092 0xde0c8813100ee)) (q (w 0xdc158c2b10ab9 0x17c0c881310c76 0xde024805b00ba 0x4c22c8155093d) (w 0x1e401b84350d6a 0x10040c8813100ee 0x17c02e805b0c76 0xac40bc40378092)))) (q (q (q (w 0x17c02e805b0c76 0x64409880370092 0x4c42d9863a806f 0x17c01b86b90322) (w 0xde024805b00ba 0x48a0aac2d306f9 0xeec3d488b7020a 0x48e10282e4820b)) (q (w 0xa920bcc0a314d1 0x1a4431786990c1e 0x1d40bb8147029a 0xdc31b807700e6) (w 0x16c02e804900be 0x17d428985f10abe 0x4c435386a0806f 0x1a14317814702e6))) (q (q (w 0x94c12b86910d32 0x48c34680370482 0x1dc03985f10abe 0x1ae426282050d72) (w 0xdb40134037840a 0x48e07186b4804f 0x71a0b9c9dd0d41 0x1a34124869909fe)) (q (w 0x26ac325417782e6 0x232c23984f70526 0x1ad426285f10bae 0x92434c811d02ee) (w 0xdc34481730d1a 0xa4c50e864a82ef 0xdc344847309ee 0x71e27f81108323)))))) (q (q (q (q (q (w 0x128a102c0370d12 0x81435a82538aca 0x1a1412a86990322 0x5de03b807902ee) (w 0x1de03b807904a5 0x13fc1d6835b07f1 0x6461e2898706d2 0x1a6408e812303ce)) (q (w 0x90c11e868d0d0a 0x1a240bb8691046e 0x2852091c6a9006e 0x3520bbc1230f86) (w 0x5dc3ee80a31022 0xdc344807300ea 0x13220bbc6850246 0x4f420c42058246))) (q (q (w 0x206c17680010582 0x51c2a885070b22 0x2cc115853f0a82 0x85c323860d070e) (w 0x28c3ee863703fe 0x12402f80370d12 0x206a09ec05b00ba 0xb3c00082e902a6)) (q (w 0x15542c681310832 0x23c29b853d0422 0x1e7440480d70666 0x17ac2f885f3101a) (w 0x17403a84cf07fe 0x7fc091803700e6 0x221421f89388003 0xdc344825382c2)))) (q (q (q (w 0x354041813c854b 0x20343ce880901ae 0x17ac2f885f30d4a 0xa9431b84cf0002) (w 0x16c03a8049060e 0x48c039805f00ba 0x2ca000c685042e 0x35419980830a72)) (q (w 0x132c2f9880901ae 0x1d40008177070e 0x85c091807300b6 0x1aa2000c68503fe) (w 0x1f52000c00102e6 0x48c34a80838472 0x283a000c0010d1a 0x2342059c1230ffe))) (q (q (w 0x47418c80e50216 0x4843d740418082 0x17ac40681830262 0x81401b868903ce) (w 0x1a2407186b5088a 0xa0434a40d7806e 0x1a6400086910166 0x123c0e040b381ae)) (q (w 0xdac43a835b068a 0x20435640d7888a 0x10fc21640818166 0xdc34480b30d5a) (w 0x2cc23980768167 0xe6a040c0810d6a 0xb7c1ca83a302f2 0x1d403c830f0d42))))) (q (q (q (q (w 0x20434e812300e6 0x24ec03b40758d4a 0xb7c21884390d6a 0x17c42cd8a15061e) (w 0x1a2403980790992 0x1a741c38123006e 0xf7403a40378102 0x202401b86a50d52)) (q (w 0x133c2f8859b0be6 0x13dc0be40378246 0x1d61b2800a80e7 0x1aa203bc47511d5) (w 0xdcc35086a50fb2 0x7d411085810146 0x434881230d2a 0x18ec2008037028e))) (q (q (w 0x12402d805d00be 0x131c2f585e90f12 0x1d72000c2230246 0x12e201bc72d1256) (w 0x46a024c331068e 0x203c462405b886e 0xcc04d405d8996 0x19c202fc6810062)) (q (w 0x17e02f8079800a 0x26fa040c3e513f1 0x19fa04dc57b0bea 0x9c0d040b38526) (w 0xf743c040e389ee 0x132c3c5801881cb 0x20e041865c8033 0x89413488990cf9)))) (q (q (q (w 0x262c32682550cf2 0xf743ec87a90cba 0x19d433480790d02 0x17208dc67100be) (w 0xdcc03c868104aa 0x1a02090c11b0cda 0x1761b9807900ba 0x19c208dc11b0cda)) (q (w 0x4f632a812393ba 0x484326811b0492 0x46e33480790d02 0x46c32c823d0031) (w 0x19a409e80790d02 0x46c14f809a8033 0x197204dc0790d02 0x64017809b0c4a))) (q (q (w 0x1a0408d8659047a 0x1e4455401980f2 0x46e1ed862c8137 0x17a428b8373071d) (w 0xc32090c66d098a 0xb4019837d0596 0x19a41ce85150cd2 0x1e434086650ce2)) (q (w 0x1a0401780330242 0x20c340412180f2 0xbe417f408380f2 0x4841d8805f0cea) (w 0x2244473413d8cd2 0x34c1ea810d011e 0x4f4336839101aa 0x1954014864d0592)))))))))) (q (q (q (q (w 0xbc019843f0106 0x198402f8675005a 0x20242f485170032 0x19a41d8809b0be6) (w 0xc0c4db402f8242 0x10c02e866d05f2 0x198402f8675019a 0x195409083b10032)) (q (w 0x5d409886691166 0x17c42af802d0062 0xb601786510136 0x19a40168a1b0c99) (w 0x194445986550242 0x26c2f8855f005e 0x94c32c402d8ce2 0x195412682370ca2))) (q (q (w 0x1e4340805f0cea 0x19a2017c02d0242 0x1942018c02f0246 0xc4326825704a6) (w 0x1e4340805f0cea 0x1932018c02d0242 0x90412186510052 0xb401780310cb2)) (q (w 0x1a0400c86610242 0x474339401980f2 0x261c1b3835e805b 0x4741ad82950572) (w 0x47427b83f709ee 0x286c3a2802f877e 0xce27a83ac8063 0x1c9202ec31b0865)))) (q (q (w 0xec4068405f93a2 0x20e248818680f3 0x147a04dc0010efd 0x43ca40d18002) (w 0x436000852281ab 0x149a025c0010095 0x428441218002 0x6400080608247)) (w 0xc3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17),(1,14647012050793696116740),(2,2040033),(3,66527030820914),(4,1013423178809458849),(5,13825851550),(6,130306625151181),(7,131955623321703),(8,819744752983539863),(9,16712073327),(11,13825990839),(12,7),(13,153941828894725),(17,1044962120633344169),(18,291314940699138994922424979110547039887410),(19,77380144799395826497921192),(20,905329640121639065),(21,105565331071040),(22,1085491218744877209),(23,1013420430030446745),(24,110513872085145),(25,132504104591520),(26,29621892593281207156228121),(27,1121519463859880000),(28,113262651236455),(29,9445818456959042117833),(31,9445746397715736731853),(32,42539859942132911920619180518236561561),(33,11275534473),(34,13423018121),(35,13423149193),(36,633898146676441619514149888176),(37,27447885828),(38,11275182137),(39,94569275646117),(40,12617949221),(41,77379554490087315307069596),(44,13691617436),(45,9445818460257040015535),(46,71939609554650231502864546),(47,136351656640563),(48,222656339492894),(49,959373385405841557),(50,8744797139563191902377),(51,959378883769442473),(55,991341),(56,13355938164705535475807),(57,1013428677844148384),(58,1085491219281592478),(59,36574175493950781434495032),(60,1013427027637084332),(61,12147204133),(62,208931101515883),(63,1121528813870293145),(64,1153054010188095678),(65,1085491219684376751),(68,126033542186047456325828627),(69,633897843965195710862101749937),(70,873787398487720084),(73,7969952814328316182681),(74,869299743590981780),(75,227054654545955),(76,1630362445917511759),(77,255039224581488759049782706180),(80,72543851184606650820001989),(84,35810893873692563689384951120242945543279887908870),(85,1072084486987926497087228993561),(89,118210453495961),(90,118761685901510),(91,616566079136794050882308472984),(92,1878059873988960291),(94,77681712126477933485564054),(96,9445746381770938777759),(97,968380584794800279),(99,108309076828220),(100,5050916748836395586628973665517720),(101,17115291237433247915540746219387142148),(104,26038599684),(106,26374144004),(107,9445818456958035304617),(108,1040449723704877209),(109,109),(112,446469076174420962374633225212215601266694),(113,8301904128514842755225),(114,127008694264009),(115,75263897371727973898723464),(116,1085494518890373279),(119,5192891137763731926216213077229725),(120,9445800431014116835504),(123,136903493337142),(124,11437233557518980227103),(125,881445952768646890016664059910),(126,118478899786350502980222982),(127,69823399142073763710132376),(130,616561847343077120114682962056),(131,873803341943267476),(134,26575470596),(136,9445818456957498351785),(137,158333969637406),(138,8892393616749014556848),(139,1153045214162247888),(141,1040455223410860239),(143,860291443482411160),(144,27179450372),(145,26911014916),(147,195720317820963),(156,93699646911178540707143718),(160,1085494516742864991),(162,130306356609221),(164,69122127675641535835074158896309469190),(168,1612347497383387183),(169,10846928735012546469922),(170,118761551634627),(171,14363033683),(173,8855256894083771007033),(175,1044962122109862046),(177,7933005284634569138334),(178,127008560046263),(180,9445773419313433657527),(181,886437914210967282435471761506),(182,1035923583082487970),(183,1035927981531652258),(194,8560113508450185797768),(195,1085498367181250750),(196,8892375578158967365768),(200,72846082535908822771564697),(201,37222440839321757758368531314641428534),(203,264941837463487782784069582852),(204,31133308234820811101790263),(206,60480320667690),(207,72544109330914749023830152),(208,77380107905907679078711449),(209,633898146676441610717519790248),(210,1121523315103932569),(213,55312820688220437656838164),(215,1914091971288031279),(216,11437233557518980358191),(217,10920972421984172711944),(219,11437233557518980341782),(220,1612345298024710191),(222,69521536662591675446083734),(223,1085497266528592047),(225,195725284114486),(226,1035932929870848162),(227,1085491218207924393),(228,1085497817425436885),(230,1121528812662169654),(232,508963387104264239),(234,1013428677844066463),(236,19344621101943065130696708),(238,72846340826355751168843929),(244,14967038126),(245,5192891137762883263381237554020511),(246,72846045642421775199707288),(252,77380144857966264375058601),(256,15385066471772026617860),(260,107605761446326966176481300),(266,1121527164602605737),(269,1022646675111050293410137563159),(274,8892402627248012320951),(279,136903627808961),(280,11437274093764252966934),(281,819747501359177781),(284,27984879669),(285,109411771653782902739001379),(297,127007083389097),(303,1013428127954231497),(304,6368840042372337292308652597755908),(307,3800398610091699773481),(313,7181082669),(314,19345063877848428003328004),(316,1121528812796551361),(321,968391031363322009),(322,255045269800927689547497005097),(325,117659958689843),(327,9445818455308230910105),(328,5030334710891531416292169246457872),(336,1121528812662169753),(337,136905372639385),(339,188022327074841),(340,229255087153202),(342,77682044239927754783793288),(343,67707741969673975686217810),(345,13208985781440458194982),(346,16712073328),(349,1013431976378753177),(351,208923920310337),(353,12148047933),(354,13758890173),(355,9445809449760189964448),(356,118761551470749),(360,28683162828666156985474082927229408600369316020228),(363,5192910949640395843678202617921688),(364,1008911881728229489),(365,13578415989046484197455),(366,226511542911074),(368,132507192058014),(369,972894630990676124),(373,2089303612203088261587729672962052),(375,8560329704325131124887),(376,136905304703000),(377,8121049148),(378,77380144794892226870501528),(382,8302034751047790223511),(388,14499438098204019703812),(389,111225344855135438992965641),(393,1121528812662235329),(394,25503334460),(399,116560446840883),(401,4169459615445604065321),(406,3800452665383399792678),(409,84634990227982898484682760),(411,3615953696699328118806),(412,1657386792527847503),(413,13577312606038266601520),(414,255943100267607750552877316166283594192559355673493508),(420,9445818463006825767088),(422,122609439637699),(426,122608902586519),(429,15101321390),(430,184725470322766),(433,8892393607403165720752),(439,131407143297182),(440,13208377722364716834889),(452,810740300024061992),(459,13355951675504417628255),(460,1153027619291521184),(481,136902687924377),(482,8892344059559652229273),(483,569516494608094245908770119705),(499,3948026617971532554265),(506,117659958665270),(517,591804859909002772684238684311),(518,229255355588658),(519,31133455840301347552960550),(520,23891640325),(521,25502244924),(532,4169459615445604016169),(562,1603343596663513133),(563,544997681681334317),(565,1966317),(566,508967238280642608),(567,1941661),(573,633894821650777292973150888130),(589,9445746394417134575775),(598,1121523315103834265),(602,12617964804669589348377),(608,237501088940082),(616,486442641329111076),(617,118761551306909),(623,62129319673892),(626,136904768659609),(628,1040449725718405294),(640,1860040527677186103),(641,1603413423101231172),(642,208919356866597),(646,13208332681418425950249),(647,15089787958356128956422),(648,544994935116857380),(651,3383639),(652,195720318378020),(653,227055728476210),(656,208914793455676),(660,231453774987314),(661,14351918195407746891782),(662,14295400517),(663,14610172612439680614406),(665,3449175),(669,3252501),(673,3449113),(676,486424497843789850),(679,11437373174605591011353),(681,3252517),(683,98963630694452),(684,3252519),(685,1477228511432826888),(687,3481897),(688,959370086870974617),(689,4169405558506180223026),(692,3416373),(693,15532644931812305838116),(695,3547445),(696,206716306530329),(698,3449143),(700,1153027620096893104),(702,3383611),(703,3416379),(704,229254751731762),(705,544994384287301682),(707,123709555400902),(711,3252549),(716,3449161),(717,3481929),(718,66527634841650),(720,66527702040612),(722,11437481256048577101871),(724,9445818447612186321065),(726,9445746381771072995481),(727,13577744952702005682217),(730,3449189),(731,486442641329258546),(733,72846082585455016682102953),(735,3449191),(736,33249260510085932840009801),(737,13245027988091489796118),(738,3383659),(739,3416427),(741,3481963),(742,1117015317564211320),(747,3481969),(749,2039866),(750,140754200436905),(752,963870936712634520),(754,1040449173949014168),(758,963877534923276440),(759,819754099503210553),(764,136904701550793),(766,66527701729336),(767,99517077930132),(771,136905372786881),(773,8892344059559786389657),(776,9150395774470810173460),(777,486422848576331802),(778,508939197244416041),(779,968380585264734377),(783,10773132754267501035557),(784,3407993),(786,11437274092115052650518),(787,1966189),(788,195720318378052),(791,12953510054),(792,12214706230),(794,819747501359702073),(796,12617996332615760011289),(798,1013416031312806048),(799,208914793111611),(802,4464593996081776746537),(804,12953509927),(805,1153052361591603374),(811,864790095776915513),(813,188022797295638),(817,1878127502678442034),(819,140754200109209),(821,140754200207513),(823,163425918464976127785263218692),(827,229255355711538),(829,1683633133582570257418299537145860),(837,954862638013374616),(841,104465886945443),(843,12684566636),(845,1603400228894769255),(847,136903493427353),(849,208914457518133),(851,117110136406169),(855,15385066499264246931511),(857,1612349146651091017),(859,11437247068867953737750),(950,1116998272918429749),(953,99517145047188),(955,544989436484976690),(956,131949515997240),(957,14462598659850004201478),(961,208914457567285),(962,208914793111605),(963,13577312605488510672937),(964,3383607),(967,15503646895),(968,14351864145614343290884),(969,1612350796187099174),(971,93695551328666912121307177),(972,93694961032856553415655449),(974,3481959),(975,2941239),(978,72539607947021556789100604),(979,199018987479114),(980,999917329071923353),(983,195720318345252),(984,3383655),(985,2435154885656556208134),(987,8302003221451882635424),(988,1040449725718405270),(989,188023401275471),(990,136905372795073),(996,3088713),(997,23891599365),(998,13208364209366475857993),(1001,16712007873),(1002,27918278712),(1003,1085473625686220960),(1004,123709488275606),(1006,127005875314838),(1008,12953510038),(1009,140754200223957),(1010,136904768676053),(1011,3416445),(1012,1693459025088544889),(1013,140754200354985),(1014,136904701386921),(1015,118761551667395),(1016,103366241099939),(1019,9445818439365110866080),(1020,195720653889572),(1021,16712081577),(1028,3514649),(1029,4464440851152175808532),(1030,3416421),(1034,9445746394417134698703),(1037,196819494158374),(1038,196828621234246),(1039,1787974684080390148),(1040,132506654728361),(1041,23892639749),(1042,13208364211565834723401),(1046,12215287859),(1049,99517010829460),(1050,3121273),(1052,12618036868861838114889),(1054,89464679908407982143356936),(1055,29622150960302523693850649),(1057,11584848046354197815322),(1058,1612349146650828835),(1059,34156102471260893316792361),(1060,13208364209366475661353),(1062,1612398075589779559),(1063,14362107990),(1064,544994932902289464),(1067,1540282755446136857),(1068,136904298897601),(1069,11437661403332273954866),(1070,4169459615447818666026),(1071,12618036865013211799574),(1075,1040453574143418569),(1077,16711876801),(1079,195724143591527),(1080,15975132599651529965590),(1081,77379554463061318086918296),(1083,1884259),(1084,11438017276772405919912),(1085,12885770301),(1087,106115154305177),(1090,127006345191593),(1091,1603459595475943460),(1092,1711473423597535291),(1094,62129789435952),(1095,1715930288813129778),(1098,77379775864512703039332510),(1102,16643981411),(1103,71939609662749816162336918),(1104,1085498367583903945),(1105,12080406580),(1106,1540292101295194191),(1107,4169446102448839639090),(1114,1071983718196240559),(1116,208914793062445),(1117,118211795820740),(1119,1116998264529788969),(1120,123709488029849),(1121,1878059875398467634),(1123,131405465313438),(1126,1080990366486618164),(1129,1080967826297438376),(1130,38457021964585719994547550442771019561886493491204),(1131,9445746381771073093785),(1132,8892344072205176938656),(1133,14497259589),(1135,9445818456959042117839),(1137,864774699459887161),(1140,1603400228894769250),(1143,231453775028274),(1144,209464213651524),(1146,242661033077579106528583368726),(1147,31133455808773400576704534),(1148,117110606307481),(1149,199567937781810),(1151,123709488275604),(1152,209463542431794),(1154,1751954682080706564),(1156,544989436820521010),(1157,8121057340),(1159,66527634620472),(1160,67103352950426298599358622),(1161,136904701575337),(1162,127558852665510),(1164,132506654679203),(1165,968391031027605652),(1169,127006546518185),(1171,16711950549),(1173,136905372475561),(1175,968378385771577503),(1176,1085498367583641769),(1177,118210252169375),(1184,9445818456959444754633),(1185,136903627808964),(1186,77380144857966264442167465),(1187,118761551470745),(1188,104465886994601),(1190,23891632164),(1193,208914457567291),(1194,195720318345284),(1196,16107020346),(1197,131953475821620),(1201,927847638929670196),(1203,88255385108873683681992741),(1204,229255758225467),(1205,544994384287326263),(1207,819754098429468729),(1208,999917878962151625),(1209,864779649745617045),(1210,963877533245440151),(1211,118211795656857),(1212,819742003801809045),(1213,67103352950425747769720981),(1215,1085494517279744158),(1216,864791194214801465),(1217,136903493492905),(1218,9445854494003337429145),(1219,112163139592373),(1224,4169459615995359879209),(1225,1085494518689046718),(1226,15717659148632994053488644),(1227,132506654793897),(1229,8486367063999016386617),(1230,100617059377302),(1233,1711504213950234744),(1237,9445602261084432310432),(1238,1612347497383321641),(1239,118477608298068373619736582),(1240,72846082666531905810735257),(1241,13758865588),(1244,1612349146919657510),(1246,72846562344933714600403120),(1247,1693459025222631545),(1250,1711484419519119419),(1251,34156102471260893585268777),(1253,1116998272919437369),(1258,12886376509),(1259,846820508001854151458145681490),(1260,108207347366699492606492759),(1261,633893310419657238951633584304),(1262,123709353795737),(1264,846820508001935232743575797814),(1266,954863184681312297),(1268,77380144655278989490118816),(1269,1612347497383510054),(1270,93699573259368511960498232),(1271,13208364211565834461225),(1273,1116998272784728125),(1274,74961665921339462379929781),(1275,8302034751047790502077),(1278,54500619650197871383622213826284421126),(1279,810731503931039785),(1280,242661032893111665791353634836),(1281,954863188641259577),(1282,873798943896707223),(1285,27985879147),(1289,9445746381770938777753),(1291,15033860147),(1292,1860040527677186101),(1294,106115154436265),(1296,6641512480203614920728),(1297,851275448671584392),(1299,1153052361390301359),(1300,132506050896047),(1301,1711499812681941100),(1303,131957436235935),(1304,8855301913036674564132),(1305,93700237387198862721892411),(1306,1117005970239119480),(1308,9150395774467387613225),(1309,878301993499820183),(1310,878306942912757911),(1311,23892107371),(1314,9445602264932790034585),(1315,873797844787806359),(1317,229263610101810),(1319,127558852468911),(1320,140754200109225),(1326,594281345077780734242972835976),(1327,16712081639),(1329,13208832637054841839674),(1330,1711499811876208692),(1331,1040442578087477443),(1335,5030413951748947594406009198043191),(1336,15237875394975168610368),(1337,123158188703807),(1338,9150269673678358126647),(1339,1711467926039396406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475980,get4 s2475980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f600c80010a1d 0x5ce00080190a55 0x5d600c80010a5d 0x5de00c80010ef5) (w 0xa0bcc0190f21 0x433d40038032 0x64184417d8032 0x81600082ea8383)) (q (w 0x3ee000801901f5 0x88600c80010f65 0x2412111c019103d 0x4337423d8032) (w 0x644d742a58032 0x6413042b18002 0x644fe42618002 0x413a42c18002))) (q (q (w 0x6400088d484eb 0x76600081d8859f 0xb9600c80010679 0x382174c0011329) (w 0x802070c0190002 0x2a2100c0010032 0x32a054c0010032 0x65a065c0190002)) (q (w 0xb420cbc0010032 0x3f2168c0190002 0x52207ec0190002 0xa4200cc0190002) (w 0x12f443840018002 0x8fc25a88f70b56 0x526173814d015a 0x1bd2148c17901a1)))) (q (q (q (w 0xffc3ac42eb86e6 0x1e7410d838e85db 0x86e2f485170be2 0x17bc3748a390e25) (w 0x13d414984ea85ef 0x2fc4ce85cc85f3 0x1bec11b870e85ff 0xe7408b43038ed2)) (q (w 0x175c3c386e4860b 0xc26396854f0aee 0x5ca186c0630701 0x4041144319854e) (w 0x65a18dc9730206 0xbba0c6c18d0316 0x219c3dc84370916 0x8fc3cb41979142))) (q (q (w 0x5d42ac815285df 0xc761ec883e82a7 0x68a0d8c1b103b1 0x68e21b848900b6) (w 0x206a194c2971489 0x86619b85bd0432 0x79c21c80490855 0x8a4517840a8093)) (q (w 0x1f4c52880c9044e 0xa8c36642298cce 0x104c3f387450032 0x110c3ad87390dca) (w 0x9a43a784990882 0x1b944c189d88547 0x11d430089910b7e 0x1074134852108b6))))) (q (q (q (q (w 0x1d143a7872d0eb6 0xa8e39682a30eba 0x1b940eb80131119 0x75e21a843d0eba) (w 0x75c3ac82ed0545 0x75e39685db04d2 0x10042a483d30f49 0x75c26a42a384d2)) (q (w 0x854270822c83af 0x8c52e804501be 0x13b452781611226 0xa8c2ed4023887a) (w 0x13b4009872d0c4e 0x75c011870b0eb6 0x187c0ca827a81bf 0x5d42da85530ff2))) (q (q (w 0x146c26e81d10c02 0x84416e826501e6 0x7fc1ff8171041a 0xf641eb875d08c6) (w 0x13b4396874f06e6 0x58606f875903ae 0x1d720bac2690bb5 0x584098817509be)) (q (w 0x1d640eb84ed0e5a 0x814211416181be 0xb3c294815303e6 0x1d3c2df837307b2) (w 0x1fe43e58339026a 0x180c0e885b50bae 0x118c3c2826f0c02 0xffc0b0875d0dee)))) (q (q (q (w 0x5c40eb84ed0e5a 0xe5a06fc0df0eb2 0x1c20b0c45b0b92 0x1c620085d30b8e) (w 0x4c3ad845b0f0e 0x1d7406f86e50e5a 0xdfa06fc1d709da 0x1c424e4175862e)) (q (w 0x92038c4990026 0x24ac10b87590466 0x1a7c18981cd0c0e 0x1bdc06f85db03e2) (w 0x4c1e587a4804b 0x1d6c06d8401004a 0x9637b85db04d6 0x16fc3a783710e71))) (q (q (w 0x1d6c3ae875902c2 0x75e0b980d082c3 0x73c1ec83d70c66 0x1b94038874f03a6) (w 0x21ac1db81610fda 0x1d6c3ae845b01be 0x9fc17786cc80e3 0x16f44dc847309d6)) (q (w 0x176c0fa8a0b0ae6 0x1b943ac81cd029a 0x13ec2ee86070cd6 0x37c1ea802500e2) (w 0x2172012c7450eb6 0x1dac3b2840708ea 0x234c15c40718ed2 0x58600985c081bf)))))) (q (q (q (q (q (w 0xa4c27880050451 0x10f415640b7816e 0x73e2f68a46839b 0x74e192818b0521) (w 0x146c228845303f6 0x294405b41f38b8a 0xf6c4d840b789e2 0x2a10ac00b06ca)) (q (w 0x143964229902a 0x8ce1ad8940845b 0x1d420dfc36b037e 0x13cc1fc42a39212) (w 0x2c1b2835b055b 0xa8a15cc295052e 0x1d1c00287650392 0x1b3c1b1824310ee))) (q (q (w 0x474155836503ea 0xae438f800b0e1a 0x1d9414a82970526 0x44401342a3800a) (w 0xea408e8072804f 0xaae065850c8223 0x1c1a15cc44309c9 0x6e40a940f781ee)) (q (w 0x24220dcc3ff1036 0x11e40bb42cf8802 0x282c53b42dd914a 0x116c26285eb0fce) (w 0x1c3c07b87130e22 0x16040fe81f285db 0x17ac200863103e7 0x1c4c387861d098a)))) (q (q (q (w 0xe741fa870101ee 0x26fc38942ef8e16 0x25bc265431381ee 0x10e4189894500ca) (w 0x1c4c24485710db2 0x17a427986c101ee 0xc3c06784ca862f 0xb9c42f87bb06ba)) (q (w 0x17a42ca83170e1a 0x1874025859f05de 0xbb424c83f50e0a 0x3dc389839d0e12) (w 0x12e38583b50d82 0x1184229818b0e01 0x101c41285bd0b8e 0x1c2438283170e1a))) (q (q (w 0x1184200845285df 0xbbc2e287010316 0xe741da870f0096 0x1c32025c70b05da) (w 0x145c3ce8317104a 0x1c14387804b0b4e 0x1c2c1ce8709076a 0x33c160404b85da)) (q (w 0x51c19688f707b2 0x79c4a681310302 0xc4c2b884cb0db2 0xb9c203848108fe) (w 0x17a42ca83170e1a 0x1c1407b87130b62 0xfd438480450d82 0x1f2407040cf8932))))) (q (q (q (q (w 0x146c09681530ae2 0x173c24282e70846 0x145c45287b100c2 0xc941e8826080c3) (w 0x6d431884550e02 0xa9c20080610376 0x33c2e2857d0a2e 0xfd417684990096)) (q (w 0xed41ce86c10e12 0x1c4c30e87050e16 0x1c2a025c70f01ee 0xbf2025c04b0762) (w 0xe7407740cf8216 0x7dc10e40ef80aa 0xa240bb4127824e 0x105c10184dc825b))) (q (q (w 0x17fc097862e82ef 0x9a097c09d0d4e 0x261c47c402789fe 0x6d608e83b511b2) (w 0xc320ddc20b0701 0x3e408941f78fde 0x44e0f382b681f3 0x28a414a81df13b5)) (q (w 0xd941b4800b130e 0x86c265420389fe 0x86e06d89528417 0x131c10ec5eb0fce) (w 0x5560aa830c84c3 0x68e1b584f30345 0x1442144c03d0665 0xbd40f442c18262)))) (q (q (q (w 0x118413685fc85df 0xbf6192829085eb 0x1b92187c5db0e49 0x1cb437b875b0852) (w 0x9bc39643138eba 0x1d3a137c4dd0dee 0x4cc111431790ae 0x1f8c0124325929a)) (q (w 0x143a7432b89e2 0x1d6c0638942865b 0x142ed822d04d2 0x18fa063c32d045e) (w 0x176c116c3ff1202 0x1d3c1b98a170e5a 0x19ac3a2432d800a 0x18fc178432f800a))) (q (q (w 0x39c26c80470882 0x176c3f382390dee 0x1b343a283bb0e5a 0x5d40234331800a) (w 0xeec00280e7013a 0xb6417840e789ca 0xbc20bac0050882 0x11c08284ed065a)) (q (w 0x21e427280e702ea 0x107419783310ae6 0x11e00286cd0e8a 0x24c3d480bf0179) (w 0x29cc0c986930e9e 0xa94421854904fe 0x18cc37b8465026a 0x17ec2be866b0776))))))) (q (q (q (q (q (q (w 0x255416682cb0ff2 0x1cb431f86010b6a 0x118c25687590bb6 0x143a283c30e72) (w 0xeec15c82f1128e 0x24e00286cd0e8a 0x91403f861505e1 0x11c3ac80e70dee)) (q (w 0x176c3a280930dca 0x11e00286cd0e5a 0x33415780230fd5 0x943a78373008e) (w 0x25a42d14023800a 0x1d144c187391072 0xdcc3a785db004a 0x8c3ac872d0eba))) (q (q (w 0x8e3fd80050e9e 0x137430085b511d1 0x110c3ac862707fe 0x1d141d087e51226) (w 0x8c39685db04d2 0x1f8c3a74023800a 0x1d14276807f86e6 0x4c1914093800a)) (q (w 0x2f63ae85db0eb6 0x8c37280930e5a 0x17840e74093800a 0x143a240bf8456) (w 0xedc207873881cf 0x2f627680bc820b 0x2fc0a3810509ae 0x1bdc012828501ee)))) (q (q (q (w 0x94406683ff04ce 0x11c39680230dca 0x1d6407385db0126 0x3da049c0050e9e) (w 0xc4c22c80bf0612 0x4c3ad80cd0bb6 0x1d7401180470e9e 0x4e0498a5f000a)) (q (w 0x20f42ae87e7057d 0x1ce401e8013028e 0x24c52f85f90eba 0x1cb401186e504a2) (w 0x4e0738047000a 0x39c00980bd0fc5 0x1439680230dca 0x114c0c684508027))) (q (q (w 0x11e06387508047 0x24e1db886b0025 0x24e04980050e71 0x176c3a183c70d91) (w 0x1f4c00940bd82ae 0x4c1d5886a817f 0x261401280bc819b 0x111c21d8441019a)) (q (w 0x13c40028093017e 0xeac05b40bd8026 0x4c3e9886b0876 0x13c405e80f70cce) (w 0x24e04987370026 0x6205bc4f10025 0x176c01b86e50472 0x229c0498013053e))))) (q (q (q (q (w 0x19ac1b982e70d9a 0x1d6450b874f0eb6 0x2dc04987450dee 0x8bc3a24037800a) (w 0x4c01b80b7800a 0x185400286f6806f 0x1437240bd8bb6 0x37c15e40bd817a)) (q (w 0x92c34f86cc817f 0x2f400986f70dca 0x2f615a801310b2 0x1fb405e8a5f006d) (w 0x143a280370026 0x176c0cc80c6800b 0x177406480f7004a 0x9e449387bd09f6))) (q (q (w 0x4c07380930542 0x275c52585a2806f 0x7d452f8025006e 0x13ec2ee80c901ee) (w 0xa8413c89270f7a 0xde2ed801301ce 0x39c13c8a5f008d 0xdcc01b40478026)) (q (w 0xffc0b04037808e 0xe1c0128093006e 0x39c06380e7124e 0x249c278807e804b) (w 0x96012801301ce 0x4c07389270655 0x1fe05b8012808f 0x9407389270eb1)))) (q (q (q (w 0x25d408080be804b 0x13c43f082930f1e 0x4c2f285ff00c6 0x940d2807f006e) (w 0x176a01bc00501ce 0x1faa023c04707ce 0x11c07b8037039a 0x1b340498307008a)) (q (w 0x1fc3a78025034a 0x1407389270eb6 0x7d447a40058026 0x25e405080ce8027) (w 0xe743ec88ff06fa 0x1da407582fc804b 0xde00286430e4a 0xfca023c2a700c1))) (q (q (w 0xdac1df806186b6 0x204248800a80ff 0x4f42e84081830e 0x6743b440938906) (w 0x36c13740a1800a 0x2f61b582ac816f 0x1c4c3ab8a6f0e49 0x29d439a40bf800a)) (q (w 0x31e00289810e26 0x82a064c5810431 0xb9c06440cd85ce 0x3261ff83731212) (w 0x37e201840505c9 0x1bda073c9530e39 0x3ae310871d0472 0x112207bc0050895)))))) (q (q (q (q (q (w 0x143b24105800a 0x58600286d4827b 0x1d320bac0050dfd 0x143ab418d800a) (w 0x66600287408327 0x1c4a0cec0050ed5 0x143b441a5800a 0x73e0028734839b)) (q (w 0x1d7a105c0050c85 0x143744219800a 0x8be00288be8457 0x1db2122c0051345) (w 0x144fa4267800a 0x9e600289f284df 0x1842142c0051469 0x1415942a1800a))) (q (q (w 0xace00282d6855f 0x215ac0051139 0x1402f4001800a 0xae600282fe80bf) (w 0xbda038c00500e1 0x144e542bf800a 0x16002830285af 0x1fa16cc83514c9)) (q (w 0x1fe22281dd09e6 0x1bec41286f105b2 0x22220eec2550d7e 0x7742de87e700de) (w 0x195c16b86ed13aa 0x1be37a86ef1336 0x108c41c83d902a5 0x17a40fd879d0a2e)))) (q (q (q (w 0x131417380070be2 0x11fc376807f0de2 0x85c03788cd0902 0x1afc32b817105ae) (w 0x1bec20386ef04aa 0x230417586f51336 0x95435f82d701d6 0x1004398406f8dde)) (q (w 0xdcc38a81f1000e 0x24c203fc0d90e56 0x1fc362415385c2 0xb5c32b86ef049e) (w 0x7761c4822a80ff 0x73a08fc103023d 0x238c0e6402b8056 0xb86501818c85b3))) (q (q (w 0xaea172c99b0279 0x13dc06042bb87be 0x35e27a80d68183 0xba2147c4f5051d) (w 0x9c0f642e9803e 0x68627b81a083db 0x5a2171c3b105c5 0x7a444f416582ca)) (q (w 0x2ae1ec80aa82d3 0x1020f4c06903d5 0x13cc01d40418772 0x37e25e80de8077) (w 0xea055c10f0155 0x12ec06f403b874a 0x43e460872a81bf 0xdcc398840714e1))))) (q (q (q (q (w 0x1fc39784c50bd2 0xb5c12786c5021e 0x2a03fc6ef01d6 0x43e1d283dd12e2) (w 0xc520f5c1f11401 0x192c37b42eb93aa 0xa4c27a806d091e 0xbc6267817480db)) (q (w 0x17a441688a30a35 0xc4406742f786e6 0xe741ca88bb12f2 0x1bcc47f87d9004a) (w 0xbdc37a83dd0222 0x170c4f540258932 0x228c48440cf829a 0x32a0a6c175105a))) (q (q (w 0xdec422841f02a2 0x17ac2f885810f3a 0x11cc37c84070996 0x2040c3899301ea) (w 0x1bc427b81750c32 0x32e1ee86fb01ae 0x1bcc3c4885b0fb1 0x32c13f84cb0bd2)) (q (w 0x5d40a686f5105a 0x9426340cb8dd6 0x1bd207ac6fd02ea 0x16041b986f30fb2) (w 0x53610f80a31146 0x264c23989ef0df1 0xbde37d83dd030e 0x1bd41b988a30b01)))) (q (q (q (w 0x1b5c0a6827f05ee 0x17a43ce8789105a 0x32c17885eb0be2 0x1312065c0f50dd6) (w 0x9637e8175004a 0x474012836507f1 0xa541ad896309ee 0x3d44b780ca81eb)) (q (w 0x182c15f40f582ea 0x3d401280cb12de 0x2415e402582ea 0x812004c1e7143a) (w 0x22d437c88c303f6 0xe341c580a705be 0x17ac2f48517054e 0x16b435f89ff0996))) (q (q (w 0x12440ef837307aa 0x2c37a81ad1452 0x1bec0ba86190102 0x1b400486d70dda) (w 0x32e27b80250526 0x17c4378879d1049 0x1bec37a84cb017a 0x3a437c811907c6)) (q (w 0x1b5c0ba887f13fe 0x192c239806d0012 0x9414980cb00d2 0x540b640bd89ee) (w 0x2f4062892f037a 0x32c03483e301d2 0xa4c27b806d0012 0xe743794009804a)))))))) (q (q (q (q (q (q (q (w 0xa4c2758353016a 0x89a00ac02509ee 0x13ac5178015118e 0x9400484f70526) (w 0x17ac0f985e8802b 0x5437a8373098a 0x5d430c86ed12b6 0x1be42038009119a)) (q (w 0x155c0f940158df6 0x186426285eb0bd2 0x101c46686fd02ea 0x1bd41b986fb0df2) (w 0x54376800907ba 0xa9c16e81f2802b 0xbd428b88a301aa 0x131c1b985eb0bd2))) (q (q (w 0x59435f89ff0dea 0x1bb444281a10dae 0x2437e895b002a 0x13dc01282930df6) (w 0x2637b81750c32 0x56203847f0f99 0x5d403789d5121d 0xdcc06640258df6)) (q (w 0x96004802480d3 0x1f9c004849905d5 0x1b60ba84c50bd6 0x5d44cb82d704c1) (w 0x1bf437680090dde 0x1fa2036c02500da 0x243778175043a 0x672036c06d0dda)))) (q (q (q (w 0x192a037c1cd08b6 0x9c17740b589e6 0x2f605982f909ea 0x99c11789310455) (w 0xdcc0c940cb82ea 0x536125816081eb 0xcda0b2c2b90f51 0x5820b6c40705ce)) (q (w 0x13cc27541ad846a 0x20e00b8082837b 0x5c08f83650559 0x7fc12681dc823f) (w 0x1c0413582f283bf 0x7ce0d286eb000a 0x6a60f081a91425 0x7860f9823700d9))) (q (q (w 0x5de40687e702ed 0x7cc4b781ad02e9 0x6a4237827c835b 0x11ac0f384ff078a) (w 0x86416b82bf035a 0x10140cd82e88353 0x6a210ec4150836 0xdec16841a983c2)) (q (w 0xa94309828d1432 0x9cc23b8135059a 0x1415a894d0c52 0x664135820b03e6) (w 0x17ec2be86010b6a 0xc3c0ce84630d46 0x184a0f9c1e102ea 0x1e9c139818f006e))))) (q (q (q (q (w 0xaf400280a104fe 0x72c10c811d09ee 0x6b416b81f308da 0x1a8c30185cb04d6) (w 0x5d4187819d08c6 0x78410c400583c2 0xa0c0ed8398806f 0xdc08e84f70082)) (q (w 0x140d682bf05ae 0xa14305400585c2 0x6b40f38219022a 0xb5c00281e10352) (w 0x63c1314005857e 0xdec1e7810d0006 0x18a01bc57f081a 0x111402240418fe2))) (q (q (w 0x8a031c1810306 0xc3c0e680db0416 0x6061698a668143 0x82c22881d308a5) (w 0xa1c096418381b6 0x6a60ac85e0825b 0x185c046810701d9 0x1dcc1c282d50186)) (q (w 0xb2c314405580aa 0x7dc02c408d86fa 0x3b609382228187 0x1d6a083c3730c89) (w 0x6b638e870b12d6 0xdac43984d307f9 0x74e124807e8397 0x1fe03f82551441)))) (q (q (q (w 0x1dda0e5c3b10395 0x10043a441db90ee 0x1f7405d815283c3 0x186203fc07f0cae) (w 0x8400e801f0412 0x117c09b8416803b 0xd04049401f8802 0x1d64357871c8043)) (q (w 0x2522049c75b0e16 0x2ee1f0835b002e 0x114a09bc1f1061d 0xc5c366415391f6) (w 0x286418741f38e16 0x17ac100874883ef 0xdac02d80608413 0x1312030c4f3077e))) (q (q (w 0x826379862b0412 0x122113c2f30da1 0x77a024c48909ea 0x125a11ac0051246) (w 0x26ac1ad864b058e 0x7de15a81f6846f 0x1152104c2090319 0xcec2434249879a)) (q (w 0x4842e785a503b2 0x4840d8849c8243 0x122427a81f88243 0x7e610087208363) (w 0x16c074897f0169 0x92e1ee88668403 0x15a400e823903f1 0x1b426385eb101a)))))) (q (q (q (q (q (w 0x12e44108074803b 0x10e424480e903ce 0xae4cb802b03f3 0x11a426e819b082d) (w 0x5c1b283048337 0x93600e8218802f 0x66404882cd0521 0xdf448d839f02c2)) (q (w 0xb2c10582a1011e 0x5d420b8135082a 0x1d603a822884ab 0x16d4294825501e9) (w 0x36c15a81370412 0x740e6817504e6 0x1804351830e81eb 0x7406d817501ea))) (q (q (w 0xf7c1d283fa81eb 0x8a608c84ff06d6 0xf40a581b30849 0xe740ea40e181c2) (w 0xcc1ad414b8102 0x8520d9c28f023a 0xb9c07042158576 0x11e1b9804681c3)) (q (w 0xa3c194834907d1 0x2ce0f384f50166 0x9944d980f1044e 0x93c0ef81e70af2) (w 0x1414984f500da 0x64a078c21901ea 0x18040b0816511de 0x2dc09b822b048e)))) (q (q (q (w 0x3c4075822f039e 0x3d4002820910ee 0x77c0a640b780da 0x140e381b303ba) (w 0x2dc0d9c06d01ea 0x28642fd878283bb 0x584460819306e6 0x36c1878247080e)) (q (w 0x74c17281cf039a 0x1403680b703ba 0x122406540b781ea 0x3d407880eb0197) (w 0x5340ba40eb816e 0x6cc07540f193fe 0x1403f80b681d7 0x3ac06580f501d6))) (q (q (w 0x1c7203fc0f5016e 0x2426285eb0472 0x17ac11c8722816f 0x32e03f86fd098a) (w 0x2c61ec80b10cb5 0xffc23181770c41 0x32e012801d0196 0x47427b8293046d)) (q (w 0x1be40ef824f0d9e 0x1fc00e80050196 0x40400840b7816e 0x2c1b78a268197) (w 0xe7408d83950936 0x72075c4f707ba 0x2605b8009046a 0x2de0c982a702c1))))) (q (q (q (q (w 0xe741ca884d0399 0x3f4359410187ba 0xec41da8199016e 0x81c04780d506fe) (w 0x130409d82cb0ade 0x64c1b984d10b6e 0x9ac2d185bd0202 0xffc10581f10472)) (q (w 0x824126830f08c6 0x4f403f819d02ea 0x23c29640fd8012 0x64c1b981eb0b6e) (w 0x1bc10482b501d6 0xc3c135813700fe 0x240ba80fd049a 0x406004821881fb))) (q (q (w 0x67409e86490f25 0xc3c11c85bd039a 0x14004807f02ea 0x754488411b81fa) (w 0x3c209dc3dd073a 0x46c491822b0342 0x2407e80050202 0x74c00e400980fe)) (q (w 0x3c6012801d8012 0x180c04885cb0305 0xa842038475031e 0x1bc0e68071048a) (w 0xf7418787a902c2 0x2413c8025049a 0x3c409e807f033a 0x8ac0b2816080e3)))) (q (q (q (w 0x94038822f048e 0x82400480f1039e 0x4dc447824480e3 0x4f4012807f039a) (w 0x3c4038819306e6 0xb6c0e0812c80e3 0x8c409a837b06f2 0x16fc2b585290bae)) (q (w 0x28c30086030aea 0x1f641ff84630f0a 0x73c10582d7049a 0x1fc0ce800904f2) (w 0x3c40d281ef027a 0x158a048c02500e2 0x2440c9837307fe 0x1fc0ce8009039e))) (q (q (w 0x3c40d281ef027a 0x96104802500e2 0x7da00ec01d00d9 0x1e142fd819306e6) (w 0x91c0b080d9033a 0x8bc1158005039e 0x9400e817501ea 0x7fc002c00900fe)) (q (w 0xbec4fb80408013 0x2c02a839506c2 0x75450e806707ba 0x1a6a00ec005073a) (w 0x231c031402588c6 0x6ec08c88df137a 0x44c3fb8369001a 0x79c0da839d0b76))))))) (q (q (q (q (q (q (w 0x4fc0614041800a 0x1fe202ac0050286 0x1c6231806d8a0a 0x1fe00283b102a9) (w 0x107c31c847f0041 0xa340a7809b040a 0xdd43cc86b7036e 0x1e743c4851706ee)) (q (w 0x17ac2f885e90b02 0x860fa80ad0996 0x2cc03380dd0019 0x9c27a81ed0fee) (w 0x3600287e10526 0x20343f3807d0eb5 0x1401384c70bd6 0x240cd827480fb))) (q (q (w 0x26e47c80048123 0x208c04980ed0e15 0x259c3d74093901a 0xfcc0e4804b0272) (w 0x24c101835b022a 0x9b408685530136 0x9fc14a80390122 0x9943eb82b70206)) (q (w 0x1f9c3c4882309ba 0x131c2f585e9101a 0x13d414f887701b6 0x1400481e700fa) (w 0x115407d86e68187 0x1604154837b079a 0x171c406825904b6 0x3764b3813881b3)))) (q (q (q (w 0xb2c1be839d0096 0x24c0da89550f5e 0x9b4086855301b2 0x1e2441184dd0122) (w 0x17ac2f4880d0fce 0x36c03e80c3098e 0x14004829f10ee 0x12c46d81c280fb)) (q (w 0x1c6c1ea88568097 0x12049c187037a 0x442ff40c392ee 0x9dc0f280c112f6) (w 0x13d41ee87d900a6 0x141648027036a 0x6fc0d3820c8183 0xb24171827709ea))) (q (q (w 0xa8c02040d9800a 0x16041b987590ea2 0x1c3426581f50bd6 0x10638f84f5001a) (w 0x1d42060c39d0181 0x1c340fa80c1059e 0x21dc0208759004e 0x1403e87610e3e)) (q (w 0x64203ec7450083 0x3b600281e7023a 0x3c6002868b02dd 0x55c38c850113c1) (w 0x714514818707aa 0x1084239868b01e2 0x1ebc0988063028e 0x17a4406879d0a2e))))) (q (q (q (q (w 0x9c43b85eb0be2 0x1407680d703ce 0xcc10a40f18996 0x33438b4033823a) (w 0x146c145831f0e02 0x9c016803302ae 0x254040402d800a 0xe9411487b712f6)) (q (w 0xf7401384f506d6 0xa341554081800a 0x27b439b81510266 0x76c1bd87490dc2) (w 0x20438c870703ea 0xb401387af0f12 0x1e742f5880d1046 0x21dc07885e90be2))) (q (q (w 0xc7c38c402d800a 0x17a401681570a36 0x10403e802710ee 0x1d1c265800501b6) (w 0x86c38e402d8082 0x131c2f587e70e5a 0x1f64ee80048083 0x20639580210d89)) (q (w 0x13cc1b585a90465 0x28ec0418074812b 0x5ac23d810905f6 0xf741ce87d9072a) (w 0x12a405a407589e6 0x288c1fc811f02ba 0x27c18d80590312 0x13cc1068211058a)))) (q (q (q (w 0x36c43780050176 0x1a438b4059901a 0x1c0a034c7010e36 0x16403489530102) (w 0x208c04a804500ea 0x17c440687e70f3a 0x10403e84990bd6 0x131c06d8877005a)) (q (w 0x1ebc03d841280b3 0x1f9c40680db0e42 0x1f40204069800a 0xb244394081805a) (w 0x14279836b0762 0x1c5c4d680468107 0x1b6c361871b14c6 0x17c43ce84990e42))) (q (q (w 0x382023c5e90a2e 0x1cac3938099054e 0x254c43d86c50dba 0x17ac2e387e709ba) (w 0x17c43ce859b0abe 0x1d402385e90a2e 0x36c24c82170106 0x164016804110ee)) (q (w 0x11e2f8879d0102 0x1e240348a0b1465 0x16402385eb0bd2 0x11e2638005005a) (w 0x1663f389c50e31 0x36c02384cb0bd6 0x21443974047805a 0xb406d80470e3e)))))) (q (q (q (q (q (w 0x13cc00b814a805b 0x27441985fe802f 0x1c43ae4047800a 0x20343f380050eb2) (w 0xb426380698bd6 0xadc132877880e3 0x1427b82930116 0xb7c40e84ea8103)) (q (w 0xf7412f83950072 0x1b4c1ff80210eaa 0x13dc3b187230e22 0x203441185f10f3a) (w 0xec4018802d0bd6 0x1372010c00500e2 0x1c7c4ac83ff0122 0x17ac40688230fce))) (q (q (w 0x9201cc02d098e 0x2562f58083901a 0x842f583b10105 0xb40388081098e) (w 0x29404780888107 0x100c11e8213054a 0x88c44387770262 0x34408681250b1e)) (q (w 0x7d426e826500fe 0x20c367870d08c6 0xc401080391172 0x1c4040829f060e) (w 0x17ac40688230fce 0x86002802d098e 0x30c0658a3b0619 0xe743ec80730936)))) (q (q (q (w 0x1cfc0fa80c90eaa 0x13dc3b187230e22 0x24243654073800a 0x941ff81f5073a) (w 0xe7404a40838d82 0x1c2415880dc8113 0x4340b98553054e 0xb6c0d780d101aa)) (q (w 0x1e742eb84630ff2 0x20c04480958012 0x17a428b87890be2 0xe445c880d1046) (w 0x131c2f587e7053e 0x1f4016808100e6 0xc2a041c0710042 0xccc01e821d03b2))) (q (q (w 0x2a429d80f90b4a 0x137406a810d0a96 0x1c3439d846303ea 0x22e403e80830d9e) (w 0x208c01080730072 0x1f9c2eb87891012 0x17c42f485f3101a 0x20414f84c70bd6)) (q (w 0x86004802d00e2 0x1ce391821b0e65 0x1cba041c63f0d89 0x1f9c03940898c7e) (w 0x1ce01684c70bd6 0x1438f895900d9 0x961ce802480db 0xb6c0d783190e55))))) (q (q (q (q (w 0x17ac3f384630c7e 0x145c2f8879d0bae 0x20c40680250bd2 0x34404485eb0fce) (w 0x1f4039806d1172 0x1f9c406882300e2 0xb401084c70bd6 0x9601780048043)) (q (w 0xbe01680210e95 0x1d1c3a4835900ed 0x13dc1d28627022e 0x203404a86c880db) (w 0x1b43a387e71172 0x20343c485171046 0x131c2f585f10bd2 0x94040802f0072))) (q (q (w 0xa7c016802100e2 0xa4c045863c80db 0x1ce002811d09ee 0x1de38381f50cc5) (w 0x131c2f5811102ae 0x8403880730072 0x2a2041c29f005a 0x3543a38737001e)) (q (w 0x175c31387070d92 0x208c2f487890be2 0x17ac3f388b9101a 0xa7c01c806d0996) (w 0x1c40108081005e 0x1d2a007c083005a 0x1f9c39487190c7e 0xb400784c70bd6)))) (q (q (q (w 0xd540af400f8042 0x1f8417c878f0216 0x39c39640218912 0x10dc0108040805b) (w 0xf2433b4021801e 0x1c740fa875b03e6 0x17ac2f485170e16 0x8401881970992)) (q (w 0x1043a28005001e 0xf5c15887988043 0x13fc2448200805f 0xe6010836b001e) (w 0x250414e81030565 0x94c030835b016a 0x13cc0d1805b01ca 0x841b580390912))) (q (q (w 0x7f42c14021801e 0x9402387448073 0xb0c3bc40258c5e 0x1ac1938057009e) (w 0x13a4523818112ea 0x18bc0b3878f0fc2 0x960028253004a 0x9601280810e89)) (q (w 0x141cf80ff02a9 0x3540fa802e808f 0x1c2c0f986cd0e9e 0x1c743ae801b1172) (w 0x145c3c485eb0fce 0x131c2f988090bd2 0x140c05880de8037 0x7d416582230b02))))))))) (q (q (q (q (q (q (q (w 0x12c1be810d024a 0x654208827500fe 0xec403c80db0ef2 0x1e2428b80470036) (w 0x131c2f585e9101a 0x840128031053e 0x6e0028009001e 0x1c62017c0e50e89)) (q (w 0x1c1c0f0800703ea 0x9400d802f02ae 0x2532003c00f0042 0x99443d880d00a2) (w 0x1c26387790bd6 0x1c82003c0050042 0x1004048401b929a 0x36c20884dd0e42))) (q (q (w 0x1b440d586e68043 0x4c4047894d0e7a 0x96002820d041e 0x162017c00511f2) (w 0x11e3ea803181b6 0x6c2027c0670009 0x1912028c00500ca 0x12c372875b064a)) (q (w 0x16606d84110182 0x1d6c38581070e9d 0xa24373405b8dca 0x186004873d0da2) (w 0x264c32583ed13d1 0x213a032c4f50912 0x2e42c08179015e 0x19413f821f006e)))) (q (q (q (w 0x3e4030840d011a 0x16c0da804b03ea 0xbc29d854d00b2 0x994068810d0246) (w 0x104401084dd04da 0x20343f387891012 0x131c2f585e90be6 0x3c028829f01b6)) (q (w 0x50201bc005000e 0xf3411d405984fe 0x282c090876680b7 0x1de4010826d03ea) (w 0x175c3f3800f083a 0x10442f487890be2 0x36c26585eb101a 0x17ac406804b000a))) (q (q (w 0x3c0b889230996 0x6b2032c037053e 0x146408681330446 0x1b943ad802f1172) (w 0x1f9c3ae86330e3a 0x131c13285eb101a 0x1c01b80db0ef2 0x1674371402f80ca)) (q (w 0x19141bd822080cf 0x1842068067129a 0x7d429d854d01f2 0x94025810d0246) (w 0x1de4010826504da 0x1e243f38065053e 0x10442f988090bd2 0x1f426585eb101a))))) (q (q (q (q (w 0x36c007802f01d6 0x2252010c007006e 0x96149862f03d2 0xbe27a81f90091) (w 0x2c008830100b9 0x61c0198a2902d2 0x3a4013848907ba 0x19143834033800a)) (q (w 0xcc0ab87490dc2 0xbc3a280270e32 0x140108007001e 0x8340f082c0805f) (w 0x1406d877904ca 0x49a010c021005e 0x9c404982e904fe 0x254c26e86c30036))) (q (q (w 0x1e2428b804b13ba 0x17ac2f4880d0fce 0x13cc4cb802b098e 0x122401080db0082) (w 0x14004800f02e2 0xae0108046801f 0x202c361400f801e 0x160c04280870ac2)) (q (w 0x43416682230006 0x9c431481310266 0x1c5438b86db0036 0x21ec132880d0822) (w 0x131c2f587e709ba 0x1401080db000e 0x88c01c8002805f 0x25343148133059a)))) (q (q (q (w 0x9b439386dd021a 0x137443d802f12a6 0x17ac40687e70822 0x1c01080db098e) (w 0x1e24482248007 0x3e015800f0005 0x4ac09482490eed 0x6c233840105d2)) (q (w 0x20343bc887b0e2a 0xac00181710b8e 0x131c2f587e71456 0x2406d8021001e) (w 0xba402d80968037 0x254c1368a310802 0x1f9c2e381710036 0x21ec2f585e90006))) (q (q (w 0x3c3bc84c70056 0xe00480db0042 0x248c00284f70049 0x1b9412b86cc801f) (w 0x1b94120870a8037 0x1c1c12186c88043 0xae0188620804b 0x4fc17181e300c5)) (q (w 0xec40aa82c902b2 0x1b82017c00513ba 0x5141a6403193ca 0x71c00680b3051e) (w 0x287443f800b0052 0x1a4262400d800a 0x340398923006f 0xa4c34987e1140a)))))) (q (q (q (q (q (w 0x189c34b8578801b 0xa4c01b84f70116 0x34002892303da 0x242c03d85a0801b) (w 0x21dc06d8037800a 0x9bc165821c8073 0x1400484631216 0x13142f5880d0eba)) (q (w 0x5c4014807d0186 0xa6002803900a2 0xbb420082430da1 0xa40ad8463006e) (w 0x34001803900a2 0xa407687448053 0x55c03b85ea806f 0x1c643a28111098a))) (q (q (w 0x2a01cc029001a 0xa540bd817f122a 0x235c509820d052e 0x189c34b800509ee) (w 0xdc01480390e8a 0x2c01480248017 0x12005c003001a 0x84001400d825e)) (q (w 0x3603e800b001a 0x38c01840218e8a 0xc005800d0042 0x2c00d800d800a) (w 0x1a5c15b401b8006 0x13dc013808b009a 0x3431a82930036 0x2e002800b0006)))) (q (q (q (w 0x20d4016400d8056 0x1406d89dd0016 0x282c16c400d801a 0xc00684c50bd6) (w 0x12001c0050016 0x844002400b84ee 0x6e1068004801b 0x12010ca470009)) (q (w 0x2417440258312 0xa60f680048013 0x12015c08b0009 0x61400240318d4e) (w 0x9e0138004806f 0x1201cc0790009 0xc340024041836a 0x1605e8004808f))) (q (q (w 0x254a024c0030415 0xc10c404b91e2 0xf7401f804e809b 0x13d402680c1073a) (w 0x5b201fc003031a 0x4f406b819900be 0x5840568373039a 0x64c0268027034a)) (q (w 0x36202dc003007e 0x8ac0a481990762 0x4f4020816100b6 0x69401f819306e6) (w 0x634001804d004e 0x1f402640278006 0x1d43cf8624807f 0xec00b81a5018e))))) (q (q (q (q (w 0x101c3ec80a3007e 0x9c0e7813d039a 0x634001804d061e 0x540dc40178006) (w 0x16e40fd87b10156 0x101c4a684d10b62 0x9200ac2e706e6 0x9ec0de82ad0952)) (q (w 0x34079811f0636 0x11400a81310036 0x5c405d802f0332 0x73c06d81cd027a) (w 0x5c0c9804d004e 0xc3c10b803f02c2 0x9c0e540158006 0x88200dc04d09e6))) (q (q (w 0x253431481fd059a 0x66400c880d1186 0x126400a822b0036 0xdcc06d81cd027a) (w 0xfc0b080170326 0xc3a00ac003061e 0x31c0b080ad0026 0xdcc01381cf007e)) (q (w 0x73420380170326 0xc00a81a5027a 0x132009c003031a 0x28fc01840158082) (w 0x5401686010b6a 0x1f400180db039a 0x59c4ba8020802b 0x143f0862f0216)))) (q (q (q (w 0x4c244802905f2 0x4c0038218800b 0x23c1c240078006 0x88200bc25101a6) (w 0x18a41658017014e 0x66401e855b082e 0x1344cb822b0346 0x18042da85430b32)) (q (w 0x7340b080130436 0x73c18782b501b6 0x1c0c98015000a 0x16405f40058006) (w 0xcc0c98373006a 0x17c115823f009a 0x540b0801300a2 0xc00281a5056a))) (q (q (w 0x61c51e8046800f 0xd40c9839d0fb2 0x134187805f0502 0x58400381cf018e) (w 0xad40098489002a 0x5e0018005034a 0x1f640c381090021 0x17c14080350326)) (q (w 0x1c0e7804d061e 0x5c48c822b047e 0x122415a8005034a 0xc009801502c2) (w 0x17c480821a800b 0x1e00182b5061e 0x1600180050319 0x4600280030339))))))) (q (q (q (q (q (w 0x63402780570071 0x632009c003009a 0x25ec00640158006 0x7407780550936) (w 0xf740888015073a 0x14009821909ee 0xe942c3400d8006 0x1f840628163009a)) (q (w 0x4cc1bd81828027 0x171c187894d138e 0x69442485bd101a 0x73423a84070026) (w 0xc006822b027a 0xac15b40138022 0x5e00284f70526 0x5c0d2823f019d))) (q (q (w 0x28c02982df0016 0xe743ec80ef072a 0x4441878161002a 0x4c10c84f707ba) (w 0x4f40e6800d0456 0x60a005c0050006 0x171c46181fd03f6 0xc3c0a382af0b7a)) (q (w 0x73423a84070c5e 0x2c0c98373027a 0x3600880050006 0x13440c7818b0011) (w 0x1bc187805f02a6 0x4f40e68475080e 0x34005819306e6 0x2600280030022)))) (q (q (q (w 0xc0d2805f108d 0xdcc00680090022 0x4f40e6800b0326 0xa644a440098006) (w 0x43c14d89328017 0x1f40c6400d8016 0x1fa009c003009a 0x13400680130352)) (q (w 0x732006c003031a 0x16bc190401388ea 0x5e30182cb0bae 0x1ebc09880310319) (w 0xc3c31f86010b6a 0x4f42318009039e 0x12a00cc0110006 0x118c0e7863f002e))) (q (q (w 0xec418780030022 0x13407b813d07fe 0x8ac00480190086 0x6340028003001a) (w 0x254c187400d8006 0xb9c40d85bd0fce 0x67c0a3813b0326 0x73c03e8045006e)) (q (w 0x66409e84630012 0x2c026800d020a 0x2e00280110006 0x73c18780131321) (w 0x54005822b08c6 0x440018009027a 0x974094817c8017 0x175c2be87af05b6))))) (q (q (q (q (w 0x17ec0e885b50b7e 0x152411686010c06 0x17c31f82690502 0x240e7813d061e) (w 0x124231800b034a 0x732004c0030022 0xdcc18e400b8006 0x69415a80eb0326)) (q (w 0xc1878161001e 0x3440b98009000a 0x99404d830f1172 0x11e423b83150432) (w 0xc00880490016 0x3c10c400d800a 0x17c00280090006 0xad40c983730a52))) (q (q (w 0x3ac10c40138006 0xc00686010026 0x92c10c400d8012 0xc3a009c0090006) (w 0xc00681cf0c7e 0x7c0eb40178022 0x94c0b0822b0156 0x11dc18780070062)) (q (w 0xdcc00681cf08f2 0x253409886050326 0x4c00b86010b6a 0xc00580110092) (w 0x236c02540078012 0xad410c839d061e 0x2009c0db0006 0xc3c0fe8031016e)))) (q (q (q (w 0x2c001847908ee 0x4c409582cd0022 0x14cc294894d0c52 0xdcc00b86010b6a) (w 0x1c0cc80130326 0xc00681cf056a 0xc0c680db0016 0x3ac00981ce8003)) (q (w 0xc00480150432 0x172c05580a0800f 0x18fc0b086030c0a 0x400781cf00fa) (w 0x5400382190326 0x24001830f056a 0x8a002c0050022 0x17242d1807d016e))) (q (w 0x1402f85290b02 0x64c1b98001061e 0xad400a80070432 0x36c024800b0006) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h44 h45 h46 h50 h52 h58 h59 h61 h62 h63 h64 h92 h114 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475980 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1274,(R u57 (R u50 Z2493 50) 57),Z3876⟩,⟨(R u71 (R u70 Z345 70) 71),Z1535,Z2819,Z3973⟩,⟨(R u71 Z717 71),Z1789,Z3317,(R Z4063 u93 93)⟩,⟨(R Z998 u92 92),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3596,(R Z998 u92 92)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1346 u59 59),(R (R Z2616 u52 52) u59 59),(R Z3911 u93 93)⟩,⟨Z469,(R Z1609 u64 64),(R Z2883 u64 64),(R Z3993 u42 42)⟩,⟨Z787,Z1851,Z3373,(R (R Z4085 u93 93) u117 117)⟩,⟨(R u70 Z1097 70),Z2252,Z3716,(R u70 Z1097 70)⟩⟩,⟨⟨Z187,Z1384,Z2690,Z3932⟩,⟨Z512,(R u1 Z1644 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4017⟩,⟨Z876,(R u7 Z1978 7),Z3427,Z4110⟩,⟨(R u71 Z1146 71),Z2268,Z3789,(R u71 Z1146 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1452 u61 61),(R u62 Z2762 62),Z3953⟩,⟨(R Z574 u92 92),Z1748,(R u127 Z3246 127),(R Z4037 u42 42)⟩,⟨Z933,Z2039,Z3517,(R Z4153 u117 117)⟩,⟨Z1200,(R u127 Z2416 127),Z3839,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1293 u58 58),(R u57 Z2502 57),Z3896⟩,⟨Z391,Z1540,(R u127 Z2837 127),Z3981⟩,⟨(R u71 Z729 71),Z1800,Z3321,Z4067⟩,⟨(R Z1003 u92 92),Z2185,Z3616,(R Z1003 u92 92)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z1371 u89 89) u92 92) u123 123),Z2639,Z3916⟩,⟨Z480,Z1616,Z2891,(R Z3999 u48 48)⟩,⟨(R u1 Z798 1),(R u70 Z1935 70),Z3380,(R Z4091 u42 42)⟩,⟨(R u70 Z1103 70),Z2256,Z3722,(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 Z256 6),Z1388,(R Z2694 u114 114),Z3940⟩,⟨Z522,(R (R Z1687 u105 105) u113 113),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4021 u42 42)⟩,⟨Z903,(R u71 Z1993 71),Z3467,(R (R Z4118 u42 42) u117 117)⟩,⟨(R u71 Z1156 71),(R u46 (R u45 Z2277 45) 46),Z3805,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z311 71),(R u62 Z1485 62),(R u62 (R u50 Z2771 50) 62),(R Z3957 u42 42)⟩,⟨(R u45 Z596 45),Z1760,(R u127 (R u125 Z3253 125) 127),Z4045⟩,⟨Z942,Z2051,Z3564,(R Z4159 u117 117)⟩,⟨Z1210,(R Z2430 u109 109),Z3858,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1319 u89 89) u92 92) u122 122),(R u50 Z2548 50),Z3901⟩,⟨Z424,Z1566,(R u127 Z2841 127),Z3985⟩,⟨(R (R Z761 u14 14) u48 48),Z1826,Z3331,Z4073⟩,⟨(R Z1025 u5 5),(R (R Z2195 u44 44) u59 59),Z3637,(R Z1025 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1376,(R (R Z2644 u113 113) u123 123),Z3920⟩,⟨Z493,Z1629,Z2906,(R Z4005 u117 117)⟩,⟨Z845,(R u70 Z1947 70),Z3388,(R Z4097 u117 117)⟩,⟨(R u7 Z1118 7),Z2260,Z3775,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z273 70),Z1392,(R Z2721 u61 61),Z3945⟩,⟨(R Z550 u44 44),Z1720,Z3095,(R Z4027 u117 117)⟩,⟨Z916,(R u71 Z2002 71),Z3489,Z4126⟩,⟨Z1172,(R u46 (R u45 Z2285 45) 46),Z3825,Z1172⟩⟩,⟨⟨Z315,(R u62 Z1496 62),(R (R Z2805 u114 114) u126 126),(R Z3963 u48 48)⟩,⟨(R u70 Z673 70),Z1774,(R u127 Z3297 127),Z4051⟩,⟨Z951,Z2061,Z3572,Z951⟩,⟨(R u57 Z1223 57),Z2470,Z3862,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨Z35,Z1330,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3907⟩,⟨Z457,(R u127 Z1578 127),Z2859,Z3989⟩,⟨Z775,Z1847,Z3339,(R (R Z4079 u42 42) u93 93)⟩,⟨(R u6 Z1073 6),(R (R Z2220 u105 105) u123 123),Z3654,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1380,Z2680,Z3928⟩,⟨Z504,(R Z1636 u92 92),Z2910,Z4009⟩,⟨(R u50 Z860 50),(R u7 Z1967 7),Z3413,(R Z4105 u48 48)⟩,⟨(R u7 Z1129 7),Z2264,Z3783,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1429,(R u50 Z2754 50),Z3949⟩,⟨Z554,(R Z1743 u114 114),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4033⟩,⟨Z926,Z2011,Z3501,(R Z4141 u48 48)⟩,⟨Z1184,(R u45 Z2395 45),Z3830,Z1184⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1519,Z2810,(R Z3969 u117 117)⟩,⟨(R u7 Z694 7),Z1780,Z3307,Z4057⟩,⟨(R Z977 u52 52),(R u57 (R u45 Z2081 45) 57),Z3578,(R Z977 u52 52)⟩,⟨(R u57 Z1232 57),(R Z2485 u110 110),Z3868,(R u57 Z1232 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1280,(R u57 (R u50 Z2496 50) 57),Z3877⟩,⟨(R u1 Z370 1),Z1536,(R Z2830 u63 63),Z3974⟩,⟨(R u71 Z720 71),Z1795,Z3318,Z4064⟩,⟨(R Z999 u92 92),(R (R Z2167 u105 105) u122 122),Z3602,(R Z999 u92 92)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1347 u59 59),(R (R Z2618 u52 52) u59 59),(R Z3912 u93 93)⟩,⟨Z474,(R Z1610 u64 64),(R (R Z2884 u52 52) u64 64),(R Z3994 u42 42)⟩,⟨Z789,(R u45 Z1866 45),Z3375,(R Z4086 u93 93)⟩,⟨(R u70 Z1099 70),Z2253,Z3718,(R u70 Z1099 70)⟩⟩,⟨⟨Z188,Z1385,Z2691,Z3933⟩,⟨Z516,(R u1 Z1647 1),Z3052,(R Z4018 u93 93)⟩,⟨Z882,Z1979,Z3434,(R Z4113 u42 42)⟩,⟨(R u71 Z1150 71),Z2269,Z3792,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1454 u61 61),(R u62 (R u50 Z2764 50) 62),Z3954⟩,⟨(R Z577 u92 92),Z1749,(R u127 Z3247 127),Z4038⟩,⟨Z935,Z2042,Z3521,Z4154⟩,⟨Z1202,(R u127 Z2418 127),Z3840,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1312,(R u57 Z2503 57),Z3897⟩,⟨(R u65 Z396 65),Z1545,Z2838,Z3982⟩,⟨(R u71 Z730 71),Z1812,Z3325,(R Z4069 u48 48)⟩,⟨Z1013,(R (R Z2191 u44 44) u59 59),Z3619,Z1013⟩⟩,⟨⟨Z88,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R Z2641 u113 113) u123 123),(R Z3917 u42 42)⟩,⟨Z481,Z1621,Z2892,(R Z4000 u48 48)⟩,⟨(R u1 Z800 1),(R u70 Z1938 70),Z3382,Z4092⟩,⟨Z1105,Z2257,Z3724,Z1105⟩⟩,⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),Z1389,(R Z2695 u114 114),Z3941⟩,⟨Z526,Z1693,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4022⟩,⟨Z905,(R u71 Z1994 71),Z3470,(R Z4119 u42 42)⟩,⟨Z1163,(R u46 (R u45 Z2278 45) 46),Z3806,Z1163⟩⟩,⟨⟨(R u71 Z312 71),(R u62 Z1488 62),(R (R (R Z2800 u114 114) u117 117) u126 126),(R Z3958 u42 42)⟩,⟨(R u45 Z599 45),Z1763,(R u127 (R Z3262 u123 123) 127),Z4048⟩,⟨Z945,Z2054,Z3566,Z4162⟩,⟨Z1212,Z2466,Z3859,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1320 u89 89) u122 122),(R u50 Z2560 50),Z3903⟩,⟨(R (R Z446 u14 14) u42 42),(R u127 Z1567 127),(R u127 Z2849 127),Z3986⟩,⟨(R (R Z763 u14 14) u48 48),Z1828,Z3333,Z4074⟩,⟨(R Z1027 u5 5),Z2214,Z3647,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1377,(R (R Z2646 u113 113) u123 123),(R Z3923 u48 48)⟩,⟨Z500,Z1633,Z2907,(R Z4006 u117 117)⟩,⟨(R u50 Z849 50),(R u70 Z1950 70),Z3390,Z4098⟩,⟨(R u7 Z1120 7),Z2261,Z3776,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1393,(R Z2722 u61 61),Z3946⟩,⟨(R Z551 u44 44),Z1721,(R (R Z3099 u122 122) u123 123),Z4028⟩,⟨Z919,(R u71 Z2003 71),Z3491,(R Z4127 u117 117)⟩,⟨Z1176,(R u45 Z2291 45),Z3827,Z1176⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u62 Z1499 62),Z2806,(R Z3964 u48 48)⟩,⟨(R u70 Z676 70),Z1775,(R u127 Z3298 127),(R Z4052 u42 42)⟩,⟨(R Z974 u52 52),(R u57 (R u45 Z2076 45) 57),Z3574,(R Z974 u52 52)⟩,⟨(R u57 Z1226 57),(R Z2482 u110 110),Z3863,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1336,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3908⟩,⟨Z459,(R u127 Z1579 127),(R (R Z2880 u52 52) u64 64),Z3990⟩,⟨Z777,Z1848,Z3341,(R Z4080 u93 93)⟩,⟨(R u6 Z1074 6),(R (R Z2222 u105 105) u123 123),Z3656,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1381,Z2681,(R Z3929 u117 117)⟩,⟨Z506,Z1637,(R u57 Z2926 57),Z4010⟩,⟨(R u50 Z863 50),(R u7 Z1968 7),Z3415,Z4107⟩,⟨(R u7 Z1130 7),Z2265,Z3784,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 Z285 7),Z1430,(R u62 Z2755 62),Z3950⟩,⟨Z557,(R Z1744 u114 114),(R u62 (R u46 Z3178 46) 62),(R Z4034 u93 93)⟩,⟨Z928,Z2017,Z3505,(R (R Z4142 u48 48) u117 117)⟩,⟨Z1194,Z2413,Z3833,Z1194⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1531 u93 93) u126 126),Z2812,(R Z3970 u117 117)⟩,⟨(R u7 Z695 7),Z1783,Z3308,(R Z4058 u117 117)⟩,⟨Z978,(R u57 (R u45 Z2083 45) 57),Z3579,Z978⟩,⟨(R u57 Z1234 57),Z2486,Z3873,(R u57 Z1234 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1291 u58 58),(R u57 (R u50 Z2497 50) 57),Z3879⟩,⟨(R u1 Z376 1),Z1537,(R Z2831 u63 63),Z3979⟩,⟨(R u71 Z721 71),Z1798,Z3319,Z4065⟩,⟨(R Z1001 u92 92),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3613,(R Z1001 u92 92)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1365,(R (R Z2619 u52 52) u59 59),Z3913⟩,⟨Z477,(R Z1612 u64 64),(R (R Z2885 u52 52) u64 64),Z3995⟩,⟨Z792,(R u45 Z1869 45),Z3376,(R Z4087 u93 93)⟩,⟨(R u70 Z1100 70),Z2254,Z3719,(R u70 Z1100 70)⟩⟩,⟨⟨Z189,Z1386,Z2692,Z3934⟩,⟨Z519,(R u65 Z1670 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4019⟩,⟨(R Z894 u114 114),(R u71 Z1988 71),Z3437,(R (R Z4115 u42 42) u48 48)⟩,⟨(R u71 Z1153 71),Z2273,Z3801,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1481,(R u50 Z2766 50),Z3955⟩,⟨(R Z578 u92 92),Z1752,(R u127 (R u125 Z3251 125) 127),(R Z4040 u48 48)⟩,⟨Z937,Z2045,Z3546,Z4155⟩,⟨Z1204,(R u127 Z2425 127),Z3841,Z1204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1317 u89 89) u92 92) u122 122),(R u57 Z2505 57),Z3899⟩,⟨(R (R Z417 u89 89) u105 105),Z1546,Z2839,Z3983⟩,⟨Z739,(R (R Z1823 u44 44) u52 52),Z3326,Z4071⟩,⟨Z1019,(R (R Z2193 u44 44) u59 59),Z3620,Z1019⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1373 u92 92) u123 123),(R (R Z2642 u113 113) u123 123),(R Z3918 u42 42)⟩,⟨Z484,Z1622,Z2895,Z4003⟩,⟨(R u1 Z806 1),(R u70 Z1941 70),Z3384,(R Z4094 u48 48)⟩,⟨Z1110,Z2258,Z3756,Z1110⟩⟩,⟨⟨(R u70 Z271 70),Z1390,(R Z2696 u114 114),Z3943⟩,⟨Z527,(R u50 Z1696 50),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R Z4024 u48 48)⟩,⟨Z907,(R u71 Z1999 71),Z3472,(R Z4120 u42 42)⟩,⟨Z1168,(R u46 (R u45 Z2281 45) 46),Z3823,Z1168⟩⟩,⟨⟨(R u71 Z313 71),(R u62 Z1490 62),(R (R (R Z2801 u114 114) u117 117) u126 126),Z3959⟩,⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z1768,(R u127 Z3295 127),(R Z4049 u93 93)⟩,⟨Z947,Z2059,Z3568,Z947⟩,⟨Z1213,Z2468,Z3860,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1321 u92 92) u122 122),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3904⟩,⟨Z450,(R u127 Z1569 127),(R u127 Z2850 127),(R Z3987 u93 93)⟩,⟨Z768,Z1837,Z3335,(R Z4077 u93 93)⟩,⟨Z1057,(R (R Z2217 u105 105) u123 123),Z3652,Z1057⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1378,Z2678,(R Z3924 u48 48)⟩,⟨Z501,(R Z1634 u92 92),Z2908,Z4007⟩,⟨(R u50 Z854 50),Z1958,Z3403,Z4099⟩,⟨(R u7 Z1126 7),Z2262,Z3778,(R u7 Z1126 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1394,(R Z2725 u61 61),Z3947⟩,⟨(R Z552 u44 44),Z1724,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4029⟩,⟨Z921,(R u71 Z2004 71),Z3498,Z4128⟩,⟨Z1178,Z2382,Z3828,Z1178⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1502 u14 14),Z2807,Z3967⟩,⟨Z686,Z1777,(R u127 Z3299 127),Z4053⟩,⟨(R Z975 u52 52),(R u57 Z2078 57),Z3575,(R Z975 u52 52)⟩,⟨(R u57 Z1229 57),(R Z2483 u110 110),Z3864,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1344 u59 59),Z2594,Z3909⟩,⟨Z463,(R Z1581 u93 93),(R (R Z2881 u52 52) u64 64),Z3991⟩,⟨Z784,Z1849,Z3353,(R (R Z4082 u48 48) u93 93)⟩,⟨(R u6 Z1077 6),Z2250,Z3680,(R u6 Z1077 6)⟩⟩,⟨⟨Z161,Z1382,Z2682,(R Z3930 u117 117)⟩,⟨Z507,(R Z1638 u92 92),(R u57 Z2927 57),Z4015⟩,⟨Z866,(R u7 Z1976 7),Z3417,(R Z4108 u117 117)⟩,⟨(R u71 Z1142 71),Z2266,Z3786,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1450 u61 61),(R u62 (R u50 Z2758 50) 62),(R Z3951 u93 93)⟩,⟨Z560,(R Z1745 u114 114),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4035⟩,⟨Z929,(R (R Z2035 u38 38) u48 48),Z3509,(R Z4143 u48 48)⟩,⟨Z1196,(R u127 Z2414 127),Z3835,Z1196⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z1532 u93 93) u126 126),Z2813,Z3971⟩,⟨(R u7 Z704 7),Z1784,Z3309,Z4059⟩,⟨Z981,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3589,Z981⟩,⟨(R u57 Z1235 57),(R Z2487 u110 110),Z3874,(R u57 Z1235 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1292 u58 58),(R u57 Z2499 57),Z3881⟩,⟨(R u1 Z382 1),Z1539,(R Z2832 u63 63),Z3980⟩,⟨(R u71 Z726 71),Z1799,Z3320,(R Z4066 u42 42)⟩,⟨(R Z1002 u92 92),Z2170,Z3615,(R Z1002 u92 92)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z1370 u89 89) u92 92) u123 123),Z2627,Z3914⟩,⟨Z478,(R Z1613 u64 64),Z2888,Z3996⟩,⟨(R u1 Z795 1),(R (R (R Z1902 u69 69) u109 109) u117 117),Z3378,Z4090⟩,⟨(R u70 Z1102 70),Z2255,Z3721,(R u70 Z1102 70)⟩⟩,⟨⟨Z190,Z1387,Z2693,Z3939⟩,⟨Z521,(R u65 Z1673 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4020⟩,⟨Z898,(R u71 Z1991 71),Z3439,(R Z4117 u42 42)⟩,⟨(R u71 Z1155 71),Z2274,Z3803,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1482,(R u62 Z2768 62),Z3956⟩,⟨(R Z579 u92 92),Z1754,(R u127 (R u125 Z3252 125) 127),(R Z4043 u117 117)⟩,⟨Z939,Z2048,Z3563,(R Z4158 u117 117)⟩,⟨Z1207,(R u127 Z2427 127),Z3854,Z1207⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1318 u89 89) u92 92) u122 122),(R u57 Z2506 57),Z3900⟩,⟨Z421,Z1565,(R u127 Z2840 127),Z3984⟩,⟨Z745,(R (R Z1824 u44 44) u52 52),Z3328,(R Z4072 u117 117)⟩,⟨Z1022,(R (R Z2194 u44 44) u59 59),Z3635,Z1022⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1374 u89 89) u123 123),(R Z2643 u113 113),Z3919⟩,⟨Z490,Z1627,Z2897,Z4004⟩,⟨(R u65 Z821 65),(R u70 Z1944 70),Z3385,Z4096⟩,⟨(R u7 Z1116 7),Z2259,Z3763,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z272 70),Z1391,(R Z2697 u114 114),Z3944⟩,⟨Z535,(R (R Z1715 u38 38) u42 42),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4026⟩,⟨Z913,(R u71 Z2000 71),Z3488,(R Z4124 u48 48)⟩,⟨Z1170,(R u46 (R u45 Z2283 45) 46),Z3824,Z1170⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u62 Z1494 62),(R (R (R Z2804 u114 114) u117 117) u126 126),Z3960⟩,⟨(R u70 Z670 70),Z1773,(R u127 Z3296 127),Z4050⟩,⟨Z950,Z2060,Z3570,Z950⟩,⟨(R u57 Z1220 57),Z2469,Z3861,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1322,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3906⟩,⟨Z451,(R u127 Z1570 127),(R Z2855 u117 117),(R Z3988 u93 93)⟩,⟨Z771,Z1841,Z3337,(R Z4078 u93 93)⟩,⟨(R u6 Z1069 6),(R (R Z2219 u105 105) u123 123),Z3653,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1379,Z2679,Z3927⟩,⟨Z503,(R Z1635 u92 92),Z2909,Z4008⟩,⟨(R u50 Z858 50),(R u7 Z1965 7),Z3412,(R Z4102 u42 42)⟩,⟨(R u7 Z1127 7),Z2263,Z3780,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z279 70),Z1395,Z2753,Z3948⟩,⟨(R Z553 u44 44),Z1730,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4032⟩,⟨Z925,Z2005,Z3500,Z4129⟩,⟨Z1181,(R u45 Z2393 45),Z3829,Z1181⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1518,Z2809,Z3968⟩,⟨(R u7 Z691 7),Z1778,(R u127 Z3300 127),(R Z4055 u48 48)⟩,⟨(R Z976 u52 52),(R u57 Z2080 57),Z3577,(R Z976 u52 52)⟩,⟨(R u57 Z1231 57),(R Z2484 u110 110),Z3866,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1345 u59 59),(R (R Z2615 u52 52) u59 59),Z3910⟩,⟨Z466,Z1587,(R Z2882 u52 52),Z3992⟩,⟨Z786,Z1850,Z3372,(R Z4084 u93 93)⟩,⟨(R u70 Z1095 70),Z2251,Z3696,(R u70 Z1095 70)⟩⟩,⟨⟨Z162,Z1383,Z2683,Z3931⟩,⟨Z510,(R Z1639 u92 92),(R u57 Z2928 57),Z4016⟩,⟨Z873,(R u7 Z1977 7),Z3424,Z4109⟩,⟨(R u71 Z1144 71),Z2267,Z3787,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1451 u61 61),(R u50 Z2760 50),(R Z3952 u93 93)⟩,⟨Z562,Z1746,(R u127 (R u125 Z3241 125) 127),Z4036⟩,⟨Z931,Z2038,Z3512,(R Z4144 u48 48)⟩,⟨Z1198,Z2415,Z3837,Z1198⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1534,Z2818,Z3972⟩,⟨Z709,Z1786,Z3310,Z4060⟩,⟨Z990,(R (R Z2165 u105 105) u110 110),Z3591,Z990⟩,⟨Z1269,(R u57 (R u50 Z2490 50) 57),Z3875,Z1269⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
