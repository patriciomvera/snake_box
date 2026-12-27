import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2476082 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080021528) (lf 155653) (lf 155653)) (lf 15906218155) (lf 1695823) (lf 140203773386943)) (node (node (lf 1319057) (lf 128655746220096) (lf 1319057) (lf 1319057)) (lf 105015642742935) (lf 136354476007624) (lf 3309863)) (node (lf 1946378261) (lf 139101174472861) (lf 140202833862871) (lf 3391851)) (node (lf 3557138469) (lf 1613893) (lf 1024109) (lf 2031749))) (node (node (node (lf 172037) (lf 12886278208) (lf 172037) (lf 172037)) (lf 7449600047) (lf 8781650092566125297862) (lf 1157564759124213952)) (node (node (lf 3556941843) (lf 16644751446) (lf 3556941843) (lf 3556941843)) (lf 136901614297257) (lf 120960977551514) (lf 3178809)) (node (lf 2214846491) (lf 69823216705567) (lf 12986944728738600452128) (lf 3449251)) (node (lf 100617059360931) (lf 118211393151171) (lf 131407411994831) (lf 12885426183))) (node (node (node (lf 1188959098322862084) (lf 123157382692916) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 106114751783081) (lf 6241804357) (lf 3178761)) (node (node (lf 118208171532435) (lf 16913318012) (lf 118208171532435) (lf 118208171532435)) (lf 105016045559963) (lf 139103322218715) (lf 3162439)) (node (lf 14966579355) (lf 140200551866543) (lf 811077) (lf 3539327)) (node (lf 828759099802157192) (lf 1663051) (lf 811091) (lf 16912449543))) (node (node (node (lf 647185) (lf 139650191573046) (lf 647185) (lf 647185)) (lf 11363464596172608782372) (lf 122060287959238) (lf 3195157)) (node (lf 50031738724379) (lf 35738221977629) (lf 53332690001951) (lf 3408215)) (node (lf 123708011454621) (lf 7121298999747529801888) (lf 13355938164705535475754) (lf 12483338298)) (node (lf 837765199746654370) (lf 6241755211) (lf 1711436585126035516) (lf 14362001425)))) (node (node (node (node (lf 1204357) (lf 1638424) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 5302214727) (lf 1153061708313116862)) (node (node (lf 1543675923) (lf 14362935382) (lf 1543675923) (lf 1543675923)) (lf 855785096552431766) (lf 52232909905947) (lf 3309867)) (node (lf 4093878293) (lf 1564735) (lf 122610245099727) (lf 3539307)) (node (lf 6641602578041397330052) (lf 112713432342723) (lf 139104127639757) (lf 17046741118))) (node (node (node (lf 1220741) (lf 15033761888) (lf 1220741) (lf 1220741)) (lf 16040468655) (lf 12396644407632502292496) (lf 3195139)) (node (node (lf 83417800140907063963435012) (lf 15436824666) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136902151184553) (lf 68725987057755) (lf 3522875)) (node (lf 2080595991) (lf 106115691405495) (lf 141302345474265) (lf 3391869)) (node (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 140203773452495) (lf 14362001415))) (node (node (node (lf 368657) (lf 138550545711156) (lf 368657) (lf 368657)) (lf 864788446778294416) (lf 1531272257321074708) (lf 3195149)) (node (node (lf 963857191810515078) (lf 139653681234026) (lf 963857191810515078) (lf 963857191810515078)) (lf 855787295844155546) (lf 139103322218701) (lf 3195211)) (node (lf 8191210140627843104918) (lf 7084410014100092207262) (lf 565285) (lf 139269)) (node (lf 58827831894059) (lf 12175256455500821782594) (lf 2072825) (lf 196625))) (node (node (node (lf 1433735) (lf 119859250413626) (lf 1433735) (lf 1433735)) (lf 11363464596172608667668) (lf 122060220711062) (lf 3375385)) (node (lf 10404368998033204142098) (lf 68723570810925) (lf 69825364451415) (lf 3391835)) (node (lf 2617548835) (lf 9445602264933327044768) (lf 131407546245291) (lf 1638533)) (node (lf 3288703019) (lf 7315628109) (lf 141304224653533) (lf 15033573472)))) (node (node (node (node (lf 1335431) (lf 1884184) (lf 1335431) (lf 1335431)) (lf 3288719403) (lf 7449862223) (lf 141304359002305)) (node (node (lf 3422740499) (lf 15705112682) (lf 3422740499) (lf 3422740499)) (lf 31339772813337) (lf 12765561280206010400794) (lf 3424565)) (node (lf 12684861595) (lf 69823350956091) (lf 140202699612319) (lf 3482023)) (node (lf 1368103) (lf 1630279) (lf 138554371571884) (lf 1376263))) (node (node (node (lf 188423) (lf 16912810108) (lf 188423) (lf 188423)) (lf 12819226791) (lf 1008921229322190992) (lf 3293443)) (node (node (lf 47830433718291) (lf 139652607492186) (lf 47830433718291) (lf 47830433718291)) (lf 33539064487979) (lf 6510321741) (lf 3350935)) (node (lf 6375596055) (lf 106115691372719) (lf 9445746397716005126304) (lf 3506557)) (node (lf 101716168335525) (lf 114912455614601) (lf 1076488969238724782) (lf 15033171975))) (node (node (node (lf 1286289) (lf 13423263798) (lf 1286289) (lf 1286289)) (lf 3557187603) (lf 12617996333166656897094) (lf 3326221)) (node (lf 31338296188951) (lf 35738222026805) (lf 1135028616763637916) (lf 3244369)) (node (lf 53330676293663) (lf 1581121) (lf 15973802150) (lf 1089560)) (node (lf 102816082665643) (lf 129207314784459) (lf 17249018041) (lf 12080021521))) (node (node (node (lf 1695919) (lf 16644522042) (lf 1695919) (lf 1695919)) (lf 34638307680279) (lf 53332287348761) (lf 3522841)) (node (lf 120409073885339) (lf 106115557187757) (lf 69825364418639) (lf 3342687)) (node (lf 3422904355) (lf 5033730115) (lf 130857723322538) (lf 14630821978)) (node (lf 3288703013) (lf 15906480331) (lf 69826438225983) (lf 15704662122)))) (node (node (node (node (lf 1597603) (lf 17046683672) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 16040714443) (lf 141304224751841)) (node (node (lf 84672462880915) (lf 119861129461846) (lf 84672462880915) (lf 84672462880915)) (lf 101717107974313) (lf 122610245001371) (lf 3408183)) (node (lf 12684861589) (lf 69823350956079) (lf 9371954918370892693662) (lf 3473779)) (node (lf 127004935774371) (lf 127007083520195) (lf 7449960495) (lf 12214255623))) (node (node (node (lf 1237127) (lf 105565196386356) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 680003) (lf 3449251)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 11584834534455804051498) (lf 8389369933) (lf 3522881)) (node (lf 12819112095) (lf 140200686117023) (lf 811075) (lf 3408255)) (node (lf 828759099802173604) (lf 936859236700815496) (lf 909361) (lf 15704342535))) (node (node (node (lf 1679533) (lf 15436529718) (lf 1679533) (lf 1679533)) (lf 3959840803) (lf 12617996332616565440534) (lf 3260687)) (node (lf 84628054252196339615170568) (lf 68723570860085) (lf 53332690034767) (lf 3424597)) (node (lf 87045020344130017658339344) (lf 11806208975238511067168) (lf 1925227) (lf 12080685108)) (node (lf 102816082649251) (lf 981897982156300482) (lf 208915598770268) (lf 12482723857))) (node (node (node (lf 270353) (lf 117660629778496) (lf 270353) (lf 270353)) (lf 11437233557518980268054) (lf 136903762043081) (lf 3178785)) (node (lf 120409073868947) (lf 139100906021045) (lf 123710025195727) (lf 3490145)) (node (lf 11476983971) (lf 13356277955) (lf 1941613) (lf 1884293)) (node (lf 7315365933) (lf 14832738501) (lf 1720444884026638398) (lf 16912621692))))) (node (node (node (node (node (lf 548883) (lf 12214255640) (lf 548883) (lf 548883)) (lf 11879686309) (lf 5436465223) (lf 140754603065566)) (node (node (lf 1450129) (lf 16644571200) (lf 1450129) (lf 1450129)) (lf 104465954168998) (lf 1794139) (lf 3162411)) (node (lf 2214830101) (lf 9298023808194401697964) (lf 123710025162911) (lf 3441003)) (node (lf 95119098552483) (lf 5167947843) (lf 892973) (lf 16912449541))) (node (node (node (lf 303109) (lf 1638568) (lf 303109) (lf 303109)) (lf 91277957943850287122169894) (lf 1712209) (lf 1157563659344150720)) (node (node (lf 1946361877) (lf 138552827412566) (lf 1946361877) (lf 1946361877)) (lf 106115288703145) (lf 122060489179290) (lf 3359035)) (node (lf 2214846487) (lf 69823216672815) (lf 12986944728738332016672) (lf 3187075)) (node (lf 127005338427555) (lf 127007486173379) (lf 131407411994799) (lf 12886007872))) (node (node (node (lf 756683911430455428) (lf 15436513332) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751766697) (lf 6241804309) (lf 3211529)) (node (node (lf 118209782145171) (lf 17047535742) (lf 118209782145171) (lf 118209782145171)) (lf 105015911211163) (lf 123709890977949) (lf 3211591)) (node (lf 12819095703) (lf 140200551866527) (lf 811045) (lf 57349)) (node (lf 1400875) (lf 58829979623499) (lf 811059) (lf 16912539772))) (node (node (node (lf 253959) (lf 105565599039546) (lf 253959) (lf 253959)) (lf 11363464596172608782356) (lf 122060287959190) (lf 3277077)) (node (lf 50031738740763) (lf 68723839311925) (lf 69825498701903) (lf 3424599)) (node (lf 864779649745649808) (lf 9445602264933595545776) (lf 13355938164705535279146) (lf 12885426181)) (node (lf 1053937981860438178) (lf 5436448837) (lf 1711436585126035516) (lf 14362484822)))) (node (node (node (node (lf 1335429) (lf 14362001432) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 7449731147) (lf 140203706269886)) (node (node (lf 1812111379) (lf 14631370842) (lf 1812111379) (lf 1812111379)) (lf 104465886920854) (lf 52232909840411) (lf 3457327)) (node (lf 6241624093) (lf 35738356244535) (lf 140202699612375) (lf 3285391)) (node (lf 810740302977712260) (lf 109964384813188) (lf 139104127639725) (lf 1187847))) (node (node (node (lf 1351813) (lf 1884328) (lf 1351813) (lf 1351813)) (lf 11745452199) (lf 123709085573321) (lf 3219847)) (node (node (lf 85771907383428) (lf 128657491050586) (lf 85771907383428) (lf 85771907383428)) (lf 1531963) (lf 6241869901) (lf 3277117)) (node (lf 4228112411) (lf 106115691405487) (lf 9445746397716005191888) (lf 3416479)) (node (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 140203773452463) (lf 14362402902))) (node (node (node (lf 630801) (lf 139650057355316) (lf 630801) (lf 630801)) (lf 3691421747) (lf 1531274456344330260) (lf 3244301)) (node (node (lf 963870386419851398) (lf 16913465468) (lf 963870386419851398) (lf 963870386419851398)) (lf 103366643761306) (lf 139103322218653) (lf 3244363)) (node (lf 1318945) (lf 9371810785588751483038) (lf 1603340847549022244) (lf 1187845)) (node (lf 58827831861283) (lf 12175328513094859710530) (lf 2039989) (lf 1187864))) (node (node (node (lf 1695879) (lf 123157785346106) (lf 1695879) (lf 1695879)) (lf 846777897163456660) (lf 1777753) (lf 3408153)) (node (lf 102815008792731) (lf 68723570810909) (lf 52232909938719) (lf 3440987)) (node (lf 2885984291) (lf 9445602263833815416992) (lf 130307900137643) (lf 14362001413)) (node (lf 3020251173) (lf 14027432139) (lf 141304224522429) (lf 1884177)))) (node (node (node (node (lf 1597575) (lf 15704342552) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 14027448523) (lf 141304358969569)) (node (node (lf 82814444134824463330082835) (lf 2031816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737953558553) (lf 122610379350219) (lf 3506485)) (node (lf 14832345243) (lf 35738356211759) (lf 140202699579599) (lf 3359091)) (node (lf 1324083581831888902) (lf 1468216364241534982) (lf 1957999) (lf 1376391))) (node (node (node (lf 319495) (lf 17047027838) (lf 319495) (lf 319495)) (lf 16040452263) (lf 1008921229322158224) (lf 3326211)) (node (node (lf 47830836387863) (lf 15436873824) (lf 47830836387863) (lf 47830836387863)) (lf 33539064487963) (lf 8389402717) (lf 3375425)) (node (lf 6375858207) (lf 106115691372703) (lf 9445746397715736690848) (lf 3539325)) (node (lf 101716705222823) (lf 119310502125705) (lf 1144045712696787118) (lf 15033491552))) (node (node (node (lf 1679505) (lf 117659958689846) (lf 1679505) (lf 1679505)) (lf 3959873587) (lf 12617996333166656897046) (lf 3162383)) (node (lf 48930482233367) (lf 35738222026797) (lf 1135030266232406172) (lf 3342673)) (node (lf 53328528777241) (lf 35738356260913) (lf 15503769766) (lf 1376261)) (node (lf 129204361732267) (lf 120410416439491) (lf 16711884985) (lf 12080783412))) (node (node (node (lf 927837191354318982) (lf 138550948364346) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 6510288921) (lf 3162395)) (node (lf 102815008776339) (lf 106115557187741) (lf 69825364418591) (lf 3375457)) (node (lf 6644129827) (lf 5033746499) (lf 1071986469458493610) (lf 15033171973)) (node (lf 4094042157) (lf 14027432133) (lf 210015244632158) (lf 2031633)))) (node (node (node (node (lf 873787397950718084) (lf 12080971828) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468971) (lf 14966972615) (lf 141304224751809)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 136901614297269) (lf 122060556427466) (lf 3424567)) (node (lf 14832345237) (lf 69823350956063) (lf 1843297) (lf 3506547)) (node (lf 100617059377319) (lf 118211393167559) (lf 8523735119) (lf 12214919222))) (node (node (node (lf 1368199) (lf 13423247412) (lf 1368199) (lf 1368199)) (lf 4362477615) (lf 679955) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 139653010145376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11584834534455804051482) (lf 8389369885) (lf 3547567)) (node (lf 14966595743) (lf 105015911309487) (lf 811043) (lf 3441023)) (node (lf 792726454291169416) (lf 972888033719779464) (lf 7449747505) (lf 15704580202))) (node (node (node (lf 918828892453732484) (lf 128655075131446) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959840787) (lf 122610110881991) (lf 3293455)) (node (lf 84628054252200188107210760) (lf 68723570860077) (lf 69825498701915) (lf 3490133)) (node (lf 87046200935750735069642768) (lf 11806208974138999439392) (lf 59930565173291) (lf 12214255621)) (node (lf 129204361715875) (lf 1053955576194228418) (lf 208915598770236) (lf 12886089792))) (node (node (node (lf 401425) (lf 119859653066816) (lf 401425) (lf 401425)) (lf 11437260579666835849238) (lf 136904298930377) (lf 3211553)) (node (lf 837756402579759250) (lf 139100906021037) (lf 140202833862875) (lf 3514795)) (node (lf 93469629776035) (lf 13624713411) (lf 893035) (lf 15704342533)) (node (lf 11879686315) (lf 15906480325) (lf 1720444884026638398) (lf 17046683665))))) (node (node (node (node (node (lf 548899) (lf 12482723864) (lf 548899) (lf 548899)) (lf 12685025453) (lf 6376005711) (lf 140754603065534)) (node (node (lf 1712273) (lf 138551351017536) (lf 1712273) (lf 1712273)) (lf 104465954168982) (lf 52233044189259) (lf 3195179)) (node (lf 4093911069) (lf 9298023808194401697948) (lf 140202833862863) (lf 3457387)) (node (lf 99517145063587) (lf 565315) (lf 8389501005) (lf 16912523388))) (node (node (node (lf 565253) (lf 14362673238) (lf 565253) (lf 565253)) (lf 11879702695) (lf 6510223439) (lf 3162371)) (node (node (lf 3556974613) (lf 139652339056726) (lf 3556974613) (lf 3556974613)) (lf 136902151184565) (lf 1810525) (lf 3391803)) (node (lf 4228128799) (lf 69823216672799) (lf 12986944727638820388896) (lf 3219847)) (node (lf 127005875298467) (lf 127008023044291) (lf 140203773485263) (lf 1638407))) (node (node (node (lf 900799099506311300) (lf 128654940913716) (lf 900799099506311300) (lf 900799099506311300)) (lf 864788446912544912) (lf 1531274456747098180) (lf 3227913)) (node (node (lf 118209782210711) (lf 16644915306) (lf 118209782210711) (lf 118209782210711)) (lf 104466222637226) (lf 139103053766861) (lf 3227975)) (node (lf 14966579351) (lf 140200551833775) (lf 7315677253) (lf 1105925)) (node (lf 58827026571307) (lf 58829979639883) (lf 679987) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 13423296570) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363446580124630417428) (lf 118761685827734) (lf 3211543)) (node (lf 50031738707987) (lf 68723839311917) (lf 69825498701855) (lf 3490135)) (node (lf 1008894837821505680) (lf 9445602264933595545760) (lf 13355929156955920744490) (lf 12885991488)) (node (lf 1053944579064422562) (lf 6241787981) (lf 17249050861) (lf 14630469649)))) (node (node (node (node (lf 1597573) (lf 14630469656) (lf 1597573) (lf 1597573)) (lf 8707709976289488486564) (lf 6375989319) (lf 141304359002361)) (node (node (lf 3422724115) (lf 15034024032) (lf 3422724115) (lf 3422724115)) (lf 1515577) (lf 12765570287955625001034) (lf 3375413)) (node (lf 10805813403) (lf 35738356244527) (lf 122610245099679) (lf 3408241)) (node (lf 810742502000967812) (lf 112163408068740) (lf 138554371817676) (lf 196615))) (node (node (node (lf 1613957) (lf 15704850538) (lf 1613957) (lf 1613957)) (lf 12819226795) (lf 123709085556937) (lf 3227907)) (node (node (lf 98966516703364) (lf 16644784218) (lf 98966516703364) (lf 98966516703364)) (lf 34638710399027) (lf 8389369947) (lf 3162431)) (node (lf 6375596059) (lf 106115691405471) (lf 8302034753247350751392) (lf 3441021)) (node (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 1144045712696983758) (lf 14630469639))) (node (node (node (lf 237573) (lf 102266795671606) (lf 237573) (lf 237573)) (lf 3959857203) (lf 1531274456746983444) (lf 3260685)) (node (node (lf 18143619768341) (lf 17047683198) (lf 18143619768341) (lf 18143619768341)) (lf 104466155389082) (lf 1135030266232520908) (lf 3293515)) (node (lf 35736342749209) (lf 9371810785588483047582) (lf 131407143297191) (lf 1089553)) (node (lf 10994520702001000833058) (lf 120410416455883) (lf 2072757) (lf 1376273))) (node (node (node (lf 1433759) (lf 15436562490) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 6510288983) (lf 3424537)) (node (lf 120407194837147) (lf 95507501207548606221221916) (lf 69825364451407) (lf 3342685)) (node (lf 3422871587) (lf 1597507) (lf 131407411765419) (lf 14362386518)) (node (lf 4094009387) (lf 13758980293) (lf 1153060608667254972) (lf 1884305)))) (node (node (node (node (lf 1335443) (lf 2031640) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 16040730831) (lf 141304358969537)) (node (node (lf 10403094675) (lf 16913072252) (lf 10403094675) (lf 10403094675)) (lf 35737953542169) (lf 122610379350171) (lf 3522869)) (node (lf 12684894365) (lf 35738356211743) (lf 140202699579551) (lf 3391859)) (node (lf 96218610196643) (lf 113812943986883) (lf 8523735147) (lf 12080021511))) (node (node (node (lf 581639) (lf 100067638165556) (lf 581639) (lf 581639)) (lf 16040583343) (lf 712787) (lf 3350935)) (node (node (lf 47832447000599) (lf 128657893703776) (lf 47832447000599) (lf 47832447000599)) (lf 34638576115755) (lf 6510321693) (lf 3408193)) (node (lf 10805829787) (lf 140200686117047) (lf 9445746396616225063072) (lf 3359103)) (node (lf 97318121824393) (lf 972891882211819716) (lf 1144045712428351662) (lf 1884167))) (node (node (node (lf 1417373) (lf 119858981978166) (lf 1417373) (lf 1417373)) (lf 3691405347) (lf 12617969311018801217558) (lf 3211535)) (node (lf 48932092846103) (lf 68723839311931) (lf 1826911) (lf 3375445)) (node (lf 53330676293661) (lf 11806208975238779568176) (lf 130857387475110) (lf 1376389)) (node (lf 102815948431523) (lf 129207314800843) (lf 140754200232120) (lf 12214255633))) (node (node (node (lf 1187857) (lf 139650460008506) (lf 1187857) (lf 1187857)) (lf 11437260579666835947558) (lf 123709622509769) (lf 3195163)) (node (lf 120407194820755) (lf 139101174472891) (lf 105784551419033653416149022) (lf 3408225)) (node (lf 11208532131) (lf 6644359235) (lf 129758144315562) (lf 15033475168)) (node (lf 7315267629) (lf 14832771277) (lf 210015244632126) (lf 2031761)))) (node (node (node (node (lf 1089541) (lf 12215189558) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 16040714439) (lf 141304224555201)) (node (node (lf 29138736029715) (lf 15436791894) (lf 29138736029715) (lf 29138736029715)) (lf 106115288719529) (lf 122060556427418) (lf 3506487)) (node (lf 14832607389) (lf 69823216705591) (lf 12986944728738600517712) (lf 3539315)) (node (lf 127005338443943) (lf 127007486189767) (lf 8523735087) (lf 12482723847))) (node (node (node (lf 1630343) (lf 117659824472116) (lf 1630343) (lf 1630343)) (lf 4362477613) (lf 6107619411) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 15705358442) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11584834534455803985946) (lf 105181121531399715726917660) (lf 3391811)) (node (lf 10671579287) (lf 105015911309471) (lf 7181459523) (lf 3473791)) (node (lf 828755251310133384) (lf 972891882211819656) (lf 663601) (lf 2031623))) (node (node (node (lf 253969) (lf 16644489270) (lf 253969) (lf 253969)) (lf 1482805) (lf 122610110881943) (lf 3326223)) (node (lf 84628054252200188107194376) (lf 68723570860061) (lf 53332690001999) (lf 3539285)) (node (lf 87046201075363972919820304) (lf 106115691389089) (lf 61030076801099) (lf 12214902838)) (node (lf 129205167055019) (lf 1679437) (lf 208915598639164) (lf 1638417))) (node (node (node (lf 663569) (lf 123158187999296) (lf 663569) (lf 663569)) (lf 11437260579116744491030) (lf 123159866687688) (lf 3277089)) (node (lf 1286173) (lf 139100906021021) (lf 123710025195679) (lf 3424613)) (node (lf 1351717) (lf 13624729795) (lf 8389501035) (lf 15704563818)) (node (lf 11611234469) (lf 15906611405) (lf 141304358887615) (lf 17046839422))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885426200) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 7449747535) (lf 140754602934462)) (node (node (lf 1204243) (lf 139650862661696) (lf 1204243) (lf 1204243)) (lf 101167352037526) (lf 52232909905995) (lf 3244331)) (node (lf 6241394717) (lf 9298023808193998979228) (lf 140202833862815) (lf 3506539)) (node (lf 99517413531813) (lf 630853) (lf 8389500973) (lf 17046683653))) (node (node (node (lf 1122437) (lf 14631108698) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 6510223437) (lf 3187075)) (node (node (lf 3557007381) (lf 123159932829786) (lf 3557007381) (lf 3557007381)) (lf 136901614280873) (lf 6510321755) (lf 3440955)) (node (lf 6375612447) (lf 96111964126363120197550110) (lf 123710025113761) (lf 3375485)) (node (lf 127005875364007) (lf 127008023109831) (lf 140203773485231) (lf 1638535))) (node (node (node (lf 237585) (lf 16644472884) (lf 237585) (lf 237585)) (lf 864788446912512144) (lf 1531274456747098132) (lf 3178765)) (node (node (lf 819742003734659206) (lf 138554169589866) (lf 819742003734659206) (lf 819742003734659206)) (lf 104466222637210) (lf 139103053766813) (lf 3342663)) (node (lf 14966841503) (lf 140200551833759) (lf 7315677221) (lf 1089543)) (node (lf 58827831877675) (lf 58829979607107) (lf 203416228479026) (lf 17046757502))) (node (node (node (lf 1302663) (lf 117660227125306) (lf 1302663) (lf 1302663)) (lf 11363464594523139899412) (lf 999917878962077846) (lf 3277079)) (node (lf 10404224882845128286226) (lf 68723839311901) (lf 52232909938767) (lf 3359067)) (node (lf 1008911880453062800) (lf 9445602264933595480224) (lf 131407546245323) (lf 1638405)) (node (lf 1417261) (lf 6241755205) (lf 17249050845) (lf 15033171985)))) (node (node (node (node (lf 1204359) (lf 15033171992) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 7449731143) (lf 141304359002337)) (node (node (lf 1812127763) (lf 1884360) (lf 1812127763) (lf 1812127763)) (lf 35737953558581) (lf 12765570287955625000986) (lf 3391797)) (node (lf 10537361557) (lf 35738356244511) (lf 140202699612367) (lf 3457393)) (node (lf 810742502202318980) (lf 112163609419908) (lf 138554371817644) (lf 1105944))) (node (node (node (lf 73735) (lf 2031784) (lf 73735) (lf 73735)) (lf 16040452267) (lf 941365585509941392) (lf 3260675)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 34638710399003) (lf 6241869853) (lf 3277119)) (node (lf 4228112407) (lf 140200686117051) (lf 9445746397716005191840) (lf 3473789)) (node (lf 97318121824421) (lf 110514274869385) (lf 1144045712696983726) (lf 14630838362))) (node (node (node (lf 9887797121271134814212) (lf 105565330604086) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3557187619) (lf 1761367) (lf 3293453)) (node (node (lf 31337759301653) (lf 139654889193596) (lf 31337759301653) (lf 31337759301653)) (lf 1548349) (lf 1135030266232520860) (lf 3178833)) (node (lf 53328528793625) (lf 9371806279240076607646) (lf 15973802182) (lf 196613)) (node (lf 10994736874783114616866) (lf 120410282221763) (lf 17249018073) (lf 1376401))) (node (node (node (lf 1695903) (lf 128655343566906) (lf 1695903) (lf 1695903)) (lf 34638441930775) (lf 5973401625) (lf 3490073)) (node (lf 120407060603027) (lf 106115557187765) (lf 69825364451359) (lf 3318163)) (node (lf 6644097059) (lf 4765294659) (lf 130857723322570) (lf 14630469637)) (node (lf 7315234859) (lf 14832738507) (lf 2089087) (lf 15704342545)))) (node (node (node (node (lf 1597587) (lf 16912449560) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 13893198023) (lf 141304358772929)) (node (node (lf 10403111059) (lf 17047289982) (lf 10403111059) (lf 10403111059)) (lf 1405158271937331224) (lf 121510733373595) (lf 3359031)) (node (lf 14832378013) (lf 69823350956087) (lf 8265145767599913156766) (lf 3424627)) (node (lf 100616656707747) (lf 118210990497987) (lf 7449960527) (lf 12080701492))) (node (node (node (lf 1122439) (lf 102266661453876) (lf 1122439) (lf 1122439)) (lf 8781505959783715651750) (lf 745555) (lf 3416479)) (node (node (lf 47832446984211) (lf 16644833376) (lf 47832446984211) (lf 47832446984211)) (lf 34638576115739) (lf 68725987057693) (lf 3440961)) (node (lf 10805829783) (lf 140200686117039) (lf 876643) (lf 3383707)) (node (lf 101716168319113) (lf 7969930299079227113608) (lf 909393) (lf 1884295))) (node (node (node (lf 1679517) (lf 123157516910646) (lf 1679517) (lf 1679517)) (lf 3691405331) (lf 12617996333166656798742) (lf 3244303)) (node (lf 84628054252200188107210772) (lf 33539064504349) (lf 53332690034775) (lf 3391829)) (node (lf 53330676293657) (lf 11806208975238779568160) (lf 130857387475110) (lf 12080021509)) (node (lf 129205167038635) (lf 129207314768067) (lf 2072701) (lf 12215001142))) (node (node (node (lf 139273) (lf 13423345728) (lf 139273) (lf 139273)) (lf 11437260579666835947542) (lf 136904298930391) (lf 3277083)) (node (lf 120409073901723) (lf 103916399665309) (lf 123710025195735) (lf 3440993)) (node (lf 11476967587) (lf 97322144410151951708749891) (lf 130857655943338) (lf 1884165)) (node (lf 4094009381) (lf 15906513101) (lf 210015244501054) (lf 16912449553)))) (node (node (node (node (lf 73733) (lf 12483625018) (lf 73733) (lf 73733)) (lf 7449468967) (lf 16040845519) (lf 141303956119745)) (node (node (lf 1677893651) (lf 128657222615126) (lf 1677893651) (lf 1677893651)) (lf 136902151184567) (lf 999920078253801626) (lf 3522871)) (node (lf 1302559) (lf 69823216705583) (lf 12986944728738600517664) (lf 3252619)) (node (lf 127005875314855) (lf 127008023060679) (lf 140203773485287) (lf 12483354682))) (node (node (node (lf 1122313) (lf 119858847760436) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 5839151123) (lf 3383707)) (node (node (lf 100615985488019) (lf 2031846) (lf 100615985488019) (lf 100615985488019)) (lf 11584834533905444192282) (lf 123709890977997) (lf 3424579)) (node (lf 12819095707) (lf 140200551866551) (lf 7181459491) (lf 3506559)) (node (lf 828759099802173576) (lf 972891882211803272) (lf 1657385143260282928) (lf 2031751))) (node (node (node (lf 385041) (lf 138550679928886) (lf 385041) (lf 385041)) (lf 29140480991253) (lf 122609976533143) (lf 3522835)) (node (lf 1269787) (lf 35738221977645) (lf 69825498701911) (lf 3359063)) (node (lf 123708011454623) (lf 141300197744825) (lf 13355938164705535475786) (lf 12482723845)) (node (lf 129205167022243) (lf 5167996997) (lf 1711436585126035516) (lf 1638545))) (node (node (node (lf 1187977) (lf 15436611648) (lf 1187977) (lf 1187977)) (lf 105015777091735) (lf 136354476007638) (lf 3227943)) (node (lf 2214830107) (lf 139101174472877) (lf 123710025162959) (lf 3359083)) (node (lf 3557072931) (lf 111063963566275) (lf 8389501035) (lf 2031621)) (node (lf 12684992683) (lf 8707854109071898132676) (lf 141304358756543) (lf 1376280))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2346450846d116d 0x234e1cf819f0aa5 0x1cb246ac1990aa5 0x195403248d78c72) (w 0x18a4392865491b3 0xdfa46dc00700ca 0x237e1ca88dd87a6 0x176a470c39f08c1)) (q (w 0x23962c088e385c6 0xb1a473c31d0be9 0x143c24d48e985de 0x16a476c3d511d7) (w 0x18122c4c58b0b12 0x1834301458b8c1a 0x23c639b869691df 0x13c31287230c8d))) (q (q (w 0x1a47ac00711e7 0x18ac32446258c4a 0x23de32a8649809e 0x23e62d385a500e5) (w 0x16a47dc23102f5 0x15c42bb820b07e2 0x23fe1a082cc91fb 0x23ca480c4c500b5)) (q (w 0x1b52479c0070302 0x18a400349038c7e 0x98a482c62b0142 0xb1a483c6370d1e) (w 0xff42b749098686 0x240c36f490b8936 0x2942298447121b 0x244605a8276921f)))) (q (q (q (w 0x182a489c0f90939 0x210248ac3430a2a 0x1ca48bc80f014a 0x128248cc3430682) (w 0x8d4039491b87e2 0x247e39b86fe923b 0x15fc2af49218e4e 0x15ec2b049238a6e)) (q (w 0x77c2bb49258a6e 0x16ac20e8072924f 0x247620e891c9253 0x9da108c2110399) (w 0x1a6c1318357019a 0x18fc31c868d0d66 0x24ae12587350e76 0x18ac3148539000d))) (q (q (w 0x93416c8260925b 0x24c61cf8552925f 0x1b12499c4370891 0x1c8439d46c58e3e) (w 0x1d5a49bc6e3126b 0x84132493984ca 0x24f6126893b8046 0x19fa49fc63f0d45)) (q (w 0x142c234467f8e3e 0x250e39b87349283 0x1a4a4a2c72b0dad 0x99436d89478df6) (w 0x252e31d86da9293 0x16a4a6c299050d 0x24c43b342ff85fe 0x1dac4a7c1910eee))))) (q (q (q (q (w 0x1a5631e869492a3 0xa1a4a9c3d70945 0x6443bf89558542 0x254405a875b0ea6) (w 0x14540394951815e 0x143423449578a26 0x256e280846292b3 0x256a4aec4d508c5)) (q (w 0x23c4346495f88ee 0x84125826504ea 0x16e42fa49618046 0x25962e5875692c7) (w 0xcd4142496192c2 0x94010893292cf 0x25a60cf82869267 0x1d4c150896b8eee))) (q (q (w 0x34405789610eb6 0x1a324a8c77f12a2 0x1ca42ee496d9286 0x1ca24b7c4a90c6e) (w 0x23e41ed49718e56 0x182c1be83ef082e 0x127425184690292 0x23e63a587450a16)) (q (w 0x2f433a87250cc9 0x1d0c188831701ce 0x25ce094804d0002 0x1dcc4b9895f0f0d) (w 0x257e3b580af02ae 0x1a4c31d86db1265 0x1dbc2e5875704ca 0x52c011802111f2)))) (q (q (q (w 0x25de2cd85f292eb 0x1e0c4bcc4b30899 0x94010897b8b92 0x138c39a897692fb) (w 0x1a340ae80650c7e 0x18ac13286790caa 0x19cc33a87570c4e 0xc8c3af80e711d2)) (q (w 0x9c44ba8787063a 0x8c01080010e86 0x37c057804d0e92 0xc2406980d10252) (w 0xa7c14249758ec6 0x1d8c4ba875b12ff 0x1dac057877f12be 0x128a4a8c9510612))) (q (q (w 0x17724afc50907aa 0xa6c142497585aa 0x260621a84488537 0x26024c1c2c70ebd) (w 0x1b6c4c2c0250042 0x9a24c3c6930c76 0x1d5c4c4c98705c6 0x1dfc2e487830b96)) (q (w 0x34c06880230042 0xbe4163498b92a2 0x26364c3826485f3 0x263e228840f0be5) (w 0x17343ab824d1319 0x1d5a4c6c0230042 0x8c4c385cb125e 0x39c3bf898d0f06)))))) (q (q (q (q (q (w 0x57433c86270ce6 0x1343a480010a36 0x1d6c4bf877e82bb 0x1b544be46738ec6) (w 0x1dfc2fb87350c7e 0xc2419a878709be 0x1d6c0ae87730ce6 0x254405a898b0ec6)) (q (w 0x4a405780d101a6 0x34e306877e81a3 0x144c03985ab0eed 0x1d1430286070a2a) (w 0x1c9433a415d8e96 0x25462e4877e8ce7 0x262e16782d51305 0x18e435b80df06ae))) (q (q (w 0x9cc4a887830cda 0xc5c4b18358931b 0x1d7a069c0d30f0e 0x92c129875705f2) (w 0x5743c3831704ea 0x1dba069c0df01a6 0x109447c852309b2 0x1dfc309877302ce)) (q (w 0x18ac17b865500ca 0x1d7c0738675058e 0x9a4189830b0eae 0x43a1898b06ae) (w 0x1343a480230042 0x4a406f80af0e96 0x1714224415d86a2 0x1e1c18b816784ea)))) (q (q (q (w 0x94010815d05ef 0xb34117895682bb 0xc2c3af86050c0e 0x1d2c3a2898b06ae) (w 0xbdc33686390d6e 0x2634069878302ba 0x1a5c06f80250042 0x1a3c334863f0e6a)) (q (w 0x1adc33586370dae 0x34e33686390dee 0x5762fb84110be9 0x19420089190f0e) (w 0x39c33a862b0caa 0xd6416a82130ebe 0x1d24000874306ae 0xc243a58745009a))) (q (q (w 0x1cd409489510f06 0x18e435b86690c7e 0x34c18481670cda 0x18fc31b86970dae) (w 0x7c06e86690cd6 0xa4c06880250042 0x172c3bf40d38eb6 0x1cd44ae85f68427)) (q (w 0x1c8435b42f78c7e 0xd5c171896489b3 0x11cc4ad877291f3 0x24ac2fb491988d6) (w 0x118c3ab84d505c6 0x1e0c48c87870b96 0x2bc139877f0b92 0x34c235875b0526))))) (q (q (q (q (w 0x1cdc35942738ed6 0xe7c23349198d2e 0x17dc3bb84d508cf 0x25464b0877e9257) (w 0x1dca4abc75b0526 0x256e3bf861308e6 0x1454039822f0599 0x10044ad86050c0e)) (q (w 0x19d4315865500ca 0xc2c3c3875f01ce 0x255c18489730626 0x43a180d304e6) (w 0x1d2c3a2804d0e92 0x1d6c3b5812901be 0x1dcc30f877e81a7 0x11941cf877684e7))) (q (q (w 0x24d649a85f492af 0x255a139c47304e5 0x255e057876708d6 0x18dc34b86d702cd) (w 0x374334866b0c7e 0x59e0128021003e 0x59c14882130ead 0x84e37d866e82cf)) (q (w 0x3440b380d512a1 0x842e5893882cf 0x13dc231466f8046 0x1dbe499876f0d2f) (w 0x3720b3c94f02cd 0x1cd431f866904e6 0x195403284e312ee 0xc7407386750c56)))) (q (q (q (w 0x18543b987870646 0x7c00087430c3e 0x9ce02687490042 0x1dfa32ac72b0d1d) (w 0xaa43a9427384e6 0x1d263b1846b0baa 0x19ac31b868f0cdd 0x8400f874901ba)) (q (w 0x101e20385f28e93 0x9c413987490efd 0x34c3b1816704de 0x1dac06881290eb6) (w 0x59e32a86b481a7 0xb4434884d906ad 0x1d8c2e58757127a 0xccc039426f8efe))) (q (q (w 0xa1c142841b0462 0x9bc14f846308ca 0x1d2c3a2846b01aa 0x39c3b580d1015e) (w 0x2f4332862b0cea 0x43a180d304da 0x3563bf804d0252 0x18dc347893d12c9)) (q (w 0x8400f80dd0cd6 0x9ce481873484df 0x1ca26cc29512c9 0x51c20d87498462) (w 0x118c2328287050a 0x147a3a2c74b0e8a 0x259c3c3490389b6 0x1b5c31b86f51206))))))) (q (q (q (q (q (q (w 0x11dc3b984a7089a 0xa3426c87630e8a 0x9401080d504de 0x39c3b580d1015e) (w 0x1994315867501d2 0x1d0c069826d017a 0x1dfc02681290002 0x1d14150875281ab)) (q (w 0x34c3bf876b08d6 0x1954335426f815e 0x8400f80dd04d2 0x250c37949038046) (w 0x240c14682849267 0xabc14d875704de 0x2bc3bf80d50612 0x18ac33a80e701a2))) (q (q (w 0x34c13680bd0cca 0x13409480010e86 0x1360cf894c8003 0x180a05ec39f0a9d) (w 0x35628980d38b52 0xb1a137c4df0bed 0xacc337462b867e 0x1542159c62b0ebe)) (q (w 0x1ddc3a98665833e 0xa1233ac5f50b26 0x1cd433a49398652 0x8406e86690c7e) (w 0xacc3c34675803e 0x1d5c48182cf0cea 0x19ac31b868f0b96 0x37c010801f01ba)))) (q (q (q (w 0x19d636a89848567 0xacc146896b0ea5 0x405a875b08de 0x1b62159c0af01a2) (w 0xabc4c1468f91ae 0x37c14a8903059e 0x235c34842af8612 0xabc4bf876291af)) (q (w 0xacc184829b0eae 0x11bc05a875b015e 0x63bf80d10002 0x1772068c29112c9) (w 0x255c3b5429b91ae 0xace14f8744855f 0xaba481c0f90599 0xbdc33442af88de))) (q (q (w 0x8400f815701ba 0x18fc39a892a85ef 0xbdc3b9876f0daa 0x1dac15780af0ece) (w 0x18e435b88f885ef 0x1e0c0ab80dd0cda 0x1e1c309860d0ee6 0xabc010801f05ee)) (q (w 0x19a623c876685ef 0x176217bc76b05ee 0x18e439687678b02 0x12cc22688f98db2) (w 0x1e0c01280211257 0x1d8c30f861b0ee6 0xa1217bc2af05ee 0x2bc18b875b0ba2))))) (q (q (q (q (w 0x25e217bc2f70612 0x37433586370dae 0x18343b9878302ae 0x7c17b87870c26) (w 0xbde15780250042 0x186c3b9892b0f05 0x8417b87630c3e 0x9a217bc2af004a)) (q (w 0x1b6c171863b0d26 0x17243b787570f06 0x25ea30dc7730b96 0x37433586370dae) (w 0x94010801f02ae 0x8c010861b1257 0x186e05782af0ed6 0x1b6c3b7897d0ee5))) (q (q (w 0x92c13286930c76 0x172c15987570eb6 0x8c010861b0ec6 0xace3b582af015e) (w 0x1d7c1b283290eb5 0x24bc0a582cf0496 0x1a4c06e866f04d2 0x1b6c31b863b0cd6)) (q (w 0x25f43ab87830dae 0x1d8c2e585c90ba6 0x8c010801f1256 0xbdc15984770ee6) (w 0x1bd2159c76b055e 0x1d6a17bc6d70e56 0x19a4146874501a2 0x3463b580af0566)))) (q (q (q (w 0x842e489890f05 0xace2e587570046 0x1d7c12689870cdd 0xacc3b1829f1272) (w 0x2bc3ad85cb0eae 0xace06880b5055e 0xc2430dc2d90575 0x9342e482850f06)) (q (w 0x18fc35185cb0eae 0x1d8c49c86750ebe 0x2bc159828d09b2 0x2d43ad82af0002) (w 0x18d432e400181a2 0x101a068c6f100ca 0x16042ed42af880a 0x196438586ae8567))) (q (q (w 0x1dfa202c065064e 0x9cc2f940018002 0x101e39b86de84e7 0x1b8a26cc90d08a1) (w 0xc5c2fb46358e42 0x18ee4a187268c6f 0x19a62fb865d8bb2 0x9ba000c0010e9d)) (q (w 0x64413a466f863a 0x1a8e2a8830b0ceb 0x153a357c3910aad 0xcd430346d7873a) (w 0x157c24385c68dc7 0x1c9c31f86ff0e26 0x131c48046f18bc2 0x1d161fc838c8dff)))))) (q (q (q (q (q (w 0x180c30383391239 0x1dce14e82828edf 0x6fa17fc30105fd 0x1cd44734301833e) (w 0x24062ee87270c7e 0xc0e18280550605 0xc161bd83ed0719 0x3941e383c311e9)) (q (w 0x72c247848d01c2 0x11ec3ef40e1838e 0xfb6052826286f7 0x1762495c2e30bb9) (w 0x189c312492f8afe 0x189e1bd87f48c4b 0x10d449ec0a5088d 0x11e43f187cb129b))) (q (q (w 0x18e436c87df08d6 0x172c3e985d90e5a 0x12cc3f8857f0fea 0x189e31387e90ff2) (w 0x1fd231cc647009d 0x2602313c6270b92 0x92c13b4647814a 0x253e1c884548fe3)) (q (w 0x18a247bc8f700c9 0x24d434d46298e4a 0x94c2e3493584ea 0x255e2bf85da92a3) (w 0x2d44adc30b04ed 0x258e2bf85e092c3 0x1ae24b2c4df0be5 0xf6c251463d8c7a)))) (q (q (q (w 0x186630c87f48d73 0x155a4b3c1a50aa5 0x164c2f9496b834a 0x25e621a844692e7) (w 0x25ee14283090bed 0x1a324bec5950be5 0xa84180497f880e 0x1472180c08300fe)) (q (w 0x10d4222498189ae 0x25fe4bf82629307 0x2d431f86df08a5 0x2d422949878daa) (w 0x262e2e587f49313 0x10d43e5846f121d 0x262c3e980af0fc6 0x147a487c4a509aa))) (q (q (w 0x1bcc28f498d82ae 0x55c22986df0c7e 0x172c3e94991816a 0x1f5c15087ce9327) (w 0x1b5431f86df1312 0x10d423780a512f2 0x25e24cac5cb0fa6 0x26543e544d989b2)) (q (w 0x26563f184d5094a 0x1cd44c4897b0fad 0x1ff436a863f0dbe 0x134405284fb12f2) (w 0x172c2e487d309a6 0x1354252805300a2 0x26543e5846f086a 0x1463fa87e3121e))))) (q (q (q (q (w 0x18fe370872b0e29 0x1b7e37286fb0d39 0x1cec34dc7210d35 0x1cd618b863704ea) (w 0x2632487c0a504c9 0x11e41de497b88e6 0x2656042807f073e 0x265e3ef87f50fda)) (q (w 0x92c130405180a2 0x266e4b886f49333 0x17ca4cec51f0bba 0x26862ec899f8c76) (w 0x15ba4d1c63b0bb9 0x1a5413049a58b6a 0xb642ee49a78e66 0x26ae2c085e29353))) (q (q (w 0x1ae24d6c9210ac1 0x1be24d7c01701f2 0x24cc28f46f98df6 0x195e32b80649267) (w 0x17d24d8c6df04ed 0x251c13149b38622 0x1c4438746db8db6 0x251e1c884508e1f)) (q (w 0x5c1d280c708d1 0x5c04b86b8936b 0x1a7e35d869e8d73 0x17ca336c7210cd9) (w 0x26de37286fb0e7e 0x1f3a37ec7210df9 0x167c30149b98602 0x1b624dec6131377)))) (q (q (q (w 0x1a3c22246d98e42 0x3344bc49bf8bb2 0x270e19f828a9383 0x199a4e2c24d04c1) (w 0x19405d86590e16 0x180c19786228177 0x18fc22846678c16 0x1c8c32949c78b8e)) (q (w 0x254431f89888ca7 0x254629b88bc8c7f 0x1ca4e4c14308d1 0x92c42649cb8f7e) (w 0xd1c30349cd849a 0x1d2601d8748939f 0x220238ac7150b8d 0x260a4e8c86f05aa))) (q (q (w 0x100c22849d388da 0xefa201c4dd0a46 0x132c02d41b7836e 0x13cc2fb44c98992) (w 0x147a26ec3250997 0x1bdc25b85dd020a 0x69414544b78e5a 0x275e188884e93ab)) (q (w 0xaea4ecc8e70bea 0xa0a4edc253063a 0x1c8c36049dd833e 0x163402c858e8d83) (w 0xb1408888fc8b1b 0x187c2ea458f859a 0x278616785da93bf 0x278e09a810d02c9)))))))) (q (q (q (q (q (q (q (w 0x17ca4f2c50b0c15 0xe5c23249e789aa 0x27ae0ef82c493d3 0x9e24f6c4790ba9) (w 0x153a4f7c5530322 0x6440dc49f18b26 0x17624f9c27902fa 0x5e416249f58952)) (q (w 0x27e60bb818c93ef 0x1a4fdc1dd0589 0x18ec49746298c52 0x27fe4b886e093fb) (w 0xa4413c86df08ad 0xaca500c24b016a 0x1142394c72b0e52 0x28162748a03887a))) (q (q (w 0x193e02786ef0c9d 0xc94503c4e50bed 0x88410f82749413 0x282e2808606843f) (w 0xb12329c65300c9 0x5041634a0d83ae 0x1c063958700941f 0x25f2348c7210d21)) (q (w 0x1c443824a119286 0x284e14889108e0b 0x28561ea85a10add 0xc1a50bc3a70aad) (w 0x4742698a1980b2 0x55c14a83569437 0x17144a78554943b 0x253e13d82770322)))) (q (q (q (w 0x278a182c02d0609 0xac0c449e38102 0x62e015818a8313 0xe3a0c6c02b0319) (w 0xb41c6438f805a 0x6ae01d81aa871b 0x63a0d6c03b0359 0x20c122418f8056)) (q (w 0x2b601480ac848b 0x32a0d4c03b0351 0xe406440cb8072 0x31e01c80c68193) (w 0x59248ec03d1239 0x7a410841658102 0x11601b804483d3 0x58a021c0370085))) (q (q (w 0x20c12441638102 0x20e04182468423 0x10ba014c0290155 0x21421840ab810a) (w 0x926016838a848f 0xea21c5c03d0755 0xf41d643a9807a 0xeb604284328757)) (q (w 0x27e2217c02d0e89 0x84054443183fa 0x10600f80408153 0xe4a214c07d0851) (w 0xcc0c94393806a 0x56e03c815a8327 0x24a20acc07902b1 0xf43b74433807a))))) (q (q (q (q (w 0x1dbe00989b48e8b 0x1a316c62d000d 0x18c4003462f8c5e 0x1e31980068c63) (w 0x13a319c64d009d 0x1944027464b8c96 0x193632c8064809f 0x24a032c65b00c9)) (q (w 0x1a2c11140938cbe 0x194635f83768447 0x171a1bbc6bd06ed 0x1c4c2e346598e32) (w 0x197e38b85c68cb7 0x171a345c71b0b8d 0x1c4411145c78e3a 0x1af637d86e48447))) (q (q (w 0x1aa2338c6bb0ce1 0x1aec04946a98d76 0x1aee39b86e68127 0x1a9232dc7370cb5) (w 0x1cac37446a58e56 0xdde39583768d7f 0x1942372c72b0e29 0x1c8432f46518e42)) (q (w 0x1a0e39186828cbf 0x1982356c7230d59 0x1c9434246618e4a 0x1b2639286c88d0b) (w 0x18b2322c71f0c89 0x1c2c317462d8e3e 0x18ce38586328c5f 0x1b32326c70b0c99)))) (q (q (q (w 0x1bbc31846cd8dde 0x19637780648c63 0x13a003c6b1000d 0xe400d404f8d62) (w 0x1ae035801a8073 0x6a01bc0370035 0xf400d403b8076 0x19e033801a807b)) (q (w 0x6a034c0690035 0x1e7c00d46b18f5e 0x1ba63c9801a8dcf 0x6a377c7b70035) (w 0x1e5c00d46fb8f1e 0x1c463d3801a8e17 0x6a389c7bb0035 0x1efc00d47158f8e))) (q (q (w 0x1c663d9801a8e2f 0x6a38dc7c30035 0x1e8c00d471d8f36 0x6e3d5801a8e3f) (w 0x1ca007c00f00e5 0x4c03940118022 0x1dc01780408027 0x1060138044805f)) (q (w 0x10c2021c0270085 0x9c01b40458056 0x1ce3b886b0806f 0x1ba203bc7610dcd) (w 0x1de437744318eaa 0x1b9e3a886fa8d63 0x1c42374c7590e15 0x1df438946ef8ed2)))))) (q (q (q (q (q (w 0x1c2e3c487148df7 0x1c62388c7810e2d 0x1e1438d47138eea 0x1c5e3ae871c8e2b) (w 0x6a38cc7650e3d 0x7f40c4401b8eda 0x15bc10085768313 0x1c761eb837e8e37)) (q (w 0x16420c4c1770311 0x155a38fc56f0e36 0xa12390c03d0076 0x2d442a47238186) (w 0x5140644725901a 0x1cde03685188e57 0x21323b0c31d0bed 0x216a3b8c8630c6e))) (q (q (w 0x23223bcc76112fa 0x1d844eb477d8afe 0xc7442747858bee 0x1e143b8478f8622) (w 0x1e1606384648ee3 0x1e4e45a84a91155 0x1e5e40287611005 0x1192065c1450195)) (q (w 0x155a3cdc03d0072 0x8cc0bd479f8346 0x109447b47a3845e 0x77c2c747a7884e) (w 0x1ebe12982748f57 0x22ec45284d71161 0x136c26f88988f67 0x229c274889a8f6f)))) (q (q (q (w 0x2a23d9c7b30f6e 0x562330c8d90cc2 0x135c41e47b78cf2 0xe1c22247bb907e) (w 0x228a3e1c4b10f7f 0x1c36347c78b92 0xd420480078726 0x564319867c8d8f)) (q (w 0x25e4050800682b3 0x1e29d8539006a 0x203a494c6e50e71 0x202a4dac46f08da) (w 0x93437249d788e6 0x21b42cf886e93f3 0x1e42914a1f8a6e 0x18bc3314a2180fa))) (q (q (w 0xc8418f88f69447 0x289e20e83a8944b 0x9da514c7390be5 0x11b44464a2b863a) (w 0x28be211851c945b 0x28c63f587b511ed 0x189249ec4731279 0x24f2519c4390876)) (q (w 0x19224a4c0a51292 0x239a51ac4b50962 0x3c01d4a378b2a 0x10d42294a398026) (w 0x28740b382629477 0x14f432f4167814a 0x1654440453d8872 0xabe157851c947b))))) (q (q (q (q (w 0xe0e21c83830889 0x28fe13280a5100d 0x1132520c5c9105d 0x236431c8a35070e) (w 0xe1c31c4a438ca6 0x1272226c44d1466 0x11cc40a4a4581be 0x292629b88c4948f)) (q (w 0x2182525c6db12f1 0x2292526c8870616 0xb440b34a4f886a 0x17dc057895c82cf) (w 0x257634c873904ee 0xe0a528c17903c1 0x195c3168639146a 0x18a21c1c65311b2))) (q (q (w 0x24f421cc4390876 0x29044184a53946a 0x29562ca88b49483 0x24b252bc4df1475) (w 0xe7c234492d8a76 0x296e2ca884494b3 0xaba52ec5371089 0x5fc21c42af89c6)) (q (w 0xa5c052893d04ce 0xabc32988d90d42 0x1e443a987cd049a 0x103e2078450852f) (w 0x99a350c4f1131d 0x49428f498f814e 0x10fc047845294bf 0x1a4c10980d894c3)))) (q (q (q (w 0x156e2ad81ce94c7 0x226044843f08a5 0x10fe39886f90a3d 0x3a2532c0110e21) (w 0x1eda047c129011e 0x147a094c6530206 0x4437447b7819a 0x299e3e9800f0026)) (q (w 0x29a616a815706ad 0x28aa535c5870bb5 0x7bc15c4a2b84a6 0x15c2536c2db0bb6) (w 0x9340b34a6f8386 0x29c61f4864882cf 0x19f2539c1a10505 0x69c2a8467d8c9a))) (q (q (w 0x29de0a084a094eb 0x244253cc3a50a9d 0xb4450e4a7b863a 0x29f61d28710943b) (w 0x17da53bca770935 0x11e44704a7f8622 0xdd61ba83929503 0x59a541c43508a1)) (q (w 0x1f43d34167852a 0x2a1e25989a8950b 0x1ce246bc8d704c5 0x1a62394c2d90e52) (w 0x10d44a34a8992e2 0x11cc14b8262928f 0xc7c18887ff014a 0xa5e1268321063a))))))) (q (q (q (q (q (q (w 0x164c41580bd1045 0xa5c13785f5104a 0x1b6434889430df2 0x26a439687270e62) (w 0xa5e52082d90966 0x20a2545c2d90565 0x1a441314297852e 0x5ce0b9855a951b)) (q (w 0x11122adc67d02b5 0xa5c419467d886e 0x266c2ec42979036 0x25e43db8a3a951f) (w 0x1ede36c86350df2 0x28ea548c38113a5 0x270631a86d91382 0x177251dc2db14d5))) (q (q (w 0x11d44704a9385ba 0x2a5e0528448952b 0x263a54cc4ab0889 0x1b4a16bc24d05ae) (w 0x14ca369c429009e 0x14d24c7c081010a 0x263c040808500a2 0x2062ce85f480a3)) (q (w 0x14dc32f431f863e 0x34606884f48a6b 0x1a2a1f6c29507d9 0x1aa439944f59296) (w 0x1c9c35d848c8d53 0x14f429f8904931f 0x277e14f89de920b 0x449d8a630e9d)))) (q (q (q (w 0x208a000c021003e 0x208441789df08f6 0x7e18e8311103a 0x7ae0b581eb039d) (w 0x3a421b892d0cbd 0x7ac13382d70142 0x19446c86770d12 0xae415d812d0c9a)) (q (w 0x1cb43938691127e 0x17d40ae85951516 0x93439485f7063e 0x1e443a987cd05b2) (w 0x7e14b8a41003e 0xe20f5c437091d 0x98a16bc0110026 0x9e204ec09d04a2))) (q (q (w 0x31a10ec277043a 0x16a43054729827a 0x93c37247538a26 0xba4535493b8a76) (w 0x23ce0bf88f293bf 0x290629d824f0cbd 0x128c08e83ef00b5 0x3c3894a63893a)) (q (w 0x1b4a54dc7e90022 0x176417382e507ca 0x7fc16643e58bb6 0x241c34c41ff858e) (w 0x2532483c2770da7 0xde41d54a9d88de 0x29436d84488757 0x2a5a54fc43508de))))) (q (q (q (q (w 0x24f254bc43508de 0x2a8e21b8aa1894e 0xd22552c69f0b8d 0x243449e4aa7827e) (w 0x2aa623684351312 0x23d2555c65b0e4d 0x128a47ac387070a 0x18543034aad827e)) (q (w 0xbdc28f4aaf865e 0x11b40ab894d05ef 0x2ace27486369563 0x11bc052897f1311) (w 0x1ca434b497f886a 0x189255ac4f7093a 0x111255bc5390a76 0x17644a286e50a8a))) (q (q (w 0xc5c13a454592e2 0x2aee0ee85709573 0x8da55ec4fb0c0d 0x4244bc4abf8482) (w 0x40c4bc41098216 0x4260848357020e 0xd52085c60f0c05 0x111a082c359020a)) (q (w 0xc845034ac1886e 0x2b0e26a860a940f 0xb32562c2ef0589 0x2b1e07b84a30ada) (w 0xbb631986ab05d9 0x14ba319c4e114bd 0x26c44c446ab86ba 0xdc41e44a5f816a)))) (q (q (q (w 0x242e5871086e3 0x1762564c00d0016 0x11ec3b44acb8972 0x2b362e487148ed3) (w 0x123c18480df058d 0x17da567c4db0bee 0x4c619282770262 0x1542568c4170aad)) (q (w 0x16544924ad38456 0x235e46b85da95ab 0x1dd403984770d2d 0x2d425984ad0036) (w 0x1cb413c85d9015e 0x24346869111e2 0x175256bc00d0016 0x12cc3ba861f0ed2))) (q (q (w 0x1b64226844695b3 0x5fc56c85d90e5a 0xbac1748ad704ca 0x6f40c8858111ae) (w 0x9c00e802b0552 0xa44125874d0e8e 0x172c3748431014a 0x2c004800d0f02)) (q (w 0x1ac200ec7510eba 0xb401383bb073e 0x2400586ef08d6 0x11bc3a8402d801a) (w 0x7600e802d0eda 0x11bc4a684e9130d 0x74566402d886e 0x3400580090f02)))))) (q (q (q (q (q (w 0x113639689aa803b 0x2943a3c29b04c5 0xb8c3ae824b051e 0x2c00685c90e2a) (w 0x1d3600e87650012 0x1c542568ab500e5 0x11dc3a684a50b92 0x1ce006800b0012)) (q (w 0x52c3c486130a5d 0x253406b8317094a 0x23c44a5821304ee 0x98c26a868d0d26) (w 0x294237876912fe 0x242e4871505c6 0x1d94147800d0016 0x1db405a824b003a))) (q (q (w 0x2532039c75d00e6 0x52e052846f0db6 0x24aa109c0c708d1 0x12cc13186910e5a) (w 0x1c5436dc2e3014a 0x2403987750b92 0x1d94147800d0016 0x763ae824b003a)) (q (w 0x1ce2fb815d01a1 0x34005801d0e21 0xe14316401d8012 0x1d362ca85f481a3) (w 0xa3c18a80b904ed 0x743a843158496 0x1d461718354803b 0x23fa39ac4e90e69)))) (q (q (q (w 0x8d41a6475d83ba 0x1da633f81928ecb 0x24a3b6c22b0ae1 0x6742aa40938142) (w 0x9840f883548eeb 0x12b422341f185be 0x12b42ee4781886e 0x7456487588f13)) (q (w 0x1d662378988803b 0x23fe34d8635129d 0x252e0b6816904c1 0x1ad24a6c3350c09) (w 0x1b4064494f92e2 0x49409385f6930f 0x1694287860a824b 0x126c20f856e9357))) (q (q (w 0x2b2621a8454956b 0x2b3621e84d708a5 0x24f256bc4e90bed 0x2b6625986db0b8a) (w 0x114a56dc15701ad 0x1db256ec43d09d2 0x67c358476d8466 0x2c004802b037a)) (q (w 0x9e00e8027001a 0x10c2015c76d0355 0x9c006800b0012 0x6ae062828a804f) (w 0x11a2218c5290939 0x604134476d8716 0xa843884adf85be 0x3400580090eaa))))) (q (q (q (q (w 0x322004c027003a 0x167c302400b827a 0x762d18aba801b 0x9e0bf824f04c9) (w 0x1d5614e832913b9 0x2cc229812701ad 0x11542068452824f 0xe1c1c288f2881b)) (q (w 0x2aee17185e291e7 0x17e2570c4df0a39 0x17ca571c4f30636 0x44c1644ae589d2) (w 0x190c0174ae7823a 0x9c56f80dd14a6 0x1d2c06ec0a502ae 0x1622321c78b00ea))) (q (q (w 0x2447e45898012 0x16e004805a91fb 0xbfa37fc0090dfd 0x242c742ff8012) (w 0x132600484c88b1f 0xf2390c0090e41 0x243cd403d8012 0xee004803a8f37)) (q (w 0xe2035c00900d5 0x2403340398012 0x1a6004806880cf 0x28e23d5c0090f55) (w 0x2416b4a398012 0x260048a6285af 0xa2a531c23d11ed 0x12d428f4ae98e56)))) (q (q (q (w 0x12c4570415582aa 0xa3c13a4427884e 0x3c37344b18496 0x1b9e3e580110026) (w 0x2bae1cc81a50079 0x153a576c3990079 0x2362575c55115d6 0x17d40ae8125042e)) (q (w 0x3c0098716842f 0x181238bc7d70022 0x1844577c5ab066e 0x2bce19c860695e3) (w 0x123415b855d0cbd 0x1c9c35d872d091e 0xc9c356863895eb 0x1542193c2d905d2))) (q (q (w 0x96437246ad833a 0x19dc316892d01ce 0x884326865711b2 0x102c095808b0202) (w 0x1afc24681eb0bee 0x2be608680fa95ef 0x2bee1fe811d00b5 0x8d41a7806f0b65)) (q (w 0x2bfe02183b895fb 0x17742c282dd0c71 0x8540404b018bb2 0x82447d858e842b) (w 0x77c2ba48fb8ace 0x2c162bd855e9607 0xeae1de83ab077d 0x262583c1910aa5))))))))) (q (q (q (q (q (q (q (q (w 0x1a644884b098196 0x3e42504b0b8dca 0x2c3e259892e961b 0xb2a4dfc57d137d) (w 0x53c28f4b1181f2 0x25ce4a189729627 0x1fd4028c37b00a1 0x2c561eb849a86f7)) (q (w 0xdea58bc3171221 0xb542ed437b8c32 0x265e4cb87e28c33 0x1a8620389430d41) (w 0x2772207c411081d 0x13cc2294411853a 0x29413440b38166 0x26e64dc87ec9633))) (q (q (w 0x1b4c58b4b1b8fea 0xa4c05282e30496 0x2c6c3eb8993163b 0x184c30f87fd0fb6) (w 0x1f2c1bd87f90fea 0x1463fa8051132e 0x17721bdc23b14c5 0x265e17387db8976)) (q (w 0xd62531c12f08a5 0x18f4291c5230b7a 0x18dc39f87410df2 0x1fa40ab8473062e) (w 0x264a58dc29300a2 0x1443f484730c86 0xa4c348866d0db2 0xb844c946438fae)))) (q (q (q (w 0x236451a85250f4e 0xd5c1ac81f30476 0x139432186b70dee 0x55c1498b1b09c6) (w 0x1e2c03a874b08e6 0x1f5c18b80510fd2 0xe2a271c7f50f96 0x136c31b464386fa)) (q (w 0x1e9e254865d0e97 0x2b6252bc46d14ad 0x26e42714ad9852a 0xb9432444e38fea) (w 0x11444ff85d89373 0x2c6e26f84350966 0x2c7e1de83790719 0x17d2590c4b30bb1))) (q (q (w 0x27040944b239346 0x147c15786330442 0x11b4137896512f2 0x1f7c4ca87e309be) (w 0x1cc436c89430df2 0x12cc2ec872d0e4e 0x1fb42e487f90b02 0x1443f4878b00ea)) (q (w 0x92c509407589c6 0x1d603a87f48253 0xe641c68627077d 0x14c2a885530b3e) (w 0x1d43fe808500fe 0x262c3e944e38322 0x11543f146338522 0x1f7a3c5c391073e))))) (q (q (q (q (w 0x92c13c44e389c6 0x189c58f83be8fa7 0x1f7c042807f00a6 0x9e436f878a80a7) (w 0x1f5c31980b50496 0x153c21a87cf0602 0x167c3fa89950fc6 0x138c03a87fd00a6)) (q (w 0x1443f484730fbe 0x1463f687f51326 0x147a029c32f0c09 0xa0a03ac3091586) (w 0x1443e5407f832e 0x21618b84b080a3 0x98a180c2d90bb5 0x235a271c0a50522))) (q (q (w 0x1edc398462785b2 0x24dc13746338e5a 0xcfc141445788ae 0x1ede26f897c8f17) (w 0x274a3e5c28f1331 0xc743d747cf8966 0x1f7e33886dc8faf 0x1d223f1c0111471)) (q (w 0x67c45f474980a2 0x172442e47e9905e 0x4439047ed90be 0x1fd6028800f0026) (w 0x154a005c0970015 0x1442d484330e92 0x1b5e36b87f48ff3 0x4400780130e31)))) (q (q (q (w 0xd1c3fc471980a2 0x3c00986b08ff3 0x1ca23fec0510022 0x105c3214729812e) (w 0x262e1158a508c87 0x155a0b9c1ef02e5 0xdcc36341ef8b3e 0x1b1e14a86da86e7)) (q (w 0x28c236dc5371609 0xa444bf49938eee 0x7e12e801e92ff 0x23ca4cac46f1381) (w 0xbac19340238046 0x133402b84ce864f 0x16b403885ae899b 0x16b6125897e899f))) (q (q (w 0x7a2d7c293162d 0xb8c193401f8bde 0x1f8e02887e2864f 0x226c43c86c71015) (w 0x1b1c40148f3907a 0x20d442b897f909e 0x23ce4798463018a 0x1f8a4ccc0c508c5)) (q (w 0x174c14349c18466 0x4c007879b05ae 0xd1c1a287490022 0x184c30149d380a2) (w 0x28c60a1891c9427 0x1404231860308c2 0x184c505805108ee 0xef41f9838c9473)))))) (q (q (q (q (q (w 0x3c38a438d8776 0x1c5602880110026 0x2442528c5c91181 0xe6c23046d38da6) (w 0x2c1611a85b09587 0x181258bc129102d 0x16943014b1f8b4e 0x2c9e1a28b1e964b)) (q (w 0x2ca62e3869f162d 0x163a595c119060d 0x2b6a2c7c05103ba 0xa0a56dc0a5052a) (w 0xbdc49e4b2d8336 0x134a17bc47302ae 0x128c24d811307f2 0xfac1234b2f860a))) (q (q (w 0xfd426944138826 0x104c251849b0226 0x2cce0ec82c49663 0xe5c16b80370682) (w 0x3ec44783bf0736 0x4f404b81131436 0x2cbc59884a30936 0x118c30a85c90b96)) (q (w 0x274c5394b3580a2 0xebc1d883fe966f 0x1e6c59b80c6875f 0x229a1d8c05105ae) (w 0x204259bc4b3095a 0x210c459887f15b2 0x294430a85cb1673 0xb5a59dc72d0db2)))) (q (q (q (w 0x29a259ec051001e 0x20dc59fc2930616 0x2d0641c88351002 0x294459b8b3b0ecd) (w 0x181c51886029677 0x25c07d4b4380a2 0xc1c24e82c5168b 0xf6c02b805907de)) (q (w 0x2d1e59e85a7045e 0xb8c14789f30f95 0x189a4f9c69b0d22 0x201c4318291014a) (w 0x23ce4e688f313e6 0x11cc0ab829301b5 0x23cc41c88351002 0x176206dc66d1166))) (q (q (w 0x9142c080db0e5a 0x129426982cd00aa 0x10c24e83d10ada 0x1b4062813d0b62) (w 0x29442e585fd168e 0x174430a80af089e 0xefc01f837d082e 0x2cbc5988b350c86)) (q (w 0x11842318b431676 0x2d0206dc0510b92 0x12cc2ef87330c7a 0x210441b82d50b02) (w 0x15426948f39072 0x12740c683ef13e7 0x10c39480150372 0x17442e485cb0762))))) (q (q (q (q (w 0xdf420b84631686 0x2cf4113805108c2 0x182c0a1874913a6 0x105c32183bf01b6) (w 0x2cec5978b31166a 0x172423084631686 0x126c08980fa81b7 0x50c1a442278946)) (q (w 0xefe55585d88763 0xa3c4ad49d3886a 0x2cd62e5884292b7 0x94c2a286b51681) (w 0x10d42368837106a 0x1f8c41e8343068e 0x15441ce839f0462 0x172442484b306a2))) (q (q (w 0x11b44c04b3b8b96 0x2d1e47080da9303 0x20fc4fa899b1301 0x146c2c084231662) (w 0x172c2e488490966 0x299c1ce8b349303 0x20ec1428345068e 0x2d4400499b8b96)) (q (w 0x266c5a5c8351693 0x21242c08b1b1096 0x172c23683910b92 0xfbc1ed499b815e) (w 0xd0c1a388f2969b 0x181c3018745123a 0x135422a899b0ba2 0x212c35e84350a36)))) (q (q (q (w 0x172442485811636 0x1442e5846d0722 0x10d435e839108a2 0x23ce2e5883d08da) (w 0x266e41b82531069 0x20dc5a7c253077d 0x299c42283430a6e 0x1fe42d4859f106a)) (q (w 0x181c3018235166a 0x21242598581086a 0x20ea5a8c5cb0b92 0x26045a885cf076a) (w 0x20fc59789818b96 0x146c26f84d71096 0x2d4626a85cb0b92 0x107c28385ab14cd))) (q (q (w 0xb14158883696a7 0x14dc167865f16ab 0x16044228ad50bb6 0x299c11782350b46) (w 0x1d9c256883f09fa 0x1cec39c89710e02 0x2cd45a9884b0be6 0x17244248593083e)) (q (w 0x2d4e26a85cb086a 0x13e427e87490589 0xac441f88370aa2 0x2b5416784ad0386) (w 0x25c438085db0bb2 0x25f439d87390cbe 0x21242c084d50a6e 0x5ea56ac5cb0b92))))))) (q (q (q (q (q (q (w 0x2b45844b578346 0x1ba42a885cb034e 0x164402a820916ae 0x15c424c83d107ae) (w 0x299c2e48ad30aee 0x2c262e584f909fa 0x1114080846f0151 0xf2c00183850896)) (q (w 0x23641ee86630d92 0xf04095871f0c9a 0x123424782210b36 0x250c35d85f70be6) (w 0x176439687270db2 0x2114584883f095a 0x1f443ca858115aa 0x2d4c26a8435089e))) (q (q (w 0x19362e585c91092 0x1144331c46f1001 0x2c264b8861895ab 0x18645abc63b14fd) (w 0x172c326884296b3 0x21141e085768c9b 0x197c35d8537091a 0x25d4129872d0e4e)) (q (w 0x12b441b88351072 0xd041168345066e 0x13ec3028a67107e 0x212c30985050a0e) (w 0x212426a8b530c9a 0x19362e584350b92 0x24bc2bc85711089 0x17dc39c89710bb2)))) (q (q (q (w 0x17244248309045a 0x12b43b34b538b96 0x2d6e2e585c91092 0xadc072892d077d) (w 0x163c2b788370af2 0x212425687570f2a 0xb3215bc5cb0b92 0x2bd4421883715a6)) (q (w 0x4ac46c82b7108a 0x123c20583c101be 0x1aec2fb85f3091a 0x2d4c5ad87271286) (w 0x21243e88795095a 0xade10785cb0b92 0xe4441a827108b1 0x210c2a8854f034e))) (q (q (w 0x1c9c31a89430bee 0x15fc49783bf0e5a 0x172442484350a6e 0x45447e42718b96) (w 0x8ac112836306d2 0x20d441c829f0506 0x163c41b876114fe 0x1d9a08ac0510b96)) (q (w 0x2bd639c8ad392e2 0x2d4c1388845022a 0x9c62e585c91092 0xa7c41a87591001) (w 0x74c02d4b53886a 0x74e028811111fa 0xd8c0b0823f00b5 0x2d4e0288b5306ca))))) (q (q (q (q (w 0xb542bc8a6f0579 0x2d4c41c86190622 0x1724424858f106e 0x126c1e881d301be) (w 0x20fc13884a5093a 0x1934301884b056e 0x1cec31a85cb086a 0x74e39c86a512e2)) (q (w 0x3e402d88fb00d1 0x1441eb83d101e2 0xafc29d81ce857b 0x1a2441a82530dca) (w 0xb6c41c864f0662 0x176c15e88370c32 0xc2411685710af2 0x1ce44b886a503a6))) (q (q (w 0x12e410787d10eae 0x126c2e488490976 0x9c4252849d01be 0x180c42582b7107e) (w 0x15642e584350c9a 0x17dc184811483a7 0x1934301884b03a6 0x154442141158b96)) (q (w 0x2d520e9c5cb0e92 0x255c2b282cf0386 0x1ce432f89710e02 0x21242bf85370e76) (w 0x25f447dc5cb0b92 0xf0408a884503a6 0x20fc13884a50936 0x180c4258435056e)))) (q (q (q (w 0x74e03885cb0c9a 0x10a432481f30b7d 0x17644ab84b90976 0x1c14380872f0e1a) (w 0x1d5c1e085951246 0x13cc32986cf11b2 0x13c43e88795041e 0x1934301884b03a6)) (q (w 0x2124422857f1082 0x7320e9c5cb0b92 0x15842fa8171056a 0x180c2ca884a83e7) (w 0x1162138c5cb0c9a 0xade27985f7025e 0x180c52dca5b1095 0x16a5a9c5cb0c9a))) (q (q (w 0xf4c1e6806b03aa 0x3e416281d314ce 0xab441b80f701e2 0x197c3978957059e) (w 0x248c18487030e0a 0x212c28d84350bea 0x127429b85590c06 0x12b441f849b0782)) (q (w 0x19342e585c91092 0x15645a98051094a 0xab60f3805a83a7 0x1a1426184bf03e6) (w 0x86441f88d90936 0x13c427484f30782 0x17cc2fa89230ac2 0xefc397870504e2)))))) (q (q (q (q (q (w 0x1f443ca81d3125e 0x1934301884b086a 0x1724424857f0a6e 0x7320e9c0510b96) (w 0xac40f686390d06 0x1594491821b02e2 0x12ec41f849b0782 0x255c25284b9095a)) (q (w 0x197c4b887010bb2 0x15fc0e9873b0e72 0x10d43e887570a6e 0x172c2e488490c9a) (w 0xe442a7884283a7 0x172c21a83850ca2 0x1e8c10382c483e7 0x76c15e8571046a))) (q (q (w 0xf5c533805b0dd2 0x3c407b83d507a2 0x63a0edc05101f2 0x16fa138c175157e) (w 0x13c441c83e506a6 0x74c2fa897d0c3e 0x12cc05e8841107a 0x1c3449789571076)) (q (w 0x1c14380872f0e7a 0x16542bf87d10eae 0xd4e2e585c91092 0x1294256849b107d) (w 0xf962e585c91092 0x206c18b86651069 0x20e430f88408ca3 0x16542fa865111e6)))) (q (q (q (w 0x2102328c54f0b96 0x20f432888f303a6 0x250c41d80bd0a9e 0xf9449787270e62) (w 0x16541a989230782 0x74e2e585c91092 0x20e42a78b3b1075 0x184c1a9c6151082)) (q (w 0x74c42586030c16 0x2f447941d38b96 0x12cc497883b0e62 0x212430988410a9e) (w 0x1d22328c5cb0b92 0x51c2a8854f0836 0x74c32886050d07 0x20fc27b883c8ca3))) (q (q (w 0x1ba642084ad0c9a 0x2104386c46d1635 0x20ec05e883d0c9a 0x21242bf854f0722) (w 0x74e0e985cb0b92 0x172c0e986511095 0x28e4326883c83a7 0x74c42146518b96)) (q (w 0x11e45a341d38b96 0x23cc5488980957f 0x1b6441d8abf107a 0x12cc49787310e5a) (w 0x172c2e488491082 0x1edc540883c9303 0x250c4c0884b099e 0x12cc497883b0e4e))))) (q (q (q (q (w 0x172442485591082 0x26fa4c0c1d30b96 0xf941da83810cc6 0x8cc2d98419082a) (w 0x10d42e488490aa6 0x260423d88e1107a 0x172c2ac81d3099e 0x12fc15681cc9523)) (q (w 0xb3424d86850222 0x20dc41f88d9058a 0x5c415a84e909e2 0x17d42f982b70782) (w 0x1c144a18923124a 0x1cb439787270c6a 0x1f443ca892f077e 0x74c2c9857f0a6e))) (q (q (w 0x10d42e488491302 0x20e2088c0510b96 0x187c4ab88d91372 0x14ac397813309e2) (w 0xfac38285f50be6 0xf041ed892311f6 0x129425c84bb07ca 0x83c11782350222)) (q (w 0xe4420e83990b66 0x238441e84351522 0x1f443ab879508f6 0x74c26789810b26) (w 0x1724424884b0ab2 0x4462e5883b0b96 0xab624e813f14cd 0x12b41f2883f0832)))) (q (q (q (w 0x172c2e48849094a 0xd0c4cd42b7846a 0x172c5828a670ff2 0x16a442143eb846a) (w 0x10d415b83bf07d6 0x28e4309883d0c0e 0x14dc2ac89810222 0x172c2e488490afe)) (q (w 0xb3441b411183a6 0x20fc0e1843501c2 0x14440a08925107a 0x299c38286bb0a2a) (w 0x24bc2d5872f0e4e 0x194442084b3166a 0x1f443ab87950c02 0x164c2e585c91092))) (q (q (w 0x74c088841f09aa 0x20f432685188283 0x8cc2a9883b073e 0x50426785b300da) (w 0x172c0e98111083e 0x267c49741118ab2 0x212425986e88283 0x17ea0e9c5cb0b92)) (q (w 0x11821f5c6e50e72 0x3d404c46e988ee 0x18624c0c0c111f7 0x20dc4cfc9b30c76) (w 0x2a4623c86429373 0x11b42288ad30dc1 0x153c41e8391086a 0x74c26a8849017a)))))))) (q (q (q (q (q (q (q (w 0x17242e586511082 0x172c41d85cb1086 0x88408186608ca3 0x147c044812f019a) (w 0x25e452b896504de 0x18d44a186a10df2 0x1cb439387310db2 0x193442085d908da)) (q (w 0x13543e88795086a 0x2124328884b03a6 0x210a081c5cb0b92 0x172c097c83b017a) (w 0x172c081883d0c9b 0x172c2e488490b02 0x5140a382848207 0x19862d188428ca3))) (q (q (w 0x2afe2ec863b0c6d 0x212c569c59f1085 0x164c2c089a11677 0x212426a81d30206) (w 0x172c08888450b92 0x18545798a668207 0x211433081030b4a 0x26820e9c5cb0222)) (q (w 0x17244248b47856e 0x74c42585930206 0x27841b24b538b96 0x1ce430f815f12e2) (w 0x268425985f31082 0x27862e585c91092 0x12cc420815f0a5d 0x174c2e889a1094a)))) (q (q (q (w 0x16845338b5313c2 0x40c0e9884b1086 0x211433085930b02 0x172c2e488490222) (w 0x186407b883683a7 0x1ce441f8971093a 0x2afc31b84a5095a 0x172c2e488490206)) (q (w 0x3d44ea806693c3 0x12741eb813d16a7 0x129425683e5107e 0x44442285c91092) (w 0x27725aac1030b96 0x210c40d8b5b8542 0x278441a8b470b96 0x40c42185a114ce))) (q (q (w 0x211433085930b02 0x21240e988390222 0x211459d85cb0b92 0xd4a0e9c5cb0222) (w 0x4444228603137a 0x2cd40e985cb0206 0x20fc20b82ac86a7 0x212425284ad07ca)) (q (w 0x19a408185cb0b92 0x16042a8854f0462 0x212c1848b3503a6 0x172c2e4884906a6) (w 0x4f404b8af88463 0xea423b86970a5a 0xab624e80ab0a9e 0x14bc08a815f14cd))))) (q (q (q (q (w 0x20f45ac88390c3e 0x20dc15680bd08f6 0xf4424e83d703b6 0xf94420883f07aa) (w 0x211425284b3095a 0x212c59a85810222 0x74c08182310c16 0x4562e585c91092)) (q (w 0x2b52118c1d30c99 0x20f421a854f0722 0x176439686350462 0x16040e98b35022a) (w 0x4562e585c91092 0x74e18e825304f9 0x2112118c5cb0cc5 0xd4e2e5811115a6))) (q (q (w 0x193622788f316a1 0x210408183531425 0x16042ec87310c9a 0x172c08a85c91092) (w 0x964046862886a7 0x2b1c1df88d9106e 0x16fc1848541042a 0x16842118a670bea)) (q (w 0x153c1da82330b26 0x1f443ab87950aa6 0x1c3c0818111108a 0x176439389430e5e) (w 0x210c1c283810b02 0x2362e585c91092 0xa2c41b831d1069 0x17d45338309158e)))) (q (q (q (w 0x21142c986610a9a 0x85608185cb0222 0x187c2ea829f1695 0xe445a484548a83) (w 0x13cc274883f011a 0x212c31a844509e2 0x10d4118844706a6 0x210423d872d0db2)) (q (w 0x16042ec87310c9a 0x172c08a85c91092 0x69c47d800e8cc7 0x1544331883515d6) (w 0xe7422a80af042a 0x210c41f808d0722 0x212c27484f109e6 0x1934420847b06a6))) (q (q (w 0x8c422284470136 0x1cc436c86351286 0x16042ec872d0e4e 0x10d408a85c91092) (w 0x172c41d80510b96 0x180c15b8606811b 0x12cc42081030c26 0x8562e585c91092)) (q (w 0x4d429885cf0a59 0x2ac2a982ad1382 0x20e2118c49d0752 0x239c30f87391612) (w 0x2d5409a88350a5e 0x164c33082b714ce 0x20dc1ea84b31082 0x2114252849d03b6)))))) (q (q (q (q (q (w 0x2124256883f0222 0x212c08183e50b92 0x18b2156c5cb042a 0x170c12c825b03e6) (w 0x24fc18f82bb0cae 0xb5439687271286 0x1d5c3ca86190622 0x20dc06f83c10fa2)) (q (w 0xab408a84f309e2 0x12740ed823108f6 0xf941ea83d107ae 0x12b441f8111108a) (w 0x2104081844f094a 0x85442588430966 0x17244248581011a 0x94c4d841158b96))) (q (q (w 0x11bc41a8455063a 0x1754400828d053e 0x45441c861f0a82 0x11ec156854f0722) (w 0x85442588430462 0xf5c24e81db106e 0x210441f83d507a2 0x129425984ad07ca)) (q (w 0x21142278435011a 0x21242c081030222 0x20ea046c5cb0b92 0x172c046883d08f2) (w 0x444470883a8223 0x172c046883d0206 0x262046c5cb1086 0x30403341038286)))) (q (q (q (w 0xce419b8a668223 0x2a651180a8822b 0x76e0a3813f0939 0x153a0f9c4ad0bb1) (w 0x4f45a24215882e 0x96e2d5860a8463 0x1272156c0c30515 0xf4402d84c301da)) (q (w 0xdf41ec42b780a2 0x8b40f04353882e 0x3c009807683c3 0x6a203bc0510022) (w 0x51c50743e58466 0x14b60898230889f 0x150625189410936 0x28c42a8464d8832))) (q (q (w 0x198602882870aa6 0x198e02885890ae1 0x2aa334c05115fd 0x2ae297853307ea) (w 0xa2a065c45f0195 0x272a3abc6051382 0x1f46028850f0a22 0x2386028801314c9)) (q (w 0x63204ec2950139 0xe742aa48f3840e 0x75c078805a91f7 0x26c602882c5058e) (w 0x1622176c1f905d9 0x14447e458980a2 0x16e028805a91fb 0x10248ec0511239))))) (q (q (q (q (w 0x144021404180a2 0x10ce02884328087 0xbfa37fc0510dfd 0x1443a242ff80a2) (w 0x132602884c88e8b 0x3a009c0510025 0x144008400f80a2 0x1eae02887aa8023)) (q (w 0x2216bc05105ad 0x14457d400980a2 0x26f616181e080a3 0x14dc4ab857f1359) (w 0x272e1e188f6935b 0x278617e82fb00b5 0xbce17982f100b5 0x1582507c5ab0c09))) (q (q (w 0x1ce4380865f0562 0x289c2a942b18e76 0xd1412d4a138aa2 0xbee17d8a0c9447) (w 0x29c2506c2a10085 0x24ac0fa8217020e 0x1cec3a8835711c6 0x41e17186b70e5a)) (q (w 0x126c07883d100b5 0x12b424841f5893a 0x90c08b805a842f 0x1246154836306ca) (w 0x182a15bc4fd056d 0x188c3014a27867e 0x16a42d58b3c9463 0x6f4101824494cb)))) (q (q (q (w 0x25bc35a4203837e 0x29124b7c2d514d2 0x29a64ba82bb094a 0x4c00780110035) (w 0xe9c007803c8037 0xa644ee4a71874a 0x28e0518a8495a7 0x1454062854d08d1)) (q (w 0x2be6061846895ab 0x1c2e00780130e15 0x67c14e86610821 0x2bee1d28556853b) (w 0xd5a57fc9c10aa5 0xd1c0d5435785c6 0x299457d80388357 0x2bee0d5828b055a))) (q (q (w 0xf2532c0c514c9 0x16a447d4b09874a 0xd1c05f828a91f7 0x2cee282810a817f) (w 0xc04354c6a90575 0xa042ab4b4585b2 0x2bec22f879e968f 0x200a57dc1a70516)) (q (w 0x144c3f14b49814a 0xc141dc4b4b8a2a 0x306060846896a3 0x1c2a5aac59f0c15) (w 0x1c2e28184ff0022 0x2d760a1813d0599 0x26d64da89d71135 0x275e45084df116d))))))) (q (q (q (q (q (q (w 0x2d7e45d846d1149 0x2d8645984df1139 0x233c45184df1171 0x2d9621a886696c7) (w 0x186a518c3351461 0xa5c439461b849a 0x2da614b886c96cf 0x2dae11a822d0ae1)) (q (w 0x2db62c0857b118d 0x2dbe1a083430021 0xea25b8c1d902f5 0xa3c4414b7388b6) (w 0x62c1064b7590ba 0x2de604b80c896ef 0x1e6a5bdc3a10079 0x2df62848013001e))) (q (q (w 0xaea5bfc0710691 0x1aaa5c0c24d05a2 0x16cc3fa46ab86be 0x2e1639484689707) (w 0xd3a5a2c24d1689 0xb5441c434f80e2 0x137c4d04b8785b2 0xd741af85329713)) (q (w 0x219c05a880486bb 0x2e2e497886e86bf 0x21121a7c06f069d 0x228a5c6c9a9125e) (w 0x130c02d4b8f886a 0x15bc20f85b49723 0x50c59e44938926 0x15d41ea85b49727)))) (q (q (q (w 0x2dac0eb8b958ae2 0x212458b885e972f 0x75c2ba4b179146 0x2e6e27c84209733) (w 0x21025cec5951179 0x24bc4e84b419682 0x278c1b34b9f8bba 0x21cc18888849743)) (q (w 0x21cc18e885e9747 0x291e52388b6974b 0x3c16b87e30515 0x69e0d3828a85af) (w 0xa0c01c81a11679 0x27344cd4ba7850a 0x218c18b884c9337 0x2eae27b84609753))) (q (q (w 0x2de60cd8b790515 0x3d403342d785ae 0x2ebe0c1817a975b 0x228c4248647102d) (w 0x21b43b088588c8f 0x15bc11785749763 0x2ed625988b29767 0x1c863fa879f0e41)) (q (w 0x226a3cfc25310b9 0x28843f34bb78966 0x2ee617188629443 0x2eee450846f1029) (w 0x2ef61ea84f90935 0x2ad25dfc23f0419 0x275c4664ab587aa 0x2f0618b886293af))))) (q (q (q (q (w 0x2f0e436831110fd 0x2f1643984b310d5 0xe2526ca4d10e9 0x25f44374bc7812e) (w 0x2cf414447798ef2 0xc4443b4bc98fc6 0x2ee441b4bcb90ca 0x2d5c4ba4bcd970e)) (q (w 0x2af63098abc96af 0x228a5dacbb51181 0x28b44444bb7976e 0x2ecc55a89a4945b) (w 0x21b400f8842934b 0x1cde0388736979f 0x2f462b78bb30b69 0x425e9cb0300d6))) (q (q (w 0x13f424f4b7196e2 0x6845b84bd581ee 0x77c1664bd78022 0x2f6e171895697b3) (w 0x2f7643f831710b1 0x1a403580671705 0x2f860ea817a97bf 0x2f8e5b881a30021)) (q (w 0x17ca5f2c0f70599 0x12645ec4be7973a 0x2ecc0094be99606 0x216a55aca77156a) (w 0x220a5f5c8810c6e 0x2efa5f6c85d062e 0x25f45f54bbf83a2 0x2efe1788bbe97d7)))) (q (q (q (w 0x22d25f7c537118d 0x12cc42b4bf18966 0x13e427e801297e7 0x2fde20f85b297eb) (w 0x2fe6284850d0025 0x2fee117822b0aad 0xe3a5fec2f30591 0x1e3c5264bff87f2)) (q (w 0x4c07b84a28f1f 0x74401e83a11803 0x75625180f903aa 0x27ca1d0c207060d) (w 0xf4c00949f380b2 0x4c59e876c9807 0x301632184688edb 0x27ea5c8c4bf1721))) (q (q (w 0x3c47049fb96d6 0x237e46f806a91c3 0x2f82004c009058d 0x255a5f0c2f113ee) (w 0x7fc0044c0792e2 0x4741f784d28013 0x7fc16384a31722 0x16a604c0f91226)) (q (w 0x127424d80f1079e 0x197632e85f49817 0xf542b882330b69 0x303658181df02f6) (w 0xdfc2b7841d17a1 0x3dc0084c0f87ae 0x42608c2cd046e 0x24aa609c33d0676)))))) (q (q (q (q (q (w 0x2fb44664c1593fe 0xbc410082c497db 0x305e5ce85f48403 0xae260ccbdd0bed) (w 0xaa60dc2d9049a 0x6845ca4c1d82f2 0x18e2015c02b183a 0x1cf25cac4bb0972)) (q (w 0x13f424e4c1d8e0a 0x30c1cb803c983f 0x1ce41588c069843 0x43608681628563) (w 0xbac3ed4135826a 0x1f6e37f81f482c7 0x161e2c382e50bb5 0x1ee03c807b06b1))) (q (q (w 0x301e19e833b11c1 0xb3428681dd001d 0x308e07c8c0912be 0x40e6048103001d) (w 0x1c6a389c4b30e25 0x1ac1ed4c2587ae 0x211416c886e984f 0x30ae17989b09853)) (q (w 0x1e603e80790a49 0x1f6179832b06cd 0x196a1b3c0131535 0x8b41634a9b849a) (w 0xcac5d082c6985b 0x10b42954ba185ea 0x77c0bd4c2f897e 0x13c37684bc9863)))) (q (q (q (w 0x1c8c03f86b0809f 0x1bb607c806a897b 0x10d4514c9f91451 0x48e091815a9867) (w 0x128a61ac0a10045 0x18222ffc5ff137a 0x180a304c3390a22 0xf5c55a49bd8a16)) (q (w 0x30de5c385da956b 0x30e61a087ab00d1 0x231a61dc3450c09 0x15e45374bf197e2) (w 0x25c435286190572 0xfbc2514a6f85aa 0xd0c6048066987b 0x228c54e8848987f))) (q (q (w 0x310e1fe849a9883 0x1c7a622cbb50ecd 0xce43fe4c4787aa 0x28c43054c49846a) (w 0x312e1ea871a9463 0x12725c5cb8d1715 0xfbc24e4b8d93e6 0x1ae604b86b90946)) (q (w 0x126a326c41d0c99 0x2bca15bcb91056e 0x1b42d84c4d8c2e 0xdfc0354c4f80de) (w 0x200a628c41d0832 0x314e42b8835127a 0xf6a5bfc06f16fd 0x28fc41c4c558832))))) (q (q (q (q (w 0x186418586a8947f 0x274a354c25305aa 0xce447049d38966 0x1a9c15d4c57866e) (w 0x2dc05089068d4f 0x30d60538c34920f 0x127262cc30b02cd 0x128a62dcb15175a)) (q (w 0x2c12296c49b0a5a 0x313c3044b058c9a 0x180c58286068c13 0x317621a8824960b) (w 0x1b8a62fc1750075 0x169403b46e38c2a 0x181c30183370672 0x12fc24d40778c2a))) (q (q (w 0xff42c84c6187a2 0x3106620881698c7 0x22144248ba302cd 0x21cc46788b9102e) (w 0x126c3218b849747 0x1a3c56c4c65893a 0x254087802895b3 0x2564fc87388053)) (q (w 0x2042087c28f12b9 0x21fc421824d0d8e 0x1b9434c85ae98cf 0x2a340834c6984a6) (w 0x2a3614a80a5020f 0x233c4518b631865 0x114415780069867 0x2d84236843513a6)))) (q (q (w 0x2d864618777113a 0x23640c0817f14a5 0x11cc05282af04ce 0x1ddc503831f1022) (w 0x1a4446187eb0f6a 0x210c436824d05b2 0x250c39886f90b96 0x311439686d90e4e)) (w 0x2da2503c8c1176a 0x22ca529c2a50552 0x2e1c4b14a07940e 0x4b1c8631102))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,396347557091360773),(3,6896264405177887319385992663048196),(4,999919526551707802),(5,14362566807),(6,1153061708111863998),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963883581633183830),(14,1062978720179380399),(15,92367500042293),(17,20855925909872747059740678),(19,1387139475112747028),(20,1269909),(21,628944875251336105736652783783),(22,38386789383549437392363545),(23,2162697),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,1638537),(33,1376393),(34,12080996517),(38,1040432131384615062),(39,2515256503451195987853398637674500),(40,130306960498860),(41,1153061708312879291),(45,13691617436),(50,14942214005766452543494),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,63473212902461088240154199512083202054),(58,871586865458995224971913453600),(59,77078208537449288420507706),(60,1585320401323098129),(61,1441187619047669777),(62,77378779596215884910551200),(63,855785096552456355),(64,210015244238895),(65,105564995961000),(66,11437553318590417379366),(68,12617996333166656397331),(70,2039860),(71,1270064574820999191),(73,130869245478029966314749971),(74,1724932538856071221),(78,11363487116369768685587),(81,1967594291744846636895873108328452),(84,1338767789881998520019520950681604),(85,77379554490087314837536928),(86,12080873621),(89,103367843446410118131081241),(93,1582161660512826952449269436645382),(94,130857387614409),(95,1148518521434792083),(96,999917328065093779),(99,100066162565266),(100,117658348609682),(101,122608902652055),(104,14647025561592578228228),(105,1153061707843354831),(106,1153061707843297487),(109,77078208514932391741685975),(110,3791545958151199994348762772600654274664382468),(112,470968576149796767899684002923542193684484),(129,5111716931693953180404876351537299),(130,11806208975238511067165),(131,1416267472091390162436849299826904521204875268),(132,841895944026646563144132395037),(133,1148557009174143198),(134,105563922088091),(135,8438017250200514750689917654179890),(136,968380583385489559),(138,9408767325230800994356),(145,10625756950164750401559),(146,210015244001311),(147,6937277357470449232260528605437972),(148,11437373172956055117849),(151,130856313585716),(152,115463853326510728799469599),(154,12886220955),(160,4686036005155968368732),(165,27808503854852064005210137),(170,12986944728738331893789),(172,1541621599501957116888347532460036),(173,10625756950164884652056),(174,210015244378174),(177,208915598319645),(178,123156108132508),(179,3578961118364252413977),(185,1342132618984276011),(196,98967523492005),(197,98967322140834),(198,98967590576290),(199,98967590600869),(201,161631296610338),(211,1040435979809579158),(212,819750800968704162),(213,1148536114761744543),(214,1035927981531652258),(219,65289669010055928265121957),(233,11437553315291882373142),(234,549711574064342531236320092331),(237,120960977461407),(240,860289794953273506),(244,1342104578082299938),(245,1558297154291458074),(247,1148547113099509926),(248,792374714829109685930913316909),(249,208915598770267),(250,8670969634721742938284),(255,104466155413658),(256,1067459227311104173),(257,7084378482304758366344),(264,105564995944616),(265,8191322751510791831698),(266,130857387548875),(267,12765709898993713627162),(270,11437233557518980341782),(271,11437481256048577101871),(273,128452426897000134244384806),(275,8191340768108593004690),(280,102265051635863),(290,105564995961004),(291,123159329751244),(292,13423386818),(301,1148544913472209071),(311,1720444883154165822),(312,4827691387954879765471482304831651),(313,187475256262750),(331,1144037462735388731),(333,169882935853116),(334,127006546518185),(342,968378385771577491),(343,115465402853035462873514063),(344,948299853083234391540745519163),(345,25502392380),(347,8670983146620136554655),(350,586854611093760847591421329563),(363,64685132263725575039074459),(374,2210970833029067331860461986643972),(377,112163139592379),(379,29319919527916864939663385),(380,1139515171880214682),(381,1139539911093215405),(383,139101912703165),(384,1711436585125765173),(385,1135012671898730676),(386,1663173),(394,11437373174605322559519),(399,210015244214319),(403,20770729053268071102268319071845089284),(423,1144028117624897718),(425,119860459299015),(427,96718677547956825762471968),(430,68010268680583499793031353),(431,963872578731434007),(435,1008919577906888800),(440,12175256455500821782597),(441,337809006997422084),(442,179227039744071),(443,126034132625999394608021571),(445,1582216135617654155650000949919748),(449,31057991499216169809279700014836261993263235383300),(453,1035941177416278210),(454,972888033719763080),(455,13691846853),(457,179225630400578),(464,9298023808193998921884),(468,963883583378350274),(469,69521204585165703364550792),(470,123159329751240),(471,71334740848004541286244489),(472,7084410014100092207255),(479,4612172461069388365874),(498,1076460377775333538),(501,38387453497865138430525490),(502,11363487116369768890393),(513,871613154393549479224541831200),(514,1582186424452580546205703156662278),(515,3383639),(518,12617969311018801291286),(519,12618072894360322195535),(520,1040437629546848425),(521,15034097867),(531,12987079838376420630605),(532,1513262256791076940),(535,14832672962),(536,9482639885863357194394),(537,1148549312122773662),(540,1769960285570908164),(543,14056855885013754511392),(550,230905831194684),(551,122608164495519),(555,314466089897996495039922421782),(563,8523395679932774949014),(584,633900563900765432433706762409),(585,628944875251336107938226593966),(600,11437274093764252966950),(603,15495828025202067570717),(606,69521167601595666316845225),(612,139103322218668),(613,1720444882482872351),(614,138553499295962),(615,139654017663206),(620,28413151358217949631004692),(622,1720444882482815007),(625,11363464595622852968473),(634,187473309876274),(657,7140200491430450142498488272224288),(662,999919527357005975),(666,231454378967090),(670,231454378844210),(672,77077212341207866380173498),(674,15385147558010628489266),(685,1947304454500553425822304321011718),(707,208915598417965),(708,139104127639708),(709,1148557009912447166),(710,16913375466),(711,1071985916682657967),(726,3468379732014017191961),(727,93696436884977388666372121),(739,237501088940082),(767,636378257294269630332454396066),(772,77380661348782630392832159),(780,1711436585125814331),(781,11585118262331840045082),(786,14351864145614343290884),(787,37782916625420250870333460),(788,14499438098204019703812),(789,1148521271623344282),(790,14647012050793696116740),(791,14794586003383372529668),(792,14942159955973048942596),(793,115153763410032676957773849),(794,3449175),(795,1720444882952658999),(796,14315015698961427202052),(797,3137917),(798,3547457),(799,242664660703714292890232872985),(801,126457461932231),(802,3252489),(803,102767992790125914090045508),(804,14499483139698522718212),(805,14610163604140780027908),(806,77077839544019371282784442),(807,14942204997467551956996),(808,122607896027295),(809,14351918195407746891782),(810,3416373),(811,14610172612439680614406),(812,233103042428978),(813,227055728476210),(814,4686036005156035461182),(815,231453774987314),(816,1040436529632567462),(817,1139541563380416668),(818,130857387352233),(819,77078319276469324007325883),(820,936859236700815528),(822,3449113),(823,14093884482798926389303),(824,3547417),(825,3219739),(826,11437733460926311882802),(830,1531274456948473924),(831,3252519),(833,130857387679935),(834,3219755),(837,235302065684530),(839,3121493),(840,3449141),(842,3547445),(843,1013430327178879126),(845,3449143),(847,3547447),(848,15237582610421116452943),(849,767594763965891369342295531570),(850,3416379),(851,15495544278082228994074),(852,4612172442925231693850),(853,68010268698602296349024441),(854,130857387286697),(855,130857387212871),(856,126456857641106),(860,8634076146023695310995),(861,3383643),(862,3514711),(863,3416411),(864,3187015),(866,3252551),(867,4612122903328927924249),(868,3219787),(870,3318091),(873,1764723158218520291320311362822164),(875,1071983718397493406),(876,3449173),(877,199018987479114),(879,2810167),(881,1148554809076883639),(882,229254751731762),(883,113261375897624),(884,1121520017173307590),(886,8080606256072827879579),(887,109964183224466),(888,20771418766623103065175181218470658098),(892,3514721),(893,1053948976305422442),(894,3449189),(895,139103053766828),(896,3416427),(898,3481963),(901,9371959421970586910846),(902,4686036004055785594950),(903,3481969),(904,136352462291090),(905,8265015132419829768285),(906,1135020367473262716),(907,927841590474686518),(908,927847088032825408),(909,130857655943341),(910,1058466322244468931),(911,1135037963753324746),(912,71939609590682877617750162),(913,968378385838825619),(914,981884780365406231),(916,12215083159),(917,122609909031058),(922,314464276250909056229360156710),(923,1144037465621446831),(930,1153061707239186625),(931,37782326334113491792052244),(932,113262516822174),(933,14093884482799194873911),(934,210015244607550),(936,96718677547956825762471984),(937,1148544913002586302),(938,1040437629345521833),(939,77380661222659848177696918),(940,12617996332616565317657),(942,1148547110146531482),(944,1720444882952609847),(946,9372022455321329320094),(947,25502392412),(948,218256145440802),(950,69521425950597087592038558),(951,8523395679381676802206),(952,14094177265709348806750),(953,869299193969451174),(954,1071983718196175017),(956,14094366416893698367582),(958,1144042956669296749),(960,1531292598890332180),(962,7969961822626277212306),(964,208915598630972),(965,1148520721666203814),(967,9371810782839703068731),(969,8634085152667758051421),(971,14094150241908870070296),(973,972895730032459922),(975,136351656140851),(977,131403384914083),(979,38388006945224995862224951),(981,1071985916682657955),(983,11437260581316170539046),(985,1144037465285902431),(987,1720444883825336407),(989,8043744285420178628660),(991,1531274456747098189),(993,1531277205526167629),(995,136903559970902),(997,11363487116369903132708),(999,1531292599292977220),(1000,1148554259388391598),(1001,11437233557519181594646),(1003,11437553315291949621286),(1005,9335110969269954240684),(1007,2793753),(1009,113261375971486),(1012,16644497575),(1014,12214829110),(1016,11437260579666835972118),(1018,1071983718733037726),(1020,1148549312122708151),(1022,126457663045790),(1128,136354475982937),(1129,1040449724912951465),(1130,127006881947811),(1131,37782916629923850497703956),(1132,14462598659850004201478),(1133,1582191371073917402547305542893572),(1134,986402131136774339),(1135,8080606259921722556562),(1136,136353267695774),(1137,1711436585125814325),(1138,208915598417973),(1139,1720444884026351671),(1140,869299194237984922),(1141,1148538865957069002),(1142,1148547112361484495),(1143,1148557009912447198),(1144,3383607),(1145,103915929772194),(1146,170849024859902946555495235588),(1147,1582216129875072045039775274549252),(1148,22885146716),(1149,1148544912465666214),(1150,1071985916615409820),(1151,8539483772414766191041708695150614),(1152,38388006954229444257472567),(1153,986392784549527699),(1154,8539867496350649926114057868328964),(1155,215420307399721715249061445651),(1156,1148521271623147674),(1157,8781708647058667839690),(1158,2810197),(1159,11363446580124630417433),(1160,93694961032856553415655449),(1161,999920078253678739),(1162,1148548761293119647),(1163,123157382692885),(1164,2629943),(1165,1067474072664383642),(1166,131404995747998),(1167,3383659),(1168,3121515),(1169,1630371791967707210),(1170,199018987479082),(1171,1071985917487964323),(1172,210563054059570),(1173,1711436584052072501),(1174,1769969080590188548),(1175,208915598762076),(1176,127008023060646),(1177,14130642861308592717856),(1178,38387453335714659312222246),(1179,3137879),(1180,869297544769233046),(1181,229253677752355),(1182,12544222869869388275737),(1183,3383611),(1184,1148538315932745878),(1185,3383679),(1186,3416405),(1187,1540340480276627543),(1188,240188175940733168609361428505),(1189,11363464596172608692259),(1190,1153061708312879287),(1191,3121473),(1192,15705358435),(1193,1058467972921188506),(1194,1121496923871953046),(1195,208915598762044),(1196,986406529182982294),(1197,93694149362605961423241238),(1198,1030031402612367521627907743794),(1199,1058466323385409690),(1200,767549120891854861372280422425),(1201,940905159101723957529649315904),(1202,1720444884026662999),(1203,127006882062499),(1204,1040432681274646678),(1205,1071983718196240547),(1206,3137845),(1207,309514329630070912962005499929),(1208,3416445),(1209,227065191194718),(1210,1711436584052072507),(1211,210015244501071),(1212,1531274456747139092),(1213,12986944728738600329241),(1214,210015244607582),(1215,58035154519348314022256690),(1216,986406526565646483),(1217,1531274456747139140),(1218,186922883014661),(1219,117659489460370),(1220,103366625961301253300871193),(1221,102266125508775),(1222,106389051217826615440973849),(1223,14056842373115293614154),(1224,1967626492090138552566260229922841),(1225,69516112662215539636289564),(1226,15532581899011788906521),(1227,208915598417949),(1228,999917878961954975),(1229,102266796671027),(1230,37782510954696409776357408),(1231,4686036005156035239995),(1232,4686036005156035477596),(1233,210564866080828),(1234,76775497467204114537210058),(1235,14056689230934203318308),(1236,1711436584052023349),(1237,1148547112294277310),(1238,563010433741979690),(1239,70730351788226115544768659),(1240,8670956115124821655739),(1241,1720444884026400827),(1242,15034138713),(1243,188574767890526),(1244,460568100962080125731371229236),(1245,1153061708111864030),(1246,1153061708313092311),(1247,4612167954170957676612),(1248,131405465313438),(1249,1148520721598955670),(1250,11363464597822077575204),(1251,29622150964808873643917362),(1252,999917328065355935),(1253,145655974592827369775372087065332959723524),(1254,102266795630643),(1255,1153061707239055519),(1256,8633941019887496151101),(1257,4612172461069723951154),(1258,1040435979809480854),(1259,1144050659828088927),(1260,14094177263506634424379),(1261,11585127268431583174682),(1262,1040435979876753577),(1263,208915598319661),(1264,139101912670395),(1265,15033704603),(1266,1148548761561784510),(1267,210021687222382),(1268,972895730502492310),(1269,1058450378654703779),(1270,1153058408234557624),(1271,93700274307639331088908310),(1272,15503769711),(1273,138553499295917),(1274,1711436585126076507),(1275,855787295844130979),(1276,1878054926186668085),(1277,1062978717293699247),(1278,210564866203740),(1279,3121495),(1280,232759326963731764562383650841),(1281,12617996334815991488582),(1282,12618144953603694714950),(1283,9372081033455184117946),(1284,1720444883153903647),(1285,1153061707440644286),(1286,136901614297225),(1287,1153061707843092655),(1288,227057674838110),(1289,1040449175090118822),(1290,1062978720179642575),(1291,1071983719337287846),(1292,9298082356639026282652),(1293,9298167940975066325172),(1294,96717644530288698228908057),(1295,1148549309102055482),(1296,1585390220445679633),(1297,1148544913472151727),(1298,21103076649220553042591711637287256068),(1299,1148548761762881719),(1300,38387453497865138430500917),(1301,11437553315291949621270),(1302,123159665246297),(1303,12987449133546267705432),(1304,77078319276469324007325879),(1305,1751945887061426180),(1306,14499577742229806120964),(1307,1720444883825025079),(1308,140204444491991),(1309,208915598368813),(1310,1053947874444697664),(1311,93094372470733871977480228),(1312,231452701007907),(1313,3791258727931661353671838233134352950737551364),(1314,122060556427291),(1315,16644833369),(1316,16644915299),(1317,227807566806545208016269361172),(1318,9371810782839703584831),(1319,139652339056723),(1320,16711991420),(1321,76775977060028732501606585),(1322,1053965466630742112),(1323,1540300898059345942),(1324,1040453574143320214),(1325,1144042960293060660),(1326,128654940856372),(1327,1906764406487333368679663697018905),(1328,12617996333166656446483),(1329,103366625961301253300936735),(1330,9408915964910835785879),(1331,927840490963058740),(1332,63144699026110621330755484294800957490),(1333,208915598377005),(1334,114859537981652103437107245),(1335,1032513932520806920036964327474),(1336,8523364145386782736542),(1337,855785096552505507),(1338,130857387352239),(1339,120960977551519),(1340,130857387614403),(1341,767561210961707746907247755289),(1342,9150625510284716163218),(1343,1720444882952659003),(1344,1121523315708190921),(1345,1540282755513507910),(1346,240184850066509599230654464004),(1347,1711436584387567669),(1348,3121463),(1349,208915598368821),(1350,172884212901781025687981261556291127525380),(1351,194072191795292),(1352,9187514495933093601479),(1353,1711436584052023325),(1354,1040455223880638665),(1355,1531271706625613849),(1356,12544195846072600993860),(1357,1860040527677186101),(1358,1531274456679751705),(1359,26296645604058976573866009),(1360,12544222869319632461849),(1361,1531277205727256601),(1362,170980635459634),(1363,7084410014100092207259),(1364,29319919527919613047644185),(1365,209463542431794),(1366,999919527357046943),(1367,1148554809076883643),(1368,29319919527919613718732825),(1369,14093884479500391555127),(1370,1062978719441445059),(1371,1751954682080706564),(1372,93696436785893249061896230),(1373,14020088505352482988085),(1374,1148554809278423230),(1375,38388006945223346661892151),(1376,1531274456948473876),(1377,999917878962151625),(1378,869299194237984938),(1379,72241988691608263229661343),(1380,1540279456911376406),(1381,208915598770253),(1382,12618009845614873600022),(1383,7748737179928536761279703933476946),(1384,1071983718800384166),(1385,1040435979809628329),(1386,77077839584549566758051999),(1387,1720444882751512638),(1388,14056981987450776100889),(1389,84628386437726846775926806),(1390,12618144953603694714902),(1391,11363487114170745593876),(1392,106390158035981836896362576),(1393,14093884489945752018975),(1394,1720444884026613847),(1395,995399983804268701),(1396,8228211731660604227730),(1397,1071983718397567122),(1398,1040442028197167250),(1399,1153061707843117231),(1400,1148557008704118959),(1401,1153061707239137439),(1402,25703719004),(1403,38094646038151463995756135638562532266776528470020),(1404,999917328065290387),(1405,631421359645211193615417008303),(1406,9372022478411073536182),(1407,1076487318360604830),(1408,960756323050418865124969414660),(1409,1062978718233223331),(1410,633902377769227309829093777594),(1411,15503769639),(1412,1040449724778561682),(1413,242662544862056434120058617881),(1414,990912328102273171),(1415,208915598762081),(1416,986391685037899923),(1417,106389051217826615440695321),(1418,1058467972988494019),(1419,93701049143017298549768254),(1420,11363464596172608667673),(1421,38388006945224995661078598),(1422,38388006850631809085382681),(1423,1153061708111528111),(1424,208915598770273),(1425,4686036005154961473596),(1426,1153061708111790287),(1427,1153061708111470767),(1428,5111474258871856404499380545429554),(1429,9298023808193998979221),(1430,855785096552505513),(1431,1135030266299637957),(1432,1135030266299637969),(1433,855787295844196515),(1434,16711991348),(1435,123159933067357),(1436,12544821921194979000445),(1437,1148557009174143183),(1438,113261375897751),(1439,96718677692073663307112473),(1440,792349332072929289072020529204),(1441,1153061707239186583),(1442,4612172441275964235802),(1443,8781690619464139595927),(1444,100059182440469),(1445,1148540514955804839),(1446,1053963822665654466),(1447,37782916801080429493313591),(1448,936860336413786248),(1449,571994493996662073095202496662),(1450,1148547113099706558),(1451,4686035996358868475963),(1452,4686036004055584088123),(1453,1121523313560445097),(1454,102815747006615),(1455,1144037465016746073),(1456,285878493085638851393553383942957862697383730275065906),(1457,9372081019710214209631),(1458,117660227100730),(1459,76776087713450685401202812),(1461,129758144225455),(1462,16913350765),(1463,1148531167496462499),(1464,7600900822769125843102),(1465,8228225251256720482498),(1466,1116998272918429749),(1467,584364524697841972512619298978),(1468,64684541936385620895318171),(1469,968387732694122642),(1470,67405695090315589963759774),(1471,932350688801276086),(1472,11584848046354197815322),(1473,9371999958764675776670),(1474,999917328065282203),(1475,864790092890742843),(1476,38388006954238242833793111),(1477,14020579440598725927004),(1478,9298167941526633947290),(1479,138552827412563),(1480,123709890977964),(1481,113262516879511),(1482,14315236402282276978692),(1483,628944875251336105737189810349),(1484,1062978718233223341),(1485,71939388288306286689861830),(1486,128658296529007),(1487,14020579443897663463516),(1488,77380587516749996168183983),(1489,76776087713453984338837628),(1490,9297996782744386895935),(1491,62266837902639098355761298),(1492,7084387493899240202298),(1493,1013430327178879174),(1494,986394981894971547),(1495,779216205366214819),(1496,14094348402495188885598),(1497,129758144315567),(1498,138553901973597),(1499,1135030265761734742),(1500,7084387462558729584693),(1501,16644751449),(1502,1058469622255935695),(1503,8707732500335073534116),(1504,7084387463658375430199),(1505,1035933479894769727),(1506,1135030263882686522),(1507,106663500800151),(1508,7600914343464887763102),(1509,900825491073654847),(1510,864793395117137981),(1511,1035930180957569151),(1512,9372008968164564648138),(1513,628944875251336096391542300818),(1514,8302025745497400500383),(1515,7600900832114974679198),(1516,1058450378587398298),(1517,1711436585058705461),(1518,1035933479626334271),(1519,9371999958763870371986),(1520,7121298999197035692195),(1521,8523323606392395554974),(1522,986392784549527711),(1523,1720503715952058462),(1524,71335294331400890976002211),(1525,14094366420192233250910),(1526,1144050657680343103),(1527,138554169589859),(1528,1135035763991068765),(1529,1008906380478488630),(1530,1013432526403297454),(1531,1144045712696926382),(1532,1004423127856865454),(1533,127006881996971),(1534,7527140881267734954138),(1535,14832697541),(1536,67103463590368790980288686),(1537,986399931912011934),(1538,8486502191234794717334),(1539,1117005970104869047),(1540,9298158932676165722259),(1541,8191345281054673428652),(1542,628944875251336105736921186467),(1543,76775497467204114469912771),(1544,4827755765672994872631162500858019),(1545,927846539149631651),(1546,1544803397839364149),(1547,1720503715952058430),(1548,14094348405793723768926),(1549,11585118262331840045098),(1550,3137899),(1551,1013430877135560858),(1552,7933005284633897877655),(1553,76170997591842810142089363),(1554,1071985918628880557),(1555,8633995072433504403602),(1556,8633913994991197044797),(1557,8670956115125022998715),(1558,846779546028302490),(1559,77379554490088964776108233),(1560,1058448727910678691),(1561,5152356028815065782730765967515701),(1562,2545889393294543290374),(1563,14020390286112150356027),(1564,77077802709064273244840082),(1565,1153061708312797359),(1566,999920628009640090),(1567,631425590553520425547173478559),(1568,12544920994888417247324),(1569,1067475172176011466),(1570,1711506412302762109),(1571,9298230999068242993356),(1572,9408915964360476074175),(1573,1071985918628978861),(1574,1148541614937350303),(1575,131407344877727),(1576,1076474123549687954),(1577,102766959628342596131766326),(1578,1076488967493869762),(1579,1148554258247327935),(1580,3578961116714716536857),(1581,8670969634721742733471),(1582,14362673235),(1583,106663836426386),(1584,1058469622390153421),(1585,138554371711148),(1586,69521425973122233561317558),(1587,8486367063999284781115),(1588,314466391871169947972151992345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476082,get4 s2476082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc0a18c050945 0x23925b4c4790eda 0x319c4594c059556 0x1b1c4024c6790da) (w 0x31ae2e58c668d8f 0x20244288b3f10ed 0x31ae63588c0967f 0x37c25184191891)) (q (w 0xc24301893f0c36 0x312630a808d0c0e 0xb6462487270565 0x31265038c6b011a) (w 0x287c58289d310cd 0x31242c0886b00ee 0x18542e5899b0c06 0x23045038c6b0dc6))) (q (q (w 0xa3c148880680ef 0x94c14989608dc7 0x1754150882a92c3 0xb541268a8c940f) (w 0x2f0c624c08d160b 0x216450386131186 0x176c396869b12c2 0x2274408858105aa)) (q (w 0x1ddc3da87eb10fe 0x21b4447807708f6 0x10ac009842e98d7 0xcdc355835d0776) (w 0x10c55e8745189a 0x187c23d85d50552 0xa941548bce8d57 0x1aac152c5d51186)))) (q (q (q (w 0x31ac447861f08f6 0x266c4ad46ab80ee 0x281c2e5808d10b2 0x3122503c87f08ee) (w 0x20443f587b50eee 0x281c30988c31786 0x160430c872d0d36 0x11dc23180af10fe)) (q (w 0x2d0a503c6ab00ee 0x11dc23186e90c26 0x281e503886c979f 0x2f3c503861f0549) (w 0x230403b86ab08ee 0xa965bf860a80ef 0xd6c46c823d1469 0x101c37c86b50806))) (q (q (w 0xc3434686930caa 0x59c1f68a4b061e 0x11b40ab80a5052a 0xc36168824d086a) (w 0xc3e37182931001 0x127a201c3111609 0x215a086c531021a 0x1ce42fa453191ce)) (q (w 0x29414886d28d27 0x13e1f3804e8d57 0x26a4369c68f1539 0x28d65da8811140f) (w 0x2c161318a9b0d19 0x287650e89190251 0x20644258167110d 0x118c61084609893))))) (q (q (q (q (w 0x2d452b4c2188f2 0x31ae4208801106a 0x2a462318a9108d1 0x2022636c2a11045) (w 0x223443b883b02ce 0x172403b4bcb9796 0x147a637c8bf00ef 0x292a270c4e102a2)) (q (w 0x1472525c0a7096a 0x82c0284425884a 0xdc61ef837080a3 0x2dca1efc5010e15) (w 0x13ec085470b8836 0x2dce27b8bce8217 0x1e3a187c351061d 0x141c626478f8556))) (q (q (w 0x30e62d38c38979f 0x256a049c43b0125 0x934313495b8496 0x150628585408c4f) (w 0x109a56dc47315b5 0x28e406d442788da 0xaf62b582bc81b7 0x2de22b5c5ab15f5)) (q (w 0x11b45254afb80da 0x9c602282709497 0x40a5bcc2411741 0x8457b410381f2) (w 0x37614a80dc95ef 0x15dc5b583f106a5 0x1d242ab87f5045a 0x141430281471743)))) (q (q (q (w 0x167c309860309f6 0x180c28a8ba0989b 0x167c4de800d01aa 0x24e128809281ab) (w 0x15aa10bc437042d 0x14345be456b868a 0x1aae12586aa96fb 0x2c02138c2710319)) (q (w 0x15f41584b019476 0x2a361718a8c8563 0x111a57bc43715ed 0x19625d0c0a7096a) (w 0xa544014c718e0a 0x4c00886ee98e7 0x110c13146ef801e 0x31d631d87608887))) (q (q (w 0x2c7a63bca9d1031 0x28d44604c79866e 0x28d62e4889d10da 0x28921d5c0430755) (w 0x277c2fb83e90b36 0xc0451485dd02c6 0x1ce43f587770f6a 0x93432d872713f2)) (q (w 0x10d443682d91186 0x13ec26a8a51113a 0x5ca180cc6f146a 0x29b460d864f0d12) (w 0x12ec39c89710d4a 0x2d5c5ac85f70972 0x21fc460820f1786 0x1ddc3f587fd1186)))))) (q (q (q (q (q (w 0x13ec27c84fd09aa 0x17520b9c5c90b86 0x11ec00f83e98552 0x5cc44788c30c3e) (w 0x28d4180886d09f6 0xc0645f817398de 0x258221fc157087d 0x23236fc9890dbe)) (q (w 0x18d452b43018602 0x2c7c5334a258e76 0x143c2888615022a 0xc0618088be822b) (w 0x7040de82250359 0xf5c0ef8066835b 0xf6c00c81e29453 0xb2c08d81031452))) (q (q (w 0xfbc50d89f309a6 0x1b407b849d0946 0x12cc12583be9453 0x293c46788610efa) (w 0x29440c4a359176 0x2c7e61a826094db 0x17cc18485930f55 0x2cac04c4b578bee)) (q (w 0x318a595c44f03fe 0x92c5554b5993e6 0x318c16185729837 0x169447584a313e6) (w 0x31be28789ab07aa 0x77461c83d70aed 0xf5c6004c398b4e 0xd041a1871898f7)))) (q (q (q (w 0x144463d8c3e8e33 0x1b6459c4c3f80da 0xb8c2c085e30e5a 0x30fa2f1c87f176a) (w 0x1d7259cc0f717b2 0x2ce23aecc3901f2 0x1d7438a8c398686 0x178c4604c3f98de)) (q (w 0x147a2f1c5c91086 0x181a0a9c4b502a6 0xb3225ac5110686 0x8ec1ac4c7d81e2) (w 0x7fc0f143138626 0x17fe2ff857698ff 0x1f8c59e89c30e2d 0x270e24b82c88e2f))) (q (q (w 0x2cba640c22b0371 0x26946078bb30926 0x318c48d449387ae 0x172c2f1491b8b22) (w 0x136621a84d88bc7 0x20c24d2cb9d0bf1 0x17cc39c89711642 0x303e00582cc9767)) (q (w 0x342641c2570c59 0x197c222825704aa 0x27f43db40d18db2 0x230c45e88c1176a) (w 0xa7c3c549fd9166 0x49411083268f17 0x147c4b2826f05da 0x261459085dd1442))))) (q (q (q (q (w 0x25c437b873b096e 0x295c3708635128a 0x230c259846d09be 0x24e461580af07ba) (w 0xaac1368329053e 0x2d82092c8b306a2 0x1bd439c872d0db2 0x16042a28b210dc2)) (q (w 0x11b442188590496 0xc0409284b3086a 0x178c2e488b31182 0x12cc55486e6824b) (w 0x135408a83670e2e 0x31bc3ae8c3f096a 0x49430a832f0c0e 0x4562f183010b92))) (q (q (w 0x49608a85c913f9 0x230442c824b13a5 0x22cc5b689511086 0x143c4e0878b0b92) (w 0xcbc30386090c0a 0xc0408a81250c2a 0x24f208ac5cb0bc6 0x45444e412589ea)) (q (w 0xbb64e18b98822b 0x30845be833b1845 0x27ea193c4790d62 0x63c1ea85b5040e) (w 0x77c6068b030ae2 0xc9e08a8493064e 0x16d411a8be908c1 0x2c0c2b883d50c86)))) (q (q (q (w 0x250c60c44b783be 0x225c2f1cb210e4e 0x246a304cc6509aa 0x2dac588878b8416) (w 0x143459e891b83ba 0x257c1c5846108ca 0x25963588c2301f2 0xb14183c20b060d)) (q (w 0x3c40ee8577046a 0x2d6458a84a117f2 0x124e2eb83d70926 0xcec19e87e3050d) (w 0x23cc58842878186 0x174c14381ad008a 0x259461180f912be 0x14240fa41ad8d62))) (q (q (w 0x12f40cb8c13175e 0x1e124e1c1df0542 0x3194284850d0716 0x45425b8b591386) (w 0xcec1014785802a 0x6fa25ec4bd032e 0x317c1ea85b50452 0x546068b030ae2)) (q (w 0x2d6430449c383be 0x174c25e89c30af2 0x10424981ad0f0a 0x29442eb88b3022a) (w 0x12f64d18c18835b 0x286c5ac89fb1679 0x118c4898a290f0b 0x3a4e1c0f912be))))))) (q (q (q (q (q (q (w 0x257c4e1850d1236 0x31a48dcc2301f2 0x270e2318ac31452 0x6da4fecb6b17d1) (w 0x27f42c883f707f6 0x440ca8baf02f6 0x77c4e185090a1a 0xa84249891b0f36)) (q (w 0x4540d6847913da 0x6b652885d70c42 0x6de52884930229 0xfde23086430935) (w 0x14345eb8209031d 0x18241fb83fb8a12 0x259425b857916b2 0x175c4598115036e))) (q (q (w 0x1e1225bc1ad14a2 0x257c63284690182 0x21da060c11501f2 0x30426a84bd05c6) (w 0x174c1c582871186 0x308c07c895f011a 0x124c2eb88b30966 0x30608a8a51096e)) (q (w 0xa0c1ea82350b69 0x77c0158b030ae2 0xf5415e876c8057 0x2d6424e849b01ee) (w 0x63c4f98c64850f 0x4541438c0d0056 0x18246098ba68057 0x444fe857916b2)))) (q (q (q (w 0x174c01585090a1a 0x12dc24980c10d62 0x29442eb88b3022a 0xaf459e402b835a) (w 0x2b0c24d849d018a 0xc9c5ac83fb08c6 0x63a060c11508f2 0x246c4e14287840e)) (q (w 0x442bc89fc864f 0x1354284850d0bc6 0x1ac406088c3064e 0xac23c891b036e) (w 0x29442eb88b3022a 0xcf43fe402b835a 0x172c01540c18676 0x6b639484a28057))) (q (q (w 0x26920dbc2cf0589 0x464056432797ba 0xe2e14787f08233 0x2cb21fdc28f1035) (w 0x445be44938676 0x84225bc5090a1a 0x11cc06e4205840a 0x22cc43f88111086)) (q (w 0x172c3bb87b50fd6 0x1cec36c866d0d22 0x255206ec8c3064e 0x1424286845d0fc6) (w 0xc9e23c888e8423 0x8da22ec2a113d9 0x7640d082c5040a 0xe6c0628c130022))))) (q (q (q (q (w 0x68623084631842 0x20cc5b68b9d1765 0x11740d084d5040b 0x133c08a88b3111e) (w 0x68601585c90c42 0x118c56186b91385 0x8dc26a80dc846f 0x223c0d081150b96)) (q (w 0x1272015c02b0b92 0x1ca406ec4a3169a 0x1184231839b072e 0x22d45ed88408343) (w 0xaa11bc87d1172 0x21b2015c115064e 0x2f0c408884302ce 0x45422e888e864f))) (q (q (w 0x2d9a1cbc5c90c42 0x17241cb85cb18ce 0xc9c43f43978056 0x11765e58864864f) (w 0xfb225ecc451181 0x21f4407884105a2 0x312445d45b590d6 0x2f022e9c875149a)) (q (w 0x16d22f1c2771456 0x2ec439d8691064e 0x13542e5899b0ba6 0xae1cb802b00ee) (w 0xef41dd83f3048d 0x11cc0ab8522848f 0x118c32181ac864f 0x11cc40441ad88c2)))) (q (q (q (w 0xeee0be81ba872f 0x12dc15084930421 0x2dea108c2a10926 0x128c19e874901f2) (w 0x11a45488285032e 0xfce10882a112aa 0x177225bcad91255 0x25c432a86e50886)) (q (w 0xb8c18b828f12ba 0x2e1425144438496 0x1e6c06389e88a47 0x18260628b3c8b6b) (w 0xfcc249876d9586 0x84623c82a10422 0xb2a1f9c4b3096d 0x1dde07884b7985a))) (q (q (w 0x30845618a730021 0x24e4062888f08f2 0xac194829f022a 0xdfc1c4888e8f0b) (w 0xb1416682f30932 0x117c5e48ba70456 0x1c8c14187850a12 0x45414f8939018a)) (q (w 0x2ff21c4c02b0652 0x19c60081e307de 0x1c8e037806d01ee 0x205c3c2c291121d) (w 0x217c125884910be 0xcac3fe47eb9092 0x118c3948009065a 0xac1c484791586)))))) (q (q (q (q (q (w 0x230a3f8c88f022a 0x15e446084b31342 0x30ac2c983d117a2 0x22cc3fe832b0b1e) (w 0x142426a802b0b92 0x243e08a87f10a1a 0x7fc166818d1901 0x30422dac5b501f2)) (q (w 0x9042da81d9032a 0x11e426787fd0656 0x1424286890f111e 0xac15483890fe2) (w 0x11a20cac5cb022a 0x23da01cc03d0072 0xe263bd87b90fde 0x1fc426a82051165))) (q (q (w 0x6560ca85c9121e 0x81602b80550b21 0x99a2dac2911269 0x10c1234267814a) (w 0xa14141845f0336 0x2ec20cdc4790662 0x66c46184bd0c76 0x172426a8a530ffa)) (q (w 0x1dc284850d111e 0xae08a802b032a 0x28a20cac4190a45 0x2ce4627419b80de) (w 0x91e03789150686 0xcfc48e819516d1 0x173c4de86070682 0x142c2e480db048e)))) (q (q (q (w 0x656197860681b7 0xac28580db00ed 0x2e4460f402b822a 0x36e07b833d03fe) (w 0x456036806f18f5 0x3dc6048bd900cd 0xa3c3a341ff822a 0x3dc24e42478496)) (q (w 0x75c02882ca867b 0x238c43f44bd972e 0xa8400582848fe3 0x2e440288b9891ef) (w 0x7d2487c3d7162a 0x92c271491b9722 0x24e621a885289c7 0xa844aa87490509))) (q (q (w 0x1f611f807c92ab 0x7640e88c0b00d1 0x16b440c41d19226 0x8fe45288611096) (w 0x21244aec6ab102d 0x3c41d049659146 0x270416682c50376 0x26960368071045e)) (q (w 0x2ae413c80b5100d 0x9e621a86e50d32 0xe824e1c72d0bb5 0x27b60c489e998fa) (w 0x1c4487806916e2 0x10d43ac49fd9812 0x21e442788071443 0xe546018b9a9457))))) (q (q (q (q (w 0xc5c4b243958856 0x92c4944965910a 0x21fc171881a9253 0x17d439c89710bb6) (w 0x294e5b68b9d1182 0x29ce44f8a971025 0x191a529ca531185 0x1a644a28c41009e)) (q (w 0x4a423782e105be 0x217c424881712ca 0x1e0c46787f7110a 0xb8c355404f9146) (w 0x2e4427e81f485bf 0x191e5b58b97069a 0x3dc19e84bd056d 0x2f4a19ec34d09fa))) (q (q (w 0x15da25ecb0d156a 0x2f543b2834d045a 0x17624b2c4bf07a2 0x1b4e44e88110da6) (w 0x2efc35883950ff9 0x116022805b17c2 0xbcc03e877700b5 0xeaa03ec42d0a4e)) (q (w 0x1f430f847b07d2 0x10ac1ae85d480fb 0x27044818ae886bb 0xeae19d858f03ba) (w 0x163c16289c113f9 0x2e62216c7fd03ba 0x12fc5c889b1060e 0x23dc2168bbd07aa)))) (q (q (q (w 0x36c2e5800901e2 0x1b4a216c02b0b92 0x12945c88b970af2 0x294421680c1177a) (w 0x7d2216c02b011a 0x1ac2293c059097e 0x243c18383a1181a 0x2460480f11362)) (q (w 0xaf425b458f8a4e 0x1644105871f057b 0xcf432382350417 0xac21685270b1e) (w 0x1ac219ec5cb0b92 0xb5c57d807f072a 0xc141da407f8542 0xb5e215847b1736))) (q (q (w 0x24604807f1055 0x36c19e84cf111e 0xed203fc02b0b92 0x1274251842f082e) (w 0x126c5d78b90885b 0xb5c3588417032e 0x11ec21680f90586 0x294c01580c10856)) (q (w 0xc2419d80c1072a 0x172c01580db00fe 0xcf4267888f0b92 0x2f7439d8c1680ff) (w 0x254444e84350cbe 0x221c60288ce8183 0x216412580c1149e 0x23419e895100fe)))))))) (q (q (q (q (q (q (q (w 0xc1c25e407f8b92 0xb3407884950932 0x1d9410540db858a 0x77406d89650c8e) (w 0x13e43fe85cb0756 0x124a06dc4fd0b92 0x25c43f841978542 0x23044198be70e72)) (q (w 0x304461420b96da 0x82c0cb88590496 0x13e427e87fd01b6 0x1724015807f09aa) (w 0x2cf44aa407f811a 0x149c61540c1832e 0x133c2c6804481b7 0x36c16280f701e2))) (q (q (w 0x11617980091812 0xcb4195835d0ff9 0x223c23d8c2f008a 0xac30f85cb0b92) (w 0x1f43fe40db80fe 0x36c27c84fd111e 0x1f6015807f0c3e 0x2f5c0c489ed0589)) (q (w 0x308410880c51826 0x2203fc5cb0b92 0x21fa06dc0f70286 0x254446088c30886) (w 0x62642c84f70b1e 0x1c7c02a83070579 0x684293891b172e 0x2342e481890eca)))) (q (q (q (w 0x36c59e807f0b96 0x13dc4478ac308c6 0x1fe03e802b08ee 0x75416283290359) (w 0x190c25f8b9105e6 0x1120c4c4f707ee 0x2b0c6178b3d0656 0x36c03f861f0312)) (q (w 0x13dc23b86e908c6 0x172c2e4802b00fa 0x5cc27b8076808b 0x116015808d008a) (w 0x1c5400d82df0dcd 0xc2453387190e2e 0x9a203ec3430682 0x8340be87cb1692))) (q (q (w 0x31ca03fc3550472 0xb0403f40db861e 0x36c25183090586 0x1cb439986910c7a) (w 0x2e4442182e31576 0x43443b8895094a 0x106420a8b6d0b1a 0x180c1a1807d0b4a)) (q (w 0x2abc5b9833f09f6 0x13ec3098077157a 0x1142e585c90056 0x14cc09a84a280ff) (w 0x11ec03e842b0832 0x180c5578b7300fe 0x13ec03b8abd0c26 0x1142e585c90056))))) (q (q (q (q (w 0xea401d8552808b 0x154420e855280ef 0x1fe20c821480fb 0x1de1d488d500ed) (w 0x4362a989c10a9d 0x131c2c481d705d9 0x4d626289e10dfe 0x2bac4ea89870b65)) (q (w 0x5e45f287f482e7 0x22ea0c4c5510346 0x168c37741a194aa 0x1c820d6c3a90e42) (w 0x168c00841d595fe 0x75401e820b8f56 0x302402281ff162a 0x8560ce85528423))) (q (q (w 0x154c2a782330b65 0x7400981ac8467 0x6b6604804503fe 0x756008803d03a9) (w 0x30240ff801d0026 0x2f7c1be8232857b 0x74416283a117c6 0x114108849b1706)) (q (w 0x28a400480f11812 0x1542108c5c90b96 0x2e0c115c22b045e 0x2d6450d81ad058a) (w 0x172c51480450422 0x76457641ad8b92 0xaf41628b830466 0x6b41088b591436)))) (q (q (q (w 0x17242e58c091452 0x66441141ad808a 0x6b4489806b00fa 0x300c24d4211808a) (w 0x844160c07100de 0x4d45ac4211835a 0x5e403e4135942a 0x27cc50d82c503c6)) (q (w 0x17242e58211026a 0x8460d68071008a 0x11416bc07f0935 0x2cbc46f42df835a) (w 0x2354217866885db 0x172460482ed0032 0xe7436b841505be 0x1c403780450422))) (q (q (w 0xe845f141ad835a 0xf4401c89b10423 0x3dc24d8913162a 0x8ca16fc49d01e2) (w 0xe845f182ed9612 0xb7c5c181d1058a 0x172c2e480f101ee 0xe216fc913093a)) (q (w 0xb0420c8b8512d6 0x126c24e82df074e 0x4401c42c19226 0x30240ff801d0026) (w 0x2b9c5fd81e285bf 0x2c241bf83ef09a6 0x2e0a194c9f317be 0x172c5148a1b1666)))))) (q (q (q (q (q (w 0xb045ac82df0652 0x6b42e48c09165e 0x259c063433b808a 0xe9c50a84690652) (w 0x2d64597833b00de 0x6b416085c91812 0xf42a941ad808a 0xbc44f5803b8076)) (q (w 0x244c0228b1503ea 0xbc416241f5835a 0x231a160c1d11816 0xca645a889f1636) (w 0x1a4439782b30fd5 0xca219dc7030e0a 0x232219ecb6d0db6 0x26d419d833d0db6))) (q (q (w 0x1dcc46a85930722 0xb3c0be818f04e2 0xb145f181a300b2 0xb045ef83db0b96) (w 0x3dc0fa8b8303a2 0x11424d849d0782 0x7460d685c91226 0x217c40b85ad1091)) (q (w 0x314a0facb631146 0x138c407427197e6 0x20f2160c4df18d6 0x226c5db880b127a) (w 0x250c4be82710582 0x1c9c36c86910c6a 0xca40fa89570e5a 0x2fc45c442c1936a)))) (q (q (q (w 0xcee45a889f118e 0x74602282d703a1 0x1142e48b590579 0x9040dc42d783a2) (w 0xcf615481b9833a 0x8cc1cc818d1046 0x2f7c39180130b96 0x172460481d113e6)) (q (w 0xd7616b8045035a 0x171421a82671015 0x111c1608a6c872b 0x1cb436c8691072a) (w 0x2344da81f50bb2 0x5f416282cf05de 0x16cc3d1822f02e6 0x8cc0c483910752))) (q (q (w 0x1142e48b6d094a 0x302416b835d0032 0x5ce0e881ad0b92 0x2cbc160c3a311b9) (w 0x19a216bc04517be 0xfd41aec823073a 0x10bc4fb819905e6 0x4d416b807d0032)) (q (w 0x172460481d102e6 0xe209ac045035a 0x126c58a85670f56 0x302402282df16b2) (w 0x4d460482ed02e7 0x6fa0e8c0450b92 0xaa449882410082 0x68c16282f1031e))))) (q (q (q (q (w 0x3dc5c18be303b2 0x172c0b981d10012 0x1140d685c9026a 0x2cbc628854e82e7) (w 0x31c14f8283034a 0x5cc03783a708d2 0x6b42e48c09026a 0xdf401e4135808a)) (q (w 0x126c24e80f7021a 0x157c60e85f482e7 0x6962ca857b0a6e 0x15420d6c2350b65) (w 0x7460868749123a 0x1140e885cb0335 0x7420cdc5c9026a 0x4d4022819b065a))) (q (q (w 0x66e61e89ae826b 0x28541ea8b590935 0x3e416b4283808a 0x4d42e482830946) (w 0xa0e09a804500fe 0xb5e20c841712d5 0xd7216fc5a1124d 0x2cc4022807d0332)) (q (w 0x17241418135165e 0xa0e1ea82de826b 0x134c0f1811d1621 0x14dc51a411d93e6) (w 0x228a16fc84b1192 0x2862176c8b908da 0x66c48942f180ae 0x2c8c419419b81f2)))) (q (q (q (w 0x168c38f435d9062 0x302401d83d70026 0x2b4081439583a2 0xe54036811500ce) (w 0x149c48d85cb00aa 0x40e09a85c9008a 0x7fc15e820917c5 0x5ec0cc835c822b)) (q (w 0xb3c47e82070b26 0x3dc24e82cb094a 0x15408a830903a2 0x4d42e480451236) (w 0x208a081c10303be 0x1044d24115833a 0x172c411817b8452 0x13a104c0450aa2))) (q (q (w 0x233c42f8885062e 0x8262e48208809f 0x2efc17984910315 0x4542c682090c3e) (w 0x2e44600806d03a2 0x5cc1be8399097e 0x8cc2e5819b007a 0x40c09a85c9008a)) (q (w 0x82658486e882e7 0x128c26180f70421 0x6417883db0936 0x17541d980408423) (w 0x187c0c782a9037e 0x8a41628211040e 0x172411981d10312 0x68c0ec8be30b96))))))) (q (q (q (q (q (q (w 0x6406e80f70022 0x5cc09a8103008a 0x15440d682c48207 0x126a0b9c17502ee) (w 0x168462581759722 0x1e64032418f87aa 0x2292103c3170636 0x1e8446c421198ee)) (q (w 0x1b341e4804b040e 0x4cc0e686890d0a 0x8445918beb0432 0x14dc4d6854b02fe) (w 0x1c144a18a731246 0x1cbc39386fd0db2 0x67c02785dd0e5a 0x97c32f420796da))) (q (q (w 0x236a12fc6fd0a96 0x97c29b87b90fde 0xc6c18c80211482 0x208436c8c5d0896) (w 0x24e04988331646 0x11ec1de82070085 0xaac167808d071e 0x164c1c085cb0a36)) (q (w 0x1b8c13c42bd8a9e 0x220442785370496 0x13c171888710f2 0x64428d808d040e) (w 0x79c252819f0702 0x24a027c54f0b26 0xa1441080af05c6 0x1cb439982c3141a)))) (q (q (q (w 0x1764106847b077a 0x2db42c6838f0316 0x20c0d4808d1062 0x164c20a82bd009e) (w 0xe8c1bf854f0702 0x79c035820906da 0x12fc5c880df01f2 0x1fc24d84a3094a)) (q (w 0x1c4155848300fa 0x40c2e5818f0802 0x13e09a85c9008a 0x11ec1de83e90085) (w 0x153c20a838f0c3e 0x3e403583a306fe 0x1fc24d84a3097e 0x4d4081804f008a))) (q (q (w 0x24e1d386e8809f 0x11ec1ce80430719 0x40c03e81991046 0x13c00c8045026a) (w 0x21840948818809f 0x153a081c8a51096 0x114094c41b083e 0xe640bd4135809e)) (q (w 0x15441178903007a 0x74408685cb033a 0x11427e81351706 0x2fac44b417b809e) (w 0x15420c5c7271286 0xaca0c7c229044a 0x13540c58831036e 0x3240d3418b809e))))) (q (q (q (q (w 0xf41cc817b0316 0x13dc5c1822b1206 0x13c27e81d1021a 0xea0bdc045026a) (w 0x13f45fa818b801e 0x240c1eb803c836f 0x81e2d181dd0aee 0x4340e881b702f6)) (q (w 0x11409a804f09fa 0x82663f82cc82f7 0x13c5c180f7028e 0x2c22112c045026a) (w 0x1cdc11581d11206 0x114119822500da 0x8960bd8135009e 0x9e60a281471655))) (q (q (w 0xf5c53b8a1b058d 0x3dc0a382790076 0x5ec02285cb009e 0x308c5844279844a) (w 0x9e428c810d03a2 0x4d40278045044a 0x1e2c25b417b82f6 0x168c0ee85770932)) (q (w 0x27a40b94225803a 0x445f181d9044a 0x16cc0c4417383a2 0x3dc0a38bd903b3) (w 0x172c0bd817300da 0x172409a804f008a 0x214c49c8450826b 0x221418b885e82e7)))) (q (q (q (w 0x1c9c508889082f7 0x69c11f88950566 0x1cac2e584d5059e 0x1141158903009e) (w 0xf45848399058a 0x2e0c1158903021a 0x114027812903a2 0x13dc1d683fe834f)) (q (w 0x6fc1d780770492 0xbcc2c682870552 0xb3416284950932 0x69c00c8be30346) (w 0x63c08681350b96 0x7445c1822b1206 0x1724022804f0252 0x13e410381b68347))) (q (q (w 0x13e40e8810d0416 0x89400841a7808a 0xe9422d8c230f36 0x4a40e8810d0a32) (w 0x13c0d185c9034e 0x1bc0ec41a3808a 0x1b4022820900da 0x13c0d1814701ee)) (q (w 0xdfc1fc8c2a834f 0x4d40a38a770732 0xf5c02781a3008a 0x2bd42f941b7834e) (w 0x81e44b889503b3 0x113a104c9a30be5 0x6dc03380990232 0x69c5ec88e9028a)))))) (q (q (q (q (q (w 0x68c09a814701ee 0x2ffc53b4119809e 0x225a09ac3d706fe 0x29dc25288950412) (w 0x240c227856d059e 0x153c2c9813500ce 0x2f6402285c909aa 0x4640a380f7034e)) (q (w 0x81a09ac04f0346 0x27cc631856f0b26 0xea41be8a77094a 0x1bc26a8119026a) (w 0x14340d385c909fa 0x62a027c04f0346 0x34c1a08b6f0026 0x2af402284fb0c26))) (q (q (w 0xe8c2a74119809e 0x96c00941358b52 0x11401d813503a2 0x1b5c411418b809e) (w 0x13c2d4807d0332 0x62e0c58011008a 0x4720d1c34104b5 0x16a41ea83cd11de)) (q (w 0x3e4489800f0946 0x11402781a3002a 0x13c02281a30316 0xe642a741198232) (w 0xea034c5ab00d2 0x143c02280690026 0x1542034c04f0232 0x11437785ab022a)))) (q (q (q (w 0x13c08c80690a1e 0x4561a08a0e80d3 0x445b785ab0311 0xd041158902823b) (w 0x11408e8069001e 0x1a602781190a1e 0x14441a180f70011 0x15da004c04f00d2)) (q (w 0x1d6440240698b46 0x4664338b65109a 0x15442a9891d13b9 0x43208ec19f0542) (w 0x22420c4c07f06fa 0x2c74402418b8b2a 0x69e41b8863109a 0x67c150866113b9))) (q (q (w 0x81e1d4810c836f 0x1ab2105c5a1188d 0x1fc25142258b46 0x1444579422b8252) (w 0x143c069423f8c2a 0x2d0455d89628493 0xd5a13cc6b70e5a 0x228a13bc2771232)) (q (w 0x217c40b8849143a 0xa1e43988851172 0x203c11b8a8912c1 0x8de44d885710d6) (w 0xaf642f830b050d 0x4a161c2e3048d 0x182a1aec50f0a22 0xb5c613436d868a))))) (q (q (q (q (w 0x67c10142d79806 0xb5e16b8226871b 0xa921c7c1e516ed 0xdf42a742a58b52) (w 0x4fc06e84a3072b 0x15c11843a18c16 0x8c629683db01ba 0xe8e462857f1195)) (q (w 0x1ab2160c2c10025 0x2b443fa43ab8b56 0x1b6c46343af833e 0xacc49189d08767) (w 0xece4b887010766 0xd221dec96110bd 0xd141d743c98756 0x7421d7c60b0792))) (q (q (w 0x1fd21e4c60b054a 0x3d406e43f58672 0xa9457c82d687ef 0xa962858071074e) (w 0xb5e42182d91181 0x2d12216cc3911c1 0xe641bf442f8b02 0xf9c1f1851c86ff)) (q (w 0x110e0a78a8487cf 0xaca16bc2d710d9 0x248a248c55f1242 0x19c07d44959242) (w 0xf6a033c057079e 0x4fc30540fb80fe 0xdf406e4499989e 0xf541134417882e)))) (q (q (q (w 0x2d5445f44bd80de 0x149e4b08814899f 0x128a2c7c3430c15 0x67c47d45ad882e) (w 0x1c40e88b548b8b 0x1ab4417464380da 0x14dc54d46478b56 0x191e32388be8d5b)) (q (w 0xe4434f86750aa9 0xc2c1fd89c70b8e 0x207441284350a6e 0x20a21fdc99b1042) (w 0x204a2aac82508da 0x1ee43bd8845061a 0x227c43788810fde 0xeac40f4675916a))) (q (q (w 0x16ac53a83fa8d9b 0x1b3426a83ab0aaa 0x142c02285cb0cea 0x18e21d5c6470012) (w 0x554270865305ca 0xa8c0dc42e58966 0x11430a8aee8373 0x20ba1d5c3ab0c8e)) (q (w 0xfee45f83ab044a 0xf9c54282e514d5 0x5543e784e10a3a 0x26144358873178a) (w 0x144428781d085cb 0x183441843e7808a 0x11411283e7001a 0xb92323c3ab07f6))))))))) (q (q (q (q (q (q (q (q (w 0x25144b886f7084a 0xe4454186e10c6a 0x218c4338bc5021a 0xb96435879d0fb2) (w 0x19a205dc0310175 0xe044118423128e 0x18d437c87cf0a3a 0x25d439687310db2)) (q (w 0x11411288290966 0x2a0c2a286e0884b 0x12cc129810d0722 0x10d4212887d109e) (w 0x3430a860d05ca 0x1d741fd804507ce 0x143c288820f0756 0x209432384d50a16))) (q (q (w 0xfec02282250a16 0x169c53a42e58756 0x155417243e7808a 0xfec022822507ce) (w 0x1f44172c50b0756 0xf9e51783b88757 0xf9a1fdc5c90755 0x1cc437783810df2)) (q (w 0x1c54389892f137e 0x1140f786fb07f6 0x10d401e846d0756 0x3c1b38011006e) (w 0xb941ae801b0fc6 0x1354285850f0a22 0x1b403881d08037 0xd5201bc01b04b6)))) (q (q (q (w 0x1ec1bd864905a6 0x1ee34c8526807b 0x22fa169c41316a1 0x12cc5a74037806e) (w 0x22fa172c4350a6e 0x11fc1da435d8346 0x1aa2182c3050826 0x215c45a887d0afe)) (q (w 0xe7c24043679172 0xb5453443ab88c6 0x181a1f3c9710d4a 0xcdc1e443fb8c46) (w 0x1b42d5825b068a 0xd9e1b3886a8793 0x213c12989d310f1 0x241e44413910a))) (q (q (w 0xde01b80450036 0xc121e4c5a911c1 0xf2407b84a3082e 0x224c00d860b006e) (w 0x105e0cc807c860b 0xd0c44980370dad 0xd0c01b83c9060a 0x2dc2064305860a)) (q (w 0x1ea2212c6530c4a 0x11fe01a80311592 0x224a240cad3105d 0xc3440a450b8b8a) (w 0x22dc3f987bd0efe 0x211a186c8711106 0x2284186850f8b9a 0x34c62b430d860a))))) (q (q (q (q (w 0x6c18686110c0e 0x163c470430d917e 0x7f40f145558b62 0x7f62d88a2683c7) (w 0xf222bfc6110329 0x6c3018037096a 0x24221e4c30d0c46 0xebc475460d81ee)) (q (w 0x17621d7c60b068e 0x232c25989710746 0xf2435688708c8f 0x10d4423892b0e4e) (w 0x220c46584b3118a 0xf2618688a1116e 0xdc432581c50ac9 0x195c4c181090f86))) (q (q (w 0x34436c87050d96 0x2c3c29b872d0e5e 0x1fcc3de877f0746 0x232c46284350966) (w 0x426149881481a3 0x2174470840101a2 0x1ad4241833f0686 0xdc32386f509c2)) (q (w 0x22dc44188cb0966 0xfec18488d11142 0x2a2068c01b061a 0x14f4080808b0396) (w 0x258412982bb0572 0x22843de877f10ba 0x23842d48a308153 0x24fc4bc80a9068e)))) (q (q (q (w 0x25d439687270db2 0x974068887105aa 0x12cc1fd83090792 0x191c34c88cb118a) (w 0xc3445b88a11106 0x22fc00d803711a2 0x109405b821c8153 0x34632586390c5a)) (q (w 0x12020e2c53713a5 0xc1445f42bb866a 0x15f4172885c860b 0xb9646588a1118a) (w 0xaec4238a071029 0xc14180887105ca 0x22dc45088cb0966 0x17fa054c30d0152))) (q (q (w 0x1fd41ea82831896 0x2d542cf83430c06 0x17a40eb85728507 0xaee1ea88eb0fb6) (w 0x2a401b8283117d 0xaec30142838036 0x7fc38b42bb8b4a 0x7fe136833f1356)) (q (w 0x23841a18ac70b1d 0xd1c3fa42bb8576 0xfd2172cb550b3e 0x2c02182cb550b3e) (w 0x1112186ca3b172a 0xdc64a28655163e 0xe8e12986990d45 0x2adc0cc86af06ed)))))) (q (q (q (q (q (w 0x129431c8c5b0c4a 0xdc40c0817f186a 0x1ef43bf87c3105e 0x98413189450fe6) (w 0xe8c48382d10caa 0x10d45ba82d11496 0x217412988831142 0x128c1e085cd108e)) (q (w 0x4fc184859f10e2 0xc141728b5511c2 0x232c537807a82ff 0x2174441825302fe) (w 0x234401b82e5060a 0x167c43888a1116e 0x6c1808b550612 0x224a03dc0a90506))) (q (q (w 0x15dc4c58557073a 0x167c03d83d51896 0x1ee05482830602 0x2a659e84331281) (w 0xd0c5b780130071 0x644f987228073 0x2a407b80dd093a 0x66c01c89e507f6)) (q (w 0x16c403d801b006e 0x2a636d885a8073 0x25044ea82ad1611 0x25020bfca6515aa) (w 0x66e0a1813f0b5a 0xa0e46089a91085 0x128c2f384191379 0xab610987291226)))) (q (q (q (w 0xe9447080f701b9 0xe6c4494301874e 0xaec1808555060b 0x19ac38085628603) (w 0x211c1648adb0386 0xbe440a83c10bd6 0x12d42c984a3093a 0x220c1a1891501ee)) (q (w 0x2382164c0af0afe 0xc044a082c9055a 0x6c15d88c50af6 0xab645b807b006e) (w 0x3e4470841d0425 0x248c1e084a301ee 0xdc00d86670b26 0x2c3c397870500f6))) (q (q (w 0x231415688cb116e 0xb24637842c8593 0xe2156c2ad006e 0xe600d8667006e) (w 0x7f40d5cad50355 0x22fa0feca2711c2 0xaec0fe82c98b52 0x7fc01c41fd944e)) (q (w 0xdc156807b03fa 0xab451382c90036 0xc4c05140398036 0x1be431e80d70a4a) (w 0x1c1c38481e70cda 0x1b6c25286ff0e06 0x2bc39483c1093a 0x1504239829302ae))))) (q (q (q (q (w 0x224c1cf88151282 0x217408f87bd0efe 0x164c4628039116e 0x184444189e50b62) (w 0xdc470819b0c0e 0x29f2051c01b00f6 0x2b544a089d5017e 0x27942d880a3018a)) (q (w 0xdc00d88e10336 0x59c28740a380f6 0xc243088883102a 0x28c32689e50c06) (w 0x21c445b807b0036 0xe7c44940a38072 0x2d540a18941017f 0xdc00d88bf11c2))) (q (q (w 0x1502062c0a300f6 0x28c06283d5060a 0x1ea051c03900f6 0x27942d880c5817e) (w 0x6c01b88e10336 0x125458740d780f6 0xf0446288b71196 0x28c01c80d70a82)) (q (w 0x23840cd89e50b26 0x35e03d801b006e 0x14920f3c07b060a 0x3f41c1814f0b6e) (w 0x72c0e3849d09a6 0x16640438097102a 0x14dc36d82130aca 0x21c43f987bd0efe)))) (q (q (q (w 0x11ac4a084010966 0x279419a83c108c2 0x1cb436c857d0c9a 0x1cc437c872f0e0a) (w 0xf3403782a5161e 0x35c01c81e70a82 0x232c462801b00f6 0x21e45f80a3116e)) (q (w 0x134a04bc0c5117d 0x23b425e80ef1216 0x3162d283d512be 0x25c4a08143099d) (w 0xdc01c80c511c2 0x1ec00d80a3010e 0x1ee35e84548073 0x220448885371549))) (q (q (w 0x172401c408790f2 0x10cc3f18552812f 0x6c30580a38b52 0x31601c8045006e) (w 0xe40468b451129 0xc242d680df012e 0x219400d8b6d018a 0x35e01c8009012e)) (q (w 0x19e007806707b5 0x112041c083071d 0x20a07ec009075e 0x16c07e85cb0606) (w 0x19c03583cd01de 0x1634004849d0936 0x37403382268107 0x2d1c04c4067801e))))))) (q (q (q (q (q (q (w 0xf3424b84d30236 0x20c033842100d6 0xd242fe80d712d6 0x2cc400480c50c2a) (w 0x25c00d8b2f0582 0x1b5c01c8045006e 0xe402280370bfa 0x44033406b818a)) (q (w 0x6c06980118026 0xe40048045006e 0xe84022406780d6 0x19c00d806b80de) (w 0x1aa444a40838072 0x9f2062cb6d10a2 0x45c0c88149015e 0x94c18584d30aa6))) (q (q (w 0xecc34c80dd079e 0x16b4251849d0782 0x219443b80c501be 0x1bc00480450036) (w 0x21442fe8067047e 0xe404b80830b26 0x316062887681af 0x16b409e8c6d0511)) (q (w 0x19c022801b0a9a 0x67c41140ef8072 0xe402280ef0aa6 0x3f61be83a881df) (w 0x20c2fe80ef01ad 0x94c29b83be81af 0x218c29b841281df 0x274a0a4c87d1102)))) (q (q (q (w 0x53e4338873143e 0x79e1cc85cf0769 0x1aa436c893904e1 0xd9c0a782bd04f2) (w 0x37c0a485cb1336 0x2402281e701ba 0x2db4033823f00de 0x2cc4597808301ae)) (q (w 0x53e01c801b012e 0x79e1cc81b70cd1 0x79c1188b5301b9 0xef440b41e780de) (w 0x1a645e28bb70966 0x37c1e083670766 0x53c252849d14ee 0x2cbc59881e70292))) (q (q (w 0x8fc00480450036 0x25c01c8b6d00ce 0x20c2fe859301ae 0x234258897e8107) (w 0x8dc143899b0d32 0xf042e581910766 0xc242d684a30aa6 0x2db40a48593027e)) (q (w 0x20c30383470c06 0x25c033823f0036 0x20e01c80450012 0x154c34c819104f9) (w 0x25041e080af0766 0x94c06f85ad0946 0x219443b80c50616 0x164c428823f0012))))) (q (q (q (q (w 0x20c03580971502 0xe4022801b00ce 0x20c0cd806b02fe 0xe4022801b00ce) (w 0x2854621820a80cf 0x15c2035c2e507aa 0x12744f98b591316 0x25c0358aa70aa2)) (q (w 0x2d542cf86030c2a 0xdc00d804500ce 0x20da00dc0390012 0x273a01bc86b0d8e) (w 0x14dc55540398a22 0x10d4129861900cf 0x217443888cb1106 0xdb45b688c51142))) (q (q (w 0x185c27d81a30b56 0x20e45f801b0c1e 0x25e00d84fb06b9 0x1182062cb87106d) (w 0x13ec24e85ad0a52 0x96c45f40d78036 0x21c4354885d068a 0x15f406b80df012e)) (q (w 0x20c46288cb1106 0x6c27d86170c1e 0x25e2d586028107 0x6c27d8083117e) (w 0x181c26081da8107 0x18320a7c01b09f6 0x2b2a0bfc957059e 0xcfc30341a38b0a)))) (q (q (q (w 0x6c27d83e683b7 0x6c27d801083cf 0x7f612488be8023 0x164c49281c30599) (w 0x13ec1a180f70c16 0x23140bf872f0e0a 0x183c465808311c2 0x94c29a417f8036)) (q (w 0x1cb4450843510ba 0x232c462857d0c32 0x6c30b88830c1e 0x211c12683ec83ff) (w 0x20bc1a38ad3102a 0xb5404188e103fe 0x21c430c872d0d22 0x232c462857d02fe))) (q (q (w 0x6c30b88830c1e 0x275442e417f917e 0x25044388b090d52 0x126409e80f501ee) (w 0x5fc06b819b01be 0x183c44188cb0afa 0x231400d84fb0c2e 0x176a06bc08311c2)) (q (w 0x220c16a857d00ce 0x232c462801b179e 0x21c442e8253029e 0x238406b8039096a) (w 0x19e45084350106 0x35c033819b1415 0x20c00d84fb11c2 0x1c4407c822a80cf)))))) (q (q (q (q (q (w 0x13ec2d4860b16fe 0x19c09a801b0c2e 0x20c20b882e8107 0x3fc2ad408380ce) (w 0x142c41740d78242 0x7f445f80670106 0xd14172406780ce 0x1bb2041c8bf16aa)) (q (w 0x249c48d84a3184a 0xf542d2801b09f6 0x19c3ae842c81ff 0x19c27d86428243) (w 0x228209ac8bf0036 0xc2c0f386990a4e 0x220c465885d04a6 0x183c09088710c2e))) (q (q (w 0x10c434b413d8036 0x2d5455383b1027a 0x48430b806709f6 0x22fc09a801b0c1e) (w 0x6c03384fb0106 0x19c4dd88be8107 0x20e041801b09f6 0x182c037806b0691)) (q (w 0x13ec03886030c2e 0x3fc00d85a50216 0x19e45f80670106 0x171c34f8961102d) (w 0x94c451843517de 0x2dcc442887310be 0x1140048c4d0b92 0x9d2035c01b00ce)))) (q (q (q (w 0x1c1404680a90dc6 0x1a642e5872f1336 0x12941d98191173e 0x16b424e83c10aa6) (w 0x180c2c983090946 0x184c04b8aa700d6 0x11462685c9157a 0x6c033800909f6)) (q (w 0x201c129808680d7 0x8fc0084083909e 0x92404b8c4d0012 0x6c27d8613008a) (w 0xe4008408780ce 0x25c0048c4d00d6 0x13ec30980450492 0x4604380670036))) (q (q (w 0x44284839f0465 0x142422d82328037 0x165436d40398022 0xb8c256814a80cf) (w 0x1a5c2e9406b852a 0x1a34478895b015e 0x13c43a82d107da 0x218412588871032)) (q (w 0x12b412340879096 0x22c42e488cf05c6 0x206405282a9110e 0xa9c42582a110c2) (w 0x1aac04388a48153 0x218440c887505a2 0x293444382a71096 0xa8415480a9009e))))) (q (q (q (q (w 0x1a442718818810f 0x22ec25989a90e5a 0x233c16c81b710c2 0x23402788750b92) (w 0x29b431340a9808a 0x187c443828f0b02 0x6dc46788610152 0x13c43a85c9011a)) (q (w 0x21e04385d5008a 0x2a620a841f0a65 0x3fe59b84a7115d 0x2262085cb370bb9) (w 0x111a090c437086a 0x146207fc12101fe 0x63209ac5170022 0x4f60df81bd0486))) (q (q (w 0x21e20a5c1450269 0x53e42988670d52 0x1b92083c2e3020d 0xe5c446417f8a7e) (w 0x22bc25388b88337 0x1db423141e7966e 0x233c256821107be 0x13c45881970b92)) (q (w 0x2a8c45d883308f6 0x93443a804f1162 0x1b6427183ed10c2 0x11c456641978d22) (w 0x2ea42fa41fd816a 0x136c42a41ff93b2 0x2ee446b420b90ae 0x189c43242118c4e)))) (q (q (q (w 0x11dc23142139076 0xb542ef42318a06 0x53e0a788a2846f 0x21e211fc4ad1109) (w 0x91e405889b131a 0x92642a831710f5 0x2ea2138c7251131 0x48213aca4d0f1e)) (q (w 0x2a0a13cca4f0022 0x9be26f826f126e 0x11cc26d89330e95 0x217c46788af02ae) (w 0x1dc213ec817110a 0x822143c7271286 0x2442a4209859e 0x100c05281a70f02))) (q (q (w 0x200c427883508de 0xa263ea875b0f32 0x135c430801110a9 0x11ec1f442a589be) (w 0x11bc36f42a78c3e 0x229440c888710ea 0xf942a942ad90c2 0xaf657b85f28577)) (q (w 0x10dc25384db05ed 0x202422e804f1116 0x225c41d88770a36 0x4340a284648593) (w 0xe7c172c4610252 0x432180c47905f3 0x233a0a2c45f028a 0x11d423343058966)))))))) (q (q (q (q (q (q (w 0x22e40f3827c8617 0x1540eb866284fb 0x4c00781d486bb 0x92c083400f8ffa) (w 0x2642009c317051e 0xec358410789ae 0x2b7427489b68077 0xd9e35e845283ab)) (q (w 0xdb625384371291 0x27d20fdc1fb0375 0x1aec56743718b02 0x10f44c843779286) (w 0x204c455885b08e2 0xe3e23889908707 0x181a1cbc4db1115 0xe6e5bf8605083e))) (q (q (w 0x213a1d0c347001d 0x2c921d1c3ed09c6 0x17da1d7c00f0a0a 0x1e62110c5f30442) (w 0xc601880330fa6 0xd141a385c5001d 0x10e41b784488067 0x4443d436f8c52)) (q (w 0x10dc1df43b1910e 0xef630b8aee8767 0x20421c6c0410719 0xf2629b8813189a) (w 0x7421e6c4e9115d 0x159c2a7434f869e 0x17642748c7487b7 0xf960a389c887bf)))) (q (q (q (w 0x15421d5c3ab08d1 0xdac1b281af15fa 0xd3e09c834e87cf 0x6bc2a8807d0b65) (w 0xf9c1a783630482 0xd3e196800e835f 0x3a0f0c1e1045a 0xb121b1c5a10b46)) (q (w 0x136c63a43e7865a 0xfc41a983da87eb 0x2fe05f8bba87b7 0x2eea1fdc1290219) (w 0x2fe23580bf05ca 0xb9640c85951025 0x516232814508c1 0xe94200c46109fe))) (q (q (w 0x60c0fd8bae8827 0x215c3b0886a8307 0x12a44c789f483f7 0x77e0ef82ca883b) (w 0x10860f9868f0f01 0xb12212c24b0f09 0x44c02d442d85ea 0x3a089c2c70402)) (q (w 0xd0400742018a2a 0x24343ac44318686 0x210444d880f153a 0xd3221cc8570867) (w 0x4fe16582c5027e 0xd2a1a6c4371115 0x1c92038c06f00e2 0xd2e228845509ae))))) (q (q (q (q (w 0x18da22dc2e31631 0xfc41ec445f9252 0x285a1ecc5710aee 0x10642ba43f18b42) (w 0x17ec08144678ae2 0x1cb4393869b1286 0x17d431d8c368207 0x94c55287ae8903)) (q (w 0x13a42568abe8907 0x20e44258835107a 0x14ec0c94495907e 0x12d64c785d88933) (w 0x9a412882e111e9 0x9a656f8265004e 0x1a2a170c0191425 0x141c007407b80f6))) (q (q (w 0x107e20f8134897b 0x1eda25ec5050979 0x4442544cf944a 0x138641e87bb09be) (w 0x147227dc61d0bd9 0x153a221c51f0886 0x107c30242bb8576 0xff402881128a17)) (q (w 0x44e19c800e80a3 0x185402943fd8c0e 0x18140a3860280a7 0x20e04188628a1f) (w 0x14dc44083ed1025 0x26401d451194ba 0x1456551880a8133 0x145e429843d10a9)))) (q (q (q (w 0x20244458aa31075 0x14a61e289ca8a4f 0x1dba299cb4b17ed 0x14ce29985b300de) (w 0x210a29ac1991261 0x204445488b31542 0x22ac55188448a7b 0x1b8c41c453f9026)) (q (w 0x10dc27a430f861e 0x2a8c40444f59546 0x22e462c88728a83 0x221440b885f1092) (w 0x14fe29f88b48a9b 0x20222aac1390155 0x1404301455b927a 0x25c1a1800e8ac7))) (q (q (w 0x62204bc60701a6 0x10642d98c5500da 0x6241ca80fa8313 0xab613c82ac8313) (w 0x2402164c2c91119 0x227c4338bb70b2a 0x14c4435439590a6 0x250c1ca84df0342)) (q (w 0xe565b185db0e4e 0x10665c7863f1145 0xacc5f7881710be 0x1ce431a89710232) (w 0x2db41ca87790e76 0x233c18280ee872b 0x22ec43a827910c2 0x3be5b683951192)))))) (q (q (q (q (q (w 0x6221cacb630831 0xb220c4c011079e 0x6c02081bf0552 0x1b411485cb0a32) (w 0x440cc85510b66 0x46200dc045082e 0x1a6c31a8b17186e 0x2fac13a873b0206)) (q (w 0x32415389d5055a 0x135400d84f700ee 0x17245b685cb009e 0x16cc03681ad0b26) (w 0x105c00881990aa2 0x219a00dc0450076 0x2c5c61b8103834e 0x1cec39c869b12e2))) (q (q (w 0x275404382750bea 0x1dc06482a708f6 0x164c20b8011009e 0x11401d81990aa2) (w 0x31c15081be80ef 0x11dc49886970082 0x11401d819900ee 0x6fc154845c80ef)) (q (w 0x172c02788970082 0x6642a885b30452 0x31e0088045082e 0x5245d18b87006d) (w 0x278c06e40379336 0xb3c01b82a906c2 0x26d406489d501de 0x6c03b80c7073e)))) (q (q (q (w 0x16cc11481ad00da 0x105c0cc88d50aa2 0x172c008804f0076 0x6e02285c916da) (w 0x20dc5e28b650249 0x20f201bc80510d6 0xdc16c884113a6 0x212201bcb6d0a6e)) (q (w 0xdc5f788731866 0x266c16f80ef0676 0x154c2a7819f0b26 0x3ba03bc9b516da) (w 0xde4da899b006e 0x225c44a8329036e 0x26d403b83910732 0x1145b685cb009e))) (q (q (w 0x1de2e480110036 0x8542a9819f0a65 0x31e00c8b0914f2 0x1994037806d0b65) (w 0x1b60228011023a 0x2fd42d9806f044d 0x1140c48011009e 0xacc47180c48193)) (q (w 0x1a6c4b88a3f162e 0x7fc39d87390d22 0xa34154817d04ea 0x10444b81bf0376) (w 0x8540ce818f0732 0x17245b685930192 0x1b402785cb1336 0x11400d80c700ee))))) (q (q (q (w 0x2d1452d40c58022 0x37c0a781a70902 0x9d41068b91093e 0xaa40d881b30606) (w 0x326008804f0b92 0x238c17180db134d 0x28f430f81ae81bb 0x266c0be88f301ba)) (q (w 0x90c0ba40dd94b6 0x36c4a787508233 0x46413a8a3d11c6 0x296c06e81c10472) (w 0x2fd40f280c90082 0x153c1cc8897033a 0x1b40628551009e 0x4406380770032))) (w 0x1634022801b0312 0x36e2e585c916da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,396347557091360773),(3,6896264405177887319385992663048196),(4,16711901371),(5,14362566807),(6,1153061708111863998),(7,13825851550),(8,2089179),(9,2576175524320657438197634274738180),(13,9187532511429705146514),(14,1062978720179380399),(15,92367500042293),(17,20855925909872747059740678),(19,1387139475112747028),(20,1269909),(21,136904634532059),(22,38386789383549437392363545),(23,2162697),(24,1396215943801511943),(25,9408879919619531792553),(27,42208100612814845313143329903816450155),(28,8634116680620237856983),(29,13020446866),(30,4382532005902440831528754682108735788574359556),(32,1638537),(33,1376393),(34,16711991515),(38,1040432131384615062),(39,139654688628923),(40,1067474620675244219),(41,1148554810150625467),(45,13691617436),(50,14942214005766452543494),(51,199020128329802),(52,1058472919582498986),(53,37782289562227482114277401),(54,1121524964774043817),(56,1144028117692047546),(57,63473212902461088240154199512083202054),(58,871586865458995224971913453600),(59,75264266356163889612529810),(60,1585320401323098129),(61,29621929599373639917387798),(62,15503843494),(63,15503843531),(64,210015244238895),(65,4746613743626607371959150418837560),(66,11437553318590417379366),(67,9372067506162687615102),(68,12617996333166656397331),(70,2039860),(71,1270064574820999191),(73,9187519003931237343439),(74,1724932538856071221),(75,1153061707843354811),(76,873787398487720084),(78,11363487116369768685587),(81,1148549312122568862),(84,9445809449759787311264),(85,77379554490087314837536928),(86,12080873621),(89,103367843446410118131081241),(93,193134968324319696343904960528),(94,130857387614409),(95,16644890713),(96,9187406393047214530718),(98,9187555037675856928914),(99,76775423662205173174182034),(100,102444511295905697697298885905005904138247543875984353393699168364),(101,122608902652055),(104,140706207402770414577313733230421839910680591713272024777334243332),(105,1153061707843354831),(106,1153061708111864023),(107,237708063293524586463538315270),(109,75264266333618399121219695),(112,470968576149796767899684002923542193684484),(119,5152356031837749672014566637895740),(125,1053969320089575618),(126,963883583579685063),(127,841875397305817555964311306260),(129,529896372116492809373916045370),(130,11806208975238511067165),(131,1967621540027749956141503339749401),(132,136343804387383),(133,1711491018333855804),(134,127007419056286),(135,8438017250200514750689917654179890),(136,968380583385489559),(137,1148531167630713006),(138,1153061707843068079),(140,68010268694091000140144809),(144,14631485523),(145,10625756950164750401559),(146,29622261663284963685318681),(147,6937277357470449232260528605437972),(148,15503974607),(151,130856313585716),(152,115463853326510728799469599),(154,1008928926440472734),(158,58337460008965835595202696),(159,76773873942032803559751850),(160,4686036005155968368732),(162,1040450275608477894),(165,1008928926440472727),(169,12986944728738331598873),(170,12986944728738331893789),(172,1541621599501957116888347532460036),(173,10625756950164884652056),(174,210015244378174),(177,208915598319645),(178,123156108132508),(179,3578961118364252413977),(185,103371053603221157259558966),(189,9298023804342151118911),(191,1878059873988919331),(193,779215655409049736),(196,1053969321096208579),(197,128656283263087),(198,98967590576290),(201,161631296610338),(202,1153061707239137467),(203,8539523391940358651279030115278873),(205,15034024025),(208,1144042963245850720),(209,25502392397),(210,69826169618494),(212,819750800968704162),(213,9408915964910835785887),(214,1144045712696787135),(215,348491351462562991555708628723225192636581),(219,136904701305001),(220,8523265056299443101860),(226,4612172466017526276146),(232,127007418998942),(233,11437553315291882373142),(234,4685968440714922221590),(236,572025879535534172),(237,1153061707239088311),(239,1058449279075770522),(240,7600927858111322349730),(241,1053937981793280162),(243,138553499271261),(244,1342104578082299938),(245,1558297154291458074),(247,1148547113099509926),(248,792374714829109685930913316909),(249,208915598770267),(250,628949710548714116696536743996),(253,115460680752311702836215902),(254,12618009845614806229017),(255,14094177265709348806766),(256,1148540514956066990),(257,7084378482304758366344),(258,16913375389),(259,8523359645637191155870),(260,6973441285741746045020),(261,8265123229804727623734),(264,475425194748370543794914213908),(265,60453153980243538340151316),(267,1558314196654440474),(270,11437233557518980341782),(271,11437481256048577101871),(272,210015244501039),(273,128452426897000134244384806),(274,129208119845033),(277,127008291545242),(280,1121520016703086742),(281,1144042963716391110),(283,14020088505352482988091),(287,1135012665455501376),(290,105564995961004),(291,871577495398877339122131468374),(292,8043645207329901330495),(301,1148544913472209071),(303,127243427452557489923858453),(307,11363464594523139899417),(308,51176677484931045096146877122451914756),(311,4685909892270431715390),(312,981902378725490711),(313,187475256262750),(314,1144019870952112191),(315,2535462151401982389519270893846550),(316,14362329171),(318,76776087713468278392668284),(321,14020660529581274136635),(323,14057283777561929703518),(324,6896635817416286830581756168167478),(331,1144037462735388731),(333,169882935853116),(334,127006546518185),(338,819708464871432246),(339,1121520015763841193),(343,115465402853035462873514063),(344,115759259409573960326201403),(345,25502392380),(347,8670983146620136554655),(349,1040440377788924066),(350,69293757475222517943071197891028713478),(352,8523382158137434161310),(353,4612100385330925314068),(356,9372067508910393131188),(361,1008917930451714184),(363,1135033562418282557),(368,1040449175089889443),(370,139653681111064),(374,1135030265761988697),(376,1135019818925662388),(377,112163139592379),(379,29319919527916864939663385),(380,127008090284233),(381,1139539911093215405),(383,139101912703165),(384,136904701567177),(386,1144052852273717341),(387,9298226471827102138524),(389,8523409194030191943830),(390,14316384837780449132548),(391,105565196329015),(393,11806208971939909066784),(394,11437373174605322559519),(399,210015244214319),(403,871606505301568608265874898969),(413,623992510225384299524386553962),(414,9187518986335896805540),(421,846816880043420845699504947270),(422,14631370835),(423,927847638929727662),(425,119860459299015),(427,96718677547956825762471968),(430,1139541563380555949),(431,963872578731434007),(433,131407411994782),(435,15827729801992118878230),(438,29319808685306892171640857),(439,7971828800060808157511893414625284),(440,208915598680155),(441,337809006997422084),(442,179227039744071),(443,1022595298862900288690424864850),(445,1582216135617654155650000949919748),(447,1040442578087477443),(449,4746623644121655244113613769334849),(452,579387977797812130688010534940),(453,11437274093764252966934),(454,69822845645166614467166377),(455,240188780772717484930513690649),(457,179225630400578),(458,42208100588053018892076386112802054169),(459,981894678453166175),(461,9445881497456609804470),(464,1148531167496429742),(465,93094372479738872007639065),(468,963883583378350274),(469,9150625515234062426262),(470,123159329751240),(471,9445881512851987087518),(472,105561572720704),(473,4612172461069388439602),(477,792726454290939941),(478,1148544913673560239),(479,4612172461069388365874),(484,1148554809277440024),(486,9298140867695691423831),(492,8781708644858772078762),(493,1067482319807004875),(495,314474552895260648106686373943),(498,118210789105823),(499,869298094726267039),(500,1153058408301600937),(501,38387453497865138430525490),(502,11363487116369768890393),(504,1058472920455176358),(505,563003284097769497),(506,14056990994651775721527),(507,70730351788226114873450643),(509,127008559906974),(510,9445881505703886594222),(512,1040455223477985478),(513,2576175524320805012152972730220548),(514,1582186424452580546205703156662278),(515,3383639),(518,12617969311018801291286),(519,12618072894360322195535),(520,1040437629546848425),(521,1040455223477985475),(526,37782916796577929981739082),(527,1076483471210889374),(528,563009333156839444),(530,1387138925356941337),(531,1585336894333050957),(532,1513262256791076940),(534,1139516821349032106),(535,562984042241630234),(536,140201558532283),(537,554661821772460009598541774903),(540,554661821846625289361725030482),(543,115153763410032676957593625),(545,479133691420904558969941265896560167796740),(550,230905831194684),(551,122608164495519),(555,314466089897996495039922421782),(557,93091900089109639502004249),(559,38387010757986372681130037),(563,129758144356522),(575,188030850367495),(576,475423381433504689030160695355),(577,29621708125842119395303462),(584,37782990633100968016298044),(585,842274297670394025),(586,5152271845869268432343519776833588),(588,161634853437479),(600,11437274093764252966950),(602,37782916783066031587999818),(603,103366643802266),(606,140202833862830),(612,139103322218668),(613,1720444882482872351),(614,138553499295962),(615,572015983058411542),(620,3468402265407464456212),(622,1720444882482815007),(624,963869282814124084),(625,1387141674270367769),(634,3615998737642263298073),(637,9335115474518916210876),(645,77380661303742785492861086),(647,140754603065503),(648,93095922051343033668436018),(650,12544749793775173943349),(651,981902378725433398),(657,8191340775256492654774),(659,1531343733496643681),(660,17780270328602092265278209970992627716),(662,999919527357005975),(666,1040449724912836771),(670,12544821921196723830866),(671,12544839935595233312874),(672,1531333830979051573),(674,15385147558010628489266),(678,76170591641860055137419388),(682,633893310382795283149102768287),(685,12544686743380457832501),(689,1153061708313141463),(693,9408879931715770310831),(707,208915598417965),(708,139104127639708),(709,1148557009912447166),(710,16913375466),(727,93696436884977388666372121),(730,314470017726169984386585640985),(739,237501088940082),(753,767580859659038056000489144342),(772,968387181864665239),(780,1711436585125814331),(781,11585118262331840045082),(786,14351864145614343290884),(787,4612172439626495467540),(789,1148521271623344282),(790,14647012050793696116740),(791,14794586003383372529668),(792,14942159955973048942596),(793,115153763410032676957773849),(794,3449175),(795,1720444882952658999),(796,14315015698961427202052),(797,3137917),(798,3547457),(802,3252489),(804,14499483139698522718212),(807,14942204997467551956996),(808,122607896027295),(809,14351918195407746891782),(810,3416373),(811,14610172612439680614406),(812,233103042428978),(813,227055728476210),(814,4686036005156035461182),(815,231453774987314),(816,1040436529632567462),(818,130857387352233),(820,936859236700815528),(822,3449113),(823,14093884482798926389303),(824,3547417),(825,3219739),(830,1531274456948473924),(831,3252519),(833,130857387679935),(834,3219755),(839,3121493),(840,3449141),(841,228706942304318),(842,3547445),(843,1013430327178879126),(845,3449143),(847,3547447),(848,15237582610421116452943),(850,3416379),(851,15495544278082228994074),(852,4612172442925231693850),(853,3210012724991399206937),(860,8634076146023695310995),(861,3383643),(862,3514711),(863,3416411),(864,3187015),(866,3252551),(868,3219787),(875,1071983718397493406),(876,3449173),(877,199018987479114),(882,229254751731762),(888,20771418766623103065175181218470658098),(892,3514721),(894,3449189),(896,3416427),(898,3481963),(901,1004422027338637506),(902,4686036004055785594950),(903,3481969),(909,130857655943341),(910,1058466322244468931),(911,1135037963753324746),(916,12215083159),(922,314464276250909056229360156710),(930,1153061707239186625),(931,37782326334113491792052244),(932,113262516822174),(933,14093884482799194873911),(934,210015244607550),(937,1148544913002586302),(938,1040437629345521833),(939,77380661222659848177696918),(944,1720444882952609847),(946,9372022455321329320094),(947,25502392412),(948,218256145440802),(954,1071983718196175017),(958,1144042956669296749),(960,1531292598890332180),(964,208915598630972),(969,8634085152667758051421),(971,14094150241908870070296),(975,136351656140851),(979,38388006945224995862224951),(985,1144037465285902431),(987,1720444883825336407),(991,1531274456747098189),(995,136903559970902),(999,1531292599292977220),(1001,11437233557519181594646),(1003,11437553315291949621286),(1007,2793753),(1012,16644497575),(1013,11364329356578819899428),(1014,12214829110),(1020,1148549312122708151),(1129,1040449724912951465),(1130,127006881947811),(1131,37782916629923850497703956),(1132,14462598659850004201478),(1133,1582191371073917402547305542893572),(1138,208915598417973),(1139,1720444884026351671),(1140,869299194237984922),(1143,1148557009912447198),(1144,3383607),(1145,103915929772194),(1146,170849024859902946555495235588),(1148,22885146716),(1151,8539483772414766191041708695150614),(1152,38388006954229444257472567),(1154,8539867496350649926114057868328964),(1155,215420307399721715249061445651),(1160,93694961032856553415655449),(1163,123157382692885),(1166,131404995747998),(1167,3383659),(1170,199018987479082),(1173,1711436584052072501),(1174,1769969080590188548),(1175,208915598762076),(1178,38387453335714659312222246),(1179,3137879),(1180,117659958665270),(1181,229253677752355),(1182,12544222869869388275737),(1183,3383611),(1185,3383679),(1186,3416405),(1189,11363464596172608692259),(1190,1153061708312879287),(1192,15705358435),(1193,1058467972921188506),(1196,986406529182982294),(1198,76166901820099174443966517),(1200,11437373174605591011353),(1204,1040432681274646678),(1206,3137845),(1207,309514329630070912962005499929),(1208,3416445),(1209,227065191194718),(1211,210015244501071),(1213,12986944728738600329241),(1216,986406526565646483),(1217,1531274456747139140),(1218,186922883014661),(1220,103366625961301253300871193),(1221,102266125508775),(1225,69516112662215539636289564),(1226,15532581899011788906521),(1227,208915598417949),(1228,999917878961954975),(1229,102266796671027),(1230,37782510954696409776357408),(1231,4686036005156035239995),(1232,4686036005156035477596),(1236,1711436584052023349),(1241,1720444884026400827),(1242,15034138713),(1244,460568100962080125731371229236),(1245,1153061708111864030),(1247,4612167954170957676612),(1248,131405465313438),(1249,230905831325756),(1250,11363464597822077575204),(1251,29622150964808873643917362),(1254,102266795630643),(1257,4612172461069723951154),(1259,1144050659828088927),(1261,11585127268431583174682),(1262,1040435979876753577),(1263,208915598319661),(1264,139101912670395),(1267,210021687222382),(1271,93700274307639331088908310),(1272,15503769711),(1273,138553499295917),(1274,1711436585126076507),(1276,1878054926186668085),(1277,1062978717293699247),(1279,3121495),(1280,232759326963731764562383650841),(1281,12617996334815991488582),(1282,12618144953603694714950),(1283,4612100397425821655065),(1284,1720444883153903647),(1285,1153061707440644286),(1287,1153061707843092655),(1296,1540282755446136857),(1297,1148544913472151727),(1301,12618536822302921441344),(1302,123159665246297),(1305,1751945887061426180),(1307,1720444883825025079),(1308,140204444491991),(1309,208915598368813),(1310,1053947874444697664),(1312,231452701007907),(1313,3791258727931661353671838233134352950737551364),(1314,122060556427291),(1315,16644833369),(1316,16644915299),(1320,16711991420),(1323,1540300898059345942),(1324,1040453574143320214),(1325,1144042960293060660),(1326,128654940856372),(1327,1906764406487333368679663697018905),(1328,12617996333166656446483),(1329,103366625961301253300936735),(1336,8523364145386782736542),(1338,130857387352239),(1340,130857387614403),(1341,767561210961707746907247755289),(1343,1720444882952659003),(1344,1121523315708190921),(1345,1540282755513507910),(1347,1711436584387567669),(1349,208915598368821),(1350,21104029895236941354034458517005451268),(1351,194072191795292),(1353,1711436584052023325),(1354,1040455223880638665),(1355,1531271706625613849),(1356,12544195846072600993860),(1358,1531274456679751705),(1359,26296645604058976573866009),(1361,1531277205727256601),(1364,29319919527919613047644185),(1366,999919527357046943),(1368,29319919527919613718732825),(1369,14093884479500391555127),(1371,1751954682080706564),(1376,1531274456948473876),(1377,999917878962151625),(1378,869299194237984938),(1383,7748737179928536761279703933476946),(1385,1040435979809628329),(1387,1720444882751512638),(1389,10330613566178888720406),(1390,12618144953603694714902),(1391,11363487114170745593876),(1392,106390158035981836896362576),(1393,14093884489945752018975),(1394,1720444884026613847),(1400,1148557008704118959),(1402,25703719004),(1404,999917328065290387),(1410,242661032893111665791353634836),(1411,15503769639),(1413,242662544862056434120058617881),(1417,106389051217826615440695321),(1419,93701049143017298549768254),(1424,208915598770273),(1427,1153061708111470767),(1428,5111474258871856404499380545429554),(1431,1135030266299637957),(1432,1135030266299637969),(1434,16711991348),(1435,123159933067357),(1437,1148557009174143183),(1439,96721445131591010199806011),(1441,1153061707239186583),(1442,4612172441275964235802),(1443,8781690619464139595927),(1450,1148547113099706558),(1451,14094370921041806483550),(1452,138554371735773),(1453,1121523313560445097),(1454,102815747006615),(1455,1144037465016746073),(1457,9372081019710214209631),(1458,117660227100730),(1462,16913350765),(1468,77380587516749996168175785),(1472,11584848046354197815322),(1474,999917328065282203),(1477,14020579440598725927004),(1478,9298167941526633947290),(1479,138552827412563),(1480,123709890977964),(1481,113262516879511),(1484,1062978718233223341),(1486,128658296529007),(1488,12544222867670365020189),(1490,9297996782744386895935),(1493,1013430327178879174),(1494,986394981894971547),(1496,14094348402495188885598),(1501,16644751449),(1506,1135030263882686522),(1507,106663500800151),(1510,864793395117137981),(1511,140202833617055),(1517,1711436585058705461),(1526,1144050657680343103),(1527,138554169589859),(1528,1135035763991068765),(1529,1008906380478488630),(1530,1013432526403297454),(1534,7527140881267734954138),(1539,1117005970104869047),(1543,963874786412675223),(1546,1544803397839364149),(1549,1715925339601297461),(1556,8633913994991197044797),(1560,1058448727910678691),(1565,1153061708312797359),(1568,12544920994888417247324),(1571,9298230999068242993356),(1574,1148554809949610209),(1577,102766959628342596131766326),(1584,1058469622390153421),(1588,314466391871169947972151992345),(1592,199567937781810),(1596,1153061708111552687),(1601,119988322814695694584037380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37613a84810205 0x57c08c8aad06d1 0x32406d80dd0c3e 0x17242c68b6d0b96) (w 0x225c1bc82c10312 0x2fd4036854f0732 0x6740f280c700ee 0x6402280c50aa2)) (q (w 0x66008804f0036 0x2e9442485950b69 0x64463881710be 0x6442e5899b0b92) (w 0x153c1cc88970aa2 0x11400d806d018a 0x6ba00cc011009e 0x3d4103401b91e6))) (q (q (w 0x5c08c849d00fe 0x1b61218b91054e 0x1b4094870b0465 0x5c00882a708ee) (w 0xd92036c2a90baa 0x4a428c81470276 0x5c03783f680ef 0x1fe03f8522802f)) (q (w 0xe400b800f14e2 0x6d41dc4039802a 0x5c007839d00fa 0xb3c03b8b2f1662) (w 0x1b401c847d01de 0x17242ea81b708d6 0x640228011009e 0x30a201cc2410552)))) (q (q (q (w 0xe5442f4037806e 0xdc5f78873102e 0x5a01bc9b501de 0x4a403f40178a1a) (w 0x5400b800f14e2 0x13c2e481b7006e 0x642e580450022 0x5e12080390c3e)) (q (w 0x1040e08b8d0319 0x2a040498af9170a 0x1142e48509074e 0xaa400c80150b96) (w 0x6dc01b4039802e 0x114008804f0b92 0x6c0e0406d8b96 0x187c1538041036e))) (q (q (w 0x5941b0401b8552 0x154056898103a2 0x172c02288f3031a 0x2a0203bc2a9002a) (w 0xcf4020800f0a1a 0x1b401c80770382 0x13c15480170036 0x542e580450022)) (q (w 0xc0416440158032 0x1ae200bc0450022 0x11dc27b86970126 0x642e58045002e) (w 0x26e44254017802a 0x84a00cc83914b6 0x6e0528877052a 0xb94402899f100d))))) (q (q (q (q (w 0x6400d80399032 0x172c008804f112a 0x6e00a85c916da 0x84201cc039102d) (w 0x3740528a3d052a 0x217a00cc99b0032 0x2e3c451888518d2 0xe400c8bef10e6)) (q (w 0x11ec043401996da 0x6c0db8019006e 0x13c2e48015002e 0x562e580450022) (w 0x5e42b82a510a5 0x200c41a8295109d 0xb8409e4019861e 0xde0a381d08037))) (q (q (w 0x56201cc29b04c1 0x168436b404f83f2 0x2e9458b406d801e 0x1f6112806c80ef) (w 0x22ea03fc4b31279 0xc5c43c4093860a 0x12f2062c4e910a6 0x184c30386050b4e)) (q (w 0x2c9c1a383ae818f 0x36e23881068193 0x22e44428157102d 0x181c2d2811281bb) (w 0x3be30a8c790c06 0xd9a07ac17b119d 0x1a7405a846f09d2 0x217c58b88171146)))) (q (q (q (w 0x228a081c121115e 0x41e45788b909ae 0x226440580a50841 0xa244294113907a) (w 0x47611f887a8233 0x4ee4068789102d 0xea07cc0f90075 0x3cc01d40c38186)) (q (w 0x3ce2cf856e8077 0x54a09ec4fd056d 0x44043414988e6 0x53e14a845a810f) (w 0x241a0a9c25314f5 0x137c22b41598496 0x5d6236826e82cb 0x9da003c985000d))) (q (q (w 0x11d4200417b8496 0x63634081928313 0x9920c7c4bd0c0d 0x2c4a0c9c2510142) (w 0x6dc40f41a789ca 0x6c642681af90da 0x6ce2ce83190be9 0xa2a0dac31b0995)) (q (w 0x1cb41b841bb833e 0x12b43198370837f 0x32406341e589ae 0x266c5468804818f) (w 0x1d7c3ec879d04ea 0x4443a8351106e 0x2eaa064c4ad10d2 0x13c44bb41f9873e)))))) (q (q (q (q (q (w 0x21cc0d780c8840f 0xa9c40f40c98b92 0x21ac43280c910c6 0x11243ef80d88193) (w 0x27e058809f035f 0x2f12064c5cb0191 0x326064851b0b92 0x219206dc43d01b5)) (q (w 0x195a106c86d0602 0x49c21281690ed2 0x1a543e9821d081a 0x1b7447884070ce2) (w 0x2941488a9d0daa 0x1f643ce88371336 0xd7c1368b650192 0x2014106886708de))) (q (q (w 0x622064c1b10b96 0xccc0074127873e 0x9540bf41698662 0x1434284800e82ff) (w 0x46e08d84d28313 0x10f42548c1508a1 0x13fc281800e8363 0x84625684d8841b)) (q (w 0x802109c4bd0c05 0x140c4cc42018a26 0x10742ae83be842b 0x206a10ec4a9087a) (w 0xa5a113c0c9003e 0xdcc22c42298bde 0x25c08a84bc8467 0x11ec44441158c26)))) (q (q (q (w 0x283c0c7423988ee 0x203211fc613031f 0x1ac4084241814a 0xe444f7406b9182) (w 0x9862e3807b0d3e 0x99623d823f111d 0x223a137cc0f0ead 0x223a08ac47b022a)) (q (w 0xb44355427788f6 0x20c16885108513 0xe44069810d0672 0x1af44c4845509aa) (w 0x1a6434e8a5d0caa 0x9e405a891104c2 0x20e4cd83090bde 0x2ca2086c47b1011))) (q (q (w 0xa44041426197de 0x2344288239021a 0x11ec23b846b0c26 0x313408a80c904ca) (w 0x34c007408384ee 0x20c1a28347097a 0x172c13b82650c26 0x1414117826e8107)) (q (w 0x18145058507097a 0x436309833f03b6 0x180a08ac6130c09 0x45430981db8d06) (w 0x76e0ed8604822b 0x2cec2878c3b001d 0x324126808c8473 0xd0425e4265821a))))) (q (q (q (q (w 0x266a137c6050c06 0x996309826f04ca 0x22a444e806b10fd 0x181430184bd066e) (w 0x9942e4808d1472 0x172c3098011022a 0x45611a8b9280d7 0xf22132c6130c0d)) (q (w 0x1a4432f8263014a 0x9342f78a3904f2 0x129400c844d04ef 0x294409c8bcd0a5e) (w 0x184c0638c4d0692 0x1ac13282350106 0x31e04680c90b96 0x178408ec8e50239))) (q (q (w 0x16045e6865b0e4e 0x172c0088a5112a2 0x17bc51c82790b92 0x31c04680c9049a) (w 0x178413b872c8517 0x1fb413088a284ef 0x9da130c08d0b92 0x9e42e58261179a)) (q (w 0x32412685ef1472 0x12942e48b6d011a 0x4e41a3828d0a5e 0xa2c2d4800f0baa) (w 0xc240418613018e 0x31e0358265046a 0x45c26883f90769 0x3c21580a90a56)))) (q (q (q (w 0x17240638343123a 0x184c0088265046a 0xeda063c06b0106 0x58402184d107f2) (w 0x3c21580a90a56 0x181c5e78745046a 0x20c1f480110b92 0x10e03580c70c26)) (q (w 0xb3c16c82c50191 0x37c25681ea8153 0x32408682cd10aa 0x197c35d824d0496) (w 0x2a42ed872d0e4e 0x234528827916da 0x28e400885ef0b92 0x2544117860109aa))) (q (q (w 0x10c25e85a70b56 0x1bc2aa404380d6 0x32419f8858818f 0x12941df824d0496) (w 0x10544a885810a56 0x8d4063800f0b4a 0x1ac04186130c0e 0x9e4528808d0086)) (q (w 0x214208bc5ef1472 0x93412580c9021a 0x28e413c80430cbe 0x160405489c30bde) (w 0x18042d3822f12a2 0x2345288117097a 0x31c00740a980d6 0x16ac2d4823f097a))))))) (q (q (q (q (q (q (w 0x1ac04186130152 0x2406440438086 0x139c275865680d7 0x135c26f83b08107) (w 0x31e00a8b368153 0x127404680df085d 0xc7406382250312 0x24c01581b717e6)) (q (w 0x129459b80090192 0xd3422340c78bae 0xdc2086c72d0db2 0x4e637a811792e2) (w 0x22aa0b0c2d909c5 0x626210862700d6 0xe2211ac5951059 0x62417582e90b0a))) (q (q (w 0x216c12582910e8e 0x2940d38235036e 0x16745ce8bf108e6 0x296c172851b0b36) (w 0x172446385ef0b96 0x245c541898b2a 0x25c44638bf10a7e 0x62437b86f50db2)) (q (w 0x16542e4851b0b96 0xc6c0a683568313 0x4c0db885a829b 0x2943f7877b0f72) (w 0x28f4153818a8027 0x231c5ce882d0026 0x16540c488b50b92 0x17bc52d85ef05ca)))) (q (q (q (w 0x24dc05940138b96 0x18544a64189836a 0x182c26a85208317 0xd5c1ad83090b76) (w 0x18f42c982e302ae 0xa5439887330df2 0x2114440892b034f 0x1cb436c8aa2846b)) (q (w 0x4bc2548235125e 0x2f6c3c9412f8b26 0x12a445442359256 0x172c097423f9166) (w 0x4445480431166 0x4be40880131186 0x21b416780df0c55 0x1afc11b85df091e))) (q (q (w 0x147c42c86f512e2 0x11c426b843d01b6 0x20440978157113a 0x8fc45e88a90afa) (w 0x230c02188b30022 0x2042097c87f0026 0xa0c396869109c6 0x32442182d710b2)) (q (w 0x4bc02985cb0316 0x442c985d7047e 0x294400988c30086 0x1cb42ec8894825f) (w 0xd342ad42378db2 0x98611b823f911a 0x225a132c013112d 0x4c38585cf0c06))))) (q (q (q (q (w 0x164c05e854f14f2 0x50c0e84277825e 0x153c1d384630c16 0x209c2a0888c8287) (w 0x6740f38b6d046e 0x4402181430402 0x17242c980bd0aa2 0x225c13b812f011a)) (q (w 0x4bc0098593017a 0x2db40f38260833b 0x98620d88ee83a3 0x11420edc61503b5) (w 0x95c12a863506e6 0x27d410e841d0e5a 0x744046421d89ae 0x74613280110b92))) (q (q (w 0xe440088107138d 0xbb44678bef0496 0x2343f6854f04f2 0xdc2c542658b92) (w 0x674132427791de 0x9962c98013025e 0x2b4a141c5c9119d 0x6dc418428b8066)) (q (w 0x99609782650b92 0x5c401843f125d 0x874406429b90b6 0xe0c1c7857d0e9e) (w 0x23fc37c8074854b 0x22ac497872d0e62 0x11c405a815701b6 0x11b410e40758022)))) (q (q (q (w 0x55c09c851e855b 0x135c25487ff08e2 0x20cc4148011104e 0x208215bc2650026) (w 0xb062c9883303b6 0xab621e87630559 0x20fc59b8a071019 0x21ec02985cb0192)) (q (w 0xadc16040539162 0x306a15bc013025e 0x10f445a82350a6e 0x172c42042c1914e) (w 0x76c43e88570582 0x2d6a160c0110b26 0x68416080338066 0xadc13281d1025e))) (q (q (w 0x2204156884e8343 0x684009858100a6 0x164c0ed801104ca 0x4bc0e882b70066) (w 0x2034149807480a7 0x26d414d82a509ae 0x164c13c8b3700a6 0x684132819d0026)) (q (w 0x74415b80330022 0x544584053825e 0x67413c8b5f043a 0x1df43c388c90342) (w 0x99415b81b710c2 0x14e0298013025e 0x12a441e81a70469 0x172c44d80111132)))))) (q (q (q (q (q (w 0x4c43c88a51016 0x164c0ed819d00a6 0x67400988a5025e 0x67402987c700a6) (w 0x14c021828280a7 0x6dc41940758026 0x4c097804310c2 0xa9c419412f80a6)) (q (w 0x4c0298043112e 0x9e4482865e8343 0xc5446c87870f8a 0xa3c39688d70d36) (w 0x1f145ed82e30496 0x10c452857d0ff6 0x7462e5884a834f 0x4bc0d08887034e))) (q (q (w 0x23242cc859700ea 0x14c0218013033a 0x4be0cb881880a7 0x9220cbc4e910f5) (w 0x18ec0f940c5818a 0x22bc4b0806a833b 0x11bc39d81d50d36 0x217c45185f5016a)) (q (w 0x3d6442881701ea 0x3162f980c50be9 0x65e43c81971455 0xcea0d0c2870ecd) (w 0x5060098b6d0282 0x69e29d82590cb5 0x1ffa0eac9711515 0xda10ec81d0522)))) (q (q (q (w 0xcdc10940378252 0x1dfc46d41298c0a 0x2d0c23042138f7a 0x2f3c2d2800e8493) (w 0x185c63c86170252 0x7e623a81f884b3 0x172c42588f900fd 0x206423c82791176)) (q (w 0x225c2e48093119e 0x1b640df88ce8127 0x21c4588aa30b92 0x74404988bb1066) (w 0x4bc39640939032 0xb8c04388b10f12 0x221c2e488cf03a2 0x225c23d8833054e))) (q (q (w 0x24e46680878126 0x4be27e84f9001d 0x6fe4578a051145 0x11b42598a8f00f1) (w 0x1f7418087e10b02 0x1fcc3fd80430fce 0x1e42e487f680f3 0x17243f940798fe6)) (q (w 0x99617c87dc83a3 0x1fcc13284790fb9 0x5ee147817a84cb 0x1e4256802d0f91) (w 0x9943f081d10fee 0xc7435587c884f3 0x1f9400487d905b2 0x1fdc03c87f304f2))))) (q (q (q (q (w 0x1e613287e103a2 0x1fcc03c81b70fa9 0x264c3f9808d0f9a 0x12403080470096) (w 0x1efa023c05d00be 0x151c21240498972 0x1b5436e865b0d2a 0x10dc45c87810842)) (q (w 0x245c161404b914e 0x172442088b903ce 0x167c0ed887d0b96 0x3542e7814280bb) (w 0x280202fc59f0402 0x98413b406188e2 0x135c03040798a9e 0x20044da81b081ab))) (q (q (w 0x203440b84d70b96 0x44403880b101e 0xe44112805f00f2 0x10c2cf81db0a9e) (w 0xd0c4b780c88287 0x2d54184888900da 0x26d409c824709aa 0x89402f84a901b6)) (q (w 0xa4c021859f03b6 0x10c008805d0286 0x7f408b86e080bb 0x10c02e887d10f2) (w 0x167c11281db00be 0x15e4079405d8286 0x1afc24683c113ea 0x11c428f86f512e2)))) (q (q (q (w 0x215c42984a902ae 0x17428b8017109e 0x1994112805f0022 0x50c021859f03b6) (w 0x13541848b5480bb 0x1860ab806102f6 0x18406dc5cb107d 0x229c44c827110aa)) (q (w 0x17c008805d10f6 0xe442a88191044a 0x167c0ed86650a9e 0x212202ec1430086) (w 0x217c06a80618b96 0x17445188b9115e 0xe4402180110286 0x154402f81910a9e))) (q (q (w 0x167c03c82250cca 0x25c41b8888a80bb 0x17e22886e1111a 0x1e6062800903fd) (w 0x1cd2062c11d0ecd 0x217c451824b051e 0x35606288af110a 0x264063809b0e8d)) (q (w 0x2eb44e6854d179a 0x26e08880190012 0x1d9c08680a51011 0x3ce0cd81e704fa) (w 0x31c01c82450775 0x15345e681990306 0x3cc004809b139a 0x10400c808d044a)))))))) (q (q (q (q (q (q (q (w 0x1742e485cb0602 0x17441014039836e 0x44409b81990156 0xe428184770462) (w 0xe9c180800f0082 0x31204dc225074a 0x1ce44b881d500d6 0x200a035c0f500f2)) (q (w 0xc4427875b151a 0x11c0ea86990fae 0x205c14488a280f3 0x273403c888510be) (w 0x217a03cc0c904ea 0x18d40cb80850232 0x35439686d90d36 0x15440c880790012))) (q (q (w 0x64043806b0b26 0x11bc274821080d7 0x214c4018855014a 0x23404d806a80f3) (w 0x172402e81b70b96 0x172c035808c810b 0x1ae0db805d0b92 0xe42868b2f0e39)) (q (w 0xc040a2847701e6 0x153c2d0800f00d6 0x6dc0468225010a 0x44201cc5c900ba) (w 0x2564286872912a6 0x2e942da885e80d7 0x2164e6813b0216 0x1cb434d81d310a1)))) (q (q (q (w 0x217a04dc0c9010a 0x1cb440485dd09c6 0x111436e86d90d2a 0x15a42b683ff0702) (w 0x13345ae82f3069a 0x279a062c2cf03ce 0x2bc39384691286 0x205a042c09b010a)) (q (w 0xb645d2885f0b6a 0x21606489cd010a 0x26e2278b85058d 0x1354139855b1119) (w 0xd3404d80c508d2 0xeb403581e7010a 0x5141f2846b08ee 0x6442c985a1001e))) (q (q (w 0x89446a85530a9e 0x1740db808d010e 0x1ae18080390b92 0x12a042c1e7047d) (w 0x29410583970496 0x250c40485f30137 0x66c04680850daa 0x52422140c58b92)) (q (w 0x12c000803103ee 0x92c14884e3084a 0x2024052809b10a2 0x251447886950dea) (w 0x66c04286d50dba 0x234062859d03ce 0x187c05540018b92 0x57c281803188ee))))) (q (q (q (q (w 0x57c01840018002 0x1cb434882668063 0x17d2025c9a905b2 0x26e5d287eb12da) (w 0xb6402589011005 0x6f42c9817d0136 0x12740cc84a50aa2 0xe9415487290222)) (q (w 0x23400489cd0192 0x6dc000850d0b92 0xe9c112800f010e 0xe4180804100d6) (w 0x2142025c05d0b96 0x23406382d91202 0x26e2e488950192 0x127404c83d10235))) (q (q (w 0x15440cc8bad0946 0xc4025809b0b26 0x3c00080090a1a 0x89403583a5074e) (w 0x6dc2e4805d010e 0x212000c3010072 0x1ecc2f9873b0db2 0x239c00b85f28063)) (q (w 0x1ce40ea88948097 0xc400480c90096 0x22e2018c5c9011a 0x75418e88a302ea) (w 0x79c2a2889480d7 0x1ac06480090242 0x1ce431a81730496 0x172404680870e76)))) (q (q (q (w 0x4516805d036e 0x17e02f888880d7 0x2e92042c0090109 0x251404280c903aa) (w 0xe4403585f7011a 0x401885930a9e 0x172402e8087036e 0x1b84541888880d7)) (q (w 0x153c1c88a2d00d6 0x6dc00080310b26 0xea2035c05d010e 0x2d1406f89530456) (w 0x1ecc2c080090192 0x1ac26a8b630be2 0x21c01885930a9e 0x6dc04685c900ba))) (q (q (w 0x3f438f40318002 0x702035c54f188e 0x4f4121836b11e6 0x1ac2d0800f02be) (w 0x6e00d819918c2 0x2022035c3cd1145 0x222c2568851005a 0x2444a80859112)) (q (w 0x6dc2e4808d010e 0x40a04dc00100ba 0x6a042c085174a 0x89404d8085025e) (w 0x17242e5808d010e 0x10402e81b70002 0xe415480310c3e 0x3fc24682408037)))))) (q (q (q (q (q (w 0x1c9c21986d90d76 0x7d42ee80790e5a 0x1ecc0f382c7059e 0x262c004803b0242) (w 0x15bc2b883c103c2 0x6dc2e5808d010e 0x174112806d00de 0xe415389b50b92)) (q (w 0x6c1cc83910002 0x10ca018c5510332 0x7d403c81130e1a 0x10601d82c7059e) (w 0x1ce434d81d500ed 0x12e064804b0e76 0x314c620824b0a89 0x1b640f38121136a))) (q (q (w 0x1ecc2f9873b0e72 0x12a03bc2a7010e 0xa9c04380770012 0x1542c880308097) (w 0x12c2c9854f00ae 0x2342e581b70002 0xe400d805d0b92 0x12741e884d280af)) (q (w 0x2eb404c80cb0a5a 0xd4c38f40778012 0x784020898a80f3 0xc42bc83db0aee) (w 0x1ecc0f3807900b2 0x15c05680770242 0xe441cc8199136a 0x12c2c9854f0aa2)))) (q (q (q (w 0x6c153806d00de 0x172c0db80390002 0x21c11285c9011a 0x1384420400180ba) (w 0xc612a8c828037 0xe63da82f90f49 0xe601c84790f49 0x1e52020c5cb0f29)) (q (w 0x17242e587c111ca 0xf8c027404b8e4e 0x1fc57085dd0a3e 0x1f0425987cf0e1a) (w 0x1c9c0318743006a 0x1f1426f804b0de6 0x1ea421a846d1742 0x172402386d50072))) (q (q (w 0x1e3201ac0410f62 0x172c3d687951546 0x1b543d880350022 0xd41538790806b) (w 0xd63d2804b0f42 0x101c23f846f0f19 0x1ef401c87a9006a 0xe63cf8870806b)) (q (w 0x10643e80a910f1 0x12e01a804701c1 0x1922027c0470c71 0x11c3274057808e) (w 0xd4023806480b3 0x11c01a865280c7 0xd4023865680cb 0xd402388d880db))))) (q (q (q (q (w 0x1fe01a862480ef 0x18ba042c0350c59 0xd43184099806a 0x11c01a8a428137) (w 0x2ae01a892c8153 0x8a056c0351465 0x2ada011c035008e 0x11c20140c5806a)) (q (w 0x11c1bd40c7806a 0x11c05d40cb806a 0x356023830c8177 0x34201ec0350079) (w 0x35a068c035008e 0x23d206bc035008e 0xaf2070c035008e 0x9a2079c035008e))) (q (q (w 0xdba07ec047006a 0x11c20240ff806a 0xd42944103806a 0x11c039410b808e) (w 0x11c0414073806a 0x11c1094083806a 0xc601a8030808f 0x13a01ac065009d)) (q (w 0x26433b407f80fe 0x43628a883c8133 0x1b2003c6d9000d 0x4445641138cfe) (w 0x22dc45089d709ae 0x14c2ca88c48233 0x4762c985710237 0x1da097c3450741)))) (q (q (q (w 0x32209bc3cb0d92 0x71c0854139863a 0xbfc27d410b8392 0x5b40b882228277) (w 0x26ec01b800c827b 0x2061918080806f 0x226444583011151 0x22ba0a1c6d9153a)) (q (w 0x17240a1872d0ece 0x180a0a1c80d01b6 0xc2403941458b26 0x21545ad8a970366) (w 0x53c271814d0046 0x12cc4068295013a 0xb8c45480870976 0x250c39686910db2))) (q (q (w 0x2394399863d0e4e 0x22bc0a181e70086 0x222a011c0db10f6 0x50c0f38023054e) (w 0x1da011c8270b92 0x44011409d8b36 0x36e26f84d7010e 0x22720a1c8b5113e)) (q (w 0x536459814981b6 0x2426a87b3012e 0x57e30d808c812f 0x2d644f9898b0239) (w 0x1354522815e823b 0xc4408e85ef0f66 0x154430c8727127e 0x175c4cf85931166))))))) (q (q (q (q (q (q (w 0x25c2c080410192 0x21c4dd88b2823b 0x50c0a484d5023a 0x172c0008226823b) (w 0x50c04b8011010e 0x26ec3d94149823a 0x13540a1811d0292 0x1aa42458490823b)) (q (w 0x6320a4c2d50a6e 0x52400b409b8136 0x135430380d3025e 0x25c06485810082) (w 0x8c08e855900a6 0x36c41241498022 0x267c02040db9052 0x14c04b80c90b02))) (q (q (w 0x25e043811d0ab2 0x25e04b81490299 0x25c2eb80110c41 0x288c019838c812f) (w 0x14dc378411d8542 0x25c0298023090a 0x1c1412586db0286 0x15f417182350e5e)) (q (w 0x50c02980410036 0x1ecc08e801700ba 0x5342e584d5012e 0x1a1403b401781b6) (w 0x1ecc00a80da8083 0x8a406440978bde 0x172c015800101b7 0x3bc04387b30012)))) (q (q (q (w 0x25c015c01709aa 0x1bc204bc011010e 0x14dc0a28491090a 0x8c01581430b02) (w 0x654064824d05b2 0x135404b87b30c2a 0x5e2e5801b002e 0x18200dc14b0509)) (q (w 0xae02188b91552 0xcd42d4801b0c0d 0x2ac4442829f0316 0xac42f85cb1092) (w 0x79c08388a3102e 0x10c45c80110602 0x2ac4451401b912a 0x4418081e7020e))) (q (q (w 0x221444a80431172 0x205c424801b0c2a 0x11200dc8c10b96 0x2c1c0e9402b83f2) (w 0x59439d83910d36 0x233c0648ba50cde 0x11204bc85f0036 0x3341ac40ef836e)) (q (w 0x4f40708449019e 0x3142ce83190cbe 0x62405880cb00ee 0x1e0c40b804f0db2) (w 0x18f439e8885171e 0x1cec31a8add0e82 0x228c00d8023119e 0x111c080848e8197))))) (q (q (q (q (w 0x1afc39d86d9095e 0x12ac4c140cd8e72 0x97c03040cf870e 0xe1429c844900c3) (w 0x1b0c06585830726 0x1ac0668635037e 0x1b640678b8f119e 0x228c00d80230e76)) (q (w 0x14e403080fe8197 0x1e0c0018005070a 0x18d40df86d9171e 0x147a001c01b119e) (w 0x10a428d84a701ba 0x1b0436789f10b7e 0x8f446080030726 0x1e0c06580570b06))) (q (q (w 0x1be439e870f110a 0x18d40df83910e7e 0x2e3c467806b019a 0x8c39d86d9019e) (w 0x3d2001c8a30036 0x20c400d88cf036e 0x233c001859b1182 0xec16340038036)) (q (w 0xe6403c86d705e2 0x2d5c2e589f114ea 0x164c46080750612 0x2b942fb885f10e6) (w 0x233c44a863714fe 0x16442801b0046 0x14001846f102d 0x6c467806b1146)))) (q (q (q (w 0x111c1c280f28007 0x18d44a2873b1306 0x288440b40058dc2 0x23040db885f000a) (w 0x20c415381e705da 0x2254011806b0006 0x6c46788a3171e 0x3bc2e582268007)) (q (w 0x2d404b40058012 0xbb4002885f102e 0x6c46788a31172 0xee0018009008a) (w 0x221442482d112b9 0x225406482a70b96 0x6c4678ba510be 0x228c00288310012))) (q (q (w 0xec001801b119e 0x6e27f8ac28007 0x225400183011181 0x196c24380668007) (w 0x1724001403b923e 0xf0c0e3807e8007 0x10dc32f4061878e 0x1ae12689b30e76)) (q (w 0x1cec31a8a21101d 0x5c00281fb10ae 0x4404380091136 0x2232002c88d0602) (w 0x6dc21c40758602 0x1d400b88290b96 0x140118437166e 0x45c39c40059166)))))) (q (q (q (q (q (w 0x1d8449c8c5280eb 0x1ce412e84b3002e 0x2a1c39686d903aa 0x1e6002808d010e) (w 0x1fe04383011761 0x136c01183010089 0x75439c807900fe 0x23400280870192)) (q (w 0xdc4347853c80f3 0x10dc046825d00ff 0x1403c80090046 0x502065c301012f) (w 0x33e00284b30bae 0x2401184db0002 0x32c002808700f2 0x2841b94079812e))) (q (q (w 0x1c342108a410042 0x1604396841d092a 0x8c090846d06e2 0x6842e58009104a) (w 0x1404384b3002e 0xf9a010c30100f2 0x164c2d089c10412 0xaec2a7855302f2)) (q (w 0x2403a8022812f 0x21c03c85cb01b6 0x7740d440a1800a 0x2d5c2c9855107b2) (w 0xe741cc80a10be6 0x172c06d8009012e 0x21c2598017019e 0xc040108079000a)))) (q (q (q (w 0xdb42a384208043 0x87423980a5024a 0x92c21b84b31022 0x8c2e5884310b2) (w 0x1403c8021008a 0x1e61e380308043 0x21da04bc4b315e9 0x25c04388510e96)) (q (w 0x3a433980768143 0x2459f80c88197 0x8c3b387330c7a 0x8400284b30142) (w 0x33e010883a8143 0x1cb434881611011 0x844288005150e 0x172c00480c9019e))) (q (q (w 0x14e02981d8819f 0x37c42888e90271 0xdc439386bb091e 0x12cc03a85f70612) (w 0x1d604384db086e 0x1cb436c855b1075 0xdc42598075086e 0x33c01180a10042)) (q (w 0x4040734021800a 0x12cc3b340758116 0x2456780228143 0xd4417840cf810e) (w 0x164c2cd871f0206 0x17dc2f982210256 0x123c1e080cf00a6 0x8c21b84db091a))))) (q (q (q (q (w 0x9b425982ab0012 0x21c2eb85cb012e 0x8405087270d76 0x6dc4084097800a) (w 0x25c06485cb052e 0x28439686d9127a 0x14259808d0042 0xa5c07780228143)) (q (w 0x25c06480a1086e 0x40a010c0210b96 0x1234247812b0816 0x1aec2fb85f30442) (w 0x1fc00240979286 0x840088023086e 0x181c328850a80ff 0x28619a829f0c2a))) (q (q (w 0x33e59a825d00fd 0x20241c880330cd1 0xe0431a89951506 0x8c21b86d9088a) (w 0x8439680cf0022 0x91c28e84230a3e 0x1cc437c89b5002e 0x8405080050966)) (q (w 0x441b880228067 0xce00280210066 0x2861d38b4708d1 0x6ac00740db825e) (w 0x39e2d485ab01bb 0xcc07380db0c15 0x80206dc021019e 0xcc06d80e78ad6)))) (q (q (q (w 0x17a019c0cf0042 0x1024003405f945a 0x1d9c20e89d30e5a 0x2224428824b0b02) (w 0x10dc00884b300be 0x8dc2934007945a 0x142e584b30bae 0x8418085810022)) (q (w 0x92c0e2880a80bf 0x1b64629853f1546 0x12cc0468b210e5a 0x440118437000a) (w 0x1742c0805f0066 0x23202ec5cb0042 0x440118005000e 0x17c00b80330042))) (q (q (w 0xe441a5810c800f 0x14741c084230cd2 0x1b6431a86f9088a 0x12cc590872d0e62) (w 0x440118437000a 0x17402f89b5002e 0xcc01085810b96 0x162e5807f000e)) (q (w 0x1423d82f91055 0x92c18b810e800f 0x216410a80c0802f 0x24ac4b8801b002e) (w 0xa9c180884310fe 0x11ec0218087000e 0x172c0048023095a 0x8141834007800a))))))))) (q (q (q (q (q (q (q (q (w 0xf0406f856f058e 0x123424783090b26 0x13a456b8ae500a6 0x1c9c4a186bb104a) (w 0x12b421b85d70ece 0x10c04380090046 0x5e00385cb000a 0x18dc40881b71005)) (q (w 0x10c04384e9153a 0x214a010c4ad000a 0x227440581b709c6 0x21fa010c2e30042) (w 0x8c0108197036e 0x2340028043010e 0x1b6434886351286 0x5c3b3872d0e4e))) (q (q (w 0x1c0048023095a 0x209401687fe802f 0x17643938437012e 0x2092010c4ad0b02) (w 0x8c043802109d2 0xa9c04680050086 0x24003801706a2 0x21a003c0050556)) (q (w 0x234004c0c9003e 0x140218007054e 0x9454f876a802f 0x8612680c7052a) (w 0x6dc2c0801911ad 0x21c052802110fe 0x8612680050086 0x1aa40ae80d706ad)))) (q (q (q (w 0xc4400c8803063e 0x204440381b70b02 0x10c043851b0042 0x75439c86b5000a) (w 0x5c5e680c90012 0x1402185cb000e 0xe8c3cb4009811a 0x21c54a81b709aa)) (q (w 0x5e064824d0086 0x5c43f83ed1021 0x1c9c4a1872d0d22 0x8c2e58bcd0f12) (w 0x93400280090056 0x7c00380c9011a 0x1c0648087011a 0x232004c0050086))) (q (q (w 0x21c00482a7003e 0x1c06480050086 0x1140008014800f 0x5600388228013) (w 0x268429b824b0075 0x6dc009889110a2 0x7cc393888f0002 0x1402180870b02)) (q (w 0x8c256808d000e 0x2b5a000c0150012 0x7740074005833a 0x261408660800f) (w 0x32a009c0231159 0x86c096808b0202 0x1a9413182b91702 0x93435b86b50d22))))) (q (q (q (q (w 0x12f4311401585a2 0xc7c03280d4802f 0xef45e780a28033 0xd3a00fc6170252) (w 0x5a420840218656 0xff2011c19f07e2 0xae3088af101a6 0x2d52016caf10401)) (q (w 0x9440424033865e 0x10e06488708077 0x934071865f0d4d 0x60008002808b) (w 0x78a001c0410399 0x42c2af404182ee 0x4400940538ac2 0xae016802a80bb))) (q (q (w 0x2d52016c0011195 0x5e000800d002e 0x22fa02fc001105d 0x424441407f8002) (w 0xf62042c00110ba 0x8b40f7806906fa 0x26ec0a384bd0e92 0x14ec06840118022)) (q (w 0x452340698a72 0x22e21e83be810f 0x22431b82210175 0x250c350844708a6) (w 0x55c0a886d90c6a 0x17744ce872d0e4e 0x2052044c4350966 0x4423408d8002)))) (q (q (q (w 0x28e00088a0812f 0x217205dc0011125 0x446240c18002 0x3260008882818f) (w 0x22da065c0010efd 0x43f440cf8002 0x34e0008bba81a3 0x301a06ac00117d9)) (q (w 0x405f40d78002 0x36e0008a48817f 0xeaa023c001008d 0x401c40df8002) (w 0x600081188073 0x4a071c4a30025 0x183c11c40e9893e 0x6e23a801a81df))) (q (q (w 0x27a070c02501c1 0x10dc066409f8876 0x9601280fc819b 0x4a034c5c300d1) (w 0xf5c00940f387a2 0x3f6284801281eb 0x4a07fc3d50025 0x13040094101897e)) (q (w 0x41e26180128207 0x4a084c4f70025 0x13f4009410b89f2 0x43e2868012821b) (w 0x4a08bc4c50025 0x3c400940f781ee 0x3b6076801281e3 0x4a08cc4970025)))))) (q (q (q (q (q (w 0xf4c009411d898e 0x3e607c80128243 0x4a094c49d0025 0x1284009412b8936) (w 0x2613f80088027 0x79204fc46f013d 0x1704034413988de 0x6e00d800e80d3)) (q (w 0x120a09ec24d1609 0x30402180db087a 0x4400641418146 0x362cf860f1676) (w 0x372008c225002d 0x39c3a9860b04b6 0x376307818e802f 0x2820a1c57b018d))) (q (q (w 0x28609785a901ce 0x33c06481670119 0x43c07e800e81cf 0x37c0578ada825f) (w 0x1020a2c0cf011a 0x4aa020c2cb096e 0x86400141478782 0x4a41f780fa8007)) (q (w 0x28400b40fb81c6 0x33c4bd80c8802f 0x526148808c8143 0x16a0a5c0f7058d) (w 0x4a2080c101020e 0x2b04081410781f2 0x40c095414d894a 0x57e078801282a3)))) (q (q (q (w 0x4aa0b0c4a50255 0x42c095416581e6 0x15ba0b4c0ff02cf 0xac03f416d81fe) (w 0x13741ee81368057 0x14e41e089430e3e 0x1c9c2c9859d0b36 0x17644d083bf096a)) (q (w 0x13a421e8559005a 0x2e405b8046826f 0x3040a480968173 0x22e04580a28293) (w 0x39424480ab0cbd 0x1ce096807700e6 0x3962b780f300b5 0x17ca0b6c5a102d9))) (q (q (w 0x5ce0408a09013a 0x2ff204ec59d0139 0x75c5cc80210232 0x52c007411988ce) (w 0xbbc0b6801d0042 0x16cc1178ac4803b 0x12b41d9414b835a 0x5de07f812a82db)) (q (w 0x158402984af0095 0xfac38286eb0642 0x50c06586590cbe 0x1582025c4370ab2) (w 0x50c065855f00c2 0x4cc53140538ab2 0x4ce145807e80c3 0x264ee800912d1))))) (q (q (q (q (w 0x59a0bcc24908c5 0x4cc02f41678242 0x36006807e8267 0xb1a0bdc2950119) (w 0x2d4046417d81e2 0x62629c809a8307 0x9ba01dc24f0075 0x2320c5c4310b52)) (q (w 0x4240a840b38166 0x77a0c8c3c1031f 0x278402d810701e2 0x40c0a880f301ea) (w 0x3962c480e481e7 0x54621b83871531 0x65600780f70251 0x3ca0cbc5a30b42))) (q (q (w 0x3ce081819706ba 0x65c0cdc10d001d 0x12da0cbc5a30b42 0x39400782fd01e2) (w 0x65c086810b06ba 0x1ea079c10301e6 0x1b1401d80af0726 0x81c184806d0376)) (q (w 0x6ba01dc74d0366 0x2341c2802f014a 0xec320828d015e 0x35403289dd0376) (w 0x6cc1038ae30612 0x24c06480cb0e9a 0x9201dc05f086a 0x29414a8a970a92)))) (q (q (q (w 0x32436c8691011a 0x1cec069803a804b 0x36c0518097004a 0x1fc06380930236) (w 0x1d94166403b8b9a 0x1dd45e380c3045e 0x140c106841308ca 0xe7c23a8a950a6a)) (q (w 0xec03f805f00f7 0x10d404a403b8176 0x28c04b80431366 0x24c064811b01b6) (w 0x2a5204ac03b0b9a 0x30e1cf8775041a 0x2b4c06180710359 0x135401c804a80e3))) (q (q (w 0x1fc54a8071031e 0x31c0d283c100be 0x10c18880db0236 0xec04a80930192) (w 0x1ac0c8404b8176 0x12c04b8311034a 0x24c08d80db0086 0xec04a80c9018e)) (q (w 0x2b94079807e8077 0x1ae332805e8097 0x1c603f8ad701aa 0x173404ac025012d) (w 0x1fc07980710e76 0x1c6051803b0b26 0x322025c04b0075 0x2dc0c440c382f6))))))) (q (q (q (q (q (q (w 0x3041c584b108be 0x10d406480cb01aa 0x2c456f80e08207 0x2b7406680a5152e) (w 0x1a4436c80d3011a 0x28c274873b0c6a 0xec079893b0186 0x1ce404b84350192)) (q (w 0x28c03885cd0096 0x10d406980b28077 0xec03f404b8146 0x1c629c80b88077) (w 0x23c40d3865b0bc6 0x2c606080390086 0x31a2059c06b00fd 0x56c1c3809f0156))) (q (q (w 0xd64082803d005e 0x30405886b30b72 0x10d4065851b0166 0x10c04e83110b26) (w 0x19433c806d0c8a 0x16742cd80c9036a 0xf60358084805f 0xbe03f8593005e)) (q (w 0x197c2f1853b00e1 0x1ac34d80390182 0x1cec01e80a3086a 0x166c2ce807f005e) (w 0xbe051803b0b26 0x8ec18981050245 0x2dc055867b0136 0x178c2d7816f0a72)))) (q (q (q (w 0xe406089350cbe 0x1cec34d83110196 0x10c4d987410c7a 0x13404a403d8192) (w 0x34c1c88455015e 0x28c21a819f0aa6 0x26cc39d807f0c6a 0x146c01e805f0192)) (q (w 0x10c01780a3086a 0x2403f402f8076 0xbc146808500be 0x2f403f402f8126) (w 0x1fc1cf84008077 0x64c055403d88ea 0x2ec01e802e80cb 0x3dc0868128805f))) (q (q (w 0x25606a85f480e3 0x26e05d88d300bd 0x1edc051811b012a 0xbc0678093018e) (w 0x2440b88372813f 0x10d426784510dca 0x32c4da80a30002 0x5842924091819e)) (q (w 0xc9c2de84d509b6 0x55c04280d506b2 0x21c46980c9011a 0x15841e0805f0122) (w 0x1c0437c863d0abe 0x1ce439f87410c6a 0x36c05d809f0e76 0x31c08d8143019e))))) (q (q (q (q (w 0x24603f802f0126 0x3c409484b7025d 0xd74072811d05fa 0x168430480de813f) (w 0x16e41aa40ab8b46 0x27c02182d1002a 0x33c00084db0be2 0x5604b859b0b26)) (q (w 0x5f2058c5f70125 0x2ce1ae80e505fa 0x129c21b82f70119 0xc2418880430166) (w 0x164c06780c90162 0x54048802f0126 0x24c04880970192 0x1ac0a440b1805e))) (q (q (w 0x3442ab406b80fe 0x5d452083910206 0x1a6c03f80a3086a 0x2dc05e80ba816f) (w 0x24c03f8097019e 0x2a8c04640cd805e 0xc4402180b301a3 0x1cec36c80cd0612)) (q (w 0x25c03580150162 0x24c2c9859d0b9a 0xbc06780c90122 0x10c055809e802b) (w 0x32404880d50622 0x24c26d800109aa 0x24c2fa802f019e 0x45c00940ab802a)))) (q (q (q (w 0xb1c16689e10ada 0x24c05585f28027 0x5140004015802a 0x25c01780c909aa) (w 0x5439d866d0b9a 0xd640ab808c8157 0x32404980b70476 0x18f439d8097019e)) (q (w 0x1ac05580150e82 0x10a035c02f0b9a 0x1ac18483110166 0x1ae04880c90126) (w 0x92c22f81f100d1 0x25c06580c10292 0x3dc06b801280d3 0x262009c3630b42))) (q (q (w 0x27e4530808f0a72 0x1a400980431702 0x10d435280970196 0x10a034c363023e) (w 0x1a406a83110026 0x295c2138a4100d6 0x26d40518155086a 0x33c06480910126)) (q (w 0x1ce42e68097005e 0x1cec31a869b0d22 0x1d0431e873f0df2 0x39a009c0ab002a) (w 0x32404980430622 0x4bc0a24069812e 0x4c034809f0b46 0x25c01780c90122)))))) (q (q (q (q (q (w 0x5439d866d0b9a 0x25c01780cf01a2 0x5439d86d90b9a 0x5608b81648027) (w 0x7aa009c01300fd 0xbe35f844700ea 0xba034ca210119 0x16a017c437128a)) (q (w 0x1ae00a8129023a 0x1d607787f901b9 0x232047c44f0269 0x1d403f409192c2) (w 0x26618580ba80eb 0x27e307818b01b9 0x14042b181150131 0x87c20780348133))) (q (q (w 0x27144a580530302 0x1a3438280a702a2 0x4f434c86e10daa 0x1b9432d8659008a) (w 0x32c051814102b2 0x36c060824b086e 0xb4404c8043018e 0x27c1cd83090086)) (q (w 0x324307809701ba 0x17340a4801300ba 0x14040bc403580fe 0x183c01a846b01a6) (w 0x1d4009800d0026 0x2514068400d8026 0x1a201ac05d019e 0x11606080a30002)))) (q (q (q (w 0x2340a284d50141 0x33c25380c9008a 0x2ac4046404580ba 0x11400b80a30002) (w 0xd433586e10dea 0x17406784a70192 0x4c00685cd012e 0x31c42b0400d80fe)) (q (w 0x5e14e805e8027 0x4a409d80ed0b11 0x162200ac10d002a 0xcb42f682c701d6) (w 0x3201ac00d05ea 0xf405d4015802a 0x132401a8006807b 0x187401082fb085a))) (q (q (w 0x75c08c4007801a 0x47408b858900b6 0x3fc0074045801a 0x16245bc803502be) (w 0xd6022800d0bca 0x57c03580ff011d 0x3417a805501e2 0x1560bb819480a7)) (q (w 0x107c029835d01c9 0x27ec02a812f089e 0x38a01ac045006a 0x1f4394811101ea) (w 0xdda022c53514b2 0xba029c437094e 0x129c50481730ce6 0x3417a8034805f))))) (q (q (q (q (w 0x15614e800c806b 0xfea011c02300fd 0x1141cf805b821e 0x343088036808b) (w 0x1b544b980bc806f 0x1ae26d8aa30176 0x23403580450175 0x1fc04b8093019e)) (q (w 0x8e02f800d0046 0x362035c8d300fd 0x19c01f87030cda 0x1ca407183c105a6) (w 0x21c1cf80df015e 0x23405284f500b6 0x92c04980cf073e 0x25c0a4807f0182))) (q (q (w 0x8c06380bb01b6 0x3401580bb00d6 0x52011c5cd007a 0x297c4a284e9029a) (w 0x10c0a9831d0d32 0x10d403e806f000e 0x8c05180d3014a 0x524006801f0126)) (q (w 0x173404b80c10496 0x7b40014007811a 0xc74206802704c6 0x4c370869500c2) (w 0x10d437285c71616 0x2d412580d3014a 0x36c08d80a3011a 0x2ec0038143018e)))) (q (q (q (w 0x7c04980970046 0x3042e68149001a 0xd2001c00d053a 0x1cec3378043005e) (w 0x33c05186e10c6a 0x1a401189b50002 0x30401180010146 0x1e00180370126)) (q (w 0x360678183099d 0x129c12581250119 0x24c02e85cd012e 0x33c0518435001a) (w 0x31c06d80c10046 0x1fc02a8003000e 0x42454a400380be 0x4ac07a8106800f))) (q (q (w 0x12ec0538746801b 0x224051401385d6 0x24c067802d0002 0xc01640018006) (w 0x277c0d18056802b 0x3142a181928047 0x30421a824b0dca 0x13c00387550146)) (q (w 0x68c0f980430192 0x7540b189df11ca 0x160406589710caa 0x1da013c003005a) (w 0x30426e82070102 0x10c00387550146 0x2a2c0f980230192 0x1604065816311ca)))))))) (q (q (q (q (q (q (w 0x28a011c003005a 0x5b406d803d026e 0x12b414e80c10496 0xc02f802d0b02) (w 0x1dc2a180648057 0x92c09880810cbe 0x10d4103829d0182 0x32c01580070146)) (q (w 0x8c39686910d32 0x17c05d80270e72 0x53c2a4844a8057 0x2342568437014a) (w 0x1a4436c802d005f 0x28a01ac0030192 0xac01a8007004a 0x9c39c80230e5a))) (q (q (w 0x2ec02f8093012e 0x7c01780c8800f 0x176439686d90d22 0x25c003805d095a) (w 0x1e001802d0b02 0x25c02f829d0185 0x2a2003c0070292 0x29421282af0302)) (q (w 0x204009808d010e 0xa74060824b1412 0x1b6404b80cb00be 0x1c9c4a1872d0d22) (w 0x12cc2ec87310df2 0xb42c08007019e 0x2009c0030126 0xfcc0464001936a)))) (q (q (q (w 0x33c04b80130192 0x4e001802d000e 0x25c00980d100b9 0x12cc2ec872d0db2) (w 0xb42c08007019e 0x5c0a440078006 0x1fc04b80070186 0x1f41a18010800f)) (q (w 0x4b424640038006 0x157c25281468023 0x4e4b887010bb2 0x17da00bc19d0be5) (w 0x3a00fc4f30642 0x272011c07102d2 0x26c03f402580ae 0xae25d8a92804f))) (q (q (w 0x22016c133000d 0x66a004c0070532 0x3fc38d402f8216 0xa6400340358b42) (w 0xf61518006806f 0x1a01fc185000d 0xbbc0034055830e 0x16e135800680af)) (q (w 0x1a030c8e9000d 0x134003406595a6 0x19e0dc8006809b 0x1a035cac5000d) (w 0x52c003401d803a 0x13bc19285f6800f 0xcac0ee806a80df 0xfc0cc8c3080d7))))) (q (q (q (q (w 0x40401a802080e3 0x1ac00e802300a2 0x8e12a818c803b 0x1f402b844f0065) (w 0x28ec02740038006 0xae00a80cb0056 0xdc10a84930035 0x70c2b0401b88ea)) (q (w 0x1cbc1848705058a 0x542598b210cba 0x33c00082cf0067 0x4410b40018126) (w 0x4600a84ad086e 0x6201ac5810029 0x32c396873b09ba 0x44c24c4037802a))) (q (q (w 0x18d432f81d30096 0x16742cd80370d36 0x28c21a808d016a 0x1b04024802a806f) (w 0x25c4206845506ea 0x1ce436c86350cbe 0x10d401b88e70e76 0x2d40218039017e)) (q (w 0x30402280a3011a 0xae03f80150012 0x33c59089ff14ad 0x23405a802b003a) (w 0x11405180c1006a 0x7603f80150012 0x161c0d184dd0049 0x32c396873b132e)))) (q (q (q (w 0x8c13d4025802a 0x21403180b50b5e 0x1a6c31a804b011a 0x3042ce859b004a) (w 0x35406480450146 0x1fc0048093003a 0x18d426a80688047 0x17d4252873b001a)) (q (w 0xac03880230cba 0x114051801d01aa 0x24c01a80090182 0x192006c01500fe) (w 0x2ea00ec07f01ae 0xfd41b8400d801a 0x2403f4023802a 0xafc16d81ce8013))) (q (q (w 0x274039868513b6 0x1d840d3806f02ba 0x8c1ef808111ce 0x240608039063a) (w 0x1cb43938943127e 0x10c21b84ad03e6 0x3404980350ab2 0x28a004c0cb002a)) (q (w 0x7418483f1000a 0x5401a8065033e 0x13a4510402380fe 0x23406781270146) (w 0x8c060805700a6 0x7cc39686350e4e 0x9600a807f006a 0x2acc067807b0145)))))) (q (q (q (q (w 0x30401280c90f4e 0x1c9c4a180090046 0x24c006803503e6 0x2605d801500fe) (w 0x96406781390119 0x167c05e80a300ba 0x3603f80150012 0x28c00680910191)) (q (w 0x167c33280c1017a 0x1a6c05d807f0012 0x10c25685d90e5a 0x54004805d006a) (w 0x2ec03f80090006 0x26063800380be 0x197c38282b50ac1 0x1d3400c872d0e5e))) (q (q (w 0x10d41588207003e 0xd4049811b0146 0xc00a80cb0012 0xc02180db004e) (w 0x343aa805e801b 0x4c349401980fe 0x19400e830901fa 0x36c049811b00be)) (q (w 0x1fc0048015001a 0x3a2009c003006a 0x69425283c10016 0x74184810b0cba) (w 0x324000804d00ca 0x24c08d80db0032 0x2403f800d0026 0x17c0018035002a)))) (q (q (w 0x136c00d80ce8003 0x28c4a185f90176 0xc240f980050e4e 0x46c000805f00ca) (w 0x5403f800d0126 0x2b2000c003006a 0x249416e804f0396 0x1c041f082b31476)) (q (w 0xac432e81a512e2 0x46c51b831d0e72 0x36c00080c10126 0x5406580350012) (w 0x58006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2080951),(1,235),(2,2080827),(3,9372022478412080226491),(4,106),(7,13825851550),(8,190221619118111),(10,124),(11,4686036005156035477595),(16,113262651236539),(20,1269909),(22,17114407095),(23,123710024826970),(24,1787965339641208836),(25,465521976739338417338034438241),(26,109),(29,15973671113),(30,12953526441),(31,11342749859),(32,1053945679448416410),(33,1523770),(35,2877989338365145890834),(42,11611218085),(43,12953559227),(44,1823999633479925764),(45,103366442385556),(46,2089050),(47,168),(48,106115624296602),(51,1040437628540100772),(54,217708537167902),(60,119989835609852520901795844),(63,230),(65,1783477685348655150),(69,64682143521843730235220018),(73,2080894),(74,14094456492184780660846),(81,1753174),(92,26297014565961498303414295),(93,200),(95,1892441),(96,1490998),(100,1572928),(101,5),(103,1835104),(106,139650863120447),(109,1917027),(113,122059347935322),(124,873801142919979098),(125,8634116680068803805274),(128,123709890592858),(136,968380583385489559),(141,15704514671),(144,113813078171738),(159,76773873942032803559751850),(179,1013430876330549338),(182,563009333626626098),(191,1878059873988960291),(210,69826169618494),(244,1342104578082299938),(249,208915598770267),(256,140202699579566),(281,6936816843473419116916579118497796),(345,25502392380),(441,337809006997422084),(447,1040442578087477443),(532,1513262256791076940),(666,1040449724912836771),(707,208915598417965),(794,3449175),(814,4686036005156035461182),(830,1531274456948473924),(861,3383643),(876,3449173),(877,199018987479114),(894,3449189),(896,3416427),(898,3481963),(903,3481969),(947,25502392412),(1170,199018987479082),(1208,3416445),(1247,4612167954170957676612),(1281,12617996334815991488582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x18407d81210041 0x16c017802901c6 0xc01e805700ce 0x1c2a7400b80fe) (w 0x40407c81670732 0x2c02a803f0082 0x2ec03f800300ae 0x46c06d8033019e)) (q (w 0x1402180570126 0x17c00180350012 0x5ac220854a800f 0x1a2410781cd02fe) (w 0xb9c0e18059027e 0x161c1598925059e 0xf8437e89710e02 0x19740d2873b0e72))) (q (q (w 0x1c06480d5012a 0x46c06d80050086 0xd400080c10126 0xc00a80cb0012) (w 0x1b6c03c816c800b 0x7cc397870501b6 0x197419184ef00da 0x5c27680c1095a)) (q (w 0x24c00280010236 0xd400a80090196 0x1602e80018006 0x1e04182330021) (w 0x1fc25680bf0cf9 0x11a005c015000a 0xe1405c8031000e 0x22c12a82570016)))) (q (q (q (w 0xb4060803b0146 0x1b6431a86bb0176 0x12b43b3872d0e4e 0x164c2cb8599086e) (w 0x5400280cb01b6 0xc0048001006a 0x1c141e086da800f 0x444397838106fe)) (q (w 0x12b42348767137e 0x16ac100800f086e 0xec29a80bf0b52 0x24003839f00be) (w 0x4002801500fe 0x11b4501400d8176 0x7a42df842909ae 0xdcc01886870da2))) (q (q (w 0x1b6c1c28387078a 0x1c3c382800b124a 0x1cb439786d90c6a 0x1d9c129825504ae) (w 0xb406084ad02da 0x34051800701b6 0x240658035000a 0x2ec0008003002a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h50 h52 h56 h58 h59 h61 h64 h76 h114 h120 h122 h123 h125
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u50 Z2648 50) 52) 56)
  have u60 := (R u56 (R u52 (R u50 Z2658 50) 52) 56)
  have u36 := (R u56 (R u52 (R u50 Z2659 50) 52) 56)
  have u20 := (R u56 (R u52 (R u50 Z2660 50) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476082 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4016 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1093 70),Z1958,Z3257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4097,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1365,(R (R Z2275 u76 76) u106 106),Z3505⟩,⟨(R u6 Z638 6),Z1523,Z2414,Z3803⟩,⟨(R u50 Z863 50),Z1693,(R u56 (R u50 Z2764 50) 56),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4035 u20 20),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1130 7),Z2005,(R Z3314 u120 120)⟩,⟨⟨(R u42 Z431 42),(R Z4129 u60 60),(R u42 Z431 42),(R u42 Z431 42)⟩,Z1410,(R (R Z2327 u105 105) u125 125),Z3581⟩,⟨(R u7 Z688 7),Z1550,(R Z2459 u64 64),Z3861⟩,⟨Z935,Z1783,Z2844,Z3953⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4055,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1194,(R u42 Z2122 42),Z3351⟩,⟨⟨Z513,(R Z4156 u51 51),Z513,Z513⟩,Z1457,Z2358,Z3642⟩,⟨(R u71 Z727 71),Z1575,(R u52 (R u50 Z2544 50) 52),Z3886⟩,⟨(R Z1003 u116 116),Z1852,(R u57 Z2926 57),Z3975⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4076,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1291 u58 58),(R (R Z2217 u105 105) u123 123),Z3413⟩,⟨Z590,Z1493,Z2389,Z3718⟩,⟨Z781,Z1634,(R Z2722 u61 61),Z3912⟩,⟨(R Z1051 u69 69),(R u6 Z1914 6),(R (R Z3183 u58 58) u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4020 u36 36) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1102 70),(R u7 Z1971 7),(R Z3262 u123 123)⟩,⟨⟨(R u1 Z370 1),(R Z4103 u36 36),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1373 u123 123),Z2289,Z3524⟩,⟨(R u6 Z650 6),Z1534,Z2419,Z3809⟩,⟨Z892,Z1720,Z2787,Z3938⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4040 u20 20),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1146 71),(R Z2033 u36 36),Z3319⟩,⟨⟨Z442,(R Z4134 u51 51),Z442,Z442⟩,Z1419,Z2332,Z3596⟩,⟨(R u7 Z697 7),Z1561,Z2473,Z3874⟩,⟨Z945,Z1794,Z2849,Z3959⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4061,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1215 u120 120),(R (R u42 Z2141 42) u58 58),Z3373⟩,⟨⟨(R Z522 u76 76),Z4161,(R Z522 u76 76),(R Z522 u76 76)⟩,(R Z1478 u125 125),Z2369,Z3663⟩,⟨Z735,Z1581,(R u52 (R u50 Z2557 50) 52),Z3899⟩,⟨Z1019,(R Z1874 u5 5),(R u122 (R u121 Z2973 121) 122),(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4081,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1295 u58 58),(R (R Z2222 u105 105) u123 123),Z3432⟩,⟨(R Z602 u5 5),Z1499,Z2394,Z3735⟩,⟨(R u1 Z795 1),Z1638,Z2730,(R Z3916 u36 36)⟩,⟨(R u6 Z1060 6),(R u6 Z1925 6),Z3198,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4026 u51 51) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1113 7),(R u7 Z1978 7),Z3294⟩,⟨⟨(R u1 Z382 1),(R Z4108 u36 36),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1378,(R Z2301 u61 61),Z3566⟩,⟨(R u70 Z667 70),Z1538,Z2424,Z3830⟩,⟨Z898,Z1746,(R (R Z2805 u114 114) u120 120),(R Z3945 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4046 u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R Z2061 u120 120),Z3325⟩,⟨⟨Z478,Z4139,Z478,Z478⟩,Z1433,(R u42 Z2340 42),Z3613⟩,⟨(R u7 Z704 7),Z1565,Z2485,Z3878⟩,⟨Z979,Z1832,(R Z2855 u120 120),Z3963⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4065 u36 36),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1226 57),(R Z2191 u59 59),Z3380⟩,⟨Z533,Z1482,(R Z2380 u106 106),Z3691⟩,⟨Z749,Z1587,(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3904 u76 76)⟩,⟨Z1032,Z1886,(R u122 Z3091 122),Z3983⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4087 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1334,Z2230,Z3439⟩,⟨Z616,Z1509,Z2399,Z3757⟩,⟨(R u1 Z809 1),(R u1 Z1647 1),(R (R Z2748 u113 113) u125 125),Z3922⟩,⟨(R u6 Z1069 6),(R u70 Z1941 70),Z3231,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4031 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),(R u71 Z2000 71),Z3302⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4123,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1403,Z2317,Z3574⟩,⟨(R u70 Z676 70),Z1543,Z2433,Z3839⟩,⟨Z928,Z1775,(R u56 Z2810 56),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4050,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,(R u57 (R u42 Z2072 42) 57),Z3333⟩,⟨⟨Z493,Z4145,Z493,Z493⟩,(R Z1450 u61 61),(R u42 Z2346 42),Z3619⟩,⟨(R u71 Z720 71),Z1570,(R u57 (R u50 Z2496 50) 57),Z3882⟩,⟨(R Z999 u116 116),(R Z1848 u116 116),(R u56 (R u52 Z2866 52) 56),Z3969⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4071 u51 51),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1234 57),(R Z2196 u59 59),Z3386⟩,⟨Z551,Z1488,Z2384,Z3710⟩,⟨Z760,(R Z1612 u64 64),Z2700,Z3908⟩,⟨Z1041,(R Z1900 u69 69),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3987⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4092,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1346 u59 59),Z2257,Z3469⟩,⟨Z625,Z1514,Z2410,Z3762⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2753,(R Z3928 u51 51)⟩,⟨(R u6 Z1077 6),(R u70 Z1949 70),(R (R Z3236 u59 59) u64 64),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4017 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1095 70),(R u7 Z1965 7),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4099 u60 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2276,Z3517⟩,⟨(R u6 Z644 6),Z1529,Z2415,Z3805⟩,⟨Z872,(R u42 Z1698 42),(R u56 (R u50 Z2766 50) 56),Z3935⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z4036 u20 20) u36 36),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1132,Z2011,(R Z3316 u120 120)⟩,⟨⟨(R u42 Z434 42),Z4130,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1412,(R (R Z2328 u105 105) u125 125),Z3589⟩,⟨(R u7 Z691 7),Z1552,(R Z2460 u64 64),Z3866⟩,⟨Z937,Z1784,Z2845,Z3954⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4057 u51 51),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1200,(R u42 Z2124 42),Z3352⟩,⟨⟨Z516,(R Z4157 u51 51),Z516,Z516⟩,Z1468,Z2359,Z3644⟩,⟨(R u71 Z729 71),Z1576,(R u52 (R u50 Z2545 50) 52),Z3895⟩,⟨Z1004,Z1860,(R u57 Z2927 57),Z3976⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4077,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1292 u58 58),(R (R Z2219 u105 105) u123 123),Z3417⟩,⟨Z596,Z1494,Z2390,Z3719⟩,⟨(R Z786 u76 76),Z1635,(R Z2724 u61 61),Z3913⟩,⟨(R Z1053 u69 69),(R u6 Z1918 6),(R (R Z3184 u58 58) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1103 70),(R u7 Z1974 7),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z373 1),(R Z4104 u36 36),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1374 u89 89) u123 123),Z2291,Z3540⟩,⟨(R u6 Z653 6),Z1535,Z2420,Z3823⟩,⟨(R Z895 u114 114),(R (R Z1743 u106 106) u114 114),Z2788,Z3940⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4042 u20 20) u51 51),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1148 71),Z2042,Z3320⟩,⟨⟨(R (R Z469 u76 76) u106 106),Z4135,(R (R Z469 u76 76) u106 106),(R (R Z469 u76 76) u106 106)⟩,Z1428,(R u42 Z2334 42),Z3602⟩,⟨(R u7 Z700 7),Z1562,Z2482,Z3875⟩,⟨Z947,Z1795,Z2850,Z3960⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4062,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1220 57),(R (R u42 Z2142 42) u58 58),Z3375⟩,⟨⟨(R Z525 u76 76),(R Z4165 u60 60),(R Z525 u76 76),(R Z525 u76 76)⟩,(R (R Z1479 u89 89) u125 125),Z2371,Z3665⟩,⟨Z739,Z1584,(R (R u50 Z2566 50) u58 58),Z3900⟩,⟨Z1022,(R Z1875 u5 5),(R u122 (R u121 Z2976 121) 122),(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4082,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1316 u89 89),Z2223,Z3433⟩,⟨Z609,Z1500,Z2395,Z3737⟩,⟨(R u1 Z798 1),Z1639,Z2736,Z3919⟩,⟨(R u6 Z1063 6),(R u70 Z1935 70),Z3200,(R Z4003 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4027 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1116 7),(R u71 Z1988 71),Z3296⟩,⟨⟨Z391,(R (R Z4110 u36 36) u60 60),Z391,Z391⟩,Z1381,Z2304,Z3569⟩,⟨(R u70 Z668 70),Z1539,Z2425,Z3833⟩,⟨(R (R Z921 u20 20) u51 51),(R (R Z1769 u36 36) u51 51),Z2806,(R Z3946 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4047 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),(R Z2062 u120 120),Z3327⟩,⟨⟨Z481,(R Z4141 u51 51),Z481,Z481⟩,Z1434,(R u42 Z2341 42),Z3614⟩,⟨(R u7 Z706 7),Z1566,Z2486,Z3879⟩,⟨Z982,Z1834,(R Z2856 u120 120),Z3964⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4067,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1229 57),(R Z2193 u59 59),Z3382⟩,⟨Z534,Z1483,(R Z2381 u106 106),Z3696⟩,⟨Z752,Z1589,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z3905 u20 20)⟩,⟨Z1034,Z1889,(R u122 Z3094 122),Z3984⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4088,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1339,(R u42 Z2236 42),Z3441⟩,⟨Z618,Z1510,Z2401,Z3758⟩,⟨(R u1 Z811 1),(R u1 Z1653 1),(R Z2750 u125 125),Z3923⟩,⟨(R u6 Z1071 6),(R u70 Z1944 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4009 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4032 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1126 7),(R u71 Z2002 71),Z3303⟩,⟨⟨Z421,Z4124,Z421,Z421⟩,Z1405,(R (R Z2323 u105 105) u125 125),Z3575⟩,⟨(R u70 Z677 70),Z1544,Z2435,Z3840⟩,⟨Z929,Z1777,(R u56 Z2814 56),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4051 u36 36),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u56 Z1172 56),(R u57 (R u42 Z2074 42) 57),Z3337⟩,⟨⟨Z495,Z4146,Z495,Z495⟩,(R Z1451 u61 61),(R u42 Z2348 42),Z3620⟩,⟨(R u71 Z721 71),Z1571,(R u57 (R u50 Z2497 50) 57),Z3883⟩,⟨(R Z1000 u116 116),(R Z1849 u116 116),(R u56 Z2869 56),Z3970⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4072,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1235 57),Z2201,Z3388⟩,⟨Z552,Z1490,Z2385,Z3713⟩,⟨Z761,(R Z1613 u64 64),Z2707,Z3909⟩,⟨Z1043,(R Z1901 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3990⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4093,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1347 u59 59),Z2266,Z3470⟩,⟨(R Z627 u69 69),Z1516,Z2411,Z3763⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1673 65),(R u56 (R u50 Z2754 50) 56),Z3929⟩,⟨(R u70 Z1086 70),(R u70 Z1950 70),(R (R Z3237 u59 59) u61 61),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4018 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1097 70),(R u7 Z1967 7),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4100,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1371 u89 89) u123 123),Z2278,Z3519⟩,⟨(R u6 Z647 6),Z1530,Z2416,Z3806⟩,⟨Z873,(R u50 (R u42 Z1701 42) 50),(R u56 Z2767 56),Z3936⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4038 u20 20),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1142 71),(R u56 Z2019 56),Z3317⟩,⟨⟨(R u42 Z437 42),Z4131,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1414,Z2329,Z3591⟩,⟨(R u7 Z694 7),Z1553,(R Z2461 u64 64),Z3868⟩,⟨Z939,Z1786,Z2846,(R Z3955 u36 36)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4058,(R Z189 u76 76),(R Z189 u76 76)⟩,(R Z1213 u120 120),(R (R u42 Z2138 42) u58 58),Z3353⟩,⟨⟨Z519,(R Z4159 u60 60),Z519,Z519⟩,(R (R Z1476 u89 89) u125 125),Z2363,Z3645⟩,⟨(R u71 Z730 71),Z1578,(R u50 Z2547 50),Z3896⟩,⟨Z1008,Z1866,(R u57 Z2928 57),Z3977⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4078 u36 36),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1293 u58 58),(R (R Z2220 u105 105) u123 123),Z3424⟩,⟨Z599,Z1496,Z2392,Z3722⟩,⟨(R Z787 u76 76),Z1636,(R Z2725 u61 61),Z3914⟩,⟨(R Z1056 u69 69),(R u6 Z1920 6),(R u122 Z3195 122),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,(R u7 Z1976 7),Z3291⟩,⟨⟨(R u1 Z376 1),(R Z4105 u36 36),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1375,(R Z2297 u61 61),Z3563⟩,⟨(R u70 Z661 70),Z1536,Z2421,Z3827⟩,⟨(R Z896 u114 114),(R (R Z1744 u106 106) u114 114),(R (R Z2800 u114 114) u120 120),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4043 u20 20),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1150 71),Z2048,Z3321⟩,⟨⟨(R (R Z473 u76 76) u106 106),(R Z4137 u60 60),(R (R Z473 u76 76) u106 106),(R (R Z473 u76 76) u106 106)⟩,Z1429,(R u42 Z2335 42),Z3606⟩,⟨(R u7 Z701 7),Z1563,Z2483,Z3876⟩,⟨Z950,Z1798,(R Z2853 u120 120),Z3961⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4063,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 Z1223 57),(R (R u42 Z2143 42) u58 58),Z3376⟩,⟨⟨Z528,(R Z4166 u60 60),Z528,Z528⟩,(R (R Z1480 u89 89) u125 125),(R Z2376 u106 106),Z3668⟩,⟨Z745,Z1585,Z2639,Z3901⟩,⟨(R Z1025 u5 5),Z1880,(R u122 (R u121 Z2979 121) 122),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4084 u51 51),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1322,(R u42 Z2224 42),Z3434⟩,⟨Z610,Z1502,Z2396,Z3749⟩,⟨(R u1 Z806 1),Z1640,Z2742,Z3920⟩,⟨(R u6 Z1065 6),(R u70 Z1938 70),(R Z3208 u125 125),(R Z4004 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4029 u60 60) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),(R u71 Z1994 71),Z3297⟩,⟨⟨(R u65 Z399 65),(R Z4111 u36 36),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1387,Z2306,Z3570⟩,⟨(R u70 Z673 70),Z1540,Z2427,Z3835⟩,⟨Z925,Z1773,(R u56 Z2808 56),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4048,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),(R u57 (R u42 Z2067 42) 57),Z3328⟩,⟨⟨Z484,Z4142,Z484,Z484⟩,Z1439,(R u42 Z2342 42),Z3615⟩,⟨(R u71 Z714 71),Z1567,Z2487,Z3880⟩,⟨Z983,(R Z1846 u116 116),(R Z2857 u120 120),(R Z3967 u51 51)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4068,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1231 57),(R Z2194 u59 59),Z3384⟩,⟨Z537,Z1485,Z2382,Z3707⟩,⟨Z755,(R Z1609 u64 64),(R (R Z2645 u116 116) u123 123),(R Z3906 u20 20)⟩,⟨Z1035,Z1892,(R (R Z3103 u116 116) u123 123),Z3985⟩⟩,⟨⟨⟨Z315,Z4089,Z315,Z315⟩,(R Z1344 u59 59),Z2254,Z3443⟩,⟨Z619,Z1511,Z2404,Z3759⟩,⟨(R u65 Z821 65),(R u1 Z1656 1),(R (R Z2751 u113 113) u125 125),Z3924⟩,⟨(R u6 Z1073 6),(R u70 Z1946 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4010 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4033 u20 20),Z35,Z35⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z3306⟩,⟨⟨Z424,(R Z4126 u51 51),Z424,Z424⟩,Z1406,(R (R Z2325 u105 105) u125 125),Z3578⟩,⟨(R u70 Z679 70),Z1547,(R Z2456 u64 64),Z3841⟩,⟨Z931,Z1778,(R u56 Z2815 56),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u56 Z1178 56),(R u57 Z2076 57),Z3339⟩,⟨⟨Z500,(R Z4153 u51 51),Z500,Z500⟩,(R Z1452 u61 61),Z2353,Z3623⟩,⟨(R u71 Z723 71),Z1572,(R u57 Z2505 57),Z3884⟩,⟨(R Z1001 u116 116),(R Z1850 u116 116),(R u56 (R u52 Z2878 52) 56),(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4074 u60 60),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1269,Z2203,Z3390⟩,⟨Z553,Z1491,Z2387,Z3715⟩,⟨Z763,Z1619,Z2712,Z3910⟩,⟨Z1045,Z1905,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z3991 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4094,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1348 u59 59),(R (R Z2271 u76 76) u106 106),Z3472⟩,⟨Z633,Z1517,Z2412,Z3778⟩,⟨Z845,(R u65 Z1679 65),(R u56 Z2755 56),Z3930⟩,⟨(R u70 Z1089 70),(R u70 Z1951 70),Z3246,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4019 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1100 70),(R u7 Z1968 7),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z368,Z4101,Z368,Z368⟩,(R (R Z1372 u89 89) u123 123),Z2287,Z3521⟩,⟨(R u6 Z648 6),Z1533,Z2418,Z3808⟩,⟨Z882,(R u50 (R u42 Z1710 42) 50),(R u50 Z2771 50),Z3937⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4039 u20 20),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1144 71),(R u56 Z2025 56),Z3318⟩,⟨⟨(R u42 Z440 42),Z4132,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1416,(R u42 Z2330 42),Z3593⟩,⟨(R u7 Z695 7),Z1555,Z2470,Z3873⟩,⟨Z942,Z1789,Z2847,(R Z3956 u36 36)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4060 u60 60),(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1214 u120 120),(R (R u42 Z2140 42) u58 58),Z3372⟩,⟨⟨(R Z521 u76 76),Z4160,(R Z521 u76 76),(R Z521 u76 76)⟩,(R (R Z1477 u89 89) u125 125),Z2365,Z3651⟩,⟨(R u71 Z732 71),Z1579,(R u50 Z2548 50),Z3897⟩,⟨Z1013,Z1869,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4080,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1294 u58 58),(R Z2221 u123 123),Z3427⟩,⟨(R Z601 u5 5),Z1497,Z2393,Z3733⟩,⟨(R Z791 u76 76),Z1637,Z2729,(R Z3915 u36 36)⟩,⟨Z1057,(R u6 Z1923 6),(R u122 Z3196 122),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1110,(R u7 Z1977 7),Z3293⟩,⟨⟨(R u1 Z379 1),(R (R Z4107 u36 36) u51 51),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1376,(R Z2299 u61 61),Z3564⟩,⟨(R u70 Z664 70),Z1537,Z2422,Z3829⟩,⟨(R Z897 u114 114),(R (R Z1745 u106 106) u114 114),(R (R Z2801 u114 114) u120 120),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4045 u20 20) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R Z2060 u120 120),Z3323⟩,⟨⟨Z474,Z4138,Z474,Z474⟩,Z1431,(R u42 Z2336 42),Z3610⟩,⟨(R u7 Z703 7),Z1564,Z2484,Z3877⟩,⟨Z978,Z1829,(R Z2854 u120 120),Z3962⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4064,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1225 57),Z2170,Z3378⟩,⟨⟨Z530,Z4167,Z530,Z530⟩,Z1481,(R Z2378 u106 106),Z3689⟩,⟨Z746,Z1586,(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3903 u76 76)⟩,⟨(R Z1027 u5 5),Z1883,(R u122 Z3090 122),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4085,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1328,(R u42 Z2227 42),Z3437⟩,⟨Z613,Z1508,Z2398,Z3756⟩,⟨(R u1 Z808 1),(R u1 Z1644 1),(R (R Z2747 u113 113) u125 125),Z3921⟩,⟨(R u6 Z1067 6),(R u70 Z1940 70),Z3211,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R u71 Z1997 71),Z3300⟩,⟨⟨(R u65 Z405 65),(R Z4112 u36 36),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1400 u20 20) u60 60),Z2311,Z3572⟩,⟨(R u70 Z674 70),Z1541,Z2430,Z3837⟩,⟨Z926,Z1774,(R u56 Z2809 56),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4049,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1158,(R u57 (R u42 Z2070 42) 57),Z3331⟩,⟨⟨Z490,(R Z4144 u60 60),Z490,Z490⟩,Z1440,Z2345,Z3616⟩,⟨(R u71 Z717 71),Z1569,(R u57 (R u50 Z2493 50) 57),Z3881⟩,⟨Z991,Z1847,(R u56 (R u52 Z2865 52) 56),(R Z3968 u51 51)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4069,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1232 57),(R Z2195 u59 59),Z3385⟩,⟨Z550,Z1487,Z2383,Z3708⟩,⟨Z758,(R Z1610 u64 64),(R (R Z2646 u113 113) u123 123),Z3907⟩,⟨Z1039,Z1895,Z3158,Z3986⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4090 u36 36),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1345 u59 59),Z2255,Z3446⟩,⟨Z622,Z1513,Z2409,Z3760⟩,⟨(R u65 Z824 65),Z1661,(R (R Z2752 u113 113) u125 125),(R Z3927 u51 51)⟩,⟨(R u6 Z1074 6),(R u70 Z1947 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4034 u20 20),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1129 7),(R u71 Z2004 71),Z3309⟩,⟨⟨(R u42 Z425 42),Z4127,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1408,(R Z2326 u125 125),Z3579⟩,⟨Z686,Z1549,(R Z2458 u64 64),Z3854⟩,⟨Z933,Z1780,Z2843,Z3952⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,Z1191,(R u57 Z2080 57),Z3341⟩,⟨⟨Z512,(R (R Z4155 u51 51) u60 60),Z512,Z512⟩,(R Z1454 u61 61),Z2357,Z3625⟩,⟨(R u71 Z726 71),Z1573,(R u57 Z2506 57),Z3885⟩,⟨(R Z1002 u116 116),(R Z1851 u116 116),(R (R u56 Z2883 56) u64 64),(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4075,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1277,Z2214,Z3410⟩,⟨Z580,Z1492,Z2388,Z3716⟩,⟨Z775,Z1620,(R Z2721 u61 61),Z3911⟩,⟨Z1048,(R u6 Z1912 6),(R (R Z3182 u61 61) u64 64),(R Z3992 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4096 u51 51),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1354,(R (R Z2272 u76 76) u106 106),Z3501⟩,⟨(R u6 Z635 6),Z1522,Z2413,Z3801⟩,⟨(R u50 Z854 50),(R (R Z1687 u105 105) u113 113),(R u50 Z2758 50),(R Z3933 u60 60)⟩,⟨(R u70 Z1091 70),Z1952,Z3247,(R (R Z4015 u20 20) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
